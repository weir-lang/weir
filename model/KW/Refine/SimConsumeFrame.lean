/-
The frame (`CtlAt`) and site (`GoodAt`) statements for `read`, `destroy`, `discard` and `forget`.
-/
module

public import KW.Refine.SimConsume
public import KW.Refine.ConsumeLemmas
public import KW.Refine.Deref

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-- `cons_ctl` with what the step keeps of the dead frame node (decision 1722). -/
theorem cons_ctlK {p : Program} {s s' : St} {id : Nat} {x : String} {Q R : Prop} (hw : WInv p s)
    (hb : ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id))
    (hs : SameJ { s with flow := s.flow.set id false } s') :
    Ctl p s s' ∧ WInv p s' ∧ Keep [x] s s' ∧ (Q → R → StaleK s s') :=
  let ⟨hc, hw', hk⟩ := cons_ctl hw hb hs
  ⟨hc, hw', hk, fun _ _ => (StaleK.setLoc hw (find_loc_mem hb)).trans
    (Ctl.setLoc hw (find_loc_mem hb)) (StaleK.of_sameJ hs)⟩

set_option maxHeartbeats 4000000 in
theorem ctlK_read {p : Program} {n : Nat} :
    ∀ l x, CtlAt p (Check.chkKind (n + 1)) (.read l (.var x)) := by
  intro l x s _ hw _
  simp only [Check.chkKind]
  qs_bindc
  apply qs_prog
  intro _ _
  qs_bindc
  refine qs_checkVar hw.mute ?_ ?_
  · intro id hb _ _ _ _ _
    refine qs_footTail (p := p) ?_ (fun _ => by fr_tac) (fun _ => by fr_tac) ?_
    · exact hw.mutFree
    simp only [Check.useEndsReborrows_free (hw.prog ▸ hw.mutFree.prog),
      Check.copyReborrow_free (hw.prog ▸ hw.mutFree.prog), pure_bind]
    split
    · refine qs_noteHanded_pure (p := p) ?_ ?_
      · exact hw.mutFree
      · exact (cons_ctlK hw hb (SameJ.refl _))
    · exact qs_pure (cons_ctlK hw hb (SameJ.refl _))
  · intro id hb _ _ _ _
    refine qs_footTail (p := p) ?_ (fun _ => by fr_tac) (fun _ => by fr_tac) ?_
    · exact hw.mutFree
    simp only [Check.useEndsReborrows_free (hw.prog ▸ hw.mutFree.prog),
      Check.copyReborrow_free (hw.prog ▸ hw.mutFree.prog), pure_bind]
    split
    · refine qs_noteHanded_pure (p := p) ?_ ?_
      · exact hw.mutFree
      · exact ⟨Ctl.refl p s, hw, cons_keep_refl rfl rfl, fun _ _ => StaleK.refl s⟩
    · exact qs_pure ⟨Ctl.refl p s, hw, cons_keep_refl rfl rfl, fun _ _ => StaleK.refl s⟩

set_option maxHeartbeats 4000000 in
theorem goodK_read {p : Program} {C : W2.Cert} {n : Nat} :
    ∀ l x, 3 * wd (.read l (.var x)) < n + 2 → GoodAt p C (Check.chkKind (n + 1)) (.read l (.var x)) := by
  intro l x _ s sc _ _ hw _ _ _ hbt
  simp only [Check.chkKind]
  qs_bindc
  apply qs_prog
  intro _ _
  qs_bindc
  refine qs_checkVar hw.mute ?_ ?_
  · intro id hb _ _ _ _ _
    refine qs_footTail (p := p) ?_ (fun _ => by fr_tac) (fun _ => by fr_tac) ?_
    · exact hw.mutFree
    simp only [Check.useEndsReborrows_free (hw.prog ▸ hw.mutFree.prog),
      Check.copyReborrow_free (hw.prog ▸ hw.mutFree.prog), pure_bind]
    split
    · refine qs_noteHanded_pure (p := p) ?_ ?_
      · exact hw.mutFree
      · exact (hbt id (find_loc_mem hb))
    · exact qs_pure (hbt id (find_loc_mem hb))
  · intro id hb _ _ _ _
    refine qs_footTail (p := p) ?_ (fun _ => by fr_tac) (fun _ => by fr_tac) ?_
    · exact hw.mutFree
    simp only [Check.useEndsReborrows_free (hw.prog ▸ hw.mutFree.prog),
      Check.copyReborrow_free (hw.prog ▸ hw.mutFree.prog), pure_bind]
    split
    · refine qs_noteHanded_pure (p := p) ?_ ?_
      · exact hw.mutFree
      · exact (hbt id (find_loc_mem hb))
    · exact qs_pure (hbt id (find_loc_mem hb))

/-- The read `*…*x` changes nothing when quiet (decision 3400). -/
theorem ctlK_deref {p : Program} {n : Nat} :
    ∀ l q, CtlAt p (Check.chkKind (n + 1)) (.read l (.deref q)) := by
  intro l q s hc hw _
  have hd : derefVar q = true := by simpa [codeT, codeS1] using hc
  exact qs_mono (qs_derefRead (R := fun _ => True) hw.mute (hw.prog ▸ hw.mutFree.prog) hd
    (fun _ _ => trivial)
    fun _ _ => ⟨fun _ _ => trivial, fun _ => trivial, fun _ => trivial⟩)
    fun _ _ ⟨hs, _⟩ => by subst hs; exact ⟨Ctl.refl p _, hw, cons_keep_refl rfl rfl, fun _ _ => StaleK.refl _⟩

/-- The read `*…*x`: its type is behind a bound local's, with no error type (decision 3400). -/
theorem goodK_deref {p : Program} {C : W2.Cert} {n : Nat} :
    ∀ l q, 3 * wd (.read l (.deref q)) < n + 2 → GoodAt p C (Check.chkKind (n + 1)) (.read l (.deref q)) := by
  intro l q _ s sc hc _ hw _ _ _ hbt
  have hd : derefVar q = true := by simpa [codeS1] using hc
  refine qs_mono (qs_derefRead (R := fun t => t.hasErr = false) hw.mute
    (hw.prog ▸ hw.mutFree.prog) hd
    (fun id hb => hbt id (find_loc_mem hb)) fun t ht => ⟨fun u hu => ?_, fun _ => rfl,
      fun h => by subst h; simp [CTy.hasErr] at ht⟩) fun _ _ h => h.2
  rcases hu with rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simpa [CTy.hasErr] using ht

set_option maxHeartbeats 4000000 in
theorem ctlK_destroy {p : Program} {n : Nat} : ∀ l x, CtlAt p (Check.chkKind (n + 1)) (.destroy l x) := by
  intro l x s _ hw _
  simp only [Check.chkKind]
  qs_bindc
  apply qs_prog
  intro _ _
  refine cons_qs_chkDestroy (fr_chkBlock n) hw.mute hw.ownW (hw.prog ▸ hw.mutFree.prog) ?_ ?_
  · intro id hb _ _ _ i s' hs _
    exact cons_ctlK hw hb hs
  · intro id hb _ _ _ i s' hs _
    exact ⟨Ctl.of_sameJ hs, WInv.of_sameJ hw hs, Keep.of_sameJ hs, fun _ _ => StaleK.of_sameJ hs⟩

set_option maxHeartbeats 4000000 in
theorem goodK_destroy {p : Program} {C : W2.Cert} {n : Nat} :
    ∀ l x, 3 * wd (.destroy l x) < n + 2 → GoodAt p C (Check.chkKind (n + 1)) (.destroy l x) := by
  intro l x _ s sc _ _ hw _ _ _ _
  simp only [Check.chkKind]
  qs_bindc
  apply qs_prog
  intro _ _
  refine cons_qs_chkDestroy (fr_chkBlock n) hw.mute hw.ownW (hw.prog ▸ hw.mutFree.prog) ?_ ?_
  all_goals
    intro id hb _ _ _ i s' hs hty
    rw [hty]; rfl

set_option maxHeartbeats 4000000 in
theorem ctlK_discard {p : Program} {n : Nat} : ∀ l x, CtlAt p (Check.chkKind (n + 1)) (.discard l x) := by
  intro l x s _ hw _
  have hm0 := hw.mute
  simp only [Check.chkKind]
  qs_bindc
  apply qs_prog
  intro _ _
  qs_bindc
  refine cons_qs_ownedValue hw.mute ?_
  intro id hb ho _ _
  dsimp only
  qs_tac
  all_goals first
    | exact cons_ctlK hw hb (SameJ.refl _)
    | exact ⟨Ctl.refl p s, hw, cons_keep_refl rfl rfl, fun _ _ => StaleK.refl s⟩

set_option maxHeartbeats 4000000 in
theorem goodK_discard {p : Program} {C : W2.Cert} {n : Nat} :
    ∀ l x, 3 * wd (.discard l x) < n + 2 → GoodAt p C (Check.chkKind (n + 1)) (.discard l x) := by
  intro l x _ s sc _ _ hw _ _ _ _
  have hm0 := hw.mute
  simp only [Check.chkKind]
  qs_bindc
  apply qs_prog
  intro _ _
  qs_bindc
  refine cons_qs_ownedValue hw.mute ?_
  intro id hb ho _ _
  dsimp only
  qs_tac
  all_goals first | rfl | simp [Check.Info.of, CTy.hasErr]

set_option maxHeartbeats 4000000 in
theorem ctlK_forget {p : Program} {n : Nat} : ∀ l x, CtlAt p (Check.chkKind (n + 1)) (.forget l x) := by
  intro l x s _ hw _
  have hm0 := hw.mute
  simp only [Check.chkKind]
  qs_bindc
  apply qs_prog
  intro _ _
  qs_bindc
  apply qs_lookup
  intro _ _
  split
  · qs_tac
    all_goals exact ⟨Ctl.refl p s, hw, cons_keep_refl rfl rfl, fun _ _ => StaleK.refl s⟩
  · qs_bindc
    refine cons_qs_ownedValue hw.mute ?_
    intro id hb ho _ _
    dsimp only
    qs_tac
    all_goals first
      | exact cons_ctlK hw hb (SameJ.refl _)
      | exact ⟨Ctl.refl p s, hw, cons_keep_refl rfl rfl, fun _ _ => StaleK.refl s⟩

set_option maxHeartbeats 4000000 in
theorem goodK_forget {p : Program} {C : W2.Cert} {n : Nat} :
    ∀ l x, 3 * wd (.forget l x) < n + 2 → GoodAt p C (Check.chkKind (n + 1)) (.forget l x) := by
  intro l x _ s sc _ _ hw _ _ _ _
  have hm0 := hw.mute
  simp only [Check.chkKind]
  qs_bindc
  apply qs_prog
  intro _ _
  qs_bindc
  apply qs_lookup
  intro _ _
  split
  · qs_tac
    all_goals first | rfl | simp [Check.Info.of, CTy.hasErr]
  · qs_bindc
    refine cons_qs_ownedValue hw.mute ?_
    intro id hb ho _ _
    dsimp only
    qs_tac
    all_goals first | rfl | simp [Check.Info.of, CTy.hasErr]

end KW.Refine
