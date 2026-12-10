/-
Quiet specs and small facts for a `with` and its handler's body instance: `handlerSig`,
`answerCheck`, `release`.
-/
module

public import KW.Refine.SimWithCtl
public import KW.Refine.SimCallBase

@[expose] public section

set_option linter.deprecated false

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-- The kind `handlerSig` records for op `o`. -/
def wa_kindOf (h : HandlerDecl) (o : OpDecl) : String × Kind :=
  (o.name, ((h.clauses.find? (·.op == o.name)).map (·.kind)).getD o.kind)

theorem wa_qs_handlerSig {h : HandlerDecl} {ed : EffectDecl} {inst : List CapInfo} {t : St}
    (hm : t.mute = 0) :
    QS (Check.handlerSig h ed inst) t fun sig _ => sig.effect = h.effect ∧
      sig.kinds = ed.ops.map (wa_kindOf h) ∧
      ∀ o ∈ ed.ops, ∃ cl, h.clauses.find? (·.op == o.name) = some cl ∧
        Check.kindConforms o.kind cl.kind = true := by
  unfold Check.handlerSig
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  refine qs_mono (qs_forIn_pre (s := t)
    (fun pre (k : List (String × Kind)) => k = pre.map (wa_kindOf h) ∧
      ∀ o ∈ pre, ∃ cl, h.clauses.find? (·.op == o.name) = some cl ∧
        Check.kindConforms o.kind cl.kind = true)
    (fun _ _ => by no_tac) ed.ops [] [] ⟨rfl, by simp⟩ ?_) ?_
  · intro o _ pre k ⟨hk, hpre⟩
    split
    · exact qs_err_bind hm (fun _ => by fr_tac)
    · rename_i cl hcl
      split
      · exact qs_err_bind hm (fun _ => by fr_tac)
      · rename_i hc
        refine qs_pure ⟨_, rfl, by rw [hk]; simp [wa_kindOf, hcl], fun o' ho' => ?_⟩
        rcases List.mem_append.mp ho' with h1 | h1
        · exact hpre o' h1
        · simp only [List.mem_singleton] at h1; subst h1
          exact ⟨cl, hcl, by simpa using hc⟩
  · rintro a s' ⟨⟨ha, hall⟩, rfl⟩ _ _
    simp only [List.nil_append] at ha hall
    qs_tac
    all_goals exact ⟨trivial, ha, hall⟩

theorem wa_unfixed {bty : CTy} {b : Bool} (h : ((bty == .never || bty == .fresh) && b) = true)
    (h1 : bty ≠ .never) (h2 : bty ≠ .fresh) : False := by
  simp only [Bool.and_eq_true] at h
  have h := h.1
  cases bty <;> first | exact h1 rfl | exact h2 rfl |
    (simp only [Bool.or_eq_true] at h; rcases h with h | h <;> cases h)

/-- `answerLoud` under `QS`: whatever it answers, from the state it leaves. -/
theorem qs_answerLoud {t : CTy} {s : St} {P : Bool → St → Prop}
    (h : P ((Check.answerLoud t).run s).1 ((Check.answerLoud t).run s).2) :
    QS (Check.answerLoud t) s P := fun _ => h
qs_register qs_answerLoud

set_option maxHeartbeats 4000000 in
/-- A quiet `answerCheck`: the `with`'s type has no error type in it, and is the body's unless that
is `!` or `fresh` (then a fixed answer gives it). -/
theorem wa_qs_answerCheck {hi : Check.HandlerIface} {hn : String} {bty : CTy} {l : Nat} {t : St}
    (_hm : t.mute = 0) (hb : bty.hasErr = false) (ha : ∀ u, hi.answer = .fixed u → u.hasErr = false) :
    QS (Check.answerCheck hi hn bty l) t fun w _ =>
      w.hasErr = false ∧ (bty ≠ .never → bty ≠ .fresh → w = bty) := by
  unfold Check.answerCheck
  qs_tac
  all_goals first
    | exact ⟨hb, fun _ _ => rfl⟩
    | exact ⟨CTy.join_hasErr _ _ hb (ha _ ‹_›), fun h1 h2 => (wa_unfixed ‹_› h1 h2).elim⟩
    | exact ⟨hb, fun _ _ => trivial⟩

end KW.Refine
