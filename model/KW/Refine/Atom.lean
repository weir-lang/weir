/-
The atom tables of the action tactics (`fr_tac`, `in_tac`, `no_tac`, `mut_tac`, `qs_tac`): a
registered lemma is filed under its tactic family and the head constant of the action it is about,
so `atom f` at a goal tries only the lemmas about the goal's action, newest first.
-/
module

public meta import Lean.Elab.Tactic

@[expose] public section

namespace KW.Refine.Atom
open Lean Meta Elab Tactic

structure Entry where
  family : Name
  /-- The head constant of the lemma's action. -/
  head : Name
  lem : Name
  /-- The lemma must close the goal (as `exact`), not leave its premises. -/
  close : Bool
  deriving Inhabited

abbrev Table := Std.HashMap (Name × Name) (Array (Name × Bool))

meta initialize ext : SimpleScopedEnvExtension Entry Table ←
  registerSimpleScopedEnvExtension {
    addEntry := fun t e =>
      t.insert (e.family, e.head) ((t.getD (e.family, e.head) #[]).push (e.lem, e.close))
    initial := {} }

/-- The action of an action predicate (`Fr m`, `PS p m Q`, `QS m s P`, …): its first argument of
type `StateT _ _ _`. -/
meta def action? (prop : Expr) : MetaM (Option Expr) := do
  for a in prop.getAppArgs do
    if (← whnfR (← inferType a)).isAppOf ``StateT then return some a
  return none

meta def head? (m : Expr) : Option Name := m.consumeMData.headBeta.getAppFn.constName?

/-- `atom_register f n`: files lemma `n` in family `f` under its action's head; with `close` it
applies only where it leaves no goal (as `exact n ..`). -/
elab "atom_register " fam:ident n:ident close:(&" close")? : command =>
  Command.liftTermElabM do
    let c ← realizeGlobalConstNoOverloadWithInfo n
    let head ← forallTelescope (← getConstVal c).type fun _ concl => do
      let some m ← action? concl | throwError "atom_register: {c} states no action predicate"
      let some h := head? m | throwError "atom_register: {c}'s action has no head constant"
      return h
    ext.add { family := fam.getId.eraseMacroScopes, head, lem := c, close := close.isSome }

/-- Applies the newest lemma of family `f` about the goal's action that unifies. -/
elab "atom " fam:ident : tactic => do
  let g ← getMainGoal
  let some m ← action? (← instantiateMVars (← g.getType)) | throwError "atom: no action"
  let some h := head? m | throwError "atom: the action has no head constant"
  let f := fam.getId.eraseMacroScopes
  for (l, close) in ((ext.getState (← getEnv)).getD (f, h) #[]).reverse do
    let s ← saveState
    try
      let gs ← g.apply (← mkConstWithFreshMVarLevels l)
      if close && !gs.isEmpty then throwError "atom: goals remain"
      replaceMainGoal gs
      return
    catch _ => s.restore
  throwError "atom: no {f} lemma about {h}"

end KW.Refine.Atom
