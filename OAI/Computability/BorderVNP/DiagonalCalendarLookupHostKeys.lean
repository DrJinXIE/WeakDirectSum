module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Modified for the MO-444412 build. Imports and compatibility changes are recorded in audit/.
public import OAI.Fused.W0252p0
public import OAI.Fused.W0234
public import OAI.Fused.W0163
public import OAI.Fused.W0167
public import OAI.Grouped.G068

@[expose] public section

/-! # Reading the occupied private and live placements on a selected report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Elab Term TeamContraction
private meta def inputPosition («fields» : Array Expr) (key : Name) : MetaM Nat := do
  let some pos ← «fields».findIdxM? (fun x => do return (← x.fvarId!.getUserName).eraseMacroScopes == key) |
    throwError "missing original calendar input {key}"
  return pos


private meta def fieldOn (application : Expr) (key : Name) : MetaM Expr := do
  let info ← getConstInfo application.getAppFn.constName!
  forallTelescope info.type fun parameters _ => do
    return application.getAppArgs[← inputPosition parameters key]!

meta def allRegisteredKeys : TermElabM Expr := do
  let lookup ← mkConstWithLevelParams ``SignedCalendarAt.frozenLookupAt
  let publication ← mkConstWithLevelParams ``SignedCalendarAt.frozenSelectedHostPublication
  forallTelescope (← inferType lookup) fun original _ => do
    let prototype := mkAppN lookup original
    let some model ← whnfUntil (← inferType prototype) ``PreparationFrame.SelectedLookupSites |
      throwError "expected the original lookup"
    let some planner ← whnfUntil (← fieldOn model `task) ``SignedCalendarAt.frozenPlannerTask |
      throwError "missing the original planner occupation"
    let oper := original[← inputPosition original `oper]!
    let routing ← mkProjection oper `routing
    let values := original[← inputPosition original `values]!
    let history := original[← inputPosition original `hist]!
    let entry := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenHostProgramEntry)
      (planner.getAppArgs ++ #[routing,values,history])
    let layout := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSites) planner.getAppArgs
    let bank ← mkProjection layout `publicWords
    let cal := mkAppN publication original
    forallBoundedTelescope (← inferType cal) (some 6) fun indices _ => do
      unless indices.size == 6 do throwError "expected all original host coordinates"
      let reached :=  mkAppN cal indices
      let site ← exprToSyntax indices[3]!
      let x ← exprToSyntax indices[4]!
      let u ← exprToSyntax indices[5]!
      let regs ← exprToSyntax (mkApp bank indices[5]!)
      let reader ← exprToSyntax entry
      withLetDecl `physicalOnOriginal (← inferType reached) reached fun physical => do
        let p ← exprToSyntax physical
        let epoch := mkIdent `epoch
        let written := mkIdent `published
        let middle := mkIdent `epochMemory
        let result ← elabTerm (← `(
          let recorded := (originalLookupSites% $site) $x $u
          issuedHostProgramOn% $reader $regs $p.2.2 (issuedField% $epoch:ident recorded)
            (issuedField% $written:ident recorded) (issuedField% $middle:ident recorded) $p.2.1)) none
        synthesizeSyntheticMVarsNoPostponing
        let result ← instantiateMVars result
        if result.hasMVar || result.hasSorry then throwError "incomplete native address proof"
        let point ← mkLetFVars #[physical] result (generalizeNondepLet := false)
        mkLambdaFVars (original ++ indices) point

def publish_DiagonalCalendarLookupHostKeys {P : Prop} (actual : P) : PSigma (fun p : Prop => p) := ⟨P,actual⟩

set_option cleanup.letToHave false in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
-- Check the report as one dependent pair so shared evidence is checked once.
open Lean Meta Elab Term in
run_cmd Lean.Elab.Command.liftTermElabM do
  let name := (← getCurrNamespace) ++ `completeKeys
  let ty ← elabType (← `(term| PSigma (fun p : Prop => p)))
  let native ← allRegisteredKeys
  let term := mkAppN (← mkConstWithLevelParams ``publish_DiagonalCalendarLookupHostKeys) #[← inferType native,native]
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars term
  if value.hasFVar || value.hasMVar || value.hasSorry then
    throwError "incomplete report"
  let (type, value) := ShareCommon.shareCommon' (← instantiateMVars ty, value)
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type, value,
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })

/-- At every registered selection of this actual numerical calendar, read the two occupied
placement tables, the original writer, and the machine's published memory. -/
theorem SignedCalendarAt.frozenSelectedHostKeys : completeKeys.1 := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign
      (mkProj ``PSigma 1 (← mkConstWithLevelParams ``completeKeys))
    Lean.Elab.Tactic.replaceMainGoal []

meta def keysAtInitialSelection : TermElabM Expr := do
  let lookup ← mkConstWithLevelParams ``SignedCalendarAt.frozenLookupAt
  let keys ← mkConstWithLevelParams ``SignedCalendarAt.frozenSelectedHostKeys
  forallTelescope (← inferType lookup) fun original _ => do
    let candidate := mkAppN lookup original
    let some model ← whnfUntil (← inferType candidate) ``PreparationFrame.SelectedLookupSites |
      throwError "missing the acquired initial lookup"
    let actual := mkAppN keys (original ++ #[← fieldOn model `wire,← fieldOn model `same,← fieldOn model `F,candidate])
    mkLambdaFVars original actual
set_option cleanup.letToHave false in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
-- Check the report as one dependent pair so shared evidence is checked once.
open Lean Meta Elab Term in
run_cmd Lean.Elab.Command.liftTermElabM do
  let name := (← getCurrNamespace) ++ `bareKeys
  let ty ← elabType (← `(term| PSigma (fun p : Prop => p)))
  let native ← keysAtInitialSelection
  let term := mkAppN (← mkConstWithLevelParams ``publish_DiagonalCalendarLookupHostKeys) #[← inferType native,native]
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars term
  if value.hasFVar || value.hasMVar || value.hasSorry then
    throwError "incomplete report"
  let (type, value) := ShareCommon.shareCommon' (← instantiateMVars ty, value)
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type, value,
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })

/-- Read these same tables directly on the frame acquired by the bare lookup. -/
theorem SignedCalendarAt.frozenLookupHostKeys : bareKeys.1 := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign
      (mkProj ``PSigma 1 (← mkConstWithLevelParams ``bareKeys))
    Lean.Elab.Tactic.replaceMainGoal []


end Diagonal

end BorderVNP
end Computability
end OAI
