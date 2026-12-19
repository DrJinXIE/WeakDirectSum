module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Modified for the MO-444412 build. Imports and compatibility changes are recorded in audit/.
public import OAI.Computability.BorderVNP.DiagonalOriginalStoredReportContext
public import OAI.Fused.W0220

@[expose] public section

/-! # The four coordinates of a stored report on the original inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta RoutingISA.Evaluator

theorem savedCoordinates {A B C W : Type*}
    (a : A) (b : B) (c : C) (w : W) (originalDecl : A)
    {packetLabel plannedLabel : B} {receiver plannedReceiver : C} {width plannedWidth : W}
    (registered : packetLabel = plannedLabel ∧ receiver = plannedReceiver ∧ width = plannedWidth)
    (declaration : a = originalDecl) (label : b = packetLabel) (recv : c = receiver)
    (incoming : w = width) :
    (a, b, c, w) = (originalDecl, plannedLabel, plannedReceiver, plannedWidth) :=
  Prod.ext declaration <| Prod.ext (label.trans registered.1) <|
    Prod.ext (recv.trans registered.2.1) (incoming.trans registered.2.2)

/-- Decode the actual route of this field, with the grid's own owner function. -/
private meta def recordedDeclaration (point : SignedCalendarAt.StoredReportPoint) : MetaM Expr := do
  let planner := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenPlannerTask) point.chart
  let cube ← mkProjection planner `cube
  let routing := mkProj ``Subtype 0 (mkProj ``Sigma 0 (mkProj ``Sigma 1 (mkProj ``Sigma 1 point.field)))
  let some routed ← whnfUntil (← inferType routing) ``Cube.Physical.NativeAssignments.Routed
    | throwError "expected the original field's routed assignment"
  let owners := routed.getAppArgs.back!
  let published ← mkAppM ``SignedPrep.routeBroadcast #[cube, owners, routing]
  return mkApp2 (← mkConstWithLevelParams ``SignedPrep.decodedBroadcast) cube (mkProj ``Subtype 0 published)

private meta def coordinateInputs (point : SignedCalendarAt.StoredReportPoint) : MetaM Expr := do
  let .forallE name target _ _ ← whnf point.payerType | throwError "expected the report coordinates"
  unless name.eraseMacroScopes == `coordinates do throwError "expected the coordinate input of the payer"
  let registered := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenPlannerReportCoordinates) point.history
  let «fields» ← #[`declaration, `label, `recv, `incoming].mapM (mkProjection point.report)
  let proof ← mkAppM ``savedCoordinates («fields» ++ #[← recordedDeclaration point, registered])
  forallBoundedTelescope (← inferType proof) (some 4) fun saved _ => do
    mkLambdaFVars saved (mkExpectedPropHint (mkAppN proof saved) target)

set_option maxRecDepth 20000
set_option maxHeartbeats 7400000
set_option cleanup.letToHave false

open Lean.Elab.Term in
local elab "originalStoredCoordinates%" : term => SignedCalendarAt.withStoredReportOnOriginalInputs coordinateInputs

def coordinateStatement {P : Prop} (h : P) : PSigma fun p : Prop => p := ⟨P, h⟩

-- Keep the dependent receipt together. Splitting its nested proof into
-- separate declarations makes each one check the entire report type again.
open Lean.Elab.Term in
run_cmd Lean.Elab.Command.liftTermElabM do
  let name := (← getCurrNamespace) ++ `originalStoredCoordinates
  let term ← elabTerm (← `(term| coordinateStatement originalStoredCoordinates%)) none
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars term
  if value.hasFVar || value.hasMVar || value.hasSorry then
    throwError "incomplete original report"
  let type ← elabType (← `(term| PSigma (fun p : Prop => p)))
  let (type, value) := ShareCommon.shareCommon' (← instantiateMVars type, value)
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type, value,
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })

/-- For every field and team on the original report inputs, the four saved equalities
give the payer its declaration, packet label, receiving cell and incoming row width. -/
theorem SignedCalendarAt.paidCoordinatesAtOriginalInputs : originalStoredCoordinates.1 :=
  originalStoredCoordinates.2

end Diagonal

end BorderVNP
end Computability
end OAI
