module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Local amalgamation of OpenAI/math sources. Original notices follow.
public import OAI.Fused.W0255
public import OAI.Fused.W0209
public import OAI.Fused.W0249a
public import OAI.Fused.W0249b
public import OAI.Computability.BorderVNP.DiagonalCalendarStoredReportFactsAtOriginalInputs
public import OAI.Fused.W0178

@[expose] public section

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalReportSelection
section
/-! # The published writer selected by the earlier lookup reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta

set_option cleanup.letToHave false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-- Attach a native operation on a returned site to the actual site recovered
by the earlier lookup for that issued field. -/
meta def SignedCalendarAt.onEarlierReportedSite (operation : Name) : MetaM Expr :=
  SignedCalendarAt.withCheckedRouteOperands ``SignedCalendarAt.routeInputsOnOriginalReports fun inputs original => do
    let billed ← SignedCalendarAt.certifyOnCheckedCalendar operation inputs original
    let actual := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.routeReadbackOnOriginalReports) inputs
    withLocalDeclD `f (← SignedCalendarAt.nextIssuedInput billed) fun f => do
      let chosen ← SignedCalendarAt.selectIssuedSite actual billed f
      mkLambdaFVars #[f] (mkApp2 billed f chosen)

meta def earlierWriter := SignedCalendarAt.onEarlierReportedSite
  ``SignedCalendarAt.publishedWriterOnOriginalSelectionOfCandidates

local elab "writerOnEarlierReportedSite%" : term => do inferType (← earlierWriter)

/-- The original field and team have a published writer on the replayed site
selected by the given lookup reports. -/
abbrev SignedCalendarAt.PublishedWriterOnEarlierReports : Prop := writerOnEarlierReportedSite%

/-- Read this writer from the received lookup and the actual replay of the
field's assignment. -/
theorem SignedCalendarAt.publishedWriterAtEarlierReports : SignedCalendarAt.PublishedWriterOnEarlierReports := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← earlierWriter)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalReportPayment
section
/-! # The native paid report operation at an original lookup site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta

set_option cleanup.letToHave false
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

meta def selectObservedCharge := SignedCalendarAt.onEarlierReportedSite
  ``SignedCalendarAt.chargeReportAtOriginalSelection

-- The statement is exactly the type of the charged operation.
-- Build it once, together with its proof at the selected field.
run_cmd Lean.Elab.Command.liftTermElabM do
  let name := (← getCurrNamespace) ++ `SignedCalendarAt.chargeAtEarlierReportedSite
  let value ← instantiateMVars (← selectObservedCharge)
  let type ← instantiateMVars (← inferType value)
  if value.hasFVar || value.hasMVar || value.hasSorry || type.hasFVar || type.hasMVar then
    throwError "open site charge"
  let (type, value) := ShareCommon.shareCommon' (type,value)
  addDecl (.thmDecl {name, levelParams := [], type, value})
  addDocStringCore name "Feed the true selected frame and exterior of each returned field to its clock proof."

local elab "observedChargeStatement%" : term =>
  return (← getConstInfo ``SignedCalendarAt.chargeAtEarlierReportedSite).type

/-- The report operator on the physical field selected from this returned family. -/
abbrev SignedCalendarAt.ChargeAtEarlierReportedSite : Prop := observedChargeStatement%

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarChargeOnOriginalStoredReport
section
/-! # Paying the registered local request with its stored original report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.SignedCalendarAt

open Lean Meta RoutingISA.FragmentRows

set_option cleanup.letToHave false
set_option maxHeartbeats 21000000
set_option maxRecDepth 28000

private meta def payAtOriginalStoredReport : MetaM Expr :=
  withCheckedRouteOperands ``routeInputsOnOriginalReports fun inputs _ => do
    let stored := mkAppN (mkConst ``storedReportFactsAtOriginalInputs [.param `nativeIndex]) inputs
    let payer := mkAppN (← mkConstWithLevelParams ``chargeAtEarlierReportedSite) inputs
    let scanner := mkAppN (← mkConstWithLevelParams ``scanAtOriginalReportedInputs) inputs
    forallTelescopeReducing (← inferType stored) fun args _ => do
      let field := args[0]!
      let team := args[1]!
      let original := args.back!
      let (schema, enumeration) ← storedOriginalInputs original
      let some edges := schema.find? `E | throwError "missing original report edges"
      let some identifiers := schema.find? `I | throwError "missing original report identifiers"
      let some ports := schema.find? `P | throwError "missing original report ports"
      let facts := mkAppN stored args
      let layoutAndMarks := mkProj ``And 1 facts
      let scan := mkApp2 scanner field team
      let geometryAndControls := mkProj ``And 1 scan
      let charged := mkAppN (mkApp2 payer field team) #[
        edges, identifiers, ports, enumeration, mkProj ``Subtype 0 original,
        mkProj ``And 0 scan, mkProj ``And 0 facts, mkProj ``And 0 layoutAndMarks,
        mkProj ``And 1 layoutAndMarks, mkProj ``And 0 geometryAndControls, mkProj ``And 1 geometryAndControls]
      let some _ ← whnfUntil (← inferType charged) ``WriterPostRequest.Charge |
        throwError "the original report did not reach the registered native request"
      mkLambdaFVars args charged

open Lean.Elab.Term in
local elab "payAtOriginalStoredReport%" : term => payAtOriginalStoredReport

def retainLocalCharge {P : Prop} (h : P) : PSigma (fun p : Prop => p) := ⟨P,h⟩

-- Keep the dependent receipt together. Splitting its nested proof into
-- separate declarations makes each one check the entire report type again.
open Lean.Elab.Term in
run_cmd Lean.Elab.Command.liftTermElabM do
  let name := (← getCurrNamespace) ++ `originalStoredCharge
  let term ← elabTerm (← `(term| retainLocalCharge payAtOriginalStoredReport%)) none
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars term
  if value.hasFVar || value.hasMVar || value.hasSorry then
    throwError "incomplete original report"
  let type ← elabType (← `(term| PSigma (fun p : Prop => p)))
  let (type, value) := ShareCommon.shareCommon' (← instantiateMVars type, value)
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [`nativeIndex], type, value,
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })

/-- At every original issued field and team, the funded report returned at that
site pays the registered native writer's request. Its saved coordinates,
layout and marks accompany the geometry return and the 37 control words
read by the scanner at that field and team. -/
theorem chargeOnOriginalStoredReport.{nativeIndex} : originalStoredCharge.{nativeIndex}.1 :=
  originalStoredCharge.2

end Diagonal.SignedCalendarAt

end BorderVNP
end Computability
end OAI
end
