module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Modified for the MO-444412 build. Imports and compatibility changes are recorded in audit/.
public import OAI.Fused.W0249a
public import OAI.Fused.W0230

@[expose] public section

/-! # The native geometry on the original reported prefixes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

set_option maxRecDepth 22000
set_option maxHeartbeats 16000000
set_option cleanup.letToHave false

local elab "geometryOnOriginalReports%" : term =>
  SignedCalendarAt.geometryOnCandidateFields ``SignedCalendarAt.reportedCandidateOnOriginalReports

-- Check the report as one dependent pair so shared evidence is checked once.
open Lean Meta Elab Term in
run_cmd Lean.Elab.Command.liftTermElabM do
  let name := (← getCurrNamespace) ++ `originalReportGeometryFields
  let ty ← elabType (← `(term| PSigma (fun p : Prop => p)))
  let term ← elabTerm (← `(term| ⟨_,geometryOnOriginalReports%⟩)) (some ty)
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars term
  if value.hasFVar || value.hasMVar || value.hasSorry then
    throwError "incomplete report"
  let (type, value) := ShareCommon.shareCommon' (← instantiateMVars ty, value)
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type, value,
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })

/-- For each originally reported field and team, the native signed reporter
retains the network's cable rows, its supplied width at every cell, and the
bank address chosen for that cell. -/
theorem SignedCalendarAt.reportGeometryOnOriginalReports : originalReportGeometryFields.1 :=
  originalReportGeometryFields.2

end Diagonal

end BorderVNP
end Computability
end OAI
