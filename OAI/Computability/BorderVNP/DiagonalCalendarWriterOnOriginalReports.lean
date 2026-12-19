module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Modified for the MO-444412 build. Imports and compatibility changes are recorded in audit/.
public import OAI.Fused.W0250Geometry
public import OAI.Fused.W0250Lookup
public import OAI.Fused.W0250Returned
public import OAI.Fused.W0250Window
public import OAI.Fused.W0250Writer
public import OAI.Fused.W0209
public import OAI.Fused.W0249a

@[expose] public section

/-! # The issued writers of an original report family -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta

set_option cleanup.letToHave false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

private meta def writerAtReportedSites : MetaM Expr :=
  SignedCalendarAt.withCheckedRouteOperands ``SignedCalendarAt.routeInputsOnOriginalReports fun inputs calibrated => do
    let certificate ← SignedCalendarAt.certifyOnCheckedCalendar
      ``SignedCalendarAt.writerOnOriginalSelection inputs calibrated
    let readback := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.routeReadbackOnOriginalReports) inputs
    withLocalDeclD `f (← SignedCalendarAt.nextIssuedInput certificate) fun f => do
      let selected ← SignedCalendarAt.selectIssuedSite readback certificate f
      mkLambdaFVars #[f] (mkApp2 certificate f selected)

local elab "originalReportWriter%" : term => writerAtReportedSites

-- Check the report as one dependent pair so shared evidence is checked once.
open Lean Meta Elab Term in
run_cmd Lean.Elab.Command.liftTermElabM do
  let name := (← getCurrNamespace) ++ `writersOnReports
  let ty ← elabType (← `(term| PSigma (fun p : Prop => p)))
  let term ← elabTerm (← `(term| ⟨_, originalReportWriter%⟩)) (some ty)
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars term
  if value.hasFVar || value.hasMVar || value.hasSorry then
    throwError "incomplete report"
  let (type, value) := ShareCommon.shareCommon' (← instantiateMVars ty, value)
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type, value,
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })

/-- For each original report family the issued field determines a site on its
admitted frame. The native writer uses the site's placement arrays and the
original team's owned return retains its published RAM. -/
theorem SignedCalendarAt.writerOnOriginalReports : writersOnReports.1 := writersOnReports.2

end Diagonal

end BorderVNP
end Computability
end OAI
