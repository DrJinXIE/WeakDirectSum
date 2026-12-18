module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Modified for the MO-444412 build. Imports and compatibility changes are recorded in audit/.
public import OAI.Fused.W0249b
public import OAI.Computability.BorderVNP.DiagonalCalendarHostSetupOnOriginalReports
public import OAI.Fused.W0233
public import OAI.Fused.W0223HostWords
public import OAI.Fused.W0249a
public import OAI.Fused.W0220

@[expose] public section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Host words on the original reports of a signed calendar -/

namespace Diagonal

open Lean Meta Elab Term Command

-- Read the source on the original writer retained by this same checked
-- family. The entry-count function is the penultimate calibrated argument;
-- the original writer uses that frame with the route checks supplied last.
set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
set_option cleanup.letToHave false

private meta def reportedHostSource : MetaM Expr :=
  SignedCalendarAt.withCheckedRouteOperands ``SignedCalendarAt.routeInputsOnOriginalReports fun inputs calibrated => do
    unless inputs.size == 52 && calibrated.size == 53 do
      throwError "expected the checked calendar through the report family"
    let fixedInputs := calibrated.extract 0 51
    let counts := calibrated[51]!
    let checks := calibrated.back!
    unless counts.isLambda && counts.bindingBody!.isAppOf ``SignedCalendarAt.frozenFrameEntries &&
        counts.bindingBody!.appArg! == mkBVar 0 && !counts.bindingBody!.appFn!.hasLooseBVars do
      throwError "expected entry counts from the calibrated frame"
    let claim := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.OriginalOwnedHostWords)
      (fixedInputs ++ #[counts.bindingBody!.appFn!, checks])
    let finish := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenHostSourceFromOriginalWriter)
      (fixedInputs.push checks)
    let captured := mkProj ``PSigma 1
      (mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.hostAtHistoryOnOriginalReports) inputs)
    let setup := mkProj ``PSigma 1
      (mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.hostSetupOnOriginalReports) inputs)
    let service ← forallBoundedTelescope (← inferType finish) (some 1) fun fs remaining => do
      unless fs.size == 1 do throwError "missing original field"
      let f := fs[0]!
      let read := mkApp captured f
      let atTeam := mkApp setup f
      let (fits,heads) ← forallBoundedTelescope (← inferType atTeam) (some 1) fun us _ => do
        unless us.size == 1 do throwError "missing original team"
        let state := mkApp atTeam us[0]!
        return (← mkLambdaFVars us (mkProj ``And 0 state), ← mkLambdaFVars us (mkProj ``And 1 state))
      let .forallE _ continuation _ _ ← whnf remaining
        | throwError "missing original writer continuation"
      let callback ← forallBoundedTelescope continuation (some 12) fun observations _ => do
        unless observations.size == 12 do throwError "expected the twelve writer observations"
        mkLambdaFVars observations (mkAppN read (observations ++ #[fits,heads]))
      mkLambdaFVars fs (mkApp2 finish f callback)
    return mkApp2 (mkConst ``PLift.up [.zero]) claim service

run_cmd liftTermElabM do
  let value := ShareCommon.shareCommon (← instantiateMVars (← reportedHostSource))
  let type := ShareCommon.shareCommon (← inferType value)
  if value.hasFVar || value.hasMVar || value.hasSorry then throwError "incomplete original host reading"
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.fundedHostSourceOnOriginalReports
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type, value
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })
  addDocStringCore name "Reconstruct the routed host words from the same chosen candidate and its full original writer. The report publication, capacity and opening all belong to that return."

end Diagonal

end BorderVNP
end Computability
end OAI
