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
public import OAI.Fused.W0206
public import OAI.Fused.B0357
public import OAI.Grouped.G073

@[expose] public section

/-! # Private layout capacity and routing header on the original report family -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term TeamContraction



set_option maxRecDepth 22000
set_option maxHeartbeats 22000000
set_option cleanup.letToHave false

private meta def indexedArguments (name : Name) (args : Array Expr) : MetaM (NameMap Expr) := do
  let mut signature := (← getConstInfo name).type
  let mut inputs : NameMap Expr := {}
  for value in args do
    let .forallE binder _ next _ := signature | throwError "unexpected argument to {name}"
    inputs := inputs.insert binder value
    signature := next
  return inputs

private meta def frameAt (inputs : NameMap Expr) (team : Expr) : MetaM Expr := do
  let name := ``SignedCalendarAt.frozenSites_frame
  let info ← getConstInfo name
  let mut signature := info.type
  let mut args := #[]
  while signature.isForall do
    let key := signature.bindingName!
    let value ← if key == `u then pure team
      else if signature.bindingInfo!.isInstImplicit then synthInstance (signature.bindingDomain!.instantiateRev args)
      else match inputs.find? key with
        | some argument => pure argument
        | none => throwError "missing frame coordinate {key}"
    args := args.push value
    signature := signature.bindingBody!
  return mkAppN (mkConst name (info.levelParams.map fun _ => Level.zero)) args

def recordSetup {claim : Prop} (proof : claim) : PSigma fun statement : Prop => statement :=
  ⟨claim, proof⟩

private meta def hostSetupOnReports : MetaM Expr :=
  SignedCalendarAt.withCheckedRouteOperands ``SignedCalendarAt.routeInputsOnOriginalReports fun inputs calibrated => do
    let geometry ← SignedCalendarAt.certifyOnCheckedCalendar
      ``SignedCalendarAt.registeredPhysicalOnOriginalSelection inputs calibrated
    let owners := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuedOwnershipAtOriginalOfCandidates) calibrated
    let readback := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.routeReadbackOnOriginalReports) inputs
    let coordinates ← indexedArguments ``SignedCalendarAt.FrozenRouteChecks calibrated
    let service ← withLocalDeclD `f (← SignedCalendarAt.nextIssuedInput geometry) fun f => do
      let selection ← SignedCalendarAt.selectIssuedSite readback geometry f
      let some selectedExpr ← whnfUntil (← inferType selection) ``PreparationFrame.SelectedLookupSites |
        throwError "expected the selected field's original sites"
      let some owner ← whnfUntil (← inferType (mkApp owners f)) ``PreparationFrame.ReturnedOwnershipAt |
        throwError "expected the original returned ownership"
      let ownerArgs ← indexedArguments ``PreparationFrame.ReturnedOwnershipAt owner.getAppArgs
      let some exterior := ownerArgs.find? `origin | throwError "missing the original returned exterior"
      let placed := mkApp2 geometry f selection
      withLocalDeclD `t (← SignedCalendarAt.nextIssuedInput placed) fun team => do
        let physical := mkProj ``And 0 (mkApp placed team)
        let header := mkProj ``And 0 physical
        let pin := mkProj ``And 1 (mkProj ``And 1 physical)
        let site := OAI.Computability.BorderVNP.Diagonal.selectedStage selectedExpr selection exterior team ``PreparationFrame.SelectedLookupSites.returnedSite
        let result ← TermElabM.run' do
          let returned ← OAI.Computability.BorderVNP.Diagonal.slottedReturn pin site
          let fits := mkProj ``And 0 (mkProj ``And 1 returned)
          let common ← OAI.Computability.BorderVNP.Diagonal.startupHeader (← frameAt coordinates team) header
          return mkAppN (mkConst ``And.intro) #[← inferType fits, ← inferType common, fits, common]
        mkLambdaFVars #[f, team] result
    return mkAppN (mkConst ``recordSetup) #[← inferType service, service]

-- Keep the evidence and its dependent type in a single declaration so that
-- repeated occurrences of the report parameters can share the same terms.
run_cmd Lean.Elab.Command.liftTermElabM do
  let name := (← getCurrNamespace) ++ `SignedCalendarAt.hostSetupOnOriginalReports
  let value ← instantiateMVars (← hostSetupOnReports)
  let type ← instantiateMVars (← inferType value)
  if value.hasMVar || value.hasFVar || value.hasSorry || type.hasMVar || type.hasFVar then
    throwError "incomplete report"
  let (type, value) := ShareCommon.shareCommon' (type, value)
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type, value,
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })
  addDocStringCore name "Each issued field and team has room for the private layout in its reached geometry. Its routing header uses the actual startup frame, as required by the host-source reader."

end Diagonal

end BorderVNP
end Computability
end OAI
