module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Local amalgamation of OpenAI/math sources. Original notices follow.
public import OAI.Fused.W0250Geometry
public import OAI.Fused.W0250Lookup
public import OAI.Fused.W0250Returned
public import OAI.Fused.W0250Window
public import OAI.Fused.W0250Writer
public import OAI.Fused.W0234
public import OAI.Fused.W0163
public import OAI.Grouped.G068
public import OAI.Fused.W0209
public import OAI.Fused.W0249a
public import OAI.Fused.W0242
public import OAI.Fused.W0227
public import OAI.Fused.W0220
public import OAI.Fused.W0203
public import OAI.Fused.W0231p2

@[expose] public section

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalFieldCanonicalEntry
section
/-! # The registered host directory on an original issued field -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term TeamContraction RoutingISA RoutingISA.Evaluator SignedPrep


private meta def parameter (xs : Array Expr) (name : Name) : MetaM Expr := do
  let some x ← xs.findM? (fun x => return (← x.fvarId!.getUserName) == name)
    | throwError "missing original calendar argument {name}"
  return x

private meta def argument_W0256b (application : Expr) (name : Name) : MetaM Expr := do
  let mut signature := (← getConstInfo application.getAppFn.constName!).type
  for value in application.getAppArgs do
    let .forallE binder _ body _ := signature | throwError "unexpected calendar argument"
    if binder == name then return value
    signature := body
  throwError "missing {name} on the original returned field"

private meta def readerOnHistory (inputs : Array Expr) (history : Expr) : MetaM Expr := do
  let operation := ``SignedCalendarAt.frozenHostProgramEntry
  let info ← getConstInfo operation
  let oper ← parameter inputs `oper
  let mut signature := info.type
  let mut args := #[]
  while signature.isForall do
    let key := signature.bindingName!
    let value ← if key == `grid || key == `routing then mkProjection oper key
      else if key == `hist then pure history
      else if signature.bindingInfo!.isInstImplicit then synthInstance (signature.bindingDomain!.instantiateRev args)
      else parameter inputs key
    args := args.push value
    if key == `hist then return mkAppN (mkConst operation (info.levelParams.map fun _ => Level.zero)) args
    signature := signature.bindingBody!
  throwError "expected the issuing reader at the original history"

set_option maxRecDepth 22000 in
set_option maxHeartbeats 22000000 in
private meta def entryOnSelectedGeometry : TermElabM Expr := do
  let geometry ← mkConstWithLevelParams ``SignedCalendarAt.registeredPhysicalOnOriginalSelection
  forallTelescopeReducing (← inferType geometry) fun inputs _ => do
    let field := inputs[inputs.size-3]!
    let selection := inputs[inputs.size-2]!
    let team := inputs.back!
    let valid ← parameter inputs `valid
    let owner := mkApp (← OAI.Computability.BorderVNP.Diagonal.serviceAt valid ``SignedCalendarAt.frozenIssuedOwnershipAtOriginalOfCandidates) field
    let some received ← whnfUntil (← inferType owner) ``PreparationFrame.ReturnedOwnershipAt |
      throwError "expected the field's original returned ownership"
    let exterior ← argument_W0256b received `origin
    let some visits ← whnfUntil (← argument_W0256b received `run) ``PinStart.ownedVisits |
      throwError "expected the original team's preparations"
    let starts ← argument_W0256b visits `S
    let bank ← exprToSyntax (← mkProjection (mkApp starts team) `pub)
    let chosen ← exprToSyntax selection
    let sites ← elabTerm (← `((originalLookupSites% $chosen))) none
    let site := mkAppN sites #[exterior,team]
    let epoch ← exprToSyntax (← mkProjection site `epoch)
    let published ← exprToSyntax (← mkProjection site `published)
    let memory ← exprToSyntax (← mkProjection site `epochMemory)
    let physical := mkProj ``And 0 (mkAppN geometry inputs)
    let stored := mkProj ``And 1 physical
    let packet ← exprToSyntax (mkProj ``And 0 stored)
    let pin ← exprToSyntax (mkProj ``And 1 stored)
    let hist := mkProj ``Sigma 0 (mkProj ``Sigma 1 field)
    let reader ← exprToSyntax (← readerOnHistory inputs hist)
    let entry ← elabTerm (← `(issuedHostProgramOn% $reader $bank $pin $epoch $published $memory $packet)) none
    mkLambdaFVars inputs entry

set_option maxRecDepth 22000 in
set_option maxHeartbeats 22000000 in
set_option cleanup.letToHave false in
open Lean Elab Command in
-- Retain the exact proposition of this proof as its first projection.
run_cmd liftTermElabM do
  let witness ← instantiateMVars (← entryOnSelectedGeometry)
  if witness.hasMVar || witness.hasFVar || witness.hasSorry then throwError "incomplete calendar entry"
  let stmt := mkSort .zero
  let family := mkLambda `p .default stmt (.bvar 0)
  let packed := mkAppN (mkConst ``PSigma.mk [.ofNat 1,.zero]) #[stmt, family, ← inferType witness, witness]
  let value := ShareCommon.shareCommon packed
  let type := ShareCommon.shareCommon (← inferType value)
  let name := `OAI.Computability.BorderVNP.Diagonal.originalHostDirectory
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type, value
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })

/-- On every original field, the selected team's native epochs publish the canonical
directory. Its slotted writer and its report-word conversion use that same middle
memory and the public operand of the originally prepared team. -/
theorem SignedCalendarAt.canonicalEntryOnOriginalSelection : originalHostDirectory.1 :=
  originalHostDirectory.2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarCanonicalEntryOnOriginalReports
section
/-! # The original canonical directory from the returned report family -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta

set_option cleanup.letToHave false
set_option maxRecDepth 22000
set_option maxHeartbeats 16000000

private meta def entriesOnOriginalReports : MetaM Expr :=
  SignedCalendarAt.withCheckedRouteOperands ``SignedCalendarAt.routeInputsOnOriginalReports fun inputs calibrated => do
    let entries ← SignedCalendarAt.certifyOnCheckedCalendar
      ``SignedCalendarAt.canonicalEntryOnOriginalSelection inputs calibrated
    let readback := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.routeReadbackOnOriginalReports) inputs
    withLocalDeclD `f (← SignedCalendarAt.nextIssuedInput entries) fun f => do
      let site ← SignedCalendarAt.selectIssuedSite readback entries f
      mkLambdaFVars #[f] (mkApp2 entries f site)

open Lean Elab Command in
-- Retain the exact proposition of this proof as its first projection.
run_cmd liftTermElabM do
  let witness ← instantiateMVars (← entriesOnOriginalReports)
  if witness.hasMVar || witness.hasFVar || witness.hasSorry then throwError "incomplete calendar entry"
  let stmt := mkSort .zero
  let family := mkLambda `p .default stmt (.bvar 0)
  let packed := mkAppN (mkConst ``PSigma.mk [.ofNat 1,.zero]) #[stmt, family, ← inferType witness, witness]
  let value := ShareCommon.shareCommon packed
  let type := ShareCommon.shareCommon (← inferType value)
  let name := `OAI.Computability.BorderVNP.Diagonal.originalEntries
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type, value
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })

/-- For every field and team of the original returned report family, the selected site's
native program publishes the canonical directory. Its slotted writer and report conversion
use the same middle memory and the public bank of the issuing processor. -/
theorem SignedCalendarAt.canonicalEntryOnOriginalReports : originalEntries.1 := originalEntries.2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalReportEmissionDomain
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Original compact sparse fields of the attained funded calendar report -/

namespace Diagonal

open Lean Meta
set_option maxRecDepth 8200
set_option maxHeartbeats 9000000

-- Retain the same native grid, pin and route checks in the emission
-- census. Its count function is the reader recorded by the checker.
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 18000 in
set_option cleanup.letToHave false in
open Lean Elab Command in
run_cmd liftTermElabM do
  let rows ← SignedCalendarAt.withCheckedRouteOperands ``SignedCalendarAt.routeInputsOnOriginalReports fun inputs args => do
    unless inputs.size == 52 && args.size == 53 do throwError "unexpected calendar operands"
    let counts := args[51]!
    unless counts.isLambda && counts.bindingBody!.isAppOf ``SignedCalendarAt.frozenFrameEntries &&
          counts.bindingBody!.appArg! == mkBVar 0 && !counts.bindingBody!.appFn!.hasLooseBVars do
      throwError "expected the count function of the original frame"
    return mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.AllOriginalEmissionOrdinals)
      (args.set! 51 counts.bindingBody!.appFn!)
  let value := ShareCommon.shareCommon (← instantiateMVars rows)
  if value.hasMVar || value.hasFVar || value.hasSorry then throwError "incomplete calendar emission"
  let type := ShareCommon.shareCommon (← inferType value)
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.OriginalReportEmissionRows
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type, value
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })
  addDocStringCore name "The funded cell ordinals and their original values on the reports of the registered reader."

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalReportFundingAtMarker
section
/-! # The physically funded reader on the reported field's original geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Elab Term RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyCellReports

set_option maxHeartbeats 12000000
set_option maxRecDepth 26000
set_option cleanup.letToHave false

/-- Select the certificate in the actual calibrated fuel argument, retaining
the checked route supplied by the original raw report family. -/
private meta def fundedAtOriginalChecks (inputs calibrated : Array Expr) : MetaM Expr := do
  let some oper ← inputs.findM? (fun x => return (← x.fvarId!.getUserName) == `oper)
    | throwError "missing the calibrated original execution"
  let .defnInfo body ← getConstInfo ``SignedCalendarAt.FundedEmissionReadback |
    throwError "expected the original funded readback type"
  let atFuel ← forallBoundedTelescope body.value (some (calibrated.size+1)) fun params _ => do
    let some i ← params.findIdxM? (fun x => return (← x.fvarId!.getUserName) == `funding)
      | throwError "missing the calendar's original funding field"
    return i
  let fuel ← mkProjection oper `funding
  return mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.fundedReturnedOrdinalReadout)
    (calibrated.extract 0 atFuel ++ #[fuel] ++ calibrated.extract atFuel calibrated.size)

private meta def originalReportRecord (reached : Expr) : MetaM Expr := do
  let mut witness := mkProj ``And 0 reached
  for _ in [0:2] do
    let some ex ← whnfUntil (← inferType witness) ``Exists | throwError "missing the issued bank and data word"
    witness := mkAppN (mkConst ``Classical.choose_spec ex.getAppFn.constLevels!) (ex.getAppArgs.push witness)
  let some ne ← whnfUntil (← inferType witness) ``Nonempty | throwError "missing the actual returned candidate"
  return mkAppN (mkConst ``Classical.choice ne.getAppFn.constLevels!) (ne.getAppArgs.push witness)

private meta def fundingAtSourceMarker : MetaM Expr :=
  SignedCalendarAt.withCheckedRouteOperands ``SignedCalendarAt.routeInputsOnOriginalReports fun inputs calibrated => do
    let checks := calibrated.back!
    let found := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.reportedCandidateOnOriginalReports) inputs
    let readback := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.routeReadbackOnOriginalReports) inputs
    let selection ← SignedCalendarAt.certifyOnCheckedCalendar ``SignedCalendarAt.canonicalEntryOnOriginalSelection inputs calibrated
    -- The writer takes the same route prefix through the selected pin.
    -- Keep the checker and drop only its explicit entry-count argument.
    let writerArgs := calibrated.pop.pop.push checks
    let writer := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenNativeWriterOnOriginal) writerArgs
    let paid ← fundedAtOriginalChecks inputs calibrated
    let outcome := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.OriginalReportEmissionRows) inputs
    forallBoundedTelescope outcome (some 5) fun issued _ => do
      let #[f, u, fit, cells, e] := issued | throwError "expected the original funded field, team, and emission"
      let attained := mkApp found f
      let record ← originalReportRecord attained
      let visit := mkProj ``And 1 attained
      let selected ← SignedCalendarAt.selectIssuedSite readback selection f
      let words := mkProj ``And 1 (mkProj ``And 1 (mkApp writer f))
      withLetDecl `actualOriginalReturn (← inferType record) record fun actual => do
        let value ← withLetDecl `originalFunding (← inferType paid) paid fun funded => do
          let result ← TermElabM.run' do
            let C ← exprToSyntax actual
            let atVisit ← exprToSyntax visit
            let team ← exprToSyntax u
            let receipt ← withoutErrToSorry <| elabTerm (← `(preparedOnAttainedOwner% $C $atVisit $team)) none
            synthesizeSyntheticMVarsNoPostponing
            let (seed, allocation) ← attainedOriginalReportOperands (← instantiateMVars receipt)
            let some allocated ← whnfUntil (← inferType allocation) ``ReportAllocation |
              throwError "expected the actual report bank"
            let some recType ← whnfUntil (← inferType actual) ``ReturnedCandidateReports |
              throwError "expected the registered returned candidate"
            let recInfo ← getConstInfo recType.getAppFn.constName!
            let sites ← forallBoundedTelescope recInfo.type (some recType.getAppNumArgs) fun bs _ => do
              let some i ← bs.findIdxM? (fun b => return (← b.fvarId!.getUserName) == `site)
                | throwError "missing its original site family"
              return recType.getAppArgs[i]!
            let ram ← mkAppM ``readings #[← mkProjection (mkApp sites u) `geometry]
            let atMarker := mkAppN funded #[f, u, allocated.getAppArgs[2]!, ram]
            let next ← whnf (← inferType atMarker)
            unless next.isForall && next.bindingName! == `marked do throwError "lost the original marker operand"
            withLocalDeclD `reportedMarker next.bindingDomain! fun marked => do
              let observed ← physicalReadOnOriginalReport funded f u actual visit selected words seed allocation marked fit cells e
              mkLambdaFVars #[marked] observed
          -- Keep the shared operands themselves in the proof. Their inferred
          -- types are large and need not be checked again as let annotations.
          return result.replaceFVar funded paid
        let original := value.replaceFVar actual record
        mkLambdaFVars issued original (generalizeNondepLet := false)

open Lean Elab Command in
run_cmd liftTermElabM do
  let source ← getConstInfo ``SignedCalendarAt.routeInputsOnOriginalReports
  let value := ShareCommon.shareCommon (← instantiateMVars (← fundingAtSourceMarker))
  if value.hasMVar || value.hasFVar || value.hasSorry then
    throwError "the funded read has an unresolved original field or emission"
  let target := ShareCommon.shareCommon (← instantiateMVars (← inferType value))
  unless ← isProp target do throwError "expected the funded read at the original geometry marker"
  let statement := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.OriginalMarkerFundingStatement
  let result := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.fundedReadAtOriginalReportMarker
  let levels := source.levelParams
  addDecl (forceExpose := true) (.defnDecl {
    name := statement
    levelParams := levels
    type := .sort .zero
    value := target
    hints := .abbrev
    safety := .safe
  })
  addDocStringCore statement "The native funded read of every emitted field, indexed by its returned geometry marker."
  addDecl (.thmDecl {
    name := result
    levelParams := levels
    -- Use the same checked marker type directly, sharing subterms with the read.
    type := target
    value := value
  })
  addDocStringCore result "The funded read at the original returned marker, with its native cell bank and observed cell owners."
  let some (.thmInfo _) := (← getEnv).toKernelEnv.find? result |
    throwError "missing the original funded read in the checked environment"

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalRequestFamily
section
/-! # The paid requests of the original reported route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta

set_option cleanup.letToHave false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

/-- Use the route returned by this lookup and the price of this execution to
read the precise family of field and team requests from the clock theorem. -/
private meta def requestsFromReportedRoute : MetaM Expr :=
  SignedCalendarAt.withCheckedRouteOperands ``SignedCalendarAt.routeInputsOnOriginalReports fun inputs native => do
    let some slot ← inputs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `oper)
      | throwError "expected the operative signed execution"
    let rate ← mkProjection inputs[slot]! `post
    let original := native.pop ++ #[rate, native.back!]
    let clock := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.allIssuedPostsOfRequests) original
    let .forallE _ paid _ _ ← whnf (← inferType clock)
      | throwError "expected the paid requests for the returned route"
    return paid

local elab "paidOriginalReportRequests%" : term => requestsFromReportedRoute

/-- Every actual issued field and team pays its source request on the calendar
obtained from these earlier lookup reports. -/
noncomputable abbrev SignedCalendarAt.PaidRequestsOnOriginalReports := paidOriginalReportRequests%

end Diagonal

end BorderVNP
end Computability
end OAI
end
