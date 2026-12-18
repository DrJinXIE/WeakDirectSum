module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Local amalgamation of OpenAI/math sources. Original notices follow.
public import OAI.Fused.W0255
public import OAI.Fused.W0257p1
public import OAI.Fused.W0168
public import OAI.Fused.W0253
public import OAI.Fused.W0254

@[expose] public section

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarLookupReportArguments
section
/-! # Argument launch on every report of the calibrated native lookup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open Diagonal.ExternalSew GridHosts
open scoped Classical BorderVNP.Epoch.Cube


open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
attribute [local instance] portFintype
attribute [local irreducible] Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
  FieldProcessor.freeWidth Fintype.equivFin
set_option maxRecDepth 8200
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 4000

open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.History.Native
open Packing.RoutingOutputs DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory
open Lean Meta Elab Term

set_option cleanup.letToHave false
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000

/-- Use the proof of the prepared emission as the source of the common parameters.
The header bound follows chargeFit. The report predicates omit just that bound. -/
private meta def withReportArguments (mode : Name) (body : Option Syntax) : TermElabM Expr := do
  let c ← getConstInfo ``SignedCalendarAt.frozenLookupBeforeEmission
  forallBoundedTelescope c.type (some 60) fun xs _ => do
    unless xs.size == 60 && (← xs[50]!.fvarId!.getUserName) == `values &&
        (← xs.back!.fvarId!.getUserName) == `opening do
      throwError "expected a calibrated calendar, lookup and opening"
    let plain := xs.extract 0 49 ++ xs.extract 50 57
    let result (args : Array Expr) (target : Expr) : TermElabM Expr := do
      match body with
      | none => mkForallFVars args target
      | some proof =>
        let value ← elabTerm proof (some target)
        synthesizeSyntheticMVarsNoPostponing
        let term ← mkLambdaFVars args (← instantiateMVars value)
        if term.hasFVar || term.hasMVar || term.hasSorry then throwError "incomplete lookup proof"
        return ShareCommon.shareCommon term
    let argument := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.LookupReportArgumentsAt) plain
    let reports := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.LookupReportsAt) plain
    let delivery := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.LookupBundleDeliveryAt) plain
    match mode with
    | `launch => withLocalDeclD `delivered delivery fun d => result (xs.push d) argument
    | `assemble =>
      withLocalDeclD `openingProof (← inferType xs.back!) fun opened =>
        withLocalDeclD `originals delivery fun delivered =>
          withLocalDeclD `privateArgs argument fun args =>
            result (xs.extract 0 49 ++ xs.extract 50 59 ++ #[opened,delivered,args]) reports
    | `observed => result (xs.extract 0 57) reports
    | _ => throwError "unknown report theorem"

/-- Generate a closed theorem from the same binder list as the calibration.
The kernel checks the proof against the separately constructed report predicate. -/
local elab "calibrated_report " target:ident mode:ident doc:str " => " p:term : command =>
  Lean.Elab.Command.liftTermElabM do
    let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt ++ target.getId
    let type ← withReportArguments mode.getId none
    let value ← withReportArguments mode.getId (some p)
    let (type, value) := ShareCommon.shareCommon' (type, value)
    addDecl (.thmDecl { name, levelParams := [], type, value })
    addDocStringCore name doc.getString

calibrated_report frozenLookupReportArguments launch
    "Every received report launches the private argument with the actual sparse emission." =>
  let prepared := cal.frozenLookupBeforeEmission oper qpos position chart reader chargeFit values h i hist claim
    raw allowed publication capacity opening
  let provider := cal.frozenLookupArgumentEmission oper qpos position chart reader chargeFit values h i hist claim
    raw allowed publication capacity opening delivered
  finishOriginalReportArguments% prepared with provider

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarLookupReports
open Lean Meta Elab Term in
/-- Retain the frame's fully observed type parameters in the five component proofs. -/
local elab "reportsFromObservations%" pubEvidence:term:max capEvidence:term:max openEvidence:term:max
    deliveryEvidence:term:max launchEvidence:term:max : term <= goal => do
  let targetName := ``PreparationFrame.CandidateReportsOnReplay
  let theoremName := ``PreparationFrame.candidateReportsOnReplay_ofTests
  let some reached ← whnfUntil goal targetName | throwError "expected a returned frame"
  let known ← #[pubEvidence,capEvidence,openEvidence,deliveryEvidence,launchEvidence].mapM (fun source => elabTerm source none)
  let c ← getConstInfo theoremName
  forallTelescope c.type fun ps result => do
    let some formal ← whnfUntil result targetName | throwError "expected the five reports' joint frame"
    let levels := c.levelParams.map fun n =>
      (formal.getAppFn.constLevels!.zip reached.getAppFn.constLevels!).lookup (.param n)
    if levels.any Option.isNone then throwError "missing a frame universe"
    let mut data : Std.HashMap FVarId Expr := {}
    for p in formal.getAppArgs, e in reached.getAppArgs do
      if p.isFVar then data := data.insert p.fvarId! e
    let mut assembled := Lean.mkConst theoremName (levels.filterMap id)
    for p in ps.extract 0 (ps.size - known.size) do
      let some op := data[p.fvarId!]? | throwError "missing real frame operand {←p.fvarId!.getUserName}"
      assembled := mkApp assembled op
    return mkAppN assembled known

calibrated_report lookupReports_of_tests assemble
    "Combine publication, capacity, opening, delivery and private launch in one report." =>
  reportsFromObservations% publication capacity openingProof originals privateArgs

calibrated_report frozenLookupReports observed
    "The selected lookup reads the original reports and launches their private arguments." =>
  let publication := cal.frozenLookupReportPublication oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let capacity := cal.frozenLookupReportCapacity oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let opened := cal.frozenLookupReportOpening oper qpos position chart reader chargeFit values h i hist claim raw allowed publication capacity
  let delivered := cal.frozenLookupBundleDelivery oper qpos position chart reader chargeFit values h i hist claim raw allowed publication capacity opened
  let launched := cal.frozenLookupReportArguments oper qpos position chart reader chargeFit values h i hist claim raw allowed publication capacity opened delivered
  cal.lookupReports_of_tests oper qpos position chart reader chargeFit values h i hist claim raw allowed
    publication capacity opened delivered launched

end Diagonal

end BorderVNP
end Computability
end OAI
end
