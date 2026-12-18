module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Local amalgamation of OpenAI/math sources. Original notices follow.
public import OAI.Fused.W0174
public import OAI.Fused.W0248b
public import OAI.Computability.BorderVNP.DiagonalCalendarPhysicalLookup
public import OAI.Fused.W0232
public import OAI.Fused.W0167
public import OAI.Fused.B0022
public import OAI.Fused.W0178
public import OAI.Fused.W0226
public import OAI.Grouped.G068
public import OAI.Fused.W0227

@[expose] public section

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarNativeOpeningRule
section
/-! # The native report-opening rule on a returned calendar lookup

The selected lookup fixes the physical writer, the shared frame and both finite
enumerations. The report test fixes every calendar operand of the opening rule.
Together they specialize it to one premise on the actual return history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta TeamContraction

private meta def openingHead (e : Expr) (n : Name) : MetaM Expr := do
  let some h ← whnfUntil e n | throwError "expected {n} in the current opening certificate"
  return h

/-- Recover the operands from the same reported test and the original checked
writer. The result is precisely the existing opening theorem on those two
records, awaiting its one native handler. -/
private meta def openingWithReturnedProjection (target picked : Expr) : MetaM Expr := do
  let actualTest ← openingHead target ``PreparationFrame.ReportTest
  let actualWriter ← openingHead (← inferType picked) ``PreparationFrame.WriterProjection
  let lemmaInfo ← getConstInfo ``PreparationFrame.ReportTest.opening_ofCanonical
  forallTelescope lemmaInfo.type fun inputs conclusion => do
    let names ← inputs.mapM fun p => p.fvarId!.getUserName
    let some j := names.idxOf? `picked | throwError "the native writer projection is missing"
    let test ← openingHead conclusion ``PreparationFrame.ReportTest
    let writer ← openingHead (← inferType inputs[j]!) ``PreparationFrame.WriterProjection
    unless names.back? == some `handle do throwError "expected the native opening handler"
    unless ← isDefEq test.getAppArgs.back! actualTest.getAppArgs.back! do
      throwError "the goal is not the opening stage"
    let mut proof := mkConst lemmaInfo.name actualTest.getAppFn.constLevels!
    for formal in inputs.pop do
      let value ← if formal == inputs[j]! then pure picked else if let some i := test.getAppArgs.idxOf? formal then
        pure actualTest.getAppArgs[i]!
      else if let some i := writer.getAppArgs.idxOf? formal then pure actualWriter.getAppArgs[i]!
      else throwError "could not read {(← formal.fvarId!.getUserName)} from the two source records"
      proof := mkApp proof value
    return proof

private meta def actualOpeningImplication : MetaM (Expr × Expr) := do
  let original ← getConstInfo ``SignedCalendarAt.frozenLookupAt
  let stage ← getConstInfo ``SignedCalendarAt.LookupReportOpeningAt
  forallTelescopeReducing original.type fun inputs _ => do
    let lookup := mkAppN (mkConst original.name (original.levelParams.map Level.param)) inputs
    let wanted := mkAppN (mkConst stage.name (stage.levelParams.map Level.param)) inputs
    let projection ← mkProjection lookup `projection
    let rule ← openingWithReturnedProjection wanted projection
    let .forallE name domain _ info := (← inferType rule).headBeta
      | throwError "no remaining handler for the actual report opening"
    let goal := mkForall name info domain wanted
    let proof := mkApp2 (mkConst ``id [.zero]) goal rule
    return (← mkForallFVars inputs goal, ← mkLambdaFVars inputs proof)


local elab "lookupOpeningImplicationType%" : term => do
  return (← actualOpeningImplication).1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
/-- The native handler of the returned writer implies the opening test of that calendar. -/
abbrev SignedCalendarAt.OriginalOpeningImplication : Prop := lookupOpeningImplicationType%

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
/-- Apply the canonical opening rule on each original physical lookup. -/
theorem SignedCalendarAt.originalOpeningImplication : SignedCalendarAt.OriginalOpeningImplication := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← actualOpeningImplication).2
    Lean.Elab.Tactic.replaceMainGoal []

private meta def ruleAtLookup (selected : Expr) : MetaM Expr := do
  let lookup ← openingHead selected ``SignedCalendarAt.frozenLookupAt
  let rule ← mkConstWithLevelParams ``SignedCalendarAt.originalOpeningImplication
  return mkAppN rule lookup.getAppArgs

/-- Specialize the checked opening rule with the arguments of the selected physical lookup. -/
elab "originalNativeOpeningRule% " selected:term:max : term => do
  ruleAtLookup (← Lean.Elab.Term.elabTerm selected none)

/-- The native handler required by the checked opening rule on these same physical inputs. -/
elab "originalNativeOpeningHandler% " selected:term:max : term => do
  let rule ← ruleAtLookup (← Lean.Elab.Term.elabTerm selected none)
  let .forallE _ input _ _ ← whnf (← inferType rule)
    | throwError "expected the native handler of the returned opening rule"
  return input

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarLookupReportTaskImage
section
/-! # The physical report compiler's inputs at the selected lookup site -/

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
attribute [local irreducible] stretch Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
  FieldProcessor.freeWidth Fintype.equivFin
set_option maxRecDepth 8200
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 4000

open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit
open JointHeader Routing RoutingISA.Evaluator.SignedPrep CellEntries
open Lean Meta Elab Term


-- Both image families and both placement families are indexed by this
-- same admission. Keep the original grid, history and chosen return.
private meta def withPhysicalLookup252 (k : Array Expr → Expr → TermElabM Expr) : TermElabM Expr := do
  let source ← mkConstWithLevelParams ``SignedCalendarAt.frozenLookupAt
  forallBoundedTelescope (← inferType source) (some 56) fun xs _ => do
    unless xs.size == 56 && (← xs[39]!.fvarId!.getUserName) == `oper &&
        (← xs[49]!.fvarId!.getUserName) == `values && (← xs[52]!.fvarId!.getUserName) == `hist &&
        (← xs[55]!.fvarId!.getUserName) == `allowed do
      throwError "expected the selected lookup through the admitted broadcast"
    k xs (mkAppN source xs)

private meta def lookupGrid252 (xs : Array Expr) : MetaM (Array Expr) := do
  return (xs.extract 0 49).set! 39 (← mkProjection xs[39]! `grid)

private meta def selectedField252 (native chosen : Expr) (field : Name) : Expr :=
  mkAppN (mkConst field native.getAppFn.constLevels!) (native.getAppArgs.push chosen)

private meta def selectedReturn252 (seen : Expr) : MetaM (Expr × Expr) := do
  let some ex ← whnfUntil (← inferType seen) ``Exists | throwError "missing recorded return"
  let applyChoice (op : Name) := mkAppN (mkConst op ex.getAppFn.constLevels!) (ex.getAppArgs.push seen)
  return (applyChoice ``Classical.choose, applyChoice ``Classical.choose_spec)

private meta def pairedLookup252 (wrapper : Name) (proof : Expr) : MetaM Expr := do
  return mkApp2 (mkConst wrapper) (← inferType proof) proof

private meta def saveLookup252 (name : Name) (term : Expr) (doc : String := "") : TermElabM Unit := do
  let value := ShareCommon.shareCommon (← instantiateMVars term)
  if value.hasFVar || value.hasMVar || value.hasSorry then throwError "incomplete lookup certificate"
  let type := ShareCommon.shareCommon (← inferType value)
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type, value
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })
  if !doc.isEmpty then addDocStringCore name doc

private meta def projectLookup252 (source name : Name) (doc : String) : TermElabM Unit := do
  let d ← mkConstWithLevelParams source
  let (type,value) ← forallTelescope (← inferType d) fun xs _ => do
    let packet := mkAppN d xs
    return (← mkForallFVars xs (mkProj ``PSigma 0 packet), ← mkLambdaFVars xs (mkProj ``PSigma 1 packet))
  addDecl (.thmDecl {name, levelParams := [], type, value})
  addDocStringCore name doc


def retainTaskImage {P : Prop} (proof : P) : PSigma (fun q : Prop => q) := ⟨P, proof⟩

-- The installed-return theorem already contains the encoded profile.
-- Read the positive fields and pin from this exact selected header.
private meta def imageOnReturn252 (xs : Array Expr) (chosen native : Expr) (replayed : Bool) : MetaM Expr := do
  let params := native.getAppArgs
  let some bits ← whnfUntil params[12]! ``PositiveFields.bits
    | throwError "missing the original encoded fields"
  let routing ← mkProjection xs[39]! `routing
  let rule := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenPlannerReportImageOnInstalledReturn)
    ((← lookupGrid252 xs) ++ #[routing,xs[49]!,xs[52]!,bits.getAppArgs.back!])
  let .forallE _ encoded _ _ ← whnf (← inferType rule) | throwError "missing encoded profile"
  let some eq ← whnfUntil encoded ``Eq | throwError "missing profile equality"
  let code ← mkEqRefl eq.getAppArgs[1]!
  let finish (wire team seen : Expr) : MetaM Expr := do
    let (ret,witness) ← selectedReturn252 seen
    let memory ← mkProjection (mkProj ``And 0 witness) `geometryMemory
    let some same ← whnfUntil (← inferType memory) ``Eq | throwError "missing memory equality"
    return mkAppN rule #[code,wire,team,params[17]!,ret,same.getAppArgs[1]!,memory]
  if !replayed then
    let reached := selectedField252 native chosen ``PreparationFrame.SelectedLookupSites.attained
    return ← forallBoundedTelescope (← inferType reached) (some 2) fun points _ => do
      let #[wire,u] := points | throwError "expected an exterior and team"
      mkLambdaFVars points (← finish wire u (mkAppN reached points))
  -- A replay has the same installed memory but its exterior must be
  -- transported back through the original equality of header widths.
  let stages := selectedField252 native chosen ``PreparationFrame.SelectedLookupSites.returnedSiteStages
  let layout := mkAppN (← mkConstWithLevelParams ``HeaderExterior.changeLayout)
    #[params[0]!,params[1]!,params[4]!,params[11]!,params[46]!,params[47]!,params[12]!]
  let frame := params[48]!
  let some family ← whnfUntil (← inferType frame) ``PreparationFrame | throwError "missing preparation frame"
  let a := family.getAppArgs
  let block := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenRouteBlock)
    (xs.extract 0 39 ++ xs.extract 42 49)
  let replay := mkAppN (mkConst ``PreparationFrame.replay family.getAppFn.constLevels!)
    (a.extract 0 13 ++ #[block] ++ a.extract 13 a.size ++ #[frame])
  forallBoundedTelescope (← inferType replay) (some 1) fun operands _ => do
    let anchor := mkProj ``Sigma 0 (mkAppN replay operands)
    let wire := mkApp (mkProj ``Equiv 1 layout) anchor
    let .forallE _ team _ _ ← whnf (← inferType (mkApp stages anchor)) | throwError "missing team"
    withLocalDeclD `u team fun u => do
      let seen := mkProj ``And 0 (mkApp2 stages anchor u)
      mkLambdaFVars (operands.push u) (← finish wire u seen)

private meta def lookupImage252 (replayed : Bool) : TermElabM Expr :=
  withPhysicalLookup252 fun xs chosen => do
    let some native ← whnfUntil (← inferType chosen) ``PreparationFrame.SelectedLookupSites
      | throwError "missing the returned lookup frame"
    let result ← imageOnReturn252 xs chosen native replayed
    let claim ← mkLambdaFVars (xs.extract 49 56) result
    let packet ← pairedLookup252 ``retainTaskImage claim
    mkLambdaFVars (xs.extract 0 49) packet

set_option cleanup.letToHave false in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 7400000 in
run_cmd Lean.Elab.Command.liftTermElabM do
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.sourceImagesAtLookup
  saveLookup252 name (← lookupImage252 false)
  projectLookup252 name `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenSourceReportTaskImage
    "Every native lookup retains the complete report descriptor on its own original return."

set_option cleanup.letToHave false in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
run_cmd Lean.Elab.Command.liftTermElabM do
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.replayedImagesAtLookup
  saveLookup252 name (← lookupImage252 true)
  projectLookup252 name `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenLookupReportTaskImage
    "The actual report input at the returned site of each replayed common frame."

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarPhysicalLookupPlacements
section
/-! # Private placement at all sites of the common physical lookup frame -/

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
attribute [local irreducible] Fintype.card Finset.univ stretch
attribute [local irreducible] Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
  FieldProcessor.freeWidth Fintype.equivFin
set_option maxRecDepth 8200
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 4000

open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit
open JointHeader Routing RoutingISA.Evaluator.SignedPrep CellEntries
open Lean Meta Elab Term


def lookupPlacementEvidence {p : Prop} (proof : p) : PSigma (fun q : Prop => q) :=
  ⟨p,proof⟩

-- Keep the selected site abstract until the two pointwise observations
-- have been assembled, just as in the physical placement rule.
private meta def physicalPlacement252 : TermElabM Expr :=
  withPhysicalLookup252 fun xs actual => do
    let some native ← whnfUntil (← inferType actual) ``PreparationFrame.SelectedLookupSites
      | throwError "expected a returned lookup frame"
    let some planner ← whnfUntil native.getAppArgs[13]! ``SignedCalendarAt.frozenPlannerTask
      | throwError "missing the calibrated planner task of the selected sites"
    let data ← planner.getAppArgs.mapM exprToSyntax
    let task ← `(@SignedCalendarAt.frozenPlannerTask $data*)
    let placements ← withLocalDeclD `chosen native fun chosen => do
      let sites := selectedField252 native chosen ``PreparationFrame.SelectedLookupSites.returnedSite
      let stages := selectedField252 native chosen ``PreparationFrame.SelectedLookupSites.returnedSiteStages
      let facts ← forallBoundedTelescope (← inferType sites) (some 2) fun points _ => do
        let #[_,team] := points | throwError "missing exterior or team"
        let site := mkAppN sites points
        let (_,received) ← selectedReturn252 (mkProj ``And 0 (mkAppN stages points))
        let mut pin := received
        for _ in [:4] do pin := mkProj ``And 1 pin
        let u ← exprToSyntax team
        let published ← exprToSyntax (mkProj ``And 0 pin)
        let onPin ← exprToSyntax (mkProj ``And 0 received)
        let reached ← exprToSyntax site
        let receipt ← withoutErrToSorry <| elabTerm
          (← `(issuedNativePlacement% $task $u $published $onPin $reached)) none
        synthesizeSyntheticMVarsNoPostponing
        mkLambdaFVars points (mkProj ``PLift 0 (← instantiateMVars receipt))
      mkLambdaFVars #[chosen] (← pairedLookup252 ``lookupPlacementEvidence facts)
    mkLambdaFVars xs (mkApp placements actual)

set_option cleanup.letToHave false in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 18000 in
run_cmd Lean.Elab.Command.liftTermElabM do
  saveLookup252 `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenLookupPlacements
    (← physicalPlacement252)
    "The placement, arena and private-image facts at every actual lookup exterior and team."

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarLookupExpectedPlacements
section
/-! # Native placement with the open arena at the actual geometry output address -/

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
attribute [local irreducible] Fintype.card Finset.univ stretch
attribute [local irreducible] Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
  FieldProcessor.freeWidth Fintype.equivFin
set_option maxRecDepth 8200
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 4000

open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit
open JointHeader Routing RoutingISA.Evaluator.SignedPrep CellEntries
open Lean Meta Elab Term


def issuedPlacementEvidence {p : Prop} (proof : p) : PSigma (fun q : Prop => q) :=
  ⟨p, proof⟩

-- Only the third field changes. Take its starting address from the saved
-- physical proof and retain the other witnesses at this same team.
private meta def expectedPlacement252 : TermElabM Expr :=
  withPhysicalLookup252 fun xs _ => do
    let saved := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenLookupPlacements) xs
    let placed := mkProj ``PSigma 1 saved
    let move := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.openRoomAtIssuedOrigin) (← lookupGrid252 xs)
    let facts ← forallBoundedTelescope (← inferType placed) (some 2) fun points _ => do
      unless points.size == 2 do throwError "missing placement exterior or team"
      let here := mkAppN placed points
      let tail := mkProj ``And 1 here
      let rest := mkProj ``And 1 tail
      let measured := mkProj ``And 0 rest
      let some room ← whnfUntil (← inferType measured) ``RoutingISA.SignedTaskArena.Layout.OpenRoom
        | throwError "missing the measured arena"
      let opened := mkApp2 move room.getAppArgs[1]! measured
      let pair (p q : Expr) : MetaM Expr := do
        return mkApp4 (mkConst ``And.intro) (← inferType p) (← inferType q) p q
      let done ← pair opened (mkProj ``And 1 rest)
      let joined ← pair (mkProj ``And 0 tail) done
      mkLambdaFVars points (← pair (mkProj ``And 0 here) joined)
    mkLambdaFVars xs (← pairedLookup252 ``issuedPlacementEvidence facts)

set_option cleanup.letToHave false in
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 18000 in
run_cmd Lean.Elab.Command.liftTermElabM do
  saveLookup252 `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenLookupExpectedPlacements
    (← expectedPlacement252)
    "At every returned lookup site the registered rows fit the arena formed from the actual geometry table's output address and the installed planner's marked depth."

end Diagonal

end BorderVNP
end Computability
end OAI
end
