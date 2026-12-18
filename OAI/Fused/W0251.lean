module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Local amalgamation of OpenAI/math sources. Original notices follow.
public import OAI.Computability.BorderVNP.DiagonalCalendarPhysicalLookup
public import OAI.Fused.W0230
public import OAI.Grouped.G068
public import OAI.Fused.W0167
public import OAI.Fused.W0248b
public import OAI.Grouped.G072
public import OAI.Grouped.G001
public import OAI.Fused.W0178
public import OAI.Fused.B0022
public import OAI.Fused.W0220
public import OAI.Computability.BorderVNP.DiagonalCalendarLookupPacketLabels
public import OAI.Grouped.G065
public import OAI.Fused.W0174
public import OAI.Grouped.G064
public import OAI.Fused.W0180
public import OAI.Fused.W0234
public import OAI.Fused.W0216
public import OAI.Fused.W0219
public import OAI.Fused.W0224
public import OAI.Fused.W0218
public import OAI.Fused.W0210
public import OAI.Fused.W0223

@[expose] public section


namespace OAI.Computability.BorderVNP.Diagonal
open Lean Meta Elab Term
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

-- Use the same lookup telescope for all evidence on the selected sites.
-- Extending this telescope only introduces the report witnesses actually
-- needed in that section.
private meta def buildLookupEvidence (mode : Name) (body : Syntax) : TermElabM Expr := do
  let lookup ← mkConstWithLevelParams ``SignedCalendarAt.frozenLookupAt
  forallBoundedTelescope (← inferType lookup) (some 56) fun xs _ => do
    let finish (args : Array Expr) := do
      let value ← elabTerm body none
      synthesizeSyntheticMVarsNoPostponing
      mkLambdaFVars args (← instantiateMVars value)
    if mode == `opening then
      let p := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.LookupReportPublicationAt) xs
      let c := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.LookupReportCapacityAt) xs
      let o := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.LookupReportOpeningAt) xs
      withLocalDeclD `publication p fun pub =>
        withLocalDeclD `capacity c fun cap =>
          withLocalDeclD `opened o fun op => finish (xs ++ #[pub,cap,op])
    else if mode == `delivery then
      let d := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.LookupBundleDeliveryAt) xs
      withLocalDeclD `deliveryAt d fun delivered => finish (xs.push delivered)
    else if mode == `site then finish xs
    else throwError "unexpected lookup mode"

private meta def saveLookupValue (name : Name) (term : Expr) : TermElabM Unit := do
  let value := ShareCommon.shareCommon term
  if value.hasFVar || value.hasMVar || value.hasSorry then throwError "incomplete lookup evidence"
  let type := ShareCommon.shareCommon (← inferType value)
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type, value
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })

private meta def saveLookupProof (source name : Name) (claim : Option Name) (doc : String) :
    TermElabM Unit := do
  let c ← mkConstWithLevelParams source
  let (type,value) ← forallTelescope (← inferType c) fun xs _ => do
    let packet := mkAppN c xs
    let result := match claim with
      | some predicate => mkAppN (mkConst predicate) xs
      | none => mkProj ``PSigma 0 packet
    return (← mkForallFVars xs result,← mkLambdaFVars xs (mkProj ``PSigma 1 packet))
  addDecl (.thmDecl {name, levelParams := [], type, value})
  addDocStringCore name doc

end OAI.Computability.BorderVNP.Diagonal

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarLookupFragmentGeometry
section
/-! # The original gate dimensions at an attained lookup of the calendar -/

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
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit
open JointHeader Routing RoutingISA.Evaluator.SignedPrep CellEntries
open Packing.RoutingOutputs RoutingISA.SignedTaskArena GeometryFrameEncoding
open VPVNP.VerifierNetwork BorderVNP.PackedHistoryCircuit

set_option cleanup.letToHave false
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000

theorem geometryAtPlanner {physical planner : SignedTaskArena.Layout}
    {fresh expected origin profile gates outputs width source frame entries live : ℕ} {words : ℕ → ℕ}
    (same : physical=planner) (atFrame : source=frame)
    (recorded : fresh=expected ∧ origin=Allocation.dest expected profile gates outputs width ∧
      TerminalCells.signedGridOutputCount physical.cube.cables physical.cube.cells entries live 37 0≤outputs ∧
      Header source origin physical.cube.cables physical.cube.cells entries words) :
    fresh=expected ∧ origin=Allocation.dest fresh profile gates outputs width ∧
      TerminalCells.signedGridOutputCount planner.cube.cables planner.cube.cells entries live 37 0≤outputs ∧
      Header frame origin planner.cube.cables planner.cube.cells entries words := by
  obtain ⟨actual,destination,room,stored⟩ := recorded
  subst planner
  exact ⟨actual,destination.trans (congrArg (fun start => Allocation.dest start profile gates outputs width) actual.symm),
    room,(congrArg (fun base => Header base origin physical.cube.cables physical.cube.cells entries words) atFrame).mp stored⟩

def storeOriginalGeometry {P : Prop} (proof : P) : PSigma (fun Q : Prop => Q) := ⟨P,proof⟩

open Lean Meta Elab Term in
-- Preserve the exact exterior, team, emitted fields and memory in the returned proof.
private meta def makeRecordedGeometry (s aligned : Expr) (head : TSyntax `term) : TermElabM Expr := do
  let selected ← exprToSyntax s
  let siteFn ← elabTerm (← `(originalLookupSites% $selected)) none
  let stageFn ← elabTerm (← `(originalLookupStages% $selected)) none
  forallBoundedTelescope (← inferType siteFn) (some 2) fun coordinates _ => do
    let site := mkAppN siteFn coordinates
    let visited := mkAppN stageFn coordinates
    let visitedStx ← exprToSyntax visited
    let returned ← elabTerm (← `(($visitedStx).1.choose_spec)) none
    -- The selected stages give the same site's successful return and boot residence.
    let retStx ← exprToSyntax returned
    let held ← elabTerm (← `(($retStx).2.2.2.1)) none
    let onReturn ← elabTerm (← `(($retStx).1)) none
    let team ← exprToSyntax coordinates[1]!
    let heldStx ← exprToSyntax held
    let siteStx ← exprToSyntax site
    let onStx ← exprToSyntax onReturn
    let fact ← elabTerm (← `(emissionOnOriginal% $head, $team, $heldStx, $siteStx, $onStx)) none
    let anchor ← mkProjection site `origin
    let loc ← exprToSyntax anchor
    let alignStx ← exprToSyntax aligned
    let raw ← exprToSyntax fact
    let point ← elabTerm (← `(geometryAtPlanner $alignStx $loc $raw)) none
    let point ← instantiateMVars point
    let answer ← mkLambdaFVars coordinates point
    let shape ← inferType answer
    return mkAppN (mkConst ``storeOriginalGeometry) #[shape,answer]

open Lean Elab Term in
local elab (name := originalGeometryTerm) "originalGeometryTerm% " lookup:term "," layouts:term "," emission:term : term => do
  makeRecordedGeometry (← elabTerm lookup none) (← elabTerm layouts none) emission


open Lean Meta Elab Term Command
local elab "declare_lookupFragmentGeometry " body:term : command => liftTermElabM do
  let value ← buildLookupEvidence `site body
  saveLookupValue `OAI.Computability.BorderVNP.Diagonal.lookupFragmentGeometry value

declare_lookupFragmentGeometry
  originalGeometryTerm% (cal.frozenLookupAt oper qpos position chart reader chargeFit values h i hist claim raw allowed),
    ((cal.frozenEarlyTask oper.grid qpos position chart reader chargeFit).symm.trans
      (cal.frozenPlannerTask_eq oper.grid qpos position chart reader chargeFit)),
    (cal.frozenCandidateEmissionInputs oper.grid qpos position chart reader chargeFit oper.routing)


local elab "lookupFragmentGeometryPredicate%" : term => do
  let c ← mkConstWithLevelParams ``lookupFragmentGeometry
  forallTelescope (← inferType c) fun xs _ =>
    mkLambdaFVars xs (mkProj ``PSigma 0 (mkAppN c xs))

/-- Gate count, table origin and routing header at each candidate of this lookup. -/
noncomputable abbrev SignedCalendarAt.LookupFragmentGeometryAt := lookupFragmentGeometryPredicate%

run_cmd liftTermElabM do
  saveLookupProof ``lookupFragmentGeometry `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenLookupFragmentGeometry
    (some ``SignedCalendarAt.LookupFragmentGeometryAt) "The same chosen candidate retains the published gate table origin and geometric header from the returned pin."

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarLookupFragmentRoom
section
/-! # The fragment directory on the attained lookup of the calendar -/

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
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit
open JointHeader Routing RoutingISA.Evaluator.SignedPrep CellEntries
open Packing.RoutingOutputs RoutingISA.SignedTaskArena GeometryFrameEncoding
open VPVNP.VerifierNetwork BorderVNP.PackedHistoryCircuit

set_option cleanup.letToHave false
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000

theorem headerAtReturnedSite {base frame origin cables cells entries : ℕ} {words : ℕ → ℕ}
    (same : base=frame) (stored : Header frame origin cables cells entries words) :
    Header base origin cables cells entries words :=
  (congrArg (fun atFrame => Header atFrame origin cables cells entries words) same.symm).mp stored

def storeReturnedFrame {P : Prop} (proof : P) : PSigma (fun Q : Prop => Q) := ⟨P, proof⟩

open Lean Meta Elab Term in
local elab (name := returnedFrameProof) "returnedFrameProof% " body:term : term => do
  let proof ← instantiateMVars (← elabTerm body none)
  return mkAppN (mkConst ``storeReturnedFrame) #[← inferType proof, proof]

open Lean Meta Elab Term in
local elab (name := reportOnReceivedDimensions) "reportOnReceivedDimensions% "
    frame:ident "," dimensions:ident "," homes:ident "," returned:ident : term => do
  let readOperand (id : TSyntax `ident) : TermElabM Expr := do
    let value ← getFVarFromUserName id.getId
    addTermInfo' id value
    return value
  let phase ← readOperand frame
  let geometry ← readOperand dimensions
  let sites ← readOperand homes
  let exterior ← readOperand returned
  forallBoundedTelescope (← inferType phase) (some 1) fun us _ => do
    let u := us[0]!
    let geometryAt := mkApp2 geometry exterior u
    -- The four premises occur in this order in the site's certified conjunction.
    let right (proof : Expr) := Expr.proj ``And 1 proof
    let left (proof : Expr) := Expr.proj ``And 0 proof
    let fresh := left geometryAt
    let located := left (right geometryAt)
    let capacity := left (right (right geometryAt))
    let headerProof := right (right (right geometryAt))
    let site := mkApp2 sites exterior u
    let withNumbers := mkAppN phase #[u, fresh, located, capacity]
    let .forallE _ domain _ _ ← whnf (← inferType withNumbers) | throwError "missing physical header premise"
    let some header ← whnfUntil domain ``Header | throwError "expected a header on the same physical memory"
    let atSource ← mkProjection site `origin
    let some same ← whnfUntil (← inferType atSource) ``Eq | throwError "expected the actual site frame equality"
    let args := header.getAppArgs
    if args.size != 6 then throwError "expected the six original physical header indices"
    -- Restore the same header at the original frame, retaining its exact word array.
    let stored := mkAppN (Lean.mkConst ``headerAtReturnedSite) #[args[0]!, same.getAppArgs[2]!,
      args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, atSource, headerProof]
    let complete := mkApp withNumbers stored
    mkLambdaFVars us complete


open Lean Meta Elab Term Command
local elab "declare_lookupFragments " body:term : command => liftTermElabM do
  let value ← buildLookupEvidence `opening body
  saveLookupValue `OAI.Computability.BorderVNP.Diagonal.lookupFragments value

declare_lookupFragments
  let s := cal.frozenLookupAt oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let sites := originalLookupSites% s
  let installed := originalLookupFrame% s
  let geometry := cal.frozenLookupFragmentGeometry oper qpos position chart reader chargeFit values h i hist claim raw allowed
  returnedFrameProof% atReportOpening% (type_of% @opened) with operands H delivery eqTab eqRow writer runs pins recv q endRows handoff observed asOpening% AtReturn =>
    let opening : AtReturn := opened operands H delivery eqTab eqRow writer runs pins recv q endRows handoff observed
    let z := installed.replay (cal.frozenRouteBlock chart reader chargeFit) operands
    let exterior := z.1
    let route := q.val
    let K := originalReportEvidence% publication at [exterior]
    let C₀ := originalReportEvidence% capacity at [exterior, route]
    let report := originalRoomFrame% K C₀ opening
    reportOnReceivedDimensions% report, geometry, sites, exterior


local elab "lookupFragmentsPredicate%" : term => do
  let c ← mkConstWithLevelParams ``lookupFragments
  forallTelescope (← inferType c) fun xs _ =>
    mkLambdaFVars xs (mkProj ``PSigma 0 (mkAppN c xs))

/-- Native report frames and wire data at the installed lookup. -/
noncomputable abbrev SignedCalendarAt.LookupFragmentRoomAt := lookupFragmentsPredicate%

run_cmd liftTermElabM do
  saveLookupProof ``lookupFragments `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenLookupReportFragmentRoom
    (some ``SignedCalendarAt.LookupFragmentRoomAt) "The returned lookup header supplies the compacted count, physical dimensions and sparse wire offsets of each report."

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarLookupSiteMarkers
section
/-! # Marker ranks of the actual writer selected by an admitted declaration -/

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
open JointHeader Routing RoutingISA.Evaluator.SignedPrep CellEntries
def retainMarkerReads {P : Prop} (reads : P) : PSigma (fun goal : Prop => goal) := ⟨P,reads⟩


open Lean Meta Elab Term Command
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

-- All parameters of the marker theorem are already present in the selected
-- lookup. Take its installed header and pin from those indices.
private meta def originalSiteMarkers (xs : Array Expr) (native visits : Expr) : MetaM Expr := do
  let params := native.getAppArgs
  let some bits ← whnfUntil params[12]! ``PositiveFields.bits
    | throwError "missing marker fields"
  let grid ← mkProjection xs[39]! `grid
  let baseArgs := (xs.extract 0 50).set! 39 grid
  let rule := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenMarkerPacketOnInstalledReturn)
    (baseArgs ++ #[xs[52]!,bits.getAppArgs.back!])
  let .forallE _ encoded _ _ ← whnf (← inferType rule) | throwError "missing encoded profile"
  let some eq ← whnfUntil encoded ``Eq | throwError "missing profile equality"
  let code ← mkEqRefl eq.getAppArgs[1]!
  forallBoundedTelescope (← inferType visits) (some 2) fun coords _ => do
    let attained := mkAppN visits coords
    let some ex ← whnfUntil (← inferType attained) ``Exists | throwError "missing original return"
    let choose := mkAppN (mkConst ``Classical.choose ex.getAppFn.constLevels!) (ex.getAppArgs.push attained)
    let witness := mkAppN (mkConst ``Classical.choose_spec ex.getAppFn.constLevels!) (ex.getAppArgs.push attained)
    let memory ← mkProjection (mkProj ``And 0 witness) `geometryMemory
    let some same ← whnfUntil (← inferType memory) ``Eq | throwError "missing memory equality"
    let proof := mkAppN rule (#[code] ++ coords ++ #[params[17]!,choose,same.getAppArgs[1]!,memory])
    mkLambdaFVars coords proof

-- Invert the layout map on the exterior of the very same replay.
private meta def replaySiteMarkers (xs : Array Expr) (native visits read : Expr) : MetaM Expr := do
  let params := native.getAppArgs
  let layout := mkAppN (← mkConstWithLevelParams ``HeaderExterior.changeLayout)
    #[params[0]!,params[1]!,params[4]!,params[11]!,params[46]!,params[47]!,params[12]!]
  let frame := params[48]!
  let some family ← whnfUntil (← inferType frame) ``PreparationFrame
    | throwError "missing returned preparation frame"
  let a := family.getAppArgs
  let block := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenRouteBlock)
    (xs.extract 0 39 ++ xs.extract 42 49)
  let replay := mkAppN (mkConst ``PreparationFrame.replay family.getAppFn.constLevels!)
    (a.extract 0 13 ++ #[block] ++ a.extract 13 a.size ++ #[frame])
  forallBoundedTelescope (← inferType replay) (some 1) fun operands _ => do
    let anchor := mkProj ``Sigma 0 (mkAppN replay operands)
    let wire := mkApp (mkProj ``Equiv 1 layout) anchor
    let .forallE _ team _ _ ← whnf (← inferType (mkApp visits wire)) | throwError "missing team"
    withLocalDeclD `u team fun u => do
      mkLambdaFVars (operands.push u) (mkAppN read (xs ++ #[wire,u]))

private meta def selectedMarkerReads (read : Option Expr) : MetaM Expr := do
  let selection ← mkConstWithLevelParams ``SignedCalendarAt.frozenLookupAt
  forallBoundedTelescope (← inferType selection) (some 56) fun xs _ => do
    let chosen := mkAppN selection xs
    let some native ← whnfUntil (← inferType chosen) ``PreparationFrame.SelectedLookupSites
      | throwError "missing selected calendar sites"
    let visits := mkAppN (mkConst ``PreparationFrame.SelectedLookupSites.attained native.getAppFn.constLevels!)
      (native.getAppArgs.push chosen)
    let proof ← match read with
      | none => originalSiteMarkers xs native visits
      | some prior => replaySiteMarkers xs native visits prior
    let claim ← mkLambdaFVars (xs.extract 49 56) proof
    let pair := mkApp2 (mkConst ``retainMarkerReads) (← inferType claim) claim
    mkLambdaFVars (xs.extract 0 49) pair

run_cmd liftTermElabM do
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.originalMarkerReads
  saveLookupValue name (← selectedMarkerReads none)
  saveLookupProof name `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenLookupSiteMarkers
    none "Each original site supplies both marker banks and the inverse ranks at every occupied cell."

run_cmd liftTermElabM do
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.returnedMarkerReads
  let prior ← mkConstWithLevelParams ``SignedCalendarAt.frozenLookupSiteMarkers
  saveLookupValue name (← selectedMarkerReads (some prior))
  saveLookupProof name `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenLookupReturnedSiteMarkers
    none "Replay reads the original marker banks and inverse ranks at its returned header."

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarLookupPacketReports
section
/-! # Resident and original packet rows on a returned lookup -/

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
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit
open JointHeader Routing RoutingISA.Evaluator.SignedPrep CellEntries
open Packing.RoutingOutputs RoutingISA.SignedTaskArena GeometryFrameEncoding
open VPVNP.VerifierNetwork BorderVNP.PackedHistoryCircuit

set_option cleanup.letToHave false
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000

open CellPacketGeometry.History.Native FiniteEvaluator SignedPrep FragmentRows CellDispatch

def storeReportPredicate {P : Prop} (witness : P) : PSigma (fun Q : Prop => Q) :=
  ⟨P,witness⟩


open Lean Meta Elab Term Command
local elab "declare_reachedPacketReportPredicate " body:term : command => liftTermElabM do
  let value ← buildLookupEvidence `delivery body
  saveLookupValue `OAI.Computability.BorderVNP.Diagonal.reachedPacketReportPredicate value

declare_reachedPacketReportPredicate
  let names := cal.frozenLookup_packetLabel oper qpos position chart reader chargeFit values h i hist claim raw allowed
  storeReportPredicate <|
    onPhysicalReportOpening% deliveryAt with operands H delivery eqTab eqRow writer runs pins recv q endRows handoff observed as originals =>
    fun good (u : Fin (b.physical.teamsPred (l+1)+1)) same =>
      let received := originals good u same
      let rows := SameReportCells.atPacketLabel (ar:=(cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit).cube) (q:=q.val) (u:=u) same good names
      And.intro rows (SameReportCells.originalBundles rows.2.1 received)


run_cmd liftTermElabM do
  let c ← mkConstWithLevelParams ``reachedPacketReportPredicate
  let proof ← forallTelescope (← inferType c) fun xs _ => do
    let packet := mkAppN c xs
    mkLambdaFVars xs (mkApp2 (mkConst ``PLift.up [.zero]) (mkProj ``PSigma 0 packet) (mkProj ``PSigma 1 packet))
  let n := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenLookupPacketReports
  saveLookupValue n proof
  addDocStringCore n "Every joint delivery retains the original bundles and their available room at the resident writer."

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarLookupOpeningWords
section
/-! # Opening fields on every physically attained original header exterior -/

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

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "n₁" => l+1
local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local notation "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local notation "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable oper.grid qpos position (initial₁)
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "selectedSites" => cal.frozenSites oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "P₁" => (signedProgram (cube.cubeID paid)).program
local notation3 (prettyPrint := false) "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local notation3 (prettyPrint := false) "widths₁" => fun i =>
  Fintype.card (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local notation3 (prettyPrint := false) "slots₁" => fun i =>
  Fintype.equivFin (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local notation3 (prettyPrint := false) "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
local notation3 (prettyPrint := false) "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local notation3 (prettyPrint := false) "addresses" => reader.deployedReferenceAddresses initial₁ selectedTask directory₁
  (adviceOffsetWith prog₁ r₁ 32 64 w₁ (l+1)) outside₁ fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "hold₁" => cal.frozenRouteBlock chart reader chargeFit
local notation3 (prettyPrint := false) "boots₁" => cal.frozenSites_boots oper.grid qpos position chart reader chargeFit hold₁
local notation3 (prettyPrint := false) "bounds₁" => cal.frozenSpliceBounds oper.grid
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation3 (prettyPrint := false) "codec(" v ")" => ((plan₁).compiled.machine.nativeCode (leaf(v))
   geoSeed x₁ rfl widths₁ slots₁ fit₁).toEmbedding.trans (Function.Embedding.subtype _)
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "numberIDs" => (Fintype.equivFin identifiers).toEmbedding.trans Fin.valEmbedding
local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

open JointHeader Routing RoutingISA.Evaluator.SignedPrep CellEntries
local notation3 (prettyPrint := false) "geom₁" =>
  (selectedTask).withNetwork (Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1)))
    ((boundaryShape S (d₁+1) T₁).edges+4*(R₁+1)*tiles)
local notation3 (prettyPrint := false) "planner₁" => cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "elig(" vs "," hist ")" =>
  (plan₁).signedBroadcastAllowed prog₁ (geo₁).fits W₁ position tag₁ sites₁ edges₁ ports₁ vs
    ((geoSeed).eval x₁) (leaf(vs)).property free₁ oper.grid.count (bounds₁).2.1 hist cube scales.α ξ₁
    (bounds₁).1 (geo₁).literalSize (bounds₁).2.2 number₁ (selectedTask).p arenaBase cap₁
local notation3 (prettyPrint := false) "packet(" vs "," hist ")" =>
  (plan₁).signedPackets oper.grid.count tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ vs
    ((geoSeed).eval x₁) (leaf(vs)).property cube scales.α ξ₁ (bounds₁).1
    (geo₁).literalSize (bounds₁).2.2 (bounds₁).2.1 number₁ (selectedTask).p.privateGap hist
local notation3 (prettyPrint := false) "source(" vs "," hist ")" =>
  (plan₁).signedReportSources (D:=D) (m:=«m») (e:=paid) (S:=S) (R:=R₁) (r:=r₁) (pins:=pins₁)
    (link:=ℓ₁) (k:=l) (d:=d₁) (a:=extra₁) (regs:=64) (rw:=w₁) (ec:=ec₁) (width:=w₁+1)
    (s:=size₁) (copies:=copies₁) (T:=T₁) (header:=header) (work:=Q)
    prog₁ (geo₁).fits W₁ position tag₁ sites₁ edges₁ ports₁ vs ((geoSeed).eval x₁) (leaf(vs)).property
    (fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val) free₁ oper.grid.count
    (Sum.inl : paid.Entry → identifiers) numberIDs (bounds₁).2.1 hist cube scales.α ξ₁ (bounds₁).1 (geo₁).literalSize
    (bounds₁).2.2 number₁ (selectedTask).p arenaBase cap₁ (fun u => ((selectedSites).publicWords u 0).val)
    (fun _ => origin₁)



open Packing.RoutingOutputs


/-- The signed opener's issued words and the original group of argument registers at one physical site. -/
def SignedCalendarAt.LookupOpeningWords
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (hist : history(values)) (u : Fin (R₁+1)) (ram : ℕ → ℕ) : Prop :=
  let t := planner₁
  let frame := ((selectedSites).publicWords u 0).val
  let ptr := bases origin₁ t.cube.cables t.cube.cells (dir₁).entries
  let ctrl := controlsBase origin₁ t.cube.cables t.cube.cells (dir₁).entries ((dir₁).teams*(dir₁).sites)
  (Header frame origin₁ t.cube.cables t.cube.cells (dir₁).entries ram ∧
    (privateLayout frame origin₁ t.cube.cables t.cube.cells (dir₁).entries (dir₁).description t.p.privateGap).Fits w₁ ram ∧
    (∀ j : Fin 37,ram (ctrl+j.val)=t.controls j.val) ∧
    cal.frozenSortedBundleWords oper.grid qpos position chart reader chargeFit values hist ram) ∧
  t.OpenFields u.val frame ptr.ends ctrl ptr.livePairs ((dir₁).teams*(dir₁).sites) (dir₁).entries ram ∧
  ram (frame+30)=w₁ ∧ ram (frame+14)=t.before.limit ∧ ram (frame+89)=(t.tasks 0 0 0 0).tasks


open Lean Meta Elab Term Command
set_option cleanup.letToHave false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

local elab "opening_on_attained_site " body:term : command => liftTermElabM do
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenLookupOpeningWords
  saveLookupValue name (← buildLookupEvidence `site body)
  addDocStringCore name "The original selected exterior stores the opening words of the returned geometry."

opening_on_attained_site show PSigma (fun p : Prop => p) from by
  let chosen := cal.frozenLookupAt oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let rawSites := issuedField% site chosen
  let rawEvidence := originalLookupAttained% chosen
  have words : ∀ z u, cal.LookupOpeningWords oper qpos position chart reader chargeFit values hist u
      (readings (issuedField% geometry (rawSites z u))) := by
    intro z u
    let reached := rawEvidence z u
    let ret := reached.choose
    let onReturn := reached.choose_spec.1
    let report := reached.choose_spec.2
    have recorded : cal.LookupOpeningWords oper qpos position chart reader chargeFit values hist u (readings ret.val.2.2) :=
      ⟨cal.frozenOpeningStartOfEvidence oper.grid qpos position chart reader chargeFit oper.routing values hist u
          report.2.2.1 report.2.2.2.1 report.2.2.2.2.1 report.2.2.2.2.2,
        cal.frozenOpeningWordsOfResidence oper.grid qpos position chart reader chargeFit oper.routing u report.2.2.1⟩
    exact (congrArg (fun m : Memory (b.physical.word (l+1)) => cal.LookupOpeningWords oper qpos position chart reader chargeFit
      values hist u (readings m)) (issuedField% geometryMemory onReturn)).mpr recorded
  exact ⟨_, words⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarLookupInstalledOpeningWords
section
/-! # Native opening words at each installed lookup exterior -/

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
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit
open JointHeader Routing RoutingISA.Evaluator.SignedPrep CellEntries

open Lean Meta Elab Term Command
set_option cleanup.letToHave false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

local elab "opening_on_installed_site " body:term : command => liftTermElabM do
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenLookupInstalledOpeningWords
  saveLookupValue name (← buildLookupEvidence `site body)
  addDocStringCore name "The installed exterior carries the opening words of the selected geometry return."

opening_on_installed_site show PSigma (fun p : Prop => p) from by
  classical
  let chosen := cal.frozenLookupAt oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let site := originalLookupSites% chosen
  let read := (cal.frozenLookupOpeningWords oper qpos position chart reader chargeFit
    values h i hist claim raw allowed).2
  have returned : ∀ x u, cal.LookupOpeningWords oper qpos position chart reader chargeFit values hist u
      (readings (issuedField% geometry (site x u))) := by
    intro x u
    exact read (originalLookupExterior% chosen x) u
  exact ⟨_, returned⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end
