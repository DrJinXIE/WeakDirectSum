module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Local amalgamation of OpenAI/math sources. Original notices follow.
public import OAI.Fused.W0213
public import OAI.Fused.W0223HostWords
public import OAI.Fused.W0210
public import OAI.Compact.P118
public import OAI.Fused.W0220
public import OAI.Fused.W0214
public import OAI.Fused.W0191
public import OAI.Fused.W0218
public import OAI.Grouped.G071
public import OAI.Fused.W0206
public import OAI.Grouped.G056
public import OAI.Fused.W0221
public import OAI.Fused.W0222
public import OAI.Grouped.G062
public import OAI.Grouped.G068
public import OAI.Fused.W0211
public import OAI.Fused.W0217
public import OAI.Fused.W0168

@[expose] public section

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarHostReportAtCells
section
/-! # The chosen native report on the original calendar's host cells -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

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
open RoutingISA.Evaluator.SignedPrep RoutingISA.SignedTaskArena GeometryFrameEncoding
open PackedHistoryCircuit CellMacro.Generator RoutingISA.CompactMachine
open BorderVNP.Cube.Physical.NativeAssignments Packing.RoutingOutputs
open DiagonalTallyCellReports DiagonalTallyAllocation FiniteEvaluator

abbrev reportRoute {A : Type*} (_ : A → Prop) := A

def hostReportProof {P : Prop} (proof : P) : PSigma (fun q : Prop => q) := ⟨P,proof⟩

open Lean Meta Elab Term
set_option cleanup.letToHave false
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

/-- Build the certificate under the parameters already checked for the
source theorem. The selector and all local instance parameters stay fixed. -/
private meta def bindReport232 (src : Name) (arity : Nat) (k : Array Expr → TermElabM Expr) :
    TermElabM Expr := do
  forallBoundedTelescope (← getConstInfo src).type (some arity) fun xs _ => do
    unless xs.size == arity do throwError "missing report parameters of {src}"
    let result ← k xs
    synthesizeSyntheticMVarsNoPostponing
    mkLambdaFVars xs (← instantiateMVars result)

private meta def checkReport232 (name : Name) (proof : Bool) (e : Expr) : TermElabM Unit := do
  let value := ShareCommon.shareCommon (← instantiateMVars e)
  if value.hasFVar || value.hasMVar || value.hasSorry then throwError "incomplete report {name}"
  let type := ShareCommon.shareCommon (← inferType value)
  let (type,value) := ShareCommon.shareCommon' (type,value)
  if proof then
    addDecl (.thmDecl { name, levelParams := [], type, value })
  else
    addDecl (forceExpose := true) (.defnDecl {
      name, levelParams := [], type, value,
      hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })
  unless (← getEnv).toKernelEnv.find? name |>.isSome do throwError "unregistered report {name}"
  Lean.Meta.resetCache

local elab "sourceReport232 " mode:ident name:ident " via " src:ident n:num " => " body:term :
    command => Lean.Elab.Command.liftTermElabM do
  let owner := `OAI.Computability.BorderVNP.Diagonal
  let f := owner ++ src.getId
  let result ← bindReport232 f n.getNat fun _ => elabTerm body none
  checkReport232 (owner ++ name.getId) (mode.getId == `proof) result

/-- Take the banks and cursor directly from the certified allocation
and use both computed equalities at their recorded addresses. -/
local elab "liftHost232% " initial:term:max alloc:term:max prepared:term:max
    " with " advArg:term:max runArg:term:max sectionsArg:term:max readyArg:term:max
    placedArg:term:max hostArg:term:max : term => do
  let partialLift ← elabTerm initial none
  let initialType ← inferType partialLift
  let .forallE _ control _ _ ← whnfForall initialType | throwError "missing report control"
  let some scanner232 ← whnfUntil control ``ReportsThrough | throwError "missing host scanner"
  let pair := mkAppN (mkConst ``ReportsThrough.mk) (scanner232.getAppArgs ++ #[← elabTerm advArg none,← elabTerm runArg none])
  let allocValue ← elabTerm alloc none
  let preparedValue ← elabTerm prepared none
  let some allocation ← whnfUntil (← inferType allocValue) ``ReportAllocation
    | throwError "missing host cell allocation"
  let some seed ← whnfUntil (← inferType preparedValue) ``PreparedReportInput
    | throwError "missing initial report"
  let a := allocation.getAppArgs
  let mut transferred := mkAppN partialLift #[pair,← elabTerm sectionsArg none,a[0]!,a[1]!,a[2]!,a.back!,
    seed.getAppArgs.back!,← elabTerm readyArg none,← elabTerm placedArg none,allocValue,preparedValue]
  for _ in [:2] do
    let .forallE _ identity _ _ ← whnfForall (← inferType transferred)
      | throwError "missing a recorded bank parameter"
    let some (_,address,_) := identity.eq? | throwError "expected a recorded address equality"
    transferred := mkApp transferred (← mkEqRefl address)
  return mkApp transferred (← elabTerm hostArg none)

/- At one real returned report, transfer its chosen local rows to the W rows of the
same route, while leaving every other team at its original owned host memory. -/
sourceReport232 data SignedCalendarAt.frozenHostReportAtCells via SignedCalendarAt.frozenLiftHostReport 51 =>
  let lift := cal.frozenLiftHostReport grid qpos position chart reader chargeFit values hist
  let src := cal.issuedReportSourceAt grid qpos position chart reader chargeFit values hist
    (fun t => (((cal.frozenSites grid qpos position chart reader chargeFit)).publicWords t 0).val)
  let control := controlsBase (Allocation.dest (((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)).next+7*((freeDirectory (b.physical.teamsPred (l+1)) (stretch b.ρ (l+1)) ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)).literal (TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1)) (GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) (GridHosts.inputBlockWidth (stretch b.ρ (l+1)) (l+1) (Fintype.card (Cube D)) (CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) ((fan S)^(epochs scales.τ (l+1))*(GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)))) (seedDescriptionWidth (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (header*logWidth ((stretch b.ρ (l+1))) (l+1)) (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (Fintype.card (Direction (Fintype.card (Cube D))))))))).candidates) (SeedPlan.profileReserve ((stretch b.ρ (l+1))) (l+1)) ((((cal.locatedGateTable grid qpos position ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)))).raw.reserve (geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) ((stretch b.ρ (l+1))) (l+1)))).size ((cal.locatedGateTable grid qpos position ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)))).outputs (b.physical.word (l+1))) ((cal.frozenPlannerTask grid qpos position chart reader chargeFit)).cube.cables ((cal.frozenPlannerTask grid qpos position chart reader chargeFit)).cube.cells ((freeDirectory ((b.physical.teamsPred (l+1))) ((stretch b.ρ (l+1))) (((tapeTemplate (R:=(b.physical.teamsPred (l+1))) (r:=(stretch b.ρ (l+1))) (link:=(TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (regs:=64) (w:=(b.physical.word (l+1))) (e:=(Wires.sortExponent (block (((scales.τ:ℝ)/5)) (l+1)))) (width:=(b.physical.word (l+1))+1) (k:=l) (a:=(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))))) ((cube.signedSiteProgram paid)) ((cal.sites.choose)).fits (((pairedTableParameters (l+1) ((stretch b.σ (l+1)))+2)*((adv (adviceScale b.σ b.ρ (l+1)))+6))))).program.length+(cutWidth (l+1)+(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1)))))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) (GridHosts.inputBlockWidth ((stretch b.ρ (l+1))) (l+1) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) ((fan S)^(epochs scales.τ (l+1))*(GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)))) (seedDescriptionWidth (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (header*logWidth ((stretch b.ρ (l+1))) (l+1)) (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (Fintype.card (Direction (Fintype.card (Cube D))))))))).entries
    (((freeDirectory ((b.physical.teamsPred (l+1))) ((stretch b.ρ (l+1))) (((tapeTemplate (R:=(b.physical.teamsPred (l+1))) (r:=(stretch b.ρ (l+1))) (link:=(TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (regs:=64) (w:=(b.physical.word (l+1))) (e:=(Wires.sortExponent (block (((scales.τ:ℝ)/5)) (l+1)))) (width:=(b.physical.word (l+1))+1) (k:=l) (a:=(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))))) ((cube.signedSiteProgram paid)) ((cal.sites.choose)).fits (((pairedTableParameters (l+1) ((stretch b.σ (l+1)))+2)*((adv (adviceScale b.σ b.ρ (l+1)))+6))))).program.length+(cutWidth (l+1)+(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1)))))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) (GridHosts.inputBlockWidth ((stretch b.ρ (l+1))) (l+1) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) ((fan S)^(epochs scales.τ (l+1))*(GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)))) (seedDescriptionWidth (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (header*logWidth ((stretch b.ρ (l+1))) (l+1)) (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (Fintype.card (Direction (Fintype.card (Cube D))))))))).teams*((freeDirectory ((b.physical.teamsPred (l+1))) ((stretch b.ρ (l+1))) (((tapeTemplate (R:=(b.physical.teamsPred (l+1))) (r:=(stretch b.ρ (l+1))) (link:=(TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (regs:=64) (w:=(b.physical.word (l+1))) (e:=(Wires.sortExponent (block (((scales.τ:ℝ)/5)) (l+1)))) (width:=(b.physical.word (l+1))+1) (k:=l) (a:=(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))))) ((cube.signedSiteProgram paid)) ((cal.sites.choose)).fits (((pairedTableParameters (l+1) ((stretch b.σ (l+1)))+2)*((adv (adviceScale b.σ b.ρ (l+1)))+6))))).program.length+(cutWidth (l+1)+(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1)))))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) (GridHosts.inputBlockWidth ((stretch b.ρ (l+1))) (l+1) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) ((fan S)^(epochs scales.τ (l+1))*(GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)))) (seedDescriptionWidth (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (header*logWidth ((stretch b.ρ (l+1))) (l+1)) (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (Fintype.card (Direction (Fintype.card (Cube D))))))))).sites)
  hostReportProof <| fun (v : reportRoute src.pins) (input : Fin ((pairedTableParameters (l+1) ((stretch b.σ (l+1)))+2)*((adv (adviceScale b.σ b.ρ (l+1)))+6)) → Bool) (owned : BorderVNP.Cube.TeamRows.Returns (Fin ((b.physical.teamsPred (l+1))+1)) ((cal.frozenPlannerTask grid qpos position chart reader chargeFit)).cube (b.physical.word (l+1)))
      (u : Fin ((b.physical.teamsPred (l+1))+1)) (advance : Returns SignedPrep.controls (owned.pub u) (owned.macros u) (owned.finalRegs u) (owned.output u))
      (run : Returns prepareCellReports (owned.pub u) (owned.macros u) advance.val.2.1 advance.val.2.2)
      (sections : Fin ((b.physical.teamsPred (l+1))+1) → OpenSuffix.Inputs)
      (ready : ∀ t, OpenSuffix.Ready (sections t) (owned.pub t 0).val (readings (owned.output t)) (b.physical.word (l+1)))
      (placed : OpenSuffix.Placement (sections u) ((cal.frozenPlannerTask grid qpos position chart reader chargeFit)).cube ((cal.frozenPlannerTask grid qpos position chart reader chargeFit)).before (owned.pub u 0).val
        (readings (owned.output u)))
      (axis : Fin (cube.pred+1)) {localChart : ReportLayout} {cells : List (ReportCell localChart)}
      (same : SameReportCells cells (src.cells v u))
      (seed : PreparedReportInput (owned.pub u) advance.val.2.2 cells ((cal.frozenPlannerTask grid qpos position chart reader chargeFit)).after.reportCursor ((freeDirectory ((b.physical.teamsPred (l+1))) ((stretch b.ρ (l+1))) (((tapeTemplate (R:=(b.physical.teamsPred (l+1))) (r:=(stretch b.ρ (l+1))) (link:=(TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (regs:=64) (w:=(b.physical.word (l+1))) (e:=(Wires.sortExponent (block (((scales.τ:ℝ)/5)) (l+1)))) (width:=(b.physical.word (l+1))+1) (k:=l) (a:=(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))))) ((cube.signedSiteProgram paid)) ((cal.sites.choose)).fits (((pairedTableParameters (l+1) ((stretch b.σ (l+1)))+2)*((adv (adviceScale b.σ b.ρ (l+1)))+6))))).program.length+(cutWidth (l+1)+(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1)))))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) (GridHosts.inputBlockWidth ((stretch b.ρ (l+1))) (l+1) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) ((fan S)^(epochs scales.τ (l+1))*(GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)))) (seedDescriptionWidth (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (header*logWidth ((stretch b.ρ (l+1))) (l+1)) (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (Fintype.card (Direction (Fintype.card (Cube D))))))))).description)
      (alloc : ReportAllocation ((cal.frozenPlannerTask grid qpos position chart reader chargeFit)).before ((cal.frozenPlannerTask grid qpos position chart reader chargeFit)).after
        (((cal.frozenPlannerTask grid qpos position chart reader chargeFit)).cube.cellWriter (((cal.frozenSites grid qpos position chart reader chargeFit)).publicWords u 0).val control axis) localChart cells ((cal.frozenPlannerTask grid qpos position chart reader chargeFit)).after.reportCursor)
      (host : cal.OwnedHostWords grid qpos position chart reader chargeFit values hist v input owned) =>
    liftHost232% (lift v input owned u) (same.source_allocation alloc) (same.source_seed seed)
      with advance run sections ready placed host

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarReportTaskImage
section
/-! # The complete original report geometry on the physically returned calendar packet -/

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
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter
attribute [local instance] portFintype
open CellMacro.Generator RoutingISA.CompactMachine
open Lean Meta Elab Term
set_option cleanup.letToHave false
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

local elab "sourceReport232 " mode:ident name:ident " via " src:ident n:num " => " body:term :
    command => Lean.Elab.Command.liftTermElabM do
  let owner := `OAI.Computability.BorderVNP.Diagonal
  let f := owner ++ src.getId
  let result ← bindReport232 f n.getNat fun _ => elabTerm body none
  checkReport232 (owner ++ name.getId) (mode.getId == `proof) result

sourceReport232 proof reportTaskImage_of_fields via SignedCalendarAt.frozenReportMarkerRoom 49 =>
  fun (ram : ℕ → ℕ)
    (source : ((cal.locatedGateTable grid qpos position ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)))).directories.MarkerBounds (Fintype.card (Cube D → Deck (EnrichedOuter.depth S ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)+1) (epochs scales.τ (l+1))+1))) ram)
    (work : ram (((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)).frame+30)=(b.physical.word (l+1)) ∧ ram (((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)).frame+14)=((cal.frozenTask grid qpos position chart reader chargeFit)).before.limit ∧
      ram (((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)).frame+89)=(((cal.frozenTask grid qpos position chart reader chargeFit)).tasks 0 0 0 0).tasks) =>
    show SignedPrep.ReportTaskImage (cal.frozenTask grid qpos position chart reader chargeFit) ((freeDirectory (b.physical.teamsPred (l+1)) (stretch b.ρ (l+1)) ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)).literal (TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1)) (GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) (GridHosts.inputBlockWidth (stretch b.ρ (l+1)) (l+1) (Fintype.card (Cube D)) (CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) ((fan S)^(epochs scales.τ (l+1))*(GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)))) (seedDescriptionWidth (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (header*logWidth ((stretch b.ρ (l+1))) (l+1)) (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (Fintype.card (Direction (Fintype.card (Cube D))))))))).entries (((freeDirectory (b.physical.teamsPred (l+1)) (stretch b.ρ (l+1)) ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)).literal (TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1)) (GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) (GridHosts.inputBlockWidth (stretch b.ρ (l+1)) (l+1) (Fintype.card (Cube D)) (CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) ((fan S)^(epochs scales.τ (l+1))*(GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)))) (seedDescriptionWidth (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (header*logWidth ((stretch b.ρ (l+1))) (l+1)) (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (Fintype.card (Direction (Fintype.card (Cube D))))))))).teams*((freeDirectory (b.physical.teamsPred (l+1)) (stretch b.ρ (l+1)) ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)).literal (TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1)) (GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) (GridHosts.inputBlockWidth (stretch b.ρ (l+1)) (l+1) (Fintype.card (Cube D)) (CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) ((fan S)^(epochs scales.τ (l+1))*(GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)))) (seedDescriptionWidth (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (header*logWidth ((stretch b.ρ (l+1))) (l+1)) (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (Fintype.card (Direction (Fintype.card (Cube D))))))))).sites)
      ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)).frame (Allocation.dest (((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)).next+7*((freeDirectory (b.physical.teamsPred (l+1)) (stretch b.ρ (l+1)) ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)).literal (TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1)) (GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) (GridHosts.inputBlockWidth (stretch b.ρ (l+1)) (l+1) (Fintype.card (Cube D)) (CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) ((fan S)^(epochs scales.τ (l+1))*(GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)))) (seedDescriptionWidth (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (header*logWidth ((stretch b.ρ (l+1))) (l+1)) (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (Fintype.card (Direction (Fintype.card (Cube D))))))))).candidates) (SeedPlan.profileReserve ((stretch b.ρ (l+1))) (l+1)) ((((cal.locatedGateTable grid qpos position ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)))).raw.reserve (geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) ((stretch b.ρ (l+1))) (l+1)))).size ((cal.locatedGateTable grid qpos position ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)))).outputs (b.physical.word (l+1))) (b.physical.word (l+1)) ram from by
      have room := cal.frozenReportMarkerRoom grid qpos position chart reader chargeFit
      have directories : (freeDirectory (b.physical.teamsPred (l+1)) (stretch b.ρ (l+1)) ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)).literal (TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1)) (GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) (GridHosts.inputBlockWidth (stretch b.ρ (l+1)) (l+1) (Fintype.card (Cube D)) (CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) ((fan S)^(epochs scales.τ (l+1))*(GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)))) (seedDescriptionWidth (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (header*logWidth ((stretch b.ρ (l+1))) (l+1)) (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (Fintype.card (Direction (Fintype.card (Cube D))))))))=(freeDirectory ((b.physical.teamsPred (l+1))) ((stretch b.ρ (l+1))) (((tapeTemplate (R:=(b.physical.teamsPred (l+1))) (r:=(stretch b.ρ (l+1))) (link:=(TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (regs:=64) (w:=(b.physical.word (l+1))) (e:=(Wires.sortExponent (block (((scales.τ:ℝ)/5)) (l+1)))) (width:=(b.physical.word (l+1))+1) (k:=l) (a:=(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))))) ((cube.signedSiteProgram paid)) ((cal.sites.choose)).fits (((pairedTableParameters (l+1) ((stretch b.σ (l+1)))+2)*((adv (adviceScale b.σ b.ρ (l+1)))+6))))).program.length+(cutWidth (l+1)+(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1)))))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) (GridHosts.inputBlockWidth ((stretch b.ρ (l+1))) (l+1) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) ((fan S)^(epochs scales.τ (l+1))*(GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)))) (seedDescriptionWidth (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (header*logWidth ((stretch b.ρ (l+1))) (l+1)) (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (Fintype.card (Direction (Fintype.card (Cube D)))))))) := (cal.frozenSourceRoom grid qpos position chart reader chargeFit).1
      have dest : (Allocation.dest (((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)).next+7*((freeDirectory (b.physical.teamsPred (l+1)) (stretch b.ρ (l+1)) ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)).literal (TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1)) (GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) (GridHosts.inputBlockWidth (stretch b.ρ (l+1)) (l+1) (Fintype.card (Cube D)) (CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) ((fan S)^(epochs scales.τ (l+1))*(GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)))) (seedDescriptionWidth (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (header*logWidth ((stretch b.ρ (l+1))) (l+1)) (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (Fintype.card (Direction (Fintype.card (Cube D))))))))).candidates) (SeedPlan.profileReserve ((stretch b.ρ (l+1))) (l+1)) ((((cal.locatedGateTable grid qpos position ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)))).raw.reserve (geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) ((stretch b.ρ (l+1))) (l+1)))).size ((cal.locatedGateTable grid qpos position ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)))).outputs (b.physical.word (l+1)))=(Allocation.dest (((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)).next+7*((freeDirectory ((b.physical.teamsPred (l+1))) ((stretch b.ρ (l+1))) (((tapeTemplate (R:=(b.physical.teamsPred (l+1))) (r:=(stretch b.ρ (l+1))) (link:=(TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (regs:=64) (w:=(b.physical.word (l+1))) (e:=(Wires.sortExponent (block (((scales.τ:ℝ)/5)) (l+1)))) (width:=(b.physical.word (l+1))+1) (k:=l) (a:=(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))))) ((cube.signedSiteProgram paid)) ((cal.sites.choose)).fits (((pairedTableParameters (l+1) ((stretch b.σ (l+1)))+2)*((adv (adviceScale b.σ b.ρ (l+1)))+6))))).program.length+(cutWidth (l+1)+(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1)))))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) (GridHosts.inputBlockWidth ((stretch b.ρ (l+1))) (l+1) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) ((fan S)^(epochs scales.τ (l+1))*(GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)))) (seedDescriptionWidth (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (header*logWidth ((stretch b.ρ (l+1))) (l+1)) (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (Fintype.card (Direction (Fintype.card (Cube D))))))))).candidates) (SeedPlan.profileReserve ((stretch b.ρ (l+1))) (l+1)) (geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) ((stretch b.ρ (l+1))) (l+1)) ((cal.locatedGateTable grid qpos position ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)))).outputs (b.physical.word (l+1))) := by
        rw [directories,((cal.locatedGateTable grid qpos position ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)))).reserved_size]
      have count : ((cal.frozenTask grid qpos position chart reader chargeFit)).cube.cells=Fintype.card (Cube D → Deck (EnrichedOuter.depth S ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)+1) (epochs scales.τ (l+1))+1)) := by
        change CoverScale.sites (Cube D) (EnrichedOuter.depth S (CoverScale.initialDepth (Cube D) (stretch b.ρ (l+1)) (l+1)) (epochs scales.τ (l+1)))=_
        rw [grid.depth_eq]
        simp only [CoverScale.sites]
      refine ⟨?_,?_,work⟩
      · refine ⟨((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)).next+7*((freeDirectory ((b.physical.teamsPred (l+1))) ((stretch b.ρ (l+1))) (((tapeTemplate (R:=(b.physical.teamsPred (l+1))) (r:=(stretch b.ρ (l+1))) (link:=(TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (regs:=64) (w:=(b.physical.word (l+1))) (e:=(Wires.sortExponent (block (((scales.τ:ℝ)/5)) (l+1)))) (width:=(b.physical.word (l+1))+1) (k:=l) (a:=(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))))) ((cube.signedSiteProgram paid)) ((cal.sites.choose)).fits (((pairedTableParameters (l+1) ((stretch b.σ (l+1)))+2)*((adv (adviceScale b.σ b.ρ (l+1)))+6))))).program.length+(cutWidth (l+1)+(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1)))))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) (GridHosts.inputBlockWidth ((stretch b.ρ (l+1))) (l+1) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) ((fan S)^(epochs scales.τ (l+1))*(GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)))) (seedDescriptionWidth (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (header*logWidth ((stretch b.ρ (l+1))) (l+1)) (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (Fintype.card (Direction (Fintype.card (Cube D))))))))).candidates,(SeedPlan.profileReserve ((stretch b.ρ (l+1))) (l+1)),(geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) ((stretch b.ρ (l+1))) (l+1)),((cal.locatedGateTable grid qpos position ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)))).outputs,(b.physical.word (l+1)),_,dest,room.1,room.2.1,
          room.2.2.1,room.2.2.2.1,?_⟩
        rw [dest]
        exact room.2.2.2.2.1
      · exact (congrArg (fun cells => ((cal.locatedGateTable grid qpos position ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)))).directories.MarkerBounds cells ram) count).mpr source

/- On the selected length, every returned source packet has the real
publication extents, marked descriptor ranks and all three original task
operands needed by the native sparse report compiler. -/
run_cmd Lean.Elab.Command.liftTermElabM do
  let ret ← bindReport232 ``SignedCalendarAt.frozenSites_returned_task_words 50 fun inputs => do
    let fixed := inputs.pop
    let marker ← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuedFullReturnMarkers
    let first := mkAppN marker fixed
    forallBoundedTelescope (← inferType first) (some 8) fun xs _ => do
      let run := xs.back!
      let source := mkProj ``And 1 (mkAppN first xs)
      let some state ← whnfUntil (← inferType run) ``RoutingISA.Evaluator.Returns
        | throwError "expected the original report return"
      let #[_,_,_,mac,bank,_] := state.getAppArgs | throwError "missing machine registers"
      let work := mkAppN (mkConst ``SignedCalendarAt.frozenSites_returned_task_words)
        (inputs ++ xs.pop ++ #[mac,bank,run])
      let markerType ← inferType source
      let ram := markerType.getAppArgs.back!
      let result := mkAppN (mkConst ``reportTaskImage_of_fields) (fixed ++ #[ram,source,work])
      mkLambdaFVars xs result
  checkReport232 `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenReturnedReportTaskImage true ret

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarPlannerReportAtSite
section
/-! # The complete report descriptor at the original planner site's native return -/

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
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter
attribute [local instance] portFintype
open CellMacro.Generator RoutingISA.CompactMachine
open Lean Meta Elab Term
set_option cleanup.letToHave false
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

local elab "sourceReport232 " mode:ident name:ident " via " src:ident n:num " => " body:term :
    command => Lean.Elab.Command.liftTermElabM do
  let owner := `OAI.Computability.BorderVNP.Diagonal
  let f := owner ++ src.getId
  let result ← bindReport232 f n.getNat fun _ => elabTerm body none
  checkReport232 (owner ++ name.getId) (mode.getId == `proof) result

/- At any original full return, the selected physical arena supplies all
planner report extents, marker ranks and scalar operands at the site's own
recorded source memory. -/
sourceReport232 proof SignedCalendarAt.frozenPlannerReportImageOnReturn
    via SignedCalendarAt.frozenReturnedReportTaskImage 58 =>
  fun {siteRAM : Memory (b.physical.word (l+1))} (same : siteRAM=ret.val.2.2) =>
    have packet := cal.frozenReturnedReportTaskImage grid qpos position chart reader chargeFit routing values h p encoded
      wire u pin ret
    have task := (cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit).symm.trans
      (cal.frozenEarlyTask grid qpos position chart reader chargeFit)
    have frame := cal.frozenSites_frame grid qpos position chart reader chargeFit u
    have directories := (cal.frozenSourceRoom grid qpos position chart reader chargeFit).1
    SignedPrep.ReportTaskImage.atSite task directories.symm frame same packet

/-- The installed code is the only changed input of the return. Reuse the
complete public memory, register and source layout from the native return. -/
local elab "installedReport232 " machine:term:max body:term : command => Lean.Elab.Command.liftTermElabM do
  let fn := ``SignedCalendarAt.frozenPlannerReportImageOnReturn
  let cert ← bindReport232 fn 57 fun xs => do
    let rest ← instantiateForall (← getConstInfo fn).type xs
    let some run ← whnfUntil rest.bindingDomain! ``RoutingISA.Evaluator.Returns
      | throwError "expected a native report computation"
    let code ← elabTerm machine none
    synthesizeSyntheticMVarsNoPostponing
    let newRun := mkAppN run.getAppFn (run.getAppArgs.set! 3 (← instantiateMVars code))
    withLocalDeclD `ret newRun fun ret => do
      let proof ← elabTerm body none
      synthesizeSyntheticMVarsNoPostponing
      mkLambdaFVars #[ret] (← instantiateMVars proof)
  checkReport232 `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenPlannerReportImageOnInstalledReturn true cert

/- The selected lookup uses the installed cell macro. On its actual return,
the signed native library executes exactly that macro, preserving the final
registers and RAM of the source site. -/
installedReport232
  (install SparseExterior.driver (l+1)
    (TeamSiteEvents.macros (w:=b.physical.word (l+1)) (siteLibrary SparseExterior.driver) (nativeClock (l+1))))
  fun {siteRAM : Memory (b.physical.word (l+1))} (same : siteRAM=ret.val.2.2) =>
    let native := ret.changeInputs rfl (siteLibrary_installed (w:=b.physical.word (l+1)) SparseExterior.driver (l+1)).symm rfl rfl
    cal.frozenPlannerReportImageOnReturn grid qpos position chart reader chargeFit routing values h p
      encoded wire u pin native same

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarPlannerSourceSlots
section
/-! # Original source slots on the installed planner report -/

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
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

open Lean Meta Elab Term
set_option cleanup.letToHave false
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

/-- Transport the statement about published pointers along one of the
two recorded equalities, without rebuilding either network or directory. -/
private meta def transportSlots232 (claim proof equal : Expr) : MetaM (Expr × Expr) := do
  let some (α,before,after) := (← inferType equal).eq? | throwError "expected a slot identity"
  withLocalDeclD `arg α fun x => do
    let sourceTerm ← if before.isAppOf ``SignedCalendarAt.frozenTask then do
        let some explicit ← whnfUntil before ``JointSchedule.frozenSignedTask
          | throwError "missing original frozen task"
        pure explicit
      else pure before
    let key := sourceTerm.getAppFn.constName!
    let arity := sourceTerm.getAppNumArgs
    let openTerm := claim.replace fun t => if t.isAppOfArity key arity then some x else none
    unless openTerm.containsFVar x.fvarId! do throwError "missing source slot operand {key}"
    let context ← mkLambdaFVars #[x] openTerm
    let next := openTerm.replaceFVar x after
    return (next, ← mkEqMP (← mkCongrArg context equal) proof)

/- At the control address used by the planner's report lookup, each published
original pointer selects its sewn destination in the planner's cell bank. -/
run_cmd Lean.Elab.Command.liftTermElabM do
  let fn := ``SignedCalendarAt.frozenIssuedPublishedSourceSlots
  let cert ← bindReport232 fn 53 fun xs => do
    let base := xs.extract 0 49
    let source := mkAppN (mkConst fn) xs
    let control := mkAppN (mkConst ``SignedCalendarAt.frozenPlannerReportControl) base
    let early := mkAppN (mkConst ``SignedCalendarAt.frozenEarlyTask) base
    let planner := mkAppN (mkConst ``SignedCalendarAt.frozenPlannerTask_eq) base
    let task ← mkEqTrans (← mkEqSymm early) planner
    let (ty,pr) ← transportSlots232 (← inferType source) source task
    let (_,done) ← transportSlots232 ty pr (← mkEqSymm control)
    return done
  checkReport232 `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenPlannerPublishedSourceSlots true cert

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarMarkedAssignedReportFields
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Every emitted field of the marked calendar and its actual selected reports -/

namespace Diagonal

universe u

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

open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyCellReports CellMacro.Generator
open Shortening.PublicCapacity Diagonal.CellEntries
open Packing.RoutingOutputs Diagonal.ExternalSew CellPacketGeometry TerminalCells
open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History CellPacketGeometry.History.Native
open RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena RoutingISA.FragmentRows
open Packing.RoutingOutputs RoutingISA.Pins DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator
open _root_.OAI.Computability.BorderVNP.Cube.Physical.NativeAssignments Packing.CellAddresses

open Lean Meta Elab Term
set_option cleanup.letToHave false
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

/-- Read the physical rows and the two issue rules at exactly the same
parameters as the funded interval theorem, including the selected route. -/
local elab "nativeReport232 " mode:ident body:term : command => Lean.Elab.Command.liftTermElabM do
  let fieldMode := mode.getId == `fieldRun
  let name := if fieldMode then
      `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenMarkedAssignedReportFields
    else `OAI.Computability.BorderVNP.Diagonal.fundedEmissionOfMarkedSite
  let fn := ``SignedCalendarAt.frozenFundedReportIntervals
  let cert ← bindReport232 fn 54 fun xs => do
    let applied := mkAppN (mkConst fn) xs
    let .letE _ _ received _ _ ← inferType applied | throwError "missing received row data"
    let some rows ← whnfUntil received ``SeedPlan.signedReceivedRows
      | throwError "expected the selected route's original rows"
    let args := rows.getAppArgs
    unless args.size == 63 do throwError "unexpected physical parameters {args.size}"
    let issue := if fieldMode then ``SeedPlan.issuedCalibratedSparseFields else
      ``SeedPlan.issuedCandidateReportEmission
    let rule := mkAppN (mkConst issue [.zero]) (args.push xs.back!)
    let rt ← inferType xs[52]!
    let core := rt.getAppArgs[rt.getAppNumArgs - 2]!
    let ctlEq := mkAppN (mkConst ``SignedCalendarAt.frozenPlannerReportControl) (xs.extract 0 49)
    let some (_,ctl,_) := (← inferType ctlEq).eq? | throwError "missing the planner's control base"
    let some base ← whnfUntil ctl ``controlsBase | throwError "missing report addresses"
    let tabs := mkAppN (mkConst ``bases) base.getAppArgs.pop
    let liveCount := base.getAppArgs.back!
    withLetDecl `issuedRows232 (← inferType rows) rows fun row => do
      withLetDecl `issuedRule232 (← inferType rule) rule fun request => do
        withLetDecl `core (← inferType core) core fun coreVar => do
          withLetDecl `ctl (← inferType ctl) ctl fun control => do
            withLetDecl `tabs (← inferType tabs) tabs fun layout => do
              withLetDecl `liveCount (← inferType liveCount) liveCount fun count => do
                let proof ← elabTerm body none
                synthesizeSyntheticMVarsNoPostponing
                mkLetFVars #[row,request,coreVar,control,layout,count] (← instantiateMVars proof)
  checkReport232 name false cert

/-- The pointer map and both depth parameters are already attached to
the selected planner's published directory. -/
local elab "publishedParameter232% " receipt:ident index:num : term => do
  let src ← getFVarFromUserName receipt.getId
  let some ex ← whnfUntil (← inferType src) ``Exists | throwError "missing published directory"
  let pair := ex.getAppArgs.back!.bindingBody!
  let out := pair.getAppArgs[0]!
  unless out.isAppOfArity ``CellPacketGeometry.History.Native.Published 12 do
    throwError "unexpected publication {out.getAppFn.constName?} {out.getAppNumArgs}"
  let parameter := out.getAppArgs[index.getNat]!
  if parameter.hasLooseBVars then throwError "dependent directory parameter"
  return parameter

/- For this actual report and the received rows chosen at every team, use the marked geometry
and the launched clock to construct all the sparse fields and their original ordinals. -/
/-- Preserve the named sparse-field predicate on the exported type. The
issue rule returns its expanded existential, which the kernel identifies
with this predicate. Later consumers need the predicate's operands. -/
local elab "assignedClaim232% " expected:term:max supplied:term:max : term => do
  let proof ← elabTerm supplied none
  let claim ← elabTerm expected (some (mkSort .zero))
  return mkApp2 (mkConst ``id [.zero]) claim proof

nativeReport232 fieldRun
  fun (src : ∀ t, ReportAssignments ((issuedRows232).cells t))
    {pub : RoutingISA.Arg → Word (b.physical.word (l+1))} {mac : TeamOpcode.Macros (b.physical.word (l+1)) 8} {reg : RoutingISA.Bank (b.physical.word (l+1))} {mem : Memory (b.physical.word (l+1))}
    (run : Returns prepareCellReports pub mac reg mem) {banks : CellBanks.Layout}
    {sourceCursor : ReportCursor} {sourceDescription : ℕ}
    (cut : SignedPrep.ReportArgumentCut run (src u) sourceCursor sourceDescription)
    (input : FreePort (b.physical.teamsPred (l+1)) (stretch b.ρ (l+1)) ((UniversalMachine.programPrefix (cube.signedSiteProgram paid)).length+(cutWidth (l+1)+(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1)))))) → Bool)
    {ram : ℕ → ℕ} (marked : cal.frozenIssuedMarkers grid qpos position chart reader chargeFit values hist ram) =>
    let assigned := cal.frozenPlannerPublishedSourceSlots grid qpos position chart reader chargeFit values hist marked
    let quotas := cal.frozenPrivateFunding grid qpos position chart reader chargeFit funding
    let finished := cal.frozenIssuedDirectory_returned grid qpos position chart reader chargeFit values hist ram marked.1
    let anchor := ((cal.frozenSpliceBounds grid)).2.1.block
    let adj := GridHosts.gridRoom (V:=(GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)))) (SewnTape.wiring (regs:=64) (w:=(b.physical.word (l+1))) (ec:=(Wires.sortExponent (block (((scales.τ:ℝ)/5)) (l+1)))) (width:=(b.physical.word (l+1))+1) (cube.signedSiteProgram paid) ((cal.sites.choose)).fits (((cal.frozenSites grid qpos position chart reader chargeFit)).enrichedFree (cube.signedSiteProgram paid) ((signedProgram (cube.cubeID paid)).program) (l+1) (Wires.sortExponent (block (((scales.τ:ℝ)/5)) (l+1))) (TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((pairedTableParameters (l+1) ((stretch b.σ (l+1)))+2)*((adv (adviceScale b.σ b.ρ (l+1)))+6))) Fintype.card_pos
    let network := EnrichedTape.network (pins:=((pairedTableParameters (l+1) ((stretch b.σ (l+1)))+2)*((adv (adviceScale b.σ b.ρ (l+1)))+6))) (cube.signedSiteProgram paid) ((cal.sites.choose)).fits position (((cal.frozenSites grid qpos position chart reader chargeFit)).enrichedFree (cube.signedSiteProgram paid) ((signedProgram (cube.cubeID paid)).program) (l+1) (Wires.sortExponent (block (((scales.τ:ℝ)/5)) (l+1))) (TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) grid.count
      ((cal.seed.choose)).compiled.machine (((cal.seed.choose)).frozenLeaf (tapeTemplate (R:=(b.physical.teamsPred (l+1))) (r:=(stretch b.ρ (l+1))) (link:=(TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (regs:=64) (w:=(b.physical.word (l+1))) (e:=(Wires.sortExponent (block (((scales.τ:ℝ)/5)) (l+1)))) (width:=(b.physical.word (l+1))+1) (k:=l) (a:=(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))))) ((cube.signedSiteProgram paid)) ((cal.sites.choose)).fits (((pairedTableParameters (l+1) ((stretch b.σ (l+1)))+2)*((adv (adviceScale b.σ b.ρ (l+1)))+6)))) ((Fintype.equivFin (Fin (Fintype.card (Cube D)) → Deck ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)+2))).symm) position (cal.frozenWitness) (ParseTable.signedLiteralCode (s:=(stretch b.σ (l+1))) ord) ((Fintype.equivFin ((((cal.frozenWitness)).routedFine position).Site)).toEmbedding) ((Fintype.equivFin ((((cal.frozenWitness)).routedFine position).Edge)).toEmbedding) ((Fintype.equivFin (Fin ((stretch b.ρ (l+1))) × Fin (publicWidth ((tapeTemplate (R:=(b.physical.teamsPred (l+1))) (r:=(stretch b.ρ (l+1))) (link:=(TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (regs:=64) (w:=(b.physical.word (l+1))) (e:=(Wires.sortExponent (block (((scales.τ:ℝ)/5)) (l+1)))) (width:=(b.physical.word (l+1))+1) (k:=l) (a:=(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))))) ((cube.signedSiteProgram paid)) ((cal.sites.choose)).fits (((pairedTableParameters (l+1) ((stretch b.σ (l+1)))+2)*((adv (adviceScale b.σ b.ρ (l+1)))+6)))))))).toEmbedding) values (fun _ : Unit => false)) rfl hist
    let pinsOn := fillFree anchor adj input (fun _ => false)
    let idsAt := (finProdFinEquiv.toEmbedding : FreeBlock (b.physical.teamsPred (l+1)) (GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) ↪ Fin (((b.physical.teamsPred (l+1))+1)*(GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)))))
    let data := Fragments.endData network core.cell core.edgeID idsAt pinsOn
      (routedEnds network core.cell core.owners core.slot rt.val)
    let path := pathSupply network core.cell core.edgeID core.portID core.owners core.slot pinsOn rt.val
    let issue := issuedRule232 src run anchor adj input core.owner core.owner (fun _ => rfl)
      (hdr:=header*logWidth (stretch b.ρ (l+1)) (l+1)) (depth₀:=publishedParameter232% assigned 5) (depth₁:=publishedParameter232% assigned 6)
      (banks:=banks) (cursor:=((cal.frozenTask grid qpos position chart reader chargeFit)).after.reportCursor) (ctl:=ctl) (offsets:=tabs.ends) («liveBase»:=tabs.livePairs)
      (portCount:=liveCount) (publishedParameter232% assigned 4) (publishedParameter232% assigned 9) ram (args:=assigned.choose)
    PLift.up <| fun seed allocation fit cc emission owned bankStart stride wiring counts address memories here wordsAt
      {rawBase : ℕ} {placed : Memory (b.physical.word (l+1))} {written : ℕ → ℕ} {I : Type} [Fintype I]
      {host : I → Fin (CoverScale.sites (Cube D) (EnrichedOuter.depth S ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)+1) (epochs scales.τ (l+1))))} {idx : I ↪ ℕ} {width : I → ℕ} {pins : RoutingISA.Pins.Layout} slotted keep arenaFit =>
      assignedClaim232% (SparseEmission.AssignedFields emission issuedRows232 u (src u)
        (pub 0).val tabs.ends ctl tabs.livePairs liveCount data
        (fun c => suppliedSize network (fun v => (core.cell v).val) c) (fun c => List.ofFn (path c)))
      (issue seed allocation (SignedPrep.PreparedReportInput.physicalHeaders seed allocation) (cut.assignmentWithSeed seed)
        fit cc emission owned bankStart stride wiring counts address memories here wordsAt
        (rawBase:=rawBase) (placed:=placed) (written:=written) (host:=host) (index:=idx) (width:=width) (pinRegion:=pins)
        slotted keep arenaFit rfl assigned.choose_spec.1 assigned.choose_spec.2
        assigned.choose_spec.1.1 assigned.choose_spec.1.2.1
        hm quotas.1.batch quotas.1.short quotas.1.gadgets quotas.2.1 core.owner_site
        (by simpa only [one_mul] using quotas.1.scale) quotas.2.2.2.1 quotas.2.2.2.2.1 quotas.2.2.2.2.2.1
        quotas.2.2.2.2.2.2.1 (fun c => ⟨(finished c).1,(finished c).2 (header*logWidth (stretch b.ρ (l+1)) (l+1))⟩))
  
-- The ordinal reader consumes this named predicate without unfolding it.
run_cmd Lean.Elab.Command.liftTermElabM do
  let ci ← getConstInfo ``SignedCalendarAt.frozenMarkedAssignedReportFields
  forallBoundedTelescope ci.type (some 67) fun _ ty => do
    let some package ← whnfUntil ty ``PLift | throwError "missing field package"
    forallTelescopeReducing package.getAppArgs[0]! fun _ result => do
      unless result.isAppOf ``SparseEmission.AssignedFields do
        throwError "lost the registered field predicate {result.getAppFn.constName?}"

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarMarkedReportEmission
nativeReport232 scheduledRun
  fun {pub : RoutingISA.Arg → Word (b.physical.word (l+1))} {mac : TeamOpcode.Macros (b.physical.word (l+1)) 8} {regs : RoutingISA.Bank (b.physical.word (l+1))} {ownedMem : Memory (b.physical.word (l+1))}
    (stage : OpenSuffix.Inputs) (advance : Returns SignedPrep.controls pub mac regs ownedMem)
    (run : Returns prepareCellReports pub mac advance.val.2.1 advance.val.2.2)
    (axis : Fin (cube.pred+1))
    (input : FreePort (b.physical.teamsPred (l+1)) (stretch b.ρ (l+1)) ((UniversalMachine.programPrefix (cube.signedSiteProgram paid)).length+(cutWidth (l+1)+(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1)))))) → Bool)
    {ram : ℕ → ℕ} (marked : cal.frozenIssuedMarkers grid qpos position chart reader chargeFit values hist ram) =>
    let planner := cal.frozenPlannerTask grid qpos position chart reader chargeFit
    let assigned := cal.frozenPlannerPublishedSourceSlots grid qpos position chart reader chargeFit values hist marked
    let owners := cal.frozenIssuedOriginalReceiver grid qpos position chart reader chargeFit values hist marked
    let quotas := cal.frozenPrivateFunding grid qpos position chart reader chargeFit funding
    let intervals := cal.frozenFundedReportIntervals grid qpos position chart reader chargeFit funding values hist rt u
    let finished := cal.frozenIssuedDirectory_returned grid qpos position chart reader chargeFit values hist ram marked.1
    let anchor := ((cal.frozenSpliceBounds grid)).2.1.block
    let adj := GridHosts.gridRoom (V:=(GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)))) (SewnTape.wiring (regs:=64) (w:=(b.physical.word (l+1))) (ec:=(Wires.sortExponent (block (((scales.τ:ℝ)/5)) (l+1)))) (width:=(b.physical.word (l+1))+1) (cube.signedSiteProgram paid) ((cal.sites.choose)).fits (((cal.frozenSites grid qpos position chart reader chargeFit)).enrichedFree (cube.signedSiteProgram paid) ((signedProgram (cube.cubeID paid)).program) (l+1) (Wires.sortExponent (block (((scales.τ:ℝ)/5)) (l+1))) (TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((pairedTableParameters (l+1) ((stretch b.σ (l+1)))+2)*((adv (adviceScale b.σ b.ρ (l+1)))+6))) Fintype.card_pos
    let issue := issuedRule232 stage advance run anchor adj input core.owner core.owner (fun _ => rfl)
      (hdr:=header*logWidth (stretch b.ρ (l+1)) (l+1)) (depth₀:=publishedParameter232% assigned 5) (depth₁:=publishedParameter232% assigned 6)
      (axis:=axis) (cursor:=planner.after.reportCursor) (ctl:=ctl) (offsets:=tabs.ends) («liveBase»:=tabs.livePairs)
      (portCount:=liveCount) (publishedParameter232% assigned 4) (publishedParameter232% assigned 9) ram (args:=assigned.choose)
    PLift.up <| fun ready place low fromHost seed alloc headers fit cc emission owned wiring counts address memories here wordsAt
      {rawBase : ℕ} {placed : Memory (b.physical.word (l+1))} {written : ℕ → ℕ} {I : Type} [Fintype I]
      {host : I → Fin (CoverScale.sites (Cube D) (EnrichedOuter.depth S ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)+1) (epochs scales.τ (l+1))))} {idx : I ↪ ℕ} {width : I → ℕ} {pins : RoutingISA.Pins.Layout} slotted keep arenaFit =>
      issue ready place low rfl intervals.1 fromHost (fun c j inside => (owners c j).mp inside)
        seed alloc headers fit cc emission owned wiring counts address memories here wordsAt
        (rawBase:=rawBase) (placed:=placed) (written:=written) (host:=host) (index:=idx) (width:=width) (pinRegion:=pins)
        slotted keep arenaFit rfl assigned.choose_spec.1 assigned.choose_spec.2 hm quotas.1.batch quotas.1.short
        quotas.1.gadgets quotas.2.1 core.owner_site (by simpa only [one_mul] using quotas.1.scale)
        quotas.2.2.2.1 quotas.2.2.2.2.1 quotas.2.2.2.2.2.1 quotas.2.2.2.2.2.2.1
        (fun c => ⟨(finished c).1,(finished c).2 (header*logWidth (stretch b.ρ (l+1)) (l+1))⟩)
  

private meta def projectEmission232 (statement : Bool) : MetaM Expr := do
  let fn ← mkConstWithLevelParams ``fundedEmissionOfMarkedSite
  forallBoundedTelescope (← inferType fn) (some 65) fun xs _ => do
    let witness := mkProj ``PLift 0 (mkAppN fn xs)
    if statement then mkForallFVars xs (← inferType witness)
    else mkLambdaFVars xs witness

local elab "emissionStatement232%" : term => projectEmission232 true

/-- At the true original program and report layout the marked site directory supplies all
selected scalars, report sizes, receiver addresses, and private time bounds. -/
theorem SignedCalendarAt.frozenMarkedReportEmission : emissionStatement232% := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← projectEmission232 false)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end
