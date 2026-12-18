module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Modified for the MO-444412 build. Imports and compatibility changes are recorded in audit/.
public import OAI.Computability.BorderVNP.DiagonalCalendarPhysicalLookup
public import OAI.Computability.BorderVNP.DiagonalCalendarSuppliedHostSource
public import OAI.Fused.W0178
public import OAI.Fused.W0206
public import OAI.Fused.W0168
public import OAI.Grouped.G073
public import OAI.Fused.B0357
public import Lean.Util.ShareCommon

@[expose] public section

/-! # Host words on each returned original report frame

The selected lookup fixes the original native exterior, returned team history
and report-frame coordinates. The packaged family retains the original
sixteen operands of the host read and the resulting proof at those operands. -/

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
open Lean Meta Elab Term

def packHostResult {P : Prop} (proof : P) : (p : Prop) ×' p := ⟨P,proof⟩
def packHostFamily {T : Type} (family : T) : (t : Type) ×' t := ⟨T,family⟩

private meta def closeHostFamily (xs : Array Expr) (proof : Expr) : MetaM Expr := do
  let p ← instantiateMVars proof
  if p.hasMVar then throwError "cannot retain a host proof with unresolved arguments"
  let paired := mkAppN (Lean.mkConst ``packHostResult) #[← inferType p,p]
  let family ← mkLambdaFVars xs paired (generalizeNondepLet:=false)
  return ShareCommon.shareCommon (mkAppN (Lean.mkConst ``packHostFamily) #[← inferType family,family])

local elab "callableBareHost%" source:term:max worker:term:max fixed:term:max plan:term:max routing:term:max values:term:max hist:term:max frame:term:max : term => do
  let ctx ← getLCtx
  let letIDs := ctx.getFVarIds
  let concrete (piece : Syntax) := do instantiateMVars (← zetaDeltaFVars (← elabTerm piece none) letIDs)
  let sibling ← concrete source
  let reader ← concrete worker
  let held ← concrete fixed
  let sc ← exprToSyntax sibling
  let rc ← exprToSyntax reader
  let fc ← exprToSyntax held
  let pc ← exprToSyntax (← concrete plan)
  let oc ← exprToSyntax (← concrete routing)
  let vc ← exprToSyntax (← concrete values)
  let hc ← exprToSyntax (← concrete hist)
  let frames ← concrete frame
  let take ← elabTerm (← `(originalHostAtSibling% $rc $sc)) none
  let frame ← elabTerm (← `(originalLookupFrame% $sc)) none
  let fr ← exprToSyntax frame
  forallBoundedTelescope (← inferType take) (some 16) fun history _ => do
    unless history.size==16 do throwError "the genuine source has a different original report arity"
    let args ← history.mapM exprToSyntax
    let x ← elabTerm (← `((($fr).replay $fc $(args[0]!)).1)) none
    let out ← exprToSyntax x
    let result ← elabTerm (← `(applyOriginalHostOnReplay% $rc $sc $out at [$args,*])) none
    let .forallE fitsName fitsDomain _ _ ← whnf (← inferType result) | throwError "missing physical fits family"
    unless fitsName == `fits do throwError "expected the original fits family, got {fitsName}"
    let (fits,heads) ← forallBoundedTelescope fitsDomain (some 1) fun team _ => do
      unless team.size == 1 do throwError "the original fit is not indexed by its team"
      let t ← exprToSyntax team[0]!
      let place ← elabTerm (← `(nativeHostPublicationAt% $pc $oc $vc $hc $sc $out $t)) none
      let address ← exprToSyntax (mkApp frames team[0]!)
      let observed ← exprToSyntax place
      let setup ← elabTerm (← `(hostSetupAtFrame% $address $observed)) none
      let first := mkProj ``And 0 setup
      let next := mkProj ``And 1 setup
      return (← mkLambdaFVars team first, ← mkLambdaFVars team next)
    let allFits := mkApp result fits
    let .forallE headsName _ _ _ ← whnf (← inferType allFits) | throwError "missing genuine frame heads"
    unless headsName == `heads do throwError "expected the original header family, got {headsName}"
    let physical := mkApp allFits heads
    closeHostFamily history physical

-- The selected lookup already quantified the calendar, prepared execution,
-- packet, and admitted report. Use that exact telescope for all 56 operands.
local elab "collectBareHost " body:term : command =>
    Lean.Elab.Command.liftTermElabM do
  let lookup ← mkConstWithLevelParams ``SignedCalendarAt.frozenLookupAt
  let value ← forallBoundedTelescope (← inferType lookup) (some 56) fun all _ => do
    unless all.size == 56 do throwError "expected all operands of the admitted lookup"
    let term ← elabTerm body none
    synthesizeSyntheticMVarsNoPostponing
    mkLambdaFVars all (← instantiateMVars term) (generalizeNondepLet := false)
  let result := ShareCommon.shareCommon (← levelMVarToParam value)
  if result.hasFVar || result.hasMVar || result.hasSorry then throwError "incomplete host family"
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.originalBareOwnedHostFamily
  let type ← inferType result
  let levels ← getLevelNames
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := levels.reverse, type, value := result
    hints := .regular (getMaxHeight (← getEnv) result + 1), safety := .safe })
  addDocStringCore name "The before-report host words for the same returned ownership, using both measured frame fields."

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
collectBareHost
  let selected := cal.frozenLookupAt oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let worker := (cal.frozenHostSourceOfSites oper qpos position chart reader chargeFit values h i hist claim raw).2
  let frames := cal.frozenSites_frame oper.grid qpos position chart reader chargeFit
  callableBareHost% selected worker (cal.frozenRouteBlock chart reader chargeFit) (cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit) oper.routing values hist frames

/-- Apply a packaged family at its native arguments and return its proof. -/
elab "applyBareFamily% " family:term:max " at " "[" args:term,* "]" : term => do
  let bundle ← elabTerm family none
  let xs ← args.getElems.mapM (fun arg => elabTerm arg none)
  return mkProj ``PSigma 1 (mkAppN (mkProj ``PSigma 1 bundle) xs)

end Diagonal

end BorderVNP
end Computability
end OAI
