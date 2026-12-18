module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Local amalgamation of OpenAI/math sources. Original notices follow.
public import OAI.Computability.BorderVNP.DiagonalCalendarPhysicalLookup
public import OAI.Fused.W0203
public import OAI.Fused.W0211
public import OAI.Grouped.G070
public import OAI.Fused.W0198
public import OAI.Grouped.G068
public import OAI.Grouped.G073
public import OAI.Fused.W0224
public import OAI.Fused.W0191
public import OAI.Fused.W0206
public import OAI.Fused.W0228
public import OAI.Fused.W0186
public import OAI.Fused.W0167
public import OAI.Fused.W0155
public import OAI.Fused.W0210
public import OAI.Fused.B0357
public import OAI.Fused.W0218
public import OAI.Fused.W0209
public import OAI.Fused.W0227
public import OAI.Fused.W0223HostWords
public import OAI.Fused.W0212
public import OAI.Fused.W0174
public import OAI.Fused.W0205
public import OAI.Fused.W0178
public import OAI.Fused.W0213
public import OAI.Fused.B0022
public import OAI.Computability.BorderVNP.DiagonalSelectedCalendarObservation
public import OAI.Grouped.G072
public import OAI.Grouped.G001
public import OAI.Fused.W0248b
public import OAI.Computability.BorderVNP.DiagonalCalendarLookupPacketLabels
public import OAI.Fused.W0231p0

public meta import OAI.Fused.B0357
public meta import OAI.Fused.W0155
public meta import OAI.Fused.W0144

@[expose] public section

-- Export the state-transport lemma used in the public window statement.
-- SOURCE OAI.Computability.BorderVNP.DiagonalRestoredPublicationState
section
/-! # The native publication at the pin state of its registered site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta PackedHistoryCircuit RoutingISA.Evaluator.SignedPrep

universe u v w

theorem onIssuedReturnedState {M : Sort u} {B : Sort v} {R : Sort w}
    (P : M → B → R → Prop) {mac mac' : M} {bank bank' : B} {ram ram' : R}
    (hm : mac=mac') (hb : bank=bank') (hr : ram=ram') (publication : P mac bank ram) :
    P mac' bank' ram' := by
  cases hm; cases hb; cases hr
  exact publication

private meta def issuedStateIndex (application : Expr) (name : Name) : MetaM Nat := do
  let mut signature := (← getConstInfo application.getAppFn.constName!).type
  for i in [:application.getAppNumArgs] do
    let .forallE n _ body _ := signature | throwError "missing the pin-state argument {name}"
    if n == name then return i
    signature := body
  throwError "the native pin has no argument named {name}"

/-- The original publication with its registered processor fields, macro
library, register bank and memory. All four equalities come from this
return's chosen fields and the boot node that actually ran the pin. -/
meta def restoreIssuedPublicationOnReturn (receipt site : Expr) : MetaM Expr := do
  let published ← restorePublicationFields receipt site
  let same ← restoredPinEvidence site receipt
  let some pin ← whnfUntil (← inferType published) ``PublishedPin
    | throwError "expected the restored physical publication"
  let some candidate ← whnfUntil (← inferType site) ``CandidateSite
    | throwError "expected the site of the original return"
  let macroIndex ← issuedStateIndex pin `mac
  let bankIndex ← issuedStateIndex pin `postPin
  let ramIndex ← issuedStateIndex pin `pinMem
  let oldMacro := pin.getAppArgs[macroIndex]!
  let oldBank := pin.getAppArgs[bankIndex]!
  let oldRam := pin.getAppArgs[ramIndex]!
  let newMacro := candidate.getAppArgs[← issuedStateIndex candidate `mac]!
  let newBank := candidate.getAppArgs[← issuedStateIndex candidate `reg]!
  let newRam := candidate.getAppArgs[← issuedStateIndex candidate `mem]!
  let M ← inferType oldMacro
  let B ← inferType oldBank
  let R ← inferType oldRam
  let family ← withLocalDeclD `mac M fun mac =>
    withLocalDeclD `bank B fun bank =>
      withLocalDeclD `ram R fun ram => do
        let args := (pin.getAppArgs.set! macroIndex mac).set! bankIndex bank |>.set! ramIndex ram
        mkLambdaFVars #[mac,bank,ram] (mkAppN pin.getAppFn args)
  return mkAppN (mkConst ``onIssuedReturnedState [← getLevel M,← getLevel B,← getLevel R])
    #[M,B,R,family,oldMacro,newMacro,oldBank,newBank,oldRam,newRam,
      same.macros,same.registers,same.memory,published]

/-- The publication at its selected site's native fields, instruction library
and pin-return state. -/
elab (name := publicationOnIssuedReturn) "restoredIssuedPublicationOnReturn%" receipt:term:max site:term:max : term => do
  restoreIssuedPublicationOnReturn (← Elab.Term.elabTerm receipt none) (← Elab.Term.elabTerm site none)

end Diagonal

end BorderVNP
end Computability
end OAI
end



-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalFieldGeometry
section
/-! # The physical geometry and network at an enrolled original field -/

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

open Lean Meta Elab Term

meta def serviceAt (valid : Expr) (op : Name) : TermElabM Expr := do
  forallBoundedTelescope (← inferType valid) (some 3) fun _ result => do
    let some check ← whnfUntil result ``SignedCalendarAt.FrozenRouteChecks
      | throwError "expected the physical route checks on all pins"
    let args := check.getAppArgs
    let params := (args.extract 0 (args.size-3)).push valid
    return mkAppN (← mkConstWithLevelParams op) params

/-- Store the exact statement exhibited by a family of geometry proofs. -/
def storeSelectedGeometry {P : Prop} (proof : P) : PSigma (fun q : Prop => q) := ⟨P, proof⟩

private meta def selectedInput250 (applied : Expr) (key : Name) : MetaM Expr := do
  let mut signature := (← getConstInfo applied.getAppFn.constName!).type
  for operand in applied.getAppArgs do
    if signature.bindingName! == key then return operand
    signature := signature.bindingBody!
  throwError "missing original parameter {key}"

/-- Apply the measured physical geometry and the registered network on the
very same packet, using its actual reading as the network index. -/
private meta def measuredAtField250 (task routing values hist u stages : Expr) : TermElabM Expr := do
  let left := mkProj ``And 0
  let right := mkProj ``And 1
  let evidence ← mkAppM ``Exists.choose_spec #[left stages]
  let native := right evidence
  let boot ← exprToSyntax (left (right (right native)))
  let pin ← exprToSyntax (left (right (right (right native))))
  let packet ← exprToSyntax (left (right (right (right (right native)))))
  let onPin ← exprToSyntax (left evidence)
  let localInput := fun (key : Name) => do exprToSyntax (← getFVarFromUserName key)
  let cal ← localInput `cal
  let oper ← localInput `oper
  let qp ← localInput `qpos
  let position ← localInput `position
  let chart ← localInput `chart
  let reader ← localInput `reader
  let fit ← localInput `chargeFit
  let layout ← `(SignedCalendarAt.frozenPlannerTask $cal ($oper).grid $qp $position $chart $reader $fit)
  let routeProof ← exprToSyntax routing
  let data ← exprToSyntax values
  let time ← exprToSyntax hist
  let team ← exprToSyntax u
  let measured ← elabTerm (← `(geometryFromNative% $layout $routeProof $data $time $team $boot $pin $packet $onPin)) none
  synthesizeSyntheticMVarsNoPostponing
  let measured ← instantiateMVars measured
  let physical := mkProj ``PLift 0 measured
  let image := left (right physical)
  let some footprint ← whnfUntil (← inferType image) ``SignedCalendarAt.frozenPacketImage
    | throwError "expected the original packet image"
  let network := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.plannerNetworkOnPacket)
    (task.getAppArgs.push values)
  let live := mkAppN (mkProj ``PLift 0 network) #[hist,footprint.getAppArgs.back!,image]
  return mkAppN (mkConst ``And.intro) #[← inferType physical, ← inferType live, physical, live]

/-- Restore the source wire, extent and frame from the original owner,
then read the recorded evidence at that owner's source exterior. -/
private meta def selectedAtField250 (xs native : Array Expr) (oper valid f : Expr) : TermElabM Expr := do
  let pin := mkProj ``Sigma 0 f
  let tail := mkProj ``Sigma 1 f
  let hist := mkProj ``Sigma 0 tail
  let report := mkProj ``Sigma 1 tail
  let assignment := mkProj ``Subtype 0 (mkProj ``Sigma 0 report)
  let claim := mkProj ``Prod 0 (mkProj ``Sigma 1 report)
  let task := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenPlannerTask) native.pop.pop
  let layout ← exprToSyntax task
  let actual ← exprToSyntax assignment
  let broadcast ← elabTerm (← `(SignedPrep.routeBroadcast ($layout).cube _ $actual)) none
  synthesizeSyntheticMVarsNoPostponing
  let declared ← instantiateMVars broadcast
  let ok := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenRouteAllowedForOwner)
    (native.pop ++ #[hist,assignment])
  let looked := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenLookupAt)
    (xs ++ #[pin,hist,claim,declared,ok])
  let some chosen ← whnfUntil (← inferType looked) ``PreparationFrame.SelectedLookupSites
    | throwError "expected the selected frame"
  let owner := mkApp (← serviceAt valid ``SignedCalendarAt.frozenIssuedOwnershipAtOriginalOfCandidates) f
  let some received ← whnfUntil (← inferType owner) ``PreparationFrame.ReturnedOwnershipAt
    | throwError "expected the original owner"
  let wire ← selectedInput250 received `L
  let frame ← selectedInput250 received `F
  let origin ← selectedInput250 received `origin
  let checked := mkApp3 valid pin hist claim
  let sites := mkProj ``CheckedRouteInputs 0 checked
  let same := mkApp (mkProj ``AdmittedPinnedFrames 1 sites) (mkProj ``Subtype 0 declared)
  let args := chosen.getAppArgs
  let restored := args.extract 0 (args.size-4) ++ #[wire,same,frame,args.back!]
  let atFrame := mkAppN chosen.getAppFn restored
  withLocalDeclD `selected atFrame fun selected => do
    let fn := Lean.mkConst ``PreparationFrame.SelectedLookupSites.returnedSiteStages chosen.getAppFn.constLevels!
    let stages := mkAppN fn (restored ++ #[selected,origin])
    let .forallE _ team _ _ ← whnf (← inferType stages) | throwError "expected a team"
    withLocalDeclD `u team fun u => do
      let proof ← measuredAtField250 task (← mkProjection oper `routing) native.pop.back! hist u (mkApp stages u)
      mkLambdaFVars #[f,selected,u] proof

/-- The lookup parameters are fixed by the actual execution and the
issued route. Read the field from that very route's prepared tuple. -/
private meta def checkedPhysicalFamily250 : TermElabM Expr := do
  let .defnInfo nativeRoster ← getConstInfo ``SignedCalendarAt.FrozenIssuingRoutes
    | throwError "expected the issuing route family"
  let lookup ← mkConstWithLevelParams ``SignedCalendarAt.frozenLookupAt
  forallBoundedTelescope (← inferType lookup) (some (nativeRoster.value.getForallArity-2)) fun xs next => do
    unless next.bindingName! == `i do throwError "expected the field's pin"
    let some pos ← xs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `oper)
      | throwError "expected the operative execution"
    let native := xs.set! pos (← mkProjection xs[pos]! `grid)
    let checks := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.FrozenRouteChecks) native
    forallBoundedTelescope (← inferType checks) (some 1) fun entries afterEntry => do
      let family ← forallBoundedTelescope afterEntry (some 3) fun fields _ =>
        mkForallFVars fields (mkAppN (mkAppN checks entries) fields)
      withLocalDeclD `valid family fun valid => do
        let service ← serviceAt valid ``SignedCalendarAt.issuedBareTupleAtOfCandidates
        let .forallE _ field _ _ ← whnf (← inferType service)
          | throwError "expected a registered field"
        let p ← withLocalDeclD `f field fun f => selectedAtField250 xs native xs[pos]! valid f
        let stored := mkApp2 (mkConst ``storeSelectedGeometry) (← inferType p) p
        mkLambdaFVars ((xs ++ entries).push valid) stored

set_option cleanup.letToHave false in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
-- Keep the whole shared witness in one safe definition. Each projection
-- is checked by the kernel within this single dependent application.
run_cmd Lean.Elab.Command.liftTermElabM do
  let name := `OAI.Computability.BorderVNP.Diagonal.physicalOnOriginal
  let base ← getConstInfo ``SignedCalendarAt.frozenLookupAt
  let value := ShareCommon.shareCommon (← instantiateMVars (← checkedPhysicalFamily250))
  if value.hasFVar || value.hasMVar || value.hasSorry then throwError "unclosed physical geometry"
  let ty := ShareCommon.shareCommon (← inferType value)
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := base.levelParams, type := ty, value,
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })
  let some _ := (← getEnv).toKernelEnv.find? name | throwError "unregistered physical geometry"
  addDocStringCore name "The selected physical geometry and its live packet network."

/-- Read the exact statement and proof from the physical geometry witness. -/
private meta def physicalProjection (asType : Bool) : MetaM Expr := do
  let physical ← mkConstWithLevelParams ``physicalOnOriginal
  forallTelescope (← inferType physical) fun params _ => do
    let inst := mkAppN physical params
    if asType then mkForallFVars params (mkProj ``PSigma 0 inst)
    else mkLambdaFVars params (mkProj ``PSigma 1 inst)

local elab "selectedPhysicalType%" : term => physicalProjection true

set_option cleanup.letToHave false in
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 18000 in
/-- Every enrolled original field and team have compatible physical geometry
and writer network on their own admitted site. -/
theorem SignedCalendarAt.registeredPhysicalOnOriginalSelection :
    selectedPhysicalType% := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← physicalProjection false)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


