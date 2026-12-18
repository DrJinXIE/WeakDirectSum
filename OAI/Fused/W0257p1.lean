module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Local amalgamation of OpenAI/math sources. Original notices follow.
public import OAI.Fused.W0163
public import OAI.Computability.BorderVNP.DiagonalCalendarIssuedRowEmission
public import OAI.Computability.BorderVNP.DiagonalCalendarBareOwnedHostWords
public import OAI.Computability.BorderVNP.DiagonalCalendarLookupHostKeys
public import OAI.Fused.W0232
public import OAI.Fused.W0057
public import OAI.Fused.B0022
public meta import OAI.Fused.B0022
public import OAI.Fused.W0167
public import OAI.Fused.W0178
public import OAI.Fused.W0220
public import OAI.Fused.W0249a
public import OAI.Grouped.G068
public import OAI.Fused.W0211
public import OAI.Fused.W0210
public import OAI.Fused.W0203

@[expose] public section

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarLookupArgumentEmission
section
/-! # Funding the argument on the original installed source

The returned source supplies the actual words and slotted writer to the local
emission on that same report, including the public registers retained there.
-/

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

open BorderVNP.Cube.Physical BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit
open JointHeader Routing RoutingISA.Evaluator.SignedPrep CellEntries
open Packing.RoutingOutputs RoutingISA.SignedTaskArena GeometryFrameEncoding
open VPVNP.VerifierNetwork BorderVNP.PackedHistoryCircuit

set_option cleanup.letToHave false
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000

open CellPacketGeometry.History.Native FiniteEvaluator SignedPrep FragmentRows CellDispatch


def storeIssuedArgument_W0257p1 {P : Prop} (proof : P) : PSigma (fun Q : Prop => Q) :=
  ⟨P,proof⟩

open Lean Meta Elab Term in
local elab "atReportedPrefix% " family:ident " [" parameters:ident,* "]" : term => do
  let readLocal (id : TSyntax `ident) : TermElabM Expr := do
    let val ← getFVarFromUserName id.getId
    addTermInfo' id val
    return val
  let report ← readLocal family
  let values ← parameters.getElems.mapM readLocal
  return mkAppN report values

theorem storedAtPublicFrame {w base observed frame : ℕ}
    {published placed : VPVNP.BurstRAM.Memory w} {rows : List Packing.Directory.Row}
    (publicFrame : observed=frame) (stored : published=Packing.Directory.ISA.publish placed frame base rows) :
    published=Packing.Directory.ISA.publish placed observed base rows := by
  cases publicFrame
  exact stored

open Lean Meta Elab Term in
/-- Read the publication at the frame in this original operand. -/
local elab "storedAtOperand%" recorded:term:max frame:term:max : term => do
  let stored ← elabTerm recorded none
  let same ← elabTerm frame none
  let some supplied ← whnfUntil (← inferType stored) ``Eq | throwError "expected the stored directory"
  let some earlier ← whnfUntil supplied.getAppArgs[2]! ``Packing.Directory.ISA.publish
    | throwError "expected the actual directory publisher"
  let some frameEq ← whnfUntil (← inferType same) ``Eq | throwError "expected the original public frame"
  let #[w, placed, head, base, rows] := earlier.getAppArgs | throwError "unexpected directory publisher indices"
  return mkAppN (Lean.mkConst ``storedAtPublicFrame)
    #[w, base, frameEq.getAppArgs[1]!, head, supplied.getAppArgs[1]!, placed, rows, same, stored]

open Lean Meta Elab Term RoutingISA.Evaluator RoutingISA.SignedTaskArena in
private meta def slotReceiptArguments (writer same published held : Expr) : MetaM (Array Expr × List Level) := do
  let some slots ← whnfUntil (← inferType writer) ``SlottedWriter | throwError "expected the original slots"
  let some framed ← whnfUntil (← inferType held) ``ReportWords | throwError "expected held report words"
  let some address ← whnfUntil (← inferType same) ``Eq | throwError "expected the realized public registers"
  let some output ← whnfUntil (← inferType published) ``Eq | throwError "expected the published directory"
  return (slots.getAppArgs ++ framed.getAppArgs ++
    #[address.getAppArgs[1]!, output.getAppArgs[1]!, writer, same, published, held], slots.getAppFn.constLevels!)

open Lean Meta Elab Term RoutingISA.Evaluator in
/-- Pair the selected source writer with the report's retained public memory. -/
local elab "slotsOnReportedWords%" writer:term:max same:term:max stored:term:max held:term:max : term => do
  let supplied := #[(`writer, ← elabTerm writer none), (`publicEq, ← elabTerm same none),
    (`stored, ← elabTerm stored none), (`held, ← elabTerm held none)]
  RecordedApplication.fromEvidence ``SlottedWriter.onReportReturn `held supplied
    fun args => slotReceiptArguments args[0]! args[1]! args[2]! args[3]!

open Lean Meta Elab Term RoutingISA.Evaluator RoutingISA.SignedTaskArena in
/-- Supply the private row and typeclass parameters recorded by the selected
writer and its retained report to the already prepared call. -/
local elab "finishSubmittedRows%" reached:ident memory:term:max here:term:max
    words:term:max slot:term:max report:term:max observation:term:max : term => do
  let original ← getFVarFromUserName reached.getId
  addTermInfo' reached original
  let remaining := mkProj ``And 1 (mkProj ``And 1 (mkProj ``And 1 original))
  let writer ← elabTerm slot none
  let kept ← elabTerm report none
  let studied ← elabTerm observation none
  let cables := mkProj ``And 0 (mkProj ``And 1 (mkProj ``And 1 studied))
  let some slots ← whnfUntil (← inferType writer) ``SlottedWriter | throwError "expected the returned writer"
  let some held ← whnfUntil (← inferType kept) ``ReportWords | throwError "expected its retained words"
  let #[_, _, _, _, _, pins, _, placed, rawBase, sites, sitesFinite, hosts, indices, widths] := slots.getAppArgs
    | throwError "unexpected original slotted writer parameters"
  let #[_, _, _, written, _, _] := held.getAppArgs | throwError "unexpected original report word parameters"
  let rows := #[← elabTerm memory none, ← elabTerm here none, ← elabTerm words none,
    rawBase, placed, written, sites, sitesFinite, hosts, indices, widths, pins]
  forallBoundedTelescope (← inferType remaining) (some 6) (whnfType:=true) fun emission _ => do
    unless emission.size == 6 do throwError "expected the original emitter and its three return equations"
    let reader := mkAppN (mkAppN remaining emission) rows
    let completed ← fundedRowsWithRecordedSlots reader cables writer kept
    mkLambdaFVars emission completed


open Lean Meta Elab Term


-- The local observations are already checked at their use sites. Inline
-- each value once and share that expression, so the exported term need
-- not store a large copy of each intermediate dependent type.
private meta partial def shareReportValues (e : Expr) (vs : Array Expr := #[]) : Expr :=
  match e.consumeMData with
  | .letE _ _ value rest _ => shareReportValues rest (vs.push (value.instantiateRev vs))
  | body => body.instantiateRev vs

-- Abstract all opening variables together. The smaller phase declaration
-- fixes the twenty inputs of the returned emitter independently of its
-- much larger output proposition.
local elab "atIssuedOpening%" program:term:max phase:term:max " with " ids:ident+ " as " result:ident " => " body:term : term => do
  let op ← elabTerm program none
  let dom ← elabTerm phase none
  let rec collect (i : Nat) (ty : Expr) (args : Array Expr) : TermElabM Expr := do
    if h : i < ids.size then
      let .forallE _ input rest bi ← whnf ty | throwError "missing report input"
      withLocalDecl ids[i].getId bi input fun x =>
        collect (i+1) (rest.instantiate1 x) (args.push x)
    else
      let applied := mkAppN op args
      withLetDecl result.getId (← inferType applied) applied fun v => do
        let proof ← elabTerm body none
        synthesizeSyntheticMVarsNoPostponing
        let result := shareReportValues (← instantiateMVars proof)
        mkLambdaFVars args (result.replaceFVar v applied)
  collect 0 dom #[]

-- The returned report, source and writer indices are those supplied to
-- frozenEmissionOnIssuedRows. Keep these indices exactly as originally
-- checked instead of reconstructing a fresh copy of each history.
local elab "argumentAtIssuedRows%" body:term : term => do
  let call ← mkConstWithLevelParams ``SignedCalendarAt.frozenEmissionOnIssuedRows
  forallBoundedTelescope (← inferType call) (some 60) fun xs _ => do
    let oper := xs[39]!
    let grid ← mkProjection oper `grid
    let base := (xs.extract 0 49).set! 39 grid
    let history := base ++ #[xs[49]!,xs[52]!]
    let report := xs.extract 0 56
    let selected := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenLookupAt) report
    let host := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.originalBareOwnedHostFamily) report
    let addresses := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenLookupHostKeys) report
    let phase := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.LookupReportArgumentsAt) report
    let locate := mkProj ``PSigma 1 (mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenHostReportAtCells) history)
    let names := mkProj ``And 0 (mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenRegisteredResidentCoordinates) history)
    let reportFrames := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenLookupReportFragmentRoom) (xs.extract 0 59)
    let values := #[(`program,mkAppN call xs),(`phase,phase),(`selected,selected),(`host,host),
      (`addresses,addresses),(`locate,locate),(`names,names),(`reportFrames,reportFrames)]
    let rec bindAll (i : Nat) (vars : Array Expr) : TermElabM Expr := do
      if h : i < values.size then
        let (name,value) := values[i]
        withLetDecl name (← inferType value) value fun v => bindAll (i+1) (vars.push v)
      else
        let proof ← elabTerm body none
        synthesizeSyntheticMVarsNoPostponing
        let result := shareReportValues (← instantiateMVars proof)
        return result.replaceFVars vars (values.map Prod.snd)
    let proof ← bindAll 0 #[]
    mkLambdaFVars xs proof


-- Keep the small public signature separate from the original dependent
-- proof. The definition and projection theorem are both checked by Lean.
open Lean.Elab.Command in
local elab "declare_lookup_emission " body:term : command => liftTermElabM do
  let term ← elabTerm body none
  synthesizeSyntheticMVarsNoPostponing
  let value := ShareCommon.shareCommon (← instantiateMVars term)
  if value.hasFVar || value.hasMVar || value.hasSorry then throwError "incomplete report evidence"
  let pack := `OAI.Computability.BorderVNP.Diagonal.lookupArgumentEmission
  let result := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenLookupArgumentEmission
  let sig ← inferType value
  addDecl (forceExpose := true) (.defnDecl {
    name := pack, levelParams := [], type := ShareCommon.shareCommon sig, value := value
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })
  let (claim,proof) ← forallBoundedTelescope sig (some 60) fun xs _ => do
    let packet := mkAppN (mkConst pack) xs
    return (← mkForallFVars xs (mkProj ``PSigma 0 packet), ← mkLambdaFVars xs (mkProj ``PSigma 1 packet))
  addDecl (.thmDecl { name := result, levelParams := [], type := claim, value := proof })
  addDocStringCore result "The argument emitter funds the private bytes and evaluator of every emitted owner row on each matching return."

declare_lookup_emission argumentAtIssuedRows%
  let axis := Fin.ofNat (cube.pred+1) (BorderVNP.Cube.Physical.readCode (cube.pred+1) raw.val.1)
  storeIssuedArgument_W0257p1 <| atIssuedOpening% program phase with operands H delivery eqTab eqRow writer runs pins recv q
      endRows handoff observed good u same advance run seed alloc as originalReturn =>
    let opening := atReportedPrefix% opened
      [operands, H, delivery, eqTab, eqRow, writer, runs, pins, recv, q, endRows, handoff, observed]
    let z := (originalLookupFrame% selected).replay (cal.frozenRouteBlock chart reader chargeFit) operands
    let published := originalReportEvidence% publication at [z.1]
    let limits := originalReportEvidence% capacity at [z.1, q.val]
    let physical := applyBareFamily% host at
      [operands,H,delivery,eqTab,eqRow,writer,runs,pins,recv,q,endRows,handoff,observed,published,limits,opening]
    let mat := q.val.atRegisteredOwner names
    let incoming := opening.2 u
    let mem := locate mat i endRows u advance run _ (fun t => (opening.2 t).ready)
      (observedSupplyPlacement% incoming) axis originalReturn.2.1 seed alloc physical
    let here := mem.choose_spec.1
    let words := mem.choose_spec.2.2
    let exterior := z.1
    let native := atReportedPrefix% addresses [exterior, u]
    let slot := Classical.choice native.2.2.1
    let kept := originalReturn.2.2.1
    let frameAt := atReportedPrefix% reportFrames
      [operands,H,delivery,eqTab,eqRow,writer,runs,pins,recv,q,endRows,handoff,observed]
    let measured := frameAt u advance run seed alloc rfl
    let pubEq := (handoff.pub u).trans (runs u).1
    let stored := storedAtOperand% native.2.1 (cal.frozenSites_frame oper.grid qpos position chart reader chargeFit u)
    let installed := slotsOnReportedWords% slot pubEq stored kept
    finishSubmittedRows% originalReturn mem.choose here words installed.1 installed.2 measured

end Diagonal

end BorderVNP
end Computability
end OAI
end
