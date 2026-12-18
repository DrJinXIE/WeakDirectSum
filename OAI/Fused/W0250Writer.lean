module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Local amalgamation of OpenAI/math sources. Original notices follow.
public import OAI.Fused.W0250Geometry

@[expose] public section

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalFieldWriter
section
/-! # Native publication and host retention on original issued fields -/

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
open Lean Meta Elab Term in
/-- Apply the native readback using the circuits, sites and fields carried by
this returned pin. This keeps elaboration from recomputing their indices from
the full network and the candidate's independently measured layout. -/
local elab "registeredOperandWriter%" proof:term:max candidate:term:max operand:term:max
    same:term:max frame:term:max : term => do
  let publication ← elabTerm proof none
  let site ← elabTerm candidate none
  let publicOperand ← elabTerm operand none
  let operandEq ← elabTerm same none
  let frameEq ← elabTerm frame none
  let some pinType ← whnfUntil (← inferType publication) ``PublishedPin
    | throwError "expected the registered native publication"
  let epoch ← mkProjection site `epoch
  let published ← mkProjection site `published
  let middle ← mkProjection site `middle
  let middleEq ← mkProjection site `epochMemory
  return mkAppN (Lean.mkConst ``PublishedPin.writer_at_frame_of_returns pinType.getAppFn.constLevels!)
    (pinType.getAppArgs ++ #[publication, epoch, published, publicOperand, middle, operandEq, frameEq, middleEq])

open Lean Meta Elab Term in
local elab "registeredDomain%" service:term:max : term => do
  let actual ← elabTerm service none
  let .forallE _ domain _ _ ← whnf (← inferType actual)
    | throwError "expected the original registered fields or selected frames"
  return domain

open Lean Meta Elab Term in
private meta def checkedOperands (application : Expr) : MetaM (NameMap Expr) := do
  let info ← getConstInfo application.getAppFn.constName!
  forallTelescope info.type fun binders _ => do
    let mut table : NameMap Expr := {}
    for binder in binders, originalArg in application.getAppArgs do
      let name ← binder.fvarId!.getUserName
      table := table.insert name originalArg
    return table

open Lean Meta Elab Term in
local elab "returnedHostAt%" starts:term:max active:term:max team:term:max receipt:term:max
    writers:term:max source:term:max : term => do
  let U ← elabTerm starts none
  let activeTrace ← elabTerm active none
  let u ← elabTerm team none
  let owned ← elabTerm receipt none
  let done ← elabTerm writers none
  let readers ← elabTerm source none
  let some observed ← whnfUntil (← inferType owned) ``PreparationFrame.ReturnedOwnershipAt
    | throwError "expected the original returned ownership proof"
  let some written ← whnfUntil (← inferType done) ``RoutingISA.Evaluator.ReturnedWriters
    | throwError "expected the completed writer of this frame"
  let fromOwnership ← checkedOperands observed
  let fromWriter ← checkedOperands written
  let mut table := fromOwnership
  for (formal, original) in [(`a,`sa),(`sites,`t),(`pins,`d),(`livePin,`pin),(`wire,`L),
      (`common,`header),(`publicAt,`pub),(`macroAt,`mac),(`regsAt,`reg),(`memoryAt,`mem),
      (`seen,`origin),(`ext,`exterior),(`template,`template₀),(`rows,`count),(`route,`v)] do
    let some value := fromOwnership.find? original | throwError "missing returned ownership index {original}"
    table := table.insert formal value
  for (formal, original) in [(`writerReg,`r),(`writerEnd,`t),(`entered,`m),(`after,`mt),(`events,`es),(`W,`H)] do
    let some value := fromWriter.find? original | throwError "missing actual native writer index {original}"
    table := table.insert formal value
  for (key, value) in [(`U,U),(`active,activeTrace),(`teamSlot,u),(`atOwned,owned),(`done,done),(`source,readers)] do
    table := table.insert key value
  let lemmaName := ``RoutingISA.Evaluator.PinStart.issued_writer_host
  let info ← getConstInfo lemmaName
  forallTelescope info.type fun binders _ => do
    let mut arguments := #[]
    for binder in binders do
      let key ← binder.fvarId!.getUserName
      let some value := table.find? key | throwError "missing original writer operand {key}"
      arguments := arguments.push value
    return mkAppN (← mkConstWithLevelParams lemmaName) arguments

open Lean Meta Elab Term

/-- The checked owner already carries the exterior needed by all three
lookups. Read it once without re-inferring the concrete machine layout. -/
local elab "originalAtOwner% " data:term:max owner:term:max team:term:max : term => do
  let lookup ← elabTerm data none
  let own ← elabTerm owner none
  let u ← elabTerm team none
  let some issued ← whnfUntil (← inferType own) ``PreparationFrame.ReturnedOwnershipAt
    | throwError "expected a returned owner"
  let mut shape := (← getConstInfo ``PreparationFrame.ReturnedOwnershipAt).type
  for x in issued.getAppArgs do
    if shape.bindingName! == `origin then return mkApp2 lookup x u
    shape := shape.bindingBody!
  throwError "missing returned source exterior"

/-- The writer has exactly the same inputs as its registered physical service. -/
private meta def writerFamily250 (body : Syntax) : TermElabM Expr := do
  let signature := (← getConstInfo ``SignedCalendarAt.registeredPhysicalOnOriginalSelection).type
  forallBoundedTelescope signature (some signature.getForallArity) fun xs _ => do
    unless (← xs.back!.fvarId!.getUserName) == `valid do throwError "expected route checks"
    let proof ← elabTerm body none
    synthesizeSyntheticMVarsNoPostponing
    let proof ← instantiateMVars proof
    let p := mkSort .zero
    let family := mkLambda `claim .default p (mkBVar 0)
    let result := mkApp4 (mkConst ``PSigma.mk [.ofNat 1, .zero]) p family (← inferType proof) proof
    mkLambdaFVars xs result

local elab "bodyAtOriginal% " checker:term:max : term => do
  serviceAt (← elabTerm checker none) ``SignedCalendarAt.issuedBareTupleAtOfCandidates

local elab "ownerAtOriginal% " checker:term:max : term => do
  serviceAt (← elabTerm checker none) ``SignedCalendarAt.frozenIssuedOwnershipAtOriginalOfCandidates

set_option cleanup.letToHave false in
set_option maxRecDepth 22000 in
set_option maxHeartbeats 25000000 in
open Lean.Elab.Command in
local elab "assemble_calendar_writer " body:term : command => liftTermElabM do
  let name := `OAI.Computability.BorderVNP.Diagonal.writerOnOriginal
  let value := ShareCommon.shareCommon (← instantiateMVars (← writerFamily250 body))
  if value.hasFVar || value.hasMVar || value.hasSorry then throwError "unclosed writer witness"
  let ty := ShareCommon.shareCommon (← inferType value)
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type := ty, value,
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })
  addDocStringCore name "The original field writer with its issued operands and post-call retention."

set_option cleanup.letToHave false in
set_option maxRecDepth 22000 in
set_option maxHeartbeats 25000000 in
assemble_calendar_writer
  let originalTuple := bodyAtOriginal% valid
  let ownerAt := ownerAtOriginal% valid
  let physicalAt := cal.registeredPhysicalOnOriginalSelection oper qpos position chart reader chargeFit values h entries valid
  let boots := cal.frozenSites_boots oper.grid qpos position chart reader chargeFit (cal.frozenRouteBlock chart reader chargeFit)
  let pin := (boxPinCodec (pairedTableParameters (l+1) (stretch b.σ (l+1))) reader.rankFits reader.boxFits).encode h
  let nodes := boots.2.choose pin
  let room := cal.frozenFundedDirectoryRoom oper.grid qpos position chart reader chargeFit oper.routing
  fun (f : registeredDomain% physicalAt) =>
    let cut := ownerAt f
    let nativeAt := physicalAt f
    let z := originalTuple f
    let U := fun v => (nodes z.1 v).start
    fun (selected : registeredDomain% nativeAt) (u : Fin (b.physical.teamsPred (l+1)+1)) =>
      let physical := nativeAt selected u
      let banked := physical.1
      let site := originalAtOwner% (originalLookupSites% selected) cut u
      let boot := nodes z.1 u
      let frameAt := boot.start_frame_of_public (cal.frozenSites_frame oper.grid qpos position chart reader chargeFit u)
      let emitted := registeredOperandWriter% (banked.2.2) site ((U u).pub)
        (boot.start_public_words) frameAt
      let hdr := boot.start_routing_header banked.1
      let done := originalAtOwner% (recordedWriters% selected) cut u
      let readers := (originalAtOwner% (originalLookupStages% selected) cut u).2.2.2.2
      let bundle := And.intro emitted (And.intro hdr (And.intro banked.2.1 (And.intro physical.2
        (And.intro banked.2.2 (And.intro done (And.intro readers (And.intro room.reserved
          (And.intro room.originFit room.low))))))))
      let actual := returnedHostAt% U (z.2) u cut done readers
      let kept := FiniteEvaluator.CubeAllocation.HostRetention.at_written_memory emitted.1 actual
      And.intro bundle kept

private meta def writerProjection (asType : Bool) : MetaM Expr := do
  let c ← mkConstWithLevelParams ``writerOnOriginal
  forallTelescope (← inferType c) fun xs _ => do
    let record := mkAppN c xs
    if asType then mkForallFVars xs (mkProj ``PSigma 0 record)
    else mkLambdaFVars xs (mkProj ``PSigma 1 record)

local elab "writerClaim%" : term => writerProjection true


set_option maxRecDepth 22000 in
set_option maxHeartbeats 25000000 in
/-- For every original positive field, the selected site on its admitted frame
provides the physical header, published packet, network, and native slotted
writer at the original team's public operand. The field's actual owned return
retains the RAM published by that same writer. -/
theorem SignedCalendarAt.writerOnOriginalSelection : writerClaim% := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← writerProjection false)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalFieldReportWords
section
/-! # The signed report following an issued field's original native writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term RoutingISA RoutingISA.Evaluator TeamContraction

set_option cleanup.letToHave false
set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

private meta def argumentOf (app : Expr) (key : Name) : MetaM Expr := do
  let info ← getConstInfo app.getAppFn.constName!
  let mut type := info.type
  for value in app.getAppArgs do
    let .forallE binder _ body _ := type | throwError "unexpected argument to {info.name}"
    if binder == key then return value
    type := body
  throwError "missing {key} in {info.name}"

/-- Follow the projections reading the memory of the original owned return. -/
private meta partial def originalVisit (read : Expr) : MetaM Expr := do
  if read.isAppOf ``PinStart.visits then return read
  match read with
  | .app _ arg | .proj _ _ arg | .mdata _ arg => originalVisit arg
  | _ => throwError "expected the native visit whose owned RAM the writer retained"

private meta def wordsFollowingWriter (kept : Expr) : MetaM Expr := do
  let some state ← whnfUntil (← inferType kept) ``FiniteEvaluator.CubeAllocation.HostRetention
    | throwError "expected the slotted writer's actual retained publication"
  let arena ← argumentOf state `a
  unless arena.isAppOf ``SignedTaskArena.Layout.cube do throwError "expected the selected native task's cube"
  let visit ← originalVisit (← argumentOf state `returned)
  let some initial ← whnfUntil (← argumentOf state `initial) ``RoutingISA.readings
    | throwError "expected readings from the initial physical RAM"
  let some published ← whnfUntil (← argumentOf initial `s) ``Packing.Directory.ISA.publish
    | throwError "expected the directory published in the writer's initial RAM"
  let frame ← argumentOf published `frame
  let args := #[← argumentOf visit `R, ← argumentOf visit `n, ← argumentOf visit `w, arena.appArg!,
    ← argumentOf visit `U, ← argumentOf visit `u, ← argumentOf visit `localRun,
    ← argumentOf published `m, frame, ← argumentOf published `base, ← argumentOf published `rows,
    ← argumentOf state `written, ← mkEqRefl frame, kept]
  return mkAppN (← mkConstWithLevelParams ``PinStart.retainedReportWords) args

private meta def reportOnSelectedWriter : MetaM Expr := do
  let writer ← mkConstWithLevelParams ``SignedCalendarAt.writerOnOriginalSelection
  forallTelescopeReducing (← inferType writer) fun inputs _ => do
    let stored := mkAppN writer inputs
    let emitted := mkProj ``And 0 (mkProj ``And 0 stored)
    let slotted := mkProj ``And 1 (mkProj ``And 1 (mkProj ``And 1 emitted))
    let words ← wordsFollowingWriter (mkProj ``And 1 stored)
    let result := mkAppN (mkConst ``And.intro) #[← inferType slotted, ← inferType words, slotted, words]
    mkLambdaFVars inputs result

local elab "originalFieldReportWords%" : term => reportOnSelectedWriter

noncomputable def originalFieldReports : PSigma fun claim : Prop => claim :=
  ⟨_,originalFieldReportWords%⟩

/-- Each issued field's selected native writer supplies a slotted directory. Its
signed report reads the publication retained through that team's original owned return. -/
theorem SignedCalendarAt.reportWordsOnOriginalSelection : originalFieldReports.1 :=
  originalFieldReports.2

end Diagonal

end BorderVNP
end Computability
end OAI
end


