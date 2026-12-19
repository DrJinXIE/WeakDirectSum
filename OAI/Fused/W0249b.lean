module
public meta import OAI.Fused.B0022
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Local amalgamation of OpenAI/math sources. Original notices follow.
public import OAI.Fused.B0022
public import OAI.Fused.W0167
public import OAI.Fused.W0178
public import OAI.Fused.W0232
public import OAI.Fused.W0249a
public import OAI.Grouped.G068
public import OAI.Fused.W0231p0
public import OAI.Fused.W0223
public import OAI.Fused.W0211
public import OAI.Fused.W0209
public import OAI.Fused.W0141
public import OAI.Fused.W0087
public import OAI.Fused.W0220
public import OAI.Fused.W0233
public import OAI.Fused.W0180
public import OAI.Fused.W0234
public import OAI.Grouped.G072
public import OAI.Computability.BorderVNP.DiagonalCalendarSuppliedHostSource
public import OAI.Fused.W0168
public import OAI.Fused.W0179
public import OAI.Fused.W0190

@[expose] public section

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarRegisteredReportTaskImageOnOriginalReports
section
/-! # Report operands on the actual returned site of the registered frame -/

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
def retainRegisteredTaskImages {P : Prop} (read : P) : PSigma (fun goal : Prop => goal) :=
  ⟨P,read⟩


open Lean Meta Elab Term
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

-- Keep the original route telescope and store the complete elaborated term.
-- The kernel checks each definition and its projection theorem separately.
private meta def saveReport249 (name : Name) (term : Expr) (doc : String := "") : TermElabM Unit := do
  let value := ShareCommon.shareCommon term
  if value.hasFVar || value.hasMVar || value.hasSorry then throwError "incomplete original report"
  let type := ShareCommon.shareCommon (← inferType value)
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type, value
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })
  if !doc.isEmpty then addDocStringCore name doc

private meta def projectReport249 (source name : Name) (doc : String) : TermElabM Unit := do
  let d ← mkConstWithLevelParams source
  let (type,value) ← forallTelescope (← inferType d) fun xs _ => do
    let packet := mkAppN d xs
    return (← mkForallFVars xs (mkProj ``PSigma 0 packet), ← mkLambdaFVars xs (mkProj ``PSigma 1 packet))
  addDecl (.thmDecl {name, levelParams := [], type, value})
  addDocStringCore name doc


-- Extract the actual return and its memory from the replay at this team.
private meta def retainedReturn249 (xs : Array Expr) (chosen native : Expr) : MetaM Expr := do
  let params := native.getAppArgs
  let some bits ← whnfUntil params[12]! ``PositiveFields.bits
    | throwError "missing the original encoded fields"
  let grid ← mkProjection xs[39]! `grid
  let routing ← mkProjection xs[39]! `routing
  let rule := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenPlannerReportImageOnInstalledReturn)
    (((xs.extract 0 49).set! 39 grid) ++ #[routing,xs[49]!,xs[53]!,bits.getAppArgs.back!])
  let .forallE _ encoded _ _ ← whnf (← inferType rule) | throwError "missing encoded profile"
  let some eq ← whnfUntil encoded ``Eq | throwError "missing profile equality"
  let code ← mkEqRefl eq.getAppArgs[1]!
  let stages := mkAppN (mkConst ``PreparationFrame.SelectedLookupSites.returnedSiteStages native.getAppFn.constLevels!)
    (params.push chosen)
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
      let some ex ← whnfUntil (← inferType seen) ``Exists | throwError "missing recorded return"
      let ret := mkAppN (mkConst ``Classical.choose ex.getAppFn.constLevels!) (ex.getAppArgs.push seen)
      let witness := mkAppN (mkConst ``Classical.choose_spec ex.getAppFn.constLevels!) (ex.getAppArgs.push seen)
      let memory ← mkProjection (mkProj ``And 0 witness) `geometryMemory
      let some same ← whnfUntil (← inferType memory) ``Eq | throwError "missing memory equality"
      let proof := mkAppN rule #[code,wire,u,params[17]!,ret,same.getAppArgs[1]!,memory]
      mkLambdaFVars (operands.push u) proof

run_cmd Lean.Elab.Command.liftTermElabM do
  let source ← mkConstWithLevelParams ``SignedCalendarAt.routeReadbackOnOriginalReports
  let value ← forallBoundedTelescope (← inferType source) (some 55) fun xs _ => do
    let checked := mkAppN source xs
    let sites := mkProj ``CheckedRouteReadback 1 checked
    forallBoundedTelescope (← inferType sites) (some 2) fun args _ => do
      let chosen := mkAppN sites args
      let some native ← whnfUntil (← inferType chosen) ``PreparationFrame.SelectedLookupSites
        | throwError "missing selected sites"
      let result ← retainedReturn249 xs chosen native
      let claim ← mkLambdaFVars (xs.extract 49 55 ++ args) result
      let packet := mkApp2 (mkConst ``retainRegisteredTaskImages) (← inferType claim) claim
      mkLambdaFVars (xs.extract 0 49) packet
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.registeredImagesOnOriginalReports
  saveReport249 name value
  projectReport249 name `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.registeredReportTaskImageOnOriginalReports
    "Given all original report observations, the admitted declaration's own returned site supplies its bounded descriptor and three frame operands at every replay and team."

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalReportScan
section
/-! # Recorded report layouts and scan results at their actual paid addresses -/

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
open RoutingISA.Evaluator.ScheduleClock TeamContraction.JointHeader
open CellMacro.Generator

/- Apply a report consumer using the exact port enumeration carried in the
actual funded packet, together with its original schema types. -/
open Lean Meta

local elab "originalBillingOn%" source:term:max operative:term:max : term => do
  let checks ← Lean.Elab.Term.elabTerm source none
  let execution ← Lean.Elab.Term.elabTerm operative none
  forallBoundedTelescope (←inferType checks) (some 3) fun _ result => do
    let some op ← whnfUntil result ``SignedCalendarAt.FrozenRouteChecks | throwError "expected original route"
    let args:=op.getAppArgs
    let rate ← mkProjection execution `post
    return mkAppN (←mkConstWithLevelParams ``SignedCalendarAt.chargeReportOnOriginal)
      (args.extract 0 (args.size-3) ++ #[rate,checks])

local elab "atReturnedLayout%" receiver:term:max layout:term:max : term => do
  let pay ← Lean.Elab.Term.elabTerm receiver none
  let chart ← Lean.Elab.Term.elabTerm layout none
  let some earnedChart ← whnfUntil (←inferType chart) ``Eq | throwError "expected the earned chart"
  let target ← forallBoundedTelescope (←inferType pay) (some 14) fun vars _ => do
    let some field ← vars.findM? (fun x=>return (←x.fvarId!.getDecl).userName==`layout)
      | throwError "expected a layout in the actual payer"
    let some fixed ← whnfUntil (←inferType field) ``Eq | throwError "expected the layout equality"
    return fixed.getAppArgs.back!
  let equality ← mkEq earnedChart.getAppArgs[1]! target
  return mkApp2 (mkConst ``id [.zero]) equality chart

local elab "originalReturnedPrefix%" source:term:max : term => do
  let checks ← Lean.Elab.Term.elabTerm source none
  forallBoundedTelescope (← inferType checks) (some 3) fun _ result => do
    let some checked ← whnfUntil result ``SignedCalendarAt.FrozenRouteChecks | throwError "expected the returned route"
    let raw := checked.getAppArgs
    return mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.issuedBareTupleAtOfCandidates)
      ((raw.extract 0 (raw.size-3)).push checks)

local elab "returnedFieldDomain%" rule:term:max : term => do
  SignedCalendarAt.nextIssuedInput (← Lean.Elab.Term.elabTerm rule none)


set_option cleanup.letToHave false
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
open Lean Meta Elab Term

-- Substitute the leading bindings of the report without unfolding any
-- constant or normalizing the types of the proof's individual operands.
private meta partial def closeReportLets249b (e : Expr) (vs : Array Expr := #[]) : Expr :=
  match e.consumeMData with
  | .letE _ _ value rest _ =>
    closeReportLets249b rest (vs.push (value.instantiateRev vs))
  | .lam n dom rest bi =>
    let fn := (Lean.mkLambda n bi dom rest).instantiateRev vs
    Lean.mkLambda n bi fn.bindingDomain! (closeReportLets249b fn.bindingBody!)
  | body => body.instantiateRev vs

-- Reuse the type of the report family when elaborating the consumer.
local elab "package249 " src:ident name:ident aliasName:ident doc1:str doc2:str " => " body:term :
    command => Lean.Elab.Command.liftTermElabM do
  let ns := `OAI.Computability.BorderVNP.Diagonal
  let source ← mkConstWithLevelParams (ns ++ src.getId)
  let val ← forallBoundedTelescope (← inferType source) (some 52) fun xs _ => do
    unless xs.size == 52 do throwError "missing report arguments"
    let packet := mkAppN (mkConst ``SignedCalendarAt.candidateOnOriginalReports) xs
    let term ← elabTerm body (some (← inferType packet))
    synthesizeSyntheticMVarsNoPostponing
    let raw := closeReportLets249b (← instantiateMVars term)
    let .app ctor proof := raw.consumeMData | throwError "missing the report evidence"
    let result := mkApp ctor (closeReportLets249b proof)
    mkLambdaFVars xs (ShareCommon.shareCommon result)
  saveReport249 (ns ++ name.getId) val doc1.getString
  projectReport249 (ns ++ name.getId) (ns ++ aliasName.getId) doc2.getString

package249 SignedCalendarAt.reportedCandidateOnOriginalReports layoutFromOriginalLookup SignedCalendarAt.layoutAtOriginalReportedInputs
  "Recover the input chart from the team whose restored field produced this report."
  "On each returned field, the chart of the restored team has the exact layout expected by the paid report." =>
  let checks := cal.routeInputsOnOriginalReports oper qpos position chart reader chargeFit values h replay
  let originalTuple := originalReturnedPrefix% checks
  let nodes := (cal.frozenSites_boots oper.grid qpos position chart reader chargeFit (cal.frozenRouteBlock chart reader chargeFit)).2.choose ((boxPinCodec (pairedTableParameters (l+1) (stretch b.σ (l+1))) reader.rankFits reader.boxFits).encode h)
  let payments := originalBillingOn% checks oper
  ⟨_,fun (f : returnedFieldDomain% originalTuple) (u : Fin (b.physical.teamsPred (l+1)+1)) =>
    let z := originalTuple f
    let layout := cal.frozenFundedLayoutAtIssuedControl oper.grid qpos position chart reader chargeFit u (nodes z.1 u)
    atReturnedLayout% (@payments f u) layout⟩


-- The geometry and the control words do not depend on the three
-- witnesses. Read them together before restoring the physical layout.
private theorem reportedScanFacts {A B : Prop} {C : A → B → Sort _}
    {D E : ∀ a b, C a b → Prop} {P Q : Prop}
    (h : ∃ (a : A) (b : B) (c : C a b), D a b c ∧ E a b c ∧ P ∧ Q) : P ∧ Q := by
  obtain ⟨_, _, _, _, _, rest⟩ := h
  exact rest

package249 SignedCalendarAt.reportedCandidateOnOriginalReports scanFromOriginalLookup SignedCalendarAt.scanAtOriginalReportedInputs
  "Read the three native scanner facts from the single emitted report."
  "The original lookup yields the reported frame, sparse geometry and all 37 native control words used at the paid addresses." =>
  let frames := cal.fundedEmissionOnOriginalReports oper qpos position chart reader chargeFit values h replay
  ⟨_,fun (f : returnedFieldDomain% frames) (u : Fin (b.physical.teamsPred (l+1)+1)) =>
    let same := cal.frozenPlannerTask_eq oper.grid qpos position chart reader chargeFit
    let attained := frames f u
    let scan := reportedScanFacts attained.2
    let header := issuedAtPhysicalNetwork% same (attained.1)
    let placement := issuedAtPhysicalGeometry% same (scan.1)
    let words := issuedControlsAtPhysicalNetwork% same (scan.2)
    And.intro header (And.intro placement words)⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalReportHostHistory
section
/-! # Host words on each return of the original reports -/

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

open RoutingISA.Evaluator.SignedPrep _root_.OAI.Computability.BorderVNP.Cube

open Lean Meta Elab Term
private meta partial def reportAtHistory (model hist : Term) : TermElabM Term := do
  match model with
  | `(($m)) => reportAtHistory m hist
  | `($fn $args*) => `($fn $args* $hist)
  | _ => throwError "expected the original calendar report family"

private meta def stageOnOriginal (stage : Name) (report : Expr) : MetaM Expr :=
  RecordedApplication.fromEvidence stage `C #[(`C,report)] fun entries => do
    let C := entries[0]!
    let some reached ← whnfUntil (← inferType C) ``SignedPrep.ReturnedCandidateReports
      | throwError "missing the reached physical report"
    return (reached.getAppArgs.push C,reached.getAppFn.constLevels!)

local elab "originalScopedHostHistory%" checks:term:max readback:term:max room:term:max layout:term:max
    service:term:max fixed:term:max model:term:max capacity:term:max : term => do
  let lets := (← getLCtx).getFVarIds
  let operand (stx : Syntax) := do instantiateMVars (← zetaDeltaFVars (← elabTerm stx none) lets)
  let check ← operand checks
  let native ← nativeWriterOnCheckedRoutes check
  let issuer ← operand readback
  let admitted ← operand room
  let planner ← operand layout
  let upper ← operand service
  let hold ← operand fixed
  let .forallE _ fieldType _ _ ← whnf (← inferType native) | throwError "missing native returned original field"
  withLocalDeclD `originalField fieldType fun f => do
    let cluster := mkProj ``Sigma 0 f
    let registeredTuple := mkProj ``Sigma 1 f
    let hist := mkProj ``Sigma 0 registeredTuple
    let tail := mkProj ``Sigma 1 registeredTuple
    let route := mkProj ``Subtype 0 (mkProj ``Sigma 0 tail)
    let claim := mkProj ``Prod 0 (mkProj ``Sigma 1 tail)
    let checked := mkApp3 issuer cluster hist claim
    let correct := mkApp (mkApp admitted hist) route
    let plannerS ← exprToSyntax planner
    let routeS ← exprToSyntax route
    let raw ← elabTerm (← `(SignedPrep.routeBroadcast ($plannerS).cube _ $routeS)) none
    synthesizeSyntheticMVarsNoPostponing
    let raw ← instantiateMVars raw
    let selected := mkApp2 (mkProj ``CheckedRouteReadback 1 checked) raw correct
    let trueReader := mkProj ``PSigma 1 (mkAppN upper #[cluster,hist,claim,raw])
    let s ← exprToSyntax selected
    let reader ← exprToSyntax trueReader
    let finish := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenHostSourceFromOriginalWriter)
      (native.getAppArgs.push f)
    let .forallE _ callback _ _ ← whnf (← inferType finish) | throwError "missing the continuation of the original host writer"
    let earned := mkProj ``And 0 (mkApp2 (mkProj ``CheckedRouteReadback 2 checked) raw correct)
    let earnedS ← exprToSyntax earned
    let rawS ← exprToSyntax raw
    let words ← elabTerm (← `(declaredWords ($plannerS).cube _ (decodedBroadcast ($plannerS).cube ($rawS).val)
      ⟨$routeS,(decoded_routeBroadcast ($plannerS).cube _ $routeS).symm⟩)) none
    synthesizeSyntheticMVarsNoPostponing
    let ws ← exprToSyntax (← instantiateMVars words)
    let clock ← exprToSyntax hold
    let frame ← elabTerm (← `(originalLookupFrame% $s)) none
    let fr ← exprToSyntax frame
    let exterior ← elabTerm (← `((($fr).replay $clock $ws).1)) none
    let x ← exprToSyntax exterior
    let modelS ← reportAtHistory model (← exprToSyntax hist)
    let reports ← elabTerm (← `(frozenReportKAtLookup% $modelS $clock ($rawS).val $s)) none
    let reportS ← exprToSyntax reports
    let capType ← elabTerm (← `(originalReportStage% $reportS .capacity)) none
    let cap ← elabTerm (← `(calendarSiteReportCapacity% $capacity $rawS)) (some capType)
    let capS ← exprToSyntax cap
    forallBoundedTelescope callback (some 12) fun args originalResult => do
      unless args.size==12 do throwError "different native writer arity"
      let v ← args.mapM exprToSyntax
      let candidate ← elabTerm (← `(chosenReportOnOriginalReturn% $earnedS $ws
        $(v[0]!) $(v[1]!) $(v[2]!) $(v[3]!) $(v[4]!) $(v[5]!) $(v[6]!) $(v[7]!)
        $(v[8]!) $(v[9]!) $(v[10]!) $(v[11]!))) none
      let publication ← exprToSyntax (← stageOnOriginal ``SignedPrep.ReturnedCandidateReports.toPublication candidate)
      let opening ← exprToSyntax (← stageOnOriginal ``SignedPrep.ReturnedCandidateReports.toOpening candidate)

      let receiver ← elabTerm (← `(applyOriginalHostOnReplay% $reader $s $x at
        [$ws, $(v[0]!), $(v[1]!), $(v[2]!), $(v[3]!), $(v[4]!), $(v[5]!), $(v[6]!), $(v[7]!),
         $(v[8]!), $(v[9]!), $(v[10]!), $(v[11]!), $publication,
         originalReportEvidence% $capS at [$x, ($(v[8]!)).val], $opening])) none
      synthesizeSyntheticMVarsNoPostponing
      forallBoundedTelescope (← inferType receiver) (some 2) fun premises result => do
        unless premises.size == 2 && (← isDefEq result originalResult) do
          throwError "the retained host words differ from the original writer's result"
      let original ← instantiateMVars (← mkLambdaFVars (#[f] ++ args) receiver)
      let statement ← inferType original
      let propositions := mkSort .zero
      let identity := mkLambda `p .default propositions (.bvar 0)
      return mkAppN (mkConst ``PSigma.mk [.ofNat 1,.zero]) #[propositions,identity,statement,original]


set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
set_option cleanup.letToHave false

local elab "hostHistory249 " body:term : command => Lean.Elab.Command.liftTermElabM do
  let source ← mkConstWithLevelParams ``SignedCalendarAt.routeInputsOnOriginalReports
  let val ← forallBoundedTelescope (← inferType source) (some 52) fun xs _ => do
    unless xs.size == 52 do throwError "missing original reports"
    let result ← elabTerm body none
    synthesizeSyntheticMVarsNoPostponing
    mkLambdaFVars xs (← instantiateMVars result)
  saveReport249 `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.hostAtHistoryOnOriginalReports val
    "Reconstruct the routed host words from the same chosen candidate and its full original writer. The report publication, capacity and opening all belong to that return."

hostHistory249
  originalScopedHostHistory%
    (cal.routeInputsOnOriginalReports oper qpos position chart reader chargeFit values h reports)
    (cal.routeReadbackOnOriginalReports oper qpos position chart reader chargeFit values h reports)
    (cal.frozenRouteAllowedForOwner oper.grid qpos position chart reader chargeFit values)
    (cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit)
    (cal.frozenHostSourceOfSites oper qpos position chart reader chargeFit values h)
    (cal.frozenRouteBlock chart reader chargeFit)
    (cal.frozenReportK oper.grid qpos position chart reader chargeFit values)
    (cal.frozenSiteReportCapacity oper qpos position chart reader chargeFit)


end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarFundedGeometryOnOriginalReports
section
/-! # Sparse report geometry on the original submitted family -/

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

open RoutingISA.Evaluator.SignedPrep _root_.OAI.Computability.BorderVNP.Cube

open RoutingISA.FragmentRows RoutingISA.SignedTaskArena
open BorderVNP.Cube.Physical.NativeAssignments

def originalReportProof {claim : Prop} (proof : claim) : PSigma (fun p : Prop => p) :=
  ⟨claim, proof⟩


open Lean Meta Elab Term
set_option cleanup.letToHave false
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

-- Specialize the report image at the same field, admitted declaration
-- and original team. The operands are the physical route's declared words.
private meta def reportGeometryAt249 (xs : Array Expr) (native : Array Expr)
    (f u : Expr) : TermElabM Expr := do
  let cluster := mkProj ``Sigma 0 f
  let rest := mkProj ``Sigma 1 f
  let hist := mkProj ``Sigma 0 rest
  let suffix := mkProj ``Sigma 1 rest
  let route := mkProj ``Subtype 0 (mkProj ``Sigma 0 suffix)
  let claim := mkProj ``Prod 0 (mkProj ``Sigma 1 suffix)
  let planner := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenPlannerTask) native
  let admit := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenRouteAllowedForOwner)
    (native ++ #[xs[49]!,hist,route])
  let task ← exprToSyntax planner
  let input ← exprToSyntax route
  let decl ← elabTerm (← `(SignedPrep.routeBroadcast ($task).cube _ $input)) none
  synthesizeSyntheticMVarsNoPostponing
  let raw ← instantiateMVars decl
  let rawS ← exprToSyntax raw
  let words ← elabTerm (← `(declaredWords ($task).cube _ (decodedBroadcast ($task).cube ($rawS).val)
    ⟨$input,(decoded_routeBroadcast ($task).cube _ $input).symm⟩)) none
  synthesizeSyntheticMVarsNoPostponing
  let read ← mkConstWithLevelParams ``SignedCalendarAt.registeredReportTaskImageOnOriginalReports
  return mkAppN read (xs ++ #[cluster,hist,claim,raw,admit,← instantiateMVars words,u])

-- Keep the attained owner, its team and the chosen report from one and
-- the same original field. Both conclusions use that identical candidate.
private meta def reportVisits249 (geometry : Bool) : TermElabM Expr := do
  let checks ← mkConstWithLevelParams ``SignedCalendarAt.routeInputsOnOriginalReports
  forallBoundedTelescope (← inferType checks) (some 52) fun xs _ => do
    let native := (xs.extract 0 49).set! 39 (← mkProjection xs[39]! `grid)
    let data := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.reportedCandidateOnOriginalReports) xs
    let .forallE _ field _ _ ← whnf (← inferType data) | throwError "missing the returned report field"
    let chart := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenFundedLayoutAtIssuedControl) native
    let .forallE _ team _ _ ← whnf (← inferType chart) | throwError "missing the original team"
    let proof ← withLocalDeclD `f field fun f => withLocalDeclD `u team fun u => do
      let result := mkApp data f
      let resultS ← exprToSyntax result
      let chosen ← elabTerm (← `(($resultS).1.choose_spec.choose_spec.some)) none
      let chosenS ← exprToSyntax chosen
      let visit ← exprToSyntax (mkProj ``And 1 result)
      let teamS ← exprToSyntax u
      let retained ← if geometry then do
        let packet ← exprToSyntax (← reportGeometryAt249 xs native f u)
        elabTerm (← `(issuedOnAttainedOwner% $chosenS $visit $teamS $packet)) none
      else elabTerm (← `(openedOnAttainedOwner% $chosenS $visit $teamS)) none
      synthesizeSyntheticMVarsNoPostponing
      mkLambdaFVars #[f,u] (← instantiateMVars retained)
    let packet := mkApp2 (mkConst ``originalReportProof) (← inferType proof) proof
    mkLambdaFVars xs packet

run_cmd Lean.Elab.Command.liftTermElabM do
  let n := `OAI.Computability.BorderVNP.Diagonal.geometryOnReportVisits
  saveReport249 n (← reportVisits249 true)
  projectReport249 n `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.fundedGeometryOnOriginalReports
    "The submitted family fixes the grouped rows, geometry, task addresses and control words read by every receiving team at its original report return."

run_cmd Lean.Elab.Command.liftTermElabM do
  let n := `OAI.Computability.BorderVNP.Diagonal.openingOnReportVisits
  saveReport249 n (← reportVisits249 false)
  projectReport249 n `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.fundedOpensOnOriginalReports
    "Each receiving team’s original lookup supplies the track bounds, frame, header and memory placement used by its subsequent signed report opener."
end Diagonal

end BorderVNP
end Computability
end OAI
end
