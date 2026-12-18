module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Local amalgamation of OpenAI/math sources. Original notices follow.
public import OAI.Fused.W0234
public meta import OAI.Fused.W0234
public import OAI.Fused.W0221
public import OAI.Fused.W0206
public import OAI.Fused.W0210
public import OAI.Fused.W0222
public import OAI.Fused.W0226
public import OAI.Fused.W0211
public import OAI.Fused.W0212
public import OAI.Fused.W0225
public import OAI.Fused.W0231p2

@[expose] public section

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarMeasuredFundedIssue
section
/-! # Issued private rows on the calendar's measured funded packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta

/-- Recover the value used by an installed projection, including a lifted closed proof. -/
private meta partial def receiverOf (structureName : Name) (index : Nat) (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if let .proj n i value := e then
    if n == structureName && i == index then return value
  let .const n levels := e.getAppFn | throwError "expected the installed {structureName} projection"
  let info ← getConstInfo n
  let some value := info.value? (allowOpaque := true) | throwError "cannot read the installed projection {n}"
  receiverOf structureName index ((value.instantiateLevelParams info.levelParams levels).beta e.getAppArgs)

/-- Use the acquisition and the continuation carried by the calendar's installed owner table. -/
meta def measuredIssuedColumn : MetaM Expr := do
  let ownedName := ``SignedCalendarAt.measuredOwnedColumn
  -- Recreate the owner expression before Lean factors out its closed proofs.
  let ownerBody ← measuredFundedOwner
  lambdaTelescope ownerBody fun xs body => do
    let owner ← receiverOf ``Subtype 1 body.getAppArgs.back!
    unless owner.getAppFn.isConstOf ``SignedCalendarAt.frozenBaseOwnerOfFundedCandidates do
      throwError "expected the owner returned by the funded calendar"
    let ownerArgs := owner.getAppArgs
    let calls := ownerArgs.back!
    let .proj ``Prod 1 packet := calls.getAppArgs.back!
      | throwError "expected the native calls on the installed sparse source"
    let «fields» := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuedReadbackOfCandidates)
      (ownerArgs.extract 0 (ownerArgs.size-2))
    let measured := mkAppN (← mkConstWithLevelParams ownedName) xs
    let outstanding ← whnf (← inferType measured)
    let issued ← whnf outstanding.bindingDomain!
    withLocalDecl `f issued.binderInfo issued.bindingDomain! fun f => do
      let retained := mkAppN «fields» #[mkProj ``Prod 0 packet,calls,f]
      let rows ← mkLambdaFVars #[f] (mkProj ``Prod 0 retained)
      mkLambdaFVars xs (mkApp measured rows)


open Lean.Elab.Term

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

-- The measured column is shared by its result type and its implementation.
-- Type-check the complete term in the kernel once, preserving the original
-- transparent result and all native coordinates.
private meta def installProgram247 (name : Name) (type value : Expr) (doc : String := "") :
    TermElabM Unit := do
  let (type,value) := ShareCommon.shareCommon' (type,value)
  if value.hasMVar || value.hasFVar || value.hasSorry || type.hasMVar || type.hasFVar then
    throwError "incomplete registered program"
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type, value,
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe})
  if !doc.isEmpty then addDocStringCore name doc

run_cmd Lean.Elab.Command.liftTermElabM do
  let body := ShareCommon.shareCommon (← measuredIssuedColumn)
  let target := ShareCommon.shareCommon (← inferType body)
  let tyName := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.MeasuredFundedIssuedResult
  addDecl (forceExpose := true) (.defnDecl {
    name := tyName, levelParams := [], type := ← inferType target,
    value := target, hints := .abbrev, safety := .safe})
  setReducibleAttribute tyName
  addDocStringCore tyName "The guarded return required after the measured calendar has acquired and issued each private row."
  installProgram247 `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.measuredFundedIssuedColumn
    (Lean.mkConst tyName) body
    "Continue the calendar column with the private rows issued on the same packet and continuation whose owner table was installed. The remaining input is the original guarded execution."

-- Preserve the original pair of an execution type and its actual program.
-- Its public execution is the second projection of that very pair.
private meta def installExecution247 (packet projection : Name) (data : Expr × Expr)
    (doc : String) : TermElabM Unit := do
  let (result,program) := data
  let level ← getLevel result
  let resultSort := mkSort level
  let id := mkLambda `Result .default resultSort (.bvar 0)
  let value := mkAppN (Lean.mkConst ``PSigma.mk [level.succ,level]) #[resultSort,id,result,program]
  installProgram247 packet (← inferType value) value
  let source := Lean.mkConst packet
  installProgram247 projection (mkProj ``PSigma 0 source) (mkProj ``PSigma 1 source) doc

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarFundedRegisteredExecution
section
/-! # Native execution on the original funded calendar reports

After the measured cells have been issued, the original registered signed reports
and the retained reader complete every assignment of the same native pin. -/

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

structure PhysicalPrices where
  calls : Nat
  coordinate : Nat
  word : Nat
  publicWork : Nat
  localWork : Nat
  finish : Nat
  read : Nat


open RoutingISA.Evaluator.ScheduleClock TeamContraction.JointHeader
open Lean Meta Elab Term

-- The measured dispatch and these prices use exactly the same pin, public
-- calendar, and route predicate. Reuse its formal parameters, with the
-- original unused price-validity binder retained.
local elab "priceOfDispatch247 " body:term : command => Lean.Elab.Command.liftTermElabM do
  let source ← mkConstWithLevelParams ``SignedCalendarAt.measuredPreparedColumn
  let result ← forallBoundedTelescope (← inferType source) (some 51) fun xs rest => do
    let .forallE `valid predicate _ _ := rest | throwError "missing measured route predicate"
    withLocalDeclD `_valid predicate fun valid => do
      let val ← elabTerm body (some (Lean.mkConst ``PhysicalPrices))
      synthesizeSyntheticMVarsNoPostponing
      mkLambdaFVars (xs.push valid) (← instantiateMVars val)
  installProgram247 `OAI.Computability.BorderVNP.Diagonal.originalWindowPrices (← inferType result) result

priceOfDispatch247
  let n := l+1
  let r := stretch b.ρ n
  let w := b.physical.word n
  let t := b.physical.teamsPred n + 1
  let ξ := (scales.τ:ℝ)/5
  let outside := TeamScales.exterior ξ r n
  let pub := ⌈publicWork (cube.pred+1) scales.α r n t⌉₊
  let localBudget := ⌈localWork (cube.pred+1) (E+2) scales.α ξ r n t⌉₊
  let route := 512*(cube.pred+1+BorderVNP.Cube.Tally.selectorWidth cube.pred cube.copies cube.h+1)
  let fixed := (CubeConstants.install (cube.cubeID paid)).slots
  let argWidth := BorderVNP.Cube.Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width
  let finish := ScheduleClock.cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width argWidth
  let read := BorderVNP.Cube.TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width
  let selected := uniformWindows r t outside pub localBudget route fixed finish read
  let dim := pairedTableParameters n (stretch b.σ n)+Fintype.card
    (paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
  ⟨selected.argumentsCalls,dim,w,pub,localBudget,finish,read⟩


-- The native source operations above determine the physical prices.
open Lean Meta Elab Term

/-- Read the actual native call term used by the returned cell. -/
private meta def retainedFieldCalls (evidence pair measured : Expr) : MetaM Expr :=
  lambdaTelescope evidence fun field body => do
    unless field.size==1 do throwError "expected a single native issued field"
    let calls ← match body.find? (fun term => term.isAppOf ``SignedCalendarAt.frozenNativeCalls && term.getAppNumArgs>2) with
      | some found => pure found
      | none =>
        let .app issued _ := body.consumeMData | throwError "missing original issued call term"
        let some result ← withTransparency .all <| whnfUntil (← inferType issued)
            ``BootedPinStart.PreparedHistoryDecoder.IssuedOnCalls
          | throwError "the physical field has no original calls"
        pure result.getAppArgs.back!
    unless !calls.containsFVar field[0]!.fvarId! do throwError "native call family depends on a single issued field"
    let some actual ← withTransparency .all <| whnfUntil calls ``SignedCalendarAt.frozenNativeCalls
      | throwError "expected the calendar's original native calls"
    let parameters := actual.getAppArgs
    unless ← isDefEq parameters[parameters.size-2]! measured do throwError "different physical clock"
    unless ← isDefEq parameters.back! (mkProj ``Prod 1 pair) do throwError "different funded source"
    return actual

private meta def realProgram : MetaM (Expr × Expr) := do
  let firstName := ``SignedCalendarAt.measuredFundedIssuedColumn
  let .defnInfo first ← getConstInfo firstName | throwError "expected the measured issued field operation"
  lambdaTelescope first.value fun inputs code => do
    let count := inputs.size
    let last := inputs.extract (count-2) count
    let lastNames ← last.mapM fun x => do pure (← x.fvarId!.getDecl).userName.eraseMacroScopes
    unless lastNames == #[`measured,`funded] do throwError "unexpected field coordinates {lastNames}"
    let originalInputs := inputs.extract 0 (count-2)
    let firstFive := mkAppN (← mkConstWithLevelParams firstName) inputs
    let some owned ← withTransparency .all <| whnfUntil code ``SignedCalendarAt.measuredOwnedColumn
      | throwError "the issued field no longer uses the measured owner column"
    let valid := originalInputs.back!
    let calibrated ← forallTelescope (← inferType valid) fun _ clause => do
      let some checked ← withTransparency .all <| whnfUntil clause ``SignedCalendarAt.FrozenRouteChecks
        | throwError "expected the original checked route"
      let parameters := checked.getAppArgs
      pure ((parameters.extract 0 (parameters.size-3)).push valid)
    let supplied := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSuppliedAtRoutes) (calibrated.push last[1]!)
    let acquire := mkProj ``Prod 0 supplied
    let calls ← retainedFieldCalls owned.getAppArgs.back! supplied last[0]!
    let hrule := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.guardedRegisteredPacket) (calibrated ++ #[acquire,calls])
    let price := mkAppN (← mkConstWithLevelParams ``originalWindowPrices) originalInputs
    unless (← inferType price).isAppOf ``PhysicalPrices do throwError "expected the actual seven prices of this original calendar"
    let prices := (List.range 7).toArray.map (fun i => mkProj ``PhysicalPrices i price)
    let some oi ← originalInputs.findIdxM? (fun v => do pure ((← v.fvarId!.getDecl).userName.eraseMacroScopes == `oper))
      | throwError "missing actual operational calendar"
    let rateProof ← mkProjection originalInputs[oi]! `post
    let .forallE _ guarded _ _ ← whnf (← inferType firstFive) | throwError "the fifth native field did not request the guarded returns"
    let reports ← forallBoundedTelescope guarded (some 4) (whnfType:=true) fun xs _ => do
      let .forallE _ registration _ _ ← whnf (← inferType (mkAppN hrule xs))
        | throwError "the original native packet did not request its registered run"
      if registration.containsFVar xs[3]!.fvarId! then throwError "site registration depends on an already chosen guard"
      mkForallFVars (xs.extract 0 3) registration
    withLocalDeclD `registered reports fun registered => do
      let atPoint := fun (xs : Array Expr) => do
        let rr := mkAppN registered (xs.extract 0 3)
        pure (mkAppN hrule (xs ++ #[rr,rateProof] ++ prices))
      let chargeType ← forallBoundedTelescope guarded (some 4) (whnfType:=true) fun xs _ => do
        let point ← atPoint xs
        let .forallE _ paid _ _ ← whnf (← inferType point) | throwError "the native source has no charged post"
        if xs.any (fun x => paid.containsFVar x.fvarId!) then throwError "the writer depends on a private proposed route"
        pure paid
      withLocalDeclD `charged chargeType fun charged => do
        let returned ← forallBoundedTelescope guarded (some 4) (whnfType:=true) fun xs _ => do
          let point ← atPoint xs
          mkLambdaFVars xs (mkApp point charged)
        let program := mkApp firstFive returned
        let result ← inferType program
        unless (← withTransparency .all <| whnfUntil result ``ChosenReader.WiredPinExecution).isSome do
          throwError "the actual selected calendar did not finish with its wired pin evaluation"
        let all := inputs ++ #[registered,charged]
        return ShareCommon.shareCommon' (← mkForallFVars all result, ← mkLambdaFVars all program)


set_option maxHeartbeats 10000000
set_option maxRecDepth 18000

run_cmd Lean.Elab.Command.liftTermElabM do
  installExecution247 `OAI.Computability.BorderVNP.Diagonal.completedProgram
    `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.fundedRegisteredExecution (← realProgram)
    "Execute the selected native column using the physical registration at each guarded input and the reader state returned by the charged original program."
end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarAdmittedRegisteredExecution
section
/-! # The original measured registrations and writer charges realize the funded execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Elab Term

set_option maxHeartbeats 8500000
set_option maxRecDepth 16000

/-- Read the source observations at the selected measured continuation and map its issued writer
requests to the actual retained register of team zero. -/
private meta def executionOnObservedReports : MetaM (Expr × Expr) := do
  let executionName := ``SignedCalendarAt.fundedRegisteredExecution
  let info ← getConstInfo executionName
  forallBoundedTelescope info.type (some 56) (whnfType:=true) fun args _ => do
    let n := args.size
    let last := args.extract (n-5) n
    let names ← last.mapM fun v => do pure (← v.fvarId!.getDecl).userName.eraseMacroScopes
    unless names==#[`valid,`measured,`funded,`registered,`charged] do throwError "unexpected native receipt arguments {names}"
    let valid := last[0]!
    let measured := last[1]!
    let funded := last[2]!
    let nativeRegistered := last[3]!
    let nativeCharges := last[4]!
    let prefixArgs := args.extract 0 (n-2)
    let calInputs ← forallTelescope (← inferType valid) fun _ clause => do
      let some checked ← withTransparency .all <| whnfUntil clause ``SignedCalendarAt.FrozenRouteChecks
        | throwError "missing original checked field inputs"
      let pars := checked.getAppArgs
      return (pars.extract 0 (pars.size-3)).push valid
    let supplied := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSuppliedAtRoutes) (calInputs.push funded)
    let sparse := mkProj ``Prod 1 supplied
    let agreement := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenRegisteredRunsAtMeasuredSelection)
      (calInputs ++ #[measured,sparse])
    let originalRegs ← inferType nativeRegistered
    let (reported, castReport) ← forallBoundedTelescope originalRegs (some 3) (whnfType:=true) fun xyz target => do
      let same := mkAppN agreement xyz
      let some proposition ← withTransparency .all <| whnfUntil (← inferType same) ``Eq
        | throwError "the measured registration was not restored"
      let endpoints := proposition.getAppArgs
      let ctx ← instantiateLCtxMVars (← getLCtx)
      let .ok true := Kernel.isDefEq (← getEnv) ctx (← instantiateMVars endpoints[2]!)
          (← instantiateMVars target) | throwError "the measured registration refers to another physical return"
      let input ← mkForallFVars xyz endpoints[1]!
      let cast ← withLocalDeclD `witness endpoints[1]! fun witness => do
        let result := mkAppN (mkConst ``Eq.mp [.zero]) #[endpoints[1]!,endpoints[2]!,same,witness]
        mkLambdaFVars (xyz.push witness) result
      return (input, cast)
    let some oi ← prefixArgs.findIdxM? (fun x => do pure ((← x.fvarId!.getDecl).userName.eraseMacroScopes == `oper))
      | throwError "the funded program has no operative calendar"
    let rate ← mkProjection prefixArgs[oi]! `post
    let post := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.issuedClockOfPostRequests)
      (calInputs.pop ++ #[rate,valid])
    let .forallE _ requestsType _ _ ← whnf (← inferType post) | throwError "the original writer has no registered request"
    let column := mkAppN (← mkConstWithLevelParams executionName) prefixArgs
    withLocalDeclD `reports reported fun reports =>
      withLocalDeclD `requests requestsType fun requests => do
        let registered ← forallBoundedTelescope originalRegs (some 3) (whnfType:=true) fun xyz _ => do
          let receipt := (mkAppN castReport (xyz.push (mkAppN reports xyz))).headBeta
          mkLambdaFVars xyz receipt
        let originalPost := mkApp post requests
        let kept ← forallBoundedTelescope (← inferType nativeCharges) (some 1) (whnfType:=true) fun field _ => do
          let after := mkAppN originalPost field
          let .forallE _ team _ _ ← whnf (← inferType after) | throwError "missing original team coordinate"
          let zero ← mkAppOptM ``OfNat.ofNat #[some team,some (mkNatLit 0),none]
          mkLambdaFVars field (mkApp after zero)
        let native := mkAppN column #[registered,kept]
        let ty ← inferType native
        let xs := prefixArgs ++ #[reports,requests]
        let conclusion ← mkForallFVars xs ty
        let proof ← mkLambdaFVars xs native
        unless !proof.hasFVar && !conclusion.hasFVar do throwError "an independent registered source remained"
        return ShareCommon.shareCommon' (conclusion,proof)


run_cmd Lean.Elab.Command.liftTermElabM do
  installExecution247 `OAI.Computability.BorderVNP.Diagonal.observedProgram
    `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.fundedExecutionAtReportedPost (← executionOnObservedReports)
    "The registered source reports at the measured continuation and the actual writer requests on the selected fields furnish the original wired pin execution."


end Diagonal

end BorderVNP
end Computability
end OAI
end
