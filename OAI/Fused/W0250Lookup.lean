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

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarLookupOwnerReadback
section
/-! # The owning team at each declared cell of the attained calendar frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta TeamContraction

/-- Apply the owner read to the actual returned frame. The selected-site operation
shares its fifty parameters with the selected record, including its finite enumerations.
The attained writer's stored owner is its declared-team word at each original cell. -/
private meta def calendarLookupOwnerRead : MetaM Expr := do
  let lookup ← getConstInfo ``SignedCalendarAt.frozenLookupAt
  let origin := mkConst lookup.name (lookup.levelParams.map Level.param)
  let owner ← getConstInfo ``PreparationFrame.SelectedLookupSites.ownerOnDeclaredCell
  forallTelescopeReducing lookup.type fun inputs shape => do
    let some record ← whnfUntil shape ``PreparationFrame.SelectedLookupSites
      | throwError "expected the original calendar's selected physical frame"
    let selected := mkAppN origin inputs
    -- The owner lemma uses the selected port and inventory universes. Its finite
    -- receiver rows are in Type, the final universe parameter of the selected record.
    let levels := record.getAppFn.constLevels!.take owner.levelParams.length
    let read := mkAppN (mkConst owner.name levels) (record.getAppArgs.push selected)
    let written ← forallTelescope (← whnf (← inferType read)).bindingDomain! fun cell declared => do
      let some (_, physical, _) := declared.eq? | throwError "expected the stored declared owner word"
      mkLambdaFVars cell (← mkEqRefl physical)
    mkLambdaFVars inputs (mkApp read written)

/-- The full original calendar, matching declaration, and cell quantifiers of the
attained native read, taken from its physical frame. -/
elab "calendarLookupOwnerReadType%" : term => do inferType (← calendarLookupOwnerRead)

/-- The native owner words of the attained frame at the selected calendar's original
pin, history, shared subtotal claim, and broadcast. -/
abbrev SignedCalendarAt.LookupOwnerReadback : Prop := calendarLookupOwnerReadType%

/-- Every original cell of every matching route on the attained calendar frame reads
the very team assigned to it by its checked broadcast. -/
theorem SignedCalendarAt.frozenLookupOwnerReadback : SignedCalendarAt.LookupOwnerReadback := by
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← calendarLookupOwnerRead)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarLookupSourceOwners
section
/-! # The owner allocation of the selected writer and the published report source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta TeamContraction

/-- Recover the source published at the actual issuing teams' addresses. This uses the
same calendar as the lookup, projecting its execution grid and retaining its history. -/
private meta def publishedLookupSource (inputs : Array Expr) : MetaM Expr := do
  let mut byName : NameMap Expr := {}
  for arg in inputs do
    byName := byName.insert (← arg.fvarId!.getUserName) arg
  let some oper := byName.find? `oper | throwError "missing the calendar execution"
  let some execution ← whnfUntil (← inferType oper) ``FrozenExecutionAt
    | throwError "expected the attained calendar's execution"
  let grid := mkAppN (mkConst ``FrozenExecutionAt.grid execution.getAppFn.constLevels!) (execution.getAppArgs.push oper)
  byName := byName.insert `grid grid
  let some history := byName.find? `hist | throwError "missing the selected history"
  let source ← getConstInfo ``SignedCalendarAt.issuedReportSource_atCommonFrame
  let mut claim := mkConst source.name (source.levelParams.map Level.param)
  let mut ty := source.type
  while ty.isForall do
    let .forallE name expected body kind := ty | unreachable!
    let arg ← if kind.isInstImplicit then synthInstance expected
      else if name == `h then pure history
      else match byName.find? name with
        | some recorded => pure recorded
        | none => throwError "missing calendar source parameter {name}"
    claim := mkApp claim arg
    ty := body.instantiate1 arg
  let some (_, published, _) := (← whnf (← inferType claim)).eq? | throwError "expected the equality at the common frame"
  return published

/-- Compare the allocation accepted by the literal native routing program with the
one indexing the source of the original W reports on the same calendar. -/
private meta def originalLookupSourceOwners : MetaM (Expr × Expr) := do
  let lookup ← getConstInfo ``SignedCalendarAt.frozenLookupAt
  let read ← getConstInfo ``SignedCalendarAt.frozenLookupOwnerReadback
  forallTelescopeReducing lookup.type fun inputs _ => do
    let observation := mkAppN (mkConst read.name (read.levelParams.map Level.param)) inputs
    let actualRoute := (← whnf (← inferType observation)).bindingDomain!
    let some routed ← whnfUntil actualRoute ``Cube.Physical.NativeAssignments.Routed
      | throwError "expected the selected native routing allocation"
    let published ← publishedLookupSource inputs
    let some source ← whnfUntil (← inferType published) ``RoutingISA.Evaluator.SignedPrep.SourceReports
      | throwError "expected the original published report source"
    let physical := routed.getAppArgs.back!
    let mathematical := source.getAppArgs.back!
    return (← mkForallFVars inputs (← mkEq physical mathematical),
      ← mkLambdaFVars inputs (← mkEqRefl physical))

/-- The equality at the original cal, pin, history, and broadcast, including every
selector and group accepted in the native word universe. -/
elab "calendarLookupSourceOwnersType%" : term => do return (← originalLookupSourceOwners).1

/-- Equality of the numerical owner functions used by native routing and the W source. -/
abbrev SignedCalendarAt.LookupSourceOwnerEquality : Prop := calendarLookupSourceOwnersType%

/-- The attained calendar writer allocates every selector and group to the team used
by its original published source. -/
theorem SignedCalendarAt.frozenLookupSourceOwners : SignedCalendarAt.LookupSourceOwnerEquality := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← originalLookupSourceOwners).2
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarLookupEmissionOwners
section
/-! # The native receiving team of each cell on a proposed lookup report -/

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


open Packing.RoutingOutputs RoutingISA.SignedTaskArena GeometryFrameEncoding
open VPVNP.VerifierNetwork BorderVNP.PackedHistoryCircuit

set_option cleanup.letToHave false
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000

open Lean Meta Elab Term in
private meta def selectedOwnerObserver (inputs : Array (Name × Expr)) : TermElabM Expr := do
  let head ← mkConstWithFreshMVarLevels ``SignedPrep.CandidateReportPublication.proposedOwnersAtSource
  forallTelescope (← inferType head) fun args _ => do
    let mut values : Std.HashMap FVarId Expr := {}
    for (name, actual) in inputs do
      let some parameterExpr ← args.findM? fun v => return (← v.fvarId!.getDecl).userName == name |
        throwError "missing original owner operand {name}"
      values := values.insert parameterExpr.fvarId! actual
      unless name == `ownerAt do
        let formalType ← inferType parameterExpr
        let some c := formalType.getAppFn.constName? | throwError "expected an original report or equality"
        let some actualType ← whnfUntil (← inferType actual) c | throwError "expected original {c}"
        unless ← isDefEq formalType.getAppFn actualType.getAppFn do throwError "original owner universe mismatch"
        for formal in formalType.getAppArgs, native in actualType.getAppArgs do
          if formal.isFVar then values := values.insert formal.fvarId! native
    let mut parameters := #[]
    for x in args do
      let name := (← x.fvarId!.getDecl).userName
      if name == `u then return mkAppN head parameters
      let some value := values[x.fvarId!]? | throwError "original report did not supply parameter {name}"
      parameters := parameters.push value
    throwError "missing original receiving team"

-- Infer the native parameters once from the returned records and the two
-- equalities. The resulting operation still quantifies every possible report.
open Lean Meta Elab Term in
local elab "selectedOwnerObserver% " p:term:max o:term:max owner:term:max
    labels:term:max allocated:term:max : term => do
  selectedOwnerObserver #[ (`K, ← elabTerm p none), (`opening, ← elabTerm o none),
    (`ownerAt, ← elabTerm owner none), (`names, ← elabTerm labels none),
    (`allocated, ← elabTerm allocated none)]

def storeEmissionOwners {P : Prop} (proof : P) : PSigma (fun Q : Prop => Q) :=
  ⟨P, proof⟩

open Lean Meta Elab Term in
local elab "storeEmissionOwners% " report:term : term => do
  let proof ← withoutErrToSorry (elabTerm report none)
  return mkApp2 (mkConst ``storeEmissionOwners) (← inferType proof) proof


open Lean Meta Elab Term
/-- The physical lookup fixes all the common operands of both reports. -/
private meta def emittedFamily (body : Syntax) : TermElabM Expr := do
  let lookup ← mkConstWithLevelParams ``SignedCalendarAt.frozenLookupAt
  let ty ← inferType lookup
  forallBoundedTelescope ty (some ty.getForallArity) fun xs _ => do
    let pub := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.LookupReportPublicationAt) xs
    let opened := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.LookupReportOpeningAt) xs
    withLocalDeclD `publication pub fun p =>
      withLocalDeclD `opened opened fun o => do
        let proof ← elabTerm body none
        synthesizeSyntheticMVarsNoPostponing
        mkLambdaFVars (xs ++ #[p,o]) (← instantiateMVars proof)

local elab "assemble_emission " body:term : command => Lean.Elab.Command.liftTermElabM do
  let name := `OAI.Computability.BorderVNP.Diagonal.lookupEmissionOwners
  let value := ShareCommon.shareCommon (← emittedFamily body)
  if value.hasFVar || value.hasMVar || value.hasSorry then throwError "unclosed emission witness"
  let ty := ShareCommon.shareCommon (← inferType value)
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type := ty, value,
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })
  addDocStringCore name "The physical owner array paired with the original report."

assemble_emission
  let s := cal.frozenLookupAt oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let installed := originalLookupFrame% s
  let projectedOwner := issuedField% owned (issuedField% projection s)
  let labels := onReturnedCalendar% s for SignedCalendarAt.frozenLookup_packetLabel
  let owners := onReturnedCalendar% s for SignedCalendarAt.frozenLookupSourceOwners
  storeEmissionOwners% atReportOpening% (type_of% @opened) with
      operands H delivery eqTab eqRow writer runs pins recv q endRows handoff observed asOpening% AtReturn =>
    let opening : AtReturn := opened operands H delivery eqTab eqRow writer runs pins recv q endRows handoff observed
    let z := installed.replay (cal.frozenRouteBlock chart reader chargeFit) operands
    let exterior := z.1
    let K := originalReportEvidence% publication at [exterior]
    let observedWord := onReturnedCalendar% s for SignedCalendarAt.frozenLookupOwnerReadback at [q.val, q.property.1]
    let registered := publishedOwnerRead% observedWord via projectedOwner
    selectedOwnerObserver% K opening registered labels owners


open Lean Meta Elab Term

/-- The packaged claim and its proof share a single dependent argument list. -/
private meta def emissionProjection (asType : Bool) : MetaM Expr := do
  let c ← mkConstWithLevelParams ``lookupEmissionOwners
  forallTelescope (← inferType c) fun xs _ => do
    let data := mkAppN c xs
    if asType then mkForallFVars xs (mkProj ``PSigma 0 data)
    else mkLambdaFVars xs (mkProj ``PSigma 1 data)

local elab "emissionClaim%" : term => emissionProjection true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem SignedCalendarAt.frozenLookupEmissionOwners : emissionClaim% := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← emissionProjection false)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


