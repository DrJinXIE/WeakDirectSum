module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Modified for the MO-444412 build. Imports and compatibility changes are recorded in audit/.
public import OAI.Fused.W0256b
public import OAI.Computability.BorderVNP.DiagonalOriginalCanonicalReportReceipt
public import OAI.Computability.BorderVNP.DiagonalCalendarMixedOnOriginalReports
public import OAI.Computability.BorderVNP.DiagonalCalendarReportGeometryOnOriginalReports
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
public import OAI.Fused.W0163
public import OAI.Fused.W0032

@[expose] public section

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarMarkersAtReportedExterior
section
/-! # Issued geometry markers on the checked site at its original exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal


open Lean Meta Elab Term TeamContraction JointHeader
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option cleanup.letToHave false

def keepPacket {P : Prop} (packet : P) : PSigma (fun claim : Prop => claim) := ⟨P,packet⟩


-- The actual header, wire and pin occur in the selected site's
-- statement. In particular the same pin prepared the geometry return.
private meta def markOriginalSite (xs : Array Expr) (chosen : Expr) : MetaM Expr := do
  let some native ← whnfUntil (← inferType chosen) ``PreparationFrame.SelectedLookupSites
    | throwError "expected the original lookup sites"
  let params := native.getAppArgs
  let some bits ← whnfUntil params[12]! ``PositiveFields.bits
    | throwError "expected the original packet fields"
  let p := bits.getAppArgs.back!
  let stages := mkAppN (mkConst ``PreparationFrame.SelectedLookupSites.returnedSiteStages native.getAppFn.constLevels!)
    (params.push chosen)
  let grid ← mkProjection xs[39]! `grid
  let baseArgs := (xs.extract 0 50).set! 39 grid
  let rule := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenMarkerPacketOnInstalledReturn)
    (baseArgs ++ #[xs[53]!,p])
  let .forallE _ encoded _ _ ← whnf (← inferType rule) | throwError "missing encoded profile"
  let some eq ← whnfUntil encoded ``Eq | throwError "missing original profile equality"
  let code ← mkEqRefl eq.getAppArgs[1]!
  let layout := mkAppN (← mkConstWithLevelParams ``HeaderExterior.changeLayout)
    #[params[0]!,params[1]!,params[4]!,params[11]!,params[46]!,params[47]!,params[12]!]
  forallBoundedTelescope (← inferType stages) (some 2) fun actual _ => do
    let wire := mkApp (mkProj ``Equiv 1 layout) actual[0]!
    let attained := mkProj ``And 0 (mkAppN stages actual)
    let some ex ← whnfUntil (← inferType attained) ``Exists | throwError "missing attained return"
    let choose := mkAppN (mkConst ``Classical.choose ex.getAppFn.constLevels!) (ex.getAppArgs.push attained)
    let witness := mkAppN (mkConst ``Classical.choose_spec ex.getAppFn.constLevels!) (ex.getAppArgs.push attained)
    let memory ← mkProjection (mkProj ``And 0 witness) `geometryMemory
    let some same ← whnfUntil (← inferType memory) ``Eq | throwError "missing memory equality"
    let proof := mkAppN rule #[code,wire,actual[1]!,params[17]!,choose,same.getAppArgs[1]!,memory]
    mkLambdaFVars actual proof

local elab "markersOnCalendar%" : term => do
  let read ← mkConstWithLevelParams ``SignedCalendarAt.routeReadbackOnOriginalReports
  forallBoundedTelescope (← inferType read) (some 55) fun xs _ => do
    let sites := mkProj ``CheckedRouteReadback 1 (mkAppN read xs)
    forallBoundedTelescope (← inferType sites) (some 2) (whnfType:=true) fun ys _ => do
      let marked ← markOriginalSite xs (mkAppN sites ys)
      let all ← mkLambdaFVars (xs.extract 49 55 ++ ys) marked
      let packet := mkApp2 (mkConst ``keepPacket) (← inferType all) all
      mkLambdaFVars (xs.extract 0 49) packet


-- Keep the small public signature separate from the original dependent
-- proof. The definition and projection theorem are both checked by Lean.
open Lean.Elab.Command in
local elab "declare_calendar_markers " body:term : command => liftTermElabM do
  let term ← elabTerm body none
  synthesizeSyntheticMVarsNoPostponing
  let value := ShareCommon.shareCommon (← instantiateMVars term)
  if value.hasFVar || value.hasMVar || value.hasSorry then throwError "incomplete report evidence"
  let pack := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.returnedMarkers
  let result := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.markersAtOriginalReportedExterior
  let sig ← inferType value
  addDecl (forceExpose := true) (.defnDecl {
    name := pack, levelParams := [], type := ShareCommon.shareCommon sig, value := value
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })
  let (claim,proof) ← forallBoundedTelescope sig (some 49) fun xs _ => do
    let packet := mkAppN (mkConst pack) xs
    return (← mkForallFVars xs (mkProj ``PSigma 0 packet), ← mkLambdaFVars xs (mkProj ``PSigma 1 packet))
  addDecl (.thmDecl { name := result, levelParams := [], type := claim, value := proof })
  addDocStringCore result "The completed startup return supplies marker words, inverse ranks and marker bounds on the receiving team."

declare_calendar_markers markersOnCalendar%

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarMarkersOnOriginalReports
section
/-! # The issued marker packet on every original reported field and receiving team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ReportedFieldMarkers
open Lean Meta Elab Term Command RoutingISA RoutingISA.Evaluator TeamContraction

set_option maxRecDepth 16000
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 4000

private meta def projection (x : Expr) (i : Nat) : MetaM Expr := do
  let t ← whnf (← inferType x)
  let some n := t.getAppFn.constName? | throwError "missing native product"
  return mkProj n i x

private meta def indexed (args : Array Expr) (key : Name) : MetaM Nat := do
  let some ix ← args.findIdxM? fun x => return (← x.fvarId!.getUserName) == key |
    throwError "missing original input {key}"
  return ix

/-- The registered native owner carries its actual source exterior as an index. -/
private meta def ownerIndex (owner : Expr) : TermElabM (Expr × Expr) := do
  let ty ← inferType owner
  let some receipt ← whnfUntil ty ``PreparationFrame.ReturnedOwnershipAt |
    throwError "the original cell owner has no attained exterior"
  let sig ← getConstInfo ``PreparationFrame.ReturnedOwnershipAt
  forallBoundedTelescope sig.type (some receipt.getAppNumArgs) fun args _ =>
    return (receipt.getAppArgs[← indexed args `origin]!,receipt.getAppArgs[← indexed args `R]!)

private meta def markerOnField (inputs : Array Expr) (checks issued f : Expr) : TermElabM (Expr × Expr) := do
  let take := fun (key : Name) => do return inputs[← indexed inputs key]!
  let syntaxOf := fun (key : Name) => do exprToSyntax (← take key)
  let pin ← projection f 0
  let tail ← projection f 1
  let hist ← projection tail 0
  let parts ← projection tail 1
  let route ← projection (← projection parts 0) 0
  let claim ← projection (← projection parts 1) 0
  let cal ← syntaxOf `cal
  let oper ← syntaxOf `oper
  let position ← syntaxOf `position
  let chart ← syntaxOf `chart
  let reader ← syntaxOf `reader
  let charge ← syntaxOf `chargeFit
  let values ← syntaxOf `values
  let qpos ← syntaxOf `qpos
  let hi ← exprToSyntax hist
  let rt ← exprToSyntax route
  let honest ← elabTerm (← `(SignedCalendarAt.frozenRouteAllowedForOwner $cal ($oper).grid $qpos $position $chart $reader $charge $values $hi)) none
  let declared ← elabTerm (← `(SignedPrep.routeBroadcast (SignedCalendarAt.frozenPlannerTask $cal ($oper).grid $qpos $position $chart $reader $charge).cube _ $rt)) none
  let entries ← elabTerm (← `(SignedCalendarAt.frozenFrameEntries $cal ($oper).grid $qpos $position $chart $reader $charge $values)) none
  synthesizeSyntheticMVarsNoPostponing
  let allowed := mkApp (← instantiateMVars honest) route
  let raw ← instantiateMVars declared
  let w := issued.getAppArgs
  let owner := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuedOwnershipAtOriginalOfCandidates)
    (w.extract 0 (w.size-1) ++ #[← instantiateMVars entries,checks,f])
  let (anchor, teamPred) ← ownerIndex owner
  let family := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.markersAtOriginalReportedExterior) inputs
  let observed := mkAppN family #[pin,hist,claim,raw,allowed,anchor]
  let team := mkApp (Lean.mkConst ``Fin) (mkApp (Lean.mkConst ``Nat.succ) teamPred)
  withLocalDeclD `u team fun u => do
    let marked := mkApp observed u
    let type ← inferType marked
    let some predicate ← whnfUntil type ``SignedCalendarAt.frozenIssuedMarkerPacket |
      throwError "expected the complete packet on this returned geometry"
    let vars := inputs ++ #[f,u]
    return (← mkForallFVars vars predicate,← mkLambdaFVars vars marked)

run_cmd liftTermElabM do
  let prior ← getConstInfo ``SignedCalendarAt.routeReadbackOnOriginalReports
  let (type,proof) ← forallTelescope prior.type fun params _ => do
    let inputs := params.extract 0 ((← indexed params `reports)+1)
    let checks := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.routeInputsOnOriginalReports) inputs
    let writer ← nativeWriterOnCheckedRoutes checks
    let .forallE _ field _ _ ← whnf (← inferType writer) | throwError "missing true native field"
    withLocalDeclD `f field fun f => markerOnField inputs checks writer f
  let proof := ShareCommon.shareCommon (← instantiateMVars proof)
  if proof.hasFVar || proof.hasMVar || proof.hasSorry then throwError "unclosed marker proof"
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.fundedMarkersOnOriginalReports
  let signature := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.OriginalReportedMarkerStatement
  let fullType := ShareCommon.shareCommon type
  addDecl (forceExpose := true) (.defnDecl {name := signature, levelParams := prior.levelParams, type := .sort .zero, value := fullType, hints := .abbrev, safety := .safe})
  let some _ := (← getEnv).toKernelEnv.find? signature | throwError "unregistered marker proposition"
  addDocStringCore signature "The issued marker packet on the returned geometry of each original field and receiving team."
  let target := Lean.mkConst signature (prior.levelParams.map Level.param)
  addDecl (.thmDecl {name, levelParams := prior.levelParams, type := target, value := proof})
  let some _ := (← getEnv).toKernelEnv.find? name | throwError "unregistered marker theorem"
  addDocStringCore name "The registered field’s own returned geometry contains the issued marker words, inverse ranks and marker bounds at the exterior of its actual owner."

end Diagonal.ReportedFieldMarkers

end BorderVNP
end Computability
end OAI
end


namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Original funded sparse rows on the admitted reports -/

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
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1))
    (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "copies₁" => TeamScales.width (l+1) scales.α
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

open RoutingISA.Evaluator.SignedPrep _root_.OAI.Computability.BorderVNP.Cube

open RoutingISA.FragmentRows DiagonalTallyCellReports DiagonalTallyAllocation FiniteEvaluator
open _root_.OAI.Computability.BorderVNP.Cube.Physical _root_.OAI.Computability.BorderVNP.Cube.Tally TeamContraction.JointHeader

open Lean Meta Elab Term

private meta def reportWitness (p : Expr) : MetaM (Expr × Expr) := do
  let some ty ← whnfUntil (← inferType p) ``Exists | throwError "expected the recorded original return"
  let args := ty.getAppArgs.push p
  return (mkAppN (mkConst ``Classical.choose ty.getAppFn.constLevels!) args,
    mkAppN (mkConst ``Classical.choose_spec ty.getAppFn.constLevels!) args)

private meta def actualSlot (p : Expr) : MetaM Expr := do
  let some ty ← whnfUntil (← inferType p) ``Nonempty | throwError "missing the chosen original evidence"
  return mkAppN (mkConst ``Classical.choice ty.getAppFn.constLevels!) (ty.getAppArgs.push p)

private meta def originalReportWindow (candidate : Expr) : MetaM Expr := do
  let (_, rest) ← reportWitness (mkProj ``And 0 candidate)
  let (_, cell) ← reportWitness rest
  let record ← actualSlot cell
  let fit ← mkProjection record `endFit
  let some less ← whnfUntil (← inferType fit) ``LT.lt | throwError "expected the original word bound"
  let some address ← whnfUntil less.getAppArgs[less.getAppNumArgs-2]! ``SignedTaskArena.Layout.endAddress |
    throwError "expected the original physical end address"
  return mkAppN (← mkConstWithLevelParams ``SignedTaskArena.Layout.cube_stop_lt_word) (address.getAppArgs.push fit)

private meta def fundedOriginalRows (target : Expr) : TermElabM Expr := withoutErrToSorry do
  let some family ← whnfUntil target ``SignedCalendarAt.OriginalReportEmissionRows |
    throwError "expected the original calibrated ordinal and source-value census"
  let base := family.getAppArgs
  let funding := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.fundedReadAtOriginalReportMarker) base
  let candidate := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.reportedCandidateOnOriginalReports) base
  forallBoundedTelescope target (some 5) fun issued _ => do
    let #[f, u, fit, cells, e] := issued | throwError "expected the actual field, team and emission"
    let team : Name → TermElabM Expr := fun name => do
      return mkAppN (← mkConstWithLevelParams name) (base ++ #[f, u])
    let marked ← team ``SignedCalendarAt.fundedMarkersOnOriginalReports
    let paid ← exprToSyntax (mkAppN funding #[f, u, fit, cells, e, mkProj ``And 0 marked])
    let geometry ← team ``SignedCalendarAt.reportGeometryOnOriginalReports
    let cables ← exprToSyntax (mkProj ``And 0 geometry)
    let widths ← exprToSyntax (mkProj ``And 0 (mkProj ``And 1 geometry))
    let banks ← exprToSyntax (mkProj ``And 1 (mkProj ``And 1 geometry))
    let mixed ← team ``SignedCalendarAt.mixedReportOnOriginalReports
    let (stored, returned) ← reportWitness mixed
    let memory ← exprToSyntax stored
    let here ← exprToSyntax (mkProj ``And 0 returned)
    let source ← exprToSyntax (mkProj ``And 1 (mkProj ``And 1 returned))
    let slot ← team ``SignedCalendarAt.canonicalEntryOnOriginalReports
    let placed ← exprToSyntax (← actualSlot (mkProj ``And 0 (mkProj ``And 1 (mkProj ``And 1 slot))))
    let words ← exprToSyntax (← team ``SignedCalendarAt.encodedWordsOnOriginalReports)
    let room ← exprToSyntax (← originalReportWindow (mkApp candidate f))
    let result ← elabTerm (← `(fundedOriginalReportAtPlacements% $paid
      at [$cables, $widths, $banks, $memory, $here, $source] using $placed $words $room)) none
    synthesizeSyntheticMVarsNoPostponing
    mkLambdaFVars issued (← instantiateMVars result)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 24000 in
set_option cleanup.letToHave false in
theorem originalReportedEmissionRows
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (reports : ∀ i hist claim raw allowed,
      cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) :
    cal.OriginalReportEmissionRows oper qpos position chart reader chargeFit values h reports := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.withContext do
      goal.assign (← fundedOriginalRows (← goal.getType))
      Lean.Elab.Tactic.replaceMainGoal []

/-- The original ordinal and source-value statement on every admitted report. -/
abbrev SignedCalendarAt.OriginalReportedRowStatement : Prop := type_of% (@originalReportedEmissionRows)

/-- All original native emissions carry their scheduled cells, incoming widths,
report tails, global ordinals and values on the supplied family of raw reports. -/
theorem SignedCalendarAt.fundedEmissionRowsOnOriginalReports : SignedCalendarAt.OriginalReportedRowStatement := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← mkConstWithLevelParams ``originalReportedEmissionRows)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
