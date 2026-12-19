module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Local amalgamation of OpenAI/math sources. Original notices follow.
public import OAI.Fused.W0209
public import OAI.Fused.W0203
public import OAI.Fused.W0248b
public import OAI.Grouped.G074
public import OAI.Fused.W0220
public import OAI.Fused.W0190
public import OAI.Fused.W0199
public import OAI.Fused.W0230
public import OAI.Fused.W0212

@[expose] public section

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarRouteInputsOnOriginalReports
section
/-! # Native route inputs from the original report family

Each admitted header returns a physical frame and its builder. The same
selected frames supply both the decoder's site data and its route checks. -/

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
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

local notation3 (prettyPrint := false) "frameEntries(" vs ")" =>
  cal.frozenFrameEntries oper.grid qpos position chart reader chargeFit vs



set_option cleanup.letToHave false in
set_option maxHeartbeats 25600000 in
/-- Read the frame, builder and returned reports belonging to an admitted
raw declaration at this pin and its proposed team subtotals. -/
noncomputable def SignedCalendarAt.routeReadbackOnOriginalReports
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (reports : ∀ i hist claim raw allowed,
      cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*qdim*w₁) → Bool) :=
  checkedReturnedSites%
    (cal.frozenRoutedAt oper.grid qpos position chart reader chargeFit values h i hist claim
      ((selectedTask).lookupFrame 0) (frameEntries(values) hist)),
    (fun raw allowed => (cal.frozenBuilderAtFromReports oper qpos position chart reader chargeFit
      values h i hist claim raw allowed (reports i hist claim raw allowed)).down),
    (cal.frozenCheckedBroadcast oper.grid qpos position chart reader chargeFit oper.routing values h i hist claim)

attribute [local irreducible] Fintype.card Finset.univ SignedCalendarAt.frozenRoutedAt
  SignedCalendarAt.frozenFrameEntries

set_option maxRecDepth 23000
set_option maxHeartbeats 18000000

open Lean Meta Elab Term in
-- The returned frame already contains the checked inputs. Retain its exact
-- telescope, including the entry-count function, instead of expanding the
-- layout and the decoder again when projecting that field.
run_cmd Lean.Elab.Command.liftTermElabM do
  let rd ← mkConstWithLevelParams ``SignedCalendarAt.routeReadbackOnOriginalReports
  let (type,value) ← forallBoundedTelescope (← inferType rd) (some 55) fun xs _ => do
    unless xs.size == 55 do throwError "unexpected readback telescope"
    let input := mkProj ``CheckedRouteReadback 0 (mkAppN rd xs)
    let some checks ← whnfUntil (← inferType input) ``CheckedRouteInputs
      | throwError "missing checked route"
    let some recordedRoute ← whnfUntil checks.getAppArgs.back! ``SignedCalendarAt.frozenRoutedAt
      | throwError "missing original decoder"
    let args := recordedRoute.getAppArgs
    let entries := args.back!
    unless entries.isAppOf ``SignedCalendarAt.frozenFrameEntries && entries.appArg! == xs[53]!
      do throwError "unexpected count of frame entries"
    let counts ← mkLambdaFVars #[xs[53]!] entries
    let frame ← mkConstWithLevelParams ``SignedCalendarAt.FrozenRouteChecks
    let target := mkAppN frame ((args.extract 0 (args.size - 5)).push counts ++ xs.extract 52 55)
    return (← mkForallFVars xs target, ← mkLambdaFVars xs input)
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.routeInputsOnOriginalReports
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type, value
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })
  addDocStringCore name "The reached native decoder receives these sites, with the checks from the same original report family at the same raw pin."

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarCandidateOnOriginalReports
section
/-! # The original native candidate from the returned reports on the same frozen calendar -/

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


open Lean Meta Elab Term
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

-- Store the family together with the proposition inferred for it. The
-- projection theorem below refers to this exact family, including its indices.
private meta def saveOriginalFamily (name : Name) (packet : Expr) : TermElabM Unit := do
  let value := ShareCommon.shareCommon packet
  if value.hasFVar || value.hasMVar || value.hasSorry then throwError "incomplete original report family"
  let type := ShareCommon.shareCommon (← inferType value)
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type, value
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })

private meta def exposeOriginalFamily (source name : Name) (doc : String) : TermElabM Unit := do
  let d ← mkConstWithLevelParams source
  let (type,value) ← forallTelescope (← inferType d) fun xs _ => do
    let packet := mkAppN d xs
    return (← mkForallFVars xs (mkProj ``PSigma 0 packet), ← mkLambdaFVars xs (mkProj ``PSigma 1 packet))
  addDecl (.thmDecl {name, levelParams := [], type, value})
  addDocStringCore name doc


-- Assemble the native writer and the returned report on the same route.
-- The last argument is the replay observation, as in the public statement.
local elab "collectOriginalCandidate " body:term : command => Lean.Elab.Command.liftTermElabM do
  let source ← mkConstWithLevelParams ``SignedCalendarAt.routeReadbackOnOriginalReports
  let value ← forallBoundedTelescope (← inferType source) (some 51) fun xs ty => do
    let .forallE _ observed _ _ := ty | throwError "missing report observations"
    withLocalDeclD `replay observed fun replay => do
      let packet ← elabTerm body none
      synthesizeSyntheticMVarsNoPostponing
      mkLambdaFVars (xs.push replay) (← instantiateMVars packet)
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.candidateOnOriginalReports
  saveOriginalFamily name value
  addDocStringCore name "Collect the native writer and the returned report for every original calendar field."
  exposeOriginalFamily name `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.reportedCandidateOnOriginalReports
    "Recover the actual bundle bank, original count digits and attained candidate geometry for the selected route, and identify its owner-family return with the native prefix of this very calendar field."

collectOriginalCandidate
  let checks := cal.routeInputsOnOriginalReports oper qpos position chart reader chargeFit values h replay
  originalCandidateFamily% (nativeWritersForChecked% checks)
    (cal.routeReadbackOnOriginalReports oper qpos position chart reader chargeFit values h replay)
    (cal.frozenRouteAllowedForOwner oper.grid qpos position chart reader chargeFit values)
    (cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarBeforeDispatchOnOriginalReports
section
/-! # Allocated report rows on the original registered candidate before sparse emission -/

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

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "R₁" => b.physical.teamsPred (l+1)

variable (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1))
    (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


open RoutingISA.Evaluator.SignedPrep

def retainOriginalRows {P : Prop} (prepared : P) : PSigma (fun goal : Prop => goal) :=
  ⟨P,prepared⟩

open Lean Meta Elab Term
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000

-- Bind the calendar arguments from the readback. The reported candidate
-- still carries the actual owning visit of the selected field.
local elab "prepareRecordedRows " body:term : command => Lean.Elab.Command.liftTermElabM do
  let source ← mkConstWithLevelParams ``SignedCalendarAt.routeReadbackOnOriginalReports
  let value ← forallBoundedTelescope (← inferType source) (some 49) fun xs _ => do
    let packet ← elabTerm body none
    synthesizeSyntheticMVarsNoPostponing
    mkLambdaFVars xs (← instantiateMVars packet)
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.originalRowsOnReports
  saveOriginalFamily name value
  exposeOriginalFamily name `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.receivedBeforeDispatchOnOriginalReports
    "Given all original report observations for the field, each receiving team has its allocated native report input and agreement with the routed source cells."

prepareRecordedRows
  let reports := cal.reportedCandidateOnOriginalReports oper qpos position chart reader chargeFit
  retainOriginalRows <| fun values h reportsAt f (u : Fin (b.physical.teamsPred (l+1)+1)) =>
    let report := reports values h reportsAt f
    let actual := report.1.choose_spec.choose_spec.some
    preparedOnAttainedOwner% actual (report.2) u

-- Project the allocation from the prepared scanner on those same five
-- arguments (values, pin, observations, field and team).
run_cmd Lean.Elab.Command.liftTermElabM do
  let source ← mkConstWithLevelParams ``SignedCalendarAt.receivedBeforeDispatchOnOriginalReports
  let value ← forallBoundedTelescope (← inferType source) (some 49) fun xs ty => do
    forallBoundedTelescope ty (some 5) fun ys _ => do
      unless ys.size == 5 do throwError "unexpected scanner telescope"
      let claim ← mkLambdaFVars ys (mkProj ``And 0 (mkAppN source (xs ++ ys)))
      let packet := mkApp2 (mkConst ``retainOriginalRows) (← inferType claim) claim
      mkLambdaFVars xs packet
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.allocatedRowsOnReports
  saveOriginalFamily name value
  exposeOriginalFamily name `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.beforeDispatchOnOriginalReports
    "On the same family of report observations, the native control return prepares and allocates its original rows before sparse emission on every issued prefix."

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarFundedEmissionOnOriginalReports
section
/-! # Sparse emission on an original report family -/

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
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
local notation "tiles" => GridHosts.tileCount axes d₁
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

open RoutingISA.Evaluator.SignedPrep _root_.OAI.Computability.BorderVNP.Cube

local notation3 (prettyPrint := false) "planner" =>
  cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit
open Packing.RoutingOutputs RoutingISA.Evaluator.ScheduleClock

local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  prog₁ a₁ ℓ₁ (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable oper.grid qpos position initial₁
local notation3 (prettyPrint := false) "issueDir" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest ((initial₁).next+7*(issueDir).candidates) cap₁ ((located₁).raw.reserve ceiling₁).size
    (located₁).outputs w₁

local notation "par" => pairedTableParameters (l+1) size₁
local notation "atoms" => paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "queryWidth" => Fintype.card (Board.Physical par (budget₁+6) w₁ atoms)
local notation "guessWidth" => Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))

/-- The allocated finish windows at the original field on the planner task itself. -/
theorem originalPlannerAddresses :
    let t := planner
    let ctl := controlsBase origin₁ t.cube.cables t.cube.cells (dir₁).entries ((dir₁).teams*(dir₁).sites)
    t.FinishAddresses initial₁ ctl t.cube.header.profile t.cube.n t.cube.header.d t.cube.header.cap w₁ w₁
      queryWidth guessWidth reader.gates := by
  let contract (t : SignedTaskArena.Layout) :=
    t.FinishAddresses initial₁ (controlsBase origin₁ t.cube.cables t.cube.cells (dir₁).entries ((dir₁).teams*(dir₁).sites))
      t.cube.header.profile t.cube.n t.cube.header.d t.cube.header.cap w₁ w₁ queryWidth guessWidth reader.gates
  have same := (cal.frozenEarlyTask oper.grid qpos position chart reader chargeFit).symm.trans
    (cal.frozenPlannerTask_eq oper.grid qpos position chart reader chargeFit)
  exact (congrArg contract same).mp (cal.frozenIssuedFinishAddresses oper.grid qpos position chart reader chargeFit oper.post)

open Lean Elab Term in
local elab "issuedReplayExterior% " observed:term:max : term => do
  let seen ← elabTerm observed none
  let claim ← OAI.Computability.BorderVNP.Diagonal.atHead (← Lean.Meta.inferType seen) ``PreparationFrame.OwnedRouteOn
  let inputs ← OAI.Computability.BorderVNP.Diagonal.argumentsOf claim
  let replay ← OAI.Computability.BorderVNP.Diagonal.applyNamed ``PreparationFrame.replay inputs
  return mkProj ``Sigma 0 replay

open Lean Meta Elab Term in
private meta def applyReturnedSite (method : Name) (sites exterior team : Syntax) : TermElabM Expr := do
  let chosen ← elabTerm sites none
  let some receipt ← whnfUntil (← inferType chosen) ``PreparationFrame.SelectedLookupSites
    | throwError "expected the physically selected lookup sites"
  let atExterior ← elabTerm exterior none
  let u ← elabTerm team none
  return mkAppN (mkConst method receipt.getAppFn.constLevels!) (receipt.getAppArgs ++ #[chosen,atExterior,u])

open Lean Elab Term in
local elab "emissionSite% " sites:term:max exterior:term:max team:term:max : term =>
  applyReturnedSite ``PreparationFrame.SelectedLookupSites.returnedSite sites exterior team

open Lean Meta Elab Term in
local elab "emissionReturn% " sites:term:max exterior:term:max team:term:max : term => do
  let stages ← applyReturnedSite ``PreparationFrame.SelectedLookupSites.returnedSiteStages sites exterior team
  let observed := mkProj ``And 0 stages
  let some reached ← whnfUntil (← inferType observed) ``Exists | throwError "expected a reached report site"
  return mkAppN (mkConst ``Exists.choose_spec reached.getAppFn.constLevels!) (reached.getAppArgs.push observed)

open Lean Meta Elab Term in
/-- Reuse the selected team's complete input vector on the planner's cable and cell rectangle. -/
local elab "plannerEmissionAt% " fragment:term:max : term => do
  let proof ← elabTerm fragment none
  let some calibrated ← whnfUntil proof ``SignedCalendarAt.frozenCandidateEmissionInputs |
    throwError "expected the calibrated inputs of this report site"
  return mkAppN (mkConst ``SignedCalendarAt.frozenPlannerReportGeometryInputs calibrated.getAppFn.constLevels!) calibrated.getAppArgs

def nativeEmissionEvidence {P : Prop} (report : P) : PSigma (fun p : Prop => p) := ⟨P,report⟩


open Lean Meta Elab Term
set_option maxRecDepth 24000
set_option maxHeartbeats 22000000

-- Substitute the leading bindings of the report without unfolding any
-- constant or normalizing the types of the proof's individual operands.
private meta partial def closeReportLets249a (e : Expr) (vs : Array Expr := #[]) : Expr :=
  match e.consumeMData with
  | .letE _ _ value rest _ =>
    closeReportLets249a rest (vs.push (value.instantiateRev vs))
  | .lam n dom rest bi =>
    let fn := (Lean.mkLambda n bi dom rest).instantiateRev vs
    Lean.mkLambda n bi fn.bindingDomain! (closeReportLets249a fn.bindingBody!)
  | body => body.instantiateRev vs

-- Elaborate the emission in the very context in which the route was
-- checked. Reuse those dependent types instead of rebuilding the header.
local elab "recordOriginalEmission " body:term : command => Lean.Elab.Command.liftTermElabM do
  let source ← mkConstWithLevelParams ``SignedCalendarAt.routeReadbackOnOriginalReports
  let value ← forallBoundedTelescope (← inferType source) (some 52) fun xs _ => do
    let packet ← elabTerm body none
    synthesizeSyntheticMVarsNoPostponing
    let raw := closeReportLets249a (← instantiateMVars packet)
    let .app ctor proof := raw.consumeMData | throwError "missing the report evidence"
    let result := mkApp ctor (closeReportLets249a proof)
    mkLambdaFVars xs (ShareCommon.shareCommon result)
  let name := `OAI.Computability.BorderVNP.Diagonal.emissionOnReports
  saveOriginalFamily name value
  exposeOriginalFamily name `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.fundedEmissionOnOriginalReports
    "The original report family supplies the registered report frame and its executed sparse emission on every original field and team. The bank and memory are the saved argument return, and all 37 control words are those of the native task."

recordOriginalEmission
  let checks := cal.routeInputsOnOriginalReports oper qpos position chart reader chargeFit values h reports
  let found := cal.reportedCandidateOnOriginalReports oper qpos position chart reader chargeFit values h reports
  let beforeCall := cal.beforeDispatchOnOriginalReports oper qpos position chart reader chargeFit values h reports
  let writers := nativeWritersForChecked% checks
  nativeEmissionEvidence <| fun f (u : Fin (b.physical.teamsPred (l+1)+1)) =>
    let report := found f
    let actual := report.1.choose_spec.choose_spec.some
    let seed := beforeCall f u
    let route := f.2.2.1.val
    let declared := SignedPrep.routeBroadcast (cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit).cube _ route
    let honest := cal.frozenRouteAllowedForOwner oper.grid qpos position chart reader chargeFit values f.2.1
    let checked := cal.routeReadbackOnOriginalReports oper qpos position chart reader chargeFit values h reports f.1 f.2.1 f.2.2.2.1
    let lookup := selectedSitesOnRoute% checked declared honest route
    let physical := writers f
    let anchor := issuedReplayExterior% (physical.1.1)
    let site := emissionSite% lookup anchor u
    let issued := emissionReturn% lookup anchor u
    let fragment := emissionOnOriginal% (cal.frozenCandidateEmissionInputs oper.grid qpos position chart reader chargeFit oper.routing),
      u, issued.2.2.2.1, site, issued.1
    let plannerFacts := plannerEmissionAt% fragment
    let bounds := originalPlannerAddresses cal oper qpos position chart reader chargeFit
    let head := cal.frozenSites_frame oper.grid qpos position chart reader chargeFit u
    issuedFragmentOnRecordedVisit% actual (report.2) u (fragment.1) (fragment.2.1)
      (plannerFacts.2.1) (plannerFacts.2.2) (seed.1) (seed.2) bounds head

end Diagonal

end BorderVNP
end Computability
end OAI
end
