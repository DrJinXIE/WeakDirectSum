module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Local amalgamation of OpenAI/math sources. Original notices follow.
public import OAI.Fused.W0203
public import OAI.Fused.W0153
public import OAI.Fused.W0210
public import OAI.Fused.W0205
public import OAI.Grouped.G051
public import OAI.Compact.P136
public import OAI.Grouped.G061
public import OAI.Fused.W0217
public import OAI.Grouped.G052
public import OAI.Fused.W0211
public import OAI.Fused.W0188
public import OAI.Fused.W0215
public import OAI.Fused.W0191
public import OAI.Fused.W0179
public import OAI.Fused.W0181
public import OAI.Grouped.G058

@[expose] public section

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarFundedWriterInputs
section
/-! # The named writer inputs of the funded signed seed plan -/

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

open Packing.RoutingOutputs Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical

open BorderVNP.Cube BorderVNP.Cube.Physical RoutingOutputs RoutingOutputs.NativeDemands

theorem castCableCapacity {D C ne ne' n d : ℕ} {P : Type} {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne)
    (same : ne=ne') (labels : Fin C → Label (n+1) d) {bound placed : ℕ}
    (room : bound=placed)
    (capacity : ∀ pair, load (cablePair (cableOrder N cell edge) (crossSrc N cell) (crossDst N cell) labels)
      (crossWidth N cell ∘ (cableOrder N cell edge).symm) pair ≤ bound) :
    let order := cableOrder N cell (edge.trans (finCongr same).toEmbedding)
    ∀ pair, load (cablePair order (crossSrc N cell) (crossDst N cell) labels)
      (crossWidth N cell ∘ order.symm) pair ≤ placed := by
  dsimp only
  rw [cableOrder_cast N cell edge same]
  exact fun pair => (capacity pair).trans_eq room


set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

open Lean Meta Elab Term Command

/-- Reuse the original history, network, core and packets from the capacity
statement. This keeps the large dependent types of the site data shared. -/
private meta def atFundedHistory (mode : Name) (body : Syntax) : TermElabM Expr := do
  let sites ← mkConstWithLevelParams ``SignedCalendarAt.frozenSites_pairCapacity
  forallBoundedTelescope (← inferType sites) (some 51) fun xs target => do
    let .letE _ nt nv t _ := target.consumeMData | throwError "expected original network"
    withLetDecl `network nt nv fun network => do
      let .letE _ ct cv t _ := (t.instantiate1 network).consumeMData | throwError "expected original core"
      withLetDecl `core ct cv fun core => do
        let .letE _ pt pv _ _ := (t.instantiate1 core).consumeMData | throwError "expected original packet"
        withLetDecl `bundle pt pv fun packet => do
          let finish (args : Array Expr) (available : Array Expr) := do
            let initialTerm ← elabTerm body none
            synthesizeSyntheticMVarsNoPostponing
            let result ← instantiateMVars initialTerm
            mkLambdaFVars (args ++ #[network,core,packet] ++ available) result

          if mode == `report || mode == `writer then
            let family := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenPacketImage) xs
            let shape := mkApp family (mkLambda `i .default (mkConst ``Nat) (mkNatLit 0))
            let some prepared ← whnfUntil shape ``SeedPlan.FrozenPreparedImage
              | throwError "expected the prepared image"
            let fields := prepared.getAppArgs
            let inputs := nv.getAppArgs
            unless fields.size == 83 && inputs.size == 40 do throwError "unexpected image coordinates"
            let leaf := inputs[37]!
            let directory := fields[66]!
            let count := inputs[15]!
            let tileCount := nt.getAppArgs[1]!.appArg!
            let image := mkAppN (← mkConstWithLevelParams ``SeedPlan.frozen_routing_image)
              (leaf.getAppArgs ++ #[xs.back!,directory,fields[67]!,count])
            let withValue := fun (n : Name) (val : Expr) (go : Expr → TermElabM Expr) => do
              withLetDecl n (← inferType val) val go
            withValue `leaf leaf fun f =>
              withValue `machine inputs[36]! fun m =>
                withValue `directory directory fun d =>
                  withValue `teamCount count fun r =>
                    withValue `tileCount tileCount fun s =>
                      withValue `orderAt fields[23]! fun o => withValue `cellWidth nt.appArg! fun cw => do
                        let params := #[f,m,d,r,s,o,cw]
                        if mode == `writer then
                          withValue `atImage image fun restore => do
                            forallBoundedTelescope (← inferType family) (some 1) fun ram _ =>
                              withLocalDeclD `packet (mkAppN family ram) fun proof =>
                                finish ((xs ++ ram).push proof) (params.push restore)
                        else finish xs params
          else finish xs #[]

private meta def saveFundedHistory (mode name : Name) (body : Syntax) (doc : String) : TermElabM Unit := do
  let value := ShareCommon.shareCommon (← levelMVarToParam (← atFundedHistory mode body))
  let levels ← getLevelNames
  unless levels.length == (if mode == `report then 1 else 0) do
    throwError "unexpected funded packet universes"
  let type := ShareCommon.shareCommon (← inferType value)
  if value.hasFVar || value.hasMVar || value.hasSorry then throwError "incomplete argument for {mode}"
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt ++ name
  if mode == `count || mode == `room then
    addDecl (.thmDecl {name, levelParams := [],type,value})
  else
    let height := getMaxHeight (← getEnv) value + 1
    let hints : ReducibilityHints := if mode == `label then .abbrev else .regular height
    addDecl (forceExpose := true) (.defnDecl {name,levelParams := levels.reverse,type,value,hints,safety := .safe})
  addDocStringCore name doc

local elab "fundedHistory " mode:ident name:ident doc:str site:term : command =>
  liftTermElabM do saveFundedHistory mode.getId name.getId site doc.getString

fundedHistory count frozenFundedCableCount "The terminal cable names index precisely the planner's padded array."
  show core.edgeRows=(cal.frozenPlannerTask grid qpos position chart reader chargeFit).cube.cables from
    congrArg (fun task : SignedTaskArena.Layout => task.cube.cables)
      (cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit)


fundedHistory writer frozenFundedWriterInputs "The topology, numerical field bound and routing image at the funded seed use its original core, host and live-port maps."
  let original := originalDescriptionRows machine leaf hist directory rfl orderAt
  let live := (Equiv.refl (FreeBlock teamCount tileCount)).toEmbedding
  let topology := (cal.frozenWriterTopology grid qpos position chart reader chargeFit values hist).down
  let same := cal.frozenFundedCableCount grid qpos position chart reader chargeFit values hist
  let restored := @atImage _ _ _ _ _ _ _ _ _ _ _ packet.1
  PLift.up (fundedWriterCableIndex (N:=network) (cell:=core.cell) (sites:=core.siteID) (edges:=core.edgeID)
    (ports:=core.portID) (old:=core.siteID ∘ original) (live:=core.portID ∘ live ∘ finProdFinEquiv.symm)
    same topology.1 (fun _ => rfl) topology.2 restored)


fundedHistory report fundedReportOnOriginalRows "Return the report at the original demand rows with the planner cable count."
  let planner := cal.frozenPlannerTask grid qpos position chart reader chargeFit
  let original := originalDescriptionRows machine leaf hist directory rfl orderAt
  let live := (Equiv.refl (FreeBlock teamCount tileCount)).toEmbedding
  let count := cal.frozenFundedCableCount grid qpos position chart reader chargeFit values hist
  @RoutingISA.FragmentRows.EmittedReport.atOriginalDemandRows planner D core.edgeRows planner.cube.cables
    ((teamCount+1)*tileCount) (FreeBlock teamCount tileCount) (inferInstanceAs (Fintype (Fin (teamCount+1) × Fin tileCount))) cellWidth
    network core.cell core.edgeID count core.portID directory original live planner.p.privateGap


fundedHistory label frozenFundedPacketLabel "The cell labels in the packet selected by this very history."
  bundle.label

fundedHistory room frozenFundedPairCapacity "At every ordered pair of original packet labels, the addressed cables fit the planner's block capacity."
  let layout := cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit
  let room := congrArg (fun t : SignedTaskArena.Layout => t.cube.header.blocks*(t.cube.h*t.cube.b)) layout
  castCableCapacity network core.cell core.edgeID
    (cal.frozenFundedCableCount grid qpos position chart reader chargeFit values hist)
    (cal.frozenFundedPacketLabel grid qpos position chart reader chargeFit values hist)
    room (cal.frozenSites_pairCapacity grid qpos position chart reader chargeFit values hist)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarFundedReportAddresses
section
/-! # Equal planner addresses for the funded source report -/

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
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit


local notation3 (prettyPrint := false) "planner" => cal.frozenPlannerTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "cells₁" =>
  CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local notation3 (prettyPrint := false) "cables₁" =>
  (boundaryShape S (d₁+1) T₁).edges+4*(R₁+1)*tiles
local notation3 (prettyPrint := false) "live₁" => (R₁+1)*tiles



open RoutingISA.Evaluator.ScheduleClock TeamContraction.JointHeader
set_option maxRecDepth 16000
set_option maxHeartbeats 10500000
set_option cleanup.letToHave false


/-- Re-index the funded report once, from the planner's native cell and
cable counts to the equal literal dimensions of the issued field. The
physical prefix and the chosen source report retain the original directory. -/
noncomputable def SignedCalendarAt.atFundedReportAddresses {reportDirectory : Packing.Directory.Layout} :=
  let coordinates (dims : ℕ × ℕ) :=
    let table := RoutingOutputs.bases origin₁ dims.2 dims.1 (directory₁).entries
    (table.ends,RoutingOutputs.controlsBase origin₁ dims.2 dims.1 (directory₁).entries live₁,table.livePairs)
  let planned := cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit
  let native := ((planner).cube.cells,(planner).cube.cables)
  let literal := (cells₁,cables₁)
  have counts : native=literal :=
    congrArg (fun a : SignedTaskArena.Layout => (a.cube.cells,a.cube.cables)) planned.symm
  @FragmentRows.EmittedReport.atReportAddresses planner reportDirectory (coordinates native) (coordinates literal)
    live₁ (congrArg coordinates counts)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalRosterAddresses
section
/-! # The original planner addresses of the supported funded roster -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM

/-- The same placed cells and sparse builder input at three specified
physical addresses: the row ends, control table, and live pairs. -/
abbrev RosterAtReportAddresses {w : ℕ} (a : SignedTaskArena.Layout) (team frame ports : ℕ)
    (pub : Arg → Word w) (mem : Memory w) (raw : ℕ → ℕ) (addr : ℕ × ℕ × ℕ) : Prop :=
  ∃ (Orig : Type) (placed : ℕ → CellPacket.Placed Orig) (geometry : ℕ → ℕ)
    (extras : ℕ → List CellSparse.Record) (input : SparseCallInput pub mem),
    ProducedRoster a (a.controlRows team frame addr.1 addr.2.1 addr.2.2 ports) raw placed geometry extras input

end RoutingISA.Evaluator.ScheduleClock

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
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit


local notation3 (prettyPrint := false) "planner" => cal.frozenPlannerTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "cells₁" =>
  CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local notation3 (prettyPrint := false) "cables₁" =>
  (boundaryShape S (d₁+1) T₁).edges+4*(R₁+1)*tiles
local notation3 (prettyPrint := false) "live₁" => (R₁+1)*tiles



open RoutingISA.Evaluator.ScheduleClock TeamContraction.JointHeader
set_option maxRecDepth 16000
set_option maxHeartbeats 10500000
set_option cleanup.letToHave false


/-- Read the original returned roster with the planner's row ends, control
address and live-pairs address. The literal geometry has equal coordinates. -/
theorem SignedCalendarAt.fundedRosterAtPlanner {w : ℕ} {pub : Arg → Word w} {mem : Memory w}
    {team frame : ℕ} {raw : ℕ → ℕ} :
    let coordinates (dims : ℕ × ℕ) :=
      let table := RoutingOutputs.bases origin₁ dims.2 dims.1 (directory₁).entries
      (table.ends,RoutingOutputs.controlsBase origin₁ dims.2 dims.1 (directory₁).entries live₁,table.livePairs)
    let native := ((planner).cube.cells,(planner).cube.cables)
    let literal := (cells₁,cables₁)
    ScheduleClock.RosterAtReportAddresses planner team frame live₁ pub mem raw (coordinates literal) →
      ScheduleClock.RosterAtReportAddresses planner team frame live₁ pub mem raw (coordinates native) := by
  intro coordinates native literal found
  have planned := cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit
  have counts : native=literal :=
    congrArg (fun a : SignedTaskArena.Layout => (a.cube.cells,a.cube.cables)) planned.symm
  exact (congrArg (fun dims => ScheduleClock.RosterAtReportAddresses planner team frame live₁ pub mem raw
    (coordinates dims)) counts).mpr found

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarIssuedReportRoster
section
/-! # The supported call roster of an issued report

The source and the supported inverse see the same sparse call. The report retains
its emission, chosen patch, indexed rows, native launch and the equality at its
output memory. We use this data to transport the roster to the planner's addresses
on the same history, report tape, subtotal and team.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta RoutingISA.FragmentRows RoutingISA.Evaluator.ScheduleClock

abbrev Recorded := List (Name × Expr)

/-- Recover the arguments of the given kernel application by binder name. -/
private meta def argumentsAt (type : Expr) (head : Name) : MetaM Recorded := do
  let some applied ← whnfUntil type head | throwError "expected {head} in the issued report"
  let mut signature := (← getConstInfo head).type
  let mut fields := []
  for arg in applied.getAppArgs do
    let .forallE name _ rest _ := signature | throwError "unexpected argument to {head}"
    fields := (name,arg) :: fields
    signature := rest
  return fields

private meta def retained (fields : Recorded) (names : Array Name) : MetaM (Array Expr) :=
  names.mapM fun name => do
    let some x := fields.lookup name | throwError "missing issued operand {name}"
    return x

/-- Read the exact bank, report memory, team and frame from a supported
roster. Its five existential witnesses are the placed site type, placements,
geometry, extra rows and sparse input. These six parameters precede them. -/
private meta def receiptParameters : Nat → Expr → MetaM (Array Expr)
  | 0, goal => do
    let roster ← argumentsAt goal ``ProducedRoster
    let some layout := roster.lookup `l | throwError "missing supported control rows"
    let controls ← argumentsAt layout ``RoutingISA.SignedTaskArena.Layout.controlRows
    return (← retained roster #[`w,`pub,`m]) ++ (← retained controls #[`team,`frame]) ++
      (← retained roster #[`raw])
  | n+1, goal => do
    let some found ← whnfUntil goal ``Exists | throwError "missing supported roster witness"
    lambdaBoundedTelescope found.getAppArgs[1]! 1 fun _ body => receiptParameters n body

/-- Apply the supported observer to the actual saved launch. Its input type
records the emission, patch, report row and all their original coordinates. -/
private meta def rosterOfReport (observer transport issued : Expr) : MetaM Expr := do
  let fields := getStructureFields (← getEnv) ``EmittedReport
  let some launchIx := fields.findIdx? (· == `launch) | throwError "missing issued sparse launch"
  let some outputIx := fields.findIdx? (· == `output_eq) | throwError "missing output memory equality"
  let launch := mkProj ``EmittedReport launchIx issued
  let native ← argumentsAt (← inferType launch) ``SparseEmission.NativeInputAt
  let operands ← retained native #[`a,`f,`orig,`fit,`cells,`e,`team,`offsets,`ctl,`live,`ports,
    `data,`Site,`patch,`row,`description]
  let observed := mkAppN observer (operands ++ #[launch,mkProj ``EmittedReport outputIx issued])
  let parameters ← receiptParameters 5 (← inferType observed)
  return mkAppN transport (parameters.push observed)

/-- Quantify over the directory and labels of the emitted report on this very
prefix. The observer fixes its arena, boots, team, prefix and physical addresses. -/
private meta def onIssuedReport (observer transport model : Expr) : MetaM Expr := do
  let launch ← argumentsAt model ``SparseEmission.NativeInputAt
  let boot ← retained launch #[`teams,`n,`w,`a,`U,`agent,`p]
  let pointers ← retained launch #[`offsets,`ctl,`live,`ports]
  let report := mkAppN (← mkConstWithLevelParams ``EmittedReport) boot
  forallBoundedTelescope (← inferType report) (some 1) fun directory _ => do
    let addressed := mkAppN report (directory ++ pointers)
    forallTelescope (← inferType addressed) fun labels _ => do
      withLocalDeclD `issued (mkAppN addressed labels) fun saved => do
        mkLambdaFVars (directory ++ labels ++ #[saved]) (← rosterOfReport observer transport saved)

private meta def originalGeometry (transport : Expr) : MetaM (Expr × Expr × Expr) := do
  forallBoundedTelescope (← inferType transport) (some 6) fun _ implication => do
    let .forallE _ source _ _ ← whnf implication | throwError "expected the planner address implication"
    let fields ← argumentsAt source ``RosterAtReportAddresses
    let values ← retained fields #[`a,`ports,`addr]
    return (values[0]!,values[1]!,values[2]!)

/-- Specialize the supported observer to the original emitter geometry. The
temporary emission and launch arguments expose the original return type.
The resulting proof takes its witnesses from the issued report itself. -/
private meta def issuedRosterProof : MetaM Expr := do
  let route ← mkConstWithLevelParams ``SignedCalendarAt.frozenRoutedInputs
  forallTelescope (← inferType route) fun operands _ => do
    let calibrated := operands.extract 0 (operands.size-3)
    let some values ← calibrated.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `values)
      | throwError "missing original calendar values"
    let observer := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenRosterOnRoute) calibrated
    let transport := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.fundedRosterAtPlanner)
      (calibrated.extract 0 values)
    let (arena,ports,addr) ← originalGeometry transport
    let tail := mkProj ``Prod 1 addr
    let pointers := #[mkProj ``Prod 0 addr,mkProj ``Prod 0 tail,mkProj ``Prod 1 tail,ports]
    forallBoundedTelescope (← inferType observer) (some 3) fun selected _ => do
      let supported := mkAppN observer selected
      let atArena := mkApp supported arena
      let team ← mkAppM ``Fin.val #[selected[2]!]
      forallBoundedTelescope (← inferType atArena) (some 5) fun emission _ => do
        let returned := mkAppN atArena ((emission.push team) ++ pointers)
        forallTelescope (← inferType returned) fun fields _ => do
          let model ← inferType fields[fields.size-2]!
          mkLambdaFVars (calibrated ++ selected) (← onIssuedReport supported transport model)

local elab "issuedReportRosterStatement%" : term => do inferType (← issuedRosterProof)

/-- The supported roster on the planner's literal return for each emitted
report on an original calendar field. -/
abbrev SignedCalendarAt.IssuedReportRoster : Prop := issuedReportRosterStatement%

/-- A physical report on the selected pin, history, report tape and team
supplies the planner's placed cells, geometry, extra rows and sparse argument input. -/
theorem SignedCalendarAt.rosterOnIssuedReport : SignedCalendarAt.IssuedReportRoster := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← issuedRosterProof)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarRegisteredSourceRunner

section
namespace OAI.Computability.BorderVNP.Diagonal
open Lean Meta Elab Term Command
open TeamContraction TeamContraction.ProcessorSlots PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

private meta def saveRegisteredValue (name : Name) (v : Expr) (doc : String) : TermElabM Unit := do
  let value := ShareCommon.shareCommon v
  let type := ShareCommon.shareCommon (← inferType value)
  if value.hasFVar || value.hasMVar || value.hasSorry then throwError "incomplete registration"
  addDecl (forceExpose := true) (.defnDecl {name,levelParams := [],type,value,hints := .regular (getMaxHeight (← getEnv) value + 1),safety := .safe})
  addDocStringCore name doc

private meta def registrationFields (c : Expr) : MetaM (Array (Name × Expr)) := do
  let some head := c.getAppFn.constName? | throwError "expected an admitted routing description"
  let mut current := (← getConstInfo head).type
  let mut fields := #[]
  for arg in c.getAppArgs do
    if !current.isForall then break
    fields := fields.push (current.bindingName!,arg)
    current := current.bindingBody!
  return fields

private meta def fieldArg (args : Array (Name × Expr)) (key : Name) : MetaM Expr := do
  let some x := args.toList.lookup key | throwError "expected route operand {key}"
  return x

private meta def registrationArg (app : Expr) (key : Name) : MetaM Expr := do
  fieldArg (← registrationFields app) key


/-- Recover the original routing arguments once. The frame equality gives
the startup arena and the decoder consumes the very same physical pin. -/
private meta def registeredRunner : TermElabM Expr := do
  let route ← mkConstWithLevelParams ``SignedCalendarAt.frozenRoutedInputs
  forallBoundedTelescope (← inferType route) (some 56) fun xs _ => do
    let original := xs.extract 0 53
    let cal := xs.extract 0 49
    let raw := xs.extract 53 56
    let some routing ← whnfUntil (mkAppN route xs) ``signedAdmittedRouting
      | throwError "expected the admitted routing"
    let a := routing.getAppArgs
    unless a.size == 85 do throwError "unexpected route arguments"
    let hist := raw[1]!
    let header := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenDecoderHeaderWidth) cal
    let alignment := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSites_frames) cal
    let frameFn := (← inferType alignment).appArg!
    let .lam _ team frame _ := frameFn.consumeMData | throwError "expected the selected frame"
    let frame := frame.consumeMData
    let startup := mkLambda `u .default team frame.appArg!
    let .lam _ _ origin _ := a[60]!.consumeMData | throwError "expected the original output address"
    let head := a.extract 0 59 ++ #[frame,origin,a[59]!,a[61]!,a[61]!] ++
      a.extract 64 73 ++ #[header,a[73]!,a[75]!,a[76]!]
    let lam := mkLambdaFVars raw
    let allowed ← lam (mkAppN (← mkConstWithLevelParams ``signedBroadcastAllowed)
      (a.extract 0 4 ++ a.extract 5 40 ++ #[a[41]!,a[42]!,a[45]!,hist] ++ a.extract 46 59))
    let honest ← lam (mkAppN (← mkConstWithLevelParams ``signedBroadcastAllowed_honest)
      ((a.extract 0 46).push hist ++ a.extract 46 59 ++ #[a[80]!]))
    let decoder := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuedHistoryDecoder)
      ((xs.extract 0 50).push a[67]!)
    let sites := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSites) cal
    let limit ← mkAppM ``Fin.val #[← mkAppM ``SiteData.limit #[sites]]
    let burst ← mkAppM ``Fin.val #[← mkAppM ``SiteData.burst #[sites]]
    let room := mkApp (mkConst ``Nat.le_refl) burst
    let stem := mkAppN (← mkConstWithLevelParams ``signedRegisteredOriginalPrefixRunsAtFrames)
      (head ++ #[allowed,← lam a[81]!,← lam a[82]!,← lam a[83]!,← lam a[84]!,honest,decoder,limit,burst,room])

    let operands := a[4]!.getAppArgs
    let numbering := a[44]!.getAppArgs[3]!.appArg!
    unless numbering.isAppOf ``Fintype.equivFin && operands.size == 2 do
      throwError "expected the installed sum numbering"
    let gid ← withLocalDeclD `e operands[1]! fun e => do
      let key := mkAppN (mkConst ``Sum.inr [.zero,.zero]) (operands.push e)
      mkLambdaFVars #[e] (← mkAppM ``Equiv.toFun #[numbering,key])
    let data := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenOriginalHeader) (xs.extract 0 50)
    forallBoundedTelescope (← inferType stem) (some 1) fun next _ => do
      forallBoundedTelescope (← inferType data) (some 2) fun items _ => do
        let info := mkAppN data items
        let dims := (← inferType info).getAppArgs
        unless dims.size == 7 do throwError "expected the physical header dimensions"
        let tail := #[gid,dims[0]!,dims[2]!,dims[3]!,info,startup,alignment,raw[0]!,items[0]!,items[1]!]
        let binding ← mkLambdaFVars ((original.extract 50 53 ++ next).push raw[0]! ++ items)
          (mkAppN stem (next ++ tail))
        mkLambdaFVars (original.extract 0 50) (mkLambda `j .default binding.bindingDomain! binding.bindingBody!)

run_cmd liftTermElabM do
  saveRegisteredValue `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenSourceRegistrationRunner
    (← registeredRunner) "Decode the retained registration at the original report and physical team."
/-- The actual native continuation comes from the selected physical pin. -/
private meta def nativeAtPin (xs : Array Expr) : MetaM Expr := do
  let route := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenRoutedInputs) xs
  forallBoundedTelescope (← inferType route) (some 3) fun tail _ => do
    let some routed ← whnfUntil (mkAppN route tail) ``signedAdmittedRouting
      | throwError "expected the admitted routing"
    let pin ← registrationArg routed `readerPin
    return mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenNativeNext) ((xs.extract 0 49).push pin)

private meta def registeredNative : MetaM Expr := do
  let runner ← mkConstWithLevelParams ``SignedCalendarAt.frozenSourceRegistrationRunner
  forallBoundedTelescope (← inferType runner) (some 53) fun xs _ => do
    let selected ← nativeAtPin xs
    forallBoundedTelescope (← inferType selected) (some 2) fun _ ty => do
      let some native ← whnfUntil ty ``BootedPinStart.NativeNext
        | throwError "expected the native continuation"
      withLocalDeclD `next native fun next =>
        mkLambdaFVars (xs.push next) (mkAppN runner (xs.push next))

run_cmd liftTermElabM do
  saveRegisteredValue `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenRegistrationAtNativeNext
    (← registeredNative) "Run the original-registration decoder on the selected native continuation."

/-- The real native selector supplies the same equality of supported calls
for all three physical arguments of the registration rule. -/
private meta def measuredRuleAgreement : MetaM Expr := do
  let register ← mkConstWithLevelParams ``SignedCalendarAt.frozenRegistrationAtNativeNext
  forallBoundedTelescope (← inferType register) (some 53) fun xs _ => do
    let outer := xs.extract 0 52
    let route := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenRoutedInputs) xs
    let check := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.FrozenRouteChecks) outer
    let ty ← forallBoundedTelescope (← inferType route) (some 3) fun args _ =>
      mkForallFVars args (mkAppN check args)
    let selected ← nativeAtPin xs
    let rule := mkAppN register xs
    let agreement ← forallBoundedTelescope (← inferType selected) (some 2) fun test _ => do
      let next := mkAppN selected test
      let some call ← whnfUntil next ``BootedPinStart.nativeNext | throwError "expected a native selector"
      let proof := mkAppN (← mkConstWithLevelParams ``BootedPinStart.nativeNext_eq) call.getAppArgs
      let statement ← whnf (← inferType proof)
      unless statement.isAppOfArity ``Eq 3 do throwError "expected the native call equality"
      let arguments := statement.getAppArgs
      let u ← getLevel arguments[0]!
      forallBoundedTelescope (← inferType (mkApp rule next)) (some 3) fun trial _ => do
        let fam ← withLocalDeclD `n arguments[0]! fun n =>
          mkLambdaFVars #[n] (mkProj ``BootedPinStart.OriginalReportRule 1 (mkAppN rule (#[n] ++ trial)))
        let congr := mkAppN (mkConst ``congrArg [u,.succ .zero])
          #[arguments[0]!,mkSort .zero,next,arguments[2]!,fam,proof]
        mkLambdaFVars (test ++ trial) congr
    let prop := mkSort .zero
    let body := mkApp4 (mkConst ``PSigma.mk [.succ .zero,.zero])
      prop (mkLambda `P .default prop (mkBVar 0)) (← inferType agreement) agreement
    let valid ← mkLambdaFVars #[xs.back!] body
    mkLambdaFVars outer (valid.updateLambda! .default ty valid.bindingBody!)

run_cmd liftTermElabM do
  saveRegisteredValue `OAI.Computability.BorderVNP.Diagonal.measuredRegisteredAgreement
    (← measuredRuleAgreement) "Agreement for the measured continuation and its selected calls."

run_cmd liftTermElabM do
  let packet ← mkConstWithLevelParams ``measuredRegisteredAgreement
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenRegisteredRunsAtMeasuredSelection
  forallBoundedTelescope (← inferType packet) (some 53) fun xs _ => do
    let p := mkAppN packet xs
    let value ← mkLambdaFVars xs (mkProj ``PSigma 1 p)
    let type ← mkForallFVars xs (mkProj ``PSigma 0 p)
    addDecl (.thmDecl {name, levelParams := [],type,value})
    addDocStringCore name "Registration agrees on the measured continuation and its selected sparse calls."


end OAI.Computability.BorderVNP.Diagonal
end
