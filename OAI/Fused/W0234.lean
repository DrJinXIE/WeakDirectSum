module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Local amalgamation of OpenAI/math sources. Original notices follow.
public import OAI.Fused.W0206
public import OAI.Fused.W0218
public import OAI.Fused.W0219
public import OAI.Fused.W0224
public import OAI.Fused.W0216
public import OAI.Fused.W0210
public import OAI.Fused.W0205
public import OAI.Fused.W0191
public import OAI.Fused.W0203
public import OAI.Fused.W0209
public import OAI.Fused.W0170
public import OAI.Grouped.G066
public import OAI.Compact.P136
public import OAI.Fused.W0199
public import OAI.Fused.W0221
public import OAI.Fused.W0222
public import OAI.Fused.W0223
public import OAI.Fused.W0225
public import OAI.Grouped.G058
public import OAI.Grouped.G068
public import OAI.Fused.W0181
public import OAI.Fused.W0212
public import OAI.Fused.W0226

@[expose] public section

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOpeningBeforeSelection
section
/-! # The signed planner operands on the original returned startup memory -/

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
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "n₁" => l+1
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
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description


open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter

attribute [local instance] portFintype
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "wr₁" => cal.seed.choose_spec.choose
local notation3 (prettyPrint := false) "inputs₁" => grid.packet_inputs φ q adv c charge factor coeff cal.output
  (tape₁) (grid.template_directory (pins₁) (geo₁)).1 grid.link_eq.symm (order₁) position description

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
local notation3 (prettyPrint := false) "task₁" => b.frozenSignedTask cube (l+1) l (size₁) header (initial₁)
  (dir₁) cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories


local notation3 (prettyPrint := false) "physical₁" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local notation3 (prettyPrint := false) "wired₁" => wiringWith (prog₁) (program₁) physical₁ (pins₁) (ℓ₁) (l+1) ec₁ (geo₁).fits
local notation3 (prettyPrint := false) "emission₁" late => SeedPlan.locatedFrozenEmission (tape₁) (order₁) position
  cal.frozenWitness cube b (initial₁) l (size₁) coeff grid.count grid.block_pos (grid.block_le.trans_eq grid.link_eq)
  grid.sites_pos inputs₁ late
local notation3 (prettyPrint := false) "names₁" => (cal.frozenWitness).routedFine position
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false
local notation3 (prettyPrint := false) "base₁" => (plan₁).frozenStart (tape₁) (order₁) position Unit
local notation3 (prettyPrint := false) "widths₁" => fun i => Fintype.card (Machine.Guess S (d₁+1)
  (fun _ _ => 60*logWidth (r₁) (l+1)) i)
local notation3 (prettyPrint := false) "slots₁" => fun i => Fintype.equivFin (Machine.Guess S (d₁+1)
  (fun _ _ => 60*logWidth (r₁) (l+1)) i)
local notation3 (prettyPrint := false) "head₁" => WorkWords.grouped (CoverScale.sites (Cube D) (d₁+1))
  (copies₁*GridHosts.inputBlockWidth (r₁) (l+1) axes d₁)
local notation3 (prettyPrint := false) "key₁" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d₁))
local notation3 (prettyPrint := false) "fmt₁" => Boundary.seedFormat (tape₁) (order₁) position copies₁
local notation3 (prettyPrint := false) "steps₁" => (plan₁).compiled.tapeSteps (fmt₁) (head₁) (key₁) wr₁ hm
local notation3 (prettyPrint := false) "hist₁" => compile steps₁ T₁ le_rfl (repeatLeaf (fan S) base₁ T₁)
local notation3 (prettyPrint := false) "cells₁" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local notation3 (prettyPrint := false) "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
local notation3 (prettyPrint := false) "readOrder" => broadcastOrder (fan S) widths₁ slots₁ T₁
local notation3 (prettyPrint := false) "seed₁" v => (plan₁).frozenLeaf (tape₁) (order₁) position cal.frozenWitness tag₁
  sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "geoSeed" => ((plan₁).execute (tape₁) (order₁) position Unit).choose
local notation3 (prettyPrint := false) "code₁" v => (plan₁).compiled.machine.nativeCode (seed₁ v) geoSeed x₁ rfl widths₁ slots₁ fit₁

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "route₁" => routingExtension (signedBudgetWords w₁ outside₁)
  directory₁ origin₁ (selectedTask).cube.cables (selectedTask).cube.cells
local notation3 (prettyPrint := false) "placed₁" u => reader.frozenTaskPlacement selectedTask initial₁ u route₁
local notation3 (prettyPrint := false) "pin₁" u => CubeHeaderInstall.pinFields (placed₁ u).extension
  (Allocation.stop fresh₁ cap₁ (table₁).size (located₁).outputs w₁ w₁) (selectedTask).cube.header.d
  ((selectedTask).cube.n+1) ((selectedTask).cube.h*(selectedTask).cube.b) (selectedTask).cube.header.blocks cap₁
  (BorderVNP.Cube.Physical.declarationCap (selectedTask).cube.n (selectedTask).cube.header.d
    (selectedTask).cube.header.blocks (selectedTask).cube.b (selectedTask).cube.h (selectedTask).cube.s)
local notation3 (prettyPrint := false) "stripe₁" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount cap₁ (table₁).size (located₁).outputs w₁*w₁) r₁
local notation3 (prettyPrint := false) "fields₁" u => Allocation.fields (pin₁ u) fresh₁ cap₁ (table₁).size
  (located₁).outputs w₁ ((initial₁).literal/4) stripe₁
local notation3 (prettyPrint := false) "packet₁" u => reader.packetAt (ReaderPlacement.inArena initial₁
  (placed₁ u).valuation (placed₁ u).entry (placed₁ u).totals (fields₁ u))


open CellMacro.Generator RoutingISA.CompactMachine


local notation3 (prettyPrint := false) "registers₁" => (physical₁).registers
local notation3 (prettyPrint := false) "mac₁" => TeamSiteEvents.macros (w:=w₁) (siteLibrary SparseExterior.driver) (nativeClock (l+1))
local notation3 (prettyPrint := false) "blank₁" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0)
  (fun _ _ => false) (fun _ _ _ => false)
local notation3 (prettyPrint := false) "board₁" => Fintype.card (Board.Physical (pairedTableParameters (l+1) (size₁))
  (budget₁+6) w₁ (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
local notation3 (prettyPrint := false) "guessBoard" => Fintype.card (Guess (Fin (pairedTableParameters (l+1) (size₁)))
  reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
local notation3 (prettyPrint := false) "ordinary₁" => SignedTaskArena.withOrdinary blank₁ (fun _ => selectedTask) initial₁
  (fun _ => origin₁) (fun _ => 0) (fun _ => board₁) (fun _ => guessBoard) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "loc₁" => fun j : Fin (R₁+1) => ReaderPlacement.inArena initial₁
  (placed₁ j).valuation (placed₁ j).entry (placed₁ j).totals (fields₁ j)
local notation3 (prettyPrint := false) "ad₁" => adviceOffsetWith (prog₁) r₁ 32 64 w₁ (l+1)
local notation3 (prettyPrint := false) "headers₁" => JointHeader.PositiveFields cap₁ (selectedTask).cube.n
  (selectedTask).cube.header.d (selectedTask).cube.header.cap (R₁+1) (selectedTask).dim (b.physical.tally (l+1))
open Packing.CellAddresses Packing.RoutingOutputs Packing.CellAddressPhysical
open ExternalSew.RowTrace ExternalSew.FieldExport GridHosts Packing.DeckGrid
open CellEntries JointHeader Routing

local notation3 (prettyPrint := false) "address₁" => fun u : Fin (R₁+1) => (initial₁).unitAddresses ad₁ (packet₁ u)
local notation3 (prettyPrint := false) "frame₁" u => (wired₁).transferFrame u (layout₁).header (initial₁).broadcastBase
local notation3 (prettyPrint := false) "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "free₁" => (physical₁).enrichedFree prog₁ program₁ (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "netAt[" v "," h "]" =>
  EnrichedTape.network (pins:=pins₁) prog₁ (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (seed₁ v) rfl h
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁ v) (plan₁).compiled.machine.epoch T₁).term h).val
local notation3 (prettyPrint := false) "cellsAt[" v "," h "]" => fun site : (netAt[v,h]).Site =>
  owners₁ (reduceMove (EnrichedOuter.depth S (d₁+1) T₁) ((stageAt[v,h]).route.origin site))
local notation3 (prettyPrint := false) "params₁" => (⟨R₁,r₁,(wired₁).program.length+(cutWidth (l+1)+extra₁),ℓ₁,
  GridHosts.inputBlockWidth r₁ (l+1) axes d₁,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "valid₁" => (⟨grid.block_pos,grid.block_le.trans_eq grid.link_eq,
  gridRoom wired₁ Fintype.card_pos⟩ : (params₁).Valid)
local notation3 (prettyPrint := false) "edgesAt[" v "," h "]" => mergedEdges params₁ valid₁ ((stageAt[v,h]).rows.edge)
local notation3 (prettyPrint := false) "portsAt" => (finProdFinEquiv : FreeBlock R₁ tiles ≃ Fin ((R₁+1)*tiles)).toEmbedding
local notation3 (prettyPrint := false) "hostsAt[" v "," h "]" => originalDescriptionRows (plan₁).compiled.machine (seed₁ v) h dir₁ rfl order₁
local notation3 (prettyPrint := false) "livePorts" => (Equiv.refl (FreeBlock R₁ tiles)).toEmbedding
local notation3 (prettyPrint := false) "lib₁" => install SparseExterior.driver (l+1) mac₁
local notation3 (prettyPrint := false) "nativeTime" u => jointBudget (packet₁ u).bits.length w₁+(frame₁ u).readTicks+2+
  ((pinSetup.slots+17*((initial₁).operands u ad₁ (packet₁ u)).layout.count+1)+GeometryAdviceRate.ticks
  ceiling₁ cap₁ (located₁).outputs w₁ w₁)
local notation3 (prettyPrint := false) "concreteTask" => (selectedTask).withNetwork
  (Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1)))
  ((boundaryShape S (d₁+1) T₁).edges+4*(R₁+1)*tiles)

set_option maxHeartbeats 13000000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5500000 in
/-- A single physical startup trace and its published geometry and original
output words authenticate every local operand of the native opener. -/
theorem SignedCalendarAt.frozenOpeningStartOfEvidence
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1))
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (h : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    (u : Fin (R₁+1)) {k : ℕ} {pf : Pins.ProcessorFields ((initial₁).operands u ad₁ (packet₁ u)).layout}
    {bf : BroadcastFrame} {advice : AdviceLayout} {lib : TeamOpcode.Macros w₁ 8} {copy : List Bool}
    {init after postPin : Memory w₁} {bank placedPin regs : Bank w₁} {digits : Fin k → Bool} {used elapsed : ℕ}
    (resident : BootResidence (F:=pf) initial₁ u ad₁ (packet₁ u) bf advice ((physical₁).publicWords u)
      lib copy init bank digits after)
    (published : PublishedPin concreteTask dir₁ (netAt[values,h]) (cellsAt[values,h]) (edgesAt[values,h]) portsAt
      (hostsAt[values,h]) livePorts initial₁ u ad₁ (packet₁ u) origin₁ (selectedTask).p.privateGap bf copy pf
      ((physical₁).publicWords u) lib digits placedPin postPin regs after used elapsed)
    (image : cal.frozenPacketImage grid qpos position chart reader chargeFit values h (readings after))
    (written : ∀ j : Fin (located₁).outputs, readings after (origin₁+j.val)=nativeTableWords table₁ ((code₁ values) h).val j) :
    let t := cal.frozenPlannerTask grid qpos position chart reader chargeFit
    let base := ((physical₁).publicWords u 0).val
    let ctl := controlsBase origin₁ t.cube.cables t.cube.cells (dir₁).entries ((dir₁).teams*(dir₁).sites)
    Header base origin₁ t.cube.cables t.cube.cells (dir₁).entries (readings after) ∧
    (privateLayout base origin₁ t.cube.cables t.cube.cells (dir₁).entries (dir₁).description t.p.privateGap).Fits w₁
      (readings after) ∧ (∀ j : Fin 37,readings after (ctl+j.val)=t.controls j.val) ∧
    cal.frozenSortedBundleWords grid qpos position chart reader chargeFit values h (readings after) := by
  intro t base ctl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,fits,_⟩ := published
  have head := cal.frozenArgumentHeader grid qpos position chart reader chargeFit routing u _ _ _ _ _ _ _ _ _ resident
  have native := cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit
  have early := cal.frozenEarlyTask grid qpos position chart reader chargeFit
  have same := native.symm.trans early
  have fp := cal.frozenSites_frame grid qpos position chart reader chargeFit u
  have dirs : directory₁=dir₁ := (cal.frozenSourceRoom grid qpos position chart reader chargeFit).1
  refine ⟨?_,?_,?_,?_⟩
  · dsimp only [t,base]
    rw [same]
    simpa only [dirs] using head
  · dsimp only [t,base]
    rw [←native,fp]
    exact fits
  · intro j
    dsimp only [ctl,t]
    rw [←native,(located₁).reserved_size]
    exact (image.2.1 j).trans (congrArg (fun t : SignedTaskArena.Layout => t.controls j.val) early).symm
  · apply cal.frozenSortedBundleWords_of_output grid qpos position chart reader chargeFit values h
    intro j
    simpa only [←dirs] using written j

set_option maxHeartbeats 4500000 in
/-- The opening and later argument readers use the same unmodified startup
registers and report-arena bounds on this actual planner. -/
theorem SignedCalendarAt.frozenOpeningWordsOfResidence
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1)) (u : Fin (R₁+1)) {k : ℕ}
    {pf : Pins.ProcessorFields ((initial₁).operands u ad₁ (packet₁ u)).layout}
    {bf : BroadcastFrame} {advice : AdviceLayout} {lib : TeamOpcode.Macros w₁ 8} {copy : List Bool}
    {init after : Memory w₁} {bank : Bank w₁} {digits : Fin k → Bool}
    (resident : BootResidence (F:=pf) initial₁ u ad₁ (packet₁ u) bf advice ((physical₁).publicWords u)
      lib copy init bank digits after) :
    let t := cal.frozenPlannerTask grid qpos position chart reader chargeFit
    let base := ((physical₁).publicWords u 0).val
    let ptr := bases origin₁ t.cube.cables t.cube.cells (dir₁).entries
    let ctl := controlsBase origin₁ t.cube.cables t.cube.cells (dir₁).entries ((dir₁).teams*(dir₁).sites)
    t.OpenFields u.val base ptr.ends ctl ptr.livePairs ((dir₁).teams*(dir₁).sites) (dir₁).entries (readings after) ∧
    readings after (base+30)=w₁ ∧ readings after (base+14)=t.before.limit ∧
    readings after (base+89)=(t.tasks 0 0 0 0).tasks := by
  have opening := cal.frozenOpeningFields grid qpos position chart reader chargeFit routing u _ _ _ _ _ _ _ _ _ resident
  have regs := cal.frozenResidence_task_words grid qpos position chart reader chargeFit routing u resident
  have same := (cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit).symm.trans
    (cal.frozenEarlyTask grid qpos position chart reader chargeFit)
  have fp := cal.frozenSites_frame grid qpos position chart reader chargeFit u
  have dirs : directory₁=dir₁ := (cal.frozenSourceRoom grid qpos position chart reader chargeFit).1
  dsimp only at opening ⊢
  rw [same,fp]
  exact ⟨by simpa only [dirs] using opening,regs⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarReportCapacityTerm
section
/-! # Applying the calendar’s physical capacity bounds to an issued report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term in
/-- Apply the word and allocation bounds to the site and frame already carried
by the selected report test, including its original inventory instance. -/
elab "calendarSiteReportCapacity%" provider:term:max raw:term:max : term <= goal => do
  let provider ← elabTerm provider none
  let raw ← elabTerm raw none
  let some target ← whnfUntil goal ``SignedCalendarAt.frozenReportTest
    | throwError "expected the selected report test"
  let all := target.getAppArgs
  forallTelescope (← whnf (← inferType provider)) fun binders _ => do
    let names ← binders.mapM (fun b => b.fvarId!.getUserName)
    unless names[0]? == some `values && names.back? == some `frame do
      throwError "expected the complete site-capacity quantifiers: {names}"
    unless all.size > binders.size do throwError "expected all arguments to the report test"
    let tail := all.extract (all.size - (binders.size + 1)) (all.size - 1)
    let some rawPos := names.idxOf? `raw | throwError "missing the checked broadcast"
    let some index := names.idxOf? `I | throwError "missing the site inventory"
    let known := mkAppN (Lean.mkConst ``SignedCalendarAt.frozenSiteReportCapacity [← getDecLevel tail[index]!])
      provider.getAppArgs
    return mkAppN known (tail.set! rawPos raw)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarPacketHostEntry
section
/-! # The native host slots of a calendar packet at its actual publication -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

noncomputable def nativeEntryOnPacket
    {D p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {task : SignedTaskArena.Layout} {dir : Directory.Layout} {N : Network D P bits}
    {cell : N.Site → Fin task.cube.cells} {edgeID : N.Edge ↪ Fin task.cube.cables} (portID : P ↪ Fin p)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    {ns cb lb wb origin : ℕ} {σ : Type} [Fintype σ] {aux : N.Site → ℕ} {ids : N.Site ↪ Fin ns}
    {geom : Fields ns task.cube.cables p task.cube.cells cb lb wb σ} {x : σ → Bool}
    {present : (ℕ → ℕ) → Prop}
    (network : ∀ ram,present ram → CellAddressPhysical.Represents N cell aux ids edgeID portID geom x ∧
      (∀ c,(geom.cells c).val=c.val) ∧ (∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^wb) ∧
      Image geom (ids ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin ram)
    (width : ∀ j,bits (live j)=dir.block) (bounds : dir.DestinationBounds)
    (siteLiteral : ℕ) (sameLiteral : siteLiteral=dir.literal) :=
  PLift.up <| fun {w d g R X baseFrame gap : ℕ} {a : StartupArena} {u : Fin a.teams} {slot : ℕ}
      {packet : ReferencePacket w d} {f : BroadcastFrame} {hdr : List Bool}
      {fields : Pins.ProcessorFields (a.operands u slot packet).layout} {pub : Arg → Word w}
      {mac : TeamOpcode.Macros w 8} {v : Fin g → Bool} {postPin : Bank w} {pinMem : Memory w}
      {pp lp : ℕ → ℕ × ℕ} {word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
      {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
      {group : Fin task.cube.header.d → Fin (R+1)} {guesses : ℕ → Bool} {I A : Type} [Fintype I]
      {host : I → Fin task.cube.cells} {keys : I ↪ ℕ} {sizes : I → ℕ} {recv : A → Fin task.cube.cells} {amount : A → ℕ}
      (site : SignedPrep.CandidateSite (X:=X) task.cube {dir with literal:=siteLiteral} pp lp word owner decl group baseFrame a.next
        (a.operands u slot packet).layout fields f guesses pub mac postPin pinMem host keys sizes N cell recv amount)
      (pin : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields pub mac
        v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost)
      (stored : present (readings site.geometry)) =>
    let net := network _ stored
    PublishedPin.candidateCanonicalEntryAtLiteral (task:=task) (original:=original) (live:=live) (portID:=portID)
      site sameLiteral pin aux ids geom x net.1 net.2.1 width net.2.2.1 net.2.2.2 bounds

noncomputable def nativeProgramOnPacket
    {D p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {task : SignedTaskArena.Layout} {dir : Directory.Layout} {N : Network D P bits}
    {cell : N.Site → Fin task.cube.cells} {edgeID : N.Edge ↪ Fin task.cube.cables} (portID : P ↪ Fin p)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    {ns cb lb wb origin : ℕ} {σ : Type} [Fintype σ] {aux : N.Site → ℕ} {ids : N.Site ↪ Fin ns}
    {geom : Fields ns task.cube.cables p task.cube.cells cb lb wb σ} {x : σ → Bool}
    {present : (ℕ → ℕ) → Prop}
    (network : ∀ ram,present ram → CellAddressPhysical.Represents N cell aux ids edgeID portID geom x ∧
      (∀ c,(geom.cells c).val=c.val) ∧ (∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^wb) ∧
      Image geom (ids ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin ram)
    (width : ∀ j,bits (live j)=dir.block) (bounds : dir.DestinationBounds) :=
  PLift.up <| fun {w d g gap used cost : ℕ} {a : StartupArena} {u : Fin a.teams} {slot : ℕ}
      {packet : ReferencePacket w d} {f : BroadcastFrame} {hdr : List Bool}
      {fields : Pins.ProcessorFields (a.operands u slot packet).layout} {pub : Arg → Word w}
      {mac : TeamOpcode.Macros w 8} {v : Fin g → Bool} {postPin regs : Bank w} {pinMem seen middle : Memory w}
      (pin : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields pub mac
        v postPin pinMem regs seen used cost)
      (epoch : Returns epochPlacement pub mac postPin pinMem)
      (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
      (epochMemory : epoch.val.2.2=middle) (stored : present (readings seen)) =>
    let net := network _ stored
    pin.programCanonicalEntry epoch published epochMemory aux ids geom x net.1 net.2.1 width net.2.2.1 net.2.2.2 bounds

open Lean Meta Elab Term in
/-- The site reader has already been instantiated with the calendar's certified row
geometry and capacity. Supply those same parameters to the program reader. -/
elab "programsFromHostPacket%" siteReader:term:max : term => do
  let reader ← elabTerm siteReader none
  let some native ← whnfUntil reader ``nativeEntryOnPacket |
    throwError "expected a calendar entry on its certified packet"
  let info ← getConstInfo ``nativeProgramOnPacket
  let count ← forallTelescope info.type fun inputs _ => pure inputs.size
  let args := native.getAppArgs
  unless args.size=count+2 do throwError "expected the site's literal extent and its equality after the packet data"
  return mkAppN (mkConst info.name native.getAppFn.constLevels!) (args.extract 0 count)

end PackedHistoryCircuit

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "n₁" => l+1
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
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter

attribute [local instance] portFintype
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose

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

local notation3 (prettyPrint := false) "physical₁" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local notation3 (prettyPrint := false) "wired₁" => wiringWith (prog₁) (program₁) physical₁ (pins₁) (ℓ₁) (l+1) ec₁ (geo₁).fits
local notation3 (prettyPrint := false) "names₁" => (cal.frozenWitness).routedFine position
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false
local notation3 (prettyPrint := false) "seed₁" v => (plan₁).frozenLeaf (tape₁) (order₁) position cal.frozenWitness tag₁
  sites₁ edges₁ ports₁ v x₁

local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
open CellMacro.Generator RoutingISA.CompactMachine

open Packing.CellAddresses Packing.RoutingOutputs Packing.CellAddressPhysical
open ExternalSew.RowTrace ExternalSew.FieldExport GridHosts Packing.DeckGrid
open CellEntries JointHeader Routing

local notation3 (prettyPrint := false) "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "free₁" => (physical₁).enrichedFree prog₁ program₁ (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "netAt[" v "," h "]" =>
  EnrichedTape.network (pins:=pins₁) prog₁ (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (seed₁ v) rfl h
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁ v) (plan₁).compiled.machine.epoch T₁).term h).val
local notation3 (prettyPrint := false) "cellsAt[" v "," h "]" => fun site : (netAt[v,h]).Site =>
  owners₁ (reduceMove (EnrichedOuter.depth S (d₁+1) T₁) ((stageAt[v,h]).route.origin site))
local notation3 (prettyPrint := false) "params₁" => (⟨R₁,r₁,(wired₁).program.length+(cutWidth (l+1)+extra₁),ℓ₁,
  GridHosts.inputBlockWidth r₁ (l+1) axes d₁,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "valid₁" => (⟨grid.block_pos,grid.block_le.trans_eq grid.link_eq,
  gridRoom wired₁ Fintype.card_pos⟩ : (params₁).Valid)
local notation3 (prettyPrint := false) "edgesAt[" v "," h "]" => mergedEdges params₁ valid₁ ((stageAt[v,h]).rows.edge)
local notation3 (prettyPrint := false) "portsAt" => (finProdFinEquiv : FreeBlock R₁ tiles ≃ Fin ((R₁+1)*tiles)).toEmbedding
local notation3 (prettyPrint := false) "hostsAt[" v "," h "]" => originalDescriptionRows (plan₁).compiled.machine (seed₁ v) h dir₁ rfl order₁
local notation3 (prettyPrint := false) "livePorts" => (Equiv.refl (FreeBlock R₁ tiles)).toEmbedding

open Packing.RoutingOutputs Packing.CellAddresses TeamContraction.JointHeader CompactMachine
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Tally Cube.LabelIndex
set_option cleanup.letToHave false in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 18000 in
noncomputable def packetEntryForLiteral
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1))
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (hist : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    (siteLiteral : ℕ) (sameLiteral : siteLiteral=(dir₁).literal) :=
  let layout := congrArg SignedTaskArena.Layout.cube (cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit)
  let cell := cast (congrArg (fun a : CubeArena.Layout => (netAt[values,hist]).Site → Fin a.cells) layout) (cellsAt[values,hist])
  let edge := cast (congrArg (fun a : CubeArena.Layout => (netAt[values,hist]).Edge ↪ Fin a.cables) layout) (edgesAt[values,hist])
  let network := (cal.plannerNetworkOnPacket grid qpos position chart reader chargeFit values).down hist
  let address := (cal.frozenIssuedPlacement grid qpos position chart reader chargeFit).2.2.1
  let bound := cal.frozenWriterDestinations grid qpos position chart reader chargeFit routing
  nativeEntryOnPacket (task:=cal.frozenPlannerTask grid qpos position chart reader chargeFit)
    (N:=netAt[values,hist]) (dir:=dir₁) (cell:=cell) (edgeID:=edge) (origin:=origin₁)
    (present:=cal.frozenPacketImage grid qpos position chart reader chargeFit values hist)
    portsAt (hostsAt[values,hist]) livePorts (fun m stored =>
      let packet := network m stored
      let named := (plan₁).frozen_routing_image tape₁ order₁ position cal.frozenWitness tag₁ sites₁ edges₁ ports₁
        values x₁ hist dir₁ grid.sites_pos _ _ _ _ packet.2.2.2
      And.intro packet.1 (And.intro packet.2.1 (And.intro packet.2.2.1
        ((congrArg (fun base => Packing.RoutingOutputs.Image _ _ _ _ base m) address).mpr named)))) (fun _ => rfl) bound siteLiteral sameLiteral

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

open Lean Meta Elab Command in
/-- Apply the input packet at its own literal width and at the width
specified by the issued placement, using the original calendar telescope. -/
private meta def issuedHostEntries : TermElabM (Expr × Expr × Expr) := do
  let entry ← mkConstWithLevelParams ``packetEntryForLiteral
  forallBoundedTelescope (← inferType entry) (some 52) fun xs tail => do
    unless xs.size == 52 do throwError "expected the physical packet inputs"
    let cal := xs.extract 0 49
    let .forallE _ _ (.forallE _ eq ..) _ := tail | throwError "missing the literal width"
    unless eq.isAppOfArity ``Eq 3 do throwError "missing the literal equality"
    let literal := eq.appArg!
    unless !literal.hasLooseBVars do throwError "unbound host literal"
    let site := mkAppN entry (xs ++ #[literal, ← mkEqRefl literal])
    let placement := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuedPlacement) cal
    let placed := mkProj ``And 0 placement
    let issued ← mkCongrArg (mkConst ``Directory.Layout.literal) placed
    let actual := (← inferType issued).getAppArgs[1]!
    let installed := mkAppN entry (xs ++ #[actual,issued])
    let some view ← whnfUntil site ``nativeEntryOnPacket | throwError "missing the original native packet"
    let prog := mkConst ``nativeProgramOnPacket view.getAppFn.constLevels!
    let frame := mkAppN prog (view.getAppArgs.extract 0 (view.getAppNumArgs - 2))
    return (← mkLambdaFVars xs site, ← mkLambdaFVars xs installed, ← mkLambdaFVars xs frame)

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let hostReaders ← issuedHostEntries
  let entries := #[
    (`OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenHostPacketEntry,
      hostReaders.1, "Read the canonical row keys at the semantic literal width."),
    (`OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenIssuedHostPacketEntry,
      hostReaders.2.1, "Use the literal from the startup placement for the same keys."),
    (`OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenHostProgramEntry,
      hostReaders.2.2, "Decode the canonical addresses from the pin and both native returns.")]
  for packetEntry in entries do
    let value := ShareCommon.shareCommon' packetEntry.2.1
    let type := ShareCommon.shareCommon' (← inferType value)
    if value.hasMVar || value.hasFVar || value.hasSorry then throwError "incomplete packet entry"
    addDecl (forceExpose := true) (.defnDecl {
      name := packetEntry.1, levelParams := [], type, value,
      hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })
    addDocStringCore packetEntry.1 packetEntry.2.2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- The four dependent packages below reuse the expression produced by the
-- corresponding native operation. Share repeated subexpressions before
-- registering each definition with the kernel. The public projections
-- and the packet argument still use the same operations.
-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarSourceRunsAtCandidates
section
namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta TeamContraction.ProcessorSlots
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
set_option Elab.async false
set_option cleanup.letToHave false

/-- Apply the actual prepared runner on the continuation, owner and original
issued cells of its selected native call. The four inputs are read from the
runner itself, so its result retains the original history, candidate and source. -/
private meta def runOnMeasuredCall : MetaM Expr := do
  let .defnInfo shape ← getConstInfo ``SignedCalendarAt.FrozenIssuingRoutes
    | throwError "expected the selected calendar routes"
  forallTelescope shape.value fun parameters routes => do
    let some roster ← whnfUntil routes ``BootedPinStart.PreparedHistoryDecoder.RosterRoutes
      | throwError "expected the selected source roster"
    let some i ← parameters.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `entries)
      | throwError "expected the selected calendar entries"
    let routed := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuingRoutes) parameters
    let ownerInfo ← getConstInfo ``SignedCalendarAt.frozenBaseOwnerOfCandidates
    let owner := mkAppN (mkConst ownerInfo.name (ownerInfo.levelParams.map (fun _ => .zero))) parameters
    let held := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuedReadbackOfCandidates) parameters
    let saved := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSparseSaved) (parameters.extract 0 i)
    let run := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenOriginalRunsAtPreparedNext) parameters
    let parts := mkConst ``BootedPinStart.PreparedHistoryDecoder.partsOfOwnerAndHeld [.zero]
    let originalParts := mkAppN parts (roster.getAppArgs ++ #[routed, saved, owner, held])
    forallBoundedTelescope (← inferType originalParts) (some 2) fun inputs _ => do
      if inputs.size != 2 then throwError "expected an original acquisition and its native calls"
      -- The continuation, the base/ownership pair and the cell table
      -- are already present on this very acquisition. Project them
      -- before applying the prepared runner.
      let calls := inputs[1]!
      let selected := mkProj ``BootedPinStart.SelectedCalls 1 calls
      let ownership := mkAppN owner (#[saved] ++ inputs)
      let base := mkProj ``Subtype 0 ownership
      let owners := mkProj ``Subtype 1 ownership
      let receipts := mkAppN held inputs
      let issued ← forallBoundedTelescope (← inferType receipts) (some 1) (whnfType:=true) fun args _ => do
        unless args.size == 1 do throwError "expected the original physical fields"
        mkLambdaFVars args (mkProj ``Prod 0 (mkAppN receipts args))
      let result := mkAppN run #[selected,base,owners,issued]
      mkLambdaFVars (parameters ++ inputs) result

/-- Package the run at the actual acquired calls with its result type. -/
private meta def packageNativeSelectionPair : MetaM Expr := do
  let nativeRun ← runOnMeasuredCall
  let type ← inferType nativeRun
  let universeOfTypes := mkSort (.ofNat 2)
  let id := mkLambda `A BinderInfo.default universeOfTypes (.bvar 0)
  return mkAppN (mkConst ``Sigma.mk [.ofNat 2, .ofNat 1]) #[universeOfTypes, id, type, nativeRun]

open Lean.Elab.Command in
run_cmd liftTermElabM do
  let name := `OAI.Computability.BorderVNP.Diagonal.selectedSourceOperation
  let value := ShareCommon.shareCommon' (← packageNativeSelectionPair)
  if value.hasMVar || value.hasFVar || value.hasSorry then throwError "incomplete packet witness"
  let ty := ShareCommon.shareCommon (← inferType value)
  Lean.Meta.resetCache
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type := ty, value,
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })


/-- Every acquired calendar input gives the actual prepared runs on all returning original sources. -/
noncomputable def SignedCalendarAt.frozenOriginalRunsOfCandidates : selectedSourceOperation.1 :=
  selectedSourceOperation.2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarSubstantiatedSources
section
namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta TeamContraction.ProcessorSlots
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
set_option Elab.async false


/-- The selected operation already records the four actual arguments of
the prepared runner. Use them directly to discharge its source obligation. -/
private meta def protectedMeasuredCall : MetaM Expr := do
  let run ← mkConstWithLevelParams ``SignedCalendarAt.frozenOriginalRunsOfCandidates
  let validate ← mkConstWithLevelParams ``SignedCalendarAt.chosenOriginalSourceComplete
  forallBoundedTelescope (← inferType run) (some 55) (whnfType:=true) fun xs _ => do
    let some chosen ← whnfUntil (mkAppN run xs) ``SignedCalendarAt.frozenOriginalRunsAtPreparedNext
      | throwError "expected the selected native runner"
    let actual := chosen.getAppArgs
    unless actual.size == 57 do throwError "missing acquired calendar operands"
    let prep := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenPreparationOnNativeNext)
      (actual.extract 0 54)
    let args := actual.extract 0 51 ++ #[actual[53]!,mkProj ``Subtype 0 prep] ++ actual.extract 54 57
    mkLambdaFVars xs (mkAppN validate args)

private meta def packageMeasuredGuardProof : MetaM Expr := do
  let proof ← protectedMeasuredCall
  let prop ← inferType proof
  let ps := mkSort .zero
  let family := mkLambda `P .default ps (.bvar 0)
  return mkAppN (mkConst ``PSigma.mk [.ofNat 1, .zero]) #[ps, family, prop, proof]

open Lean.Elab.Command in
run_cmd liftTermElabM do
  let name := `OAI.Computability.BorderVNP.Diagonal.originalMeasuredCompletion
  let value := ShareCommon.shareCommon' (← packageMeasuredGuardProof)
  if value.hasMVar || value.hasFVar || value.hasSorry then throwError "incomplete packet witness"
  let ty := ShareCommon.shareCommon (← inferType value)
  Lean.Meta.resetCache
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type := ty, value,
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })


/-- The measured native call substantiates each guarded original source on its true prefix. -/
theorem SignedCalendarAt.frozenSubstantiatedAtSources : originalMeasuredCompletion.1 :=
  originalMeasuredCompletion.2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarSubstantiatedRegistrations
section
/-! # Completion from the original registered reports at the selected native calls

The reported runs and the signed completion use the same original source, subtotal and team.
The kernel checks their common simultaneous starting exterior, every dependent prefix, and
the complete tape of offered reports at the actual guarded route. -/

namespace OAI
namespace Computability
namespace BorderVNP

open Lean Meta Elab Command
namespace Diagonal

set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

private meta def registeredCompletion : MetaM (Expr × Expr) := do
  let hName := ``SignedCalendarAt.frozenSubstantiatedAtSources
  let original := ``SignedCalendarAt.frozenOriginalRunsAtPreparedNext
  let info ← getConstInfo hName
  -- These binders end at the guard on the original route. The final argument is its source run.
  forallBoundedTelescope info.type (some 59) (whnfType:=true) fun inputs _ => do
    unless inputs.size==59 do throwError "expected the cal inputs, native calls and original guarded route"
    let originalCall := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenOriginalRunsOfCandidates) inputs.pop
    let some concrete ← whnfUntil originalCall original |
      throwError "the acquired source no longer applies the selected prepared runner"
    let actual := concrete.getAppArgs
    unless actual.size==60 do throwError "expected the common calendar and its six selected source fields"
    -- The registered rule uses the joint native continuation plus raw/history/route.
    let select := actual.extract 0 54 ++ actual.extract 57 60
    let rule := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenRegistrationAtNativeNext) select
    let some ruleName := (← inferType rule).getAppFn.constName? | throwError "expected an original report rule"
    let runs := mkProj ruleName 1 rule
    withLocalDeclD `registered runs fun certificate => do
      let completion := mkApp (mkAppN (← mkConstWithLevelParams hName) inputs) certificate
      let parameters := inputs.push certificate
      return (← mkForallFVars parameters (← inferType completion), ← mkLambdaFVars parameters completion)

/-- Retain the source-dependent original completion as one proof at its given proposition. -/
private meta def packageProtectedForRegisteredSources : MetaM Expr := do
  let (claim,body) ← registeredCompletion
  let propositions := mkSort .zero
  let identity := mkLambda `P BinderInfo.default propositions (.bvar 0)
  return mkAppN (mkConst ``PSigma.mk [.ofNat 1,.zero]) #[propositions,identity,claim,body]

open Lean.Elab.Command in
run_cmd liftTermElabM do
  let name := `OAI.Computability.BorderVNP.Diagonal.originalRegisteredCompletion
  let value := ShareCommon.shareCommon' (← packageProtectedForRegisteredSources)
  if value.hasMVar || value.hasFVar || value.hasSorry then throwError "incomplete packet witness"
  let ty := ShareCommon.shareCommon (← inferType value)
  Lean.Meta.resetCache
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type := ty, value,
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })


/-- The actual reports registered at the selected native calls give the protected signed completion
with the sum of its original private tallies in every parameter. -/
theorem SignedCalendarAt.frozenSubstantiatedAtRegisteredSources : originalRegisteredCompletion.1 :=
  originalRegisteredCompletion.2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarCandidatePackets
section
/-! # The original guarded column on the attained native candidate plan -/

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
set_option cleanup.letToHave false
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "n₁" => l+1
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
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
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


local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "P₁" => (signedProgram (cube.cubeID paid)).program
local notation3 (prettyPrint := false) "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local notation3 (prettyPrint := false) "widths₁" => fun i =>
  Fintype.card (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local notation3 (prettyPrint := false) "slots₁" => fun i =>
  Fintype.equivFin (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local notation3 (prettyPrint := false) "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
local notation3 (prettyPrint := false) "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local notation3 (prettyPrint := false) "addresses" => reader.deployedReferenceAddresses initial₁ selectedTask directory₁
  (adviceOffsetWith prog₁ r₁ 32 64 w₁ (l+1)) outside₁ fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "hold₁" => cal.frozenRouteBlock chart reader chargeFit
local notation3 (prettyPrint := false) "boots₁" => cal.frozenSites_boots grid qpos position chart reader chargeFit hold₁
local notation3 (prettyPrint := false) "bounds₁" => cal.frozenSpliceBounds grid
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation3 (prettyPrint := false) "codec(" v ")" => ((plan₁).compiled.machine.nativeCode (leaf(v))
   geoSeed x₁ rfl widths₁ slots₁ fit₁).toEmbedding.trans (Function.Embedding.subtype _)
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "numberIDs" => (Fintype.equivFin identifiers).toEmbedding.trans Fin.valEmbedding
local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

local notation3 (prettyPrint := false) "qp" => Fintype.card (Board.Physical (pairedTableParameters (l+1) size₁)
  (budget₁+6) w₁ (paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
local notation3 (prettyPrint := false) "gp" => Fintype.card (Guess (Fin (pairedTableParameters (l+1) size₁)) reader.gridRank
  (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))

local notation3 (prettyPrint := false) "realBoot" h:arg =>
  (cal.frozenSites_boots grid qpos position chart reader chargeFit (cal.frozenRouteBlock chart reader chargeFit)).2.choose (fullPin h)
local notation3 (prettyPrint := false) "widthsAt" => Fintype.card identifiers

local notation3 (prettyPrint := false) "wired₁" => CellEntries.SewnTape.wiring (regs:=64) (w:=w₁)
  (ec:=ec₁) (width:=w₁+1) prog₁ (geo₁).fits free₁ pins₁

/-- The packet condition at the native continuation and preparation of one
calendar column. Its completion and observed tally refer to the same candidate. -/
noncomputable abbrev SignedCalendarAt.CandidateGuardedPackets
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) (entries : history(values) → ℕ)
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool),
      cal.FrozenRouteChecks grid qpos position chart reader chargeFit values h entries i hist claim)
    (next : BootedPinStart.NativeNext (selectedTask).id (realBoot h) (selectedSites).limit.val) : Prop :=
    reader.GuardedPreparedColumn selectedTask initial₁ wired₁ (pub:=(selectedSites).publicWords)
      (regs:=(selectedSites).registers) (args:=addresses) (fullPin h) (realBoot h)
      (selectedSites).limit.val (selectedSites).burst.val le_rfl (fun z u => next z u) cap₁ (selectedTask).cube.header.d
      (selectedTask).cube.header.cap w₁
      (cal.frozenPreparationOnNativeNext grid qpos position chart reader chargeFit values h entries valid next).val


open Lean Meta Elab Term

/-- Read the guarded decoder from the issued history theorem. The original
preparation already contains the required inverse route and the equality
relating this preparation to the supported history decoder. -/
private meta def issuedCandidateResult : MetaM (Expr × Expr) := do
  let issued ← mkConstWithLevelParams ``SignedCalendarAt.frozenGuardedPacketsOnIssuedHistory
  let candidate ← mkConstWithLevelParams ``SignedCalendarAt.CandidateGuardedPackets
  forallBoundedTelescope (← inferType issued) (some 65) fun xs conclusion => do
    let some decoder ← whnfUntil conclusion ``ChosenReader.GuardedIssuedDecoder
      | throwError "expected a guarded decoder for the issued history"
    unless xs.size == 65 && decoder.getAppNumArgs == 53 do
      throwError "unexpected issued column or decoder"
    let firstArgs := (xs.extract 0 50).push xs.back!
    let first := mkAppN candidate firstArgs
    forallBoundedTelescope (← inferType first) (some 3) fun tail _ => do
      unless tail.size == 3 do throwError "expected entries, route checks and a continuation"
      let guardType := mkAppN first tail
      let some column ← whnfUntil guardType ``ChosenReader.GuardedPreparedColumn
        | throwError "expected a guarded prepared column"
      let args := column.getAppArgs
      let selected := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenPreparationOnNativeNext)
        (firstArgs ++ tail)
      let some native ← whnfUntil selected ``SeedPlan.signedSupportedIssuedPrefixes
        | throwError "expected the native preparation"
      let same := mkAppN (mkConst ``SeedPlan.signedSupportedIssuedPrefixes_val native.getAppFn.constLevels!)
        native.getAppArgs
      let along ← mkConstWithLevelParams ``ChosenReader.preparedPacketsAlong
      let proof := mkAppN along (decoder.getAppArgs ++ #[mkAppN issued xs, args[39]!,
        args[45]!, args[46]!, native.appArg!, args[47]!, same])
      return (← mkForallFVars (xs ++ tail) guardType, ← mkLambdaFVars (xs ++ tail) proof)

open Lean.Elab.Command in
run_cmd liftTermElabM do
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenGuardedPacketsAtCandidateNext
  let (type, value) := ShareCommon.shareCommon' (← issuedCandidateResult)
  if value.hasMVar || value.hasFVar || value.hasSorry then throwError "invalid issued packet"
  addDecl (.thmDecl { name, levelParams := [], type, value })
  addDocStringCore name "Guard the original preparation on the native continuation selected by the physical calls."

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarGuardedRegisteredPacket
section
/-! # Signed native packets from the registered original source

The cell and row data in a registered completion determine the arguments of the
guarded packet rule. The original charged reader and the completion use the
same native continuation. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Elab Term
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

open Lean Meta Elab Term in
private meta partial def receiptHead (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ value body _ => receiptHead (body.instantiate1 value)
  | term =>
    let reduced := term.headBeta
    if reduced == term then term else receiptHead reduced

/-- Recover the physical rows, header, report counts and column directly
from the completion presented by the original source rule. -/
private meta def originalInputs (witness : Expr) : MetaM (Array Expr) := do
  let completion := receiptHead witness.getAppArgs[0]!
  unless completion.isAppOf ``BorderVNP.RoutingISA.Evaluator.UncheckedCandidate.Completion do
    throwError "expected a native row completion"
  let receipt := completion.getAppArgs
  let recorded := receiptHead receipt[receipt.size-2]!
  let some candidate ← withTransparency .all <|
      whnfUntil recorded ``BorderVNP.RoutingISA.Evaluator.PreparedCellRows.candidate
    | throwError "unexpected original candidate {recorded.getAppFn.constName?}"
  let .lam _ _ body _ := receiptHead witness.getAppArgs[1]! | throwError "missing protected source items"
  let rowsAndProtection := receiptHead body
  unless rowsAndProtection.isAppOfArity ``And 2 do throwError "missing original row matrix"
  let rowEq := receiptHead rowsAndProtection.getAppArgs[0]!
  unless rowEq.isAppOfArity ``Eq 3 do throwError "missing recovered counts"
  let counts := rowEq.getAppArgs.back!
  unless !counts.hasLooseBVar 0 do throwError "recovered counts depend on the completion"
  let protectedAndTotal := receiptHead rowsAndProtection.getAppArgs[1]!
  unless protectedAndTotal.isAppOfArity ``And 2 do throwError "missing protection and true totals"
  let .forallE coord domain coordinate info := receiptHead protectedAndTotal.getAppArgs.back!
    | throwError "missing column coordinate"
  let totalEq := receiptHead coordinate
  unless totalEq.isAppOfArity ``Eq 3 do throwError "missing signed term total"
  let column := Expr.lam coord domain totalEq.getAppArgs.back! info
  unless !column.hasLooseBVar 0 do throwError "true column depends on the completion"
  return #[candidate.appArg!, receipt.back!, counts.lowerLooseBVars 1 1, column.lowerLooseBVars 1 1]

/-- Read the issued rows from the actual saved fields. The seven views of the
roster supply the same port, site, bundle, chart, row, team and ordering
arguments for all the private assignments at this continuation. -/
private meta def registeredDispatch (raw xs : Array Expr) : MetaM (Array Expr × Expr) := do
  let old := raw[0]!.consumeMData
  unless old.isAppOfArity ``BorderVNP.Cube.Physical.NativeAssignments.CoreDirectory.preparedRoutedRows 37 do
    throwError "expected the original prepared row constructor"
  let previous := old.getAppArgs
  let issued := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuingRoutes) (xs.extract 0 53)
  let some routing ← whnfUntil (← inferType issued)
      ``TeamContraction.ProcessorSlots.BootedPinStart.PreparedHistoryDecoder.RosterRoutes
    | throwError "expected the issuing roster"
  let p := routing.getAppArgs
  unless p.size == 49 do throwError "unexpected issuing route parameters"
  let view := fun i => mkProj ``TeamContraction.ProcessorSlots.BootedPinStart.SourceRoster i p[47]!
  let next := mkProj ``TeamContraction.ProcessorSlots.BootedPinStart.SelectedCalls 1 xs[54]!
  let driver := previous[27]!.getAppArgs[14]!
  let team := mkAppN previous[27]!.getAppFn
    (p.extract 0 8 ++ #[p[18]!,p[9]!] ++ p.extract 14 18 ++ #[driver] ++ p.extract 20 24 ++
      #[p[28]!,p[24]!,p[34]!,p[36]!,p[37]!,p[38]!,next])
  let .forallE _ family .. ← whnf (← inferType team) | throwError "missing native team"
  let args := #[p[39]!, p[9]!, p[40]!, p[14]!, p[15]!, p[16]!, p[17]!, p[0]!, p[41]!,
    family, previous[10]!, p[19]!, p[42]!, p[43]!, p[44]!, p[45]!, p[46]!,
    view 0, view 1, view 2, view 3, view 4, p[12]!, p[13]!, p[6]!, p[7]!, p[20]!,
    team, previous[28]!, view 5, view 6] ++ previous.extract 31 37
  let rows := mkAppN old.getAppFn args
  let some ready ← whnfUntil (← inferType rows) ``BorderVNP.RoutingISA.Evaluator.PreparedCellRows
    | throwError "missing the prepared row type"
  let inputs := ready.getAppArgs
  unless inputs.size == 25 do throwError "unexpected prepared row parameters"
  -- The type of the rows itself determines the join, banks, raw pin,
  -- history, private assignment and private family.
  let actual := #[inputs[19]!, inputs[21]!] ++ inputs.extract 22 25 ++ #[rows] ++ raw.extract 1 4
  return (actual, inputs[16]!)

/-- Present the guard at the very decoder and native continuation that
generated its joined dispatch. The kernel checks this change of presentation. -/
private meta def guardAtDispatch (guarded joined : Expr) : MetaM (Array Expr) := do
  let some target ← whnfUntil (← inferType guarded) ``ChosenReader.GuardedPreparedColumn
    | throwError "expected the issued column guard"
  let dispatched := joined.getAppArgs
  let guardArgs := target.getAppArgs
  unless dispatched.size == 22 && guardArgs.size == 48 do
    throwError "unexpected native dispatch parameters"
  let team := dispatched[16]!
  unless team.isAppOfArity ``TeamContraction.ProcessorSlots.BootedPinStart.supportedTeam 26 do
    throwError "expected the selected native team"
  -- Use the very same wiring, publication, unit addresses, boot and
  -- measured continuation as the dispatched team.
  let cells := team.getAppArgs
  let inputs := guardArgs.extract 0 24 ++ #[cells[1]!,cells[2]!] ++
    cells.extract 4 7 ++ #[cells[8]!] ++ cells.extract 16 26 ++ guardArgs.extract 40 48
  let fields := inputs.set! 44 dispatched[12]!
  let fields := ((fields.set! 45 dispatched[14]!).set! 46 dispatched[15]!).set! 47 dispatched[17]!
  return fields

private meta def pairAtReceipt (claim proof : Expr) : Expr :=
  let p := mkSort .zero
  let id := mkLambda `P .default p (.bvar 0)
  mkAppN (mkConst ``PSigma.mk [.ofNat 1,.zero]) #[p,id,claim,proof]

/-- Package the conclusion before substituting the physical directory.
Its two projections therefore share the very same dispatch. -/
private meta def abstractGuard : MetaM Expr := do
  let guard ← mkConstWithLevelParams ``ChosenReader.GuardedPreparedColumn
  forallBoundedTelescope (← inferType guard) (some 48) fun fields _ => do
    let ty := mkAppN guard fields
    withLocalDeclD `checked ty fun checked => do
      forallBoundedTelescope ty (some 12) (whnfType := true) fun xs result => do
        unless xs.size == 12 do throwError "missing guarded row arguments"
        let pair := pairAtReceipt result (mkAppN checked xs)
        mkLambdaFVars ((fields.push checked) ++ xs) pair

/-- Build the actual original guarded packet from the real registered operation of this native continuation. -/
private meta def packageRegisteredNativeReturn : MetaM Expr := do
  let applyGuard ← abstractGuard
  let hName := ``SignedCalendarAt.frozenSubstantiatedAtRegisteredSources
  let info ← getConstInfo hName
  forallBoundedTelescope info.type (some 60) (whnfType:=true) fun inputs remaining => do
    unless inputs.size == 60 do throwError "expected the registered 60-field original receipt"
    let registration := (← inferType inputs[59]!).consumeMData
    let rule ← match registration with
      | .proj _ 1 concrete => pure concrete
      | other =>
        unless other.getAppFn.constName?.any (·.toString.endsWith ".OriginalReportRule.runs") do
          throwError "the actual receipt has no registration"
        pure other.getAppArgs.back!
    unless rule.isAppOfArity ``SignedCalendarAt.frozenRegistrationAtNativeNext 57 do
      throwError "the source has lost the registered native continuation"
    let source := rule.getAppArgs
    for i in [:3] do
      unless ← isDefEq source[54+i]! inputs[55+i]! do throwError "mismatched registered original coordinate"
    let original := mkAppN (← mkConstWithLevelParams hName) inputs
    let some witness ← whnfUntil remaining ``Exists | throwError "missing registered completion"
    let actual ← originalInputs witness
    let (actual, privateFamily) ← registeredDispatch actual inputs
    unless actual.size == 9 do throwError "missing original guarded data"
    for i in [:3] do
      unless ← isDefEq actual[2+i]! inputs[55+i]! do throwError "mismatched original candidate coordinates"
    let feasibility := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenDeployedFeasiblePost) (source.extract 0 49)
    forallBoundedTelescope (← inferType feasibility) (some 1) (whnfType:=true) fun rates _ => do
      let feasible := mkAppN feasibility rates
      let gStart := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenGuardedPacketsAtCandidateNext) (source.extract 0 50)
      let (sizes, _, remainingG) ← forallMetaBoundedTelescope (← inferType gStart) 13
      let .forallE _ expected _ _ ← whnf remainingG | throwError "missing deployed post feasibility"
      unless ← isDefEq expected (← inferType feasible) do throwError "original post and guarded dimensions disagree"
      let shape ← sizes.mapM instantiateMVars
      unless shape.size==13 && shape.all (!·.hasMVar) do throwError "unresolved native guarded geometry"
      let prepared := mkAppN gStart ((shape.push feasible) ++ source.extract 50 54)
      let guardFields ← guardAtDispatch prepared actual[0]!
      let k := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenKeptOfCandidatePost) (source.extract 0 54)
      forallBoundedTelescope (← inferType k) (some 8) (whnfType:=true) fun costs _ => do
        unless costs.size==8 do throwError "expected the selected seven charge coordinates and post receipt"
        let kept := mkAppN k costs
        let applied := mkAppN applyGuard (guardFields ++ #[prepared, privateFamily] ++ actual ++ #[original, kept])
        let args := inputs ++ rates ++ costs
        let packets ← mkLambdaFVars args applied
        withLetDecl `packets (← inferType packets) packets fun supply => do
          let record := mkAppN supply args
          let claim ← mkForallFVars args (mkProj ``PSigma 0 record)
          let proof ← mkLambdaFVars args (mkProj ``PSigma 1 record)
          mkLetFVars #[supply] (pairAtReceipt claim proof) (generalizeNondepLet := false)

open Lean.Elab.Command in
run_cmd liftTermElabM do
  let name := `OAI.Computability.BorderVNP.Diagonal.recordedNativeGuard
  let value := ShareCommon.shareCommon' (← packageRegisteredNativeReturn)
  if value.hasMVar || value.hasFVar || value.hasSorry then throwError "incomplete packet witness"
  let ty := ShareCommon.shareCommon (← inferType value)
  Lean.Meta.resetCache
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type := ty, value,
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })


/-- The protected registered runs yield a completed packet with the original signed
column on the same raw pin, history, private assignment and native continuation. -/
theorem SignedCalendarAt.guardedRegisteredPacket : recordedNativeGuard.1 := recordedNativeGuard.2
end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarMeasuredOwnedColumn
section
/-! # The actual owner on the packet of the measured calendar column -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta TeamContraction.ProcessorSlots

set_option maxRecDepth 14000
set_option maxHeartbeats 7200000

private meta def declaredParameter (type : Expr) (wanted : Name) : MetaM Nat :=
  forallTelescope type fun xs _ => do
    let some i ← xs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == wanted)
      | throwError "missing original calendar parameter {wanted}"
    return i

/-- The route and source of the measured preparation determine the installed
native call. Its actual owner table is the fourth input at that preparation. -/
meta def measuredFundedOwner : MetaM Expr := do
  let .defnInfo prepared ← getConstInfo ``SignedCalendarAt.measuredPreparedColumn
    | throwError "expected the measured original calendar"
  lambdaTelescope prepared.value fun front _ => do
    let valid := front.back!
    forallTelescope (← inferType valid) fun _ result => do
      let some route ← whnfUntil result ``SignedCalendarAt.FrozenRouteChecks
        | throwError "expected the original field route check"
      let args := route.getAppArgs
      let calibrated := (args.extract 0 (args.size-3)).push valid
      let run := mkAppN (← mkConstWithLevelParams prepared.name) front
      let supply := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSuppliedAtRoutes) calibrated
      let selected := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuingRoutes) calibrated
      let some roster ← whnfUntil (← inferType selected) ``BootedPinStart.PreparedHistoryDecoder.RosterRoutes
        | throwError "expected the original calendar's native roster"
      let pinAt ← declaredParameter (← getConstInfo ``BootedPinStart.PreparedHistoryDecoder.RosterRoutes).type `pin
      let pin := roster.getAppArgs[pinAt]!
      let .defnInfo shape ← getConstInfo ``SignedCalendarAt.FrozenIssuingRoutes
        | throwError "expected the original route operands"
      let valuesAt ← declaredParameter shape.value `values
      let callPrefix := (calibrated.extract 0 valuesAt).push pin
      let clock ← whnf (← inferType run)
      let inputs ← whnf (← inferType supply)
      withLocalDecl `measured clock.binderInfo clock.bindingDomain! fun measured => do
        withLocalDecl `funded inputs.binderInfo inputs.bindingDomain! fun funded => do
          let source := mkProj ``Prod 1 (mkApp supply funded)
          let calls := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenNativeCalls)
            (callPrefix ++ #[measured,source])
          let owner := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenBaseOwnerOfFundedCandidates)
            (calibrated ++ #[funded,calls])
          let returned := mkAppN run #[measured,source,mkProj ``Subtype 1 owner]
          mkLambdaFVars (front ++ #[measured,funded]) returned

-- Keep the selected owner table in the measured value itself. Its result
-- type is inferred on that same packet, once.
run_cmd Lean.Elab.Command.liftTermElabM do
  let name := (← getCurrNamespace) ++ `SignedCalendarAt.measuredOwnedColumn
  let value ← instantiateMVars (← measuredFundedOwner)
  let type ← instantiateMVars (← inferType value)
  if value.hasFVar || value.hasMVar || value.hasSorry || type.hasFVar || type.hasMVar || type.hasSorry then
    throwError "incomplete owner table in the measured column"
  let (type, value) := ShareCommon.shareCommon' (type, value)
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type, value,
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })
  addDocStringCore name "Continue the measured calendar column with the owner table of the calls on its funded packet."

local elab "measuredFundedOwnerType%" : term => return (← getConstInfo ``SignedCalendarAt.measuredOwnedColumn).type

/-- The operation remaining after the measured calendar takes the real
owner table from the supplied native packet. -/
noncomputable abbrev SignedCalendarAt.MeasuredFundedOwnerResult : Type _ := measuredFundedOwnerType%

end Diagonal

end BorderVNP
end Computability
end OAI
end
