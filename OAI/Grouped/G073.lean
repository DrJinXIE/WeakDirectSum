module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G058
public import OAI.Fused.W0229p0
public import OAI.Fused.W0219
public import OAI.Fused.W0210
public import OAI.Grouped.G068

@[expose] public section

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalCalendarNativeRegisteredGeometry
section


/-! # Header, packet, and publication of a frozen geometry return -/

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

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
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

local notation3 (prettyPrint := false) "ad₁" => adviceOffsetWith (prog₁) r₁ 32 64 w₁ (l+1)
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
local notation3 (prettyPrint := false) "networkCells" => Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "cables₁" => (boundaryShape S (d₁+1) T₁).edges+4*(R₁+1)*tiles
local notation3 (prettyPrint := false) "geometry₁" => (selectedTask).withNetwork networkCells cables₁

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
/-- The returned physical pin and its native publication certify the routing
header, packet RAM and charged registers at the equal planner layout. -/
noncomputable def SignedCalendarAt.frozenPlannerGeometryOnPin
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1))
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (hist : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index) (u : Fin (R₁+1))
    {k : ℕ} {pf : Pins.ProcessorFields ((initial₁).operands u ad₁ (packet₁ u)).layout}
    {bf : BroadcastFrame} {advice : AdviceLayout} {lib : TeamOpcode.Macros w₁ 8} {hdr : List Bool}
    {init mem after seen : Memory w₁} {bank post regs retained : Bank w₁} {g : Fin k → Bool}
    {used cost attained charged : ℕ}
    (resident : BootResidence (F:=pf) initial₁ u ad₁ (packet₁ u) bf advice ((physical₁).publicWords u)
      lib hdr init bank g after)
    (published : PublishedPin geometry₁ dir₁ (netAt[values,hist]) (cellsAt[values,hist]) (edgesAt[values,hist])
      portsAt (hostsAt[values,hist]) livePorts initial₁ u ad₁ (packet₁ u) origin₁ (geometry₁).p.privateGap bf hdr
      pf ((physical₁).publicWords u) lib g post mem regs after used cost)
    (packet : cal.frozenPacketImage grid qpos position chart reader chargeFit values hist (readings after))
    (hreg : retained=regs) (hmem : seen=after) (hused : attained=used) (hcost : charged=cost) :=
  let layout := cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit
  let actual := (cal.frozenEarlyTask grid qpos position chart reader chargeFit).symm.trans layout
  let header := cal.frozenArgumentHeader grid qpos position chart reader chargeFit routing u
    _ _ _ _ _ _ _ _ _ resident
  let hx := headerAtRegisteredMemory header actual hmem
  let px := (congrArg (fun m : Memory w₁ =>
    cal.frozenPacketImage grid qpos position chart reader chargeFit values hist (readings m)) hmem).mpr packet
  let pub := pinAtRegisteredState published layout hreg hmem hused hcost
  PLift.up (And.intro hx (And.intro px pub))

end Diagonal

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalRecordedGeometryTerm
section


/-! # The planner geometry application at an issued native site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open PackedHistoryCircuit
open Lean Meta Elab Term

private meta def receiptParameters (record : Expr) (head : Name) : TermElabM (NameMap Expr) := do
  let some app ← whnfUntil (← inferType record) head | throwError "expected native receipt {head}"
  let info ← getConstInfo head
  forallTelescope info.type fun xs _ => do
    let mut vals : NameMap Expr := {}
    for x in xs, value in app.getAppArgs do vals := vals.insert (← x.fvarId!.getUserName) value
    return vals

/-- Construct the calibrated geometry expression from the indices carried by
the original residence, pin and returned site. -/
elab (name := instantiatedPlannerGeometry) "geometryFromNative%" siteTask:term:max routing:term:max values:term:max hist:term:max team:term:max
    boot:term:max pin:term:max packet:term:max onPin:term:max : term => do
  let fixed ← elabTerm siteTask none
  let routing ← elabTerm routing none
  let table ← elabTerm values none
  let hist ← elabTerm hist none
  let u ← elabTerm team none
  let boot ← elabTerm boot none
  let pin ← elabTerm pin none
  let image ← elabTerm packet none
  let onPin ← elabTerm onPin none
  let b ← receiptParameters boot ``BootResidence
  let p ← receiptParameters pin ``PublishedPin
  let mut terms : NameMap Expr := {}
  for (name,field) in [(`k,`k),(`pf,`F),(`bf,`f),(`advice,`A),(`lib,`mac),(`hdr,`bits),
      (`init,`initial),(`bank,`bank),(`g,`guess),(`after,`after)] do
    let some x := b.find? field | throwError "missing native boot field {field}"
    terms := terms.insert name x
  for (name,field) in [(`mem,`pinMem),(`post,`postPin),(`regs,`preRegs),(`used,`usedPin),(`cost,`profCost)] do
    let some x := p.find? field | throwError "missing native pin field {field}"
    terms := terms.insert name x
  for (name,field,left) in [(`hreg,`geometryRegs,`retained),(`hmem,`geometryMemory,`seen),
      (`hused,`pinCost,`attained),(`hcost,`geometryCost,`charged)] do
    let proof ← mkProjection onPin field
    let some sides ← whnfUntil (← inferType proof) ``Eq | throwError "expected the native endpoint equality {field}"
    terms := terms.insert name proof |>.insert left sides.getAppArgs[1]!
  terms := terms.insert `resident boot |>.insert `published pin |>.insert `packet image
  let fn := ``SignedCalendarAt.frozenPlannerGeometryOnPin
  let info ← getConstInfo fn
  forallTelescope info.type fun xs _ => do
    let mut args := fixed.getAppArgs ++ #[routing,table,hist,u]
    let first ← xs[args.size]!.fvarId!.getUserName
    unless first == `k do throwError "unexpected first issued geometry parameter {first}"
    for x in xs.extract args.size xs.size do
      let name ← x.fvarId!.getUserName
      let some value := terms.find? name | throwError "missing actual geometry input {name}"
      args := args.push value
    return mkAppN (Lean.mkConst fn fixed.getAppFn.constLevels!) args

end Diagonal

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalHostPublicationAtSiteTerm
section


/-! # The physical publication at a selected exterior and team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Elab Term PackedHistoryCircuit TeamContraction
open RoutingISA.Evaluator.SignedPrep

meta def selectedStage (selectedType value x team : Expr) (field : Name) : Expr :=
  mkAppN (mkConst field selectedType.getAppFn.constLevels!)
    ((selectedType.getAppArgs.push value) ++ #[x,team])

meta def slottedReturn (pin site : Expr) : TermElabM Expr := do
  let some native ← whnfUntil (← inferType pin) ``PublishedPin | throwError "expected the observed physical pin"
  let some receipt ← whnfUntil (← inferType site) ``CandidateSite | throwError "expected the selected original site"
  let get (name : Name) := mkAppN (mkConst name receipt.getAppFn.constLevels!) (receipt.getAppArgs.push site)
  return mkAppN (mkConst ``PublishedPin.actual_slotted native.getAppFn.constLevels!)
    (native.getAppArgs ++ #[pin, get ``CandidateSite.epoch, get ``CandidateSite.published])

/-- Read the capacity of the private layout, the routing header, the stored packet and the
published pin at a specified exterior and team. All four refer to the site's own native
geometry and the two returns of its epoch and directory programs. -/
elab (name := nativeHostPublicationAt) "nativeHostPublicationAt% " planner:term:max routing:term:max values:term:max hist:term:max
    selected:term:max exterior:term:max team:term:max : term => do
  let op ← elabTerm planner none
  let some fixed ← whnfUntil op ``SignedCalendarAt.frozenPlannerTask | throwError "expected the original planner task"
  let parameters ← fixed.getAppArgs.mapM exprToSyntax
  let task ← `(@SignedCalendarAt.frozenPlannerTask $parameters*)
  let original ← elabTerm selected none
  let some info ← whnfUntil (← inferType original) ``PreparationFrame.SelectedLookupSites |
    throwError "expected the chosen original returned sites"
  let x ← elabTerm exterior none
  let u ← elabTerm team none
  let reached := selectedStage info original x u ``PreparationFrame.SelectedLookupSites.returnedSiteStages
  let site := selectedStage info original x u ``PreparationFrame.SelectedLookupSites.returnedSite
  let found := mkProj ``And 0 reached
  let some returned ← whnfUntil (← inferType found) ``Exists | throwError "expected the return of the chosen team"
  let result := mkAppN (mkConst ``Exists.choose_spec returned.getAppFn.constLevels!) (returned.getAppArgs.push found)
  withLetDecl `observedSite (← inferType result) result fun result => do
    let onPin ← exprToSyntax (mkProj ``And 0 result)
    let hardware := mkProj ``And 1 (mkProj ``And 1 (mkProj ``And 1 result))
    let boot ← exprToSyntax (mkProj ``And 0 hardware)
    let issued := mkProj ``And 1 hardware
    let pin ← exprToSyntax (mkProj ``And 0 issued)
    let packet ← exprToSyntax (mkProj ``And 0 (mkProj ``And 1 issued))
    let geometry ← elabTerm (← `(geometryFromNative% $task $routing $values $hist $team $boot $pin $packet $onPin)) none
    let data := mkProj ``PLift 0 geometry
    withLetDecl `registeredPhysical (← inferType data) data fun physical => do
      let actual ← slottedReturn (mkProj ``And 1 (mkProj ``And 1 physical)) site
      let fits := mkProj ``And 0 (mkProj ``And 1 actual)
      let paired := mkAppN (mkConst ``And.intro) #[← inferType fits,← inferType physical,fits,physical]
      let body ← mkLetFVars #[physical] paired
      mkLetFVars #[result] body

end Diagonal

end BorderVNP
end Computability
end OAI
end
