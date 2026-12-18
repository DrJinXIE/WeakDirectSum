module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Local amalgamation of OpenAI/math sources. Original notices follow.
public import OAI.Fused.W0191
public import OAI.Grouped.G063
public import OAI.Grouped.G065
public import OAI.Fused.W0153
public import OAI.Fused.W0179
public import OAI.Fused.W0181
public import OAI.Fused.W0164
public import OAI.Grouped.G059
public import OAI.Grouped.G040
public import OAI.Fused.W0168
public import OAI.Fused.W0193

@[expose] public section

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarBootChecks
section
/-! # Signed packet modes and boot clock on the frozen calendar deployment -/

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

attribute [local irreducible] UniversalMachine.programPrefix Nat.clog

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


local notation3 (prettyPrint := false) "eval₁" => signedBody (cube.cubeID paid)
local notation3 (prettyPrint := false) "lib₁" => siteLibrary SparseExterior.driver
local notation3 (prettyPrint := false) "mark₁" => fun _ : Fin 8 => some false
local notation3 (prettyPrint := false) "P₁" => (signedProgram (cube.cubeID paid)).program

/-- Both reference-packet modes, the installed clock, and rejection of
malformed exteriors hold at every operand address of this chosen scale. -/
theorem SignedCalendarAt.frozenPacketPlacements
    (valuation entry totals : Fin (R₁+1) → ℕ) (extension : Fin (R₁+1) → Fin 81 → Word (w₁)) :
    let pack := fun u => reader.packetAt
      (ReaderPlacement.inArena initial₁ (valuation u) (entry u) (totals u) (extension u))
    AllocatedPacketModes eval₁ lib₁ mark₁ geo₁ (layout₁).header reader.packetBitCount pack ∧
    AllocatedPacketReady eval₁ lib₁ mark₁ geo₁ (layout₁).header reader.packetBitCount pack ∧
    AllocatedPacketRejects eval₁ lib₁ mark₁ geo₁ (layout₁).header reader.packetBitCount pack := by
  let L := layout₁
  have linkEq : b.physical.link (l+1) = ℓ₁ := by
    have sizes := b.sizes (Nat.succ_pos l)
    rw [sizes.1]
    exact sizes.2.1
  let carried : Routing.WireLayout (R₁+1) (r₁) (b.physical.link (l+1)) :=
    ⟨L.three,L.width,L.header,fun edge => by rw [linkEq]; exact L.fits edge⟩
  exact cal.sites.choose_spec chart reader chargeFit carried (cal.frozenLayout_fields chart reader chargeFit).2.1
    valuation entry totals extension

/-- The actual installed packet startup is metered on the calendar's own
scale and header, for every subsequent literal and choice of addresses. -/
theorem SignedCalendarAt.frozenBootMeter :
    reader.FrozenBootMeter cube (geo₁) (layout₁) := by
  intro valuation entry totals ext site u
  exact (cal.frozenPacketPlacements chart reader chargeFit valuation entry totals ext).2.1.installedTicks site u

/-- A named physical edge on this attained layout. -/
def SignedCalendarAt.frozenRouteBlock : Routing.Block (R₁+1) :=
  let h := (layout₁).three
  ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩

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

/-- The three signed packet checks on the actual valuation, entry, total,
pin and complete gate-stripe fields of the frozen site table. -/
theorem SignedCalendarAt.frozenPacketChecks :
    let pack := fun u : Fin (R₁+1) => packet₁ u
    AllocatedPacketModes eval₁ lib₁ mark₁ geo₁ (layout₁).header reader.packetBitCount pack ∧
    AllocatedPacketReady eval₁ lib₁ mark₁ geo₁ (layout₁).header reader.packetBitCount pack ∧
    AllocatedPacketRejects eval₁ lib₁ mark₁ geo₁ (layout₁).header reader.packetBitCount pack :=
  cal.frozenPacketPlacements chart reader chargeFit (fun u => (placed₁ u).valuation) (fun u => (placed₁ u).entry)
    (fun u => (placed₁ u).totals) (fun u => fields₁ u)

/-- Every actual positive or rejecting site starts within its allotted
number of ticks, on the exact deployed literal and native pin frame. -/
theorem SignedCalendarAt.frozenPacketClock :
    let wire := wiringWith prog₁ P₁ selectedSites pins₁ ℓ₁ (l+1) ec₁ (geo₁).fits
    ∀ u : Fin (R₁+1), let ad := (initial₁).unitAddresses (adviceOffsetWith prog₁ r₁ 32 64 w₁ (l+1)) (packet₁ u)
      packetUnitBudget ad.advice.count w₁ (wire.transferFrame u ad.header ad.dst)
        (wire.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ TeamScales.ticks ξ₁ r₁ (l+1) := by
  intro wire u
  exact cal.frozenBootMeter chart reader chargeFit (fun v => (placed₁ v).valuation) (fun v => (placed₁ v).entry)
    (fun v => (placed₁ v).totals) (fun v => fields₁ v) selectedSites u

private theorem startupBelowGeometry {next rows profile gates outputs field width : ℕ}
    (fit : Allocation.stop (next+7*rows) profile gates outputs field width < 2^width) : next < 2^width := by
  unfold Allocation.stop Allocation.packed Allocation.dense Allocation.dest Allocation.temp at fit
  omega

/-- Numerical hypotheses for the deployed issued executor and its decoder, on
their actual descriptor directory, geometry stripe, startup arena and header. -/
theorem SignedCalendarAt.frozenBootBounds :
    let first := freeStartWith prog₁ r₁ 32 64 w₁ (l+1)
    let stripe := Allocation.stripe fresh₁ cap₁ (table₁).size (located₁).outputs w₁ ((initial₁).literal/4) stripe₁
    JointRoom directory₁ first a₁ (signedBootStripe first) stripe ∧
      reader.packetBitCount ≤ r₁ ∧ (initial₁).next < 2^w₁ ∧ 0<w₁ ∧ 2<R₁+1 ∧ 0<(layout₁).header ∧
      (layout₁).header≤r₁*ℓ₁ ∧ Allocation.stop fresh₁ cap₁ (table₁).size (located₁).outputs w₁ w₁ < 2^w₁ := by
  have fits := cal.frozenSourceRoom grid qpos position chart reader chargeFit
  have capped : (layout₁).header≤r₁*ℓ₁ := by
    have h := (layout₁).fits (cal.frozenRouteBlock chart reader chargeFit)
    omega
  exact ⟨fits.2.2.2.1,fits.2.1,startupBelowGeometry fits.2.2.2.2.1,
    grid.word_eq.symm ▸ Nat.pow_pos grid.log_pos,(layout₁).three,fits.2.2.1,capped,fits.2.2.2.2.1⟩

/-- The unit clock written with exactly the enriched wire used by the issued
executor, at its real team-specific header, destination and private pin spans. -/
theorem SignedCalendarAt.frozenSewnPacketClock :
    let wire := CellEntries.SewnTape.wiring (regs:=64) (w:=w₁) (ec:=ec₁) (width:=w₁+1) prog₁ (geo₁).fits
      ((selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁) pins₁
    ∀ u : Fin (R₁+1), let ad := (initial₁).unitAddresses (adviceOffsetWith prog₁ r₁ 32 64 w₁ (l+1)) (packet₁ u)
      packetUnitBudget ad.advice.count w₁ (wire.transferFrame u ad.header ad.dst)
        (wire.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ TeamScales.ticks ξ₁ r₁ (l+1) := by
  have met := cal.frozenPacketClock grid qpos position chart reader chargeFit
  rw [wiringWith_enriched] at met
  exact met

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarPublishOperands
/-! # Signed directory-publication operands on the chosen calendar machine -/

section
namespace OAI.Computability.BorderVNP.Diagonal
open Lean Meta Elab Term Command
open PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan
set_option maxRecDepth 24000
set_option maxHeartbeats 22000000
open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

attribute [local irreducible] Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
  FieldProcessor.freeWidth Fintype.equivFin

-- This part of publication only depends on the startup layout, not on
-- the interpretation of the packed history or the assigned grid labels.
private theorem calendarPublicationFits (physical : UniversalMachine.Program)
    (R r w n a link header copied d : ℕ) (u : Fin (R+1)) (p : ReferencePacket w d)
    (three : 2 < R+1) (hdr : 0 < header) (cap : header ≤ r*link)
    (length : p.bits.length = copied) (copies : copied ≤ r)
    (ceiling : (programArena physical R r w n a link header copied).next < 2^w) :
    let area := programArena physical R r w n a link header copied
    (area.operands u (adviceOffsetWith physical r 32 64 w n) p).Fits w := by
  intro area
  have pos := hdr.trans_le cap
  have slot : adviceOffsetWith physical r 32 64 w n < area.literal := by
    dsimp only [area,programArena,adviceOffsetWith,entryLiteral]
    omega
  exact (area.fits u _ p three (Nat.pos_of_mul_pos_right pos) ((Nat.zero_le _).trans_lt slot)
    (Nat.pos_of_mul_pos_left pos) hdr (cap.trans_eq (Nat.mul_comm ..)) slot length.le copies ceiling).1

-- Apply the generic publication theorem to the calendar's already selected
-- deployment. Its bank fixes the packet, the byte offset and the exact arena.
run_cmd liftTermElabM do
  let sites ← mkConstWithLevelParams ``SignedCalendarAt.frozenSites
  let (type,value) ← forallBoundedTelescope (← inferType sites) (some 49) fun xs _ => do
    let selected := mkAppN sites xs
    let some deployment ← whnfUntil selected ``ChosenReader.deployedFrozenSites
      | throwError "expected original deployed sites"
    let args := deployment.getAppArgs
    let task := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenTask) xs
    let published := mkAppN (← mkConstWithLevelParams ``ChosenReader.deployedFrozenSites_publication)
      (args.set! (args.size-2) task)
    let bounds := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenBootBounds) xs
    let fst := mkProj ``And 0
    let snd := mkProj ``And 1
    let copies := fst (snd bounds)
    let bound := fst (snd (snd bounds))
    let tail := snd (snd (snd (snd bounds)))
    let three := fst tail
    let hdr := fst (snd tail)
    let cap := fst (snd (snd tail))
    forallBoundedTelescope (← inferType published) (some 1) fun us budgetTy => do
      withLocalDeclD `budget budgetTy.bindingDomain! fun budget => do
        let u := us[0]!
        let read := mkApp2 published u budget
        let bank := fst read
        let installed := fst (snd read)
        let bankType := (← inferType bank).consumeMData
        unless bankType.isAppOfArity ``Eq 3 do throwError "expected a published bank equality"
        let lhs := bankType.appFn!.appArg!.consumeMData
        let output := bankType.appArg!.consumeMData
        unless lhs.isAppOf ``SiteData.publicWords && output.isAppOf ``PacketOperands.bank do
          throwError "expected public words of the chosen site and the corresponding operand bank"
        let some operands ← whnfUntil output.appFn!.appArg! ``StartupArena.operands
          | throwError "expected published operands"
        let fields := operands.getAppArgs
        let some packet ← whnfUntil fields.back! ``ChosenReader.packetAt
          | throwError "expected the installed packet"
        let some slot ← whnfUntil fields[4]! ``adviceOffsetWith
          | throwError "expected the installed advice offset"
        let area ← whnf fields[0]!
        let dims := area.getAppArgs
        let site := (← inferType selected).getAppArgs
        let spec := slot.getAppArgs
        unless dims.size == 6 && site.size == 6 && spec.size == 6 do
          throwError "unexpected dimensions {dims.size} {site.size} {spec.size}"
        let len := mkAppN (mkConst ``ChosenReader.packetAt_length [.zero]) packet.getAppArgs
        let fits := mkAppN (mkConst ``calendarPublicationFits)
          #[spec[0]!,site[0]!,site[1]!,site[4]!,spec[5]!,site[5]!,dims[3]!,dims[4]!,dims[5]!,
            fields[2]!,u,packet,three,hdr,cap,len,copies,bound]
        let evidence ← mkAppM ``And.intro #[bank,← mkAppM ``And.intro #[installed,fits]]
        -- Keep the calendar's named sites and startup operands in the statement.
        let targetLeft := mkApp2 lhs.appFn!.appFn! selected u
        let equality ← mkEq targetLeft output
        let capTy := mkApp2 (mkConst ``PacketOperands.Fits) operands fields[1]!
        let andOp := mkApp2 (mkConst ``And)
        let result := andOp equality (andOp (← inferType installed) capTy)
        let allArgs := xs ++ #[u,budget]
        return (← mkForallFVars allArgs result, ← mkLambdaFVars allArgs evidence)
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenSites_publication_operands
  addDecl (.thmDecl {name, levelParams := [], type, value})
  addDocStringCore name "The selected public bank and the complete extension fit the publication layout."

end OAI.Computability.BorderVNP.Diagonal
end

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarFrozenRealization
section
/-! # Native realizations on the common length and the frozen reader table -/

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

attribute [local irreducible] UniversalMachine.programPrefix Nat.clog
set_option maxRecDepth 7000
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 4500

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
local notation3 (prettyPrint := false) "task₁" => b.frozenSignedTask cube (l+1) l (size₁) header (initial₁)
  (dir₁) cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories


local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

/-- The selected seed satisfies the actual physical packet bounds, with
the concrete field wiring, exterior volume, and common label rows. -/
theorem SignedCalendarAt.frozenSpliceBounds :
    (plan₁).SignedLabelRows grid.count ℓ₁ (cube.pred+1) scales.α ξ₁ ∧
    (fieldSewParams (tape₁) axes d₁).Valid ∧ 0 < BorderVNP.Cube.alphabet scales.α (l+1) := by
  constructor
  · rw [← grid.link_eq]
    exact (grid.packets Q (plan₁)).choose
  constructor
  · exact ⟨grid.block_pos,grid.block_le.trans_eq grid.link_eq,GridHosts.gridRoom _ Fintype.card_pos⟩
  · apply Nat.ceil_pos.mpr
    exact Real.rpow_pos_of_pos (by exact_mod_cast Nat.succ_pos l) _

/-- On the single fixed calendar deployment, supply the actual native run at
each residue index. All other inputs to the realization come from this same
length, original verifier, gate table, schedule and packet installation. -/
noncomputable def SignedCalendarAt.realizeFrozenSites
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F) :=
  let checks := cal.frozenPacketChecks grid qpos position chart reader chargeFit
  let bounds := cal.frozenSpliceBounds grid
  (plan₁).deployedRealizationOfRuns cube φ scales b ord chart reader geo₁ W₁ position sites₁ edges₁ ports₁
    layout₁ ((located₁).raw.reserve ceiling₁) task₁ values x₁ grid.count
    cal.length cal.tally rfl rfl rfl grid.depth_eq rfl cal.seed.choose_spec.choose_spec.2.2.2.2
    bounds.1 (geo₁).literalSize bounds.2.2 bounds.2.1 number₁ checks.1 checks.2.1 checks.2.2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarRoutedAt
section
/-! # Routing a parsed pre-call on the installed calendar -/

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
set_option maxHeartbeats 4400000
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

/-- The surviving-row and comparison inputs of one recovered public declaration.
Their types are taken from the exact selected frame and checker. -/
structure CheckedRouteInputs {A : Type} {P : Prop} {Q : Sort*} (_route : A → P → Q) where
  /-- Frames for every permissible broadcast, before the later cell window. -/
  sites : A
  /-- The public checks on each genuinely returning parsed prefix. -/
  survives : P

/-- The common row tests accept every honestly produced declaration at the
calendar's selected finite-field parameters and routed link width. -/
theorem SignedCalendarAt.frozenRouteAdmission : (plan₁).AdmitsSignedPackets cube scales.α ξ₁ grid.count (bounds₁).1 := by
    have carry {first last : ℕ} (same : first=last)
        (found : ∃ h₀ : (plan₁).SignedLabelRows grid.count first (cube.pred+1) scales.α ξ₁,
          (plan₁).AdmitsSignedPackets cube scales.α ξ₁ grid.count h₀)
        (g : (plan₁).SignedLabelRows grid.count last (cube.pred+1) scales.α ξ₁) :
        (plan₁).AdmitsSignedPackets cube scales.α ξ₁ grid.count g := by
      subst last
      obtain ⟨_,accepted⟩ := found
      exact @accepted
    intro dim pins inner Edge finite G
    exact @carry _ _ grid.link_eq (grid.packets Q (plan₁)) (bounds₁).1 dim pins inner Edge finite G

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
/-- At the calendar's own original table, selected cube and chosen pin, undo
the directed route using its checked physical candidate sites. Its domain is
the original positive exterior at one raw pin, history and subtotal claim. -/
noncomputable def SignedCalendarAt.frozenRoutedAt
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ) :=
  let valid : (plan₁).AdmitsSignedPackets cube scales.α ξ₁ grid.count (bounds₁).1 := by
    intro dim pinCount inner Edge finite G
    exact cal.frozenRouteAdmission grid G
  (plan₁).signedAdmittedRouting (D:=D) (m:=«m») (e:=paid) (S:=S) (R:=R₁) (r:=r₁) (pins:=pins₁)
    (link:=ℓ₁) (k:=l) (d:=d₁) (a:=extra₁) (regs:=64) (rw:=w₁) (ec:=ec₁) (width:=w₁+1)
    (s:=size₁) (copies:=copies₁) (T:=T₁) (header:=header) (work:=Q)
    prog₁ (geo₁).fits W₁ position tag₁ sites₁ edges₁ ports₁ values ((geoSeed).eval x₁) (leaf(values)).property
    (fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val) free₁ grid.count
    (Sum.inl : paid.Entry → identifiers) numberIDs (bounds₁).2.1 cube scales.α ξ₁ (bounds₁).1 (geo₁).literalSize
    (bounds₁).2.2 number₁ (selectedTask).p arenaBase cap₁ (fun u => ((selectedSites).publicWords u 0).val)
    (fun _ => origin₁) (selectedSites).publicWords (selectedSites).registers addresses (fullPin h)
    layout₁ hold₁ (grid.word_eq.symm ▸ Nat.pow_pos grid.log_pos) (fun _ => rfl)
    (fun u => ((selectedSites).publicWords u 0).val) (room:=fun u => ((boots₁).1 u).1.physical)
    (cal.frozenLayout_fields chart reader chargeFit).1 (codec(values)) ((boots₁).2.choose (fullPin h)) i hist claim
    valid template entries


end Diagonal

end BorderVNP
end Computability
end OAI
end



section
namespace OAI.Computability.BorderVNP.Diagonal

open Lean Meta Elab Term Command
open PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

set_option maxRecDepth 24000
set_option maxHeartbeats 22000000

-- Reuse the signed route at these exact calendar parameters. In particular,
-- the chosen pin, lookup frame and admissions are never recomputed here.
private meta def admittedOperands (route : Expr) : MetaM (Array Expr) := do
  let some term ← whnfUntil route ``signedAdmittedRouting
    | throwError "expected a signed route"
  let args := term.getAppArgs
  unless args.size == 83 do throwError "unexpected number of signed route operands"
  return args

private meta def saveCalendarValue (name : Name) (v : Expr) (doc : String) : TermElabM Unit := do
  let value := ShareCommon.shareCommon v
  let type := ShareCommon.shareCommon (← inferType value)
  if value.hasFVar || value.hasMVar || value.hasSorry then throwError "incomplete calendar specialization"
  addDecl (forceExpose := true) (.defnDecl {name, levelParams := [], type, value, hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe})
  addDocStringCore name doc

-- The table and its history alone determine the native assignment. Using
-- the route as their source also checks that pin-specific data cannot escape.
private meta def atCalendarHistory (f : Array Expr → Expr → MetaM Expr) : MetaM Expr := do
  let route ← mkConstWithLevelParams ``SignedCalendarAt.frozenRoutedAt
  forallBoundedTelescope (← inferType route) (some 56) fun xs _ => do
    let args ← admittedOperands (mkAppN route xs)
    let hist := xs[52]!
    let ctx := (xs.extract 0 50).push hist
    unless args[78]! == hist do throwError "expected the original history"
    mkLambdaFVars ctx (← f args hist)

end OAI.Computability.BorderVNP.Diagonal
end


section
namespace OAI.Computability.BorderVNP.Diagonal
open Lean Meta Elab Term Command
open PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan
set_option maxRecDepth 24000
set_option maxHeartbeats 22000000

-- The scanner width depends only on the native demands and on the
-- alphabet of this chosen task. Both are fixed by the admitted route.
run_cmd liftTermElabM do
  let value ← atCalendarHistory fun a hist => do
    let selected := a.extract 0 4 ++ a.extract 5 19 ++ a.extract 20 28 ++
      #[a[29]!, a[37]!, a[38]!, a[39]!, a[41]!, a[42]!, a[45]!, hist, a[49]!, a[54]!, a[55]!, a[56]!]
    return mkAppN (← mkConstWithLevelParams ``signedNativeReportEntries) selected
  saveCalendarValue `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenFrameEntries value
    "The scanner counts the native demands and all unordered pairs of distinct labels."

end OAI.Computability.BorderVNP.Diagonal
end

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarRoutedInputs

section
namespace OAI.Computability.BorderVNP.Diagonal
open Lean Meta Elab Term Command
open PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan
set_option maxRecDepth 24000
set_option maxHeartbeats 22000000

-- The frame used here belongs to the very task already fixed by the
-- calendar. Keep the exact history type when constructing the counters.
private meta def checkedAtCalendar : MetaM Expr := do
  let op ← mkConstWithLevelParams ``SignedCalendarAt.frozenRoutedAt
  forallBoundedTelescope (← inferType op) (some 54) fun xs _ => do
    let task := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenTask) (xs.extract 0 49)
    let frame := mkApp2 (mkConst ``RoutingISA.SignedTaskArena.Layout.lookupFrame) task (mkNatLit 0)
    let hist := xs[52]!
    let counts ← mkArrow (← inferType hist) (mkConst ``Nat)
    withLocalDeclD `entries counts fun entries => do
      let route := mkAppN op (xs ++ #[frame,mkApp entries hist])
      let test ← mkAppM ``CheckedRouteInputs #[route]
      mkLambdaFVars ((xs.extract 0 51).push entries ++ xs.extract 51 54) test

run_cmd liftTermElabM do
  saveCalendarValue `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.FrozenRouteChecks
    (← checkedAtCalendar) "The admitted physical frames and successful row checks on this header."

run_cmd liftTermElabM do
  let check ← mkConstWithLevelParams ``SignedCalendarAt.FrozenRouteChecks
  let value ← forallBoundedTelescope (← inferType check) (some 55) fun xs _ => do
    let some verified ← whnfUntil (mkAppN check xs) ``CheckedRouteInputs
      | throwError "missing checked route inputs"
    let first := xs.extract 0 52
    let raw := xs.extract 52 55
    let success ← mkForallFVars raw verified
    withLocalDeclD `valid success fun valid => do
      let checked := mkAppN valid raw
      let undo := mkApp2 verified.appArg! (mkProj ``CheckedRouteInputs 0 checked)
        (mkProj ``CheckedRouteInputs 1 checked)
      mkLambdaFVars (first.push valid ++ raw) undo
  saveCalendarValue `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenRoutedInputs value
    "Undo an admissible candidate at this residue pin using the installed row and range checks."

end OAI.Computability.BorderVNP.Diagonal
end

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarCheckedOperation
section
/-! # Specializing the frozen calendar on a returned route check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.SignedCalendarAt

open Lean Meta

/-- Specialize a calendar operation to the measurements in the given physical
route checker. The first tuple passed to `build` holds the operative inputs
through the selected pin. The second holds the source operands from its
`FrozenRouteChecks` result, followed by the checker for every pin, history and
subtotal. All components are taken from this one checked declaration. -/
meta def withCheckedRouteOperands (checker : Name)
    (build : Array Expr → Array Expr → MetaM Expr) : MetaM Expr := do
  let check ← getConstInfo checker
  forallTelescope check.type fun inputs result => do
    let some route ← whnfUntil result ``FrozenRouteChecks
      | throwError "expected the physical calendar route check"
    let actual := route.getAppArgs
    unless inputs.size ≥ 3 && actual.size ≥ 3 do
      throwError "expected the checked pin, history, and subtotal"
    let operative := inputs.extract 0 (inputs.size - 3)
    let checks := mkAppN (← mkConstWithLevelParams checker) operative
    let calibrated := (actual.extract 0 (actual.size - 3)).push checks
    mkLambdaFVars operative (← build operative calibrated)

end Diagonal.SignedCalendarAt

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarMeanOwner

section
namespace OAI.Computability.BorderVNP.Diagonal
open Lean Meta Elab Term Command
open PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan
set_option maxRecDepth 24000
set_option maxHeartbeats 22000000
def ownerEvidence {P : Prop} (h : P) : PSigma fun q : Prop => q := ⟨P,h⟩

run_cmd liftTermElabM do
  let value ← atCalendarHistory fun a hist => do
    let gap := mkApp (mkConst ``RoutingISA.SignedTaskArena.Parameters.privateGap) a[56]!
    let proof := mkAppN (← mkConstWithLevelParams ``signedCore_meanOwner)
      ((a.extract 0 46).push hist ++ a.extract 46 56 ++ #[gap])
    return mkApp2 (mkConst ``ownerEvidence) (← inferType proof) proof
  saveCalendarValue `OAI.Computability.BorderVNP.Diagonal.calendarMeanOwner value
    "The mean owner assigned to these native task widths on the original history."

run_cmd liftTermElabM do
  let op ← mkConstWithLevelParams ``calendarMeanOwner
  forallBoundedTelescope (← inferType op) (some 51) fun xs _ => do
    let evidence := mkAppN op xs
    let value ← mkLambdaFVars xs (mkProj ``PSigma 1 evidence)
    let type ← mkForallFVars xs (mkProj ``PSigma 0 evidence)
    let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenSites_meanOwner
    addDecl (.thmDecl {name, levelParams := [], type, value})
    addDocStringCore name "The calendar assigns teams by the mean-packed label at this seed history."

end OAI.Computability.BorderVNP.Diagonal
end

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarReturnedOwner

section
namespace OAI.Computability.BorderVNP.Diagonal
open Lean Meta Elab Term Command
open PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan
set_option maxRecDepth 24000
set_option maxHeartbeats 22000000
def ownershipEvidence {P : Prop} (proof : P) : PSigma fun q : Prop => q := ⟨P, proof⟩

run_cmd liftTermElabM do
  let op ← mkConstWithLevelParams ``SignedCalendarAt.FrozenRouteChecks
  let result ← forallBoundedTelescope (← inferType op) (some 55) fun xs _ => do
    let checks := mkAppN op xs
    let some selected ← whnfUntil checks ``CheckedRouteInputs
      | throwError "expected a checked calendar route"
    let args ← admittedOperands selected.appArg!
    withLocalDeclD `checked checks fun checked => do
      let proof := mkAppN (← mkConstWithLevelParams ``signedEligibleReturnedOwner)
        (args ++ #[mkProj ``CheckedRouteInputs 0 checked,mkProj ``CheckedRouteInputs 1 checked])
      let owner := mkApp2 (mkConst ``ownershipEvidence) (← inferType proof) proof
      mkLambdaFVars (xs.push checked) owner
  saveCalendarValue `OAI.Computability.BorderVNP.Diagonal.frozenReturnedEvidence result
    "The returned owner is the one produced by the original candidate preparation."

run_cmd liftTermElabM do
  let checks ← mkConstWithLevelParams ``SignedCalendarAt.FrozenRouteChecks
  let owned ← mkConstWithLevelParams ``frozenReturnedEvidence
  forallBoundedTelescope (← inferType checks) (some 55) fun xs _ => do
    let first := xs.extract 0 52
    let raw := xs.extract 52 55
    let success ← mkForallFVars raw (mkAppN checks xs)
    withLocalDeclD `valid success fun valid => do
      let evidence := mkAppN owned (xs.push (mkAppN valid raw))
      let ctx := first.push valid ++ raw
      let value ← mkLambdaFVars ctx (mkProj ``PSigma 1 evidence)
      let type ← mkForallFVars ctx (mkProj ``PSigma 0 evidence)
      let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenIssuedOwnershipAtOfCandidates
      addDecl (.thmDecl {name, levelParams := [], type, value})
      addDocStringCore name "Read ownership at the original frame of the same checked route and pin."

end OAI.Computability.BorderVNP.Diagonal
end

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOwnerAdmission

section
namespace OAI.Computability.BorderVNP.Diagonal
open Lean Meta Elab Term Command
open PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan
set_option maxRecDepth 24000
set_option maxHeartbeats 22000000

run_cmd liftTermElabM do
  let value ← atCalendarHistory fun a hist => do
    let proof := mkAppN (← mkConstWithLevelParams ``signedBroadcastAllowed_honest)
      ((a.extract 0 46).push hist ++ a.extract 46 59 ++ #[a[80]!])
    return mkApp2 (mkConst ``PLift.up [.zero]) (← inferType proof) proof
  saveCalendarValue `OAI.Computability.BorderVNP.Diagonal.ownerAdmissionEvidence value
    "Admission of honestly routed headers at this fixed signed history."

run_cmd liftTermElabM do
  let op ← mkConstWithLevelParams ``ownerAdmissionEvidence
  forallBoundedTelescope (← inferType op) (some 51) fun xs _ => do
    let evidence := mkAppN op xs
    let value ← mkLambdaFVars xs (mkProj ``PLift 0 evidence)
    let type ← inferType value
    let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenRouteAllowedForOwner
    addDecl (.thmDecl {name, levelParams := [], type, value})
    addDocStringCore name "Every routed assignment passes the declaration check on the selected writer and lookup."

end OAI.Computability.BorderVNP.Diagonal
end
