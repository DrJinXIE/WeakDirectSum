module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G058
public import OAI.Grouped.G048
public import OAI.Grouped.G043
public import OAI.Grouped.G001
public import OAI.Grouped.G056
public import OAI.Grouped.G047
public import OAI.Compact.P120
public import OAI.Grouped.G045
public import OAI.Fused.W0099
public import OAI.Grouped.G053
public import OAI.Grouped.G027
public import OAI.Grouped.G031
public import OAI.Grouped.G051
public import OAI.Fused.W0084
public import OAI.Fused.W0074
public import OAI.Fused.W0087
public import OAI.Grouped.G057
public import OAI.Grouped.G055
public import OAI.Compact.P129
public import OAI.Grouped.G041
public import OAI.Fused.W0110
public import OAI.Fused.W0111
public import OAI.Grouped.G028
public import OAI.Compact.P118
public import OAI.Fused.W0108
public import OAI.Grouped.G054
public import OAI.Grouped.G037
public import OAI.Grouped.G035
public import OAI.Grouped.G034
public import OAI.Grouped.G036
public import OAI.Compact.P132
public import OAI.Grouped.G052
public import OAI.Fused.W0121
public import OAI.Compact.P122
public import OAI.Fused.W0078
public import OAI.Fused.B0364
public import OAI.Grouped.G062
public import OAI.Grouped.G046

@[expose] public section

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalSelectedRouteTable
section


/-! # Cutoffs and ordered route tables in the actual signed packet allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA.CubeArena
open TeamContraction.ProcessorSlots _root_.OAI.Computability.BorderVNP.Cube.Physical
open RoutingISA RoutingISA.Evaluator
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {a extra E dlog Q A B j : ℕ}

/-- Address and throughput guarantees for the complete signed cube arena, including
the exact number of newly published data rows at any placement. -/
structure RouteTableInputs (arena : RoutingISA.CubeArena.Layout) (dir : Directory.Layout)
    (α ξ : ℝ) (n w frame link : ℕ) : Prop where
  /-- The paper's calibrated per-link traffic estimate. -/
  links : Cube.RouteRecords.FitsLinksAt α ξ n
  /-- At least three distinct teams can take the three routing roles. -/
  teams : 2 < arena.teams
  /-- The final public processor count at the selected scale. -/
  teamBound : (arena.teams:ℝ) ≤ (n:ℝ)^(2*α)
  /-- Actual exterior link width in processor words. -/
  physicalLink : link = TeamScales.link ξ arena.teams n
  /-- No router interval overwrites the bootstrap frame. -/
  frameBefore : frame+112 ≤ arena.header.header
  /-- The end sentinel is representable at the selected word width. -/
  ceiling : arena.stop < 2^w
  /-- Ordered table, ordinal and receiving array bounds on all demanded rows. -/
  tables : ∀ pp lp, let count := (dir.directory pp lp).length+arena.header.d.choose 2
    let tab := arena.table frame count
    count ≤ arena.maxRows ∧ tab.Allocated w ∧ tab.Ordered ∧
      tab.ordinals+tab.count ≤ arena.pairBase ∧ tab.ordinals+tab.count ≤ arena.cellBank

/-- One common threshold gives the real processor frame, separated storage for all
returned route tables, and link budgets for every admitted signed header. The
placement and live delivery counts are chosen after that threshold. -/
theorem JointSchedule.eventually_selected_route_table {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let ξ := (s.τ:ℝ)/5
      let X := R*exterior ξ r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      ∀ (dir : Directory.Layout) (len copied slots profile gates outputs width : ℕ),
        (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) → copied ≤ r → 0 < slots → r*literal s.α n ≤ slots →
        slots ≤ r*n → dir.teams = R → dir.processors = r → dir.entries = (epochCopies S)^T*V →
        dir.fields ≤ 2 → dir.block = blockWidth slots V → dir.literal = literal s.α n → 1 ≤ width →
        GeometryAdviceRate.packetWords gates profile outputs width*w ≤ r*TeamScales.width n (95/100:ℝ) →
        let initial : StartupArena := ⟨R,r,literal s.α n,b.physical.link n,len,copied⟩
        let base := GeometryAdvice.Allocation.stop (initial.next+7*dir.candidates) profile gates outputs width w
        let sizes := selectedSizes base symbols X cells cables dir.candidates R r n profile
        let arena := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        RouteTableInputs arena dir s.α ξ n w initial.frame (b.physical.link n) := by
  filter_upwards [b.eventually_cube_startup_workspace cube,s.eventually_routed_headers,
    b.eventually_lengths 0,eventually_ge_atTop 1] with n workspace capacity length hn
  intro r R w ξ X symbols start V T cells cables dir len copied slots profile gates outputs width headRoom
    packetRoom slotsPos slotsLo slotsHi nt nr ne nf nb nl widthPos charged initial base sizes arena
  obtain ⟨frame,_,_,_,_,_,arenaFit,rowFit⟩ := workspace dir len copied slots profile gates outputs width
    headRoom packetRoom slotsPos slotsLo slotsHi nt nr ne nf nb nl widthPos charged
  have fresh : initial.next ≤ base := by
    dsimp only [base,GeometryAdvice.Allocation.stop,GeometryAdvice.Allocation.packed,
      GeometryAdvice.Allocation.dense,GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp]
    omega
  have low : initial.frame+112 ≤ arena.header.header := frame.trans fresh
  have enough : 2 < arena.teams := length.teams.1
  have link : b.physical.link n=TeamScales.link ξ arena.teams n := by
    change b.physical.link n=TeamScales.link ξ R n
    dsimp only [R]
    rw [(b.sizes hn).1]
    rfl
  refine ⟨capacity.2,enough,length.teams.2,link,low,arenaFit,?_⟩
  intro pp lp count tab
  have room : count ≤ arena.maxRows := rowFit pp lp
  have fr : initial.frame+31 ≤ arena.records := (show initial.frame+31 ≤ arena.header.header by omega).trans
    (secondary_le_records arena)
  have full := arena.table_allocated enough fr room arenaFit
  exact ⟨room,full.1,TableLayout.reserve_ordered fr room,full.2,
    full.2.trans (Nat.le_add_right _ _)⟩

/-- Use the true two-field external encoding and every original processor slot.
The only variable description parameter is its immutable per-site word length. -/
theorem JointSchedule.eventually_signed_free_table {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let ξ := (s.τ:ℝ)/5
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      ∀ (desc len copied profile gates outputs width : ℕ),
        (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) → copied ≤ r → 1 ≤ width →
        GeometryAdviceRate.packetWords gates profile outputs width*w ≤ r*TeamScales.width n (95/100:ℝ) →
        let dir := ExternalSew.freeDirectory (b.physical.teamsPred n) r (literal s.α n) (b.physical.link n)
          V (blockWidth (r*n) V) ((epochCopies S)^T*V) desc
        let initial : StartupArena := ⟨R,r,literal s.α n,b.physical.link n,len,copied⟩
        let base := GeometryAdvice.Allocation.stop (initial.next+7*dir.candidates) profile gates outputs width w
        let sizes := selectedSizes base symbols (R*exterior ξ r n) cells cables dir.candidates R r n profile
        let arena := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        RouteTableInputs arena dir s.α ξ n w initial.frame (b.physical.link n) := by
  filter_upwards [b.eventually_selected_route_table cube,eventually_ge_atTop 1] with n chosen hn
  intro r R w ξ symbols start V T cells cables desc len copied profile gates outputs width headRoom copiedFit widthPos charge
    dir initial base sizes arena
  have hr : 1 ≤ r := stretch_one ..
  have pos : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have short : literal s.α n ≤ n := Nat.floor_le_of_le (by
    have h := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ))
      (show 1-(s.α:ℝ)/3 ≤ 1 by linarith)
    simpa only [Real.rpow_one] using h)
  exact chosen dir len copied (r*n) profile gates outputs width headRoom copiedFit (Nat.mul_pos hr hn)
    (Nat.mul_le_mul_left _ short) le_rfl rfl rfl rfl le_rfl rfl rfl widthPos charge

end Diagonal

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalSignedCalibratedWriters
section


/-! # Calibrating the signed shared wire at the actual published guard inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open BorderVNP.Cube BorderVNP.Cube.Physical Tally LocalRow CubeHeaderInstall JointHeader PackedHistoryCircuit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {header : ℕ}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {frame : ℕ}
variable {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}

local notation "entries" => List.length (D.directory pp lp)
local notation "tab" => ar.table frame (List.length (D.directory pp lp)+ar.header.d.choose 2)
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "PF" => fun u => G.processorFields u pin ext (ib u) (hb u) (sb u)
local notation "BF" => fun u => G.transferFrame u header (dst u)

set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

/-- The genuine signed raw-input certificate and selected route scale yield the
per-exterior layout required by the signed preparation frame. In particular its
link-capacity bounds are computed from the actual returned label memory of team zero. -/
theorem signed_calibrated_writer_layout {α ξ : ℝ} {scale : ℕ} (fit : Diagonal.RouteTableInputs ar D α ξ scale w frame link)
    (H : ∀ u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub u) (mac u) (startReg u) (initial u)
      (log u) (endReg u) (final u))
    (base : ∀ u,(pub u 0).val=frame)
    (pointers : ∀ u,TablePointers tab (readings (initial u)))
    (sources : ∀ u,ProfileRouteInputs ((PF) u) ((BF) u) (pub u) (guess u) (initial u))
    (inputRoom : ∀ u,((PF) u).header.length≤frame)
    (subRoom : ∀ u,frame+13 < ib u ∧ ib u+((PL) u).count ≤ ar.header.header)
    (frameFit : ∀ u, ((BF) u).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (widths : I → ℕ)
    (slotted : Memory w) (dest : ℕ) (P : SlottedWriter ar D pp lp ((PL) 0) (pub 0) slotted dest cell id widths)
    (published : initial 0 = Packing.Directory.ISA.publish slotted (pub 0 0).val dest (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (sourceTeams : D.teams=R+1)
    (literalRoom : D.literal ≤ TeamScales.literal α scale) (headerRoom : (header:ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ) (profile : List Bool)
    (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub 0) (slotted:=slotted)
      (base:=dest) ((BF) 0) old fresh gates outputs bitWidth off ell controls profile claims pad word R (TeamScales.exterior ξ r scale))
    (valid : declarationInRange word) (selected : Memory w) {es reg}
    (label : Runs (pub 0) (mac 0) (.seq LabelIndex.directoryProgram NativeIntervals.prepare) (startReg 0) (initial 0) es reg selected) :
    let axis := Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1)
    let decl : LengthDeclaration ar.n ar.header.d := ⟨axis,fun p j => readCode (ar.header.cap+1) (word.2 p j)⟩
    let input := powerHeaderImage ar ((BF) 0).dst (readings selected)
    let wl := weightLayout ar frame axis.val
    let group := fun j : Fin ar.header.d => TeamNative.owner R (wl.weight input) j.val
    let owner := ar.receivingOwner frame axis R input
    let g := ar.sharedRows frame axis.val entries
    let row := RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
    (∀ u,ReturnedWriters ar D pp lp owner decl group ((PL) u) (H u)) →
    ∃ L : WireLayout (R+1) r link,L.header=header ∧ L.width=tableWidth tab row room.teamArena.symm ∧
      SharedRoutePrepared G pin ext L D pp lp owner ar.cellBank ar.cellStride tab row pub final dst ib hb sb guess ∧
      ∀ u, g.Emitted (readings (H u).sharedInput) (readings (final u)) ∧ g.Fits w (readings (H u).sharedInput) ∧
        SymbolFrame g (readings (H u).sharedInput) ar.header.blocks ar.K ar.h decl group := by
  intro axis decl input wl group owner g row done
  apply pinned_sharedRoutePrepared fit.links H room.teamArena.symm fit.teams (fit.tables pp lp).1 fit.ceiling
    fit.frameBefore base pointers sources inputRoom subRoom frameFit cell id widths slotted dest P published
    processors literal sourceTeams room.processors room.fields room.payload literalRoom fit.teamBound headerRoom
    fit.physicalLink old fresh gates outputs bitWidth off ell profile claims pad word selected label
  · rw [published]; exact room.boot
  · exact room.geometry
  · exact room.copied
  · exact Nat.zero_lt_of_lt room.alphabet
  · exact room.blocks
  · exact room.bank
  · rw [published,←base 0]; exact room.labels
  · rw [published,←base 0]; exact room.cells
  · exact room.budget
  · exact room.million
  · exact room.scaled
  · exact valid
  · exact room.rawSpace
  · exact done

end TeamContraction

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalSignedRawWriterInput
section


/-! # The raw schedule input of the signed seven-word publisher -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex
open RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow CubeHeaderInstall TeamContraction JointHeader ProcessorSlots VPVNP.BurstRAM
open scoped Classical

set_option maxRecDepth 5500
set_option maxHeartbeats 2400000

variable {w dim s p depth k b d : ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)
  (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (other : Arg → Word w)
  (old : Fin 81 → Word w) (raw team subtotal fresh gates outputs width off ell origin gap : ℕ)
  (profile : List Bool) (claims : List (List Bool)) (pad : ℕ)
  (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
  (R X : ℕ) (start mid : Memory w)
  {P : Type} [Fintype P] {bits : P → ℕ} (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
  (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
  {σ : Type*} [Fintype σ] (F : Fields s task.cube.cables p task.cube.cells depth k b σ) {x : σ → Bool}
  (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
  {ad : AdviceLayout} {f : BroadcastFrame} {z : Bank w} {saved : Memory w} (guess : ℕ → Bool)

local notation "ar" => SignedTaskArena.Layout.cube task
local notation "B" => a.operands u slot packet
local notation3 (prettyPrint := false) "pub" => (B).bank (core (withDemandBase (task.routeBank a.frame other) a.next)
  origin (ar).cables (ar).cells)
local notation3 (prettyPrint := false) "control" => controlsBase origin (ar).cables (ar).cells dir.entries (dir.teams*dir.sites)
local notation3 (prettyPrint := false) "loc" => privateLayout a.frame origin (ar).cables (ar).cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tabs" => bases origin (ar).cables (ar).cells dir.entries
local notation3 (prettyPrint := false) "pp" => Directory.ISA.placement (readings mid) (loc).raw
local notation3 (prettyPrint := false) "lp" => Directory.ISA.placement (readings mid) (tabs).livePairs
local notation3 (prettyPrint := false) "prev" => routingExtension (task.extension raw team subtotal old) dir origin (ar).cables (ar).cells
local notation3 (prettyPrint := false) "ext" => signedProfileExtension task old dir origin (ar).cables (ar).cells raw team subtotal
  fresh profile.length gates outputs width off ell
local notation3 (prettyPrint := false) "copy" => padded (spelling (profile++DeclarationBits.spelling word) claims) pad
local notation3 (prettyPrint := false) "result" => Directory.ISA.publish mid a.frame a.next (dir.directory pp lp)

/-- The actual signed boot, geometry, scalar controls and attained directory
supply the raw guard on any header declaration. No execution of the group
scheduler is needed to obtain its input. -/
theorem signed_raw_writer_input
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k≤b) (hb : b≤w) (positive : 0<(ar).cells)
    (liveWidth : ∀ q, bits (live q)=dir.block) (bounds : dir.DestinationBounds) (fields : 0<dir.fields)
    (tail : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    {I : Type*} [Fintype I] {host : I → Fin (ar).cells} {id : I ↪ ℕ} {size : I → ℕ}
    (writer : SlottedWriter ar dir pp lp (B).layout pub mid a.next host id size)
    {field : Pins.ProcessorFields (B).layout}
    (boot : BootHeaderState field f ad packet pub copy z saved)
    (resident : ∀ j<a.next, start j=Pins.preparedMemory (B).layout guess saved (B).layout.count j)
    (installed : packet.extension=ext) (dst : f.dst=a.broadcastBase) (len : (copy).length=a.header)
    (after : BootPins pub f packet.extension copy result) (operands : (B).Fits w)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings start))
    (gapControl : ∀ i : Fin 28, readings start (control+i.val)=task.controls i.val)
    (placed : (loc).Image (readings start) dir.entries (readings mid)) (fit : (loc).Fits w (readings start))
    (span : a.next+7*dir.candidates≤origin) (controlLo : control+28≤(ar).header.header)
    (dimension : dir.teams=(B).layout.teams ∧ dir.processors=(B).layout.processors ∧
      dir.literal=(B).layout.literal ∧ dir.link=(B).layout.link)
    (room : Directory.ISA.wordBound (Directory.ISA.placementBound dir (tabs).privatePairs (tabs).livePairs (ar).cellStride)<2^w)
    (sh : (ar).header=geometryInputs fresh profile.length gates outputs width w (ar).header.d (ar).n (ar).header.blocks (ar).b (ar).h (ar).s)
    (two : 2≤(ar).header.d) (replay : (ar).ReplayRoom w a.frame)
    (count : f.teams=R+1) (teams : (ar).teams=R+1) (budget : (prev 0).val=X)
    (million : 1000000<2^w) (scaled : 1000000*X*(R+1)<2^w)
    (proc : 0<dir.processors)
    (rawSpace : 1000000*((ar).stop+3*dir.teams*(dir.processors*dir.literal))+2*(ar).stop<2^w)
    {α ξ : ℝ} {n link : ℕ} (route : Diagonal.RouteTableInputs ar dir α ξ n w a.frame link)
    (envelope : LabelIndex.wordEnvelope (ar).alphabet (Diagonal.ExternalSew.intercellWidth N cell+
      dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^w) :
    SignedPrep.PinnedRawInput («ar» := ar) (D:=dir) («pp» := pp) («lp» := lp) («pub» := pub) (slotted:=mid) (base:=a.next)
      f prev fresh gates outputs width off ell control profile claims pad word R X := by
  have base : (pub 0).val=a.frame := (B).frameBase_word _ operands
  have before := signed_profile_pins a u slot packet guess base boot resident dst len
  have low : a.frame+112 ≤ a.broadcastBase := by unfold StartupArena.broadcastBase StartupArena.dense; omega
  have throughHeader : a.broadcastBase+a.header ≤ a.next := by unfold StartupArena.next StartupArena.hbase StartupArena.ibase; omega
  have controls : control+8<2^w :=
    (by omega : control+8 < (ar).header.header).trans
      ((LocalRow.header_le_publicBase ar).trans_lt (by have order := (ar).writer_order; omega))
  obtain ⟨header,pointer,dirHead,_⟩ := signed_publication_fields task dir a u slot packet other old
    origin raw team subtotal fresh profile.length gates outputs width off ell (ar).cellStride guess installed controls
    (by omega : 1<2^w) bounds.fields replay.stopFit room operands boot resident
  have small : Directory.ISA.placementBound dir (tabs).privatePairs (tabs).livePairs (ar).cellStride < 2^w := by
    let v := Directory.ISA.placementBound dir (tabs).privatePairs (tabs).livePairs (ar).cellStride
    change 32*(v+1)^4 < 2^w at room
    nlinarith only [room,Nat.zero_le (v^4),Nat.zero_le (v^3),Nat.zero_le (v^2)]
  have nc : dir.candidates < 2^w := by dsimp only [Directory.ISA.placementBound] at small; omega
  have tFit : dir.teams ≤ 2^w := dimension.1 ▸ (operands (B).layout.teams (by simp [PacketOperands.values])).le
  have pFit : dir.processors ≤ 2^w := dimension.2.1 ▸ (operands (B).layout.processors (by simp [PacketOperands.values])).le
  have lit : dir.literal < 2^w := dimension.2.2.1 ▸ operands (B).layout.literal (by simp [PacketOperands.values])
  have nd : a.next < 2^w := by
    have o : origin ≤ control := by dsimp only [controlsBase,bases]; omega
    omega
  obtain ⟨_,demand⟩ := decoded_demand_header dir B (task.routeBank a.frame other) a.next origin (ar).cables (ar).cells
    start dimension operands nd fields (resident_frames a u slot packet guess base boot resident).1 (base ▸ dirHead)
  have border : origin+(ar).cables*3 ≤ (ar).publicBase := by
    have bound : origin+(ar).cables*3 ≤ control := by dsimp only [controlsBase,bases]; omega
    exact bound.trans ((Nat.le_add_right _ _).trans (controlLo.trans (LocalRow.header_le_publicBase ar)))
  rw [installed] at before after
  apply writer.signed_pinned_input task old dir fresh gates outputs width off ell raw team subtotal profile claims pad word R X
    origin a.next gap start mid N cell aux siteID edgeID portID F original live net ids wireFit hk hb positive liveWidth
    bounds fields tail before
  · simpa only [base] using after
  · exact img
  · simpa only [base] using header
  · exact demand
  · simpa only [base] using pointer
  · exact gapControl
  · rw [base]; omega
  · rw [base,dst]; exact low
  · rw [dst,len]; exact throughHeader
  · exact span
  · exact border
  · simpa only [base] using placed
  · simpa only [base] using fit
  · exact ⟨tFit,pFit,(by have h := bounds.fields; omega),lit,(by have h:=replay.stopFit; have h' := (ar).writer_order; dsimp only [CubeArena.Layout.stop] at h; omega),
      (by dsimp only [Directory.ISA.placementBound] at small; omega)⟩
  · exact (dir.directory_length_le ..).trans_lt nc
  · exact sh
  · omega
  · exact two
  · simpa only [base] using replay
  · exact count
  · exact teams
  · exact budget
  · exact million
  · exact scaled
  · exact proc
  · exact bounds.block
  · exact bounds.fields
  · exact rawSpace
  · apply (route.tables ..).1
  · exact envelope

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalSignedReferenceFrame
section


/-! # A single calibrated route layout for every exterior at the chosen declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Tally SharedRows PackedHistoryCircuit


variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (wire : WireLayout (R+1) r link) (ar : CubeArena.Layout) (D : Packing.Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (frame : ℕ) (header : List Bool) (len : header.length=wire.header)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
local notation "X" => HeaderExterior wire header
local notation "entries" => List.length (D.directory pp lp)
local notation "rows" => ar.sharedRows frame (Fin.val (Prod.fst decl)) entries
local notation "tab" => ar.table frame (entries+ar.header.d.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local notation "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "BF" u => G.transferFrame u wire.header (dst u)

variable (pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w) (mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior wire header → Fin (R+1) → Bank w) (mem : HeaderExterior wire header → Fin (R+1) → Memory w)
    (epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u))
    (published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2)
    (endReg : HeaderExterior wire header → Fin (R+1) → Bank w) (out : HeaderExterior wire header → Fin (R+1) → Memory w)
    (events : HeaderExterior wire header → Fin (R+1) → List (TeamRAM.Event w))
    (W : ∀ x u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub x u) (mac x u)
      (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u))

/-- One actual return on the reference exterior fixes link widths and both
relay loads. Every other exterior sharing this header installs its own native
writer without a further choice of wire layout. -/
noncomputable def PreparationFrame.ofReferenceWriters
    (empty : ∀ x u, (epoch x u).val.1.flatMap TeamRAM.Event.choices=[])
    (done : ∀ x u, ReturnedWriters ar D pp lp owner decl group (PL u) (W x u))
    {α ξ : ℝ} {n₀ : ℕ} (fit : Diagonal.RouteTableInputs ar D α ξ n₀ w frame link)
    (teams : R+1=ar.teams)
    {reference : Exterior R r link → Bool} {referencePub : Fin (R+1) → Arg → Word w}
    {referenceMem : Fin (R+1) → Memory w}
    (calibrated : SharedRoutePrepared G pin reference wire D pp lp owner ar.cellBank ar.cellStride tab row
      referencePub referenceMem dst ib hb sb guess)
    (base : ∀ x u, (pub x u 0).val=frame)
    (pointers : ∀ x u, TablePointers tab (readings (published x u).val.2.2))
    (sources : ∀ (x : X) u, ProfileRouteInputs (G.processorFields u pin x.val (ib u) (hb u) (sb u))
      (BF u) (pub x u) (guess u) (published x u).val.2.2)
    (inputRoom : ∀ (x : X) u, (G.processorFields u pin x.val (ib u) (hb u) (sb u)).header.length ≤ frame)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+(PL u).count ≤ ar.header.header)
    (frameFit : ∀ x u, (BF u).Fits w (pub x u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (key : I ↪ ℕ) (bits : I → ℕ)
    (placement : Packing.Directory.BankPlacement D pp lp I cell key bits) (bounds : D.DestinationBounds)
    (slabs : ∀ c, Packing.Directory.DataSlabs.size cell bits c ≤ ar.cellStride)
    (processors : D.processors=r) (literal : D.literal=G.program.length+t)
    (copied : ∀ x : X, ReturnedHeaders G pin x.val wire w) :
    PreparationFrame G wire ar decl header pin pub mac reg mem := by
  exact PreparationFrame.ofCompleteWriters G wire ar D pp lp owner decl group frame header len pin guess dst ib hb sb
    pub mac reg mem epoch published endReg out events W empty done teams fit.teams calibrated.widths
    (fit.tables pp lp).1 fit.ceiling calibrated.rowFit calibrated.capacity fit.frameBefore base pointers sources inputRoom
    subRoom frameFit cell key bits placement bounds slabs processors literal copied

/-- Physical addressing and memory readback of the selected writer on its
own exterior. The schedule includes exactly its epoch, directory publication
and ordered group scan. -/
structure PreparationFrame.WriterProjection (F : PreparationFrame G wire ar decl header pin pub mac reg mem) : Prop where
  table : F.tab=tab
  slot : F.row=row
  directory : F.dataDir=D
  privatePairs : F.privatePlacement=pp
  livePairs : F.livePlacement=lp
  owned : F.cellOwner=owner
  origin : F.origin=ar.cellBank
  stride : F.stride=ar.cellStride
  destination : F.destination=dst
  input : F.inputBase=ib
  column : F.columnBase=hb
  reference : F.referenceBase=sb
  guesses : F.guess=guess
  shared : F.rows=rows
  groupNumber : F.group=group
  anchor : F.anchor=0
  image : ∀ x u,F.source x u=readings (W x u).sharedInput
  stages : ∀ x u,F.schedule x u=SignedPrep.returnedSchedule (epoch x u) (published x u) (W x u)

set_option maxHeartbeats 1500000 in
/-- The actual reference-calibrated preparation exports the source memory,
schedule and every static field used by the later readback. No second
writer or new choice of a schedule is involved. -/
theorem PreparationFrame.reference_sources
    (empty : ∀ x u, (epoch x u).val.1.flatMap TeamRAM.Event.choices=[])
    (done : ∀ x u, ReturnedWriters ar D pp lp owner decl group (PL u) (W x u))
    {α ξ : ℝ} {n₀ : ℕ} (fit : Diagonal.RouteTableInputs ar D α ξ n₀ w frame link)
    (teams : R+1=ar.teams)
    {reference : Exterior R r link → Bool} {referencePub : Fin (R+1) → Arg → Word w}
    {referenceMem : Fin (R+1) → Memory w}
    (calibrated : SharedRoutePrepared G pin reference wire D pp lp owner ar.cellBank ar.cellStride tab row
      referencePub referenceMem dst ib hb sb guess)
    (base : ∀ x u, (pub x u 0).val=frame)
    (pointers : ∀ x u, TablePointers tab (readings (published x u).val.2.2))
    (sources : ∀ (x : X) u, ProfileRouteInputs (G.processorFields u pin x.val (ib u) (hb u) (sb u))
      (BF u) (pub x u) (guess u) (published x u).val.2.2)
    (inputRoom : ∀ (x : X) u, (G.processorFields u pin x.val (ib u) (hb u) (sb u)).header.length ≤ frame)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+(PL u).count ≤ ar.header.header)
    (frameFit : ∀ x u, (BF u).Fits w (pub x u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (key : I ↪ ℕ) (bits : I → ℕ)
    (placement : Packing.Directory.BankPlacement D pp lp I cell key bits) (bounds : D.DestinationBounds)
    (slabs : ∀ c, Packing.Directory.DataSlabs.size cell bits c ≤ ar.cellStride)
    (processors : D.processors=r) (literal : D.literal=G.program.length+t)
    (copied : ∀ x : X, ReturnedHeaders G pin x.val wire w) :
    let F := PreparationFrame.ofReferenceWriters G wire ar D pp lp owner decl group frame header len pin guess dst ib hb sb
      pub mac reg mem epoch published endReg out events W empty done fit teams calibrated base pointers sources inputRoom
      subRoom frameFit cell key bits placement bounds slabs processors literal copied
    PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb pub mac reg mem
      epoch published endReg out events W F := by
  intro F
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Compact.P130
section


-- ORIGINAL MODULE OAI.Fused.W0103
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveFinishReports
section
/-! # The joint native fiber of report choices and the common subtotal field -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse FiniteDiagonal.CellTrace

variable {l : ReportLayout} {w order : ℕ}

/-- A successful signed private call on the physically delivered report has
unit integer weight. The proof uses the actual count-and-use checker on the
original private/core wire assignment. -/
theorem AssignedCell.return_weight_one (s : AssignedCell l) (h : s.Passing w order)
    (stream : ℕ → Bool) (offset : ℕ) (t : List Bool × Bool)
    (ret : s.Returns w order (s.report.withTape stream offset) t) :
    s.augmented.weight (lookup (s.pre++(s.report.withTape stream offset).bits)) = 1 := by
  let r := s.report.withTape stream offset
  obtain ⟨_,outcome⟩ := s.native w order h
  have spell := ((outcome stream offset t).mp ret).1
  have len : s.pre.length=s.privateWires+s.boundary.length := by simp [AssignedCell.pre]
  have weights := checked_report_weight r s.initial s.pre s.bundles s.observations h.unsigned (len ▸ h.layout)
    (h.seen r.bits) h.core (by simpa only [r,ReportCell.withTape,tapeBundles_useCount] using h.uses) h.range h.fit
  dsimp only at weights
  rw [len] at weights
  exact weights.trans (ite_eq_left spell)

end DiagonalTallyCellReports

namespace RoutingISA.Evaluator.PositiveClaimCandidate

open VPVNP.BurstRAM TeamContraction.JointHeader CompactMachine CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube
open DiagonalTallyCellReports CellSparse
open scoped Classical

variable {axes box lanes selectors symbols w T n reserve groups cap dim width : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {p : PositiveFields reserve axes groups cap T dim width}
    (X : PositiveClaimCandidate id gen n w p)

/-- Source-level identification of one canonical prepared cell with its native
checker. The original private digits, delivered data and report bits are all
compared with the genuine positive prefix's bank. -/
structure CellSource (X : PositiveClaimCandidate id gen n w p)
    (c : (X.joined X.canonical (X.candidate X.canonical).1).Cell) where
  /-- Public dimensions and addresses of the original cell report. -/
  layout : ReportLayout
  /-- The directory and original core assignment before reports. -/
  assigned : AssignedCell layout
  /-- The native count-and-use choice stream. -/
  stream : ℕ → Bool
  /-- The cursor at this cell in its team’s report stream. -/
  offset : ℕ
  /-- The native auxiliary choice tape and terminal sign. -/
  residual : List Bool × Bool
  passing : assigned.Passing w n
  returned : assigned.Returns w n (assigned.report.withTape stream offset) residual
  directory : ((X.joined X.canonical (X.candidate X.canonical).1).cells c).directory=assigned.augmented
  privateBits : List.ofFn ((X.candidate X.canonical).2 c)=List.ofFn assigned.assignment
  external : ((X.joined X.canonical (X.candidate X.canonical).1).cells c).external=
    assigned.boundary++(assigned.report.withTape stream offset).bits

/-- The canonical private weight follows from the actual passing cell packets.
Neither a nonzero subtotal result nor any field value is assumed. -/
theorem canonicalCellWeight_one (sources : ∀ c, CellSource X c) : X.canonicalCellWeight = 1 := by
  apply Finset.prod_eq_one
  intro c _
  let H := sources c
  rw [H.directory,H.privateBits,H.external,← List.append_assoc]
  exact H.assigned.return_weight_one H.passing H.stream H.offset H.residual H.returned

variable {Source : Type*} (layout : Source → Fin T → ReportLayout)
    (ss : ∀ a u, List (AssignedCell (layout a u)))
    (pass : ∀ a u v, v ∈ ss a u → v.Passing w n)
    (candidate : ∀ a, ((u : Fin T) → ReportChoice w n (ss a u)) → PositiveClaimCandidate id gen n w p)
    (source : ∀ a z c, CellSource (candidate a z) c)

/-- At fixed routed, original private data, eliminate the actual report
assignments and residual choices of every team together with the shared claim.
The inverse reconstructs the one canonical family of true positive histories. -/
noncomputable def reportClaimEquiv :
    (Σ a : Source, Σ z : (u : Fin T) → ReportChoice w n (ss a u),
      {raw : Fin (T*dim*width) → Bool // let X := candidate a z
        positivePass (X.team raw) (X.joined raw) (X.candidate raw)}) ≃ Source := by
  let reports (a : Source) := fun u : Fin T => (reportChoice_unique (ss a u) (pass a u)).choose
  have ok (a : Source) (z : (u : Fin T) → ReportChoice w n (ss a u)) : (candidate a z).canonicalCellWeight ≠ 0 := by
    rw [(candidate a z).canonicalCellWeight_one (source a z)]
    decide
  refine { toFun := Sigma.fst
           invFun := fun a => ⟨a,reports a,(candidate a (reports a)).canonical,
             ((candidate a (reports a)).pass_iff (ok a _) _).mpr rfl⟩
           left_inv := ?_
           right_inv := fun _ => rfl }
  rintro ⟨a,z,raw,h⟩
  have same : z=reports a := funext fun u => (reportChoice_unique (ss a u) (pass a u)).choose_spec.2.2 (z u)
  subst z
  apply congrArg (Sigma.mk a)
  apply congrArg (Sigma.mk (reports a))
  exact Subtype.ext (((candidate a (reports a)).pass_iff (ok a _) _).mp h).symm

end RoutingISA.Evaluator.PositiveClaimCandidate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveOwnedReports
section
/-! # The real positive private weight on all physically received report assignments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.JoinedCells

open VPVNP.BurstRAM TeamContraction CompactMachine CellMacro.Generator DiagonalTallyCellReports CellSparse
open scoped Classical BigOperators

variable {T w n : ℕ} {gen : Fragment IO} {Prefix : Fin T → Type}
    {pub : Fin T → Arg → Word w} {mem : ∀ u, Prefix u → Memory w}
    {rows : ∀ u a, GeneratedCells gen n (pub u) (mem u a)} {pre : ∀ u, Prefix u}
    (J : JoinedCells pub mem rows pre) (z : J.Private)
    {layout : Fin T → ReportLayout} (ss : ∀ u, List (AssignedCell (layout u)))
    (r : ∀ u, ReportAssignments ((ss u).map AssignedCell.report))

/-- A physical bijection from all actual received owned rows to the joined
cell names, together with the contents supplied at each address. This is
only a comparison of typed directories and literal bits. -/
structure ReportImage where
  /-- Enumerate the cells in each physical report batch. -/
  number : (Σ u : Fin T, Fin (ss u).length) ≃ J.Cell
  directory : ∀ u i, (J.cells (number ⟨u,i⟩)).directory=((ss u).get i).augmented
  privateBits : ∀ u i, List.ofFn (z (number ⟨u,i⟩))=List.ofFn ((ss u).get i).assignment
  external : ∀ u i, (J.cells (number ⟨u,i⟩)).external=((ss u).get i).boundary++
    ((r u).val.get (Fin.cast (assignedRows_length (r u)).symm i)).bits

/-- Exact correspondence on an arbitrary received report, before the
shared subtotal check or the lead entry is evaluated. A malformed report
removes the term at its private native cell. -/
theorem privateWeight_reports (I : J.ReportImage z ss r) (ok : ∀ u s, s ∈ ss u → s.Passing w n) :
    J.privateWeight z ≠ 0 ↔ ∀ u, ∃ ts, BatchReturns w n (ss u) (r u).val ts := by
  have weight (u : Fin T) (i : Fin (ss u).length) :
      (J.cells (I.number ⟨u,i⟩)).directory.weight (lookup (List.ofFn (z (I.number ⟨u,i⟩))++
        (J.cells (I.number ⟨u,i⟩)).external))=
      ((ss u).get i).reportWeight ((r u).val.get (Fin.cast (assignedRows_length (r u)).symm i)) := by
    rw [I.directory,I.privateBits,I.external,← List.append_assoc]
    rfl
  unfold privateWeight
  rw [Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ,forall_const]
  constructor
  · intro h u
    apply (assignedRows_iff (ss u) (ok u) (r u)).mp
    intro i
    rw [← weight u i]
    exact h (I.number ⟨u,i⟩)
  · intro h c
    obtain ⟨⟨u,i⟩,rfl⟩ := I.number.surjective c
    rw [weight]
    exact (assignedRows_iff (ss u) (ok u) (r u)).mpr (h u) i

end RoutingISA.Evaluator.JoinedCells

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveReportClaimFiber
section
/-! # The simultaneous report and subtotal fiber on all unscreened native assignments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

variable {T w n : ℕ} {layout : Fin T → ReportLayout}

/-- Every count digit and use flag on the original frozen per-team rows,
with arbitrary proposed values. -/
abbrev NativeReports (ss : ∀ u, List (AssignedCell (layout u))) :=
  (u : Fin T) → ReportAssignments ((ss u).map AssignedCell.report)

/-- The one report family realized by the true fixed core's native returns. -/
noncomputable def canonicalReports (ss : ∀ u, List (AssignedCell (layout u)))
    (ok : ∀ u s, s ∈ ss u → s.Passing w n) : NativeReports ss :=
  fun u => (reportChoice_unique (ss u) (ok u)).choose.val.1

/-- This is an iff on arbitrary physical report data. It includes all cells,
including teams without any owned rows. -/
theorem nativeReports_iff (ss : ∀ u, List (AssignedCell (layout u)))
    (ok : ∀ u s, s ∈ ss u → s.Passing w n) (r : NativeReports ss) :
    (∀ u, ∃ ts, BatchReturns w n (ss u) (r u).val ts) ↔ r=canonicalReports ss ok := by
  constructor
  · intro returned
    funext u
    obtain ⟨ts,ret⟩ := returned u
    let z : ReportChoice w n (ss u) := ⟨(r u,ts),ret⟩
    exact congrArg (fun x : ReportChoice w n (ss u) => x.val.1)
      ((reportChoice_unique (ss u) (ok u)).choose_spec.2.2 z)
  · rintro rfl u
    let z := (reportChoice_unique (ss u) (ok u)).choose
    exact ⟨z.val.2,z.property⟩

end DiagonalTallyCellReports

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction TeamContraction.JointHeader CompactMachine CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube
open DiagonalTallyCellReports
open scoped BigOperators Classical

variable {axes box lanes selectors symbols T n w reserve groups cap dim width : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {p : PositiveFields reserve axes groups cap T dim width}

/-- Fixed public routing and one original private core, with all its physically
possible report and shared-claim bits. Native arithmetic receipts are required
only after the actual private checker accepts the reports. -/
structure NativeReportCandidate (id : TableEntry axes box lanes selectors symbols → ℕ)
    (gen : Fragment IO) (n w : ℕ) (p : PositiveFields reserve axes groups cap T dim width) where
  /-- The fixed native report layout at each team. -/
  layout : Fin T → ReportLayout
  /-- Original checked cells in native row order. -/
  assigned : ∀ u, List (AssignedCell (layout u))
  core : ∀ u s, s ∈ assigned u → s.Passing w n
  /-- Natural subtotals counted by the present physical owners. -/
  rows : Fin T → Fin dim → ℕ
  /-- The genuine positive machine at the proposed report and claim. -/
  team : NativeReports assigned → (Fin (T*dim*width) → Bool) → Fin T → PositiveTeam id gen n w
  /-- The actual global cell enumeration at those native prefixes. -/
  joined : ∀ r raw (a : (u : Fin T) → (team r raw u).Prefix),
    JoinedCells (fun u => (team r raw u).pub) (fun u => (team r raw u).postMemory) (fun u => (team r raw u).generated) a
  /-- Each team’s native preparation and the physical private choices. -/
  candidate : ∀ r raw, PositiveAssignment (team r raw) (joined r raw)
  /-- The genuine input bits at all the addressed private cells. -/
  image : ∀ r raw, (joined r raw (candidate r raw).1).ReportImage (candidate r raw).2 assigned r
  /-- Native selected operands at the accepted report bytes and arbitrary claim. -/
  input : ∀ raw u, let r := canonicalReports assigned core
    let S := team r raw u
    let a := (candidate r raw).1 u
    let mac := install gen n S.routines
    PositiveFields.FinishInput u rows width S.pub mac (cellBank S.pub mac a.2.val.2.1 a.2.val.2.2) a.2.val.2.2
      (p.withSubtotals raw).tallyWords
  widthFit : width ≤ w
  rowFit : ∀ u c, rows u c < 2^width
  sumFit : ∀ c, ∑ u,rows u c < 2^w

namespace NativeReportCandidate

variable (X : NativeReportCandidate id gen n w p)

/-- Specialize the native claim check to the actual passing report producer.
The private and public state are those from the same physical prefix. -/
noncomputable def atReports : PositiveClaimCandidate id gen n w p where
  rows := X.rows
  team := X.team (canonicalReports X.assigned X.core)
  joined := X.joined (canonicalReports X.assigned X.core)
  candidate := X.candidate (canonicalReports X.assigned X.core)
  input := X.input
  widthFit := X.widthFit
  rowFit := X.rowFit
  sumFit := X.sumFit

/-- The exact predicate used in the positive sum, on all raw report and
subtotal proposals, accepts precisely the two prescribed physical fields. -/
theorem pass_iff (r : NativeReports X.assigned) (raw : Fin (T*dim*width) → Bool) :
    positivePass (X.team r raw) (X.joined r raw) (X.candidate r raw) ↔
      r=canonicalReports X.assigned X.core ∧ raw=PositiveFields.canonicalSubtotals width X.rows := by
  have cells := ((X.joined r raw (X.candidate r raw).1).privateWeight_reports
    (X.candidate r raw).2 X.assigned r (X.image r raw) X.core).trans (nativeReports_iff X.assigned X.core r)
  constructor
  · rintro ⟨privateOK,tallies⟩
    have same := cells.mp privateOK
    subst r
    exact ⟨rfl,(X.atReports.tallyReturns_iff raw).mp tallies⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨cells.mpr rfl,(X.atReports.tallyReturns_iff _).mpr rfl⟩

/-- The true unscreened dependent sigma, filtered only by the original
native positive predicate, has exactly one element per routed passing
original private candidate. The inverse emits the actual native reports and
the physical owner rows' subtotal bits. -/
noncomputable def sourceEquiv {Source : Type*} (A : Source → NativeReportCandidate id gen n w p) :
    (Σ a : Source, Σ r : NativeReports (A a).assigned, {raw : Fin (T*dim*width) → Bool //
      positivePass ((A a).team r raw) ((A a).joined r raw) ((A a).candidate r raw)}) ≃ Source where
  toFun := Sigma.fst
  invFun a := ⟨a,canonicalReports (A a).assigned (A a).core,PositiveFields.canonicalSubtotals width (A a).rows,
    ((A a).pass_iff _ _).mpr ⟨rfl,rfl⟩⟩
  left_inv := by
    rintro ⟨a,r,raw,accepted⟩
    obtain ⟨rfl,rfl⟩ := ((A a).pass_iff r raw).mp accepted
    rfl
  right_inv _ := rfl

end NativeReportCandidate
end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveCoreReports
section
/-! # Report and subtotal choices before any original core is screened -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction TeamContraction.JointHeader CompactMachine CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube
open DiagonalTallyCellReports
open scoped BigOperators Classical

variable {axes box lanes selectors symbols T n w reserve groups cap dim width : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {p : PositiveFields reserve axes groups cap T dim width}

/-- Real preparation states and private input vectors of an arbitrary original
candidate, prior to checking the source's native guards. -/
structure UncheckedCandidate (id : TableEntry axes box lanes selectors symbols → ℕ)
    (gen : Fragment IO) (n w : ℕ) (T dim width : ℕ) where
  /-- Report layout at each current owner. -/
  layout : Fin T → ReportLayout
  /-- Physical cell directories and original raw input bits in report order. -/
  assigned : ∀ u, List (AssignedCell (layout u))
  /-- Native positive team at the proposed fields. -/
  team : NativeReports assigned → (Fin (T*dim*width) → Bool) → Fin T → PositiveTeam id gen n w
  /-- Native directories grouped under their real owners. -/
  joined : ∀ r raw (a : (u : Fin T) → (team r raw u).Prefix),
    JoinedCells (fun u => (team r raw u).pub) (fun u => (team r raw u).postMemory) (fun u => (team r raw u).generated) a
  /-- Actual pre-dispatch register state, full RAM and all original private bits. -/
  candidate : ∀ r raw, PositiveAssignment (team r raw) (joined r raw)
  /-- Addressed native reports read by every owned cell at every proposed field. -/
  image : ∀ r raw, (joined r raw (candidate r raw).1).ReportImage (candidate r raw).2 assigned r

namespace UncheckedCandidate

variable (X : UncheckedCandidate id gen n w T dim width)

/-- Data obtained from a successful original guard. The arithmetic allocator
starts only on its native report image. Its receipt comes from the genuine
selected-ID program on that post-builder state. -/
structure Completion (X : UncheckedCandidate id gen n w T dim width) (p : PositiveFields reserve axes groups cap T dim width) where
  core : ∀ u s, s ∈ X.assigned u → s.Passing w n
  /-- The original physical owners' parameter and scalar counts. -/
  rows : Fin T → Fin dim → ℕ
  /-- Selected native operands of the same guarded original source. -/
  input : ∀ raw u, let r := canonicalReports X.assigned core
    let S := X.team r raw u
    let a := (X.candidate r raw).1 u
    let mac := install gen n S.routines
    PositiveFields.FinishInput u rows width S.pub mac (cellBank S.pub mac a.2.val.2.1 a.2.val.2.2) a.2.val.2.2
      (p.withSubtotals raw).tallyWords
  widthFit : width ≤ w
  rowFit : ∀ u c, rows u c < 2^width
  sumFit : ∀ c, ∑ u,rows u c < 2^w

/-- Install the checked reports and physical row counts on the original
machine and the very same pre-dispatch bank. -/
def completed (h : X.Completion p) : NativeReportCandidate id gen n w p :=
  ⟨X.layout,X.assigned,h.core,h.rows,X.team,X.joined,X.candidate,X.image,h.input,h.widthFit,h.rowFit,h.sumFit⟩

/-- Eliminate the report and shared subtotal fields across *all* proposed
original source cores. Only the actual positive predicate occurs on the
physical side. The completed evaluator is used just on surviving cores. -/
noncomputable def guardedSourceEquiv {Source : Type*} (A : Source → UncheckedCandidate id gen n w T dim width)
    (fields : Source → PositiveFields reserve axes groups cap T dim width) (guard : Source → Prop)
    (read : ∀ a r raw, ((A a).joined r raw ((A a).candidate r raw).1).privateWeight ((A a).candidate r raw).2 ≠ 0 → guard a)
    (close : ∀ a,guard a → (A a).Completion (fields a)) :
    (Σ a : Source, Σ r : NativeReports (A a).assigned, {raw : Fin (T*dim*width) → Bool //
      positivePass ((A a).team r raw) ((A a).joined r raw) ((A a).candidate r raw)}) ≃ {a : Source // guard a} := by
  let checked (u : {a : Source // guard a}) := (A u.val).completed (close u.val u.property)
  let includeGuard : (Σ a : Source, Σ r : NativeReports (A a).assigned, {raw : Fin (T*dim*width) → Bool //
      positivePass ((A a).team r raw) ((A a).joined r raw) ((A a).candidate r raw)}) ≃
      (Σ u : {a : Source // guard a}, Σ r : NativeReports (checked u).assigned, {raw : Fin (T*dim*width) → Bool //
        positivePass ((checked u).team r raw) ((checked u).joined r raw) ((checked u).candidate r raw)}) :=
    { toFun := fun ⟨a,r,b,h⟩ => ⟨⟨a,read a r b h.1⟩,r,b,h⟩
      invFun := fun ⟨u,r,b,h⟩ => ⟨u.val,r,b,h⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  refine includeGuard.trans {
    toFun := Sigma.fst
    invFun := fun u => ⟨u,canonicalReports (checked u).assigned (checked u).core,
      PositiveFields.canonicalSubtotals width (checked u).rows,((checked u).pass_iff _ _).mpr ⟨rfl,rfl⟩⟩
    left_inv := ?_
    right_inv := fun _ => rfl }
  rintro ⟨u,r,raw,h⟩
  obtain ⟨rfl,rfl⟩ := ((checked u).pass_iff r raw).mp h
  rfl

end UncheckedCandidate
end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveCoreReadback
section
/-! # Exact readback on the genuine native memory of an initially unchecked assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.UncheckedCandidate

open VPVNP.BurstRAM TeamContraction.JointHeader DiagonalTallyCellReports CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube
open DiagonalResidueRAM
open scoped BigOperators Classical

variable {axes box lanes selectors symbols T n w reserve groups cap dim width : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {p : PositiveFields reserve axes groups cap T dim width}
    (X : UncheckedCandidate id gen n w T dim width) (H : X.Completion p)
    (r : NativeReports X.assigned) (raw : Fin (T*dim*width) → Bool)
    (ok : positivePass (X.team r raw) (X.joined r raw) (X.candidate r raw))

include H ok in
/-- On a physically accepted term each true private validator has positive
sign. In particular the integer factor of the joint private sum is exactly
one even if the subsequent lead coefficient is zero. -/
theorem Completion.privateWeight_one :
    (X.joined r raw (X.candidate r raw).1).privateWeight (X.candidate r raw).2=1 := by
  apply JoinedCells.privateWeight_one _ _ _ ok.1
  intro c
  let image := X.image r raw
  obtain ⟨⟨u,i⟩,rfl⟩ := image.number.surjective c
  rw [image.directory u i]
  exact (H.core u ((X.assigned u).get i) (List.get_mem _ _)).unsigned

/-- The actual `PositiveTeam.finish` on an arbitrary returning original
assignment has written the true source sums at its selected output address. -/
theorem Completion.finish_output (u : Fin T) (c : Fin dim) (j : ℕ) (hj : j<w) :
    let input := H.input raw u
    ((X.team r raw u).finish ((X.candidate r raw).1 u) (ok.2 u)).val.2.2
      (input.post.localBase+dim+T*dim+dim+dim+1+(c.val*w+j)) = word w (((∑ t,H.rows t c).testBit j).toNat) := by
  have same := (((X.completed H).pass_iff r raw).mp ok).1
  subst r
  exact (X.completed H).atReports.finish_output raw ok u c j hj

/-- Read the same physical bank in the typed tally order used by the true
lead reader. Physical owner rows need only agree with the original tally
after summation over their owners. -/
theorem Completion.tally_readback {parameters scalars B : ℕ}
    (tally : Diagonal.Tally (Fin T) (Fin parameters) (Fin scalars) B)
    (index : Fin (parameters+scalars) ≃ Fin dim) (ordered : ∀ i,(index i).val=i.val)
    (totals : ℕ) (u : Fin T) (base : (H.input raw u).post.localBase+dim+T*dim+dim+dim+1=totals)
    (original : ∀ c, ∑ t,H.rows t (index c)=∑ t,DiagonalTallyRAM.tallyRow tally t c)
    (c : Fin (parameters+scalars)) (j : ℕ) (hj : j<w) :
    ((X.team r raw u).finish ((X.candidate r raw).1 u) (ok.2 u)).val.2.2 (totals+(c.val*w+j)) =
      word w (((∑ t,DiagonalTallyRAM.tallyRow tally t c).testBit j).toNat) := by
  have h := Completion.finish_output X H r raw ok u (index c) j hj
  simpa only [base,ordered,original] using h

end RoutingISA.Evaluator.UncheckedCandidate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPreparedCandidate
section
/-! # Installing the original native prefix and private bits in the report and claim checks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction ProcessorSlots CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical

variable {R n w dim width axes b h K s : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    {X Raw Hist : Type} {Route : Hist → Type} {Bank : Hist → Type} {Report : (i : Raw) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (J : ∀ x (p : (u : Fin (R+1)) → (S x u).Prefix),
      JoinedCells (fun u => (S x u).pub) (fun u => (S x u).postMemory) (fun u => (S x u).generated) p)
local notation "Claim" => (Fin ((R+1)*dim*width) → Bool)
variable (prep : JointBeforeCells S ≃ PreparedFields Raw Hist (Fin ((R+1)*dim*width) → Bool) Route Report)
    (banks : ∀ f : PreparedFields Raw Hist (Fin ((R+1)*dim*width) → Bool) Route Report,
      (J (prep.symm f).1 (prep.symm f).2).Private ≃ Bank f.2.1)
    (i : Raw) (q : Hist) (v : Route q × Bank q) {layout : Fin (R+1) → ReportLayout}
    (assigned : ∀ u,List (AssignedCell (layout u))) (rmap : Report i q v.1 ≃ NativeReports assigned)

local notation3 (prettyPrint := false) "fields(" rr "," cc ")" =>
  (⟨i,q,v.1,cc,rmap.symm rr⟩ : PreparedFields Raw Hist (Fin ((R+1)*dim*width) → Bool) Route Report)
local notation3 (prettyPrint := false) "prefix(" rr "," cc ")" => prep.symm fields(rr,cc)

/-- At every report and shared subtotal proposal, the genuine call row reads
the corresponding registered bits from the restored native private bank. -/
abbrev PreparedReportImage :=
  ∀ (rr : NativeReports assigned) (cc : Fin ((R+1)*dim*width) → Bool),
    (J (prefix(rr,cc)).1 (prefix(rr,cc)).2).ReportImage ((banks fields(rr,cc)).symm v.2) assigned rr

/-- The unchecked candidate uses the actual shared exterior, each physical
team's original full return, and that prefix's addressed private core. -/
noncomputable def preparedUnchecked (image : PreparedReportImage S J prep banks i q v assigned rmap) :
    UncheckedCandidate id gen n w (R+1) dim width where
  layout := layout
  assigned := assigned
  team rr cc := S (prefix(rr,cc)).1
  joined rr cc := J (prefix(rr,cc)).1
  candidate rr cc := sourceCandidate S J prep banks i q v (rmap.symm rr) cc
  image := image

/-- The renaming of true owned report rows preserves the complete original
positive predicate on each proposal. No returning finish or report values
are assumed in this transport. -/
noncomputable def preparedReportsEquiv (image : PreparedReportImage S J prep banks i q v assigned rmap) :
    let A := preparedUnchecked S J prep banks i q v assigned rmap image
    (Σ r : Report i q v.1, {c : Claim // sourcePass S J prep banks i q v r c}) ≃
      Σ rr : NativeReports assigned, {c : Claim // positivePass (A.team rr c) (A.joined rr c) (A.candidate rr c)} :=
  Equiv.sigmaCongrLeft' (β:=fun r => {c : Claim // sourcePass S J prep banks i q v r c}) rmap

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPreparedOwnedJoin
section
/-! # The actual shared dispatch on a decoded pre-call prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PreparedOwned

open TeamContraction TeamContraction.ProcessorSlots CellDispatch CellMacro.Generator BorderVNP.Cube
open scoped Classical

variable {R n w axes b h K s : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    {X Raw Hist Claim : Type} {Route : Hist → Type}
    {Report : (i : Raw) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (prep : JointBeforeCells S ≃ PreparedFields Raw Hist Claim Route Report)
    (cells : Hist → ℕ) (owner : (q : Hist) → Route q → Fin (cells q) → Fin (R+1))
    (base : PreparedFields Raw Hist Claim Route Report → Fin (R+1) → ℕ)
    (table : ∀ (f : PreparedFields Raw Hist Claim Route Report) u,
      let z := prep.symm f
      OwnerTable (S z.1 u).pub ((S z.1 u).postMemory (z.2 u)) ⟨u.val,base f u,cells f.2.1⟩
        (PositiveTeam.ownerWord (owner f.2.1 f.2.2.1)))

local notation "Fields" => PreparedFields Raw Hist Claim Route Report

/-- The dispatch indexed by its actual public prefix. Its row order and
private call memory are obtained from the teams' true returns. -/
abbrev At (z : JointBeforeCells S) :=
  JoinedCells (fun u => (S z.1 u).pub) (fun u => (S z.1 u).postMemory) (fun u => (S z.1 u).generated) z.2

/-- The same dispatch, first built on the real native prefix recovered by
the inverse decoder. Its cells and owners already have their bounds and
identities from the decoded public history and route. -/
noncomputable def observed (f : Fields) : At S (prep.symm f) :=
  PositiveTeam.joinOwnedRows (S (prep.symm f).1) (prep.symm f).2 (owner f.2.1 f.2.2.1) (base f) (table f)

/-- Join an arbitrary returning exterior and complete preparation tuple
before extending it with any private bank. The attained history supplies
the number of cells, and the route supplies the owner column. -/
noncomputable def join (x : X) (p : (u : Fin (R+1)) → (S x u).Prefix) : At S ⟨x,p⟩ :=
  (Equiv.piCongrLeft' (At S) prep).symm (observed S prep cells owner base table) ⟨x,p⟩

/-- Restoring any full set of prepared fields gives the very dispatch
originally built on that state's physical owner table. -/
theorem join_symm (f : Fields) :
    join S prep cells owner base table (prep.symm f).1 (prep.symm f).2 = observed S prep cells owner base table f :=
  congrFun ((Equiv.piCongrLeft' (At S) prep).apply_symm_apply (observed S prep cells owner base table)) f

local notation3 (prettyPrint := false) "restored(" f ")" =>
  join S prep cells owner base table (prep.symm f).1 (prep.symm f).2

/-- Restore the global ordinal of a cell on this particular decoded history. -/
noncomputable def cellIndex (f : Fields) : Fin (cells f.2.1) ≃ (restored(f)).Cell :=
  Equiv.cast (congrArg JoinedCells.Cell (join_symm S prep cells owner base table f)).symm

/-- Both the route owner and its true native generated cell are in the
original ordinal of this history. Different prefixes may have different
cell counts, owners and private wire widths. -/
theorem cellIndex_read (f : Fields) (c : Fin (cells f.2.1)) :
    let z := prep.symm f
    let j := cellIndex S prep cells owner base table f c
    let u := owner f.2.1 f.2.2.1 c
    (restored(f)).owner j = u ∧ (restored(f)).cells j = ((S z.1 u).generated (z.2 u)).cell c.val := by
  let keep (A B : At S (prep.symm f)) (eqn : A=B) (v : B.Cell) :
      let j := Equiv.cast (congrArg JoinedCells.Cell eqn).symm v
      A.owner j=B.owner v ∧ A.cells j=B.cells v := by
    subst B
    exact ⟨rfl,rfl⟩
  exact keep _ _ (join_symm S prep cells owner base table f) c

variable (size : ∀ q, Fin (cells q) → ℕ)
    (width : ∀ (f : PreparedFields Raw Hist Claim Route Report) (c : Fin (cells f.2.1)), let z := prep.symm f
      let u := owner f.2.1 f.2.2.1 c
      (((S z.1 u).generated (z.2 u)).cell c.val).privateWires=size f.2.1 c)

/-- The bank of the real dispatched owner vectors, at the independent private
size of each cell of the public history. The prefix has already been joined
when the later private bits are chosen. -/
noncomputable def bank (f : Fields) : (restored(f)).Private ≃ ((c : Fin (cells f.2.1)) → Fin (size f.2.1 c) → Bool) :=
  let eqn := join_symm S prep cells owner base table f
  (Equiv.cast (congrArg JoinedCells.Private eqn)).trans
    ((observed S prep cells owner base table f).bankEquiv (Equiv.refl _) (size f.2.1) (width f))

private theorem castPrivate_read {z : JointBeforeCells S} {A B : At S z}
    (same : A=B) (p : B.Private) (c : B.Cell) :
    List.ofFn (((Equiv.cast (congrArg JoinedCells.Private same)).symm p)
      (Equiv.cast (congrArg JoinedCells.Cell same).symm c)) = List.ofFn (p c) := by
  subst B
  rfl

/-- The inverse bank map places every digit of its source cell verbatim in
the actual private-call vector at the restored cell ordinal. -/
theorem bank_symm_bits (f : Fields) (raw : (c : Fin (cells f.2.1)) → Fin (size f.2.1 c) → Bool) (c : Fin (cells f.2.1)) :
    List.ofFn ((bank S prep cells owner base table size width f).symm raw
      (cellIndex S prep cells owner base table f c)) = List.ofFn (raw c) := by
  let J := observed S prep cells owner base table f
  let e := J.bankEquiv (Equiv.refl _) (size f.2.1) (width f)
  refine (castPrivate_read S (join_symm S prep cells owner base table f) (e.symm raw) c).trans ?_
  have digits : e.symm raw c = raw c ∘ Fin.cast (width f c) := by
    funext j
    have seen := J.bankEquiv_read (Equiv.refl _) (size f.2.1) (width f) (e.symm raw) c j
    change e (e.symm raw) c (Fin.cast (width f c) j)=e.symm raw c j at seen
    exact seen.symm.trans (congrFun (congrFun (e.apply_symm_apply raw) c) _)
  rw [digits]
  have ofCast {m n : ℕ} (h : m=n) (v : Fin n → Bool) : List.ofFn (v ∘ Fin.cast h)=List.ofFn v := by
    subst n
    rfl
  exact ofCast (width f c) (raw c)

/-- The signed product of the private checks is the product over the
decoded history's actual dispatch. This holds on every proposed bank,
even when a check rejects it. -/
theorem bank_symm_weight (f : Fields) (raw : (c : Fin (cells f.2.1)) → Fin (size f.2.1 c) → Bool) :
    let J := observed S prep cells owner base table f
    (restored(f)).privateWeight ((bank S prep cells owner base table size width f).symm raw) =
      J.privateWeight ((J.bankEquiv (Equiv.refl _) (size f.2.1) (width f)).symm raw) := by
  let keep (A B : At S (prep.symm f)) (eqn : A=B) (v : B.Private) :
      A.privateWeight ((Equiv.cast (congrArg JoinedCells.Private eqn)).symm v) = B.privateWeight v := by
    subst B
    rfl
  exact keep _ _ (join_symm S prep cells owner base table f) _

open DiagonalTallyCellReports

/-- Any actual comparison of the received owner reports on the source-indexed
dispatch supplies the report image on the unmodified native pre-call prefix.
Its private vector is the inverse image of the very same bank. -/
noncomputable def reportImage (f : Fields) (raw : (c : Fin (cells f.2.1)) → Fin (size f.2.1 c) → Bool)
    {layout : Fin (R+1) → ReportLayout} (ss : ∀ u, List (AssignedCell (layout u)))
    (rr : ∀ u, ReportAssignments ((ss u).map AssignedCell.report)) :
    let J := observed S prep cells owner base table f
    J.ReportImage ((J.bankEquiv (Equiv.refl _) (size f.2.1) (width f)).symm raw) ss rr →
    (restored(f)).ReportImage ((bank S prep cells owner base table size width f).symm raw) ss rr := by
  intro J image
  let keep (A B : At S (prep.symm f)) (eqn : A=B) (v : B.Private) (view : B.ReportImage v ss rr) :
      A.ReportImage ((Equiv.cast (congrArg JoinedCells.Private eqn)).symm v) ss rr := by
    subst B
    exact view
  exact keep _ J (join_symm S prep cells owner base table f) _ image

end RoutingISA.Evaluator.PreparedOwned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPreparedOwnerTableBase
section
/-! # The owned report table at the common address of the actual prepared prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PreparedOwned

open TeamContraction TeamContraction.ProcessorSlots CellDispatch CellMacro.Generator BorderVNP.Cube
open scoped Classical

variable {R n w axes b h K s : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    {X Raw Hist Claim : Type} {Route : Hist → Type}
    {Report : (i : Raw) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (prep : JointBeforeCells S ≃ PreparedFields Raw Hist Claim Route Report)
    (cells : Hist → ℕ) (owner : (q : Hist) → Route q → Fin (cells q) → Fin (R+1))

local notation "Fields" => PreparedFields Raw Hist Claim Route Report

/-- Every field and team sees the routed owner table at its actual
post-call memory, beginning at the given physical directory address. -/
def OwnerTablesAt (base : Fields → Fin (R+1) → ℕ) : Prop :=
  ∀ (f : Fields) u, let z := prep.symm f
    OwnerTable (S z.1 u).pub ((S z.1 u).postMemory (z.2 u))
      ⟨u.val,base f u,cells f.2.1⟩ (PositiveTeam.ownerWord (owner f.2.1 f.2.2.1))

/-- Package the common allocated address with the rows already read at
that address. Its proof is the table argument of the prepared column. -/
def certifiedTableBase (address : ℕ) (observed : OwnerTablesAt S prep cells owner (fun _ _ => address)) :
    {base : Fields → Fin (R+1) → ℕ // OwnerTablesAt S prep cells owner base} :=
  ⟨fun _ _ => address, observed⟩

/-- All actual fields and teams use exactly the supplied directory address. -/
theorem certifiedTableBase_address (address : ℕ)
    (observed : OwnerTablesAt S prep cells owner (fun _ _ => address)) (f : Fields) (u : Fin (R+1)) :
    (certifiedTableBase S prep cells owner address observed).val f u = address := rfl

end RoutingISA.Evaluator.PreparedOwned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAcceptedGuardedCores
section
/-! # Recovering the guarded original core from an entire positive execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction ProcessorSlots TeamContraction.JointHeader DiagonalTallyCellReports
open CellMacro.Generator BorderVNP.Cube
open scoped Classical

variable {R n w axes b h K s dim width : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    {X Raw Hist : Type} {Route : Hist → Type} {Bank : Hist → Type} {Report : (i : Raw) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (J : ∀ x (p : (u : Fin (R+1)) → (S x u).Prefix),
      JoinedCells (fun u => (S x u).pub) (fun u => (S x u).postMemory) (fun u => (S x u).generated) p)
    (prep : JointBeforeCells S ≃ PreparedFields Raw Hist (Fin ((R+1)*dim*width) → Bool) Route Report)
    (banks : ∀ f : PreparedFields Raw Hist (Fin ((R+1)*dim*width) → Bool) Route Report,
      (J (prep.symm f).1 (prep.symm f).2).Private ≃ Bank f.2.1)

local notation "Claim" => Fin ((R+1)*dim*width) → Bool

/-- The physical report-row numbering and observed cell bank for an arbitrary
proposed original core, before screening the reports or the subtotal word. -/
structure PreparedCellRows (i : Raw) (q : Hist) (v : Route q × Bank q) where
  /-- Layout at the team that actually receives the cell. -/
  layout : Fin (R+1) → ReportLayout
  /-- Ordered cell directory of each receiving team. -/
  cells : ∀ u, List (AssignedCell (layout u))
  /-- Physical report digits in the order of these cell rows. -/
  order : Report i q v.1 ≃ NativeReports cells
  /-- On every proposal the same pre-call RAM and private bits supply these rows. -/
  read : PreparedReportImage S J prep banks i q v cells order

section
variable {S J prep banks} {i : Raw} {q : Hist} {v : Route q × Bank q}

/-- The unchecked native execution built from this addressed report directory. -/
noncomputable abbrev PreparedCellRows.candidate (P : PreparedCellRows S J prep banks i q v) :=
  preparedUnchecked S J prep banks i q v P.cells P.order P.read

end

variable (rows : ∀ i q v, PreparedCellRows S J prep banks i q v)

variable {reserve groups cap : ℕ}
    (header : Raw → (q : Hist) → Route q × Bank q → PositiveFields reserve axes groups cap (R+1) dim width)
    (guard : Raw → (q : Hist) → Route q × Bank q → Prop)
    (sound : ∀ i q v r c, let A := (rows i q v).candidate
      (A.joined r c (A.candidate r c).1).privateWeight (A.candidate r c).2 ≠ 0 → guard i q v)
    (complete : ∀ i q v, guard i q v → ((rows i q v).candidate).Completion (header i q v))

/-- Decode the actual shared exterior and all native histories, transport the original
private banks, then check every proposed report and every subtotal. The resulting
fiber retains each guarded original core exactly once, including cores whose
later residue entry evaluates to zero. -/
noncomputable def acceptedGuardedEquiv :
    AcceptedExterior S J ≃ (Σ i : Raw, Σ q : Hist, {v : Route q × Bank q // guard i q v}) := by
  refine (acceptedPrefixBankEquiv S J prep banks).trans (Equiv.sigmaCongrRight fun i =>
    Equiv.sigmaCongrRight fun q => ?_)
  let proposals := Equiv.sigmaCongrRight fun v : Route q × Bank q =>
    preparedReportsEquiv S J prep banks i q v (rows i q v).cells (rows i q v).order (rows i q v).read
  exact proposals.trans (UncheckedCandidate.guardedSourceEquiv (fun v => (rows i q v).candidate)
    (header i q) (guard i q) (sound i q) (complete i q))

include sound complete in
/-- The raw pin, history, source route and original private bank are the ones obtained
before the guessed checks; eliminating reports changes none of these coordinates. -/
theorem acceptedGuardedEquiv_read (a : AcceptedExterior S J) :
    let old := acceptedPrefixBankEquiv S J prep banks a
    let decoded := acceptedGuardedEquiv S J prep banks rows header guard sound complete a
    (⟨decoded.1,decoded.2.1,decoded.2.2.val⟩ : Σ _ : Raw, Σ q : Hist, Route q × Bank q) =
      ⟨old.1,old.2.1,old.2.2.1⟩ := rfl


/-- Reconstruct the full physical positive assignment for a guarded source.
This emits the actual canonical report digits and the row subtotals checked
by each team at its own finishing addresses. -/
noncomputable def restoreGuarded (i : Raw) (q : Hist) (v : Route q × Bank q) (hv : guard i q v) :
    AcceptedExterior S J := by
  let A := (rows i q v).candidate
  let H := complete i q v hv
  let rr := canonicalReports A.assigned H.core
  let c := PositiveFields.canonicalSubtotals width H.rows
  let fields : PreparedFields Raw Hist Claim Route Report := ⟨i,q,v.1,c,(rows i q v).order.symm rr⟩
  exact ⟨(prep.symm fields).1,⟨A.candidate rr c,
    ((A.completed H).pass_iff rr c).mpr ⟨rfl,rfl⟩⟩⟩

/-- The inverse inserts the original private bank into the jointly prepared
prefix. In particular all later reads are from the very same execution that
appears in the integer sum. -/
theorem acceptedGuardedEquiv_symm (i : Raw) (q : Hist) (v : Route q × Bank q) (hv : guard i q v) :
    (acceptedGuardedEquiv S J prep banks rows header guard sound complete).symm ⟨i,q,v,hv⟩ =
      restoreGuarded S J prep banks rows header guard complete i q v hv := rfl

include sound complete in
/-- On a complete accepted execution the product of the signed private
validator returns is one, even when the lead residue computation vanishes. -/
theorem acceptedGuarded_privateWeight (a : AcceptedExterior S J) :
    (J a.1 a.2.val.1).privateWeight a.2.val.2 = 1 := by
  obtain ⟨⟨i,q,v,hv⟩,rfl⟩ := (acceptedGuardedEquiv S J prep banks rows header guard sound complete).symm.surjective a
  rw [acceptedGuardedEquiv_symm]
  let A := (rows i q v).candidate
  let H := complete i q v hv
  let rr := canonicalReports A.assigned H.core
  let c := PositiveFields.canonicalSubtotals width H.rows
  exact UncheckedCandidate.Completion.privateWeight_one A H rr c (((A.completed H).pass_iff rr c).mpr ⟨rfl,rfl⟩)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPreparedOwnedReportRows
section
/-! # Report rows on the private bank of the decoded owned dispatch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PreparedOwned

open TeamContraction TeamContraction.ProcessorSlots CellDispatch CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical

variable {R n w axes b h K s dim digits : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    {X Raw Hist : Type} {Route : Hist → Type}
    {Report : (i : Raw) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (prep : JointBeforeCells S ≃ PreparedFields Raw Hist (Fin ((R+1)*dim*digits) → Bool) Route Report)
    (cells : Hist → ℕ) (owner : (q : Hist) → Route q → Fin (cells q) → Fin (R+1))
    (base : PreparedFields Raw Hist (Fin ((R+1)*dim*digits) → Bool) Route Report → Fin (R+1) → ℕ)
    (table : ∀ (f : PreparedFields Raw Hist (Fin ((R+1)*dim*digits) → Bool) Route Report) u,
      let z := prep.symm f
      OwnerTable (S z.1 u).pub ((S z.1 u).postMemory (z.2 u)) ⟨u.val,base f u,cells f.2.1⟩
        (PositiveTeam.ownerWord (owner f.2.1 f.2.2.1)))
    (size : ∀ q, Fin (cells q) → ℕ)
    (width : ∀ (f : PreparedFields Raw Hist (Fin ((R+1)*dim*digits) → Bool) Route Report) (c : Fin (cells f.2.1)),
      let z := prep.symm f
      let u := owner f.2.1 f.2.2.1 c
      (((S z.1 u).generated (z.2 u)).cell c.val).privateWires=size f.2.1 c)

local notation "Fields" => PreparedFields Raw Hist (Fin ((R+1)*dim*digits) → Bool) Route Report
local notation3 (prettyPrint := false) "J₀" => join S prep cells owner base table
local notation3 (prettyPrint := false) "B₀" => bank S prep cells owner base table size width
local notation3 (prettyPrint := false) "J(" f ")" => observed S prep cells owner base table f

variable (i : Raw) (q : Hist) (v : Route q × ((c : Fin (cells q)) → Fin (size q c) → Bool))
    (layout : Fin (R+1) → ReportLayout) (ss : ∀ u,List (AssignedCell (layout u)))
    (order : Report i q v.1 ≃ NativeReports ss)

/-- Install a received source directory on the public join, using the actual
owner-dispatched sparse call at each report and subtotal proposal. -/
noncomputable def cellRows
    (observedRows : ∀ (rr : NativeReports ss) (cc : Fin ((R+1)*dim*digits) → Bool),
      let f : Fields := ⟨i,q,v.1,cc,order.symm rr⟩
      (J(f)).ReportImage (((J(f)).bankEquiv (Equiv.refl _) (size q) (width f)).symm v.2) ss rr) :
    PreparedCellRows (Bank := fun z => (c : Fin (cells z)) → Fin (size z c) → Bool) S J₀ prep B₀ i q v where
  layout := layout
  cells := ss
  order := order
  read rr cc := reportImage S prep cells owner base table size width ⟨i,q,v.1,cc,order.symm rr⟩ v.2 ss rr (observedRows rr cc)

end RoutingISA.Evaluator.PreparedOwned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPreparedColumnFiber
section
/-! # The live column on the original exterior and the decoded guarded paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueIndex TeamContraction ProcessorSlots TeamContraction.JointHeader
open RoutingISA RoutingISA.Evaluator CellMacro.Generator BorderVNP.Cube
open scoped Classical BigOperators

variable {F : Type} [Field F] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity F D m}
    {aux : ι → F} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField G aux q k s ord} {chart : AdvisedBranch C} [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pin exp : ℕ} (reader : ChosenReader chart (R+1) r mult tally w pin)

local notation "pdim" => pairedTableParameters (k+1) s
local notation "Idx" => Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin pdim) (chart.pinRadius (R+1) r)

variable {axes box lanes sel sym n dim width : ℕ} {id : TableEntry axes box lanes sel sym → ℕ} {gen : Fragment IO}
    {X Hist : Type} [Fintype X] [Fintype Hist] {Route : Hist → Type} {Bank : Hist → Type}
    {Report : (i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (J : ∀ x (p : (u : Fin (R+1)) → (S x u).Prefix),
      JoinedCells (fun u => (S x u).pub) (fun u => (S x u).postMemory) (fun u => (S x u).generated) p)
    (prep : JointBeforeCells S ≃ PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*dim*width) → Bool) Route Report)
    (banks : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*dim*width) → Bool) Route Report, (J (prep.symm f).1 (prep.symm f).2).Private ≃ Bank f.2.1)
    (rows : ∀ i z v, PreparedCellRows S J prep banks i z v)

variable {reserve groups cap : ℕ}
    (header : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (z : Hist) → Route z × Bank z → PositiveFields reserve axes groups cap (R+1) dim width)
    (guard : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (z : Hist) → Route z × Bank z → Prop)
    (sound : ∀ i z v rr c, let A := (rows i z v).candidate
      (A.joined rr c (A.candidate rr c).1).privateWeight (A.candidate rr c).2 ≠ 0 → guard i z v)
    (complete : ∀ i z v, guard i z v → ((rows i z v).candidate).Completion (header i z v))
    {Term : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Hist → Type}
    [∀ i z, Fintype (Term i z)]
    (decode : ∀ i z, {v : Route z × Bank z // guard i z v} ≃ Term i z)
    (assigned : ∀ i, (Σ z, Term i z) → Tally (Fin (R+1)) (Fin (pairedTableParameters (k+1) s)) (G.Entry ⊕ ι) exp)

local notation3 (prettyPrint := false) "restored(" i "," z "," v "," hv ")" =>
  restoreGuarded S J prep banks rows header guard complete i z v hv

set_option maxHeartbeats 1200000 in
/-- Combine the actual supported execution, its physical report checks and
the original per-history path decoders. Readback is needed only on canonical
inverse paths. The result handles every complete execution, including every
zero-valued matrix entry, with the original team numbers and reader input. -/
noncomputable def NativeColumnFiber.ofPrepared (j : Idx)
    (teamAt : ∀ i z v (hv : guard i z v) u, let a := restored(i,z,v,hv)
      ((S a.1 u).finish (a.2.val.1 u) (a.2.property.2 u)).val.2.2 ((S a.1 u).pub 0).val = u.val)
    (imageAt : ∀ i z v (hv : guard i z v), let a := restored(i,z,v,hv)
      let term := assigned i ⟨z,decode i z ⟨v,hv⟩⟩
      ReaderImage reader (S a.1 0).pub ((S a.1 0).finish (a.2.val.1 0) (a.2.property.2 0)).val.2.2 i
        ((boxPinCodec pdim reader.rankFits reader.boxFits).encode j) term.exponents (fun l => ∑ u,term.counts u l)) :
    NativeColumnFiber reader S J (fun i => Σ z, Term i z) assigned j := by
  let accepted := acceptedGuardedEquiv S J prep banks rows header guard sound complete
  let term := Equiv.sigmaCongrRight fun i => Equiv.sigmaCongrRight (decode i)
  refine ⟨accepted.trans term,acceptedGuarded_privateWeight S J prep banks rows header guard sound complete,?_,?_⟩
  · intro a u
    let z := accepted a
    have back : accepted.symm z=a := accepted.symm_apply_apply a
    rw [←back]
    exact teamAt z.1 z.2.1 z.2.2.val z.2.2.property u
  · intro a
    let z := accepted a
    let t := assigned z.1 ⟨z.2.1,decode z.1 z.2.1 z.2.2⟩
    let goal (a' : AcceptedExterior S J) := ReaderImage reader (S a'.1 0).pub
      ((S a'.1 0).finish (a'.2.val.1 0) (a'.2.property.2 0)).val.2.2 z.1
      ((boxPinCodec pdim reader.rankFits reader.boxFits).encode j) t.exponents (fun l => ∑ u,t.counts u l)
    change goal a
    exact Eq.mp (congrArg goal (accepted.symm_apply_apply a)) (imageAt z.1 z.2.1 z.2.2.val z.2.2.property)

end Diagonal

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0126
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalReachedReportCells
section
/-! # Native sparse argument inputs before the report continuation

The fitted cells on the reached task producer supply the sparse input
for the inverse private-report construction. Their rank, descriptor and
bound conditions describe physical rows on the genuine emitted memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {w n : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    {Site : Type}

set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before raw (R).cells
local notation "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a f orig data i.val)
local notation "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local notation "field" => SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local notation "os" => fun i => field (idx i)
local notation "sl" => batchLayout a frame ctl num
local notation "task" => fun i => ((os) i).typed sl (src i).typed
local notation "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

/-- Native row numbering, packed records, word extents and private call budgets
on one actual sparse task image. -/
structure ReachedReportCells (description : ℕ) : Prop where
  ownerOrder : ∀ i, (row i).number.val=idx i.val
  rank : ∀ c c' : Fin (R).cells, c<c' → raw ((R).sorted+(R).padded+((R).stops+c.val)) <
      raw ((R).sorted+(R).padded+c'.val)
  publicEnd : ∀ c < (R).cells, (patch.placed c).publicBase+((patch.placed c).parts.flatMap Part.publicBuffer).length ≤ (R).sorted
  geometry : ∀ c < (R).cells, patch.geometry c=(patch.placed c).publicBase+
      ((prefixParts (patch.placed c)).flatMap Part.publicBuffer).length
  originals : ∀ c < (R).cells, ∀ j, Sum.inr j ∈ (patch.placed c).boxes →
      (R).sorted+(R).padded≤(patch.placed c).slot j ∧ (patch.placed c).slot j+description≤a.fragments.external ∧
      (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors j)).length≤description
  sup : ∀ c < (R).cells, ((patch.extra c).flatMap record).length ≤ (R).stride
  stored : ∀ i < num, MergeFields (src i) (R).tasks (R).four i patch.built
  sizes : ∀ i < num, ((task) i).cell.payload.length≤a.p.scratchStride ∧ (((task) i).cell.burst w).length≤a.p.burstStride
  paid : ∀ c < (R).cells, (R).owner raw c=(R).team →
      (CompactFrame.pack w (Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes)).length ≤ TeamScales.width n (1/2) ∧
      ((logical) c).directory.ProfileWidths ∧ SparseExterior.clock w ((logical) c).directory ((logical) c).privateWires (field c).field ≤ n^25

/-- Build the sparse source on this reached typed image before running the
last three argument programs. -/
theorem ReachedReportCells.sparseInput {description u v k : ℕ}
    (facts : ReachedReportCells (n:=n) e patch row description) {pub : Arg → Word w}
    (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (place : a.SparsePlacement frame ctl) (geo : SparseGeometry a f offsets ctl)
    (limit : a.endAddress w u v k<2^w) (fp : (pub 0).val=frame)
    (word : readings orig (frame+30)=w) (controls : ∀ i : Fin 37, readings orig (ctl+i.val)=a.controls i.val)
    (fields : (R).toLayout.Fields raw) : Nonempty (SparseCallInput pub patch.built) := by
  obtain ⟨arg,_⟩ := e.signed_call_input mac s patch row place geo limit fp word controls fields facts.ownerOrder
    facts.rank facts.publicEnd facts.geometry description facts.originals facts.sup facts.stored facts.sizes facts.paid
  exact ⟨arg⟩

end RoutingISA.FragmentRows


namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM ScheduleClock FragmentRows SignedTaskArena

variable {w n u v k ctl team offsets live ports : ℕ} {Site : Type} (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (a : SignedTaskArena.Layout)

local notation "head" => readings pub 0
local notation "mem" => readings m
local notation "f" => FragmentRows.Layout.fromFrame head mem
local notation "R" => a.controlRows team head offsets ctl live ports

/-- Construct the post-report argument input from the field rows, packet
descriptors and numerical bounds on the physically reached compact task table.
These conditions can be read before the supplemental, sparse and typed passes. -/
theorem ArgumentInput.ofOwnedCells (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (geo : SparseGeometry a f offsets ctl)
    (cables : (f).host.count=a.cube.cables) (raw : mem (head+9)≤a.cube.maxRows)
    (cellCount : mem (head+11)=a.cube.cells) (high : a.endAddress w u v k<2^w)
    (outer : (R).Fields mem) (word : mem (head+30)=w)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(a.tasks team head offsets ctl).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem (some team)) (description : ℕ)
    (reached : ∀ (first : Returns emitBucket pub mac s m) (e : SparseEmission a f m fit cellCount.symm),
      e.bank=first.val.2.1 → e.output=first.val.2.2 →
      ∀ next : Returns TypedTaskBuilder.program pub mac e.bank e.output,
        readings next.val.2.2=(R).toLayout.published (readings e.output) →
        ∃ (patch : SparsePatch (w:=w) Site (R) (readings e.output)), patch.built=next.val.2.2 ∧
          ∃ (data : ℕ → ℕ → Bool) (rows : (i : Fin ((R).before (readings e.output) (R).cells)) →
            SparseCell a f m data i.val), ReachedReportCells (n:=n) e patch rows description) :
    Nonempty (ArgumentInput pub mac s m) := by
  apply ArgumentInput.ofOwnedTask pub mac s m a fit ptr words place cables raw cellCount high outer calls tasks geometry
  intro first e bank output next image
  obtain ⟨patch,built,data,rows,atRows⟩ := reached first e bank output next image
  rw [←built]
  exact atRows.sparseInput e patch rows mac next.val.2.1 place geo high rfl word words
    (e.task_fields ptr place outer calls tasks words)

/-- Use a fitted geometry on every cell as the geometry of the current owner. -/
theorem ArgumentInput.ofReachedCells (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (geo : SparseGeometry a f offsets ctl)
    (cables : (f).host.count=a.cube.cables) (raw : mem (head+9)≤a.cube.maxRows)
    (cellCount : mem (head+11)=a.cube.cells) (high : a.endAddress w u v k<2^w)
    (outer : (R).Fields mem) (word : mem (head+30)=w)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(a.tasks team head offsets ctl).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem) (description : ℕ)
    (reached : ∀ (first : Returns emitBucket pub mac s m) (e : SparseEmission a f m fit cellCount.symm),
      e.bank=first.val.2.1 → e.output=first.val.2.2 →
      ∀ next : Returns TypedTaskBuilder.program pub mac e.bank e.output,
        readings next.val.2.2=(R).toLayout.published (readings e.output) →
        ∃ (patch : SparsePatch (w:=w) Site (R) (readings e.output)), patch.built=next.val.2.2 ∧
          ∃ (data : ℕ → ℕ → Bool) (rows : (i : Fin ((R).before (readings e.output) (R).cells)) →
            SparseCell a f m data i.val), ReachedReportCells (n:=n) e patch rows description) :
    Nonempty (ArgumentInput pub mac s m) := by
  exact ArgumentInput.ofOwnedCells (Site:=Site) (n:=n) pub mac s m a fit ptr words place geo cables raw cellCount
    high outer word calls tasks (geometry.atTeam team) description reached

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeGeometryWindow
section
/-! # The physical word clock available to the selected public output frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Epoch Packing PackedHistoryCircuit PackedHistoryCircuit.Normalized
open SelectedSchedule EnrichedOuter VPVNP.VerifierNetwork GeometryAdviceRate
open scoped Classical BorderVNP.Epoch.Cube

/-- The outcome of lowering, ceiling-padding, evaluating and writing one
specific geometry frame. The word width is the width used by the native
interpreter, including both sorted original-bundle banks when present. -/
def NativeGeometryReceipt {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P]
    {o active field : ℕ} (U degree n r w teams tiles origins : ℕ)
    (history : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ SeedPlan.profileReserve r n)
    (output : Frame ((X ⊕ Fin (SeedPlan.profileReserve r n)) ⊕ P) (Fin o × Fin field)) (x : X → Bool) : Prop :=
  let reserve := SeedPlan.profileReserve r n
  let table := geometryTable history order fit output x
  let ceiling := geometryGateCeiling U degree r n
  let bits := packetWords ceiling reserve o field*w
  table.size ≤ ceiling ∧ (table.reserve ceiling).size=ceiling ∧
    (GeometryAdviceRate.ticks ceiling reserve o field w+bits+reserve+deliveryScanTicks origins teams tiles:ℕ) <
      (r:ℝ)*(n:ℝ)^(93/100:ℝ) ∧
    GeometryAdviceRate.ticks ceiling reserve o field w+bits ≤ r*TeamScales.width n (95/100:ℝ)

/-- The schedule supplies this numerical bound for every finite DAG on this
particular length, teams, original sites, and physical word width. -/
def NativeGeometryWindow (U degree n r w teams tiles origins rows : ℕ) : Prop :=
  ∀ {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P] {active o mult : ℕ}
    (history : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ SeedPlan.profileReserve r n)
    (output : Frame ((X ⊕ Fin (SeedPlan.profileReserve r n)) ⊕ P) (Fin o × Fin w)) (x : X → Bool),
    1 ≤ w → ((mult*history.size+active:ℕ):ℝ) ≤ r*(n:ℝ)^(92/100:ℝ) →
    history.size+output.size+o*w ≤ mult*history.size+U*rows*(logWidth r n)^degree →
    NativeGeometryReceipt U degree n r w teams tiles origins history order fit output x

variable {D m : ℕ} [NeZero D] {F : Type} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {a x E dlog Q A B j : ℕ} {scale : EpochScales S a x}

/-- The numerical window for the *chosen* physical sites and actual number
of original bundles. Its constant precedes all geometry runs and field data. -/
theorem JointSchedule.eventually_native_geometry_window (b : JointSchedule scale (E+1) dlog Q A B j)
    (U degree : ℕ) (power : degree+(E+2) ≤ dlog) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let tiles := ExternalSew.GridHosts.tileCount (Fintype.card (Cube D)) d
      let T := epochs scale.τ n
      let C := CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
      let R := b.physical.teamsPred n+1
      let J := (fan S)^T*tiles
      let rows := routingRows (boundaryShape S (d+1) T) C J (R*tiles)
      NativeGeometryWindow U degree n r (b.physical.word n) R tiles J rows := by
  filter_upwards [b.eventually_reserved_geometry_charge degree U power] with n clock
  intro r d tiles T C R J rows
  let start := CoverScale.initialDepth (Cube D) r n
  have level : d+1=start := Nat.sub_add_cancel (by change 1 ≤ start; exact Nat.succ_pos _)
  have card : tiles=CoverScale.sites (Cube D) start := (seedPortCount (D:=D) d).trans (congrArg _ level)
  change NativeGeometryWindow U degree n r (b.physical.word n) R tiles ((fan S)^T*tiles)
    (routingRows (boundaryShape S (d+1) T) (CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T))
      ((fan S)^T*tiles) (R*tiles))
  rw [card,level]
  intro X Y P _ _ _ active o mult history order fit output x hw paid bound
  exact clock history order fit output x hw paid bound

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalChargedSignedPacket
section
/-! # Installing the charged physical geometry table on the signed evaluation branch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Branch Crossing Cover VPVNP BurstRAM VerifierNetwork Packing ExternalSew TeamScales
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamContraction TeamContraction.ProcessorSlots JointHeader RoutingISA GeometryAdvice GeometryAdviceRate
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {extra E dlog Q A B j : ℕ} (cube : FixedCube K) {s : EpochScales S (cube.pred+1) extra}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

/-- Literal separation, allocation and branch time for a specified raw gate
count, padded size and word interface on the fixed signed site. -/
def SignedTableStartupAt (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (physical : UniversalMachine.Program) (adv : ℕ → ℕ) (c k factor n raw gates ceiling o field desc : ℕ) : Prop :=
      let r := stretch b.ρ n
      let W := b.physical.word n
      let R := b.physical.teamsPred n
      let ξ := (s.τ:ℝ)/5
      let link := b.physical.link n
      let lit := literal s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let entries := (epochCopies S)^T*V
      let reserve := SeedPlan.profileReserve r n
      let cap := declarationCap cube.pred (alphabet s.α n)
        (blocksFor ((R+1)*exterior ξ r n : ℕ) (cube.h*cube.b) ((alphabet s.α n)^(cube.pred+1))) cube.b cube.h cube.width
      let input := adv (adviceScale b.σ b.ρ n)
      let first := freeStartWith physical r 32 64 W n
      let free := FieldProcessor.freeWidth physical s.α 32 64 r W n
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField e aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r (b.physical.multBits n) (b.physical.tally n) W (input+6)),
        reader.charge ≤ c*(input+1)^k →
        let dim := pairedTableParameters (l+1) size+Fintype.card (e.Entry ⊕ ι)
        let len := PositiveFields.width reserve cube.pred (alphabet s.α n) cap (R+1) dim (b.physical.tally n)
        let arena : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
        let ell := stripeWidth (packetWords gates reserve o field*W) r
        let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
        let fresh := arena.next+7*dir.candidates
        raw ≤ ceiling ∧ gates = ceiling ∧ reader.packetBitCount ≤ r ∧ 0 < len ∧
          JointRoom dir first free (signedBootStripe first) (Allocation.stripe fresh reserve gates o field (lit/4) ell) ∧
          Allocation.stop fresh reserve gates o field W < 2^W ∧
          ∀ (loc : ReaderPlacement W) (f : BroadcastFrame) (frame : ℕ), f.Fits W frame →
            f.processors = r → f.teams = R+1 → f.link = TeamScales.link ξ (R+1) n →
            factor*(jointBudget (reader.packetAt loc).bits.length W+f.readTicks+2+((pinSetup.slots+17*(r*lit)+1)+
              GeometryAdviceRate.ticks gates reserve o field W)) ≤ TeamScales.ticks ξ r n

/-- Every concrete evaluator receipt on this length supplies the matching
reader installation for the original output arity and descriptor address. -/
def SignedReaderInstallAt (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (physical : UniversalMachine.Program) (adv : ℕ → ℕ) (c k factor degree U n : ℕ) : Prop :=
  let r := stretch b.ρ n
  let W := b.physical.word n
  let reserve := SeedPlan.profileReserve r n
  ∀ {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P] {active o field scanTeams scanSites scanEntries : ℕ}
    (hist : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active≤reserve)
    (emit : Frame ((X ⊕ Fin reserve) ⊕ P) (Fin o × Fin field)) (x : X → Bool), 1 ≤ field →
    NativeGeometryReceipt U degree n r W scanTeams scanSites scanEntries hist order fit emit x →
    ∀ desc : ℕ, let ceiling := geometryGateCeiling U degree r n
      let table := geometryTable hist order fit emit x
      SignedTableStartupAt (aux:=aux) (q:=q) cube b physical adv c k factor n
        table.size (table.reserve ceiling).size ceiling o field desc

/-- Use the exact measured gate table as the parameter of its physical reader
deployment. The delivery bounds in the receipt may have counted any number
of scan rows, as the placement needs only the paid table evaluation and writes. -/
theorem SignedReaderInstallAt.startup {b : JointSchedule.{0} s (E+1) dlog Q A B j}
    {physical : UniversalMachine.Program} {adv : ℕ → ℕ} {c k factor degree U n : ℕ}
    (h : SignedReaderInstallAt (aux:=aux) (q:=q) cube b physical adv c k factor degree U n)
    {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P] {active o field scanTeams scanSites scanEntries : ℕ}
    (hist : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active)
    (fit : active ≤ SeedPlan.profileReserve (stretch b.ρ n) n)
    (emit : Frame ((X ⊕ Fin (SeedPlan.profileReserve (stretch b.ρ n) n)) ⊕ P) (Fin o × Fin field))
    (x : X → Bool) (fieldPos : 1 ≤ field) (desc : ℕ)
    (receipt : NativeGeometryReceipt U degree n (stretch b.ρ n) (b.physical.word n)
      scanTeams scanSites scanEntries hist order fit emit x) :
    let raw := geometryTable hist order fit emit x
    let ceiling := geometryGateCeiling U degree (stretch b.ρ n) n
    SignedTableStartupAt (aux:=aux) (q:=q) cube b physical adv c k factor n
      raw.size (raw.reserve ceiling).size ceiling o field desc := by
  exact h hist order fit emit x fieldPos receipt desc

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
/-- Install the very same true table, header, program, literal, common field
packet and free description directory when the evaluator returns its measured
receipt. The share includes the actual lower-memory geometry endpoint. -/
theorem JointSchedule.eventually_install_signed_receipts (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (physical : UniversalMachine.Program) (adv : ℕ → ℕ) (poly : PolynomiallyBounded adv)
    (c k factor degree U : ℕ) (deg : E+2 ≤ dlog) :
    ∀ᶠ n : ℕ in atTop, SignedReaderInstallAt (aux:=aux) (q:=q) cube b physical adv c k factor degree U n := by
  filter_upwards [b.eventually_common_route_header (aux:=aux) (q:=q) cube adv poly c k,
    b.eventually_signed_profile_placement cube deg physical,
    b.eventually_signed_profile_clock (aux:=aux) (q:=q) adv poly c k factor,
    b.physical.eventually_nativePackets (G:=e) (aux:=aux) (q:=q) adv poly c k 1]
    with n header place clock short
  unfold SignedReaderInstallAt
  intro r₀ W₀ reserve₀ X Y P _ _ _ active o field scanTeams scanSites scanEntries hist order fit emit x fieldPos receipt
    desc ceiling source
  unfold SignedTableStartupAt
  intro r W R ξ link lit start V T entries reserve cap input first free l size ord common chart _ _ reader small
    dim len arena ell dir fresh
  let table := source.reserve ceiling
  have gates : table.size=ceiling := receipt.2.1
  have tablePaid : GeometryAdviceRate.ticks table.size reserve o field W+
      packetWords table.size reserve o field*W ≤ r*width n (95/100:ℝ) := by
    rw [gates]
    exact receipt.2.2.2
  have ready := header.2 chart reader small
  let loc : ReaderPlacement W := ⟨0,0,0,0,0,0,0,0,fun _ => 0⟩
  have bit := short chart reader small loc.valuation loc.entry loc.row loc.column loc.totals loc.extension
  change 1*((reader.packetAt loc).bits.length+_+_+1+_) < r at bit
  rw [one_mul,reader.packetAt_length] at bit
  have copied : reader.packetBitCount ≤ r := by omega
  have fits := place desc len reader.packetBitCount reserve table.size o field ready.2.1 copied fieldPos
    ((Nat.le_add_left ..).trans tablePaid)
  exact ⟨receipt.1,gates,copied,ready.1,fits.1,fits.2,fun L f a mem procs teams peers =>
    clock chart reader small L f a _ mem procs teams peers ((Nat.le_add_right ..).trans tablePaid)⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
/-- The common threshold precedes the chart, the later pins and the emitted
gate choices. The canonical header includes the declarations and *all* team
subtotal words. Its exact reserved table fits the frozen geometry stripe and
native RAM, with the full signed reference packet and arbitrary fixed clock
share. The emitter may contain absolute addresses computed from the ceiling. -/
theorem JointSchedule.eventually_charged_signed_packet (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (physical : UniversalMachine.Program) (adv : ℕ → ℕ) (poly : PolynomiallyBounded adv)
    (c k factor degree U : ℕ) (power : degree+(E+2) ≤ dlog) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let W := b.physical.word n
      let R := b.physical.teamsPred n
      let ξ := (s.τ:ℝ)/5
      let link := b.physical.link n
      let lit := literal s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let entries := (epochCopies S)^T*V
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let rows := routingRows (boundary S start T) cells entries ((R+1)*V)
      let reserve := SeedPlan.profileReserve r n
      let cap := declarationCap cube.pred (alphabet s.α n)
        (blocksFor ((R+1)*exterior ξ r n : ℕ) (cube.h*cube.b) ((alphabet s.α n)^(cube.pred+1))) cube.b cube.h cube.width
      let input := adv (adviceScale b.σ b.ρ n)
      let first := freeStartWith physical r 32 64 W n
      let free := FieldProcessor.freeWidth physical s.α 32 64 r W n
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField e aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r (b.physical.multBits n) (b.physical.tally n) W (input+6)),
        reader.charge ≤ c*(input+1)^k →
        let dim := pairedTableParameters (l+1) size+Fintype.card (e.Entry ⊕ ι)
        let len := PositiveFields.width reserve cube.pred (alphabet s.α n) cap (R+1) dim (b.physical.tally n)
        let arena : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
        ∀ {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P] {active o field mult : ℕ}
          (hist : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active≤reserve)
          (emit : Frame ((X ⊕ Fin reserve) ⊕ P) (Fin o × Fin field)) (x : X → Bool),
          1 ≤ field → ((mult*hist.size+active:ℕ):ℝ) ≤ r*(n:ℝ)^(92/100:ℝ) →
          hist.size+emit.size+o*field ≤ mult*hist.size+U*rows*(logWidth r n)^degree →
          let ceiling := geometryGateCeiling U degree r n
          let table := (geometryTable hist order fit emit x).reserve ceiling
          let ell := stripeWidth (packetWords table.size reserve o field*W) r
          ∀ desc : ℕ, let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
            let fresh := arena.next+7*dir.candidates
            table.size = ceiling ∧ reader.packetBitCount ≤ r ∧ 0 < len ∧
              JointRoom dir first free (signedBootStripe first) (Allocation.stripe fresh reserve table.size o field (lit/4) ell) ∧
              Allocation.stop fresh reserve table.size o field W < 2^W ∧
              ∀ (loc : ReaderPlacement W) (f : BroadcastFrame) (frame : ℕ), f.Fits W frame →
                f.processors = r → f.teams = R+1 → f.link = TeamScales.link ξ (R+1) n →
                factor*(jointBudget (reader.packetAt loc).bits.length W+f.readTicks+2+((pinSetup.slots+17*(r*lit)+1)+
                  GeometryAdviceRate.ticks table.size reserve o field W)) ≤ TeamScales.ticks ξ r n := by
  have deg : E+2 ≤ dlog := (Nat.le_add_left ..).trans power
  filter_upwards [b.eventually_install_signed_receipts (aux:=aux) (q:=q) cube physical adv poly c k factor degree U deg,
    b.eventually_reserved_geometry_charge degree U power] with n deploy charge
  intro r W R ξ link lit start V T entries cells rows reserve cap input first free
    l size ord common chart _ _ reader small dim len arena X Y P _ _ _ active o field mult
    hist order fit emit x fieldPos paid cost ceiling table ell desc
  exact (deploy hist order fit emit x fieldPos (charge hist order fit emit x fieldPos paid cost) desc chart reader small).2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedRawWriterRoom
section
/-! # Unchecked-declaration arithmetic on the actual selected signed cube arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA RoutingISA.CubeArena ExternalSew
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ}

/-- Arithmetic bounds used before the accepting cube/label tests. In particular they
apply to declarations whose replay returns zero or whose later data checks fail. -/
structure SelectedRawWriterRoom (ar : CubeArena.Layout) (dir : Directory.Layout)
    (w X next profile gates outputs width : ℕ) : Prop where
  template : ar.header = CubeHeaderInstall.geometryInputs (next+7*dir.candidates) profile gates outputs width w
    ar.header.d ar.n ar.header.blocks ar.b ar.h ar.s
  million : 1000000 < 2^w
  scaled : 1000000*X*dir.teams < 2^w
  totalScaled : 1000000*(dir.teams*X)*dir.teams < 2^w
  rawSpace : 1000000*(ar.stop+3*dir.teams*(dir.processors*dir.literal))+2*ar.stop < 2^w
  labels : ∀ wires ≤ 2*dir.teams*X,
    _root_.OAI.Computability.BorderVNP.Cube.LabelIndex.wordEnvelope ar.alphabet
      (wires+dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^w

  two : 2 ≤ ar.header.d
  replay : ∀ frame, frame+112 ≤ ar.header.header → ar.ReplayRoom w frame

  placement : let origin := GeometryAdvice.Allocation.dest (next+7*dir.candidates) profile gates outputs width
    let tabs := Packing.RoutingOutputs.bases origin ar.cables ar.cells dir.entries
    dir.description ≤ dir.literal →
    ar.cables*3+Packing.RoutingOutputs.count ar.cables ar.cells dir.entries (dir.teams*dir.sites)+
      (ar.cells+(dir.entries+ar.cells)+37) ≤ outputs →
    ∀ extent ≤ ar.cellStride,
      Directory.ISA.wordBound (Directory.ISA.placementBound dir tabs.privatePairs tabs.livePairs extent) < 2^w

/-- The scale selected before the field, chart and raw declaration pays the exact
directory volume of the frozen program, the largest candidate histogram and all
intermediate label-index products. Only the allocated end of the geometry table
enters the address bound; its real gate program can use any index up to that end. -/
theorem JointSchedule.eventually_selected_raw_writer_room {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let w := b.physical.word n
      let ξ := (s.τ:ℝ)/5
      let X := exterior ξ r n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*((R+1)*V)
      ∀ desc next profile gates outputs width : ℕ,
        let dir := freeDirectory R r (literal s.α n) (b.physical.link n) V (blockWidth (r*n) V) ((epochCopies S)^T*V) desc
        let base := GeometryAdvice.Allocation.stop (next+7*dir.candidates) profile gates outputs width w
        let sizes := selectedSizes base (_root_.OAI.Computability.BorderVNP.Cube.alphabet s.α n) ((R+1)*X) cells cables dir.candidates (R+1) r n profile
        base ≤ 2*r*n → SelectedRawWriterRoom (sizes.selected cube.pred cube.b cube.h cube.copies cube.width)
          dir w X next profile gates outputs width := by
  let order := cube.pred+1
  let limit := LocalRow.templateLimit cube.pred cube.b cube.h cube.copies cube.width
  filter_upwards [b.eventually_cube_primitives cube,b.eventually_selected_histogram_room cube,
    b.eventually_word_capacity 1000000 3,b.eventually_word_capacity 9216 (4+6*order),
    b.eventually_word_capacity limit 0,b.eventually_declaration_room cube,b.eventually_selected_placement_words,
    eventually_ge_atTop 2] with n prim hist big env fixed caps placement large
  have hn : 1 ≤ n := by omega
  intro r R w ξ X start V T cells cables desc next profile gates outputs width dir base sizes baseFit
  let Z := r*n+1
  let ar := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
  have hr : 1 ≤ r := stretch_one ..
  have nz : n ≤ Z := (Nat.le_mul_of_pos_left _ hr).trans (Nat.le_succ _)
  have team : R+1 ≤ Z := prim.2.2.1.trans nz
  have traffic : (R+1)*X ≤ Z^2 := prim.2.2.2.2.1
  have aPos : 0 ≤ (s.α:ℝ) := by exact_mod_cast s.alpha_pos.le
  have literalFit : literal s.α n ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
      (show (1:ℝ)-(s.α:ℝ)/3 ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
  have volume : (R+1)*(r*literal s.α n) ≤ Z^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul team ((Nat.mul_le_mul_left _ literalFit).trans (Nat.le_succ _))
  have scaled : 1000000*((R+1)*X)*(R+1) < 2^w := by
    have small := Nat.mul_le_mul traffic team
    calc
      _ = 1000000*(((R+1)*X)*(R+1)) := by ring
      _ ≤ 1000000*(Z^2*Z) := Nat.mul_le_mul_left _ small
      _ = 1000000*Z^3 := by ring
      _ < _ := big.2.2.1
  have largeN : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have αpos : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have sy : 2 ≤ ar.header.d := Nat.lt_ceil.mpr (by
    simp only [Nat.cast_one]; exact Real.one_lt_rpow largeN (by linarith only [αpos]))
  refine ⟨rfl,prim.2.2.2.2.2.2.1,?_,scaled,?_,?_,sy,?_,?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left X (Nat.succ_pos _)))).trans_lt scaled
  · change 1000000*(ar.stop+3*(R+1)*(r*literal s.α n))+2*ar.stop < 2^w
    have mass := Nat.mul_le_mul_left (3*(R+1)) (Nat.mul_le_mul_left r literalFit)
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 1000000
      (Nat.add_le_add_left mass ar.stop)) (2*ar.stop)).trans_lt (hist dir next profile gates outputs width baseFit)
  · intro wires fit
    have zy : 1 ≤ Z^order := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have zz : 1 ≤ Z^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have labels : ar.alphabet ≤ Z^order :=
      Nat.pow_le_pow_left (prim.2.1.trans nz) order
    have vol : wires+dir.teams*((dir.fields+1)*(dir.processors*dir.literal))+1 ≤ 6*Z^2 := by
      change wires+((R+1)*(3*(r*literal s.α n)))+1 ≤ _
      change wires ≤ 2*(R+1)*X at fit
      have wide : wires ≤ 2*((R+1)*X) := by simpa [Nat.mul_assoc] using fit
      have v := Nat.mul_le_mul_left 3 volume
      have eqn : (R+1)*(3*(r*literal s.α n)) = 3*((R+1)*(r*literal s.α n)) := by ring
      omega
    change 4*(wires+dir.teams*((dir.fields+1)*(dir.processors*dir.literal))+1)^2*(ar.alphabet+1)^6 < 2^w
    calc
      _ ≤ 4*(6*Z^2)^2*(2*Z^order)^6 := Nat.mul_le_mul
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left vol 2)) (Nat.pow_le_pow_left (by omega) 6)
      _ = 9216*Z^(4+6*order) := by rw [pow_add Z 4 (6*order), Nat.mul_comm 6 order, pow_mul Z order 6]; ring
      _ < _ := env.2.2.1
  · intro frame before
    have space : 1000000*(ar.stop+3*(R+1)*(r*n))+2*ar.stop < 2^w :=
      hist dir next profile gates outputs width baseFit
    have fixedWord : limit < 2^w := by simpa using fixed.2.2.1
    have cap := (caps (((R+1)*X:ℕ):ℝ) (le_refl _)).2
    change ar.ReplayRoom w frame
    refine ⟨rfl,by omega,Nat.mul_pos prim.2.2.2.2.2.1 cube.block_pos,
      FixedCube.packet_bank_pos cube,before,by omega,fixedWord,?_⟩
    exact Nat.lt_trans (Nat.lt_succ_self _) cap
  · intro origin tabs short table extent fits
    exact placement desc next profile gates outputs width cables cells (short.trans literalFit) baseFit table extent fits

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeCorePaths
section
/-! # Bijection between actual guarded private cores and the tagged cube paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries CellSparse
open scoped Classical

set_option maxHeartbeats 1600000

variable {D C ns ne np n d blocks b h K s : ℕ} {P J Param Gadget Team : Type} [Fintype P]
    {bits' : P → ℕ} (N : Network D P bits') (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (state : Site.Programs N)
    (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits')
    (number : Gadget ↪ ℕ) (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N edgeID portID state (tags z) number (carryPred host (birthPredicate slabs mult z)))

local notation3 "size" => placedSize N state
local notation3 "supply" => pathSupply N cell edgeID portID owners slot ports
local notation3 "Bank" => (c : Fin C) → Fin (externalBase N cell c size) → Bool
local notation3 "passes" => CorePassed N cell siteID edgeID portID state host slabs mult birthWidth owners slot ports number tags model

variable (owner : Fin ns → ℕ) (reports : Fin C → List (List ℕ))

/-- The actual zero padding and successful compact cell guards on a
complete distributed choice and its initially unchecked private vectors. -/
def GuardedCores (q : Routed (b:=b) (s:=s) owners) (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool) :
    Prop :=
  Path.Pins N cell slot (rawPath N cell edgeID state owners q raw) ∧ ∀ c : Fin C, ∃ out,
    (FinalCell.directory owner N (fun v => (cell v).val) siteID edgeID portID (fun v => (state v).program)
      c.val (reports c)).guardedObservations (lookup (bank N cell c size (privateWires N cell size c (raw c))
        (privateStaging N cell size c (raw c)) (supply q c))) = some out

local notation3 "guard" => GuardedCores N cell siteID edgeID portID state owners slot ports owner reports
variable (ho : ∀ v, owner (siteID v)=(cell v).val) (birthLocal : ∀ v, (state v).birth.Local)
    (schema : ∀ v, (state v).program.Schema) (relative : ∀ v, (state v).program.RelativeBoxes)

include ho birthLocal schema relative in
/-- All emitted private directories pass exactly on the canonical staged
vectors of the nonzero mathematical source sites. -/
theorem guardedCores_iff (q : Routed (b:=b) (s:=s) owners) (raw : Bank) :
    guard q raw ↔ passes q raw := by
  constructor
  · rintro ⟨pads,guarded⟩
    refine ⟨pads,?_⟩
    intro c v
    obtain ⟨out,ok⟩ := guarded c
    have result := (tagged_native_cell_guard N cell siteID edgeID portID state host slabs mult birthWidth owners supply
      number tags model q c raw owner (reports c) ho birthLocal schema relative out).mp ok
    exact ⟨result.2.1 v,congrFun result.2.2 v⟩
  · rintro ⟨pads,sites⟩
    refine ⟨pads,?_⟩
    intro c
    let z := extractBottom N cell siteID size owners slabs mult (fun _ j => retainedLocation N state host slabs mult birthWidth j) q raw
    let g := privateWires N cell size c (raw c)
    let read := tagReadAt N cell edgeID portID state host slabs mult owners supply number tags model z q c g
    let out := (FinalCell.sites siteID owner c.val).flatMap (fun v => if hv : cell v=c then (read ⟨v,hv⟩).observations else [])
    refine ⟨out,(tagged_native_cell_guard N cell siteID edgeID portID state host slabs mult birthWidth owners supply
      number tags model q c raw owner (reports c) ho birthLocal schema relative out).mpr ?_⟩
    exact ⟨rfl,fun v => (sites c v).1,funext fun v => (sites c v).2⟩

variable (pos : Packet n d blocks → TableEntry n b h K s → Gadget)

/-- Reindex the genuine physical cell-core domain by precisely the passing
tagged paths of (11.2). Every private original and every allocated packet
choice appears once, even when its eventual field coefficient is zero. -/
noncomputable def nativeCoreEquiv :
    {a : Routed (b:=b) (s:=s) owners × Bank // guard a.1 a.2} ≃
      (Σ z : BottomChoices slabs mult, {p : Path N cell n d blocks b h K s // pathTag N cell slot (tags z) ports pos p ≠ 0}) :=
  (Equiv.subtypeEquivRight (p:=fun a : Routed (b:=b) (s:=s) owners × Bank => guard a.1 a.2)
    (q:=fun a : Routed (b:=b) (s:=s) owners × Bank => passes a.1 a.2) fun a => guardedCores_iff N cell siteID edgeID portID state host slabs mult birthWidth
    owners slot ports number tags model owner reports ho birthLocal schema relative a.1 a.2).trans
    (coreEquiv N cell siteID edgeID portID state host slabs mult birthWidth owners slot ports number tags model pos)

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPinnedGuards
section
/-! # The padded routed domain of the physical private-cell checks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited

variable {D C ns ne np n d blocks b h K s : ℕ} {P Team : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (state : Site.Programs N)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (reports : Fin C → List (List ℕ))

/-- The exact two native padding checks on the shared/private words of a
distributed selector assignment. This is the predicate used by the physical
control-family cut before report and private choices are indexed. -/
def RoutedPins (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (q : Routed (b:=b) (s:=s) owners) : Prop :=
  ∀ i ∉ Set.range slot,readEnd (fun z => Scatter.Assignment.lookup q.2 (.inl z))
    (fun v e j => Scatter.Assignment.lookup q.2 (.inr (.inl (v,e,j)))) false i=false ∧
    readEnd (fun z => Scatter.Assignment.lookup q.2 (.inl z))
      (fun v e j => Scatter.Assignment.lookup q.2 (.inr (.inl (v,e,j)))) true i=false

/-- All proposed original private core vectors at the already pinned routed
assignments. No staging or private cell guard is tested in this domain. -/
abbrev PinnedRaw := {q : Routed (b:=b) (s:=s) owners // RoutedPins N cell owners slot q} ×
  ((c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

theorem routedPins_iff (q : Routed (b:=b) (s:=s) owners)
    (z : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool) :
    RoutedPins N cell owners slot q ↔ Path.Pins N cell slot (rawPath N cell edgeID state owners q z) := Iff.rfl

local notation3 (prettyPrint := false) "guard" => GuardedCores N cell siteID edgeID portID state owners slot ports owner reports

/-- Subtotal address lists are consumed by the subsequent count check.
The endpoint and local factor guards depend only on the private bank,
the factor boxes, and their ordered records. -/
theorem guardedCores_report_irrel (other : Fin C → List (List ℕ))
    (a : Routed (b := b) (s := s) owners) (z : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool) :
    guard a z ↔ GuardedCores N cell siteID edgeID portID state owners slot ports owner other a z := Iff.rfl

/-- The successful private directory already certifies the endpoint padding of
its routed input. Forgetting the repeated proof preserves both the whole routed
assignment and the original unchecked bank on each physical cell. -/
def pinnedGuardsEquiv :
    {a : PinnedRaw (s := s) N cell state owners slot // guard a.1.val a.2} ≃
      {a : Routed (b:=b) (s:=s) owners × ((c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool) //
        guard a.1 a.2} where
  toFun a := ⟨(a.val.1.val,a.val.2),a.property⟩
  invFun a := ⟨(⟨a.val.1,(routedPins_iff N cell edgeID state owners slot a.val.1 a.val.2).mpr a.property.1⟩,a.val.2),a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeMeanPaths
section
/-! # Recovered original witnesses and passing paths on the selected native cube placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries
open scoped Classical

set_option maxHeartbeats 1600000

variable {D C ns ne np n d b h K s exp r : ℕ} {P J Param Gadget Team Hidden A : Type}
    [Fintype P] [Fintype Team] [Fintype Param] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (state : Site.Programs N)
    (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    (teams : Fin (r+1) ≃ Team) (recv : A → Fin C) (w : A → ℕ)
    {eCount : ℕ} (ord : N.CrossingEdge cell ≃ Fin eCount) (cs : List (Fin C)) (nodup : cs.Nodup)
    (cover : cs.toFinset=Finset.univ) (hd : 0<d) (hb : 0<h*b) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv w W M (d^(n+1)))
    (ports : Ports bits) (number : Gadget ↪ ℕ) (hidden : BottomChoices slabs mult ≃ Hidden)
    (terms : Hidden → Tracked Team Param Gadget exp N)
    (model : ∀ z, TagModels N edgeID portID state (terms (hidden z)).tags number (carryPred host (birthPredicate slabs mult z)))
    (owner : Fin ns → ℕ) (reports : Fin C → List (List ℕ))
    (ho : ∀ v, owner (siteID v)=(cell v).val) (birthLocal : ∀ v, (state v).birth.Local)
    (schema : ∀ v, (state v).program.Schema) (relative : ∀ v, (state v).program.RelativeBoxes)
    (pos : TableEntry n b h K s → Gadget)

local notation3 "packet" => PacketPlacement.ofNativeMean (K:=K) teams s N cell recv w ord cs nodup cover hd hb budget
local notation3 "slot" => meanPackedEmbedding N cell recv w ord cs nodup cover n d hd hb budget
local notation3 "owns" => (fun sel : Packet n d (blocksFor W (h*b) (d^(n+1))) → Selector n K h => greedyOwner r b s (meanPackedLabel N cell recv w cs n d hd) recv w sel)
local notation3 "size" => placedSize N state
local notation3 "Bank" => (c : Fin C) → Fin (externalBase N cell c size) → Bool
local notation3 "checks" => GuardedCores N cell siteID edgeID portID state owns slot ports owner reports

/-- For the exact bins and first-minimum ownership scanned by the native
program, recover the original fine witnesses and the full passing packet path.
The team numbering belongs to the mathematical tensor. The routed payloads
use the actual physical team numbers. -/
noncomputable def nativeMeanCoreEquiv :
    {a : Routed (b:=b) (s:=s) owns × Bank // checks a.1 a.2} ≃
      (Σ z : Hidden, PacketPlacement.Passing packet (terms z) ports pos) := by
  let changeWitness := Equiv.sigmaCongrLeft (β:=fun z : Hidden => PacketPlacement.Passing packet (terms z) ports pos) hidden
  exact (nativeCoreEquiv N cell siteID edgeID portID state host slabs mult birthWidth owns slot ports
    number (fun z => (terms (hidden z)).tags) model owner reports ho birthLocal schema relative (fun _ => pos)).trans changeWitness

local notation3 "decoded" => nativeMeanCoreEquiv N cell siteID edgeID portID state host slabs mult birthWidth teams recv w
  ord cs nodup cover hd hb budget ports number hidden terms model owner reports ho birthLocal schema relative pos

/-- The map reads the actual independent original fine bits from the retained
physical work prefixes, in the selected bottom witness enumeration. -/
theorem nativeMeanCoreEquiv_hidden (a : {a : Routed (b:=b) (s:=s) owns × Bank // checks a.1 a.2}) :
    (decoded a).1 = hidden (extractBottom N cell siteID size owns slabs mult
      (fun _ j => retainedLocation N state host slabs mult birthWidth j) a.val.1 a.val.2) := rfl

/-- The recovered path uses the received payload itself and the actually
guessed private wires of every cell. -/
theorem nativeMeanCoreEquiv_path (a : {a : Routed (b:=b) (s:=s) owns × Bank // checks a.1 a.2}) :
    (decoded a).2.val = rawPath N cell edgeID state owns a.val.1 a.val.2 := rfl

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeCoreDirectory
section
/-! # Shared physical coordinates for a signed column on a fixed public history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.Inherited
open scoped Classical

/-- The private sites, rows, live slots, and team scheduler shared by the
public preparation and the path decoder. A concrete signed history computes
all fields from its retained rows and its physical packet. -/
structure CoreDirectory {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (n d blocks b h K r : ℕ) where
  /-- Public reduced cells, including empty cells. -/
  cells : ℕ
  /-- Padded row directories of the terminal machine. -/
  siteRows : ℕ
  /-- Padded number of cable directory entries. -/
  edgeRows : ℕ
  /-- Padded number of external word identifiers. -/
  portRows : ℕ
  /-- Cell ordinal of each present site. -/
  cell : N.Site → Fin cells
  /-- Public sparse names of each present site, cable and external word. -/
  siteID : N.Site ↪ Fin siteRows
  /-- Address of a retained cable. -/
  edgeID : N.Edge ↪ Fin edgeRows
  /-- Address of a placed external word. -/
  portID : P ↪ Fin portRows
  /-- Actual private program, including retained original work ranges. -/
  programs : Site.Programs N
  /-- Team charged for each group on the chosen selectors. -/
  owners : (Packet n d blocks → Selector n K h) → Fin d → Fin (r+1)
  /-- Occupied live slots in the publicly allocated padded block rectangle. -/
  slot : LiveBit N cell ↪ Slot n d blocks (h*b)

namespace CoreDirectory

variable {D n d blocks b h K r : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    (B : CoreDirectory N n d blocks b h K r)

/-- The routed cube bits after the two actual endpoint padding tests. -/
abbrev Route (symbols : ℕ) := {u : Routed (b:=b) (s:=symbols) B.owners // RoutedPins N B.cell B.owners B.slot u}

/-- Arbitrary guessed original wires and proposed retained work bits before the cell checks. -/
abbrev Bank := (c : Fin B.cells) → Fin (externalBase N B.cell c (placedSize N B.programs)) → Bool

/-- Read owners on occupied sparse rows. Empty row addresses have no private cells. -/
noncomputable def owner (i : Fin B.siteRows) : ℕ := ((Function.partialInv B.siteID i).map (fun v => (B.cell v).val)).getD 0

@[simp] theorem owner_site (v : N.Site) : B.owner (B.siteID v) = (B.cell v).val := by
  simp [owner,Function.partialInv_left B.siteID.injective]

/-- At a fixed raw pin the guard tests the routed endpoint bits and each
original ordered factor check on the same local bank. The report count
addresses enter when a returning report is checked against its observations. -/
def Guard {symbols : ℕ} (pin : Ports bits) (x : B.Route symbols × B.Bank) : Prop :=
  GuardedCores N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot pin B.owner (fun _ => []) x.1.val x.2

end CoreDirectory
end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalGuardedOwnerCongr
section
/-! # Guard evaluation is independent of unused public owner rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing CellSparse BankBoxOrdinal
open scoped Classical

variable {V : Type} {ns : ℕ} (row : V ↪ Fin ns) (owner owner' : Fin ns → ℕ)
    (same : ∀ v, owner (row v) = owner' (row v))

include same in
/-- Reading a physical owner table in row order selects the same site list
whenever its entries at occupied indices agree. -/
theorem sites_congr_occupied (c : ℕ) : sites row owner c = sites row owner' c := by
  unfold sites
  generalize List.finRange ns = indices
  induction indices with
  | nil => rfl
  | cons i is ih =>
    cases hi : Function.partialInv row i with
    | none =>
      by_cases h : owner i = c <;> by_cases h' : owner' i = c <;> simp [h,h',hi,ih]
    | some v =>
      have live : row v = i := (row.injective.isPartialInv v i).mp hi
      have eqn : owner i = owner' i := live ▸ same v
      by_cases h : owner' i = c <;> simp [eqn,h,hi,ih]

include same in
/-- The stable prefix of boxes counts only occupied slots preceding the
selected site and therefore has the same absolute directory ordinal. -/
theorem firstBox_congr_occupied (state : V → Site) (v : V) :
    firstBox row owner state v = firstBox row owner' state v := by
  unfold firstBox base
  apply Finset.sum_congr rfl
  intro i _
  cases hi : Function.partialInv row i with
  | none => simp [slots,hi]
  | some u =>
    have live : row u = i := (row.injective.isPartialInv u i).mp hi
    rw [←live,same u,same v]

variable {D ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : N.Site → Site)

/-- The whole compiled cell directory is unchanged on varying owner bits
outside the physical site's image. All merged box references remain correct. -/
theorem directory_congr_occupied (owner owner' : Fin ns → ℕ) (agree : ∀ v, owner (siteID v) = owner' (siteID v))
    (c : ℕ) (reports : List (List ℕ)) :
    directory owner N cell siteID edgeID portID state c reports =
      directory owner' N cell siteID edgeID portID state c reports := by
  unfold directory
  rw [sites_congr_occupied siteID owner owner' agree,funext (firstBox_congr_occupied siteID owner owner' agree state)]

/-- The private record guard reads the compiled box and record sections;
changing the later subtotal address vectors leaves its observations equal. -/
theorem guardedObservations_congr_occupied (owner owner' : Fin ns → ℕ) (agree : ∀ v, owner (siteID v) = owner' (siteID v))
    (c : ℕ) (reports reports' : List (List ℕ)) (bank : ℕ → Bool) :
    (directory owner N cell siteID edgeID portID state c reports).guardedObservations bank =
      (directory owner' N cell siteID edgeID portID state c reports').guardedObservations bank := by
  rw [directory_congr_occupied N cell siteID edgeID portID state owner owner' agree c reports]
  rfl

end Packing.Inherited.FinalCell

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.Inherited Diagonal.CellEntries CellSparse
open scoped Classical

variable {D C ns ne np n d blocks b h K s : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (state : Site.Programs N)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)

/-- The joint raw-bank guard on each real cell can be frozen at the true
owner of each occupied vertex; all unused owner rows and all later tally
address vectors are immaterial to this exact Boolean path predicate. -/
theorem guardedCores_congr_occupied (owner owner' : Fin ns → ℕ) (agree : ∀ v, owner (siteID v) = owner' (siteID v))
    (reports reports' : Fin C → List (List ℕ)) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool) :
    GuardedCores N cell siteID edgeID portID state owners slot ports owner reports q raw ↔
      GuardedCores N cell siteID edgeID portID state owners slot ports owner' reports' q raw := by
  unfold GuardedCores
  apply and_congr_right
  intro _
  apply forall_congr'
  intro c
  rw [FinalCell.guardedObservations_congr_occupied N (fun v => (cell v).val) siteID edgeID portID
    (fun v => (state v).program) owner owner' agree c.val (reports c) (reports' c)]

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDirectoryGuardedPaths
section
/-! # Reconstruction inside an addressed private cell directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.CoreDirectory

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries
open scoped Classical

variable {D n d blocks b h K s r : ℕ} {P J Param Gadget Hidden : Type} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} (B : CoreDirectory N n d blocks b h K r)

/-- The path guard of the actual addressed slot table, independent of where
the final tally is written. -/
abbrev Passing (table : N.Tables (Entry Param Gadget)) (x : Ports bits) (pos : TableEntry n b h K s → Gadget) :=
  {v : Path N B.cell n d blocks b h K s // pathTag N B.cell B.slot table x (fun _ => pos) v ≠ 0}

variable (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (widths : ∀ j, (B.programs (host j)).birth.work = mult j*(slabs j).stride)
    (num : Gadget ↪ ℕ) (hidden : BottomChoices slabs mult ≃ Hidden)
    (table : Hidden → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N B.edgeID B.portID B.programs (table (hidden z)) num
      (carryPred host (birthPredicate slabs mult z)))
    (legal : ∀ x, (B.programs x).birth.Local ∧ (B.programs x).program.Schema ∧ (B.programs x).program.RelativeBoxes)
    (x : Ports bits) (pos : TableEntry n b h K s → Gadget)

/-- Decode from the common named directory without expanding the public
route's gate or label computation. -/
noncomputable def guardedPathEquiv :
    {u : B.Route s × B.Bank // B.Guard x u} ≃ (Σ z : Hidden, B.Passing (table z) x pos) :=
  (pinnedGuardsEquiv N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot x B.owner (fun _ => [])).trans
    ((nativeCoreEquiv N B.cell B.siteID B.edgeID B.portID B.programs host slabs mult widths B.owners B.slot x
      num (fun z => table (hidden z)) model B.owner (fun _ => []) B.owner_site (fun i => (legal i).1)
      (fun i => (legal i).2.1) (fun i => (legal i).2.2) (fun _ => pos)).trans
        (Equiv.sigmaCongrLeft (β := fun z => B.Passing (table z) x pos) hidden))

/-- The retained work and physical route read back from one private bank,
with no evaluation of the finite-field reader or of any scalar. -/
def Reads (v : B.Route s × B.Bank) (z : Hidden) (path : Path N B.cell n d blocks b h K s) : Prop :=
  z = hidden (extractBottom N B.cell B.siteID (placedSize N B.programs) B.owners slabs mult
    (fun _ j => retainedLocation N B.programs host slabs mult widths j) v.1.val v.2) ∧
    path = rawPath N B.cell B.edgeID B.programs B.owners v.1.val v.2

/-- The recovered original and cube coordinates are the retained work prefix
and the routed slot/private-wire payload read from the source bank. -/
theorem guardedPathEquiv_reads (v : {u : B.Route s × B.Bank // B.Guard x u}) :
    let out := B.guardedPathEquiv host slabs mult widths num hidden table model legal x pos v
    out.1 = hidden (extractBottom N B.cell B.siteID (placedSize N B.programs) B.owners slabs mult
      (fun _ j => retainedLocation N B.programs host slabs mult widths j) v.val.1.val v.val.2) ∧
    out.2.val = rawPath N B.cell B.edgeID B.programs B.owners v.val.1.val v.val.2 := ⟨rfl,rfl⟩

end Cube.Physical.NativeAssignments.CoreDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveCoreAbsent
section
/-! # Failed genuine original guards exclude every physical report and private return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.AssignedCell

open CellSparse FiniteDiagonal.CellTrace

variable {l : ReportLayout} (s : AssignedCell l)

/-- A failed original guard gives zero integer weight for every reported
count and use field on the same original core. -/
theorem reportWeight_zero (unsigned : s.initial.SignFree)
    (bad : ∀ tail,s.initial.guardedObservations (lookup (s.pre++tail))=none) (r : ReportCell l) :
    s.reportWeight r=0 := by
  have len : s.pre.length=s.privateWires+s.boundary.length := by simp [pre]
  have h := checked_report_absent r s.initial s.pre s.bundles unsigned (bad r.bits)
  dsimp only at h
  rw [len] at h
  exact h

/-- No individual positive or negative return of the real clocked private
macro is possible on a failed original guard, even on an arbitrary report. -/
theorem no_return {w n : ℕ} (unsigned : s.initial.SignFree)
    (bad : ∀ tail,s.initial.guardedObservations (lookup (s.pre++tail))=none)
    (hw : 0<w) (profile : s.initial.ProfileWidths)
    (clock : ∀ x : Fin s.report.tailWidth → Bool,Copied.FitsClock s.augmented w n s.privateWires (s.boundary++List.ofFn x))
    (r : ReportCell l) (len : r.bits.length=s.report.tailWidth) (residual : List Bool × Bool) :
    ¬ s.Returns w n r residual := by
  let x := fun i : Fin s.report.tailWidth => r.bits.get (Fin.cast len.symm i)
  have eq : List.ofFn x=r.bits := by
    apply List.ext_getElem (List.length_ofFn.trans len.symm)
    intro j hj hj'
    simp [x]
  have absent := fixed_native_absent s.report s.initial s.assignment s.boundary s.bundles unsigned bad hw profile clock
  have run := absent x residual.1 residual.2
  simpa only [eq,Returns,augmented] using run

end DiagonalTallyCellReports.AssignedCell

namespace Packing.Inherited.FinalCell

open Crossing CellAddresses CellSparse

variable {D M np ns C : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (c : Fin C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
    (portID : P ↪ Fin np) (owner : Fin ns → ℕ) (state : Site.Programs N)

local notation3 "key" => (fun v => (cell v).val)
local notation3 "progs" => (fun v => (state v).program)
local notation3 "size" => (fun v => (state v).program.size)

/-- The original finite core guard and the genuine native owner-numbered
directory give the same result on every trailing report spelling. -/
theorem finite_guarded_tail (reports : List (List ℕ)) (ho : ∀ v,owner (siteID v)=(cell v).val)
    (hin : ∀ v,(state v).program.incoming=incoming N v) (schema : ∀ v,(state v).program.Schema)
    (locality : ∀ v,(state v).program.Local) (relative : ∀ v,(state v).program.RelativeBoxes)
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c size) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) (tail : List Bool) :
    let D := directory owner N key siteID edgeID portID progs c.val reports
    let pre := bank N cell c size g a x
    D.guardedObservations (lookup (pre++tail))=D.guardedObservations (lookup pre) := by
  let widths := FinalReports.bank_sizes N cell progs c
  let gn := g ∘ Fin.cast widths.1
  let an := a ∘ Fin.cast widths.2.1
  let xn := x ∘ Fin.cast widths.2.2
  have eq := FinalTies.bank_nat N cell c progs g a x
  change bank N key c.val size gn an xn=bank N cell c size g a x at eq
  have same := guarded_tail N key c.val siteID edgeID portID owner progs reports ho hin schema locality relative gn an xn tail
  change (directory ..).guardedObservations (lookup (bank N key c.val size gn an xn++tail))=
    (directory ..).guardedObservations (lookup (bank N key c.val size gn an xn)) at same
  simpa only [eq] using same

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P134
section


-- ORIGINAL MODULE OAI.Fused.W0122
section


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkPrep
section
/-! # The work and extent computed at every true leaf of an outer compilation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.PhysicalEpochs Packing.Inherited Packing.Inherited.WorkWords Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

local notation "stagePins" => S.source.StatePins S.last (S.high (offset S start t)) V E w
local notation "outer" => Pins S start shape w
local notation "child" => WithWidths (outer t) (Shape.sites (shape t)) w
local notation "leafPins" => WithWidths (stagePins 0) (V 0) w
local notation3 "leafData" => Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (S.level (offset S start t) 0+1) ⊕ ↥(S.source.catalog 0)

variable (hv : V 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).sites) {n : ℕ} (p : WorkWords.Ports n) (fit : V 0 ≤ 2^w)

/-- The true batched subdivision, with the inherited work and its updated extent at each
scheduled site. The two static port arrays are shared by all children. -/
noncomputable def widthPre : Frame (Fin (fan S) × child) (Fin (fan S) × leafPins) :=
  Prep.batch (s := shape t) (V := V 0) (E := E 0) (w := w) (k := fan S) (Old := outer t)
    (B := leafData) ⌈S.budget/S.radius⌉₊ hv p fit A.pre

theorem widthPre_size : (A.widthPre hv p fit).size ≤ A.pre.size + 1 + fan S*Prep.charge (V 0) (E 0) n w :=
  Prep.batch_size (s := shape t) (V := V 0) (E := E 0) (w := w) (k := fan S) (Old := outer t)
    (B := leafData) ⌈S.budget/S.radius⌉₊ hv p fit A.pre

variable (y : Fin (fan S) → WithWidths (Pins S start shape w t) (shape t).sites w → Bool)

/-- Geometric pins from this common pass are the previously compiled subdivision pins. -/
theorem widthPre_geo (i : Fin (fan S)) (j : stagePins 0) :
    (A.widthPre hv p fit).eval (Function.uncurry y) (i,.inl j) = A.pre.eval (fun z => y z.1 (.inl z.2)) (i,j) :=
  Prep.batch_geo (s := shape t) (V := V 0) (E := E 0) (w := w) (k := fan S) (Old := outer t)
    (B := leafData) ⌈S.budget/S.radius⌉₊ hv p fit A.pre (Function.uncurry y) i j

variable (rows : A.epoch.F.SiteRows)
variable (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
variable (old : ∀ i, Site.Programs (c i).val.pack.layout)
variable (port : WorkWords.Ports (rows.nPort 0))
local notation3 (prettyPrint := false) "a" => (A.epoch.run c).flat

/-- Attached exterior arguments have the same integer site address after the actual
subdivision. Their constant widths and zero padding also carry into its named leaves. -/
theorem widthPre_ports
    (portOK : ∀ i, port.Reads (c i).val.pack.layout (c i).val.rows.site (rows.ports 0))
    (i : Fin (fan S)) :
    port.Reads (a i).val.placed.pack.layout (a i).val.names.sites (rows.ports 0) := by
  have loc (z : Port (fan S) P t) :
      ((a i).val.names.sites ((a i).val.placed.pack.layout.attach z)).val =
        ((c i).val.rows.site ((c i).val.pack.layout.attach z)).val := by
    let atRow (u : Inner S start t V E cap w P bits 0) := (u.val.names.sites (u.val.placed.pack.layout.attach z)).val
    exact (congrArg atRow (congrFun (A.returned c).leaves i)).trans ((A.input c).originalSiteRow i z)
  exact ⟨fun z => ((portOK i).attach z).trans (loc z).symm,(portOK i).size,(portOK i).hole⟩

/-- The complete geometric result on the real named child. -/
theorem widthPre_assigned (geo : ∀ i, y i ∘ Sum.inl = (c i).val.words) (i : Fin (fan S)) :
    (fun j => (A.widthPre hv p fit).eval (Function.uncurry y) (i,.inl j)) = (a i).val.words := by
  have hc : (fun z : Fin (fan S) × outer t => y z.1 (.inl z.2)) = childWords c := by
    funext z
    exact congrFun (geo z.1) z.2
  funext j
  rw [A.widthPre_geo hv p fit y i j,hc]
  exact congrFun (A.epoch.initial c i) j

/-- Physical readback of both augmented pre-frame columns on every child of the actual
compiled epoch. The same bound and same fixed gate program handle all admissible tuples. -/
theorem widthPre_covers (geo : ∀ i, y i ∘ Sum.inl = (c i).val.words)
    (previous : ∀ i, WorkWords.Covers (c i).val.rows.site (fun v => (old i v).program.size) (assignedColumn true) (y i))
    (portOK : ∀ i, port.Reads (c i).val.pack.layout (c i).val.rows.site (rows.ports 0))
    (width : ∀ j, port.width j < 2^w)
    (room : ∀ i v, (A.epoch.installedPrivatePrograms rows c old i v).program.size < 2^w)
    (i : Fin (fan S)) (b : Bool) :
    WorkWords.Covers (a i).val.names.sites
      (fun v => let s := (A.epoch.installedPrivatePrograms rows c old i v).program; if b then s.size else s.work)
      (assignedColumn b) (fun j => (A.widthPre hv port fit).eval (Function.uncurry y) (i,j)) := by
  let g := A.pre.eval (fun z => y z.1 (.inl z.2))
  let x := Sum.elim (Function.uncurry y) g
  let readOld := Prep.prevPin (Old := outer t) (s := shape t) (V := V 0) (E := E 0) (w := w)
    (B := leafData) i
  let ep := Prep.endPin (s := shape t) (Old := outer t) (V := V 0) (E := E 0) (w := w)
    (B := leafData) i
  let prev := Frame.initial (Sum.inl (β := Bool) ∘ readOld)
  let aug := (constants _).eval x
  have oldRead : WorkWords.Covers (c i).val.rows.site (fun v => (old i v).program.size) prev aug :=
    (previous i).of_bits (fun r j => by
      rw [show prev.eval aug (r,j) = aug (.inl (readOld (r,j))) from Frame.initial_eval ..]
      rw [show aug = Sum.elim x id from constants_eval x]
      exact (Frame.initial_eval (fun z : Fin (shape t).sites × Fin w => (Sum.inr (z.1,true,z.2) : child))
        (y i) (r,j)).symm)
  have sub := A.installedWork_covers rows c old i hv prev aug oldRead
  have hc : (fun z : Fin (fan S) × outer t => y z.1 (.inl z.2)) = childWords c := by
    funext z
    exact congrFun (geo z.1) z.2
  have saved : (fun j => g (i,j)) = (a i).val.words := by
    dsimp only [g]
    rw [hc]
    exact A.epoch.initial c i
  let placed := (a i).val.placed
  let dir := (a i).val.names
  have ready : Shortening.PublicEndpoints.Represents placed.pack.layout dir.sites dir.cables dir.dummy (x ∘ ep) := by
    have eq : x ∘ ep = ((a i).val.words ∘ Sum.inr) ∘ Sum.inr := by
      funext j
      exact congrFun saved (.inr (.inr j))
    rw [eq]
    exact (a i).property.reads.geometry.names
  have hp := A.widthPre_ports rows c port portOK i
  have out := Prep.cell_covers ⌈S.budget/S.radius⌉₊ hv readOld ep port fit placed.pack.layout dir.sites dir.cables dir.dummy
    (rows.ports 0) x (A.epoch.installedPrivatePrograms rows c old i) sub ready hp width (room i) b
  apply out.of_bits
  intro r j
  simp only [assignedColumn,Frame.initial_eval,column,Frame.select_eval]
  exact Prep.batch_width (s := shape t) (B := leafData) ⌈S.budget/S.radius⌉₊ hv port fit A.pre
    (Function.uncurry y) i b r j

/-- The actual per-tile bank budget before subdivision pays for the extent of every
new leaf, including the previous tape and all of its new incident wires. -/
theorem widthPre_room {B : ℕ}
    (within : ∀ i, SiteCap (c i).val.route (Subdivision.publicProgramData (old i)) true B)
    (bound : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*B < 2^w) (i : Fin (fan S)) (v) :
    (A.epoch.installedPrivatePrograms rows c old i v).program.size < 2^w := by
  let leaf := A.epoch.view 0 ((A.epoch.run c).flat i)
  let pr := A.epoch.installedPrivatePrograms rows c old i
  let data := Subdivision.publicProgramData pr
  let tile := fun u => productAddress (S.level (offset S start t) 0) (leaf.site u)
  have cap := A.epoch.installedPrivatePrograms_bank_within rows c old true B within i (tile v)
  have loaded := InheritedBank.payload_incoming_le leaf.pack.layout data.prior data.payload v (fun u => tile u = tile v) rfl
  have size : (pr v).program.size ≤ data.payload v+incoming leaf.pack.layout v :=
    Nat.add_le_add (Nat.le_add_right _ _) (pr v).size.le
  exact size.trans_lt ((loaded.trans ((Nat.le_add_left _ 1).trans cap)).trans_lt bound)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenPrepRoom
section
/-! # Width of the actual subdivision banks at a compiled epoch input

A retained bank stores the old site's entire program followed by the new incoming words.
At a relay the new incoming words are also part of the installed bank. The tracked
child capacity therefore pays for all three numerical guards of the frozen prep writer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Diagonal.ExternalSew Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.PhysicalEpochs Packing.Inherited Shortening.PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem raw_room {D d j np w : ℕ} {P K : Type} [Field K] [fin : Fintype P]
    {bits : P → ℕ} (outFin : Fintype P) {L δ : ℝ} {hδ : 0 < δ} {s : Shape}
    (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hδ)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L)
    (hl : j = d) (hp : init.pack = p) (hr : HEq init.routes r)
    (row : Rows s p.layout) (old : @Site.Programs D P fin bits p.layout) (ports : P ↪ Fin np)
    (fit : let orig := congrArg Pack.layout hp.symm
      let saved := congrArg (fun q => q.pack.layout) init.realizes.symm
      let raw := RowTrace.sameRows orig row
      let new := raw.siteRoutes init.routes δ
      let prior := @samePrivatePrograms D P fin bits _ _ orig old
      let sub := @Subdivision.subdividePrivatePrograms D _ _ np P outFin bits init.pack.layout
        (init.routes.routes δ) raw.edge new.edge ports (changePrivateInstance (fin := fin) (fin' := outFin) _ prior)
      let actual := @samePrivatePrograms D P outFin bits _ _ saved sub
      ∀ v, (actual v).program.size < 2^w) :
    (∀ v, @incoming D P fin bits p.layout v < 2^w) ∧ (∀ v, @incoming D P fin bits (r.subdivided δ).layout v < 2^w) ∧
      ∀ v, (old v).program.size + @incoming D P fin bits (r.subdivided δ).layout (.inl v) < 2^w := by
  obtain rfl : outFin = fin := Subsingleton.elim _ _
  subst d; subst p
  obtain rfl := eq_of_heq hr
  rcases init with ⟨p,r,rfl⟩
  let new := row.siteRoutes r δ
  let sub := Subdivision.subdividePrivatePrograms p.layout (r.routes δ) row.edge new.edge ports old
  have bound (v) : (sub v).program.size < 2^w := fit v
  have retained (v) : (old v).program.size + incoming (r.subdivided δ).layout (.inl v) < 2^w :=
    bound (.inl v)
  refine ⟨?_,?_,retained⟩
  · intro v
    calc incoming p.layout v = (old v).program.incoming := (old v).size.symm
         _ ≤ (old v).program.size := Nat.le_add_left _ _
         _ < 2^w := (Nat.le_add_right _ _).trans_lt (retained v)
  · intro v
    calc incoming (r.subdivided δ).layout v = (sub v).program.incoming := (sub v).size.symm
         _ ≤ (sub v).program.size := Nat.le_add_left _ _
         _ < 2^w := bound v

variable {D m start T t w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

set_option maxHeartbeats 1600000 in
/-- The real child tile capacity and the actual leaf word bound imply all three guards on
the raw route consumed by the selected prep writer, before it is renamed to its saved layout. -/
theorem prep_room (rows : A.epoch.F.SiteRows)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout) {B : ℕ}
    (childCap : ∀ i, SiteCap (c i).val.route (Subdivision.publicProgramData (old i)) true B)
    (leafFit : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*B < 2^w) (i : Fin (fan S)) :
    (∀ v, incoming (c i).val.pack.layout v < 2^w) ∧
      (∀ v, incoming ((routes deep ht c i).subdivided S.radius).layout v < 2^w) ∧
      ∀ v, (old i v).program.size+incoming ((routes deep ht c i).subdivided S.radius).layout (.inl v) < 2^w := by
  let run := (A.returned c).run
  exact raw_room (P := Port (fan S) P t) (fin := portFintype (P := P) (k := fan S) (b := t))
    (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0))
    (run.flat i).val.placed (run.initialSites i) (c i).val.pack (routes deep ht c i)
    (S.start_level (offset S start t)) (run.originalPack i) (run.originalRoutes i)
    (c i).val.rows (old i) (rows.ports 0) (A.widthPre_room rows c old childCap leafFit i)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSelectedPre
section
/-! # The actual width and frozen-record pre-frame of the selected outer machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PublicEndpoints Packing Inherited WorkWords FrozenTape EnrichedOuter
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : FrozenTape.Format) (t : ℕ) (ht : t<T)
local notation3 "shape₀" => boundaryShape S start t
local notation3 "Fmt" => ProgramSchemas.epoch S start w base t
local notation3 "new" => before S start t 0
local notation3 "leafB" => ProductSlots (Fintype.card (Cube D)) (S.level (offset S start t) 0+1) ⊕ ↥(S.source.catalog 0)
local notation3 "old" => Boundary.Pins S start (boundaryShape S start) w t
local notation3 "A" => ProductSlots (Fintype.card (Cube D)) (depth S start t+1)
local notation3 (prettyPrint := false) "widths" => (C.atLevel t ht).widthPre
variable (ports : WorkWords.Ports (portSlots S start t 0)) (fit : (before S start t 0).sites ≤ 2^w)

/-- The old route's raw endpoint pins, shared by all child tapes. -/
def priorEndpoints (j : Inputs A (shape₀).sites (shape₀).edges w w) : old := .inr (.inr j)

/-- Compute all subdivided endpoint fields, inherited and fresh records, and work widths on
the same complete tuple of actual outer children. -/
noncomputable def tapePre :
    Frame (Fin (fan S) × ProgramSchemas.outerPins S start w base t)
      (Fin (fan S) × ProgramSchemas.stagePins S start w base t 0) :=
  PrepBatch.batch (s := shape₀) (extra := interiors S) (B := leafB) Fmt (priorEndpoints (S := S) (start := start) (w := w) t)
    ports fit ((widths) rfl ports fit)

/-- Explicit cost of the batch, charged to the original geometric subdivision once.
Each leaf contributes its width directory and its actual old-tape lookup and fresh record rows. -/
theorem tapePre_size : (tapePre C base t ht ports fit).size ≤ (C.atLevel t ht).pre.size +
    4 + fan S * Prep.charge (new).sites (new).edges (portSlots S start t 0) w +
    ∑ i : Fin (fan S), PrepBatch.leafCharge (B := leafB) (s := shape₀) (extra := interiors S) Fmt
      (priorEndpoints (S := S) (start := start) (w := w) t) ports fit i := by
  have batch := PrepBatch.batch_size (s := shape₀) (extra := interiors S) (B := leafB) Fmt
    (priorEndpoints (S := S) (start := start) (w := w) t) ports fit ((widths) rfl ports fit)
  have pre := (C.atLevel t ht).widthPre_size (hv := rfl) ports fit
  let charge := fan S * Prep.charge (new).sites (new).edges (portSlots S start t 0) w
  let leaves := ∑ i : Fin (fan S), PrepBatch.leafCharge (B := leafB) (s := shape₀) (extra := interiors S) Fmt
    (priorEndpoints (S := S) (start := start) (w := w) t) ports fit i
  have prep : ((widths) rfl ports fit).size ≤ (C.atLevel t ht).pre.size+1+charge := pre
  have combined : (tapePre C base t ht ports fit).size ≤ ((widths) rfl ports fit).size+3+leaves := batch
  change _ ≤ (C.atLevel t ht).pre.size+4+charge+leaves
  exact combined.trans ((Nat.add_le_add_right (Nat.add_le_add_right prep 3) leaves).trans (by omega))

variable (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)

/-- Both augmented geometry columns come from the very same true width-bearing pre-frame. -/
theorem tapePre_width (i : Fin (fan S)) (j : WithWidths
    (S.source.StatePins S.last (S.high (offset S start t)) (fun z => (before S start t z).sites)
      (fun z => (before S start t z).edges) w 0) (new).sites w) :
    (tapePre C base t ht ports fit).eval x (i,.inl j) =
      ((widths) rfl ports fit).eval (fun z => x (z.1,.inl z.2)) (i,j) :=
  PrepBatch.batch_geo (s := shape₀) (extra := interiors S) (B := leafB) Fmt
    (priorEndpoints (S := S) (start := start) (w := w) t) ports fit ((widths) rfl ports fit) x i j

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenPrepImage
section
/-! # Complete record images in the attained child subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.PrepBatch

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicEndpoints
open PackedHistoryCircuit WorkWords Subdivision Diagonal.ExternalSew.FieldExport
open VPVNP.VerifierNetwork ParseBatchSort


variable {k w np extra : ℕ} {s : Shape} (T : Format)
    {Old A B : Type} [Fintype Old] [Fintype B]
    (prior : Inputs A s.sites s.edges w w → Old) (ports : WorkWords.Ports np) (fit : (s.subdivide extra).sites ≤ 2^w)
    (pre : Frame (Fin k × WithWidths Old s.sites w)
      (Fin k × WithWidths (SavedPins B (s.subdivide extra).sites (s.subdivide extra).edges w) (s.subdivide extra).sites w))
    (x : Fin k × T.Output Old s.sites w w → Bool) (i : Fin k)

local notation3 "raw" => fun z : Fin k × WithWidths Old s.sites w => x (z.1,.inl z.2)
local notation3 "y" => pre.eval raw
local notation3 "joined" => (joint T pre).eval x

private theorem joint_eval : joined = (constants _).eval (Sum.elim x y) := by
  have sel : (Frame.initial (fun z : Fin k × WithWidths Old s.sites w => (z.1,Sum.inl z.2))).eval x = raw :=
    funext (Frame.initial_eval _ _)
  funext z
  cases z with
  | inr b => simp [joint,constants_eval]
  | inl a =>
    cases a with
    | inl u => simp [joint,constants_eval]
    | inr v => simp [joint,constants_eval,sel]

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits) (route : N.WireRoutes)
    (rows : Rows s N) (bound : ∀ e, route.interior e ≤ extra)
    (portID : P ↪ Fin np) (oldDummy : Fin s.edges → N.Site) (newDummy : Fin (s.subdivide extra).edges → (N.subdivide route).Site)
    (programs : Site.Programs N)
local notation3 "G" => N.subdivide route
local notation3 "next" => rows.subdivide route extra bound
local notation3 "F0" => oldFields (B := B) T prior ports fit i
local notation3 "F1" => newFields (B := B) (Old := Old) T ports fit i
local notation3 "wordPin" => siteWord (B := B) (Old := Old) (extra := extra) T i
local notation3 "hopPin" => hopPresent (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T i
local notation3 "priorTape" => earlier (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T i

/-- The full shared pre-frame on a genuine subdivision. The inputs here are the old and
returned public endpoint directories, both physical width words, and the previously frozen
tape. The original programs and all relay equalities have their actual new sparse owner IDs. -/
theorem batch_image
    (oldReady : Represents N rows.site rows.edge oldDummy (fun z => x (i,.inl (.inl (prior z)))))
    (newReady : Represents G (next).site (next).edge newDummy (fun z => y (i,.inl (.inr (.inr z)))))
    (live : ∀ j, y (i,.inl (.inl j)) = true ↔ j ∈ Set.range (next).edge)
    (portsOK : ports.Reads N rows.site portID) (widthFit : ∀ j, ports.width j < 2^w)
    (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
    (words : ∀ v b, value (fun j => x (i,.inl (.inr (rows.site v,b,j)))) =
      if b then (programs v).program.size else (programs v).program.work)
    (before : T.schema.Image (fun z => x (i,.inr z)) (rows.site.trans Fin.valEmbedding) (fun v => (programs v).program))
    (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming G v < 2^w)
    (room : ∀ v, (programs v).program.size + incoming G (.inl v) < 2^w) (one : 1 < 2^w) :
    (T.append (Format.subdivision s.edges np extra w)).schema.Image
      (fun j => (batch T prior ports fit pre).eval x (i,.inr j)) ((next).site.trans Fin.valEmbedding)
      (fun v => (subdividePrivatePrograms N route rows.edge (next).edge portID programs v).program) := by
  let full := Sum.elim x y
  have join := joint_eval T pre x
  have oldData : Views.EndpointData N F0 rows.site rows.edge portID joined := by
    rw [join]
    exact TerminalCells.named_endpoints ((Nat.le_add_right s.sites _).trans fit)
      (oldRead (extra := extra) (B := B) T prior i) ports.host ports.width N rows.site rows.edge oldDummy portID
      full oldReady portsOK.attach portsOK.size widthFit portsOK.hole
  have newData : Views.EndpointData G F1 (next).site (next).edge portID joined := by
    rw [join]
    exact TerminalCells.named_endpoints fit (newRead (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T i)
      ports.host ports.width G (next).site (next).edge newDummy portID full newReady
      (fun p => (portsOK.attach p).trans ((rows.subdivide_old route extra bound _).symm)) portsOK.size widthFit portsOK.hole
  have hp (j) : joined (hopPin j) = true ↔ j ∈ Set.range (next).edge := by
    simpa only [join,hopPresent,constants_eval,Sum.elim_inl,Sum.elim_inr] using live j
  have oldBits (b : Bool) (v : N.Site) : value (joined ∘ wordPin b (rows.site v)) =
      if b then (programs v).program.size else (programs v).program.work := by
    simpa only [join,siteWord,constants_eval,Sum.elim_inl,Function.comp_def] using words v b
  have prev : (priorTape).eval joined = fun j => x (i,.inr j) := by
    funext j
    simp only [join,earlier,Frame.initial_eval,constants_eval,Sum.elim_inl]
  have priorImage : T.schema.Image ((priorTape).eval joined)
      ((rows.site.trans (F0).sites).trans Fin.valEmbedding) (fun v => (programs v).program) := by
    rw [prev]; exact before
  have h := Gates.completeTape_image rows route bound portID F0 F1 (wordPin false) (wordPin true) hopPin programs
    oldData newData oldFit newFit hp shape (fun v => oldBits false v) (fun v => oldBits true v)
    T.schema priorTape priorImage room one
  have output : (fun j => (batch T prior ports fit pre).eval x (i,.inr j)) =
      (leaf (B := B) T prior ports fit i).eval joined := funext (batch_tape T prior ports fit pre x i)
  rw [output]; exact h

end Packing.Inherited.FrozenTape.PrepBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSelectedPreRead
section
/-! # Exact sparse program image on every selected physical epoch input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape EnrichedOuter ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

private theorem endpoints_at_names {D l d V E w : ℕ} {P K B : Type} {bits : P → ℕ}
    (p : PlacedPack D P bits K (Cube D) l) (p' : PlacedPack D P bits K (Cube D) d)
    (dir : Directory p V E) (dir' : Directory p' V E) (level : l = d) (hp : HEq p p') (hd : HEq dir dir')
    (y : WorkWords.SavedPins B V E w → Bool)
    (ready : PublicEndpoints.Represents p.pack.layout dir.sites dir.cables dir.dummy (fun z => y (.inr (.inr z))))
    (live : ∀ i, y (.inl i) = true ↔ i ∈ Set.range dir.cables) :
    PublicEndpoints.Represents p'.pack.layout dir'.sites dir'.cables dir'.dummy (fun z => y (.inr (.inr z))) ∧
      ∀ i, y (.inl i) = true ↔ i ∈ Set.range dir'.cables := by
  subst d
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hd
  exact ⟨ready,live⟩

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : FrozenTape.Format) (t : ℕ) (ht : t<T)
    (ports : WorkWords.Ports (portSlots S start t 0)) (fit : (before S start t 0).sites ≤ 2^w)
    (c : Fin (fan S) → Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)

local notation3 "comp" => C.atLevel t ht
local notation3 (prettyPrint := false) "W" => (comp).widthPre rfl ports fit
local notation3 (prettyPrint := false) "input" => fun z : Fin (fan S) × Boundary.OuterWidthPins S start (boundaryShape S start) w t => x (z.1,.inl z.2)
local notation3 "shape₀" => boundaryShape S start t
local notation3 "Fmt" => ProgramSchemas.epoch S start w base t
local notation3 "outFmt" => ProgramSchemas.stage S start w base t 0
local notation3 "leafB" => ProductSlots (Fintype.card (Cube D)) (S.level (offset S start t) 0+1) ⊕ ↥(S.source.catalog 0)

/-- The checked subdividing gate output contains exactly the raw route's occupied hops
and its true new endpoint rows. This identifies the actual leaf with its public source
before the private-program transport at that same leaf. -/
theorem pre_names (geometry : ∀ i, (fun j => x (i,.inl (.inl j))) = (c i).val.words) (i : Fin (fan S)) :
    let p := (c i).val.pack
    let route := routes deep ht c i
    let names := (c i).val.rows.siteRoutes route S.radius
    let y := fun z => (W).eval input (i,.inl z)
    PublicEndpoints.Represents (route.subdivided S.radius).layout names.site names.edge
      (RouteRows.stripeDummy p route (c i).val.rows (c i).val.dummy) (fun z => y (.inr (.inr z))) ∧
      ∀ j, y (.inl j) = true ↔ j ∈ Set.range names.edge := by
  intro p route names y
  let a := (comp).input c
  let z := (a.flat i).val
  have childEq : (fun j : Fin (fan S) × Boundary.Pins S start (boundaryShape S start) w t =>
      x (j.1,.inl (.inl j.2))) = childWords c := funext fun j => congrFun (geometry j.1) j.2
  have same : y = z.words := by
    funext j
    have hj := (comp).widthPre_geo rfl ports fit (fun u v => x (u,.inl v)) i j
    exact hj.trans ((congrArg (fun f => (comp).pre.eval f (i,j)) childEq).trans (congrFun (a.initialWords i) j))
  let original := RouteRows.initialDirectory p route (c i).val.rows (c i).val.dummy S.radius_pos
  have loc := RouteRows.actual_initial S.radius_pos z.placed (a.initialSites i) p route
    (S.start_level (offset S start t)) (a.originalPack i) (a.originalRoutes i)
  have chk := endpoints_at_names z.placed (route.initialPlacedPack S.radius_pos) z.names original
    (S.start_level (offset S start t)) loc (a.names i) z.words
    (a.flat i).property.reads.geometry.names (a.flat i).property.reads.present
  rw [same]; exact chk

variable (port : Port (fan S) P t ↪ Fin (portSlots S start t 0))
    (seedNum : ∀ i : Fin S.rounds, ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
local notation3 (prettyPrint := false) "privateRows" => (comp).program.privateSiteRows port seedNum

/-- Every real named child at the first inner stage receives the complete executable
row sequence of its genuine installed program, with no geometry-specific tape input. -/
theorem tapePre_image (i : Fin (fan S))
    (geometry : ∀ j, (fun z => x (j,.inl (.inl z))) = (c j).val.words)
    (widths : ∀ v b, value (fun j => x (i,.inl (.inr ((c i).val.rows.site v,b,j)))) =
      if b then (old i v).program.size else (old i v).program.work)
    (previous : (Fmt).schema.Image (fun z => x (i,.inr z)) ((c i).val.rows.site.trans Fin.valEmbedding)
      (fun v => (old i v).program))
    (portOK : ports.Reads (c i).val.pack.layout (c i).val.rows.site port)
    (widthFit : ∀ j, ports.width j < 2^w) (one : 1 < 2^w)
    (oldFit : ∀ v, incoming (c i).val.pack.layout v < 2^w)
    (newFit : ∀ z, incoming ((routes deep ht c i).subdivided S.radius).layout z < 2^w)
    (room : ∀ v, (old i v).program.size + incoming ((routes deep ht c i).subdivided S.radius).layout (.inl v) < 2^w) :
    (outFmt).schema.Image (fun z => (tapePre C base t ht ports fit).eval x (i,.inr z))
      ((((comp).epoch.run c).flat i).val.names.sites.trans Fin.valEmbedding)
      (fun v => ((comp).epoch.installedPrivatePrograms privateRows c old i v).program) := by
  let row := (c i).val.rows
  let rt := routes deep ht c i
  let p := (c i).val.pack
  let next := row.siteRoutes rt S.radius
  let raw := priorEndpoints (S := S) (start := start) (w := w) t
  have original : PublicEndpoints.Represents p.layout row.site row.edge (c i).val.dummy
      (fun z => x (i,.inl (.inl (raw z)))) := by
    have read : (fun z => x (i,.inl (.inl (raw z)))) =
        (fun z => (c i).val.words (.inr (.inr z))) := funext fun z => congrFun (geometry i) (raw z)
    rw [read]
    exact (c i).property.ready.names
  obtain ⟨endpoints,alive⟩ := pre_names C base t ht ports fit c x geometry i
  have img := PrepBatch.batch_image (B := leafB) (extra := interiors S) (s := shape₀) Fmt raw ports fit W x i
    p.layout (rt.routes S.radius) row (Rows.route_interior_le rt S.radius) port (c i).val.dummy
    (RouteRows.stripeDummy p rt row (c i).val.dummy) (old i)
    original endpoints alive portOK widthFit (Subdivision.Gates.siteRoutes_length rt S.radius) widths previous oldFit newFit room one
  exact (comp).installedTape_image privateRows c old i rfl (outFmt).schema
    (fun z => (tapePre C base t ht ports fit).eval x (i,.inr z)) img

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalSewnSelectedAux
section
/-! # Cost of the staged private extent on the frozen terminal input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Cover Cover.AddressCircuit Packing Packing.CellAddressCircuit
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork
open Packing.Inherited.FrozenTape
open scoped Classical

variable {I X Geo Move : Type} [Fintype I] [Fintype X] [Fintype Geo] [Fintype Move]
    {q d V E C b w n reserve : ℕ} (enum : Fin q ≃ I)
    (number : (I → Deck (d+1)) ≃ Fin C) (cf : C ≤ 2^b)
    (fmt : Format) (read : RouteRows.Pins Move q (d+1) V E w → Geo)
    (p : Params) (vf : V ≤ 2^w) (host width : Fin n → ℕ) (name : ℕ → ℕ → ℕ)

local notation "Γ" => (X ⊕ Fin reserve) ⊕ fmt.Output Geo V w w
local notation "Z" => Wires Move q d V E w b
local notation3 (prettyPrint := false) "route₀" =>
  (Retained.Terminal.route (X := X) (Geo := Geo) (reserve := reserve) (a := V) (w := w) (d := w) fmt).select read
local notation3 (prettyPrint := false) "width₀" =>
  Retained.Terminal.width (X := X) (Geo := Geo) (reserve := reserve) (a := V) (w := w) (d := w) fmt true

/-- Terminal site owners and retained extents are read from the same
augmented output, using one shared lookup for all the routed site names. -/
noncomputable def frozenPrimary : Frame Γ Z := boundFrame enum number cf route₀ width₀

local notation3 (prettyPrint := false) "primary₀" =>
  frozenPrimary (X := X) (reserve := reserve) enum number cf fmt read
local notation3 (prettyPrint := false) "B₀" =>
  FieldExport.fields (TerminalCells.fields (Move := Move) (q := q) (d := d) (E := E) vf cf host width) p name
local notation3 (prettyPrint := false) "source₀" => stagedSource B₀ (withSewnFields primary₀)
local notation3 (prettyPrint := false) "save₀" =>
  Retained.Terminal.saved (X := X) (Geo := Geo) (reserve := reserve) (a := V) (w := w) (d := w) fmt

omit [Fintype I] in
/-- Reading the saved output needs no gates. The bound includes both the
finite-cover lookup and the incidence scan defining the private extent
after exterior sewing, charged to the actual sewn cable and port rectangle. -/
theorem frozen_staged_cost {R L : ℕ}
    (rows : 1+count V (E+p.slots) ((p.R+1)*p.sites) C ≤ R)
    (key : keyWidth q (d+1) ≤ L) (bits : b ≤ L) (word : w ≤ L) (depth : Nat.clog 2 R ≤ L) :
    (source₀).size + (save₀).size ≤ 433004*R*(L+1)^3 := by
  have room : C+V ≤ R := by unfold count at rows; omega
  have hr : 0<R := by omega
  have owner := owner_cost (E := E) (w := w) (Move := Move) enum number cf room hr key bits depth
  have primary := boundFrame_size enum number cf route₀ width₀
  simp only [Frame.select_size, Retained.Terminal.route_size, Retained.Terminal.width_size, zero_add] at primary
  have pc : (primary₀).size ≤ 1000*R*(L+1)^3+2 := primary.trans (Nat.add_le_add_right owner 2)
  have raw := withSewnFields_size primary₀
  have staged := staged_routing_cost (src := withSewnFields primary₀) B₀ rows word depth
  have positive : 1 ≤ R*(L+1)^3 := Nat.mul_pos hr (pow_pos (Nat.succ_pos L) 3)
  rw [Retained.Terminal.saved_size,Nat.add_zero]
  simp only [Nat.mul_assoc] at staged pc ⊢
  omega

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalDirectStagedCost
section
/-! # Gate cost of the bare frozen route used by the original-bundle sorter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.CellAddressCircuit Diagonal.ExternalSew FieldExport
open Packing.Inherited.FrozenTape VPVNP.VerifierNetwork

theorem select_id {X Y : Type} [Fintype X] [Fintype Y] (f : Frame X Y) : f.select id = f := by
  rcases f with ⟨⟨frag,wire⟩⟩
  unfold Frame.select
  congr 2
  funext i
  simp [Function.comp_apply]

variable {I X Move : Type} [Fintype I] [Fintype X] [Fintype Move]
    {q d V E C b w n reserve : ℕ} (enum : Fin q ≃ I)
    (number : (I → Deck (d+1)) ≃ Fin C) (cf : C ≤ 2^b)
    (fmt : Format) (p : Params) (vf : V ≤ 2^w) (host width : Fin n → ℕ) (name : ℕ → ℕ → ℕ)

local notation "RoutePins" => RouteRows.Pins Move q (d+1) V E w
local notation3 (prettyPrint := false) "route" => Retained.Terminal.route (X:=X) (Geo:=RoutePins) (reserve:=reserve) (a:=V) (w:=w) (d:=w) fmt
local notation3 (prettyPrint := false) "extent" => Retained.Terminal.width (X:=X) (Geo:=RoutePins) (reserve:=reserve) (a:=V) (w:=w) (d:=w) fmt true
local notation3 (prettyPrint := false) "fields" => FieldExport.fields (TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=E) vf cf host width) p name

omit [Fintype I] in
/-- Use the raw route and extent outputs directly. Selection by identity
has no effect on wire references, including the two enumerations of the
finite route-pin rectangle. -/
theorem direct_staged_cost {R L : ℕ} (rows : 1+count V (E+p.slots) ((p.R+1)*p.sites) C ≤ R)
    (key : keyWidth q (d+1) ≤ L) (bits : b ≤ L) (word : w ≤ L) (depth : Nat.clog 2 R ≤ L) :
    (stagedSource fields (withSewnFields (boundFrame enum number cf route extent))).size ≤ 433004*R*(L+1)^3 := by
  have total := frozen_staged_cost (Move:=Move) (X:=X) (Geo:=RoutePins) (reserve:=reserve) enum number cf fmt id
    p vf host width name rows key bits word depth
  rw [Retained.Terminal.saved_size,Nat.add_zero] at total
  unfold frozenPrimary at total
  rw [select_id] at total
  exact total

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnProgramCharges
section
/-! # Charges of the actual private program after exterior wiring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Inherited InheritedBank CellSparse Crossing Shortening Diagonal.ExternalSew
open scoped Classical BigOperators

private theorem stage_blocks (s : Site) (n : ℕ) (runs : List Interval) :
    (stage s n runs).directory.blocks = s.directory.blocks := by
  change Directory.resolvedRows s.boxes (stage s n runs).rows = Directory.resolvedRows s.boxes s.rows
  have none : Directory.resolvedRows s.boxes (runs.map (Interval.record s)) = [] := by
    apply Directory.resolvedRows_wires
    intro r hr id base count step
    obtain ⟨run,_,rfl⟩ := List.mem_map.mp hr
    cases h : run.source <;> simp [Interval.record,h]
  rw [stage_rows,Directory.resolvedRows_append,none,List.append_nil]

private theorem recordWords (s : Site) (runs : List Interval) :
    ((runs.map (Interval.record s)).flatMap Packet.record).length ≤ 9*runs.length := by
  induction runs with
  | nil => simp
  | cons run tail ih =>
    simp only [List.map_cons,List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have n : (Packet.record (Interval.record s run)).length ≤ 9 := by
      cases h : run.source with
      | none => rw [Interval.record,h]; exact (by decide : 6 ≤ 9)
      | some j => rw [Interval.record,h]; exact le_rfl
    omega

private theorem recordGuards (s : Site) (runs : List Interval) :
    ((runs.map (Interval.record s)).map Record.guardMassBound).sum = 1024*runs.length := by
  induction runs with
  | nil => rfl
  | cons run tail ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,ih]
    cases h : run.source <;> simp [Interval.record,h,Record.guardMassBound,Nat.add_comm]

/-- Sewing adds only a bounded-size zero or equality guard per actual run;
the repeated tables and the number of factor observations stay on their original site. -/
theorem stage_charges (s : Site) (n : ℕ) (runs : List Interval) :
    (stage s n runs).staticNodes ≤ s.staticNodes+1034*runs.length ∧
      (stage s n runs).expandedLoad=s.expandedLoad+s.incoming := by
  constructor
  · have words := recordWords s runs
    simp only [Site.staticNodes,stage_blocks,stage_rows,Directory.recordNodes,Packet.fieldList,
      List.length_cons,List.flatMap_append,List.length_append,List.length_map,List.map_append,List.sum_append,
      recordGuards]
    change _ ≤ _ at words
    change _+_+_+_+_ ≤ _+1034*_
    simp only [stage]
    omega
  · simp only [Site.expandedLoad,Directory.visitCount,stage_blocks]
    change s.work+s.incoming+_=_
    omega

/-- Every emitted original-to-sewn interval owns a distinct final source lane. -/
theorem intervals_count_le {old new : ℕ} (read : Fin old → Option (Fin new)) :
    (intervals read).length ≤ old := by
  unfold intervals
  simp only [List.length_map,Finset.length_sort]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

variable {D ae ap be bp : ℕ} {A P U Free Cable : Type}
    [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (progs : Site.Programs N)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "read₀" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port

/-- The private program charges that arrive on this network's real sewn
vertex, including the zero-clamped exterior intervals. -/
theorem sewnPrograms_charges (v : N.Site) :
    let result := sewnPrograms N lane B gw freeLane owner aligned oldEdge oldPort edge port progs v
    result.program.staticNodes ≤ (progs v).program.staticNodes+1034*(incoming N v) ∧
      result.program.expandedLoad=(progs v).program.expandedLoad+incoming N v := by
  intro result
  let s := progs v
  let read := read₀ v ∘ Fin.cast s.size
  have bounds := stage_charges s.program (incoming out v) (intervals read)
  have count := intervals_count_le read
  refine ⟨bounds.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (count.trans_eq s.size)) _),?_⟩
  exact bounds.2.trans (congrArg (s.program.expandedLoad+·) s.size)

open Finset


/-- Count all the public row words and the private visits of the full staged
directory in a region, using the predecessor's true incidence widths. -/
theorem sewnPrograms_region (test : N.Site → Prop) :
    let result := sewnPrograms N lane B gw freeLane owner aligned oldEdge oldPort edge port progs
    localRecords out true result.fullFields.prior result.fullFields.payload test ≤
      localRecords out true progs.fullFields.prior progs.fullFields.payload test +
        1035*testedWidth (incoming N) test := by
  intro result
  have hs : testedWidth (fun v => boxCost true (result v).program.staticNodes (result v).program.expandedLoad) test ≤
      testedWidth (fun v => boxCost true (progs v).program.staticNodes (progs v).program.expandedLoad) test +
      1035*testedWidth (incoming N) test := by
    unfold testedWidth
    rw [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro v _
    by_cases hv : test v
    · simp only [ite_eq_left hv,boxCost,recordCost,ite_true]
      have b := sewnPrograms_charges N lane B gw freeLane owner aligned oldEdge oldPort edge port progs v
      change (result v).program.staticNodes ≤ _ ∧ (result v).program.expandedLoad = _ at b
      omega
    · simp [hv]
  unfold localRecords
  rw [show ∀ a b c d extra : ℕ, a+b+c+d+extra = a+extra+b+c+d by intros; omega]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hs _) _) _

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0125
section


-- SOURCE OAI.Computability.BorderVNP.PackedBankTerminalSiteCaps
section
/-! # The three terminal compiler bounds from a selected machine's bottom programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing Inherited PhysicalEpochs EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : SiteSchedule e} {start T : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {w np : ℕ} (C : Compiled bits deep budget cap w) (leaf : P ↪ Fin np)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ) (bottom : Admissible
      (Boundary.Good (S := S) (start := start) (bits := bits) (shape := boundaryShape S start) (w := w) budget) 0)
    (base : Site.Programs bottom.val.pack.layout)

/-- The selected terminal compiler has a small public load, a separate full stored
load and a local scalar limit on every actual site. -/
theorem Compiled.terminalCompilerCaps (hm : 0 < m) (Bpub Bfull U₀ : ℕ)
    (pub : SiteCap bottom.val.route base.bankFields false Bpub)
    (full : SiteCap bottom.val.route base.fullFields true Bfull)
    (scalar : ∀ v, let s := (base v).program
      s.ScalarBound (max U₀ (max 1 s.size))) (q : (packHistory bottom C.machine.epoch T).Index)
    (code : (Cube D → Deck (depth S start T+1)) ↪ ℕ) (c : ℕ) :
    let state := ((packHistory bottom C.machine.epoch T).term q).val
    let N := (flattenPack T state.pack).layout
    let pr := C.machine.terminalPrivatePrograms (C.privateSiteRows leaf seeds) number bottom base q
    let owner := fun v => code (reduceMove (depth S start T) (state.route.origin v))
    let L := S.publicProgramFactor^T*Bfull
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    1+FinalCell.publicLoad N owner (fun v => (pr v).program) c ≤ S.publicProgramFactor^T*Bpub ∧
    (∀ ex, 1+localRecords N ex (fun v => (pr v).program.staticNodes) (fun v => (pr v).program.expandedLoad)
      (fun v => owner v=c) ≤ L) ∧
    ∀ v, (pr v).program.ScalarBound (max U₀ (coeff*(L+1))) := by
  intro state N pr owner L coeff
  have expanded : SiteCap bottom.val.route base.bankFields true Bfull := by
    intro tile
    have fit := bankRecords_le bottom.val.pack.layout base base.fullFields true (fun v => ⟨(base v).program.publicNodes_le_staticNodes,le_rfl⟩)
      (fun v => reduceMove (depth S start 0) (bottom.val.route.origin v) = tile)
    exact (Nat.add_le_add_left fit 1).trans (full tile)
  exact ⟨C.machine.terminalPrivatePrograms_publicLoad (C.privateSiteRows leaf seeds) number bottom base Bpub pub q code c,
    fun ex => C.machine.terminalPrivatePrograms_fullLoad (C.privateSiteRows leaf seeds) number bottom base Bfull full q code c ex,
    C.terminalPrivatePrograms_localScalars_of_extent leaf seeds number bottom base hm Bfull U₀ expanded scalar q⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReachedSparseInputs
section
/-! # Sparse packet submission on the exact reached public preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM TeamContraction CompactMachine BorderVNP.Cube ScheduleClock CellMacro.Generator
open CellDispatch CellPacket CellSparse
open scoped Classical

variable {R n w axes b h K s : ℕ} (id : TableEntry axes b h K s → ℕ)
    (U : Fin (R+1) → PinStart SparseExterior.driver n w) {u : Fin (R+1)} (p : (U u).Prefix id)

local notation3 (prettyPrint := false) "mac" => install SparseExterior.driver n (U u).routines
local notation3 (prettyPrint := false) "v" => visits id U p
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv (U u).pub mac
  (v).reports.val.2.1 (v).reports.val.2.2).symm (v).arguments

/-- The patched memory and returned typed arguments are those of the
genuine preparation; both the originating logical row and its physical
compressed bits survive relocation along the stated native return. -/
theorem source_of_launched {built : Memory w}
    (address : built=(stages).2.1.val.2.2)
    (arg : SparseCallInput (U u).pub built) (decoded : SparseArgumentCells n arg)
    (input : ℕ → CellInput) (payload : ℕ → List Bool)
    (rows : decoded.rows.cells=input) (bits : decoded.rows.payload=payload) :
    ∃ data : SparseSource id U p, data.logicalAt=input ∧ data.bytesAt=payload := by
  change built=sparseMemory id U p at address
  subst built
  let data : SparseSource id U p := ⟨arg,decoded⟩
  exact ⟨data,rows,bits⟩

/-- The ownership, allocation, and sparse operand facts of the issued
native task survive the same memory identification. The clock can therefore
be checked on the very source used to reconstruct the private cell. -/
theorem source_of_recorded_launch {built : Memory w}
    (address : built=(stages).2.1.val.2.2)
    (arg : SparseCallInput (U u).pub built) (decoded : SparseArgumentCells n arg)
    (input : ℕ → CellInput) (payload : ℕ → List Bool)
    (rows : decoded.rows.cells=input) (bits : decoded.rows.payload=payload)
    {Site : Type} (arena : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (places : ℕ → Placed Site) (geometry : ℕ → ℕ) (extra : ℕ → List Record)
    (roster : ProducedRoster arena l raw places geometry extra arg)
    (saved : (m : Memory w) → SparseCallInput (U u).pub m → Prop) (more : saved built arg) :
    ∃ data : SparseSource id U p, data.logicalAt=input ∧ data.bytesAt=payload ∧
      ProducedRoster arena l raw places geometry extra data.source ∧ saved _ data.source := by
  change built=sparseMemory id U p at address
  subst built
  exact ⟨⟨arg,decoded⟩,rows,bits,roster,more⟩

/-- The suffix returned by the real argument patch ends at precisely the
final state of the positive prefix, even if that prefix's subsequent
private checks or reader entry reject. -/
theorem argument_returned_state : (v).arguments.val.2 = p.2.val.2 := by
  let F := SignedPrep.visitsEquiv id (U u).pub mac ((U u).pins p.1).val.2.1 ((U u).pins p.1).val.2.2
  calc
    _ = (F (F.symm p.2)).val.2 := (SignedPrep.visitsEquiv_outState id (U u).pub mac (v)).symm
    _ = _ := congrArg (fun z => z.val.2) (F.apply_symm_apply p.2)

/-- The same sparse physical submission already yields generated private
cells on the terminal prefix memory. The canonical report and sparse-word
readbacks are available before any independent private bank is selected. -/
theorem submitted_source_and_calls {built : Memory w} {bank : Bank w}
    (address : built=(stages).2.1.val.2.2) (arg : SparseCallInput (U u).pub built)
    (decoded : SparseArgumentCells n arg) (input : ℕ → CellInput) (payload : ℕ → List Bool)
    (rows : decoded.rows.cells=input) (bits : decoded.rows.payload=payload)
    (last : Returns (.block [Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) (U u).pub mac bank built)
    (returned : last.val.2=(v).arguments.val.2)
    (generated : ∃ c : GeneratedCells SparseExterior.driver n (U u).pub last.val.2.2,
      c.cell=input ∧ c.payload=decoded.rows.payload) :
    (∃ data : SparseSource id U p, data.logicalAt=input ∧ data.bytesAt=payload) ∧
    ∃ c : GeneratedCells SparseExterior.driver n (U u).pub p.2.val.2.2,
      c.cell=input ∧ c.payload=payload := by
  refine ⟨source_of_launched id U p address arg decoded input payload rows bits,?_⟩
  have ending := congrArg Prod.snd (returned.trans (argument_returned_state id U p))
  rw [←ending]
  obtain ⟨c,read,raw⟩ := generated
  exact ⟨c,read,raw.trans bits⟩

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPrefixSparseLauncher
section
/-! # The actual signed sparse task launcher at a returning native prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {teams n w axes b h K symbols : ℕ} (id : TableEntry axes b h K symbols → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix id)
local notation3 (prettyPrint := false) "pub" => (U agent).pub
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local notation3 (prettyPrint := false) "visit" => PinStart.visits id U p
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (visit).reports.val.2.1 (visit).reports.val.2.2).symm (visit).arguments
local notation3 (prettyPrint := false) "bank" => (stages).2.1.val.2.1

variable {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    {Site : Type}

set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before raw (R).cells
local notation "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a f orig data i.val)
local notation "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local notation "field" => SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local notation "os" => fun i => field (idx i)
local notation "sl" => batchLayout a frame ctl num
local notation "task" => fun i => ((os) i).typed sl (src i).typed
local notation "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

set_option maxHeartbeats 1600000 in
/-- Submit the padded geometry, immutable typed rows, source segments and
reported bits at the actual argument cut. The very same submission certifies
the source roster used by the per-team clock and the cells inspected at the
final byte of this public preparation. -/
theorem SparseEmission.launched_on_prefix {u v k : ℕ}
    (place : a.SparsePlacement frame ctl) (geo : SparseGeometry a f offsets ctl)
    (limit : a.endAddress w u v k<2^w) (fp : (pub 0).val=frame)
    (word : readings orig (frame+30)=w) (controls : ∀ i : Fin 37, readings orig (ctl+i.val)=a.controls i.val)
    (taskFields : (R).toLayout.Fields raw)
    (ownerOrder : ∀ i, (row i).number.val=idx i.val)
    (rank : ∀ c c' : Fin (R).cells, c<c' → raw ((R).sorted+(R).padded+((R).stops+c.val)) <
      raw ((R).sorted+(R).padded+c'.val))
    (publicEnd : ∀ c < (R).cells, (patch.placed c).publicBase+((patch.placed c).parts.flatMap Part.publicBuffer).length ≤ (R).sorted)
    (geometry : ∀ c < (R).cells, patch.geometry c=(patch.placed c).publicBase+
      ((prefixParts (patch.placed c)).flatMap Part.publicBuffer).length)
    (description : ℕ)
    (originals : ∀ c < (R).cells, ∀ j, Sum.inr j ∈ (patch.placed c).boxes →
      (R).sorted+(R).padded≤(patch.placed c).slot j ∧ (patch.placed c).slot j+description≤a.fragments.external ∧
      (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors j)).length≤description)
    (sup : ∀ c < (R).cells, ((patch.extra c).flatMap record).length ≤ (R).stride)
    (stored : ∀ i < num, MergeFields (src i) (R).tasks (R).four i patch.built)
    (sizes : ∀ i < num, ((task) i).cell.payload.length≤a.p.scratchStride ∧ (((task) i).cell.burst w).length≤a.p.burstStride)
    (paid : ∀ c < (R).cells, (R).owner raw c=(R).team →
      (CompactFrame.pack w (Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes)).length ≤ TeamScales.width n (1/2) ∧
      ((logical) c).directory.ProfileWidths ∧ SparseExterior.clock w ((logical) c).directory ((logical) c).privateWires (field c).field ≤ n^25)
    (address : patch.built=(stages).2.1.val.2.2)
    (last : Returns (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac bank patch.built)
    (returned : last.val.2=(visit).arguments.val.2) :
    (∃ data : PinStart.SparseSource id U p, data.logicalAt=logical ∧
      data.bytesAt=(fun c => Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes) ∧
      ProducedRoster a R raw patch.placed patch.geometry patch.extra data.source ∧
      data.source.count=num ∧ data.source.owned=os ∧ data.source.tasks=task ∧
      (∀ i : Fin num, data.source.owned i.val=(row i).owned (fit:=fit) (cells:=cells))) ∧
    ∃ out : GeneratedCells SparseExterior.driver n pub p.2.val.2.2, out.cell=logical ∧
      out.payload=(fun c => Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes) := by
  obtain ⟨arg,decoded,inputs,bytes,roster,len,owners,tasks,here,runs⟩ :=
    e.signed_call_input mac bank patch row place geo limit fp word controls taskFields ownerOrder rank publicEnd geometry
      description originals sup stored sizes paid
  let saved := fun (m : Memory w) (a : SparseCallInput pub m) =>
    a.count=num ∧ a.owned=os ∧ a.tasks=task ∧ ∀ i : Fin num, a.owned i.val=(row i).owned (fit:=fit) (cells:=cells)
  refine ⟨PinStart.source_of_recorded_launch id U p address arg decoded _ _ inputs bytes a R raw patch.placed patch.geometry
    patch.extra roster saved ⟨len,owners,tasks,here⟩,?_⟩
  obtain ⟨out,localCells,bits,_⟩ := runs last
  have reached := congrArg Prod.snd (returned.trans (PinStart.argument_returned_state id U p))
  rw [←reached]
  exact ⟨out,localCells,bits.trans bytes⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalSewnRoster
section
/-! # The actual appended sewing interval rows in the public chronological tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open CellPacketGeometry.History PackedHistoryCircuit.Normalized.SelectedSchedule Shortening.PublicCapacity
open scoped BigOperators

namespace Sewn



/-- Each of the two row shapes contributes once at each allocated interval
ordinal, irrespective of which physical owner is active. -/
theorem schema_scalar_volume (n w : ℕ) :
    (schema n w).rows.length + tagWords (schema n w) = 17*n := by
  have fields (xs : List (Fin n)) :
      (((xs.flatMap fun i => [(i,false),(i,true)]).map fun r => ((schema n w).tags r).length).sum) =
        15*xs.length := by
    induction xs with
    | nil => simp
    | cons i tail ih =>
      change 6+ (9+(((tail.flatMap fun i => [(i,false),(i,true)]).map fun r => ((schema n w).tags r).length).sum)) =
        15*(tail.length+1)
      omega
  have h := fields (List.finRange n)
  simp only [List.length_finRange] at h
  have rows : (schema n w).rows.length = 2*n := by
    simp [schema,List.length_flatMap,Nat.mul_comm]
  unfold tagWords
  rw [rows]
  change 2*n+(((List.finRange n).flatMap fun i => [(i,false),(i,true)]).map fun r => ((schema n w).tags r).length).sum =
    17*n
  omega

end Sewn

namespace ProgramSchemas

open Crossing Cover Epoch DeckGrid PackedHistoryCircuit PackedHistoryCircuit.Normalized
open Diagonal Diagonal.ExternalSew TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Both true sparse schemas consumed by the signed and field packet join:
the complete chosen history followed by its sewn endpoint intervals, then
the final absolute binding rows. The constant is uniform in processor count,
degree of padding and every realized public or private input branch. -/
theorem eventually_sewn_roster {a x : ℕ} (scale : EpochScales S a x) (H : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let depth := start-1
      let T := epochs scale.τ n
      let w := 60*logWidth r n
      ∀ {qe qa : ℕ} (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) depth) ≃ (Fin (Fintype.card (Cube D)) → Deck (depth+2)))
        (position : (Fin (Fintype.card (Cube D)) → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (channels : ((Fin (Fintype.card (Cube D)) → Deck (depth+2)) × Direction (Fintype.card (Cube D))) ↪ Fin qe)
        (groups : Fin (GridHosts.tileCount (Fintype.card (Cube D)) depth) ↪ Fin qa) (copies holes : ℕ),
        holes ≤ H*GridHosts.tileCount (Fintype.card (Cube D)) depth → ∀ cells original live : ℕ,
        let base := Format.bottom (Seed.rows n r order position channels groups copies) holes w
        let G := epoch S start w base T
        let shape := boundaryShape S start T
        let F := G.schema.append (Sewn.schema (2*shape.edges+6*live) w)
        let L := FinalTies.tieSchema (shape.edges+4*live) live w
        F.rows.length+tagWords F+L.rows.length+tagWords L ≤
          C*routingRows shape cells original live*(logWidth r n)^2 := by
  obtain ⟨C,accepted⟩ := eventually_seed_roster S scale H
  refine ⟨C+17,?_⟩
  filter_upwards [accepted,eventually_ge_atTop 1] with n fit hn
  intro r hr start depth T w qe qa order position channels groups copies holes h cells original live base G shape F L
  let R := routingRows shape cells original live
  have prior := fit r hr order position channels groups copies holes h cells original live
  change G.schema.rows.length+tagWords G.schema+L.rows.length+tagWords L+_+_ ≤ C*R*(logWidth r n)^2 at prior
  have slots : 2*shape.edges+6*live ≤ R := by unfold R routingRows CellAddressCircuit.count; omega
  have sew := Sewn.schema_scalar_volume (2*shape.edges+6*live) w
  have pow : 1≤(logWidth r n)^2 := Nat.succ_le_of_lt (pow_pos (GeometryAdviceRate.indexWidths hr hn).1 _)
  have newCap := Nat.mul_le_mul_left 17 (slots.trans (Nat.le_mul_of_pos_right R pow))
  dsimp only [F]
  rw [Schema.append_length,Schema.append_words]
  change _ ≤ (C+17)*R*(logWidth r n)^2
  have bound : (C+17)*R*(logWidth r n)^2 = C*R*(logWidth r n)^2+17*(R*(logWidth r n)^2) := by ring
  rw [bound]
  omega

end ProgramSchemas
end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalScheduledSourceRate
section
/-! # Uniform signed packet volume on the calibrated processor grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch DeckGrid Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open PackedHistoryCircuit.Normalized.EnrichedOuter Diagonal Diagonal.ExternalSew TeamScales Filter
open CellPacketGeometry.History
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)
local notation "q" => Fintype.card (Cube D)

/-- Sparse source words of the *actual* signed terminal including the live
site-sewing interval records, final absolute binding tape, scheduled one-copy
paid/original boxes, transmitted original pointer bank and the spare report
cell. The rectangle uses the genuine transmitted original count. -/
theorem eventually_scheduled_sourceVolume {a x : ℕ} (scale : EpochScales S a x) (holesCap g digitsCap digitsDegree : ℕ) :
    ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let depth := start-1
      let T := epochs scale.τ n
      let w := 60*logWidth r n
      ∀ {qe qa : ℕ} (order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2)))
        (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
        (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (copies holes : ℕ),
        holes≤holesCap*GridHosts.tileCount q depth → ∀ cells live : ℕ,
        let shape := boundaryShape S start T
        ∀ (dir : Directory.Layout) (count : dir.entries=(fan S)^T*dir.sites) (number : e.Entry → ℕ)
          (positive : 0<shape.sites) (digits : ℕ), digits≤digitsCap*(logWidth r n)^digitsDegree →
          let base := Format.bottom (Seed.rows n r order position channels groups copies) holes w
          let G := epoch S start w base T
          let F := G.schema.append (Sewn.schema (2*shape.edges+6*live) w)
          let L := FinalTies.tieSchema (shape.edges+4*live) live w
          let boxes := scheduledBoxes dir count number positive
          let report := FinalReports.Spare.reports (C:=cells) (g:=g) (digits:=digits) (E:=Fin dir.entries)
          sourceVolume F L boxes report ≤ A*routingRows shape cells dir.entries live*(logWidth r n)^(max 2 digitsDegree) := by
  obtain ⟨A,roster⟩ := eventually_sewn_roster S scale holesCap
  refine ⟨(3+BoxRoster.paidWordLimit e)*(A+4+g*(1+digitsCap)),?_⟩
  filter_upwards [roster,eventually_ge_atTop 1] with n issued hn
  intro r hr start depth T w qe qa order position channels groups copies holes hholes cells live shape
    dir count number positive digits hd base G F L boxes report
  let R := routingRows shape cells dir.entries live
  let H := logWidth r n
  let d := max 2 digitsDegree
  let U := R*H^d
  have pins := issued r hr order position channels groups copies holes hholes cells dir.entries live
  change F.rows.length+tagWords F+L.rows.length+tagWords L ≤ A*R*H^2 at pins
  have hh : 1≤H := (GeometryAdviceRate.indexWidths hr hn).1
  have one : 1≤R := by unfold R routingRows; omega
  have sites : shape.sites≤R := by unfold R routingRows CellAddressCircuit.count; omega
  have cs : cells≤R := by unfold R routingRows CellAddressCircuit.count; omega
  have orig : dir.entries≤R := by unfold R routingRows; omega
  have large : R≤U := Nat.le_mul_of_pos_right _ (Nat.succ_le_of_lt (pow_pos hh _))
  have digitsPower : H^digitsDegree≤H^d := Nat.pow_le_pow_right hh (le_max_right ..)
  have schemaPower : H^2≤H^d := Nat.pow_le_pow_right hh (le_max_left ..)
  have cg : cells*g≤g*U := (Nat.mul_le_mul_right g (cs.trans large)).trans_eq (Nat.mul_comm ..)
  have cd : cells*g*digits ≤ g*digitsCap*U := by
    calc
      _ ≤ (R*g)*(digitsCap*H^digitsDegree) := Nat.mul_le_mul (Nat.mul_le_mul_right g cs) hd
      _ ≤ (R*g)*(digitsCap*H^d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ digitsPower)
      _ = _ := by dsimp only [U]; ring
  have charge : 1+shape.sites+cells*(1+g*(1+digits))+F.rows.length+tagWords F+L.rows.length+tagWords L+dir.entries ≤
      (A+4+g*(1+digitsCap))*U := by
    have schema : F.rows.length+tagWords F+L.rows.length+tagWords L ≤ A*U :=
      pins.trans ((Nat.mul_le_mul_left _ schemaPower).trans_eq (by dsimp only [U]; ring))
    nlinarith only [one.trans large,sites.trans large,cs.trans large,orig.trans large,cg,cd,schema]
  exact (scheduledBoxes_sourceVolume (g:=g) (digits:=digits) (C:=cells) dir count number positive F L).trans
    ((Nat.mul_le_mul_left _ charge).trans_eq (by dsimp only [U,R,H,d]; ring))

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalSignedIndexRange
section
/-! # Hardware index limits of the two retained signed packet tapes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Filter TeamScales Diagonal Packing Packing.Inherited.FrozenTape CellPacketGeometry CellPacketGeometry.History
open CellPacketGeometry.LiveWords Shortening.PublicCapacity TerminalCells CellSparse.Packet
open scoped Classical

/-- The row and factor counts of the terminal directory are independent of its
final binding-word width. Early geometry words can stay short when the signed
report and final bindings use the full hardware word. -/
theorem signedSource_width_irrel {R B Orig E : Type} [Fintype E]
    {s C m n : ℕ} (S : Schema R B) (boxes : Fin s → List (Source.Box Orig))
    (rep : Fin (C+1) → List (List E)) (u v : ℕ) :
    sourceVolume S (Inherited.FinalTies.tieSchema m n u) boxes rep =
    sourceVolume S (Inherited.FinalTies.tieSchema m n v) boxes rep := rfl

/-- A fixed number of times any polynomial in the logarithmic report width
and the signed rectangle fits an actual native word. The threshold is uniform
in the batch count, including one. -/
theorem eventually_signed_packet_room (A degree E : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → ∀ rows vol : ℕ, rows ≤ r*n →
      vol ≤ A*rows*(logWidth r n)^degree →
      256*vol+2*rows+1 < 2^((logWidth r n)^(E+2)) := by
  filter_upwards [eventually_polynomial_words (256*A+3) (degree+1) E] with n all
  intro r hr rows vol rowCap cap
  let z := r*n+1
  have logFit : logWidth r n ≤ z := by
    rw [public_logWidth]
    apply Nat.clog_le_of_le_pow
    change 2*n*r ≤ 2^(r*n+1)
    rw [pow_succ]
    have h := Nat.mul_le_mul_right 2 (Nat.lt_two_pow_self (n := r*n)).le
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h
  have room : rows ≤ z := rowCap.trans (Nat.le_succ _)
  have zpos : 1 ≤ z := Nat.succ_pos _
  have grow : z ≤ z^(degree+1) := (Nat.le_mul_of_pos_left _ (Nat.pow_pos zpos)).trans_eq (pow_succ ..).symm
  have volBound : vol ≤ A*z^(degree+1) := cap.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ room)
    (Nat.pow_le_pow_left logFit degree)).trans_eq (by rw [pow_succ]; ring))
  apply lt_of_le_of_lt _ (all r hr)
  change 256*vol+2*rows+1 ≤ (256*A+3)*z^(degree+1)
  have scaled := Nat.mul_le_mul_left 256 volBound
  have remaining := room.trans grow
  have pos := zpos.trans grow
  simp only [Nat.add_mul,Nat.mul_assoc] at scaled ⊢
  omega

/-- The common sparse volume gives all five ordered packet sort depths and
the strict site and row bounds used by the signed index encoders. -/
theorem signedPacket_depths {Row B U V E Orig : Type} [Fintype E] {s C cap W : ℕ}
    (S : Schema Row B) (T : Schema U V) (boxes : Fin s → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length ≤ cap) (th : ∀ r, (T.tags r).length ≤ cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
    (room : 256*sourceVolume S T boxes rep < 2^W) :
    let tpl := template S T boxes sh th priv rep
    let l := (roster s S T).length
    s < 2^W ∧ C < 2^W ∧ l < 2^W ∧
    tpl.publicDepth ≤ W ∧ tpl.chunkDepth ≤ W ∧ tpl.recordDepth ≤ W ∧
    Nat.clog 2 (l+(C+1)) ≤ W ∧ Nat.clog 2 ((s+1)+l) ≤ W := by
  intro tpl l
  let volume := sourceVolume S T boxes rep
  have pay : 4*tpl.publicVolume ≤ 2^W := (Nat.mul_le_mul_left 4
    (publicVolume_le_source S T boxes sh th priv rep)).trans (by
      change 4*(64*volume) ≤ 2^W
      change 256*volume < 2^W at room
      omega)
  obtain ⟨pub,chunk,recDepth,clog⟩ := packet_depths tpl pay
  have rows : (s+1)+l ≤ 3*volume ∧ C ≤ volume := by
    dsimp only [l,volume,sourceVolume,roster]
    simp only [List.length_append,List.length_map,List.length_cons,List.length_nil,List.length_finRange]
    omega
  change 256*volume < 2^W at room
  exact ⟨by omega,by omega,by omega,pub,chunk,recDepth,clog,Nat.clog_le_of_le_pow (by omega)⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalSignedHeaderDepth
section
/-! # Actual marked-sort dimensions of the resident original bundle banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open Inherited.FrozenTape CellPacketGeometry.History CellSparse.Packet

/-- The six words of each original bundle are sorted between the initial
and final marker of each cell. Both RAM banks use this common power-of-two
rectangle. -/
def markedDepth (cells originals : ℕ) : ℕ := Nat.clog 2 (cells+6*originals+cells)

/-- The signed scalar volume already pays for every original descriptor and
every cell marker. Thus the real sort depth fits a native index, and both
padded banks together use at most 32 routing rows of words per row. -/
theorem signed_header_depth {Row B U V : Type} {sites cells J g digits native rows : ℕ}
    (S : Schema Row B) (T : Schema U V) (boxes : Fin sites → List (Source.Box (Fin J)))
    (one : 1 ≤ rows) (cs : cells ≤ rows) (js : J ≤ rows)
    (room : 256*sourceVolume S T boxes (FinalReports.Spare.reports (C:=cells) (g:=g)
      (digits:=digits) (E:=Fin J)) < 2^native) :
    let b := markedDepth cells J
    cells+6*J+cells ≤ 2^b ∧ b ≤ native ∧ 2^b ≤ 16*rows ∧ 2^b+2^b ≤ 32*rows := by
  intro b
  let len := cells+6*J+cells
  let volume := sourceVolume S T boxes (FinalReports.Spare.reports (C:=cells) (g:=g)
    (digits:=digits) (E:=Fin J))
  have counts : len ≤ 8*volume := by
    dsimp only [len,volume]; rw [FinalReports.Spare.sourceVolume_eq]
    simp only [Fintype.card_fin]
    omega
  have padded : 2^b ≤ 16*rows := by
    by_cases empty : len=0
    · change 2^Nat.clog 2 len ≤ _
      simp [empty]; omega
    · exact (TeamSorting.padding_lt_twice (Nat.pos_of_ne_zero empty)).le.trans (by dsimp only [len]; omega)
  have fits : len ≤ 2^native := counts.trans (by change 256*volume < 2^native at room; omega)
  exact ⟨Nat.le_pow_clog (by decide : 1<2) len,Nat.clog_le_of_le_pow fits,padded,by omega⟩

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalSignedSelectedRange
section
/-! # The signed packet's actual two schemas and all its native word fits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch DeckGrid Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open PackedHistoryCircuit.Normalized.EnrichedOuter Diagonal Diagonal.ExternalSew TeamScales Filter
open Cover.AddressCircuit CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.LiveWords CellSparse.Packet
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)
local notation "axes" => Fintype.card (Cube D)

/-- Fixed terminal tag capacity, independent of the length, chart and every
profile of the chronology. It includes the two sewn interval row shapes. -/
noncomputable def signedTagCapacity : ℕ := max 9 (birthTagBound e (0,false))

/-- Both word widths on the selected native signed tape. Its chronological
records retain their short scalar fields; the binding and report tables use
the actual hardware word. The same native capacity fits both anchor sorts
and every level of the ordered packet. -/
theorem eventually_signed_directory_bounds {a x : ℕ} (scale : EpochScales S a x)
    (holesCap g E : ℕ) :
    ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let depth := start-1
      let T := epochs scale.τ n
      let log := logWidth r n
      let w := 60*log
      let native := log^(E+2)
      let tiles := CoverScale.sites (Cube D) start
      let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S start T)
      let live := teams scale.α scale.τ (fan S) n*tiles
      let shape := boundaryShape S start T
      let cap := signedTagCapacity (e := e)
      ∀ {qe qa : ℕ} (order : Fin (GridHosts.tileCount axes depth) ≃ (Fin axes → Deck (depth+2)))
        (position : (Fin axes → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (channels : ((Fin axes → Deck (depth+2)) × Direction axes) ↪ Fin qe)
        (groups : Fin (GridHosts.tileCount axes depth) ↪ Fin qa) (copies holes : ℕ),
        holes ≤ holesCap*GridHosts.tileCount axes depth →
        ∀ (dir : Directory.Layout) (_sites : dir.sites=tiles) (count : dir.entries=(fan S)^T*dir.sites)
          (number : e.Entry → ℕ) (positive : 0<shape.sites),
          let G := epoch S start w (Format.bottom (Seed.rows n r order position channels groups copies) holes w) T
          let F := G.schema.append (Sewn.schema (2*shape.edges+6*live) w)
          let L := FinalTies.tieSchema (shape.edges+4*live) live native
          let boxes := scheduledBoxes dir count number positive
          let rep := FinalReports.Spare.reports (C:=cells) (g:=g) (digits:=native) (E:=Fin dir.entries)
          let priv := FinalReports.Spare.priv (C:=cells) (g:=g) (digits:=native) (E:=Fin dir.entries)
          let rows := routingRows shape cells dir.entries live
          sourceVolume F L boxes rep ≤ A*rows*log^(max 2 (E+2)) ∧
          (256*sourceVolume F L boxes rep+2*rows+1 < 2^native ∧
            keyWidth axes (EnrichedOuter.depth S start T+1) ≤ native ∧ Nat.clog 2 rows ≤ native ∧
            w ≤ native ∧ cells+1 < 2^w ∧ shape.sites ≤ 2^w) ∧
          (∀ z, F.width z ≤ native) ∧ (∀ z, L.width z ≤ native) ∧
          ∃ sh : ∀ z, (F.tags z).length ≤ cap, ∃ th : ∀ z, (L.tags z).length ≤ cap,
          let tpl := template F L boxes sh th priv rep
          let len := (roster shape.sites F L).length
          shape.sites < 2^native ∧ cells < 2^native ∧ len < 2^native ∧
          tpl.publicDepth ≤ native ∧ tpl.chunkDepth ≤ native ∧ tpl.recordDepth ≤ native ∧
          Nat.clog 2 (len+(cells+1)) ≤ native ∧ Nat.clog 2 ((shape.sites+1)+len) ≤ native := by
  obtain ⟨A,source⟩ := eventually_scheduled_sourceVolume S scale holesCap g 1 (E+2)
  refine ⟨A,?_⟩
  filter_upwards [source,eventually_signed_packet_room A (max 2 (E+2)) E,
    eventually_compiled_dimensions S scale,eventually_ge_atTop (2^(360*axes+60))] with n numerator capacity dim hn
  intro r hr start depth T log w native tiles cells live shape cap qe qa order position channels groups copies holes holesBound
    dir siteCount count number positive G F L boxes rep priv rows
  let seed := Seed.rows n r order position channels groups copies
  let base := Format.bottom seed holes w
  have dims := dim r hr
  have rowFit : rows≤r*n := by
    change routingRows shape cells dir.entries live ≤ r*n
    rw [count,siteCount]
    exact dims.2.2.1
  have num := numerator r hr order position channels groups copies holes holesBound cells live dir count number positive
    native (by change native≤1*native; omega)
  have volume : sourceVolume F L boxes rep ≤ A*rows*log^(max 2 (E+2)) := by
    rw [signedSource_width_irrel F boxes rep native w]
    exact num
  have range := capacity r hr rows (sourceVolume F L boxes rep) rowFit volume
  have low : 360*axes+60 ≤ log := by
    change 360*axes+60 ≤ logWidth r n
    rw [public_logWidth,← Nat.clog_pow 2 (360*axes+60) (by decide)]
    exact Nat.clog_mono_right 2 (hn.trans ((Nat.le_mul_of_pos_left n (by decide : 0<2)).trans (Nat.le_mul_of_pos_right _ hr)))
  have maxWidth : (360*axes+60)*log ≤ native :=
    (Nat.mul_le_mul_right log low).trans ((sq log).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have large : w ≤ native := (Nat.mul_le_mul_right log (Nat.le_add_left 60 (360*axes))).trans maxWidth
  have keySize : keyWidth axes (EnrichedOuter.depth S start T+1) ≤ native := dims.2.2.2.1.trans maxWidth
  have logs : Nat.clog 2 rows ≤ native := by
    change Nat.clog 2 (routingRows shape cells dir.entries live) ≤ native
    rw [count,siteCount]
    exact dims.2.2.2.2.2.1.trans maxWidth
  have rowWords : rows+1 < 2^w := by
    have npos : 0 < n := (Nat.two_pow_pos _).trans_le hn
    have rn : r*n+1 ≤ 2*n*r := by nlinarith only [Nat.mul_pos npos hr]
    have boxed : 2*n*r ≤ 2^log := by
      change 2*n*r ≤ 2^logWidth r n
      rw [public_logWidth]
      exact Nat.le_pow_clog (by decide) _
    exact ((Nat.succ_le_succ rowFit).trans (rn.trans boxed)).trans_lt (Nat.pow_lt_pow_right (by decide) (by
      change log < 60*log
      omega))
  have cellsSmall : cells+1 < 2^w := (Nat.succ_le_succ (show cells ≤ rows by
    dsimp only [rows,routingRows,CellAddressCircuit.count]; omega)).trans_lt rowWords
  have sitesSmall : shape.sites ≤ 2^w := (show shape.sites ≤ rows by
    dsimp only [rows,routingRows,CellAddressCircuit.count]; omega).trans (by omega)
  have h9 : 9 ≤ cap := le_max_left ..
  have initial : base.Bounded cap native := Format.bounded_bottom seed holes w
    (fun v u hu => (Seed.row_fields n r order position channels groups copies v u hu).elim
      (fun h => h.le.trans ((by decide : 5≤9).trans h9)) (fun h => h.le.trans h9)) large
  have prior := (all_bounded S start w h9 (le_max_right ..) large base initial).1 T
  have full := prior.append (Sewn.schema_bounded (2*shape.edges+6*live) w h9 large)
  have fixar (z : FinalTies.Row (shape.edges+4*live) live) : (L.tags z).length ≤ cap := by
    change (List.ofFn Layer.kind).length ≤ cap
    simpa only [List.length_ofFn] using h9
  exact ⟨volume,⟨range,keySize,logs,large,cellsSmall,sitesSmall⟩,full.width,fun _ => le_rfl,full.fields,fixar,
    signedPacket_depths F L boxes full.fields fixar priv rep
      ((Nat.le_add_right (256*sourceVolume F L boxes rep) (2*rows)).trans_lt ((Nat.le_succ _).trans_lt range))⟩

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalSignedProducerCost
section
/-! # Gate counts of the genuine signed terminal packet producers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening.PublicCapacity Packing Packing.Inherited FrozenTape
open CellSparse Packet CellAddressCircuit VPVNP.VerifierNetwork PackedHistoryCircuit.Retained

variable {s : Shape} {n C d k w t entries : ℕ} {Z H R₀ B : Type}
  [Fintype Z] [Fintype H] [Fintype R₀] [Fintype B]
  (F : Fields s.sites s.edges n C d k w Z) (occupied : Fin s.edges → Z) (portUsed : Fin n → Bool)
  (boxes : Fin s.sites → List (Source.Box (Fin entries))) (entry : Fin entries → Fin s.sites)
  (old : Frame (Z ⊕ H) (Pins R₀ B t)) (valid : Z) (S : Schema R₀ B)
  (arena stride gap desc g digits : ℕ)

/-- Uniform size estimate for the cell addresses, scalar report words and
pointers in a terminal report frame. Both physical scalar field orders use
the same bound. -/
def ReportFieldBound (shape : Shape) (n C entries d k w g digits size : ℕ) : Prop :=
  ∀ R W, 1+CellAddressCircuit.count shape.sites shape.edges n C ≤ R → C+entries+1 ≤ R →
    d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W →
      size ≤ 8000*R*(W+1)^3+(C+C*g*digits)*w*(100*(w+1))+2

variable (fieldSource : Frame (Z ⊕ H) (FinalReports.Spare.Field C g digits (Fin entries) × Fin w))

local notation3 (prettyPrint := false) "feedAny" => feeds (s:=s) F occupied portUsed boxes old fieldSource valid
local notation3 (prettyPrint := false) "feed₀" => feeds (s:=s) F occupied portUsed boxes old
  (SignedFields.liveFrame F boxes entry arena stride gap desc g digits) valid
local notation3 "R₀₀" => 1+CellAddressCircuit.count s.sites s.edges n C+entries+n
local notation3 "report₀" => FinalReports.Spare.reports (C:=C) (g:=g) (digits:=digits) (E:=Fin entries)
local notation3 (prettyPrint := false) "volume₀" => sourceVolume S (FinalTies.tieSchema s.edges n w) boxes report₀

/-- Aggregate gate count for a physical terminal tape with either scalar field order. -/
theorem reportFeeds_size (bound : ReportFieldBound s n C entries d k w g digits fieldSource.size) (W : ℕ) (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R₀₀≤W) :
    (feedAny).history.size+(feedAny).binding.size+(feedAny).table.size+(feedAny).field.size ≤
      old.size+(10000000*R₀₀+100*volume₀)*(W+1)^3 := by
  let R := R₀₀
  have base : 1+CellAddressCircuit.count s.sites s.edges n C ≤ R := by dsimp only [R]; omega
  have orig : C+entries+1 ≤ R := by dsimp only [R,CellAddressCircuit.count]; omega
  have second : 1+CellAddressCircuit.count s.sites s.edges n C+CellAddressCircuit.count s.sites s.edges n s.sites ≤ 8*R := by
    dsimp only [R,CellAddressCircuit.count]; omega
  have log : Nat.clog 2 (8*R) ≤ W+3 := by
    apply Nat.clog_le_of_le_pow
    have h := (Nat.le_pow_clog (by decide : 1<2) R).trans (Nat.pow_le_pow_right (by decide) widths.2.2.2)
    simpa only [pow_add,show (2:ℕ)^3=8 by decide,Nat.mul_comm 8] using Nat.mul_le_mul_left 8 h
  have b := FinalTies.terminalTape_cubic (shape:=s) F occupied portUsed second
    (W:=W+3) ⟨by omega,by omega,by omega,log⟩
  have cube : (W+3+1)^3 ≤ 64*(W+1)^3 := (Nat.pow_le_pow_left (by omega : W+3+1≤4*(W+1)) 3).trans_eq (by ring)
  have b' : (FinalTies.terminalTape (s:=s) F occupied portUsed).size ≤ 9472000*R*(W+1)^3 :=
    b.trans ((Nat.mul_le_mul_left (18500*(8*R)) cube).trans_eq (by ring))
  have tb := TerminalTable.bank_cubic F boxes R W base widths
  have fs := bound R W base orig widths
  have words : C+C*g*digits ≤ volume₀ := by rw [FinalReports.Spare.sourceVolume_eq]; omega
  have per : w*(100*(w+1))≤100*(W+1)^3 := by
    calc
      _ ≤ (W+1)*(100*(W+1)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
      _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have fields : (C+C*g*digits)*w*(100*(w+1))≤100*volume₀*(W+1)^3 := by
    simpa only [Nat.mul_assoc,Nat.mul_left_comm 100] using Nat.mul_le_mul words per
  have rowPositive : 0 < R := by dsimp only [R]; omega
  have pos : 1 ≤ R*(W+1)^3 := Nat.mul_pos rowPositive (pow_pos (Nat.succ_pos W) 3)
  simp only [feeds,lift_size,Frame.select_size]
  change _ ≤ old.size+(10000000*R+100*volume₀)*(W+1)^3
  simp only [Nat.add_mul,Nat.mul_assoc] at b' tb fs fields ⊢
  omega

/-- Signed subtotal frame on the actual live inputs satisfies the packet field bound. -/
theorem signedReportFieldBound : ReportFieldBound s n C entries d k w g digits
    (SignedFields.liveFrame (H:=H) F boxes entry arena stride gap desc g digits).size := by
  intro R L base orig sizes
  simpa only [SignedFields.liveFrame_size] using
    SignedFields.frame_cubic F boxes entry arena stride gap desc g digits R L base orig sizes

/-- Cost of the actual site-key binding table, absolute-address and stable
box prefix scans, original pointers, and real signed subtotal fields. The
shared chronological frame enters exactly once. -/
theorem signedFeeds_size (W : ℕ) (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R₀₀≤W) :
    (feed₀).history.size+(feed₀).binding.size+(feed₀).table.size+(feed₀).field.size ≤
      old.size+(10000000*R₀₀+100*volume₀)*(W+1)^3 := by
  exact reportFeeds_size (s:=s) F occupied portUsed boxes old valid S g digits _
    (signedReportFieldBound F boxes entry arena stride gap desc g digits) W widths

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalStagedHistorySource
section
/-! # The real post-sewing chronological source on the final staging bus -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.CellAddressCircuit VPVNP.VerifierNetwork


variable {Z H Out Γ : Type} [Fintype Z] [Fintype H] [Fintype Out] [Fintype Γ]
    {s w : ℕ} (history : Frame ((Z ⊕ Bool) ⊕ H) Out)

/-- Read the original geometry and the retained history while the same input
also exposes the newly computed post-sewing site extent. -/
noncomputable def stagedHistory : Frame (StagedWires Z s w ⊕ H) Out :=
  history.subst (Frame.initial (Sum.map oldWire id))

@[simp] theorem stagedHistory_size :
    (stagedHistory (s:=s) (w:=w) history).size = history.size := by
  simp [stagedHistory]

/-- The projected chronological bank reads exactly its original shared
inputs on every execution of the actual new-extent computation. -/
theorem stagedHistory_eval {m n C d k : ℕ} (F : Fields s m n C d k w (Z ⊕ Bool))
    (source : Frame Γ (Z ⊕ Bool)) (x : Γ → Bool) (h : H → Bool) :
    (stagedHistory history).eval (Sum.elim ((stagedSource F source).eval x) h) =
      history.eval (Sum.elim (source.eval x) h) := by
  funext o
  simp only [stagedHistory,Frame.subst_eval]
  congr 1
  funext z
  rcases z with z | z
  · exact (Frame.initial_eval ..).trans (staged_old F source x z)
  · exact Frame.initial_eval ..

end PackedHistoryCircuit.TerminalCells

namespace Packing.SewnField.Grid

open Crossing Inherited FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open CellAddressCircuit VPVNP.VerifierNetwork Shortening.PublicCapacity PackedHistoryCircuit.Normalized.SelectedSchedule
open PackedHistoryCircuit.TerminalCells

variable {R r t pins link inner n V groups copies : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
    {σ Geo : Type} [Fintype σ] [Fintype Geo] (shape : Shape) {C k w W : ℕ}
    (F : Fields shape.sites shape.edges (groups*V) C w k w σ) (name : ℕ → ℕ → ℕ)
    (present : Fin shape.edges → σ) (previous : Format) (original : ℕ)

/-- The actual history input for the signed packet on the staged bus. Both
the old-cable and team/tile operands have already been included in this bound. -/
theorem staged_physical_history_cubic (hw : w≤W)
    (logs : Nat.clog 2 (routingRows shape C original ((R+1)*V)) ≤ W) :
    let raw := physicalOperands G hV count hg small F name present
    let old := Sewn.terminalHistory (Geo:=Geo) previous F.sites raw
    (stagedHistory (s:=shape.sites) (w:=w) old).size ≤
      1463400*routingRows shape C original ((R+1)*V)*(W+1)^3 := by
  simpa only [stagedHistory_size] using
    terminal_physical_history_cubic (Geo:=Geo) G hV count hg small shape F name present previous original hw logs

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalSignedGridSourceCost
section
/-! # The three physical input costs of the staged signed terminal packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.Inherited Packing.SewnField
open Packing.CellAddressCircuit Packing.Inherited.FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Shortening.PublicCapacity VPVNP.VerifierNetwork PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200

variable {I X Geo Move : Type} [Fintype I] [Fintype X] [Fintype Geo] [Fintype Move]
    {R r t pins link inner n tiles groups copies : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge) (htiles : 0 < tiles) (mult : groups*copies=R+1)
    (hg : 0<blockWidth (r*n) tiles) (small : blockWidth (r*n) tiles ≤ link)
    (shape : Shape) {q d C b w J reserve : ℕ} (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C)
    (cf : C ≤ 2^b) (fmt : Format) (read : RouteRows.Pins Move q (d+1) shape.sites shape.edges w → Geo)
    (vf : shape.sites ≤ 2^w) (host width : Fin (groups*tiles) → ℕ) (mark : ℕ → ℕ → ℕ)

local notation "live" => (R+1)*tiles
local notation "p" => (⟨R,r,G.program.length+t,link,blockWidth (r*n) tiles,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "F" => TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=shape.edges)
  vf cf host width
local notation3 (prettyPrint := false) "B" => FieldExport.fields F p mark
local notation3 (prettyPrint := false) "primary" => frozenPrimary (X:=X) (reserve:=reserve) enum number cf fmt read
local notation3 (prettyPrint := false) "source" => stagedSource B (FieldExport.withSewnFields primary)
local notation3 (prettyPrint := false) "saved" => Retained.Terminal.saved (X:=X) (reserve:=reserve) (Geo:=Geo)
  (a:=shape.sites) (w:=w) (d:=w) fmt

variable (present : Fin shape.edges → Wires Move q d shape.sites shape.edges w b)
local notation3 (prettyPrint := false) "raw" => Grid.physicalOperands G htiles mult hg small F mark present
local notation3 (prettyPrint := false) "past" => stagedHistory (s:=shape.sites) (w:=w)
  (Sewn.terminalHistory (Geo:=Geo) fmt (F).sites raw)

omit [Fintype I] in
/-- The signed packet counts the real scanned site extents, retained bus,
and both exterior-fragment passes at the same physical grid dimensions.
Together they are linear in the actual routing rectangle at fixed word width. -/
theorem signedGridSource_size {L : ℕ} (key : keyWidth q (d+1) ≤ L) (cells : b ≤ L) (bits : w ≤ L)
    (logs : Nat.clog 2 (routingRows shape C J live) ≤ L) :
    (source).size+(saved).size+(past).size ≤ 1900000*routingRows shape C J live*(L+1)^3 := by
  let rows := routingRows shape C J live
  have base : 1+count shape.sites (shape.edges+(p).slots) live C ≤ rows := by
    change 1+count shape.sites (shape.edges+4*(R+1)*tiles) live C ≤ 1+count shape.sites (shape.edges+4*live) live C+J+live
    rw [Nat.mul_assoc 4]
    omega
  have first := frozen_staged_cost (X:=X) (reserve:=reserve) enum number cf fmt read p vf
    host width mark base key cells bits logs
  have last := Grid.staged_physical_history_cubic (Geo:=Geo) G htiles mult hg small shape F mark present fmt J bits logs
  apply (Nat.add_le_add first last).trans
  change 433004*rows*(L+1)^3+1463400*rows*(L+1)^3 ≤ 1900000*rows*(L+1)^3
  rw [←Nat.add_mul,←Nat.add_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Fused.W0127b
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedReferenceCalibration
section
/-! # The calibrated reference route on the common geometric cell owners -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open BorderVNP.Cube BorderVNP.Cube.Physical Tally LocalRow CubeHeaderInstall JointHeader PackedHistoryCircuit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {header : ℕ}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {frame : ℕ}
variable {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}

local notation "entries" => List.length (D.directory pp lp)
local notation "tab" => ar.table frame (List.length (D.directory pp lp)+ar.header.d.choose 2)
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "PF" => fun u => G.processorFields u pin ext (ib u) (hb u) (sb u)
local notation "BF" => fun u => G.transferFrame u header (dst u)

set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

/-- At a genuine reference return, use the geometric owner function on all valid physical cells.
The calibration follows the populated directory, so its capacity and word bounds extend to
this common representation, including headers with zero-width live rows. -/
theorem signed_reference_writer_layout {α ξ : ℝ} {scale : ℕ} (fit : Diagonal.RouteTableInputs ar D α ξ scale w frame link)
    (H : ∀ u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub u) (mac u) (startReg u) (initial u)
      (log u) (endReg u) (final u))
    (base : ∀ u,(pub u 0).val=frame)
    (pointers : ∀ u,TablePointers tab (readings (initial u)))
    (sources : ∀ u,ProfileRouteInputs ((PF) u) ((BF) u) (pub u) (guess u) (initial u))
    (inputRoom : ∀ u,((PF) u).header.length≤frame)
    (subRoom : ∀ u,frame+13 < ib u ∧ ib u+((PL) u).count ≤ ar.header.header)
    (frameFit : ∀ u, ((BF) u).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (widths : I → ℕ)
    (slotted : Memory w) (dest : ℕ) (P : SlottedWriter ar D pp lp ((PL) 0) (pub 0) slotted dest cell id widths)
    (published : initial 0 = Packing.Directory.ISA.publish slotted (pub 0 0).val dest (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (sourceTeams : D.teams=R+1)
    (literalRoom : D.literal ≤ TeamScales.literal α scale) (headerRoom : (header:ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ) (profile : List Bool)
    (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub 0) (slotted:=slotted)
      (base:=dest) ((BF) 0) old fresh gates outputs bitWidth off ell controls profile claims pad word R (TeamScales.exterior ξ r scale))
    (representative : ℕ → Fin (R+1)) (groups : Fin ar.header.d → Fin (R+1))
    (valid : declarationInRange word) (selected : Memory w) {es reg}
    (label : Runs (pub 0) (mac 0) (.seq LabelIndex.directoryProgram NativeIntervals.prepare) (startReg 0) (initial 0) es reg selected) :
    let axis := Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1)
    let decl : LengthDeclaration ar.n ar.header.d := ⟨axis,fun p j => readCode (ar.header.cap+1) (word.2 p j)⟩
    let input := powerHeaderImage ar ((BF) 0).dst (readings selected)
    let wl := weightLayout ar frame axis.val
    let group := fun j : Fin ar.header.d => TeamNative.owner R (wl.weight input) j.val
    let owner := ar.receivingOwner frame axis R input
        let row := RouteRecords.combinedRow (D.directory pp lp) representative ar.header.blocks ar.K ar.h decl groups
    (∀ c : Fin ar.cells, owner c.val=representative c.val) → group=groups →
    (∀ u, ReturnedWriters ar D pp lp representative decl groups ((PL) u) (H u)) →
    ∃ L : WireLayout (R+1) r link, L.header=header ∧
      SharedRoutePrepared G pin ext L D pp lp representative ar.cellBank ar.cellStride tab row pub final dst ib hb sb guess := by
  intro axis decl input wl group owner row owners groupEq done
  have physical (u : Fin (R+1)) : ReturnedWriters ar D pp lp owner decl group ((PL) u) (H u) :=
    (done u).congr_tables rfl P.placement P.destinations (fun c hc => (owners ⟨c,hc⟩).symm) groupEq.symm
  obtain ⟨L,head,_,prepared,_⟩ := signed_calibrated_writer_layout fit H base pointers sources inputRoom subRoom frameFit cell id
    widths slotted dest P published processors literal sourceTeams literalRoom headerRoom old fresh gates outputs bitWidth
    off ell controls profile claims pad word room valid selected label physical
  let physicalRow := RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
  have eqn : physicalRow = row := RouteRecords.combinedRow_congr _ _ _ _ rfl
    (fun i => owners ⟨_,BankPlacement.populated_cell_lt P.placement P.destinations i⟩) groupEq
  dsimp only [physicalRow,row] at eqn
  refine ⟨L,head,?_⟩
  apply (SharedRoutePrepared.of_complete_schedules (wire:=L) H done room.teamArena.symm fit.teams
    (by rw [←eqn]; exact prepared.widths)
    (fit.tables pp lp).1 fit.ceiling (by rw [←eqn]; exact prepared.rowFit)
    (by rw [←eqn]; exact prepared.capacity) fit.frameBefore base pointers ?_ inputRoom subRoom
    ?_ cell id widths P.placement P.destinations P.slabs processors literal).1
  · simpa only [head] using sources
  · simpa only [head] using frameFit

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPublishedWriter
section
/-! # The public pin, actual raw declaration guards and the paid signed writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex
open RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow CubeHeaderInstall TeamContraction JointHeader ProcessorSlots VPVNP.BurstRAM
open Cube.MeanChoice Cube.Tally Directory.PrivateBank
open scoped Classical

set_option maxRecDepth 5500
set_option maxHeartbeats 2400000

/-- The measured label-directory memory realizes the specified common network rows and destinations. -/
def PublishedRowPlacement {w n c : ℕ} {P A : Type*} {bits : P → ℕ} (N : Network n P bits)
    (cell : N.Site → Fin c) (recv : A → Fin c) (size : A → ℕ) (frame : ℕ) (m : Memory w) : Prop :=
  let L := LabelIndex.layout frame (readings m)
  ∃ (cnt : L.cells=c) (ends : Endpoints L (readings m)) (cables : N.CrossingEdge cell ↪ Fin L.cableCount)
    (orders : A ≃ Fin L.deliveryCount), RowPlacement (networkRows N cell recv size) (fromTables L (readings m) ends)
       (finCongr cnt.symm) (cables.sumMap orders.toEmbedding)

/-- Only the rows stored in the compact native directory determine the
receiver and its size. This also covers live slots with a zero count. -/
private theorem align_directory_receivers {n c : ℕ} {P : Type*} {bits : P → ℕ} (N : Network n P bits)
    (cell : N.Site → Fin c) (native logical : List Directory.Row) (lab : LabelIndex.Layout)
    {mem : ℕ → ℕ} (ep : LabelIndex.Endpoints lab mem) (cells : lab.cells=c)
    (edges : N.CrossingEdge cell ↪ Fin lab.cableCount) (out : Fin native.length ≃ Fin lab.deliveryCount)
    (r : Fin native.length → Fin c) (s : Fin logical.length → Fin c)
    (rs : ∀ i,(r i).val=native[i.val].cell) (ss : ∀ i,(s i).val=logical[i.val].cell) (eqn : native=logical)
    (placed : RowPlacement (networkRows N cell r (fun i => native[i.val].width)) (fromTables lab mem ep)
      (finCongr cells.symm) (edges.sumMap out.toEmbedding)) :
    ∃ f : Fin logical.length ≃ Fin lab.deliveryCount, RowPlacement (networkRows N cell s (fun i => logical[i.val].width))
      (fromTables lab mem ep) (finCongr cells.symm) (edges.sumMap f.toEmbedding) := by
  subst logical
  have same : r=s := funext (fun i => Fin.ext ((rs i).trans (ss i).symm))
  exact ⟨out,same ▸ placed⟩

variable {w dim s p depth k b d : ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)
  (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (other : Arg → Word w)
  (old : Fin 81 → Word w) (raw team subtotal fresh gates outputs width off ell origin gap : ℕ)
  (profile : List Bool) (claims : List (List Bool)) (pad : ℕ)
  (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
  (R X : ℕ) (start : Memory w)
  {P : Type} [Fintype P] {bits : P → ℕ} (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
  (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
  {σ : Type*} [Fintype σ] (F : Fields s task.cube.cables p task.cube.cells depth k b σ) {x : σ → Bool}
  (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
  {ad : AdviceLayout} {f : BroadcastFrame}

local notation "ar" => SignedTaskArena.Layout.cube task
local notation "B" => a.operands u slot packet
local notation3 (prettyPrint := false) "pub" => (B).bank (core (withDemandBase (task.routeBank a.frame other) a.next)
  origin (ar).cables (ar).cells)
local notation3 (prettyPrint := false) "control" => controlsBase origin (ar).cables (ar).cells dir.entries (dir.teams*dir.sites)
local notation3 (prettyPrint := false) "loc" => privateLayout a.frame origin (ar).cables (ar).cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tabs" => bases origin (ar).cables (ar).cells dir.entries
local notation3 (prettyPrint := false) "prev" => routingExtension (task.extension raw team subtotal old) dir origin (ar).cables (ar).cells
local notation3 (prettyPrint := false) "ext" => signedProfileExtension task old dir origin (ar).cables (ar).cells raw team subtotal
  fresh profile.length gates outputs width off ell
local notation3 (prettyPrint := false) "copy" => padded (spelling (profile++DeclarationBits.spelling word) claims) pad

local notation3 (prettyPrint := false) "supply" => Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)
local notation3 (prettyPrint := false) "sWidth" => Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
local notation3 (prettyPrint := false) "sId" => reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)
local notation3 (prettyPrint := false) "host" => Sum.elim supply (cell ∘ original)
local notation3 (prettyPrint := false) "key" => numbered sId
local notation3 (prettyPrint := false) "sizes" => Sum.elim sWidth (fun _ : Fin dir.entries => dir.description)

variable (rep liveRep : ℕ → ℕ × ℕ)
    (ref : Directory.BankPlacement dir rep liveRep _ (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)) (cell ∘ original))
      (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
      (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description)))
local notation3 (prettyPrint := false) "rr" => dir.directory rep liveRep
variable (recv : Fin (dir.directory rep liveRep).length → Fin task.cube.cells)
local notation3 (prettyPrint := false) "dataBits" => fun i : Fin (rr).length => (rr)[i.val].width
local notation3 (prettyPrint := false) "axis" => Fin.ofNat ((ar).n+1) (readCode ((ar).n+1) word.1)
local notation3 (prettyPrint := false) "decl" => Prod.mk axis (fun (p : Sym2 (Fin (ar).header.d)) (j : Fin ((ar).n+1)) =>
  readCode ((ar).header.cap+1) (word.2 p j))


/-- From the authenticated pin and directory return, run the selected raw declaration on the actual post-publication RAM. -/
theorem signed_published_row_input
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k≤b) (hb : b≤w) (positive : 0<(ar).cells)
    (liveWidth : ∀ q, bits (live q)=dir.block) (bounds : dir.DestinationBounds) (fields : 0<dir.fields)
    (tail : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    {g : ℕ} (v : Fin g → Bool) (mac : TeamOpcode.Macros w 8) (postPin : Bank w) (pinMem : Memory w) (preRegs : Bank w)
    (used profCost : ℕ) {field : Pins.ProcessorFields (B).layout}
    {initial : Memory w} {bank : Bank w} (kept : BootResidence (F:=field) a u slot packet f ad pub mac copy initial bank v start)
    (pubRun : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f copy field pub mac
      v postPin pinMem preRegs start used profCost)
    (installed : packet.extension=ext) (dst : f.dst=a.broadcastBase) (len : (copy).length=a.header) (operands : (B).Fits w)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings start))
    (gapControl : ∀ i : Fin 28, readings start (control+i.val)=task.controls i.val)
    (span : a.next+7*dir.candidates≤origin) (controlLo : control+28≤(ar).header.header)
    (dimension : dir.teams=(B).layout.teams ∧ dir.processors=(B).layout.processors ∧
      dir.literal=(B).layout.literal ∧ dir.link=(B).layout.link)
    (room : Directory.ISA.wordBound (Directory.ISA.placementBound dir (tabs).privatePairs (tabs).livePairs (ar).cellStride)<2^w)
    (sh : (ar).header=geometryInputs fresh profile.length gates outputs width w (ar).header.d (ar).n (ar).header.blocks (ar).b (ar).h (ar).s)
    (two : 2≤(ar).header.d) (replay : (ar).ReplayRoom w a.frame)
    (count : f.teams=R+1) (teams : (ar).teams=R+1) (budget : (prev 0).val=X)
    (million : 1000000<2^w) (scaled : 1000000*X*(R+1)<2^w)
    (proc : 0<dir.processors)
    (rawSpace : 1000000*((ar).stop+3*dir.teams*(dir.processors*dir.literal))+2*(ar).stop<2^w)
    {α ξ : ℝ} {n link : ℕ} (route : Diagonal.RouteTableInputs ar dir α ξ n w a.frame link)
    (envelope : LabelIndex.wordEnvelope (ar).alphabet (Diagonal.ExternalSew.intercellWidth N cell+
      dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^w)
    (keys : ∀ j,ref.key j=j.elim Sum.inr (fun k => Sum.inl (Sum.inl (suppliedPort N cell (live k)))))
    (rcv : ∀ i,(recv i).val=(rr)[i.val].cell) :
    let label := meanPackedLabel N cell recv dataBits (List.finRange (ar).cells) (ar).n (ar).header.d (Nat.zero_lt_of_lt two)
    let mass := declarationWeight (ar).header.blocks (ar).b (ar).K (ar).h decl label recv dataBits
    let group := fun j : Fin (ar).header.d => TeamNative.owner R mass j.val
    let owner := fun c : ℕ => if h:c<(ar).cells then group (label ⟨c,h⟩ axis) else 0
    ∃ (epoch : Returns epochPlacement pub mac postPin pinMem)
      (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2) (mid : Memory w),
      epoch.val.2.2=mid ∧ published.val.2.2=Directory.ISA.publish mid (pub 0).val a.next rr ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧
      used+traceCost epoch.val.1+traceCost published.val.1 ≤ profCost+deliveryScanTicks dir.entries dir.teams dir.sites ∧
      ProfileRouteInputs field f pub (Pins.extendGuess v) published.val.2.2 ∧
      field.header.length=(pub 0).val ∧ (∀ count,TablePointers ((ar).table a.frame count) (readings published.val.2.2)) ∧
      Nonempty (SlottedWriter ar dir rep liveRep (B).layout pub mid a.next host key sizes) ∧
      SignedPrep.PinnedRawInput («ar»:=ar) (D:=dir) (pp:=rep) (lp:=liveRep) («pub»:=pub) (slotted:=mid) (base:=a.next)
        f prev fresh gates outputs width off ell control profile claims pad word R X ∧
      PublishedRowPlacement N cell recv dataBits (pub 0).val published.val.2.2 ∧
      (∃ scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac preRegs start,
        scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks dir.entries dir.teams dir.sites) ∧
      (declarationInRange word → broadcastAllowed R X (ar).header.blocks (ar).b (ar).K (ar).h label recv dataBits word →
      Nonempty (SignedPrep.HeaderWriterReceipt ar dir rep liveRep owner decl group (B).layout f pub mac
        published.val.2.1 published.val.2.2)) ∧
      let lab := LabelIndex.layout a.frame (readings published.val.2.2)
      lab.cells=(ar).cells ∧ lab.cableCount=(ar).cables ∧ lab.deliveryCount=(rr).length ∧ lab.labels=(ar).alphabet := by
  intro label mass group owner
  obtain ⟨epoch,published,mid,lastMem,epochAt,pubAt,empty,_,cost,memEq,fit,placed,sources,pins,header,pointers,
    ⟨writer,keyEq⟩,⟨number,ep,edges,del,rcv',values,traffic⟩,scan⟩ := pubRun
  obtain ⟨_,_,_,_,state,resident⟩ := kept
  have base : (pub 0).val=a.frame := (B).frameBase_word _ operands
  have rawInput := signed_raw_writer_input task dir a u slot packet other old raw team subtotal fresh gates
    outputs width off ell origin gap profile claims pad word R X start mid N cell aux siteID edgeID portID F original live
    (Pins.extendGuess v) net ids wireFit hk hb positive liveWidth bounds fields tail writer state resident installed dst len
    (memEq ▸ pins) operands img gapControl placed fit span controlLo dimension room sh two replay count teams budget million scaled proc
    rawSpace route envelope
  have same j := (keyEq j).trans (keys j).symm
  let originalData := dir.directory (Directory.ISA.placement (readings mid) (loc).raw)
    (Directory.ISA.placement (readings mid) (tabs).livePairs)
  have dataEq : originalData=rr := writer.placement.directory_eq ref same bounds
  have newMem : published.val.2.2 = Directory.ISA.publish mid (pub 0).val a.next rr := by
    rw [base,←dataEq]; exact pubAt.trans memEq
  let fixedWriter := writer.commonPlacement ref same
  have fixedInput := rawInput.commonPlacement dataEq
  obtain ⟨order,assigned⟩ := align_directory_receivers N cell _ _ _ ep number edges del rcv' recv values rcv dataEq traffic
  have canonical : PublishedRowPlacement N cell recv dataBits a.frame lastMem := ⟨number,ep,edges,order,assigned⟩
  have actual : PublishedRowPlacement N cell recv dataBits (pub 0).val published.val.2.2 := by
    rw [base,pubAt]; exact canonical
  have order := (ar).writer_order
  have first : origin ≤ control := by dsimp only [controlsBase,bases]; omega
  have headerBelow := (LocalRow.header_le_publicBase ar).trans (by omega : (ar).publicBase ≤ (ar).stop)
  have smallControl : control+8<2^w := (by omega : control+8<(ar).header.header).trans_le headerBelow |>.trans replay.stopFit
  obtain ⟨shape,_,_,_⟩ := signed_publication_fields task dir a u slot packet other old origin raw team subtotal fresh
    profile.length gates outputs width off ell (ar).cellStride (Pins.extendGuess v) installed smallControl (by omega : 1<2^w)
    bounds.fields replay.stopFit room operands state resident
  have low : a.frame+112 ≤ a.next := by unfold StartupArena.next StartupArena.hbase StartupArena.ibase StartupArena.broadcastBase StartupArena.dense; omega
  have pinWords : BootPins pub f ext copy (Directory.ISA.publish mid a.frame a.next rr) := by
    rw [←installed,←dataEq,←memEq]; exact pins
  have basedHeader : Header a.frame origin (ar).cables (ar).cells dir.entries (readings start) := by simpa only [base] using shape
  have dims := signed_published_label_layout task dir a.frame origin a.next gap start mid rep liveRep old raw team subtotal
    fresh profile.length gates outputs width off ell pub f copy base low span (by omega) (Nat.zero_lt_of_lt two)
    rawInput.blocks replay.stopFit basedHeader placed pinWords
  refine ⟨epoch,published,mid,epochAt,newMem,empty,cost,pubAt.symm ▸ sources,header,pubAt.symm ▸ pointers,
    ⟨fixedWriter⟩,fixedInput,actual,scan,?_,?_⟩
  swap
  · rw [newMem,base]
    exact dims
  intro valid allowed
  rw [newMem] at actual
  obtain ⟨_,_,_,_,rows⟩ := actual
  let result := SignedPrep.geometricHeaderReceipt (mac:=mac) (reg:=published.val.2.1) fixedWriter f prev fresh gates outputs
    width off ell control profile claims pad word fixedInput N cell recv dataBits rows valid allowed ref (fun _ => rfl)
    published.val.2.2 newMem
  exact ⟨result⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedSharedCandidate
section
/-! # Preparing the true physical rows of one admissible signed declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Tally JointHeader PackedHistoryCircuit LocalRow

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (len : header.length=skeleton.header)
    (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame : ℕ) (owner : ℕ → Fin (R+1)) (group : Fin ar.header.d → Fin (R+1))
    (word : Broadcast ar.n ar.header.d ar.header.cap)

local notation3 (prettyPrint := false) "X" => HeaderExterior skeleton header
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1))
  (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "tab" => ar.table frame ((D.directory pp lp).length+ar.header.d.choose 2)
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

variable (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)
    (epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u))
    (published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2)

/-- Widening the two route legs preserves the exact preceding header-copy
returns, including their original stream and final RAM. -/
def ReturnedHeaders.relayout {a b : WireLayout (R+1) r link} (eqn : b.header=a.header)
    {ext : Exterior R r link → Bool} (h : ReturnedHeaders G pin ext a w) : ReturnedHeaders G pin ext b w :=
  { h with resident := by simpa only [eqn] using h.resident
           room := by simpa only [eqn] using h.room }

set_option maxHeartbeats 3500000
set_option maxRecDepth 6000

include len in
/-- A single static allocation computed from the reference return serves every
exterior reading the same raw header. Each attached physical receipt is the
one executed at that exterior and team by the native directory and writer. -/
theorem signed_shared_candidate
    (received : ∀ (x : X) u, SignedPrep.HeaderWriterReceipt ar D pp lp owner decl group (PL u) (BF u)
      (pub x u) (mac x u) (published x u).val.2.1 (published x u).val.2.2)
    (empty : ∀ x u, (epoch x u).val.1.flatMap TeamRAM.Event.choices=[])
    {α ξ : ℝ} {scale : ℕ} (fit : Diagonal.RouteTableInputs ar D α ξ scale w frame link)
    (base : ∀ x u,(pub x u 0).val=frame) (pointers : ∀ x u, TablePointers tab (readings (published x u).val.2.2))
    (sources : ∀ (x : X) u, ProfileRouteInputs (G.processorFields u pin x.val (ib u) (hb u) (sb u))
      (BF u) (pub x u) (guess u) (published x u).val.2.2)
    (inputRoom : ∀ (x : X) u, (G.processorFields u pin x.val (ib u) (hb u) (sb u)).header.length ≤ frame)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+(PL u).count ≤ ar.header.header)
    (frameFit : ∀ x u, (BF u).Fits w (pub x u 0).val)
    (copied : ∀ x : X,ReturnedHeaders G pin x.val skeleton w)
    (x₀ : X) {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (widths : I → ℕ)
    (slotted : Memory w) (dest : ℕ) (P : SlottedWriter ar D pp lp (PL 0) (pub x₀ 0) slotted dest cell id widths)
    (start : (published x₀ 0).val.2.2 = Packing.Directory.ISA.publish slotted (pub x₀ 0 0).val dest (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (sourceTeams : D.teams=R+1)
    (literalRoom : D.literal ≤ TeamScales.literal α scale) (headerRoom : (skeleton.header:ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ) (profile : List Bool)
    (claims : List (List Bool)) (pad : ℕ)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub x₀ 0) (slotted:=slotted)
      (base:=dest) (BF 0) old fresh gates outputs bitWidth off ell controls profile claims pad word R (TeamScales.exterior ξ r scale))
    (valid : declarationInRange word) :
    ∃ (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header),
      let back := (HeaderExterior.changeLayout skeleton wire same header).symm
      ∃ F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back),
        PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb
          (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) (fun x u => epoch (back x) u)
          (fun x u => published (back x) u) (fun x u => (received (back x) u).endReg)
          (fun x u => (received (back x) u).out) (fun x u => (received (back x) u).events)
          (fun x u => (received (back x) u).history) F := by
  let H := fun u => (received x₀ u).history
  let label := (received x₀ 0).labeling
  obtain ⟨wire,same,calibrated⟩ := signed_reference_writer_layout fit H (base x₀) (pointers x₀)
    (sources x₀) (inputRoom x₀) subRoom (frameFit x₀) cell id widths slotted dest P start processors literal sourceTeams
    literalRoom headerRoom old fresh gates outputs bitWidth off ell controls profile claims pad word room owner group
    valid label.val.2.2 label.property (fun c => by rw [←base x₀ 0]; exact (received x₀ 0).owners c)
    (by funext j; rw [←base x₀ 0]; exact (received x₀ 0).groups j) (fun u => (received x₀ u).done)
  refine ⟨wire,same,?_⟩
  let back := (HeaderExterior.changeLayout skeleton wire same header).symm
  let e := fun (x : HeaderExterior wire header) u => epoch (back x) u
  let p := fun (x : HeaderExterior wire header) u => published (back x) u
  let A := fun (x : HeaderExterior wire header) u => received (back x) u
  have source (x : HeaderExterior wire header) u : ProfileRouteInputs
      (G.processorFields u pin x.val (ib u) (hb u) (sb u)) (G.transferFrame u wire.header (dst u))
      (pub (back x) u) (guess u) (p x u).val.2.2 := by rw [same]; exact sources (back x) u
  have room' (x : HeaderExterior wire header) u : (G.transferFrame u wire.header (dst u)).Fits w (pub (back x) u 0).val := by
    rw [same]; exact frameFit (back x) u
  let hdrs := fun x : HeaderExterior wire header => (copied (back x)).relayout G pin same
  let F := PreparationFrame.ofReferenceWriters G wire ar D pp lp owner decl group frame header (len.trans same.symm)
    pin guess dst ib hb sb (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) e p (fun x u => (A x u).endReg)
    (fun x u => (A x u).out) (fun x u => (A x u).events) (fun x u => (A x u).history)
    (fun x => empty (back x)) (fun x u => (A x u).done) fit room.teamArena.symm calibrated (fun x => base (back x))
    (fun x => pointers (back x)) source (fun x => inputRoom (back x)) subRoom room' cell id widths P.placement
    P.destinations P.slabs processors literal hdrs
  exact ⟨F, PreparationFrame.reference_sources G wire ar D pp lp owner decl group frame header (len.trans same.symm)
    pin guess dst ib hb sb (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) e p (fun x u => (A x u).endReg)
    (fun x u => (A x u).out) (fun x u => (A x u).events) (fun x u => (A x u).history)
    (fun x => empty (back x)) (fun x u => (A x u).done) fit room.teamArena.symm calibrated (fun x => base (back x))
    (fun x => pointers (back x)) source (fun x => inputRoom (back x)) subRoom room' cell id widths P.placement
    P.destinations P.slabs processors literal hdrs⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedCandidateSite
section
/-! # Bare-header signed sites and the common physical frame of an admitted declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM TeamContraction JointHeader Packing BorderVNP.Cube Physical LocalRow
open PackedHistoryCircuit Crossing

/-- The public information of an individual physical team on one bare header.
The retained row image, raw guard, and both executions refer to this same pin.
An admitted declaration can therefore be replayed before a joint-preparation
tuple has been selected. -/
structure CandidateSite {w R X : ℕ} (ar : CubeArena.Layout) (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (word : Broadcast ar.n ar.header.d ar.header.cap) (owner : ℕ → Fin (R+1))
    (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (frame receivingBase : ℕ) (pins : Pins.Layout) (fields : Pins.ProcessorFields pins) (f : BroadcastFrame)
    (guess : ℕ → Bool) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (reg : Bank w) (mem : Memory w)
    {I : Type*} [Fintype I] (host : I → Fin ar.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {D₀ : ℕ} {P A : Type*} {bits : P → ℕ} (N : Network D₀ P bits) (cell : N.Site → Fin ar.cells)
    (recv : A → Fin ar.cells) (amount : A → ℕ) where
  /-- Epoch and private placement on the actual chosen pin memory. -/
  epoch : Returns epochPlacement pub mac reg mem
  /-- Next header and seven-word demand-directory publication. -/
  published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2
  /-- RAM among the two native passes, before the public table is written. -/
  middle : Memory w
  epochMemory : epoch.val.2.2=middle
  actual : published.val.2.2=Directory.ISA.publish middle (pub 0).val receivingBase (D.directory pp lp)
  empty : epoch.val.1.flatMap TeamRAM.Event.choices=[]
  /-- Cost at the pinned entry, including its returned boot and pin. -/
  used : ℕ
  /-- Measured cost of the complete frozen geometry interpreter. -/
  profileCost : ℕ
  cost : used+traceCost epoch.val.1+traceCost published.val.1 ≤ profileCost+deliveryScanTicks D.entries D.teams D.sites
  origin : (pub 0).val=frame
  sources : ProfileRouteInputs fields f pub guess published.val.2.2
  fieldLength : fields.header.length=(pub 0).val
  pointers : ∀ count, TablePointers (ar.table frame count) (readings published.val.2.2)
  space : f.Fits w (pub 0).val
  /-- The occupied rows use the common actual keys, including live zero-width entries. -/
  placement : SlottedWriter ar D pp lp pins pub middle receivingBase host key sizes
  /-- Prior machine fields and budget of this site's physical frame. -/
  old : Fin 81 → Word w
  /-- Beginning of the geometry's scratch region. -/
  fresh : ℕ
  /-- Actual number of native gates in the profile. -/
  gates : ℕ
  /-- Actual geometry output count. -/
  outputs : ℕ
  /-- Number of bits in each emitted field. -/
  width : ℕ
  /-- Offset of the striped input. -/
  off : ℕ
  /-- Length of the striped input. -/
  ell : ℕ
  /-- Base of the signed physical controls. -/
  control : ℕ
  /-- Copied geometry history. -/
  profile : List Bool
  /-- Copied report claims of the selected header. -/
  claims : List (List Bool)
  /-- Trailing header padding length. -/
  pad : ℕ
  input : PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=middle) (base:=receivingBase)
    f old fresh gates outputs width off ell control profile claims pad word R X
  rows : PublishedRowPlacement N cell recv amount (pub 0).val published.val.2.2
  /-- Registers at the end of geometry, before private placements. -/
  geometryRegs : Bank w
  /-- The terminal frozen geometry's actual RAM. -/
  geometry : Memory w
  /-- The chronological return of the two publication passes on the terminal frozen memory. -/
  scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac geometryRegs geometry
  scanState : scan.val.2=published.val.2
  scanCost : traceCost scan.val.1≤deliveryScanTicks D.entries D.teams D.sites
  dimensions : let l := LabelIndex.layout frame (readings published.val.2.2)
    l.cells=ar.cells ∧ l.cableCount=ar.cables ∧ l.deliveryCount=(D.directory pp lp).length ∧ l.labels=ar.alphabet
  /-- The real native scheduler of this admitted declaration at this own team. -/
  receipt : HeaderWriterReceipt ar D pp lp owner decl group pins f pub mac published.val.2.1 published.val.2.2

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open BorderVNP.Cube Physical Tally JointHeader PackedHistoryCircuit LocalRow Crossing

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (len : header.length=skeleton.header)
    (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame receivingBase : ℕ) (owner : ℕ → Fin (R+1)) (group : Fin ar.header.d → Fin (R+1))
    (word : Broadcast ar.n ar.header.d ar.header.cap)
    (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)

local notation3 (prettyPrint := false) "X" => HeaderExterior skeleton header
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1))
  (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

include len in
/-- Choose the checked header's layout from its bare physical sites. Every exterior
and team is represented by a site at the actual epoch and directory memories,
independently of whether a joint-preparation prefix has previously been supplied.
All public data and paid report inputs on those sites remain accessible after relayout. -/
theorem signed_candidate_frame {α ξ : ℝ} {scale : ℕ} (fit : Diagonal.RouteTableInputs ar D α ξ scale w frame link)
    {I : Type*} [Fintype I] (host : I → Fin ar.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {D₀ : ℕ} {P A : Type*} {bits : P → ℕ} (N : Network D₀ P bits) (cell : N.Site → Fin ar.cells)
    (recv : A → Fin ar.cells) (amount : A → ℕ)
    (site : ∀ (x : X) u, SignedPrep.CandidateSite («X»:=TeamScales.exterior ξ r scale) ar D pp lp word owner decl group
      frame receivingBase (PL u) (G.processorFields u pin x.val (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u) (reg x u) (mem x u)
      host key sizes N cell recv amount)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+(PL u).count≤ar.header.header)
    (copied : ∀ x : X,ReturnedHeaders G pin x.val skeleton w) (x₀ : X)
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (teams : D.teams=R+1)
    (literalRoom : D.literal ≤ TeamScales.literal α scale) (headRoom : (skeleton.header:ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (valid : declarationInRange word) :
    ∃ (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header),
      let back := (HeaderExterior.changeLayout skeleton wire same header).symm
      let W := fun (x : HeaderExterior wire header) u => (site (back x) u).receipt
      ∃ F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back),
        PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb
          (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) (fun x u => (site (back x) u).epoch)
          (fun x u => (site (back x) u).published) (fun x u => (W x u).endReg)
          (fun x u => (W x u).out) (fun x u => (W x u).events) (fun x u => (W x u).history) F := by
  let first := site x₀ 0
  exact signed_shared_candidate G skeleton header len ar D pp lp pin guess dst ib hb sb frame owner group word pub mac reg mem
    (fun x u => (site x u).epoch) (fun x u => (site x u).published) (fun x u => (site x u).receipt)
    (fun x u => (site x u).empty) fit (fun x u => (site x u).origin) (fun x u => (site x u).pointers _)
    (fun x u => (site x u).sources) (fun x u => (site x u).fieldLength.le.trans_eq (site x u).origin)
    subRoom (fun x u => (site x u).space) copied x₀ host key sizes first.middle receivingBase first.placement
    first.actual processors literal teams literalRoom headRoom first.old first.fresh first.gates first.outputs
    first.width first.off first.ell first.control first.profile first.claims first.pad first.input valid

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedCandidateCubeWords
section
/-! # The field operands at a candidate's actual returned writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally TeamContraction JointHeader
open PackedHistoryCircuit Packing Packing.Directory LocalRow Transmission Crossing

variable {w R X : ℕ} (task : SignedTaskArena.Layout) {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    (raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (raw.2 p j))
variable {owner : ℕ → Fin (R+1)} {group : Fin task.cube.header.d → Fin (R+1)}
    {frame receiving : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {I : Type*} [Fintype I] {host : I → Fin task.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {dim : ℕ} {P A : Type*} {bits : P → ℕ} {N : Network dim P bits} {cell : N.Site → Fin task.cube.cells}
    {recv : A → Fin task.cube.cells} {amount : A → ℕ}

set_option maxHeartbeats 1500000 in
/-- The candidate's own label run, field installer words and private report
pointers are read from the selected public writer at this exact exterior. -/
theorem CandidateSite.signed_witness_words
    (site : CandidateSite (X:=X) task.cube D pp lp raw owner decl group frame receiving
      pins fields f guess pub mac reg mem host key sizes N cell recv amount)
    (old : Fin 81 → Word w) (origin edges cells pinned subtotal : ℕ)
    (signed : site.old=routingExtension (task.extension pinned f.team subtotal old) D origin edges cells)
    (range : declarationInRange raw) (axes : task.cube.header.a=task.cube.n+1) (space : task.after.packed≤2^w)
    (descriptors : task.after.descriptors<2^w) (params : task.p.parameters<2^w) (src : ℕ → ℕ)
    (image : src=readings site.receipt.history.sharedInput) :
    let W := site.receipt.history
    SharedCubeWords task decl group f.team (readings pub) src (D.directory pp lp).length ∧
    NativeEntry task.cube frame site.control decl.1 R
      (powerHeaderImage task.cube f.dst (readings site.receipt.labeling.val.2.2))
      (readings site.published.val.2.2) (readings W.dataInput) ∧
    readings W.dataInput (frame+44)=task.after.descriptors ∧ readings W.dataInput (frame+81)=task.cube.stop ∧
      readings W.dataInput (frame+95)=task.p.parameters := by
  intro W
  have boot := site.input
  rw [signed] at boot
  have native := site.receipt.native_entry task site.placement f old origin edges cells pinned subtotal site.fresh
    site.gates site.outputs site.width site.off site.ell site.control site.profile site.claims site.pad raw site.actual boot
  have words := site.receipt.report_input_words task f old origin edges cells pinned subtotal site.fresh site.gates
    site.outputs site.width site.off site.ell site.control site.profile site.claims site.pad raw site.actual boot descriptors params
  rw [site.origin] at native words
  exact ⟨site.receipt.shared_cube_words task site.placement f old origin edges cells pinned subtotal site.fresh site.gates
      site.outputs site.width site.off site.ell site.control site.profile site.claims site.pad raw site.actual boot range axes space image,
    native,words⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end
end
