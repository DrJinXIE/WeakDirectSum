module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G031
public import OAI.Grouped.G056
public import OAI.Grouped.G060
public import OAI.Fused.W0118
public import OAI.Compact.P118
public import OAI.Grouped.G062
public import OAI.Grouped.G059
public import OAI.Grouped.G057
public import OAI.Compact.P129
public import OAI.Grouped.G063
public import OAI.Grouped.G043
public import OAI.Fused.W0110
public import OAI.Grouped.G058
public import OAI.Fused.W0088
public import OAI.Grouped.G047
public import OAI.Compact.P031
public import OAI.Fused.W0120
public import OAI.Grouped.G033
public import OAI.Compact.P120
public import OAI.Grouped.G039
public import OAI.Fused.W0082
public import OAI.Fused.W0086

@[expose] public section

-- CLEAN MODULE OAI.Fused.W0138
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenPaddingControls
section
/-! # Checking physical endpoint padding after the frozen signed packet is read -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube Physical Scatter TeamRows DiagonalTallyPacketEmit FiniteEvaluator Evaluator
open BorderVNP.Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open NativeIntervals HostAddress VPVNP.MotifBase Diagonal.ExternalSew
open BottomReports BundleSort Diagonal.ExternalSew.FieldExport

/-- The state supplied to a team's first control scan after its real
owned return. Its immutable low words still come from the entered directory. -/
structure FrozenControlEntry (task : SignedTaskArena.Layout) (prog : OpenSuffix.Inputs)
    (base actual control offsets w : ℕ) (supplied : Fin task.cube.cells → ℕ) (entry output : ℕ → ℕ) : Prop where
  frame : actual=base
  frameEnd : base+112≤control
  ready : OpenSuffix.Ready prog actual output w
  placement : OpenSuffix.Placement prog task.cube task.before base output
  retained : CubeAllocation.HostRetention task.cube base entry entry output
  controlWord : output (base+92)=control
  controls : ∀ j : Fin 37, output (control+j.val)=task.controls j.val
  receive : ∀ c, output (offsets+2*task.cube.cables+c.val)=supplied c

/-- The same physical writer before and after its owned return. The low
report counts and original opener operands are read from the writer input. -/
structure FrozenControlReadback (task : SignedTaskArena.Layout) (prog : OpenSuffix.Inputs)
    (team base actual control offsets live ports bundles count w : ℕ) (supplied : Fin task.cube.cells → ℕ)
    (entry output : ℕ → ℕ) : Prop where
  owned : FrozenControlEntry task prog base actual control offsets w supplied entry output
  fields : task.OpenFields team base offsets control live ports bundles entry
  controlWords : ∀ j : Fin 37,entry (control+j.val)=task.controls j.val
  rows : entry (base+9) ≤ count
  cells : entry (base+11)=task.cube.cells

/-- Read the report descriptors, zero address and parameter count at the owned
output after their actual predecessor supplied the three signed frame words. -/
theorem FrozenControlEntry.report_inputs {task : SignedTaskArena.Layout} {prog : OpenSuffix.Inputs}
    {base actual control offsets w : ℕ} {supplied entry output}
    (h : FrozenControlEntry task prog base actual control offsets w supplied entry output)
    (data : entry (base+44)=task.after.descriptors ∧ entry (base+81)=task.cube.stop ∧
      entry (base+95)=task.p.parameters) :
    output (base+44)=task.after.descriptors ∧ output (base+81)=task.cube.stop ∧ output (base+95)=task.p.parameters := by
  have copy (j : ℕ) (hj : j<112) (n13 : j≠13) (n46 : j≠46) : output (base+j)=entry (base+j) :=
    h.retained.lower _ (by have := h.retained.primary; omega) (by omega) (by omega)
  exact ⟨(copy 44 (by decide) (by decide) (by decide)).trans data.1,
    (copy 81 (by decide) (by decide) (by decide)).trans data.2.1,
    (copy 95 (by decide) (by decide) (by decide)).trans data.2.2⟩

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    (task : SignedTaskArena.Layout)
    {decl : LengthDeclaration task.cube.n task.cube.header.d} {group : Fin task.cube.header.d → Fin (R+1)}
    {F : TeamRows.Returns (Fin (R+1)) task.cube w}
    {owners : (Packet task.cube.n task.cube.header.d task.cube.header.blocks → Selector task.cube.n task.cube.K task.cube.h) →
      Fin task.cube.header.d → Fin (R+1)}
    {template : Frame} {id : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → ℕ} {count : ℕ}

variable {dim sites ports cellBits lenBits geometryBits geoOrigin m next gap bankBits reportWidth broadcast : ℕ}
    {P : Type} {σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin ports)
    (fields : Fields sites task.cube.cables ports task.cube.cells cellBits lenBits geometryBits σ) (x : σ → Bool)
    (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (shape : Fin D.entries → BottomReports.BundleSort.Shape) (valid : VPVNP.VerifierNetwork.Frame σ Unit)
    (il : NativeIntervals.Layout) (previous dir : Fin (R+1) → ℕ → ℕ)
    {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin (R+1) → Fin m ↪o Fin il.count}
    {label : Fin task.cube.cells → Label (task.cube.n+1) task.cube.header.d}
    {hz : task.cube.header.d^(task.cube.n+1)=il.alphabet}
    (rows : ∀ u, PhysicalRows N cell il (previous u) ord (row u) Fin.valEmbedding label
      (productCode task.cube.n task.cube.header.d il.alphabet hz))
    (interval : ∀ u, il.Image (previous u) il.count (dir u))
    (packing : ∀ v, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) v ≤ task.cube.header.blocks*(task.cube.h*task.cube.b))

local notation "tables" => bases geoOrigin task.cube.cables task.cube.cells D.entries
local notation "ctrl" => controlsBase geoOrigin task.cube.cables task.cube.cells D.entries (D.teams*D.sites)
local notation "plan" => privateLayout il.frame geoOrigin task.cube.cables task.cube.cells D.entries D.description gap
local notation3 (prettyPrint := false) "banks" => task.cube.cellWriter il.frame ctrl decl.1
local notation "old" => siteID ∘ original
local notation3 (prettyPrint := false) "headers" => geometryHeaders fields old D.description (bankConfig banks gap valid) shape

variable (profile placed : Fin (R+1) → Memory w)
local notation3 (prettyPrint := false) "published(" u ")" => Directory.ISA.publish (placed u) il.frame next (D.directory pp lp)
variable {rr rt : Fin (R+1) → Bank w} {last : Fin (R+1) → Memory w} {es : Fin (R+1) → List (TeamRAM.Event w)}
    (W : ∀ u, WriterHistory task.cube.n reportWidth (H u).pub (H u).macros (rr u)
      (Directory.ISA.publish (placed u) il.frame next (D.directory pp lp)) (es u) (rt u) (last u))
local notation3 (prettyPrint := false) "bundle(" u ")" => fun i : Fin D.entries =>
  geometryHeader (Retains.id N) siteID fields (x:=x) plan (readings (W u).dataInput) task.cube.hostDirectory original i
    (shape i).copies (shape i).fine (shape i).incoming (shape i).cap


variable (valuation : Fin (R+1) → σ → Bool) (entryMem : Fin (R+1) → Memory w)
    (actualWriters : ∀ u, WriterHistory task.cube.n reportWidth (H u).pub (H u).macros (rr u)
      (entryMem u) (es u) (rt u) (last u))

local notation3 (prettyPrint := false) "actualBundle(" u ")" => fun i : Fin D.entries =>
  geometryHeader (Retains.id N) siteID fields (x:=valuation u) plan (readings (actualWriters u).dataInput)
    task.cube.hostDirectory original i (shape i).copies (shape i).fine (shape i).incoming (shape i).cap

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000
include rows interval in
/-- On an actual returned cube assignment the published placement and the
two physical sort arrays supply all preconditions of the host, bundle and
control writers after the endpoint test. The resulting family returns exactly
for packed assignments whose unused bits are zero on both sides. -/
theorem SharedWriters.frozen_control_tests_at (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) task.cube.header.blocks task.cube.K task.cube.h decl group)
    (handoff : OwnedHandoff f g src task.cube decl group template id count F)
    {q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) owners}
    (receipt : ObservedOwned task.cube decl group F owners (f.receivedRows g group) q)
    (entered : ∀ u, entryMem u=published(u))
    (ready : ∀ u, DataReady (H u).pub (actualWriters u).dataInput)
    (records : ∀ u, (DataWriter.layout (readings (H u).pub) (readings (actualWriters u).dataInput)).output=task.cube.records)
    (shared : ∀ u, src u=readings (actualWriters u).sharedInput)
    (fit : ∀ u, il.Fits w (previous u)) (physical : ∀ u, il.Fields (previous u)) (primary : ∀ u, il.frame=readings (H u).pub 0)
    (space : ∀ u, HostScatter.CableColumns task.cube il.frame il (previous u)) (widths : il.widths=task.cube.widthBase)
    (low : ∀ u z, z<task.cube.publicBase → dir u z=readings (published(u)) z)
    (entry : ∀ u, NativeEntry task.cube il.frame ctrl decl.1 R (LocalRow.powerHeaderImage task.cube broadcast (dir u))
      (readings (published(u))) (readings (actualWriters u).dataInput))
    (pointers : ∀ u, CubeAllocation.HostPointers task.cube il.frame (readings (published(u))))
    (rep : ∀ u, Represents N cell aux siteID edgeID portID fields (valuation u)) (codes : ∀ c, (fields.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^geometryBits)
    (cableHeader : ∀ u, Header il.frame geoOrigin task.cube.cables task.cube.cells D.entries (readings (published(u))))
    (image : ∀ u, Image fields old (portID ∘ live) (valuation u) geoOrigin (readings (profile u)))
    (room : task.OpenRoom il.frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (2^bankBits) w)
    (nextFit : il.frame+112 ≤ next) (reserve : next+7*D.candidates ≤ geoOrigin)
    (payload : ctrl ≤ task.p.bundlePayload) (rank : task.p.bundleInverse = task.p.bundlePayload+2^bankBits)
    (ctrlFit : ∀ j : Fin 37, task.controls j.val < 2^geometryBits)
    (boot : ∀ u, task.OpenFields u.val il.frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (readings (profile u)))
    (placement : ∀ u, (plan).Image (readings (profile u)) D.entries (readings (placed u)))
    (positive : 0<task.cube.header.d) (keysFit : task.cube.cells < 2^lenBits)
    (descFit : D.description < 2^geometryBits) (scanFit : 2^Nat.clog 2 D.entries*D.description < 2^geometryBits)
    (copies : ∀ i, (shape i).copies < 2^geometryBits)
    (strideFit : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^geometryBits)
    (capacity : ∀ c, suppliedSize N cell c+gap+Directory.DataSlabs.size (cell ∘ original) (fun _ => D.description) c ≤ task.cube.cellStride)
    (controls : ∀ u (j : Fin 37), readings (profile u) (ctrl+j.val)=task.controls j.val)
    (sorted : ∀ u (j : Fin (2^bankBits+2^bankBits)), readings (profile u) (task.p.bundlePayload+j.val) =
      ParseBatchSort.value (fun v => (CellPacketGeometry.geometry (source task.cube.cells bankBits headers)).eval (valuation u) (.inl (j,v)))) :
    let program := fun u : Fin (R+1) => task.openInputs u.val il.frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites)
      D.entries bankBits (cell ∘ original) (actualBundle(u))
    OpenSuffix.ControlFamily program F.pub F.macros F.finalRegs F.output
      (NativeAssignments.RoutedPins N cell owners (packedSlotEmbedding N cell ord label task.cube.header.blocks (task.cube.h*task.cube.b) packing) q) ∧
    ∀ u, FrozenControlReadback task (program u) u.val il.frame (F.pub u 0).val ctrl (tables).ends (tables).livePairs
      (D.teams*D.sites) D.entries (D.directory pp lp).length w (fun c => suppliedSize N cell c)
      (readings (actualWriters u).dataInput) (readings (F.output u)) := by
  replace entered := funext entered
  subst entryMem
  intro program
  have openAt (u : Fin (R+1)) := (entry u).open_sources_of_frozen_words task D decl.1 pp lp (Retains.id N) cell aux
    siteID edgeID portID original live fields (valuation u) shape valid (profile u) (placed u) (readings (actualWriters u).dataInput) room
    nextFit reserve payload rank ctrlFit (boot u) (placement u) positive keysFit descFit scanFit copies strideFit
    codes fieldRoom capacity (rep u) (image u) (controls u) (sorted u)
  have before : geoOrigin+5*task.cube.cables ≤ task.cube.header.header := by
    have h := room.controlEnd
    dsimp only [controlsBase,bases] at h
    omega
  have prior (u : Fin (R+1)) (z : ℕ) (lo : geoOrigin ≤ z) (hi : z<geoOrigin+5*task.cube.cables) :
      readings (published(u)) z=readings (profile u) z :=
    published_geometry pp lp (placement u) nextFit reserve z lo (by dsimp only [bases]; omega)
  have first : il.frame+112≤ctrl := by dsimp only [controlsBase,bases]; omega
  let currentBundle (u : Fin (R+1)) (i : Fin D.entries) :=
    geometryHeader (Retains.id N) siteID fields (x:=valuation u) plan (readings (actualWriters u).dataInput)
      task.cube.hostDirectory original i (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
  have localData (u : Fin (R+1)) := writer.returned_control_entry N cell aux siteID edgeID portID fields il
    (previous u) (dir u) (rows u) (interval u) packing symbols handoff receipt u (actualWriters u) (ready u) (records u)
    (shared u) (fit u) (physical u) (primary u) (space u) widths (low u) (entry u) (pointers u) (rep u) codes fieldRoom
    (fun c => by have bound := capacity c; omega) (cableHeader u) (image u) (prior u) (by omega) before task rfl
    (cell ∘ original) (currentBundle u) (openAt u).1 (openAt u).2.1 room rank (openAt u).2.2 first payload
  obtain ⟨endBanks,head⟩ := receipt.padding_family rows interval (fun u => (localData u).1) anchor
  constructor
  · apply OpenSuffix.ControlFamily.of_ready (fun u => (localData u).2.1)
    exact OpenSuffix.team_returns_iff_pins (rows anchor) (interval anchor) packing program F.pub F.macros F.finalRegs
      F.output (fun u => (localData u).2.1) endBanks head
  · intro u
    have base : (F.pub u 0).val=il.frame := (congrFun (congrArg readings (handoff.pub u)) 0).trans (primary u).symm
    have native : NativeEntry task.cube (readings (H u).pub 0) ctrl decl.1 R
        (LocalRow.powerHeaderImage task.cube broadcast (dir u)) (readings (published(u))) (readings (actualWriters u).dataInput) := by
      rw [←primary u]
      exact entry u
    have countLo := (entry u).low (il.frame+9) (by have := room.controlEnd; omega)
    have cellsLo := (entry u).low (il.frame+11) (by have := room.controlEnd; omega)
    have countBound : readings (actualWriters u).dataInput (il.frame+9) ≤ (D.directory pp lp).length := by
      refine countLo.trans_le ?_
      change (Directory.ISA.publish (placed u) il.frame next (D.directory pp lp) (il.frame+9)).val ≤ _
      rw [Directory.ISA.publish,Function.update_self]
      exact Nat.mod_le ..
    refine ⟨?_,(openAt u).1,(openAt u).2.1,countBound,cellsLo.trans (cableHeader u).cells⟩
    have keep := writer.owned_host_retention symbols handoff receipt u (actualWriters u) (ready u) (records u) (shared u)
      _ native
    change CubeAllocation.HostRetention task.cube (F.pub u 0).val
      (readings (published(u))) (readings (actualWriters u).dataInput) (readings (F.output u)) at keep
    rw [base] at keep
    have preserved := keep.from_written (entry u).low
    refine ⟨base,first,(localData u).2.1,?_,preserved,?_,?_,?_⟩
    · rw [←base]
      exact (localData u).2.2
    · exact (preserved.lower _ (by have := preserved.primary; omega) (by omega) (by omega)).trans (openAt u).1.controlWord
    · intro j
      exact (preserved.lower _ (by have := room.controlEnd; omega) (by omega) (by omega)).trans ((openAt u).2.1 j)

    · intro c
      let addr := (tables).ends+2*task.cube.cables+c.val
      have upper : addr < ctrl := by
        dsimp only [addr,bases,controlsBase]
        have hc := c.isLt
        omega
      have lowAddr : il.frame+112 ≤ addr := by
        dsimp only [addr,bases]
        omega
      have earlier := (image u).published_supplied N cell aux siteID edgeID portID fields D original live pp lp
        (rep u) codes fieldRoom (placement u) nextFit reserve c
      have secondary : addr<task.cube.header.header := by have := room.controlEnd; omega
      exact ((preserved.lower addr secondary (by omega) (by omega)).trans ((entry u).low addr secondary)).trans earlier

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000
include rows interval in
/-- On an actual returned cube assignment the published placement and the
two physical sort arrays supply all preconditions of the host, bundle and
control writers after the endpoint test. The resulting family returns exactly
for packed assignments whose unused bits are zero on both sides. -/
theorem SharedWriters.frozen_control_tests (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) task.cube.header.blocks task.cube.K task.cube.h decl group)
    (handoff : OwnedHandoff f g src task.cube decl group template id count F)
    {q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) owners}
    (receipt : ObservedOwned task.cube decl group F owners (f.receivedRows g group) q)
    (ready : ∀ u, DataReady (H u).pub (W u).dataInput)
    (records : ∀ u, (DataWriter.layout (readings (H u).pub) (readings (W u).dataInput)).output=task.cube.records)
    (shared : ∀ u, src u=readings (W u).sharedInput)
    (fit : ∀ u, il.Fits w (previous u)) (physical : ∀ u, il.Fields (previous u)) (primary : ∀ u, il.frame=readings (H u).pub 0)
    (space : ∀ u, HostScatter.CableColumns task.cube il.frame il (previous u)) (widths : il.widths=task.cube.widthBase)
    (low : ∀ u z, z<task.cube.publicBase → dir u z=readings (published(u)) z)
    (entry : ∀ u, NativeEntry task.cube il.frame ctrl decl.1 R (LocalRow.powerHeaderImage task.cube broadcast (dir u))
      (readings (published(u))) (readings (W u).dataInput))
    (pointers : ∀ u, CubeAllocation.HostPointers task.cube il.frame (readings (published(u))))
    (rep : Represents N cell aux siteID edgeID portID fields x) (codes : ∀ c, (fields.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^geometryBits)
    (cableHeader : ∀ u, Header il.frame geoOrigin task.cube.cables task.cube.cells D.entries (readings (published(u))))
    (image : ∀ u, Image fields old (portID ∘ live) x geoOrigin (readings (profile u)))
    (room : task.OpenRoom il.frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (2^bankBits) w)
    (nextFit : il.frame+112 ≤ next) (reserve : next+7*D.candidates ≤ geoOrigin)
    (payload : ctrl ≤ task.p.bundlePayload) (rank : task.p.bundleInverse = task.p.bundlePayload+2^bankBits)
    (ctrlFit : ∀ j : Fin 37, task.controls j.val < 2^geometryBits)
    (boot : ∀ u, task.OpenFields u.val il.frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (readings (profile u)))
    (placement : ∀ u, (plan).Image (readings (profile u)) D.entries (readings (placed u)))
    (positive : 0<task.cube.header.d) (keysFit : task.cube.cells < 2^lenBits)
    (descFit : D.description < 2^geometryBits) (scanFit : 2^Nat.clog 2 D.entries*D.description < 2^geometryBits)
    (copies : ∀ i, (shape i).copies < 2^geometryBits)
    (strideFit : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^geometryBits)
    (capacity : ∀ c, suppliedSize N cell c+gap+Directory.DataSlabs.size (cell ∘ original) (fun _ => D.description) c ≤ task.cube.cellStride)
    (controls : ∀ u (j : Fin 37), readings (profile u) (ctrl+j.val)=task.controls j.val)
    (sorted : ∀ u (j : Fin (2^bankBits+2^bankBits)), readings (profile u) (task.p.bundlePayload+j.val) =
      ParseBatchSort.value (fun v => (CellPacketGeometry.geometry (source task.cube.cells bankBits headers)).eval x (.inl (j,v)))) :
    let program := fun u : Fin (R+1) => task.openInputs u.val il.frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites)
      D.entries bankBits (cell ∘ original) (bundle(u))
    OpenSuffix.ControlFamily program F.pub F.macros F.finalRegs F.output
      (NativeAssignments.RoutedPins N cell owners (packedSlotEmbedding N cell ord label task.cube.header.blocks (task.cube.h*task.cube.b) packing) q) ∧
    ∀ u, FrozenControlEntry task (program u) il.frame (F.pub u 0).val ctrl (tables).ends w (fun c => suppliedSize N cell c)
      (readings (W u).dataInput) (readings (F.output u)) := by
  have physicalReadback := writer.frozen_control_tests_at task N cell aux siteID edgeID portID fields original live shape valid il previous
    dir rows interval packing profile placed (fun _ => x) _ W symbols handoff receipt (fun _ => rfl) ready records
    shared fit physical primary space widths low entry pointers (fun _ => rep) codes fieldRoom cableHeader image room
    nextFit reserve payload rank ctrlFit boot placement positive keysFit descFit scanFit copies strideFit capacity controls sorted
  exact ⟨physicalReadback.1,fun u => (physicalReadback.2 u).owned⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenCutHeader
section
/-! # The source report and fragment header of an attained frozen opening -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM FiniteEvaluator DiagonalTallyCellReports DiagonalTallyAllocation TeamContraction
open TeamContraction.JointHeader SignedTaskArena ScheduleClock

variable {w team base ctl offsets live ports bundles b raw reserve axes groups cap width : ℕ}
    (sa : SignedTaskArena.Layout) (owner : Fin bundles → Fin sa.cube.cells)
    (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w} {entry : Memory w}
    {layout : ReportLayout} {cells : List (ReportCell layout)} {cursor : ReportCursor} {description : ℕ}
local notation3 (prettyPrint := false) "H" => sa.openInputs team base offsets ctl live ports bundles b owner header

/-- Read the allocator's report cursor and all six fragment operands directly
on the true control and report memories. Only three original size words come
from outside the attained opening's receipt. -/
theorem ReportArgumentCut.header_on_frozen_control (opened : Returns controls pub mac bank entry)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    {source : ReportAssignments cells} (cut : ReportArgumentCut report source cursor description)
    {claimed : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width}
    (copied : HeaderSeed sa claimed pub raw team entry)
    {supplied : Fin sa.cube.cells → ℕ} {initial : ℕ → ℕ}
    (frozen : FrozenControlEntry sa H base (pub 0).val ctl offsets w supplied initial (readings entry))
    (room : ctl+37 ≤ sa.cube.header.header) (control : layout.control=ctl)
    {bl : CellBanks.Layout} (alloc : ReportAllocation sa.before sa.after bl layout cells sa.after.reportCursor)
    (bankAt : bl.bankStart=sa.cube.cellBank)
    (cables : readings entry (base+7)=sa.cube.cables) (rows : readings entry (base+9) ≤ sa.cube.maxRows)
    (cellCount : readings entry (base+11)=sa.cube.cells) :
    ∃ actual : ReportArgumentCut report source sa.after.reportCursor description, actual.argument=cut.argument ∧
      let out := readings report.val.2.2
      (FragmentRows.Layout.fromFrame (pub 0).val out).Fits w out ∧ out ((pub 0).val+92)=ctl ∧
        (∀ j : Fin 37, out (ctl+j.val)=sa.controls j.val) ∧ (FragmentRows.Layout.fromFrame (pub 0).val out).host.count=sa.cube.cables ∧
        out ((pub 0).val+9) ≤ sa.cube.maxRows ∧ out ((pub 0).val+11)=sa.cube.cells := by
  have baseEq := frozen.frame
  subst base
  obtain rfl := physical_report_cursor sa owner header opened cut.seed copied frozen.ready frozen.placement
    frozen.frameEnd room control frozen.controls
  have limit := sa.open_table_order.1
  have fixedFrame := frozen.frameEnd
  have beforeBank : ctl+37 ≤ sa.cube.cellBank := room.trans limit
  have chartFrame := cut.seed.framePointer
  have image := ((OpenSuffix.run _ frozen.ready).sound opened.property).2
  have keep (j : ℕ) (low : j<sa.cube.cellBank) (n35 : j≠(pub 0).val+35) (n90 : j≠(pub 0).val+90) :
      readings report.val.2.2 j=readings entry j := by
    have kept := report_return_before_cells cut.seed alloc report (x:=j) (bankAt ▸ low) (chartFrame ▸ n35)
    exact (congrArg Fin.val kept).trans ((congrFun image j).trans (sa.open_image_low owner header frozen.placement j low n90))
  refine ⟨cut,rfl,cut.fragment_fit,(keep _ (by omega) (by omega) (by omega)).trans frozen.controlWord,fun i => ?_,
    (keep _ (by omega) (by omega) (by omega)).trans cables,(keep _ (by omega) (by omega) (by omega)).trans_le rows,
    (keep _ (by omega) (by omega) (by omega)).trans cellCount⟩
  have := i.isLt
  exact (keep _ (by omega) (by omega) (by omega)).trans (frozen.controls i)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenControlReportAllocation
section
/-! # The report allocation at the frame actually read by an owned team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open FiniteEvaluator RoutingISA.Transmission DiagonalResidueRAM DiagonalTallyAllocation DiagonalTallyCellReports

/-- Transfer the observed directory seed to its semantic rows. The bank
uses the original frame word of this team, and the six-word headers are
read in the memory returned by its own control program. -/
theorem FrozenControlEntry.reportAllocationAtReturn
    {t : SignedTaskArena.Layout} {prog : OpenSuffix.Inputs} {frame ctl offsets w : ℕ}
    {supplied : Fin t.cube.cells → ℕ} {initial : ℕ → ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {regs : Bank w} {owned : Memory w}
    (entry : FrozenControlEntry t prog frame (pub 0).val ctl offsets w supplied initial (readings owned))
    (axis : Fin (t.cube.n+1))
    {layout semantic : ReportLayout} {cs : List (ReportCell layout)} {reported : List (ReportCell semantic)}
    (same : SameReportCells cs reported)
    (advance : Returns SignedPrep.controls pub mac regs owned)
    (_report : Returns prepareCellReports pub mac advance.val.2.1 advance.val.2.2)
    {cursor : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub advance.val.2.2 cs cursor description)
    (alloc : ReportAllocation t.before t.after (t.cube.cellWriter frame ctl axis) layout cs cursor) :
    PreparedReportInput pub advance.val.2.2 reported cursor description ∧
      ReportAllocation t.before t.after (t.cube.cellWriter (pub 0).val ctl axis) semantic reported cursor ∧
      CellPacket.WordsAt (readings advance.val.2.2) semantic.headers (reported.flatMap ReportCell.headerWords) := by
  have nativeSeed := same.source_seed seed
  have nativeAllocation := same.source_allocation alloc
  exact ⟨nativeSeed,entry.frame.symm ▸ nativeAllocation,RoutingISA.Evaluator.SignedPrep.PreparedReportInput.physicalHeaders nativeSeed nativeAllocation⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReachedReportOpeningTerm
section
/-! # Reading the actual opening and seed before a signed report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term TeamContraction

/-- Abstract the return values using the actual opening test's own
telescope, and keep its reached proof at those very arguments. -/
syntax "onPhysicalReportOpening% " term:max " with " ident+ " as " ident " => " term : term

elab_rules : term
  | `(onPhysicalReportOpening% $op with $ids:ident* as $received => $body) => do
    let checked ← elabTerm op none
    let rec take (i : Nat) (ty op : Expr) : TermElabM Expr := do
      if h : i < ids.size then
        let .forallE _ dom cod bi ← whnf ty | throwError "expected the next opening operand"
        withLocalDecl ids[i].getId bi dom fun v => do
          let term ← take (i+1) (cod.instantiate1 v) (mkApp op v)
          mkLambdaFVars #[v] term
      else
        withLetDecl received.getId ty op fun v => do
          let term ← elabTerm body none
          mkLetFVars #[v] term
    take 0 (← inferType checked) checked

private meta def physicalHead (ty : Expr) (c : Name) : MetaM Expr := do
  let some head ← whnfUntil ty c | throwError "expected {c} at the prepared report"
  return head

/-- Use the parameter values of a concrete reached control entry, matched
rows, control return, and report seed directly in the source bank proof. -/
syntax "physicalReportBank% " term:max term:max term:max term:max term:max term:max term:max : term

elab_rules : term
  | `(physicalReportBank% $entry $axis $same $advance $report $seed $alloc) => do
    let values ← #[entry,axis,same,advance,report,seed,alloc].mapM fun s => elabTerm s none
    let names := #[`entry,`axis,`same,`advance,`_report,`seed,`alloc]
    let op ← getConstInfo ``FrozenControlEntry.reportAllocationAtReturn
    forallTelescope op.type fun params _ => do
      let mut args := #[]
      for p in params do
        let name ← p.fvarId!.getUserName
        if let some i := names.idxOf? name then
          let v := values[i]!
          args := args.push (p.fvarId!,v)
          if [`entry,`same,`advance,`seed].contains name then
            let pattern ← inferType p
            let head := pattern.getAppFn.constName?.get!
            let real ← physicalHead (← inferType v) head
            for (f,a) in pattern.getAppArgs.zip real.getAppArgs do
              if f.isFVar then args := args.push (f.fvarId!,a)
      let mut result := Lean.mkConst op.name
      for p in params do
        let some (_,v) := args.find? (·.1 == p.fvarId!)
          | throwError "the observed native inputs leave {← p.fvarId!.getUserName} unavailable"
        result := mkApp result v
      return result

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateOpenedMemory
section
/-! # The original emitted packet on the actual control return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open CubeHeaderInstall CubeArena TeamContraction TeamContraction.JointHeader LocalRow Transmission
open VPVNP.BurstRAM
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {D₀ : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {initialBase receivingBase : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {I : Type*} [Fintype I] {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {representative : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
local notation3 (prettyPrint := false) "dec" => Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))
variable (site : CandidateSite (X:=X) t.cube D₀ pp lp raw representative
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receivingBase pins fields f guess pub mac reg mem resides keyID sizes N cell recv size)
    {origin : ℕ}
local notation3 (prettyPrint := false) "frame" => (pub 0).val
local notation "table" => bases origin t.cube.cables t.cube.cells D₀.entries
local notation "ctl" => controlsBase origin t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)
variable (team : Fin (R+1)) (host : Fin D₀.entries → Fin t.cube.cells) (source : Fin D₀.entries → ReportBundle)
    {b gap : ℕ} {ownedPub : Arg → Word w} {ownedMac : TeamOpcode.Macros w 8} {ownedReg : Bank w} {out : Memory w}
local notation "prog" => t.openInputs team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
  D₀.entries b host (ReportBundle.header ∘ source)
local notation "pre" => t.controlRows team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
local notation "groups" => t.bundleLayout frame ctl D₀.entries

omit [Fintype P] [Fintype A] in
/-- Before any report bits are chosen, the real control return has both the
published report-cell images and unchanged original packet words above its
control table. Those words include the sorted descriptors and their ranks. -/
theorem CandidateSite.opened_original_packet
    {supplied : Fin t.cube.cells → ℕ}
    (control : FrozenControlEntry t prog frame (ownedPub 0).val ctl (Bases.ends table) w supplied
      (readings site.receipt.history.dataInput) (readings out))
    (place : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings site.geometry) D₀.entries (readings site.middle))
    (lo : frame+112≤receivingBase) (storage : receivingBase+7*D₀.candidates≤origin)
    (advance : Returns SignedPrep.controls ownedPub ownedMac ownedReg out) :
    readings advance.val.2.2=(pre).published (grouped groups host source (OpenSuffix.hostImage frame (readings out))) ∧
    ∀ j, ctl+37≤j → j<t.cube.header.header → readings advance.val.2.2 j=readings site.geometry j := by
  have image := (OpenSuffix.control_return_facts prog control.ready advance).2.2.2
  change readings advance.val.2.2=(pre).published (grouped groups host source (OpenSuffix.hostImage (ownedPub 0).val (readings out))) at image
  rw [control.frame] at image
  refine ⟨image,?_⟩
  have stable : CubeAllocation.HostRetention t.cube frame (readings site.published.val.2.2)
      (readings site.receipt.history.dataInput) (readings out) :=
    ⟨control.retained.primary,fun j below ne₁ ne₂ =>
      (control.retained.lower j below ne₁ ne₂).trans (congrArg Fin.val (site.receipt.done.low j below)),
      control.retained.tables⟩
  have start : CubeAllocation.HostRetention t.cube (readings ownedPub 0)
      (readings (Packing.Directory.ISA.publish site.middle (readings ownedPub 0) receivingBase (D₀.directory pp lp)))
      (readings site.receipt.history.dataInput) (readings out) := by
    change CubeAllocation.HostRetention t.cube (ownedPub 0).val
      (readings (Packing.Directory.ISA.publish site.middle (ownedPub 0).val receivingBase (D₀.directory pp lp)))
      (readings site.receipt.history.dataInput) (readings out)
    rw [control.frame,←site.actual]
    exact stable
  have width : receivingBase+7*(D₀.directory pp lp).length≤origin :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left 7 (D₀.directory_length_le pp lp)) _).trans storage
  intro j after below
  have head : readings ownedPub 0=(pub 0).val := control.frame
  exact opened_body_from_geometry (sa:=t) (team:=team.val) (offsets:=(Bases.ends table)) («ctl»:=ctl)
    (live:=(Bases.livePairs table)) (ports:=D₀.teams*D₀.sites) (b:=b) host (ReportBundle.header ∘ source)
    (pub:=ownedPub) (mac:=ownedMac) (s:=ownedReg) (entry:=out) (origin:=origin)
    (cables:=t.cube.cables) (cells:=t.cube.cells) (entries:=D₀.entries) (rect:=D₀.teams*D₀.sites)
    (desc:=D₀.description) (gap:=gap) (next:=receivingBase) (geometry:=site.geometry) (placed:=site.middle)
    (D₀.directory pp lp) (by simpa only [head] using place) (by simpa only [head] using lo)
    width start advance (by simpa only [head,control.frame] using control.ready)
    (by simpa only [head] using control.placement) rfl j after below

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateReportedFrame
section
/-! # Fragment inputs preserved by the genuine owned and report returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator Packing BottomReports
open RoutingISA.Evaluator.SignedPrep FiniteEvaluator DiagonalTallyCellReports DiagonalTallyAllocation

variable {w team base ctl offsets live ports bundles b : ℕ} (t : SignedTaskArena.Layout)
    (owner : Fin bundles → Fin t.cube.cells) (headers : Fin bundles → BundleHeader)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {owned : Memory w}
    {supply : Fin t.cube.cells → ℕ} {input : ℕ → ℕ}
local notation "H" => t.openInputs team base offsets ctl live ports bundles b owner headers
local notation "rows" => t.controlRows team base offsets ctl live ports

/-- The report scanner changes its guess stream and private output buffers.
The original frame and the geometry control table remain readable on every
return, using the physical seed and allocation that precede the report. -/
theorem FrozenControlEntry.reported_fields
    (stage : FrozenControlEntry t H base (pub 0).val ctl offsets w supply input (readings owned))
    (fields : t.OpenFields team base offsets ctl live ports bundles input)
    (width : input (base+30)=w) (limit : input (base+14)=t.before.limit)
    (tasks : input (base+89)=(rows).tasks)
    (room : t.OpenRoom base offsets ctl live ports bundles (2^b) w)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {desc : ℕ} {banks : CellBanks.Layout}
    (advance : Returns SignedPrep.controls pub mac s owned)
    (run : Returns prepareCellReports pub mac advance.val.2.1 advance.val.2.2)
    (seed : PreparedReportInput pub advance.val.2.2 cs q desc)
    (alloc : ReportAllocation t.before t.after banks l cs q) (bank : banks.bankStart=t.cube.cellBank) :
    (rows).Fields (readings run.val.2.2) ∧ readings run.val.2.2 (base+30)=w ∧
      readings run.val.2.2 (base+14)=t.before.limit ∧ readings run.val.2.2 (base+89)=(rows).tasks ∧
      readings run.val.2.2 (base+92)=ctl ∧ ∀ i : Fin 37, readings run.val.2.2 (ctl+i.val)=t.controls i.val := by
  have frame : l.frame=base := seed.framePointer.symm.trans stage.frame
  have openImage := ((OpenSuffix.run H stage.ready).sound advance.property).2
  have low (z : ℕ) (before : z<t.cube.header.header) (n35 : z≠base+35) (n90 : z≠base+90) : readings run.val.2.2 z=readings owned z := by
    have below := before.trans_le t.open_table_order.1
    have preserved := ScheduleClock.report_return_before_cells seed alloc run (x:=z) (bank ▸ below) (frame ▸ n35)
    have wrote := congrFun openImage z
    change _=(H).image (pub 0).val (readings owned) z at wrote
    rw [stage.frame] at wrote
    exact (congrArg Fin.val preserved).trans (wrote.trans (t.open_image_low owner headers stage.placement z below n90))
  have read (i : ℕ) (small : i<112) (a : i≠13) (b' : i≠35) (c : i≠46) (d : i≠90) :
      readings run.val.2.2 (base+i)=input (base+i) := by
    have space : base+i<t.cube.header.header := by have := stage.retained.primary; omega
    exact (low _ space (by omega) (by omega)).trans (stage.retained.lower _ space (by omega) (by omega))
  have after := fields.transfer t (m':=readings run.val.2.2) fun i hi => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    exact read i (by omega) (by omega) (by omega) (by omega) (by omega)
  have controls (j : Fin 37) : readings run.val.2.2 (ctl+j.val)=t.controls j.val := by
    have first := stage.frameEnd
    exact (low _ (by have := room.controlEnd; omega) (by omega) (by omega)).trans (stage.controls j)
  exact ⟨(after.inputs t controls).2,(read 30 (by decide) (by decide) (by decide) (by decide) (by decide)).trans width,
    (read 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans limit,
    (read 89 (by decide) (by decide) (by decide) (by decide) (by decide)).trans tasks,after.controlWord,controls⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReachedOpenFields
section
/-! # Reading the original writer frame from its own reached opening -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM BorderVNP.Cube RoutingISA RoutingISA.Evaluator Packing BottomReports
open RoutingISA.Evaluator.SignedPrep FiniteEvaluator DiagonalTallyCellReports DiagonalTallyAllocation

variable {w team base ctl offsets live ports bundles b actual : ℕ} (t : SignedTaskArena.Layout)
    (owner : Fin bundles → Fin t.cube.cells) (headers : Fin bundles → BundleHeader)
    {supply : Fin t.cube.cells → ℕ} {input out : ℕ → ℕ}
local notation3 (prettyPrint := false) "H" => t.openInputs team base offsets ctl live ports bundles b owner headers

/-- The original writer frame has the very fields used by its returning
bundle and cell-control scans. Each such low word is retained through the
host scatter and the bundle table writes. -/
theorem FrozenControlEntry.writerOpenFields
    (stage : FrozenControlEntry t H base actual ctl offsets w supply input out) :
    t.OpenFields team base offsets ctl live ports bundles input := by
  have ready : OpenSuffix.Ready H base out w := stage.frame ▸ stage.ready
  let posted := (H).bundleImage base out
  have frameLow (i : ℕ) (small : i<112) (a13 : i≠13) (a46 : i≠46) :
      input (base+i)=posted (base+i) := by
    have top : base+i<t.cube.header.header := by have := stage.retained.primary; omega
    exact (stage.retained.lower _ top (by omega) (by omega)).symm.trans
      (t.open_bundle_low owner headers stage.placement _ (top.trans_le t.open_table_order.1)).symm
  have label (i : Fin 100) (n13 : i.val≠13) (n46 : i.val≠46) :
      input (base+i.val)=posted (base+i.val) := frameLow _ (by have := i.isLt; omega) n13 n46
  have atZero : input base=posted base := by simpa only [Nat.add_zero] using frameLow 0 (by decide) (by decide) (by decide)
  obtain ⟨cur,cellCount,banks,ends,cables,liveBase,portsCount,ctrl⟩ := ready.fields.frame
  have count : input (base+66)=bundles := by
    have top : base+66<t.cube.header.header := by have := stage.retained.primary; omega
    have dest := CubeAllocation.host_dest t.cube base out stage.placement.pointer stage.placement.bank stage.placement.ends
    have host : OpenSuffix.hostImage base out (base+66)=out (base+66) :=
      HostScatter.Layout.prefix_outside _ _ _ _ (fun i hi side own =>
        .inl ((top.trans_le t.open_table_order.1).trans_le (dest i hi side own).1))
    exact (stage.retained.lower _ top (by omega) (by omega)).symm.trans (host.symm.trans ready.bundleLoaded.2.2.1)
  refine ⟨atZero.trans cur,(label 15 (by decide) (by decide)).trans cellCount,count,
    (label 72 (by decide) (by decide)).trans banks,(label 87 (by decide) (by decide)).trans ends,
    (label 7 (by decide) (by decide)).trans cables,(label 65 (by decide) (by decide)).trans liveBase,?_,
    (label 92 (by decide) (by decide)).trans ctrl⟩
  exact (congrArg₂ Nat.mul (label 1 (by decide) (by decide)) (label 67 (by decide) (by decide))).trans portsCount

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateStartupWords
section
/-! # Sparse-call frame words from the signed startup packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA Evaluator Packing RoutingOutputs GeometryAdvice DiagonalResidueRAM
open TeamContraction ProcessorSlots

variable {w d : ℕ}

/-- The word width and the native call-limit and task pointer are already
present on the genuine returned profile RAM, before private placement. -/
theorem BootResidence.task_header_words (t : SignedTaskArena.Layout) (a : StartupArena) (team : Fin a.teams)
    (slot : ℕ) (p : ReferencePacket w d) (D : Directory.Layout) (other : Arg → Word w) (old : Fin 81 → Word w)
    (origin raw subtotal fresh profile gates outputs width off ell : ℕ)
    (selected : p.extension = signedProfileExtension t old D origin t.cube.cables t.cube.cells raw team.val
      subtotal fresh profile gates outputs width off ell) {f : BroadcastFrame} {A : AdviceLayout}
    {mac : TeamOpcode.Macros w 8} {bits : List Bool} {bank : Bank w} {initial after : Memory w}
    {k : ℕ} {g : Fin k → Bool} :
    let B := a.operands team slot p
    let args := core (withDemandBase (t.routeBank a.frame other) a.next) origin t.cube.cables t.cube.cells
    let pub := B.bank args
    B.Fits w → ∀ {F : Pins.ProcessorFields B.layout},
      BootResidence (F:=F) a team slot p f A pub mac bits initial bank g after →
      t.before.limit<2^w → (t.tasks 0 0 0 0).tasks<2^w →
    readings after (a.frame+30)=w ∧ readings after (a.frame+14)=t.before.limit ∧
      readings after (a.frame+89)=(t.tasks 0 0 0 0).tasks := by
  intro B args pub fit F attained limit taskFit
  obtain ⟨_,_,_,_,boot,resident⟩ := attained
  have base : (pub 0).val=a.frame := B.frameBase_word args fit
  obtain ⟨ordinary,extended⟩ := resident_frames a team slot p (Pins.extendGuess g) base boot resident
  have word := congrArg Fin.val ((ordinary 30).trans (boot.core 30).symm)
  have oldWidth := boot.frame.extension.2.2
  change readings after ((pub 0).val+30)=_ at word
  have savedWidth := word.trans oldWidth
  have calls := congrArg Fin.val (ordinary 14)
  change readings after ((pub 0).val+14)=t.before.limit % 2^w at calls
  have tasks := congrArg Fin.val (extended 58)
  rw [selected] at tasks
  change readings after ((pub 0).val+89)=(t.tasks 0 0 0 0).tasks % 2^w at tasks
  rw [base] at savedWidth calls tasks
  exact ⟨savedWidth,calls.trans (Nat.mod_eq_of_lt limit),tasks.trans (Nat.mod_eq_of_lt taskFit)⟩

end PackedHistoryCircuit

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open CubeHeaderInstall CubeArena TeamContraction TeamContraction.JointHeader LocalRow Transmission
open VPVNP.BurstRAM
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {D₀ : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {initialBase receivingBase : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {I : Type*} [Fintype I] {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {representative : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
local notation3 (prettyPrint := false) "dec" => Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))
variable (site : CandidateSite (X:=X) t.cube D₀ pp lp raw representative
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receivingBase pins fields f guess pub mac reg mem resides keyID sizes N cell recv size)
    {origin : ℕ}
local notation3 (prettyPrint := false) "frame" => (pub 0).val
local notation "table" => bases origin t.cube.cables t.cube.cells D₀.entries
local notation "ctl" => controlsBase origin t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)
omit [Fintype P] [Fintype A] in
/-- The native directory stages preserve every startup word below the
seven-word array except the published row count at offset nine. -/
theorem CandidateSite.dataInput_frame_word {gap : ℕ}
    (place : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings site.geometry) D₀.entries (readings site.middle))
    (lo : frame+112≤receivingBase) (span : receivingBase≤origin)
    (j : ℕ) (small : j<112) (other : j≠9) :
    readings site.receipt.history.dataInput (frame+j)=readings site.geometry (frame+j) := by
  have addr : frame+j<t.cube.header.header := by have full := site.input.frameSpace; omega
  have prior := site.receipt.done.low (frame+j) addr
  exact congrArg Fin.val (prior.trans ((congrFun site.actual _).trans
    (PackedHistoryCircuit.directoryPublished_low (D₀.directory pp lp) place span _ (by omega) (by omega))))

omit [Fintype P] [Fintype A] in
/-- The actual pointer words in a returned startup frame still select the
same control program on the native data writer. -/
theorem CandidateSite.dataInput_open_fields {gap team offsets control live ports bundles : ℕ}
    (place : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings site.geometry) D₀.entries (readings site.middle))
    (lo : frame+112≤receivingBase) (span : receivingBase≤origin)
    (fields : t.OpenFields team frame offsets control live ports bundles (readings site.geometry)) :
    t.OpenFields team frame offsets control live ports bundles (readings site.receipt.history.dataInput) := by
  apply fields.transfer t
  intro j listed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  exact site.dataInput_frame_word N t cell recv size raw place lo span j (by omega) (by omega)

omit [Fintype P] [Fintype A] in
/-- Each scalar operand of the fragment builder is unchanged by the actual
private placement, seven-word publication and returned directory prefix. -/
theorem CandidateSite.task_header_inputs {gap : ℕ}
    (place : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings site.geometry) D₀.entries (readings site.middle))
    (lo : frame+112≤receivingBase) (span : receivingBase≤origin)
    (passed : readings site.geometry (frame+30)=w ∧ readings site.geometry (frame+14)=t.before.limit ∧
      readings site.geometry (frame+89)=(t.tasks 0 0 0 0).tasks) :
    readings site.receipt.history.dataInput (frame+30)=w ∧
    readings site.receipt.history.dataInput (frame+14)=t.before.limit ∧
    readings site.receipt.history.dataInput (frame+89)=(t.tasks 0 0 0 0).tasks := by
  have low := site.dataInput_frame_word N t cell recv size raw place lo span
  exact ⟨(low 30 (by decide) (by decide)).trans passed.1,(low 14 (by decide) (by decide)).trans passed.2.1,
    (low 89 (by decide) (by decide)).trans passed.2.2⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateReportedMarkers
section
/-! # Original descriptor ranks through an actual signed report return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open CubeHeaderInstall CubeArena TeamContraction TeamContraction.JointHeader LocalRow Transmission
open VPVNP.BurstRAM
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {D₀ : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {initialBase receivingBase : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {I : Type*} [Fintype I] {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {representative : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
local notation3 (prettyPrint := false) "dec" => Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))
variable (site : CandidateSite (X:=X) t.cube D₀ pp lp raw representative
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receivingBase pins fields f guess pub mac reg mem resides keyID sizes N cell recv size)
    {origin : ℕ}
local notation3 (prettyPrint := false) "frame" => (pub 0).val
local notation "table" => bases origin t.cube.cables t.cube.cells D₀.entries
local notation "ctl" => controlsBase origin t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)
variable (team : Fin (R+1)) (host : Fin D₀.entries → Fin t.cube.cells) (source : Fin D₀.entries → ReportBundle)
    {b gap : ℕ} {ownedPub : Arg → Word w} {ownedMac : TeamOpcode.Macros w 8} {ownedReg : Bank w} {out : Memory w}
local notation "prog" => t.openInputs team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
  D₀.entries b host (ReportBundle.header ∘ source)
local notation "pre" => t.controlRows team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
local notation "groups" => t.bundleLayout frame ctl D₀.entries

omit [Fintype P] [Fintype A] in
/-- Both markers of every descriptor are in the protected original packet
range; the very control return of this candidate retains their values. -/
theorem CandidateSite.opened_marker_bounds
    {supplied : Fin t.cube.cells → ℕ}
    (control : FrozenControlEntry t prog frame (ownedPub 0).val ctl (Bases.ends table) w supplied
      (readings site.receipt.history.dataInput) (readings out))
    (place : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings site.geometry) D₀.entries (readings site.middle))
    (lo : frame+112≤receivingBase) (storage : receivingBase+7*D₀.candidates≤origin)
    (advance : Returns SignedPrep.controls ownedPub ownedMac ownedReg out)
    (dirs : SignedTaskArena.GeometryDirectories) {C : ℕ} (ranks : dirs.MarkerBounds C (readings site.geometry))
    (lower : ctl+37≤dirs.sorted+dirs.padded) (upper : dirs.sorted+2*dirs.padded≤t.cube.header.header) :
    dirs.MarkerBounds C (readings advance.val.2.2) := by
  have kept := site.opened_original_packet N t cell recv size raw team host source control place lo storage advance
  exact ranks.retained le_rfl (fun j h₁ h₂ => kept.2 j (lower.trans h₁) (h₂.trans_le upper))

section Task

open SignedTaskArena FragmentRows GeometryAdvice
variable {fresh fieldHeader gates outputs bitWidth descriptorColumn : ℕ}
local notation3 (prettyPrint := false) "tapeStart" => Allocation.dest fresh fieldHeader gates outputs bitWidth
local notation3 (prettyPrint := false) "report₀" => reportLayout t.before t.after frame ctl t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "dirs" => SignedTaskArena.GeometryDirectories.mk t.p.sorted t.p.padded t.p.stops t.p.bundlePayload t.p.bundleInverse
variable (counts : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
local notation3 (prettyPrint := false) "cs₀" => directoryCells groups pre report₀ host source
  (grouped groups host source (OpenSuffix.hostImage frame (readings out))) counts

set_option maxRecDepth 7000
set_option maxHeartbeats 2200000

omit [Fintype P] [Fintype A] in
/-- On any actual returned report of this candidate, the descriptor markers
are read from the original attained geometry return and the task extent
is needed precisely at the physical rows owned by this team. -/
theorem CandidateSite.report_task_geometry
    {supplied : Fin t.cube.cells → ℕ}
    (control : FrozenControlEntry t prog frame (ownedPub 0).val ctl (Bases.ends table) w supplied
      (readings site.receipt.history.dataInput) (readings out))
    (place : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings site.geometry) D₀.entries (readings site.middle))
    (lo : frame+112≤receivingBase) (storage : receivingBase+7*D₀.candidates≤origin)
    (advance : Returns SignedPrep.controls ownedPub ownedMac ownedReg out)
    {banks : CellBanks.Layout} {q : ReportCursor} {description : ℕ}
    (alloc : ReportAllocation t.before t.after banks report₀ cs₀ q) (seed : PreparedReportInput ownedPub advance.val.2.2 cs₀ q description)
    (report : Returns prepareCellReports ownedPub ownedMac advance.val.2.1 advance.val.2.2)
    (dest : origin=tapeStart) (start : frame+112 ≤ fresh) (cap : t.cube.cells≤t.p.report.cells)
    (total : t.cube.cables*3+(Packing.RoutingOutputs.count t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)+
      ((t.cube.cells+(D₀.entries+t.cube.cells))+(37+(descriptorColumn+2*t.p.padded)))) ≤ outputs)
    (cube : t.cube.header.header=Allocation.stop fresh fieldHeader gates outputs bitWidth w)
    (sorted : t.p.sorted=ctl+37+descriptorColumn) (ranks : (dirs).MarkerBounds t.cube.cells (readings site.geometry))
    (bank : banks.bankStart=t.cube.cellBank) (stride : banks.stride=t.cube.cellStride) :
    t.SparsePlacement frame ctl ∧ TaskSourceGeometry t frame (Bases.ends table) ctl (readings report.val.2.2) (some team.val) := by
  have next : origin+outputs ≤ t.cube.header.header := by
    rw [dest,cube]; dsimp only [Allocation.stop,Allocation.packed,Allocation.dense]; omega
  have afterControl : ctl+37+descriptorColumn+2*t.p.padded≤origin+outputs := by
    dsimp only [controlsBase,bases,Packing.RoutingOutputs.count] at total ⊢
    omega
  have typed := site.opened_marker_bounds N t cell recv size raw team host source control place lo storage advance dirs
    ranks (by dsimp only; omega) (by dsimp only; omega)
  have setup := t.signedReport_owned_inputs host source counts (by simpa only [control.frame] using control.ready)
    control.frame advance
  obtain ⟨tape,rfl⟩ := (reportReturnEquiv seed ownedMac advance.val.2.1).surjective report
  subst origin
  have trueFrame : readings ownedPub 0=frame := control.frame
  have built := reportReturn_task_geometry_owned alloc seed ownedMac advance.val.2.1 tape (trueFrame.symm ▸ start)
    cap total cube sorted typed trueFrame.symm bank stride setup.1 team.val setup.2
  simpa only [trueFrame] using built

end Task
end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedCandidateGeometry
section
/-! # The reached control words and typed geometry on an issued report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open CubeHeaderInstall CubeArena TeamContraction TeamContraction.JointHeader LocalRow Transmission
open VPVNP.BurstRAM
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

open SignedTaskArena FragmentRows GeometryAdvice

/-- The issued sparse compiler reads the returned report RAM. Its input
contains the same grouped rows and the untouched public marker tables
that the native opening received at this site. -/
structure IssuedGeometry (task : SignedTaskArena.Layout) (team frame offsets ctl live ports word : ℕ)
    (profile source opened reported : ℕ → ℕ) : Prop where
  /-- The grouped rows at the return of the original control scan. -/
  grouped : opened=(task.controlRows team frame offsets ctl live ports).published source
  /-- The packet body, after the fixed 37 control words, retains the profile image. -/
  body : ∀ z, ctl+37≤z → z<task.cube.header.header → opened z=profile z
  /-- The scalar frame of the actual compact task rows. -/
  fields : (task.controlRows team frame offsets ctl live ports).Fields reported
  /-- The native word width at primary word 30. -/
  wordWidth : reported (frame+30)=word
  /-- The first private call directory follows the pre-task allocation. -/
  callLimit : reported (frame+14)=task.before.limit
  /-- The actual location of the emitted task array. -/
  tasks : reported (frame+89)=(task.tasks team frame offsets ctl).tasks
  /-- The indirect pointer to the real task controls. -/
  pointer : reported (frame+92)=ctl
  /-- All scalar controls are the ones installed for this task. -/
  controls : ∀ i : Fin 37, reported (ctl+i.val)=task.controls i.val
  /-- The report address ranges fit the native sparse reservation. -/
  placement : task.SparsePlacement frame ctl
  /-- The marked sections retain their stored counts, inverses, and owner. -/
  geometry : TaskSourceGeometry task frame offsets ctl reported (some team)

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {D₀ : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {initialBase receivingBase : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {I : Type*} [Fintype I] {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {representative : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
local notation3 (prettyPrint := false) "dec" => Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))
variable (site : CandidateSite (X:=X) t.cube D₀ pp lp raw representative
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receivingBase pins fields f guess pub mac reg mem resides keyID sizes N cell recv size)
    {origin : ℕ}
local notation3 (prettyPrint := false) "frame" => (pub 0).val
local notation "table" => bases origin t.cube.cables t.cube.cells D₀.entries
local notation "ctl" => controlsBase origin t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)
variable (team : Fin (R+1)) (host : Fin D₀.entries → Fin t.cube.cells) (source : Fin D₀.entries → ReportBundle)
    {b gap : ℕ} {ownedPub : Arg → Word w} {ownedMac : TeamOpcode.Macros w 8} {ownedReg : Bank w} {out : Memory w}
local notation "prog" => t.openInputs team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
  D₀.entries b host (ReportBundle.header ∘ source)
local notation "pre" => t.controlRows team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
local notation "groups" => t.bundleLayout frame ctl D₀.entries


open SignedTaskArena FragmentRows GeometryAdvice
variable {fresh fieldHeader gates outputs bitWidth descriptorColumn : ℕ}
local notation3 (prettyPrint := false) "tapeStart" => Allocation.dest fresh fieldHeader gates outputs bitWidth
local notation3 (prettyPrint := false) "report₀" => reportLayout t.before t.after frame ctl t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "dirs" => SignedTaskArena.GeometryDirectories.mk t.p.sorted t.p.padded t.p.stops t.p.bundlePayload t.p.bundleInverse
variable (counts : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
local notation3 (prettyPrint := false) "cs₀" => directoryCells groups pre report₀ host source
  (grouped groups host source (OpenSuffix.hostImage frame (readings out))) counts

set_option maxRecDepth 7000
set_option maxHeartbeats 2200000


local notation3 (prettyPrint := false) "baseRAM" => readings site.geometry

omit [Fintype P] [Fintype A] in
/-- Extract all physical control and geometry fields of a reached candidate
before launching its sparse encoder. The source is the opened host, and the
output is this very report return. -/
theorem CandidateSite.issued_report_geometry
    {supplied : Fin t.cube.cells → ℕ}
    (control : FrozenControlEntry t prog frame (ownedPub 0).val ctl (Bases.ends table) w supplied
      (readings site.receipt.history.dataInput) (readings out))
    (place : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings site.geometry) D₀.entries (readings site.middle))
    (lo : frame+112≤receivingBase) (storage : receivingBase+7*D₀.candidates≤origin)
    (advance : Returns SignedPrep.controls ownedPub ownedMac ownedReg out)
    {banks : CellBanks.Layout} {q : ReportCursor} {description : ℕ}
    (alloc : ReportAllocation t.before t.after banks report₀ cs₀ q) (seed : PreparedReportInput ownedPub advance.val.2.2 cs₀ q description)
    (report : Returns prepareCellReports ownedPub ownedMac advance.val.2.1 advance.val.2.2)
    (dest : origin=tapeStart) (start : frame+112 ≤ fresh) (cap : t.cube.cells≤t.p.report.cells)
    (total : t.cube.cables*3+(Packing.RoutingOutputs.count t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)+
      ((t.cube.cells+(D₀.entries+t.cube.cells))+(37+(descriptorColumn+2*t.p.padded)))) ≤ outputs)
    (cube : t.cube.header.header=Allocation.stop fresh fieldHeader gates outputs bitWidth w)
    (sorted : t.p.sorted=ctl+37+descriptorColumn) (ranks : (dirs).MarkerBounds t.cube.cells (readings site.geometry))
    (bank : banks.bankStart=t.cube.cellBank) (stride : banks.stride=t.cube.cellStride)
    (room : t.OpenRoom frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites) D₀.entries (2^b) w)
    (original : baseRAM (frame+30)=w ∧ baseRAM (frame+14)=t.before.limit ∧ baseRAM (frame+89)=(t.tasks 0 0 0 0).tasks)
    : IssuedGeometry t team.val (ownedPub 0).val (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
      w (readings site.geometry) (grouped groups host source (OpenSuffix.hostImage frame (readings out)))
      (readings advance.val.2.2) (readings report.val.2.2) := by
  have outer := site.task_header_inputs N t cell recv size raw place lo (by omega) original
  have boot := control.writerOpenFields t host (ReportBundle.header ∘ source)
  have scalars := control.reported_fields t host (ReportBundle.header ∘ source) boot outer.1 outer.2.1 outer.2.2
    room advance report seed alloc bank
  have geometry := site.report_task_geometry N t cell recv size raw team host source counts control place lo storage
    advance alloc seed report dest start cap total cube sorted ranks bank stride
  have opened := site.opened_original_packet N t cell recv size raw team host source control place lo storage advance
  rw [control.frame]
  exact ⟨opened.1,opened.2,scalars.1,scalars.2.1,scalars.2.2.1,scalars.2.2.2.1,
    scalars.2.2.2.2.1,scalars.2.2.2.2.2,geometry.1,geometry.2⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenPublicationOperands
section
/-! # The actual ordinary, extended and budget fields at a deployed signed profile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction.ProcessorSlots Packing.RoutingOutputs PackedHistoryCircuit

/-- The ordinary task bank installs its complete route bank, demand-base
operand, and three initial geometry fields at the addresses used by the
signed native pin publisher. -/
theorem Layout.ordinary_routed {w : ℕ} (task : Layout) (a : StartupArena)
    (origin plan entry query gates : ℕ) (old : Arg → Word w) :
    let ordinary := task.ordinary a origin plan entry query gates old
    ordinary=core (withDemandBase (task.routeBank a.frame ordinary) a.next) origin task.cube.cables task.cube.cells := by
  intro ordinary
  funext j
  fin_cases j <;> rfl

end RoutingISA.SignedTaskArena

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)


local notation "off" => StartupArena.literal A₀/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation3 (prettyPrint := false) "sitePlace" => fun u : Fin (R+1) => ReaderPlacement.inArena A₀
  (places u).valuation (places u).entry (places u).totals (Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell)
local notation3 (prettyPrint := false) "deployed" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L t task exteriorBudget

open Packing.RoutingOutputs CubeHeaderInstall

/-- Every real processor starts its signed publisher with the seven-word
demand destination and profile controls in the actual public argument bank.
Its stored budget is the same integral bound tested by the team scheduler. -/
theorem ChosenReader.deployedFrozenSites_publication (u : Fin (R+1)) (Xfit : exteriorBudget<2^rw) :
    let slot := adviceOffsetWith physical r 32 64 rw (k+1)
    let packet := reader.packetAt (sitePlace u)
    let B := (A₀).operands u slot packet
    let raw := SignedTaskArena.rawAddress A₀ task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
    let G := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let args := (A₀).unitAddresses slot packet
    let f := G.transferFrame u args.header args.dst
    (deployed).publicWords u=B.bank (core (withDemandBase (task.routeBank (A₀).frame ((ordinary).publicWords u)) (A₀).next)
      origin task.cube.cables task.cube.cells) ∧
    packet.extension=signedProfileExtension task (signedBudgetWords rw exteriorBudget) dir origin task.cube.cables
      task.cube.cells raw u.val rw fresh reserve (Table.size t) o field off ell ∧
    (routingExtension (task.extension raw u.val rw (signedBudgetWords rw exteriorBudget)) dir origin task.cube.cables task.cube.cells 0).val=exteriorBudget ∧
    (dir).teams=B.layout.teams ∧ (dir).processors=B.layout.processors ∧ (dir).literal=B.layout.literal ∧ (dir).link=B.layout.link ∧
    f.dst=(A₀).broadcastBase ∧ f.teams=R+1 := by
  intro slot packet B raw G args f
  refine ⟨?_,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · change (reader.siteOperandsWith physical P ordinary sitePlace fit L.header u).bank ((ordinary).publicWords u)=_
    have op := reader.siteOperands_arenaWith physical P ordinary fit
      (fun v => (places v).valuation) (fun v => (places v).entry) (fun v => (places v).totals)
      (fun v => Allocation.fields (pinned v) fresh reserve (Table.size t) o field off ell) L u
    rw [op]
    exact congrArg B.bank (task.ordinary_routed A₀ origin 0 query guesses reader.gates (S.publicWords u))
  · apply reader.deployedFrozenSites_fields
  · exact signedBudgetWords_routed task dir raw u.val rw origin task.cube.cables task.cube.cells exteriorBudget Xfit

end Diagonal

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Fused.W0143
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalRegisteredHostScan
section
/-! # The original host reader on its registered routed assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open BorderVNP.Cube Cube.Physical Cube.Physical.NativeAssignments

/-- Apply a registered reader to the matching physical transmission and its same native
observation. The requested output keeps both endpoint payloads of the original route. -/
theorem registeredHostScan {R w : Nat} {ar : CubeArena.Layout}
    {registered resident : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) →
      Fin ar.header.d → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {raw : Symbols ar.header.d → List Bool}
    {group : Fin ar.header.d → Fin (R+1)} {owned : TeamRows.Returns (Fin (R+1)) ar w}
    (names : registered=resident) (matched : Matching ar resident decl raw)
    (seen : ObservedOwned ar decl group owned resident raw matched.val)
    {claim : Routed (b:=ar.b) (s:=ar.s) registered → Prop}
    (read : ∀ mat : Matching ar registered decl raw, ObservedOwned ar decl group owned registered raw mat.val →
      claim mat.val) :
    claim (matched.val.atRegisteredOwner names) := by
  cases names
  exact read matched seen

end TeamContraction

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.Inherited

/-- Padding outside the live slots reads the same complete payload after recovering the registered owner. -/
theorem Routed.pins_atRegisteredOwner {D C n d blocks K h b s : Nat} {P Team : Type}
    {bits : P → Nat} (N : Network D P bits) (cell : N.Site → Fin C)
    {registered resident : (Packet n d blocks → Selector n K h) → Fin d → Team}
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (physical : Routed (b:=b) (s:=s) resident) (names : registered=resident) :
    RoutedPins N cell registered slot (physical.atRegisteredOwner names) ↔ RoutedPins N cell resident slot physical := by
  cases names
  rfl

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDeployedFrozenFront
section
/-! # The actual deployed site as the chosen positive geometry reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation "first" => freeStartWith physical r 32 64 rw (k+1)


local notation "off" => StartupArena.literal A₀/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation3 (prettyPrint := false) "sitePlace" => fun u : Fin (R+1) => ReaderPlacement.inArena A₀
  (places u).valuation (places u).entry (places u).totals (Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell)
local notation3 (prettyPrint := false) "geo" => fun _ : Fin (R+1) => GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw)
  fresh (Allocation.packed fresh reserve (Table.size t) o field rw) t (fun i => (A₀).broadcastBase+1+i.val))
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))
local notation3 (prettyPrint := false) "deployed" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L t task exteriorBudget

/-- Use the installed table directly in the chosen profile geometry, including
its actual allocated reader placement, signed descriptions and exterior budget. -/
theorem ChosenReader.deployedFrozenSites_eq_startup :
    deployed = reader.startupSitesWith physical P ordinary sitePlace fit dir (signedBootStripe first)
      (Allocation.stripe fresh reserve (Table.size t) o field off ell) (fun _ => []) geo strings L.header := rfl

/-- The true deployed pin operands have exactly the sizes and broadcast pointer
in the charged startup. The returned packet and native route loop use the same
physical word width and literal count. -/
theorem ChosenReader.deployedFrozenSites_frontOperands (u : Fin (R+1)) :
    let G := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let packet := reader.packetAt (sitePlace u)
    let slot := adviceOffsetWith physical r 32 64 rw (k+1)
    let args := (A₀).unitAddresses slot packet
    let op := reader.siteOperandsWith physical P ordinary sitePlace fit L.header u
    let f := G.transferFrame u args.header args.dst
    packet.bits.length=reader.packetBitCount ∧ rw≤packet.bits.length ∧ args.header=L.header ∧
      args.dst=(A₀).broadcastBase ∧ f.literal=(A₀).literal ∧ op.layout.count=f.processors*f.literal :=
  reader.frozenSignedData_frontOperands physical P ordinary fit W pos sites edges ports copies bundles headerFactor
    (fun v => (places v).valuation) (fun v => (places v).entry) (fun v => (places v).totals) (fun v => pinned v)
    L t (signedBootStripe first) (fun _ => []) gap u

open RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator

/-- The witness for the particular profile returned by the actual deployed
site can be reused in its entire pin-indexed equivalence. This keeps the
subsequent placement and its public schedule at precisely that returned state. -/
theorem ChosenReader.deployedFrozenSites_profile_charge (u : Fin (R+1)) (pin : Fin indexWidth → Bool)
    (exterior : Exterior R r link → Bool) :
    let G := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let packet := reader.packetAt (sitePlace u)
    let slot := adviceOffsetWith physical r 32 64 rw (k+1)
    let args := fun v => (A₀).unitAddresses slot (reader.packetAt (sitePlace v))
    let op := reader.siteOperandsWith physical P ordinary sitePlace fit L.header u
    let f := G.transferFrame u L.header (A₀).broadcastBase
    let F := G.processorFields u pin exterior (args u).ibase (args u).hbase (args u).starbase
    let init := processorMemory F rw
    let pub := (deployed).publicWords u
    let bank := (deployed).registers u
    let cost := jointBudget packet.bits.length rw+f.readTicks+2+
      ((pinSetup.slots+17*op.layout.count+1)+GeometryAdviceRate.ticks (Table.size t) reserve o field rw)
    ∀ (B : BootedPinStart SparseExterior.driver G (deployed).publicWords (deployed).registers args pin exterior u),
      let mac := install SparseExterior.driver (k+1) B.start.routines
      ∀ {dest : ℕ} {words : Fin o → ℕ} {resident : (Fin B.start.guessWidth → Bool) → Memory rw → Prop},
        ProfilePaths (withStartup pinGeometry) B.start.guessWidth pub mac bank init True cost dest words resident →
        ∀ (v : Fin B.start.guessWidth → Bool) (run : Returns (withStartup pinGeometry) pub mac bank init),
          run.val.1.flatMap TeamRAM.Event.choices=List.ofFn v →
          ∃ profile : (Fin B.start.guessWidth → Bool) ≃ Returns (withStartup pinGeometry) pub mac bank init,
            (∀ bits, (profile bits).val.1.flatMap TeamRAM.Event.choices=List.ofFn bits) ∧ profile v=run ∧
            traceCost run.val.1 ≤ jointBudget packet.bits.length rw+f.readTicks+2+
              (pinSetup.slots+17*(f.processors*f.literal)+1)+GeometryAdviceRate.ticks (Table.size t) reserve o field rw := by
  intro G packet slot args op f F init pub bank cost B mac dest words resident paths v run read
  obtain ⟨profile,actual⟩ := paths.outputs True.intro
  have given := (actual (profile.symm run)).1
  rw [Equiv.apply_symm_apply,read] at given
  have digit : profile.symm run=v := (List.ofFn_inj.mp given).symm
  have same : profile v=run := by rw [←digit,Equiv.apply_symm_apply]
  refine ⟨profile,fun g => (actual g).1,same,?_⟩
  have paid := (actual v).2.1
  rw [same] at paid
  have count : op.layout.count=f.processors*f.literal :=
    (reader.deployedFrozenSites_frontOperands physical P S fit W pos sites edges ports copies bundles headerFactor
      L t task exteriorBudget u).2.2.2.2.2
  dsimp only [cost] at paid
  rw [count] at paid
  simpa only [Nat.add_assoc] using paid


end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointCalibratedFront
section
/-! # Calibrating the signed route on the joint prefix's own exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.CompactMachine
open Routing BorderVNP.Cube Physical Tally LocalRow PackedHistoryCircuit


variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun u => (B u).start))

local notation3 (prettyPrint := false) "vst(" i ")" => PinStart.visits id (fun k => (B k).start) (a i)
local notation3 (prettyPrint := false) "lib(" i ")" => install SparseExterior.driver n (B i).start.routines
local notation3 (prettyPrint := false) "sub(" i ")" => (B i).pins (a i).1
local notation3 (prettyPrint := false) "digits" => fun i => Pins.extendGuess (a i).1
local notation3 (prettyPrint := false) "loc(" i ")" => G.pinLayout i (args i).ibase (args i).hbase (args i).starbase
local notation3 (prettyPrint := false) "cpu(" i ")" => G.processorFields i pin ext (args i).ibase (args i).hbase (args i).starbase
local notation3 (prettyPrint := false) "bf(" i ")" => G.transferFrame i (args i).header (args i).dst

variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
    {group : Fin ar.header.d → Fin (R+1)} (word : Broadcast ar.n ar.header.d ar.header.cap)
    {frame hdr : ℕ}
local notation3 (prettyPrint := false) "declared" => Prod.mk (Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1))
  (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "tab" => ar.table frame ((D.directory pp lp).length+ar.header.d.choose 2)
local notation3 (prettyPrint := false) "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h declared group

set_option maxRecDepth 5500
set_option maxHeartbeats 1500000

/-- Calibrate the wire layout from the lead team's actual publication. The other
teams use their own returned row writers at their substituted pins. The shared
route is ready on the literal visit RAM and its entire profile trace is retained. -/
theorem joint_calibrated_front
    (epoch : ∀ u, Returns epochPlacement (pub u) (lib(u)) (sub(u)).val.2.1 (sub(u)).val.2.2)
    (published : ∀ u, Returns Packing.Directory.ISA.program (pub u) (lib(u))
      (epoch u).val.2.1 (epoch u).val.2.2)
    (empty : ∀ u, (epoch u).val.1.flatMap TeamRAM.Event.choices=[])
    {atWriter : Fin (R+1) → Bank w × Memory w}
    (scanState : ∀ u, atWriter u=(published u).val.2)
    (W : ∀ u, SignedPrep.HeaderWriterReceipt ar D pp lp owner declared group (loc(u)) (bf(u))
      (pub u) (lib(u)) (atWriter u).1 (atWriter u).2)
    {α ξ : ℝ} (fit : Diagonal.RouteTableInputs ar D α ξ n w frame link)
    (base : ∀ u, (pub u 0).val=frame) (headers : ∀ u, (args u).header=hdr)
    (pointers : ∀ u, TablePointers tab (readings (published u).val.2.2))
    (sources : ∀ u, ProfileRouteInputs (cpu(u)) (bf(u)) (pub u) (Pins.extendGuess (a u).1) (published u).val.2.2)
    (inputSize : ∀ u, (cpu(u)).header.length=(pub u 0).val)
    (subRoom : ∀ u, frame+13<(args u).ibase ∧ (args u).ibase+(loc(u)).count≤ar.header.header)
    (frameFit : ∀ u, (bf(u)).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {key : I ↪ ℕ} {widths : I → ℕ}
    {mid : Memory w} {raw : ℕ} (writer : SlottedWriter ar D pp lp (loc(0)) (pub 0) mid raw cell key widths)
    (atRaw : (published 0).val.2.2=Packing.Directory.ISA.publish mid (pub 0 0).val raw (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (teams : D.teams=R+1)
    (literalRoom : D.literal≤TeamScales.literal α n) (headerRoom : (hdr:ℝ)≤r*(n:ℝ)^(24/25:ℝ))
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ) (profile : List Bool)
    (claims : List (List Bool)) (pad : ℕ)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub 0) (slotted:=mid) (base:=raw)
      (bf(0)) old fresh gates outputs bitWidth off ell controls profile claims pad word R (TeamScales.exterior ξ r n))
    (valid : declarationInRange word) :
    ∃ wire : WireLayout (R+1) r link, wire.header=hdr ∧
      SharedRoutePrepared G pin ext wire D pp lp owner ar.cellBank ar.cellStride tab row pub
        (fun u => (vst(u)).profile.val.2.2)
        (fun u => (args u).dst) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) digits ∧
      ∀ u, (vst(u)).profile.val.2=((W u).endReg,(W u).out) ∧
        (vst(u)).profile.val.1=(epoch u).val.1++((published u).val.1++(W u).events) := by
  have scan := funext scanState
  subst atWriter
  let label := (W 0).labeling
  obtain ⟨wire,head,prepared⟩ := signed_reference_writer_layout (G:=G) (pin:=pin) (ext:=ext) (header:=hdr)
    (ib:=fun u => (args u).ibase) (hb:=fun u => (args u).hbase) (sb:=fun u => (args u).starbase)
    (dst:=fun u => (args u).dst) (guess:=digits) fit (fun u => (W u).history) base pointers
    (fun u => headers u ▸ sources u) (fun u => ((inputSize u).trans (base u)).le) subRoom
    (fun u => headers u ▸ frameFit u) cell key widths mid raw writer atRaw processors literal teams literalRoom
    headerRoom old fresh gates outputs bitWidth off ell controls profile claims pad word (headers 0 ▸ room) owner group
    valid label.val.2.2 label.property (fun c => by rw [←base 0]; exact (W 0).owners c)
    (by funext j; rw [←base 0]; exact (W 0).groups j) (fun u => (W u).done)
  have same (u : Fin (R+1)) := SignedPrep.return_eq_of_empty (pub u) (lib(u)) (OAI.Computability.BorderVNP.RoutingISA.Evaluator.SignedPrep.schedule_native ..)
    (SignedPrep.returnedSchedule (epoch u) (published u) (W u).history) (vst(u)).profile
    (SignedPrep.returnedSchedule_empty (epoch u) (published u) (W u).history (empty u))
  have states (u : Fin (R+1)) : (vst(u)).profile.val.2=((W u).endReg,(W u).out) :=
    congrArg (fun p => p.val.2) (same u).symm
  have ram := funext fun u => congrArg Prod.snd (states u)
  refine ⟨wire,head,ram ▸ prepared,fun u => ⟨states u,?_⟩⟩
  exact congrArg (fun p => p.val.1) (same u).symm

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointCalibratedClocks
section
/-! # The two front clock windows of a joint return on its calibrated wire -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.CompactMachine
open Routing BorderVNP.Cube Physical Tally LocalRow PackedHistoryCircuit
open ScheduleClock

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun u => (B u).start))

local notation3 (prettyPrint := false) "lib(" i ")" => install SparseExterior.driver n (B i).start.routines
local notation3 (prettyPrint := false) "sub(" i ")" => (B i).pins (a i).1
local notation3 (prettyPrint := false) "loc(" i ")" => G.pinLayout i (args i).ibase (args i).hbase (args i).starbase
local notation3 (prettyPrint := false) "cpu(" i ")" => G.processorFields i pin ext (args i).ibase (args i).hbase (args i).starbase
local notation3 (prettyPrint := false) "bf(" i ")" => G.transferFrame i (args i).header (args i).dst

variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    (word : Broadcast ar.n ar.header.d ar.header.cap)
    {frame hdr : ℕ}
local notation3 (prettyPrint := false) "declared" => Prod.mk (Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1))
  (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "tab" => ar.table frame ((D.directory pp lp).length+ar.header.d.choose 2)
variable (label : Fin ar.cells → Label (ar.n+1) ar.header.d) (recv : Fin (D.directory pp lp).length → Fin ar.cells)
local notation3 (prettyPrint := false) "amount" => fun i : Fin (D.directory pp lp).length => (D.directory pp lp)[i.val].width
local notation3 (prettyPrint := false) "groups" => fun j : Fin ar.header.d => TeamNative.owner R
  (declarationWeight ar.header.blocks ar.b ar.K ar.h declared label recv amount) j.val
local notation3 (prettyPrint := false) "owners" => fun c : ℕ => if h:c<ar.cells then (groups) (label ⟨c,h⟩ (declared).1) else 0

set_option maxRecDepth 5500
set_option maxHeartbeats 1500000

/-- The admitted geometric labels of this prefix determine its route, and
each team's actual writer at its scanned directory pays the same two front
windows. A single calibrated wire serves the entire tuple. -/
theorem joint_calibrated_clocks
    (epoch : ∀ u, Returns epochPlacement (pub u) (lib(u)) (sub(u)).val.2.1 (sub(u)).val.2.2)
    (published : ∀ u, Returns Packing.Directory.ISA.program (pub u) (lib(u))
      (epoch u).val.2.1 (epoch u).val.2.2)
    (empty : ∀ u, (epoch u).val.1.flatMap TeamRAM.Event.choices=[])
    {atWriter : Fin (R+1) → Bank w × Memory w}
    (scanState : ∀ u, atWriter u=(published u).val.2)
    (W : ∀ u, SignedPrep.HeaderWriterReceipt ar D pp lp owners declared groups (loc(u)) (bf(u))
      (pub u) (lib(u)) (atWriter u).1 (atWriter u).2)
    {α ξ : ℝ} (fit : Diagonal.RouteTableInputs ar D α ξ n w frame link)
    (base : ∀ u, (pub u 0).val=frame) (headers : ∀ u, (args u).header=hdr)
    (pointers : ∀ u, TablePointers tab (readings (published u).val.2.2))
    (sources : ∀ u, ProfileRouteInputs (cpu(u)) (bf(u)) (pub u) (Pins.extendGuess (a u).1) (published u).val.2.2)
    (inputSize : ∀ u, (cpu(u)).header.length=(pub u 0).val)
    (subRoom : ∀ u, frame+13<(args u).ibase ∧ (args u).ibase+(loc(u)).count≤ar.header.header)
    (frameFit : ∀ u, (bf(u)).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {key : I ↪ ℕ} {widths : I → ℕ}
    {mid : Memory w} {raw : ℕ} (writer : SlottedWriter ar D pp lp (loc(0)) (pub 0) mid raw cell key widths)
    (atRaw : (published 0).val.2.2=Packing.Directory.ISA.publish mid (pub 0 0).val raw (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (teams : D.teams=R+1)
    (literalRoom : D.literal≤TeamScales.literal α n) (headerRoom : (hdr:ℝ)≤r*(n:ℝ)^(24/25:ℝ))
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ) (profile : List Bool)
    (claims : List (List Bool)) (pad : ℕ)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub 0) (slotted:=mid) (base:=raw)
      (bf(0)) old fresh gates outputs bitWidth off ell controls profile claims pad word R (TeamScales.exterior ξ r n))
    (valid : declarationInRange word)
    (allowed : broadcastAllowed R (TeamScales.exterior ξ r n) ar.header.blocks ar.b ar.K ar.h label recv amount word)
    (hosts : ∀ i,(recv i).val=(D.directory pp lp)[i.val].cell)
    (pos : 0<D.processors) (two : D.fields≤2) (block : 0<D.block)
    (budget : PhaseCharges) (count geometry : ℕ) (bound : CoreAt α ξ n)
    (coreRoom : 2048*(TeamScales.exterior ξ r n+(R+1+1)^3+(tab).count+r+1)≤budget.core)
    (beforeRoom : ∀ u, geometry+beforeDirectory (R+1) D.sites D.entries+
      rawScheduleTicks ar frame (args u).dst (declared).1.val R (D.directory pp lp).length
        (readings (atWriter u).2)≤budget.before) :
    ∀ u, ProfileClock (ar:=ar) id B a u hdr count geometry (deliveryScanTicks D.entries (R+1) D.sites)
      (atWriter u) budget := by
  obtain ⟨wire,head,ready,_⟩ := joint_calibrated_front id B a word epoch published empty scanState W fit
    base headers pointers sources inputSize subRoom frameFit writer atRaw processors literal teams literalRoom
    headerRoom old fresh gates outputs bitWidth off ell controls profile claims pad room valid
  intro u
  exact profileClock_of_writer (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (frame:=frame) (label:=label) (recv:=recv)
    (decl:=declared) (α:=α) (ξ:=ξ) (published:=atWriter u) id B a u ready head (fit.physicalLink.trans (by rw [room.teamArena]))
    allowed.2 hosts processors literal literalRoom pos writer.fields two block (headers u ▸ W u)
    rfl budget count geometry bound coreRoom (beforeRoom u)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateOriginalPublication
section
/-! # The native placement recovered for any selected signed candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w)

variable {R X baseFrame : ℕ} {pp lp : ℕ → ℕ × ℕ} {word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (R+1)} {guesses : ℕ → Bool}
    {I A : Type} [Fintype I] {host : I → Fin task.cube.cells} {ids : I ↪ ℕ} {size : I → ℕ}
    {recv : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : SignedPrep.CandidateSite (X:=X) task.cube dir pp lp word owner decl group baseFrame a.next
      (a.operands u slot packet).layout fields f guesses pub mac postPin pinMem host ids size N cell recv amount)

local notation3 (prettyPrint := false) "pr" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tabs" => bases origin task.cube.cables task.cube.cells dir.entries

/-- Recover the native (possibly noncanonical on unused table entries)
writer on the candidate's own chronological first two returns. -/
theorem PublishedPin.candidate_geometry
    (sources : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost) :
    (pr).Image (readings site.geometry) dir.entries (readings site.middle) ∧
    (pr).Fits w (readings site.geometry) ∧
    Nonempty (SlottedWriter task.cube dir (Directory.ISA.placement (readings site.middle) (pr).raw)
      (Directory.ISA.placement (readings site.middle) (tabs).livePairs) (a.operands u slot packet).layout pub site.middle a.next
      (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
        (cell ∘ original)) (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
      (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) := by
  have raw := PublishedPin.actual_slotted task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
    pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost sources site.epoch site.published
  obtain ⟨_,fit,placed,writer⟩ := raw
  exact ⟨by simpa only [site.epochMemory] using placed,fit,by simpa only [site.epochMemory] using writer⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateSlottedEntry
section
/-! # The entered publication and native writer at a registered candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

/-- The edge endpoints and cable words precede the geometry controls. -/
theorem cableEnd_of_controls {origin cables cells entries ports bound : ℕ}
    (fits : controlsBase origin cables cells entries ports + 37 ≤ bound) :
    origin + 5 * cables ≤ bound := by
  dsimp only [controlsBase, bases] at fits
  omega

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateArgumentPublication
section
/-! # The actual directory publication underlying a candidate's argument window -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w)


variable {R X : ℕ} {word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (R+1)} {guess : ℕ → Bool}
local notation3 (prettyPrint := false) "regPP" => NativeDemands.privatePair N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "regLP" => NativeDemands.livePair N cell edgeID portID dir original live gap
variable {I A : Type} [Fintype I] {host : I → Fin task.cube.cells} {keys : I ↪ ℕ} {sizes : I → ℕ}
    {recv : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : SignedPrep.CandidateSite (X:=X) task.cube dir
      (NativeDemands.privatePair N cell edgeID portID dir original live gap)
      (NativeDemands.livePair N cell edgeID portID dir original live gap) word owner decl group a.frame a.next
      (a.operands u slot packet).layout fields f guess pub mac postPin pinMem host keys sizes N cell recv amount)
local notation3 (prettyPrint := false) "pr" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
local notation3 (prettyPrint := false) "actualPP" => ISA.placement (readings site.middle) (pr).raw
local notation3 (prettyPrint := false) "actualLP" => ISA.placement (readings site.middle) (tabs).livePairs
local notation3 (prettyPrint := false) "nativeHost" => Sum.elim
  (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)) (cell ∘ original)
local notation3 (prettyPrint := false) "nativeKey" => numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID))
local notation3 (prettyPrint := false) "nativeSizes" => Sum.elim
  (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description)

private theorem publication_congr {w : ℕ} (middle output : Memory w) (frame base : ℕ)
    {first second : List Directory.Row} (actual : output=ISA.publish middle frame base first)
    (same : first=second) : output=ISA.publish middle frame base second :=
  actual.trans (congrArg (ISA.publish middle frame base) same)

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

/-- On the candidate's actual epoch return, the canonical raw-row guard can be
read on the two physical placement tables. The writer that is about to run
starts at exactly the resulting native directory, with its real input and
output pointer. -/
theorem PublishedPin.candidate_argument_publication {s cuts ownerWidth fieldWidth : ℕ}
    {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (geometry : Fields s task.cube.cables p task.cube.cells cuts ownerWidth fieldWidth σ)
    (x : σ → Bool) (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID geometry x)
    (numbers : ∀ c, (geometry.cells c).val=c.val)
    (room : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^fieldWidth)
    (bounds : dir.DestinationBounds) (width : ∀ i,bits (live i)=dir.block)
    (image : Image geometry (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings site.geometry))
    (sources : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost) :
    let mid := site.middle
    let pp := actualPP
    let lp := actualLP
    (pr).Image (readings site.geometry) dir.entries (readings mid) ∧ (pr).Fits w (readings site.geometry) ∧
      Nonempty (SlottedWriter task.cube dir pp lp (a.operands u slot packet).layout pub mid a.next nativeHost nativeKey nativeSizes) ∧
      SignedPrep.PinnedRawInput (ar:=task.cube) (D:=dir) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=mid) (base:=a.next)
        f site.old site.fresh site.gates site.outputs site.width site.off site.ell site.control site.profile site.claims site.pad word R X ∧
      site.published.val.2.2=ISA.publish mid (pub 0).val a.next (dir.directory pp lp) ∧
      DataReady pub site.receipt.history.dataInput ∧
        (RoutingISA.Transmission.DataWriter.layout (readings pub) (readings site.receipt.history.dataInput)).output=task.cube.records := by
  intro mid pp lp
  obtain ⟨placed,fit,writer⟩ := PublishedPin.candidate_geometry task dir N cell edgeID portID original live
    a u slot packet origin gap f hdr fields pub mac v postPin pinMem site sources
  have stored := NativeDemands.rows_eq_native N cell edgeID portID dir original live gap aux siteID geometry x a.frame
    origin (readings site.geometry) (readings mid) net numbers room bounds width image placed fit
  have equalRows : dir.directory regPP regLP=dir.directory pp lp := stored
  exact ⟨placed,fit,writer,site.input.commonPlacement (pp':=pp) (lp':=lp) equalRows,
    publication_congr mid site.published.val.2.2 (pub 0).val a.next site.actual equalRows,
    site.receipt.done.emission.demand.ready,site.receipt.done.emission.demand.records⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateSlottedFrame
section
/-! # The actual public frame of a registered placement and writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA CellMacro.Generator Packing.RoutingOutputs
open BorderVNP.TeamContraction

variable {R r t d link inner n w : ℕ} {Edge : Type} {gen : Fragment IO} {G : Wiring R r t d link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {u : Fin (R+1)}
    (boot : BootedPinStart gen G pub reg args pin ext u)

/-- The original returned prefix reads the physical team's public operand function. -/
theorem start_public_words : boot.start.pub = pub u := rfl

/-- Transfer the actual startup address to word zero of this returned prefix. -/
theorem start_frame_of_public {frame : ℕ} (h : (pub u 0).val = frame) :
    (boot.start.pub 0).val = frame := h

/-- Read the routing header at word zero of this very returned prefix. -/
theorem start_routing_header {origin edges cells entries : ℕ} {mem : ℕ → ℕ}
    (h : Header (pub u 0).val origin edges cells entries mem) :
    Header (boot.start.pub 0).val origin edges cells entries mem := h

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end
end
