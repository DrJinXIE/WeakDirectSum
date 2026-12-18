module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G059
public import OAI.Fused.W0082
public import OAI.Grouped.G064
public import OAI.Grouped.G027
public import OAI.Fused.W0140
public import OAI.Fused.W0144
public import OAI.Fused.W0069
public import OAI.Grouped.G063
public import OAI.Grouped.G053
public import OAI.Grouped.G062
public import OAI.Fused.W0120
public import OAI.Grouped.G034
public import OAI.Fused.W0145
public import OAI.Compact.P015
public import OAI.Grouped.G065
public import OAI.Grouped.G060
public import OAI.Grouped.G056
public import OAI.Grouped.G046
public import OAI.Grouped.G058
public import OAI.Grouped.G026
public import OAI.Grouped.G037
public import OAI.Fused.W0136
public import OAI.Fused.W0032
public import OAI.Grouped.G041
public import OAI.Fused.W0076
public import OAI.Grouped.G035
public import OAI.Grouped.G031
public import OAI.Grouped.G040

@[expose] public section

-- CLEAN MODULE OAI.Fused.W0151
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedReceivedFinish
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The signed tally receipt on the actual owned report tape and final prepared state -/

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.SignedTaskArena RoutingISA.Evaluator FiniteEvaluator NativeAssignments
open scoped BigOperators Classical

variable {D B w : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) (pub : Arg → Word w) (control fieldWidth bodyCap : ℕ)
set_option quotPrecheck false
local notation "layout" => reportLayout sa.before sa.after (Fin.val (pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local notation "gadgets" => sa.p.report.gadgets
local notation "nteams" => sa.cube.teams
variable {cell : N.Site → Fin sa.cube.cells}
    (slot : LiveBit N cell ↪ Slot sa.cube.n sa.cube.header.d sa.cube.header.blocks (sa.cube.h*sa.cube.b))
    (tags : N.Tables (Entry (Fin sa.p.parameters) (Fin sa.p.report.gadgets))) (x : Ports bits)
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (words : PowerWords (Fin sa.cube.teams) (Fin sa.p.parameters) (Fin sa.p.report.gadgets) B N tags)
    (label : Fin sa.cube.cells → Label (sa.cube.n+1) sa.cube.header.d) (team : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (rc : ReceivedRows (fun _ : Fin sa.cube.teams => reportLayout sa.before sa.after (Fin.val (pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (hosts : ∀ j : (u : Fin sa.cube.teams) × Fin (rc.cells u).length, pathCellOwner label team a (rc.order j)=j.1)
    (t : Fin sa.cube.teams) (tapes : ∀ u : Fin sa.cube.teams, ReportTape (rc.cells u))
    (uses : PowerSlot (Fin sa.cube.teams) (Fin sa.p.parameters) B → UseRead)
    (cells : ∀ c : Fin sa.cube.cells, CellRead {v : N.Site // cell v=c} sa.p.report.gadgets)
    (packets : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks × Vertex (sa.cube.n+1) → PacketRead)

local notation "stream" => fun (u : Fin nteams) (j : ℕ) => if h : j<(reportBits (rc.cells u)).length then tapes u ⟨j,h⟩ else false
local notation "reports" => rc.reportedWithTape stream (fun _ => 0)
local notation "order" => rc.ledgerOrder tags words label team a hosts t
local notation "ordering" => Orders.withNativeVertices tags words label team a t order
local notation "tablePosition" => fun (_ : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks) => id
local notation "rows" => physicalRow slot tags x tablePosition words label team a
local notation "cs" => teamReports tags words label team a t ordering reports
local notation "cursor" => sa.after.reportCursor
local notation "data" => pathBanks a sa.cube.header.packetBase sa.cube.singleBank
local notation "X" => gadgetLookup sa pub (Fin.val ∘ team) t.val D data

variable {reserve axes groups cap width : ℕ} (A : StartupArena)
    (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
local notation "raw" => rawAddress A reserve axes groups cap

include packets

set_option synthInstance.maxSize 4000
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

/-- On every genuine preparatory path, the selected cube IDs, cell operand count
and prepared arrays come from that return itself. The compact ordinal order
also identifies its report tape with this mathematical path's retained rows. -/
theorem receivedFinish {banks : CellBanks.Layout} (mac : TeamOpcode.Macros w 8) {s : Bank w} {m : Memory w}
    (V : SignedPrep.Visits sa.id pub mac s m) {description : ℕ}
    (seed : PreparedReportInput pub V.controls.val.2.2 (rc.cells t) cursor description)
    (tape : tapes t=(reportReturnEquiv seed mac V.controls.val.2.1).symm V.reports)
    (alloc : ReportAllocation sa.before sa.after banks layout (rc.cells t) cursor)
    (bankStart : banks.bankStart=sa.cube.cellBank) (bankCount : banks.cells=sa.cube.cells)
    (bankStride : banks.stride=sa.cube.cellStride) (frame : (pub 0).val=A.frame)
    (parsed : HeaderSeed sa p pub raw t.val V.arguments.val.2.2)
    (deck : CubePacket.WordPrepared X sa.id pub V.owned.val.2.2)
    (H : OpenSuffix.Inputs) (openPlace : OpenSuffix.Placement H sa.cube sa.before (pub 0).val (readings V.owned.val.2.2))
    (openReady : OpenSuffix.Ready H (pub 0).val (readings V.owned.val.2.2) w)
    (wpos : 0<w) (reportDim : sa.dim≤2^w) (reportWidth : (layout).countWidth≤w)
    (marks : ∀ c∈rc.cells t, ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (offsets ctl live ports : ℕ)
    (sortedLo : (pub 0).val+112≤ sa.p.sorted) (sortedHi : sa.p.sorted+sa.p.padded≤ sa.cube.header.packetBase)
    (ctlLo : (pub 0).val+112≤ctl) (ctlHi : ctl+37≤ sa.cube.header.packetBase)
    {u v k : ℕ} (place : sa.SparsePlacement (pub 0).val ctl)
    (fit : (FragmentRows.Layout.fromFrame (pub 0).val (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (pointer : readings V.reports.val.2.2 ((pub 0).val+92)=ctl)
    (controls : ∀ j : Fin 37, readings V.reports.val.2.2 (ctl+j.val)=sa.controls j.val)
    (nc : (FragmentRows.Layout.fromFrame (pub 0).val (readings V.reports.val.2.2)).host.count=sa.cube.cables)
    (nr : readings V.reports.val.2.2 ((pub 0).val+9)≤ sa.cube.maxRows) (cc : readings V.reports.val.2.2 ((pub 0).val+11)=sa.cube.cells)
    {Orig : Type} (placed : ℕ → CellPacket.Placed Orig) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
      ∃ src : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2, ScheduleClock.ProducedRoster sa
        (sa.controlRows t.val (pub 0).val offsets ctl live ports) (readings parts.1.val.2.2) placed geom extra src)
    (codes : ∀ e,sa.id e=(id e).val)
    (vertexCap : (X).frame.count≤ sa.p.report.vertices)
    (digitsFit : Tally.argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s≤ sa.p.report.cubeWidth)
    (headerSize : A.header=PositiveFields.width reserve axes groups cap nteams sa.dim width)
    (position : A.next≤ sa.cube.header.header) (endFit : sa.endAddress w u v k<2^w)
    (teamsFit : nteams<2^w) (widthFit : width≤w)
    (useBit : ∀ i,(uses i).bit=words.localUse (pathEdges slot a) (fun _ port => x port.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v=c}) g,(((cells c).observed v).filterMap Prod.snd).count g.val=
      (counters (tags v.val (pathEdges slot a v.val) (fun port => x port.val))).2 g)
    (source : UseOccurrence cs ≃ {i // routedPowerOwner tags words label team a i=t})
    (align : ∀ a', let i := (source a').val
      occurrencePair cs a'=(i.2.1.val,if (uses i).bit then 2^i.2.2.val else 0))
    (fields : ∀ c,(cells c).directory.reportedCounts=countFields ((reports c).privateWires+(reports c).supplied)
      gadgets (layout).countWidth)
    (digits : ∀ c g j,(reports c).counts g j=(cells c).bank
      ((reports c).privateWires+(reports c).supplied+g.val*(layout).countWidth+j.val))
    (bounded : ∀ c,rows t c<2^w) :
    let state := cellBank pub mac V.arguments.val.2.1 V.arguments.val.2.2
    ∃ receipt : FinishInput t rows width pub mac state V.arguments.val.2.2 p.tallyWords,
      receipt.post=sa.after ∧ receipt.raw=raw ∧
      receipt.operands=receiptOperands tags tablePosition words label team a t ordering reports sa.after cursor
        (pub 0).val (sa.cube.stop+1) ∧
      (∀ k < sa.after.start, k ≠ (pub 0).val+35 → receipt.selected k=V.arguments.val.2.2 k) ∧
      traceCost receipt.earlier ≤ selectedOperandsTicks (X).frame.count (X).frame.width := by
  intro state
  let assigned := cellsOfTape (rc.cells t) ((reportReturnEquiv seed mac V.controls.val.2.1).symm V.reports)
  have current : cs=assigned := by
    apply Eq.trans (rc.teamReports_withTape label team a tags words hosts stream (fun _ => 0) t)
    change cellsOfTape (rc.cells t) (tapes t)=_
    rw [tape]
  have allocation : ReportAllocation sa.before sa.after banks layout assigned cursor := alloc.tape _ _
  obtain ⟨selection,supplied,count⟩ := prepared_operands_on_visits sa t.val offsets ctl live ports (Fin.val ∘ team) D data
    V seed alloc deck H openPlace openReady rfl bankStart bankCount bankStride rfl wpos reportDim reportWidth marks
    sortedLo sortedHi ctlLo ctlHi place fit pointer controls nc nr cc endFit placed geom extra production
  change DiagonalTallyMaterialize.supplied _ (cellEnd assigned cursor) (cursor).descriptors (cellOperands assigned cursor) at supplied
  change (_ : Word w).val=(cellOperands assigned cursor).length at count
  rw [← current] at allocation supplied count
  exact preparedFinish sa pub control fieldWidth bodyCap slot tags x id words label team a t order uses cells packets reports A p
    mac state V.arguments.val.2.2 allocation bankStart bankCount bankStride frame parsed selection supplied count codes vertexCap
    digitsFit headerSize position endFit teamsFit widthFit wpos useBit siteID source align fields digits bounded

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedFinishFromReads
section
/-! # The measured native finish for a complete recovered operand table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.SignedTaskArena RoutingISA.Evaluator FiniteEvaluator NativeAssignments
open scoped BigOperators Classical

variable {D B w : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) (pub : Arg → Word w) (control fieldWidth bodyCap : ℕ)
set_option quotPrecheck false
set_option autoImplicit false
local notation "layout" => reportLayout sa.before sa.after (Fin.val (pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local notation "gadgets" => sa.p.report.gadgets
local notation "nteams" => sa.cube.teams
variable {cell : N.Site → Fin sa.cube.cells}
    (slot : LiveBit N cell ↪ Slot sa.cube.n sa.cube.header.d sa.cube.header.blocks (sa.cube.h*sa.cube.b))
    (tags : N.Tables (Entry (Fin sa.p.parameters) (Fin sa.p.report.gadgets))) (x : Ports bits)
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (words : PowerWords (Fin sa.cube.teams) (Fin sa.p.parameters) (Fin sa.p.report.gadgets) B N tags)
    (label : Fin sa.cube.cells → Label (sa.cube.n+1) sa.cube.header.d) (team : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (rc : ReceivedRows (fun _ : Fin sa.cube.teams => reportLayout sa.before sa.after (Fin.val (pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (hosts : ∀ j : (u : Fin sa.cube.teams) × Fin (rc.cells u).length, pathCellOwner label team a (rc.order j)=j.1)
    (t : Fin sa.cube.teams) (tapes : ∀ u : Fin sa.cube.teams, ReportTape (rc.cells u))
    (packets : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks × Vertex (sa.cube.n+1) → PacketRead)

local notation "stream" => fun (u : Fin nteams) (j : ℕ) => if h : j<(reportBits (rc.cells u)).length then tapes u ⟨j,h⟩ else false
local notation "reports" => rc.reportedWithTape stream (fun _ => 0)
local notation "order" => rc.ledgerOrder tags words label team a hosts t
local notation "ordering" => Orders.withNativeVertices tags words label team a t order
local notation "tablePosition" => fun (_ : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks) => id
local notation "rows" => physicalRow slot tags x tablePosition words label team a
local notation "cs" => teamReports tags words label team a t ordering reports
local notation "cursor" => sa.after.reportCursor
local notation "data" => pathBanks a sa.cube.header.packetBase sa.cube.singleBank
local notation "X" => gadgetLookup sa pub (Fin.val ∘ team) t.val D data

variable {reserve axes groups cap width : ℕ} (A : StartupArena)
    (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
local notation "raw" => rawAddress A reserve axes groups cap

include packets

set_option synthInstance.maxSize 4000
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

/-- Interpret the selected team's recovered original operand readers in the
actual signed program. The resulting receipt contains the protected memory,
the individual operand lookup events and their true transition bound. -/
theorem receivedFinishFromReads {banks : CellBanks.Layout} (mac : TeamOpcode.Macros w 8) {s : Bank w} {m : Memory w}
    (V : SignedPrep.Visits sa.id pub mac s m) {description : ℕ}
    (seed : PreparedReportInput pub V.controls.val.2.2 (rc.cells t) cursor description)
    (tape : tapes t=(reportReturnEquiv seed mac V.controls.val.2.1).symm V.reports)
    (alloc : ReportAllocation sa.before sa.after banks layout (rc.cells t) cursor)
    (bankStart : banks.bankStart=sa.cube.cellBank) (bankCount : banks.cells=sa.cube.cells)
    (bankStride : banks.stride=sa.cube.cellStride) (frame : (pub 0).val=A.frame)
    (parsed : HeaderSeed sa p pub raw t.val V.arguments.val.2.2)
    (deck : CubePacket.WordPrepared X sa.id pub V.owned.val.2.2)
    (H : OpenSuffix.Inputs) (openPlace : OpenSuffix.Placement H sa.cube sa.before (pub 0).val (readings V.owned.val.2.2))
    (openReady : OpenSuffix.Ready H (pub 0).val (readings V.owned.val.2.2) w)
    (wpos : 0<w) (reportDim : sa.dim≤2^w) (reportWidth : (layout).countWidth≤w)
    (marks : ∀ c∈rc.cells t, ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (offsets ctl live ports : ℕ)
    (sortedLo : (pub 0).val+112≤ sa.p.sorted) (sortedHi : sa.p.sorted+sa.p.padded≤ sa.cube.header.packetBase)
    (ctlLo : (pub 0).val+112≤ctl) (ctlHi : ctl+37≤ sa.cube.header.packetBase)
    {u v k : ℕ} (place : sa.SparsePlacement (pub 0).val ctl)
    (fit : (FragmentRows.Layout.fromFrame (pub 0).val (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (pointer : readings V.reports.val.2.2 ((pub 0).val+92)=ctl)
    (controls : ∀ j : Fin 37, readings V.reports.val.2.2 (ctl+j.val)=sa.controls j.val)
    (nc : (FragmentRows.Layout.fromFrame (pub 0).val (readings V.reports.val.2.2)).host.count=sa.cube.cables)
    (nr : readings V.reports.val.2.2 ((pub 0).val+9)≤ sa.cube.maxRows) (cc : readings V.reports.val.2.2 ((pub 0).val+11)=sa.cube.cells)
    {Orig : Type} (placed : ℕ → CellPacket.Placed Orig) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
      ∃ src : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2, ScheduleClock.ProducedRoster sa
        (sa.controlRows t.val (pub 0).val offsets ctl live ports) (readings parts.1.val.2.2) placed geom extra src)
    (codes : ∀ e,sa.id e=(id e).val)
    (vertexCap : (X).frame.count≤ sa.p.report.vertices)
    (digitsFit : Tally.argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s≤ sa.p.report.cubeWidth)
    (headerSize : A.header=PositiveFields.width reserve axes groups cap nteams sa.dim width)
    (position : A.next≤ sa.cube.header.header) (endFit : sa.endAddress w u v k<2^w)
    (teamsFit : nteams<2^w) (widthFit : width≤w)
    (reads : ReportReaders slot tags x words label team a t ordering reports)
    (bounded : ∀ c,rows t c<2^w) :
    let state := cellBank pub mac V.arguments.val.2.1 V.arguments.val.2.2
    ∃ receipt : FinishInput t rows width pub mac state V.arguments.val.2.2 p.tallyWords,
      receipt.post=sa.after ∧ receipt.raw=raw ∧
      receipt.operands=receiptOperands tags tablePosition words label team a t ordering reports sa.after cursor
        (pub 0).val (sa.cube.stop+1) ∧
      (∀ k < sa.after.start, k ≠ (pub 0).val+35 → receipt.selected k=V.arguments.val.2.2 k) ∧
      traceCost receipt.earlier ≤ selectedOperandsTicks (X).frame.count (X).frame.width :=
  receivedFinish sa pub control fieldWidth bodyCap slot tags x id words label team a rc hosts t tapes reads.use
    reads.cells packets A p mac V seed tape alloc bankStart bankCount bankStride frame parsed deck H openPlace openReady
    wpos reportDim reportWidth marks offsets ctl live ports sortedLo sortedHi ctlLo ctlHi place fit pointer controls
    nc nr cc placed geom extra production codes vertexCap digitsFit headerSize position endFit teamsFit widthFit
    reads.useBit reads.siteID reads.source reads.align reads.fields reads.digits bounded

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPrefixFinishRun
section
/-! # The checked finish of an actual returning positive prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.SignedTaskArena RoutingISA.Evaluator FiniteEvaluator NativeAssignments
open scoped BigOperators Classical

open CompactMachine CellMacro.Generator

section Prefix
variable {n d b h K s w : ℕ} {id : TableEntry d b h K s → ℕ} {gen : Fragment IO}
  (S : PositiveTeam id gen n w) (pr : S.Prefix)

/-- Split the real preparation return of this prefix into its seven native visits. -/
noncomputable abbrev prefixVisits :=
  (SignedPrep.visitsEquiv id S.pub (install gen n S.routines) (S.pins pr.1).val.2.1 (S.pins pr.1).val.2.2).symm
    pr.2

/-- The argument materialization returns on precisely the register bank and RAM
recorded by the original positive preparation. -/
theorem prefixVisits_state : (prefixVisits S pr).arguments.val.2 = pr.2.val.2 := by
  let split := SignedPrep.visitsEquiv id S.pub (install gen n S.routines) (S.pins pr.1).val.2.1 (S.pins pr.1).val.2.2
  exact (SignedPrep.visitsEquiv_outState id S.pub _ (prefixVisits S pr)).symm.trans
    (congrArg (fun p => p.val.2) (split.apply_symm_apply pr.2))

end Prefix

variable {D B w : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) {gen : Fragment IO} {n : ℕ} (S : PositiveTeam sa.id gen n w) (pr : S.Prefix) (control fieldWidth bodyCap : ℕ)
set_option quotPrecheck false
set_option autoImplicit false
local notation "pub" => S.pub
local notation "mac" => install gen n S.routines
local notation "visited" => prefixVisits S pr
local notation "reportL" => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local notation "gadgets" => sa.p.report.gadgets
local notation "nteams" => sa.cube.teams
variable {cell : N.Site → Fin sa.cube.cells}
    (slot : LiveBit N cell ↪ Slot sa.cube.n sa.cube.header.d sa.cube.header.blocks (sa.cube.h*sa.cube.b))
    (tags : N.Tables (Entry (Fin sa.p.parameters) (Fin sa.p.report.gadgets))) (x : Ports bits)
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (words : PowerWords (Fin sa.cube.teams) (Fin sa.p.parameters) (Fin sa.p.report.gadgets) B N tags)
    (label : Fin sa.cube.cells → Label (sa.cube.n+1) sa.cube.header.d) (team : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (rc : ReceivedRows (fun _ : Fin sa.cube.teams => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (hosts : ∀ j : (u : Fin sa.cube.teams) × Fin (rc.cells u).length, pathCellOwner label team a (rc.order j)=j.1)
    (t : Fin sa.cube.teams) (tapes : ∀ u : Fin sa.cube.teams, ReportTape (rc.cells u))

local notation "stream" => fun (u : Fin nteams) (j : ℕ) => if h : j<(reportBits (rc.cells u)).length then tapes u ⟨j,h⟩ else false
local notation "reports" => rc.reportedWithTape stream (fun _ => 0)
local notation "order" => rc.ledgerOrder tags words label team a hosts t
local notation "ordering" => Orders.withNativeVertices tags words label team a t order
local notation "tablePosition" => fun (_ : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks) => id
local notation "rows" => physicalRow slot tags x tablePosition words label team a
local notation "cs" => teamReports tags words label team a t ordering reports
local notation "cursor" => sa.after.reportCursor
local notation "data" => pathBanks a sa.cube.header.packetBase sa.cube.singleBank
local notation "X" => gadgetLookup sa pub (Fin.val ∘ team) t.val D data

variable {reserve axes groups cap width : ℕ} (A : StartupArena)
    (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
local notation "raw" => rawAddress A reserve axes groups cap


set_option synthInstance.maxSize 4000
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

/-- The observed report, sparse argument and allocation facts at one *existing*
positive prefix. The visit is reconstructed from that prefix, so its final
memory cannot be chosen independently of the later receipt. -/
structure PrefixFinishRun where
  /-- The installed layout of the receiving cell banks. -/
  banks : CellBanks.Layout
  /-- Length of the source description in the report scanner. -/
  description : ℕ
  seed : PreparedReportInput pub (visited).controls.val.2.2 (rc.cells t) cursor description
  chosenTape : tapes t=(reportReturnEquiv seed mac (visited).controls.val.2.1).symm (visited).reports
  alloc : ReportAllocation sa.before sa.after banks reportL (rc.cells t) cursor
  bankStart : banks.bankStart=sa.cube.cellBank
  bankCount : banks.cells=sa.cube.cells
  bankStride : banks.stride=sa.cube.cellStride
  frame : (pub 0).val=A.frame
  parsed : HeaderSeed sa p pub raw t.val (visited).arguments.val.2.2
  deck : CubePacket.WordPrepared X sa.id pub (visited).owned.val.2.2
  /-- The directed row assignments and field pointers passed to the open suffix. -/
  inputs : OpenSuffix.Inputs
  openPlace : OpenSuffix.Placement inputs sa.cube sa.before (pub 0).val (readings (visited).owned.val.2.2)
  openReady : OpenSuffix.Ready inputs (pub 0).val (readings (visited).owned.val.2.2) w
  wordPos : 0<w
  reportDim : sa.dim≤2^w
  reportWidth : (reportL).countWidth≤w
  marks : ∀ c∈rc.cells t, ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w
  /-- Base of the source endpoint-offset table. -/
  offsets : ℕ
  /-- First address of the array of 37 signed controls. -/
  ctl : ℕ
  /-- Address of the first live-pair entry. -/
  live : ℕ
  /-- Number of public port entries. -/
  ports : ℕ
  sortedLo : (pub 0).val+112≤ sa.p.sorted
  sortedHi : sa.p.sorted+sa.p.padded≤ sa.cube.header.packetBase
  ctlLo : (pub 0).val+112≤ ctl
  ctlHi : ctl+37≤ sa.cube.header.packetBase
  /-- Number of private geometry sorting inputs reserved by the arena. -/
  sortInputs : ℕ
  /-- Gate budget used by the geometry sorter in the arena extent. -/
  sortGates : ℕ
  /-- Gate budget of the selected finite-field reader. -/
  readerGates : ℕ
  place : sa.SparsePlacement (pub 0).val ctl
  fit : (FragmentRows.Layout.fromFrame (pub 0).val (readings (visited).reports.val.2.2)).Fits w (readings (visited).reports.val.2.2)
  pointer : readings (visited).reports.val.2.2 ((pub 0).val+92)=ctl
  controls : ∀ j : Fin 37, readings (visited).reports.val.2.2 (ctl+j.val)=sa.controls j.val
  cables : (FragmentRows.Layout.fromFrame (pub 0).val (readings (visited).reports.val.2.2)).host.count=sa.cube.cables
  rowsFit : readings (visited).reports.val.2.2 ((pub 0).val+9)≤ sa.cube.maxRows
  cells : readings (visited).reports.val.2.2 ((pub 0).val+11)=sa.cube.cells
  /-- The physical type of original sites referenced by sparse cells. -/
  Orig : Type
  /-- The placed original-site lists indexed by their physical cells. -/
  placed : ℕ → CellPacket.Placed Orig
  /-- The geometry words seen by the sparse launcher. -/
  geom : ℕ → ℕ
  /-- Supplemental records issued for each physical cell. -/
  extra : ℕ → List CellSparse.Record
  production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac (visited).reports.val.2.1 (visited).reports.val.2.2).symm (visited).arguments
    ∃ src : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2, ScheduleClock.ProducedRoster sa
      (sa.controlRows t.val (pub 0).val offsets ctl live ports) (readings parts.1.val.2.2) placed geom extra src
  codes : ∀ e,sa.id e=(id e).val
  vertexCap : (X).frame.count≤ sa.p.report.vertices
  digitsFit : Tally.argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s≤ sa.p.report.cubeWidth
  headerSize : A.header=PositiveFields.width reserve axes groups cap nteams sa.dim width
  position : A.next≤ sa.cube.header.header
  endFit : sa.endAddress w sortInputs sortGates readerGates<2^w
  teamsFit : nteams<2^w
  widthFit : width≤w

set_option maxHeartbeats 185000 in
/-- The private calls, selected packet-ID scan, and unary tally reads finish
on the *same* raw path returned by this positive preparation. Low reader
addresses are preserved except for the actual selected-operand count. The cost
is that of the selected-ID scan on this path's true directory. -/
theorem PrefixFinishRun.targetReceipt
    (run : PrefixFinishRun sa S pr control fieldWidth bodyCap id team a rc t tapes A p)
    (reads : ReportReaders slot tags x words label team a t ordering reports)
    (sourceRows : Fin sa.cube.teams → Fin sa.dim → ℕ) (numbered : rows = sourceRows)
    (bounded : ∀ c,sourceRows t c < 2^w) :
    ∃ receipt : FinishInput t sourceRows width pub mac
        (cellBank pub mac pr.2.val.2.1 pr.2.val.2.2) pr.2.val.2.2 p.tallyWords,
      receipt.post=sa.after ∧ receipt.raw=raw ∧
      receipt.operands=receiptOperands tags tablePosition words label team a t ordering reports sa.after cursor
        (pub 0).val (sa.cube.stop+1) ∧
      (∀ k < sa.after.start, k ≠ (pub 0).val+35 → receipt.selected k=pr.2.val.2.2 k) ∧
      traceCost receipt.earlier ≤ selectedOperandsTicks (X).frame.count (X).frame.width ∧
      (pub 0).val=A.frame ∧ A.next ≤ sa.cube.header.header := by
  subst sourceRows
  let packets (v : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks × Vertex (sa.cube.n+1)) :
      PacketRead :=
    let u := pathOwner label team a (.inr v)
    let i := (nativeVertexOrder label team a u).symm ⟨v,rfl⟩
    ⟨sa.after.ids+i.val,sa.cube.stop,(pub 0).val+82,sa.cube.stop+1⟩
  let result (st : Bank w × Memory w) := ∃ receipt : FinishInput t rows width pub mac
      (cellBank pub mac st.1 st.2) st.2 p.tallyWords,
    receipt.post=sa.after ∧ receipt.raw=raw ∧
    receipt.operands=receiptOperands tags tablePosition words label team a t ordering reports sa.after cursor
      (pub 0).val (sa.cube.stop+1) ∧
    (∀ k < sa.after.start, k ≠ (pub 0).val+35 → receipt.selected k=st.2 k) ∧
    traceCost receipt.earlier ≤ selectedOperandsTicks (X).frame.count (X).frame.width ∧
    (pub 0).val=A.frame ∧ A.next ≤ sa.cube.header.header
  apply (congrArg result (prefixVisits_state S pr)).mp
  obtain ⟨receipt,post,rawEq,operands,kept,clock⟩ :=
    receivedFinishFromReads sa pub control fieldWidth bodyCap slot tags x id words label team a rc hosts
      t tapes packets A p mac visited run.seed run.chosenTape run.alloc run.bankStart run.bankCount
      run.bankStride run.frame run.parsed run.deck run.inputs run.openPlace run.openReady run.wordPos
      run.reportDim run.reportWidth run.marks run.offsets run.ctl run.live run.ports run.sortedLo
      run.sortedHi run.ctlLo run.ctlHi run.place run.fit run.pointer run.controls run.cables run.rowsFit
      run.cells run.placed run.geom run.extra run.production run.codes run.vertexCap run.digitsFit
      run.headerSize run.position run.endFit run.teamsFit run.widthFit reads bounded
  exact ⟨receipt,post,rawEq,operands,kept,clock,run.frame,run.position⟩

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReceivedCellScalarRead
section
/-! # The returned scalar ledger at the selected native team and cell ordinal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries CellSparse
open DiagonalTallyCellReports
open scoped Classical

variable {D ns ne np C T : ℕ} {P J Param Gadget Team : Type} [Fintype P]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (shape : ∀ j,(state (host j)).birth.work=mult j*(slabs j).stride)
    {n d blocks b h K s : ℕ} (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (owner : Fin ns → ℕ) (ho : ∀ v, owner (siteID v)=(cell v).val)
    (birthLocal : ∀ v, (state v).birth.Local) (schema : ∀ v, (state v).program.Schema)
    (relative : ∀ v, (state v).program.RelativeBoxes)
    (bottom : Fin C → List Bundle) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (u : Fin T) (i : Fin (R.cells u).length)
    (param : Param ≃ Fin (layout u).parameters) (scalar : Gadget ≃ Fin (layout u).gadgets)
    (ok : ∀ z,TagModels N edgeID portID state (tags z) (scalar.toEmbedding.trans Fin.valEmbedding)
      (carryPred host (birthPredicate slabs mult z)))
local notation3 (prettyPrint := false) "src" => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw u i
local notation3 (prettyPrint := false) "atCell" => R.order ⟨u,i⟩
local notation3 (prettyPrint := false) "z₀" => extractBottom N cell siteID (placedSize N state) owners slabs mult
  (fun _ j => retainedLocation N state host slabs mult shape j) q raw
local notation3 (prettyPrint := false) "path" => rawPath N cell edgeID state owners q raw

include ho birthLocal schema relative ok in
/-- The private source prefix and count directory are those of the visited cell
in the actual report table. Canonical counted reports thus yield a scalar readout
for its decoded full path, with the same native report offsets. -/
theorem ReceivedRows.returned_scalar_operands {w order : ℕ} (pass : (src).Passing w order)
    (report : ReportCell (layout u)) (canonical : report.bits=(src).spelling) (refs : Fin (layout u).gadgets → ℕ)
    (size : report.privateWires+report.supplied=(src).privateWires+(src).boundary.length) :
    ∃ read : NativeLedger.CellRead {v : N.Site // cell v=atCell} (layout u).gadgets,
      read.directory=(src).initial ∧ read.bank=lookup ((src).pre++report.bits) ∧
      read.directory.reportedCounts=countFields (report.privateWires+report.supplied) (layout u).gadgets (layout u).countWidth ∧
      (∀ g k, report.counts g k=read.bank (report.privateWires+report.supplied+g.val*(layout u).countWidth+k.val)) ∧
      ∀ v g, ((read.observed v).filterMap Prod.snd).count g.val =
        (counters (numberTables param scalar (tags z₀) v.val (pathEdges slot path v.val) (fun a => ports a.val))).2 g := by
  have orig := R.assignedAt_directory N cell siteID edgeID portID state owners slot ports owner bottom q raw u i
  apply returned_scalar_read N cell siteID edgeID portID state host slabs mult shape owners slot ports tags q atCell raw
    owner ho birthLocal schema relative (layout u) src pass report canonical refs param scalar ok _ _ size
  · rw [orig]
    rfl
  · exact R.assignedAt_pre N cell siteID edgeID portID state owners slot ports owner bottom q raw u i

local notation3 (prettyPrint := false) "original" => (R.cells u).get i

/-- An individual returned private call on its actual assigned tape certifies
its own canonical spelling. This includes all zero count words and read bits. -/
theorem ReceivedRows.scalar_return_spelling {w order : ℕ} (pass : (src).Passing w order)
    (tape : ℕ → Bool) (start : ℕ) (ret : List Bool × Bool)
    (returns : (src).Returns w order ((original).withTape tape start) ret) :
    ((original).withTape tape start).bits=(src).spelling := by
  obtain ⟨_,classify⟩ := (src).native w order pass
  exact ((classify tape start ret).mp returns).1

include ho birthLocal schema relative ok in
/-- Read every scalar and all of its actual relative digit pointers on a genuine
return of the original runtime checker. The accepted tape supplies the report words. -/
theorem ReceivedRows.scalar_operands_of_return {w order : ℕ} (pass : (src).Passing w order)
    (tape : ℕ → Bool) (start : ℕ) (ret : List Bool × Bool)
    (returns : (src).Returns w order ((original).withTape tape start) ret)
    (refs : Fin (layout u).gadgets → ℕ)
    (extent : (original).privateWires+(original).supplied=(src).privateWires+(src).boundary.length) :
    let report := (original).withTape tape start
    ∃ read : NativeLedger.CellRead {v : N.Site // cell v=atCell} (layout u).gadgets,
      read.directory=(src).initial ∧ read.bank=lookup ((src).pre++report.bits) ∧
      read.directory.reportedCounts=countFields (report.privateWires+report.supplied) (layout u).gadgets (layout u).countWidth ∧
      (∀ g k, report.counts g k=read.bank (report.privateWires+report.supplied+g.val*(layout u).countWidth+k.val)) ∧
      ∀ v g, ((read.observed v).filterMap Prod.snd).count g.val=
        (counters (numberTables param scalar (tags z₀) v.val (pathEdges slot path v.val) (fun a => ports a.val))).2 g := by
  intro report
  exact R.returned_scalar_operands N cell siteID edgeID portID state host slabs mult shape owners slot ports tags owner
    ho birthLocal schema relative bottom q raw u i param scalar ok pass report
    (R.scalar_return_spelling N cell siteID edgeID portID state owners slot ports owner bottom q raw u i
      pass tape start ret returns) refs extent

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedFragmentDescriptorOrder
section
/-! # Cross-cell descriptor order on the actual fragment return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM FragmentRows SignedTaskArena DiagonalTallyAllocation DiagonalTallyCellReports CellPacketGeometry

variable {w description frame ctl offsets db : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout}
    {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {q : ReportCursor}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}

/-- The report traversal and the stable fragment passes preserve both endpoints
of the descriptor interval of every real cell. Their disjoint order, including
empty neighboring cells, follows from the actual frozen inverse permutation. -/
theorem signed_fragment_descriptor_order (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q description) (reported : Returns prepareCellReports pub mac s m)
    {fit : f.Fits w (readings reported.val.2.2)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f reported.val.2.2 fit cells) (place : a.SparsePlacement frame ctl)
    (geo : SparseGeometry a f offsets ctl) (base : ℕ → ℕ)
    (kept : ∀ z, ctl+37≤z → z<a.cube.header.header → readings m z=base z)
    (physical : banks.bankStart=a.cube.cellBank) (fp : rl.frame=frame) (l : CellControlRows.Layout)
    (count : l.cells=a.cube.cells) (padded : l.padded=2^db) (lo : ctl+37≤l.sorted)
    (hi : l.sorted+2*l.padded≤a.cube.header.header) (markers : l.stops+(a.cube.cells+1)≤2^db)
    (ordered : DescriptorRanks (a.cube.cells+1) l.stops db l.sorted base) :
    ∀ c c' : Fin l.cells, c<c' →
      readings e.output (l.sorted+l.padded+(l.stops+c.val)) < readings e.output (l.sorted+l.padded+c'.val) := by
  have agree (i : Fin (2^db)) : readings e.output (l.sorted+(2^db+i.val))=base (l.sorted+(2^db+i.val)) := by
    apply signed_geometry_on_fragment alloc seed reported e place geo base kept physical fp
    · omega
    · have := i.isLt
      omega
  have recovered := ordered.readback markers agree
  intro c c' less
  let b : Fin (a.cube.cells+1) := ⟨c.val,by have := c.isLt; omega⟩
  let b' : Fin (a.cube.cells+1) := ⟨c'.val,by have := c'.isLt; omega⟩
  have separate := recovered.separate b b' (show b<b' from less)
  simpa only [padded,Nat.add_assoc,b,b'] using separate

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateSignedBootReadback
section
/-! # The signed lookup and actual copied subtotal at the declared candidate writer -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace RoutingISA.SignedTaskArena
open VPVNP.BurstRAM TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader Packing
open PackedHistoryCircuit RoutingISA.LocalRow

/-- The published boot fields and copied header suffice for the subtotal reader at
this memory. They need no copy of unrelated bootstrap registers. -/
theorem headerSeed_ofPublishedPins {w reserve axes groups cap width : ℕ} (l : Layout)
    (p : PositiveFields reserve axes groups cap l.cube.teams l.dim width) (pub : Arg → Word w)
    (raw team : ℕ) (old : Fin 81 → Word w) (D : Directory.Layout)
    (origin edges cells fresh profile gates outputs geomWidth off ell : ℕ) {f : BroadcastFrame} {mem : Memory w}
    (rawAt : raw=f.dst+1+reserve+Cube.DeclarationBits.length axes groups cap)
    (boot : BootPins pub f (signedProfileExtension l old D origin edges cells raw team width fresh profile gates
      outputs geomWidth off ell) p.bits mem)
    (dimFit : l.dim<2^w) (localFit : l.after.localBase<2^w) (rawFit : raw<2^w)
    (teamsFit : l.cube.teams<2^w) (member : team<l.cube.teams) (widthFit : width ≤ w) (wpos : 0<w) :
    HeaderSeed l p pub raw team mem := by
  let previous := fun k => (l.cube.extension old ⟨min (k-31) 80,by omega⟩).val
  have atField (i : Fin 81) (h : i.val+31 ∈ [33,34,35,36,38,39,40,44,45,46,71,80,89,90,95])
      (fit : l.reportFields raw team width previous (31+i.val)<2^w) :
      (mem ((pub 0).val+(31+i.val))).val=l.reportFields raw team width previous (31+i.val) := by
    rw [←Nat.add_assoc,boot.extension]
    exact signedProfileExtension_report l old D origin edges cells raw team width fresh profile gates outputs geomWidth off ell i h fit
  have machine : (mem ((pub 0).val+101)).val=w := by
    change (mem ((pub 0).val+31+(70 : Fin 81).val)).val=w
    rw [boot.extension,signedProfileExtension_geometry]
    exact Nat.mod_eq_of_lt Nat.lt_two_pow_self
  have addr : l.after.descriptors < 2^w := by
    apply lt_of_le_of_lt _ localFit
    unfold DiagonalTallyAllocation.AfterTasks.localBase DiagonalTallyAllocation.AfterTasks.fresh
    omega
  refine ⟨⟨⟨atField 2 (by decide) dimFit,atField 3 (by decide) localFit⟩,
    ⟨atField 5 (by decide) rawFit,atField 7 (by decide) teamsFit,atField 8 (by decide) (member.trans teamsFit),
      atField 9 (by decide) (widthFit.trans_lt Nat.lt_two_pow_self)⟩,⟨atField 13 (by decide) addr,machine⟩⟩,?_,?_⟩
  · exact atField 64 (by decide) ((Nat.le_add_right l.p.parameters l.p.report.gadgets).trans_lt dimFit)
  · exact rawAt ▸ (p.copied wpos boot.copy).2.2

end RoutingISA.SignedTaskArena

namespace RoutingISA.Evaluator.SignedPrep
open VPVNP.BurstRAM TeamContraction JointHeader ProcessorSlots Packing BorderVNP.Cube Physical LocalRow
open PackedHistoryCircuit Crossing SignedTaskArena DiagonalTallyPacketEmit Transmission

variable {w R X : ℕ} (sa : SignedTaskArena.Layout) {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {word : Broadcast sa.cube.n sa.cube.header.d sa.cube.header.cap} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration sa.cube.n sa.cube.header.d} {group : Fin sa.cube.header.d → Fin (R+1)}
    {frame base : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {I : Type*} [Fintype I] {host : I → Fin sa.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {d : ℕ} {P A : Type*} {bits : P → ℕ} {N : Network d P bits} {cell : N.Site → Fin sa.cube.cells}
    {recv : A → Fin sa.cube.cells} {amount : A → ℕ}


local notation3 (prettyPrint := false) "Site₀" => CandidateSite (X:=X) sa.cube D pp lp word owner decl group
  frame base pins fields f guess pub mac reg mem host key sizes N cell recv amount

set_option maxHeartbeats 900000
set_option maxRecDepth 6500

/-- Every count uses the descriptor, ID destination and fixed lookup dimensions
of this candidate site's own signed packet and returned writer. -/
theorem CandidateSite.sharedLookup (site : Site₀) (previous : Fin 81 → Word w)
    (origin raw team subtotal visits : ℕ)
    (installed : site.old=routingExtension (sa.extension raw team subtotal previous) D origin sa.cube.cables sa.cube.cells)
    (room : sa.after.packed ≤ 2^w) :
    LookupPointers (sa.lookupFrame visits) sa.after.ids (pub 0).val (readings site.receipt.history.sharedInput) := by
  have loaded := site.input.boot
  rw [←site.actual,installed] at loaded
  exact site.receipt.done.signed_lookup sa site.receipt.history previous origin sa.cube.cables sa.cube.cells
    raw team subtotal site.fresh site.profile.length site.gates site.outputs site.width site.off site.ell visits
    loaded room site.input.frameSpace

/-- The selected candidate's real published claims survive the signed scheduler
and its data writer, on the same shared RAM used by the native lookup. -/
theorem CandidateSite.sharedHeaderSeed (site : Site₀) (A₀ : StartupArena)
    {res side blocks cap width : ℕ} (p : PositiveFields res side blocks cap sa.cube.teams sa.dim width)
    (previous : Fin 81 → Word w) (origin team : ℕ)
    (installed : site.old=routingExtension (sa.extension (rawAddress A₀ res side blocks cap) team width previous)
      D origin sa.cube.cables sa.cube.cells)
    (header : padded (spelling (site.profile++DeclarationBits.spelling word) site.claims) site.pad=p.bits)
    (head : (pub 0).val=A₀.frame) (dest : f.dst=A₀.broadcastBase)
    (size : A₀.header=PositiveFields.width res side blocks cap sa.cube.teams sa.dim width)
    (secondary : A₀.next ≤ sa.cube.header.header) {query guesses gates : ℕ}
    (endFit : sa.endAddress w query guesses gates<2^w)
    (teamsFit : sa.cube.teams<2^w) (member : team<sa.cube.teams) (widthFit : width≤w) (wordPos : 0<w) :
    HeaderSeed sa p pub (rawAddress A₀ res side blocks cap) team site.receipt.history.sharedInput := by
  have loaded := site.input.boot
  rw [←site.actual,installed,header] at loaded
  obtain ⟨_,_,_,_,dimFit,localFit,rawFit⟩ := finishSeedRoom sa A₀ size secondary endFit
  have seed := headerSeed_ofPublishedPins sa p pub (rawAddress A₀ res side blocks cap) team previous D
    origin sa.cube.cables sa.cube.cells site.fresh site.profile.length site.gates site.outputs site.width
    site.off site.ell (by rw [dest]; rfl) loaded dimFit localFit rawFit teamsFit member widthFit wordPos
  exact HeaderSeed.sharedInput sa A₀ p team head size site.receipt.history site.receipt.done seed secondary

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedIssuedReportBodies
section
/-! # The receiving team's genuine original boxes on its signed sparse report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyCellReports CellSparse.Packet.Source
open RoutingISA.TypedTaskBuilder RoutingISA.SignedTaskArena FiniteEvaluator CellPacketGeometry.SiteWords

/-- Convert the signed report's actual received bundle array and the original
geometry's owner map to the opaque-byte premise at all reached global cell
addresses. The sample value of the report does not affect this implication. -/
theorem ReceivedRows.reported_originals {w description T J ctl : ℕ} (a : SignedTaskArena.Layout)
    {layouts : Fin T → ReportLayout} (R : ReceivedRows layouts a.cube.cells) (u : Fin T)
    (scan : CellControlRows.Layout) (raw : ℕ → ℕ) (count : scan.cells=a.cube.cells)
    (size : scan.before raw scan.cells=(R.cells u).length)
    (ordinal : ∀ i : Fin (R.cells u).length, ((R.cells u).get i).number=globalCell scan.toLayout raw i.val)
    (home : Fin J → Fin a.cube.cells) (source : Fin J → ReportBundle)
    (roster : ∀ i : Fin (R.cells u).length,
      ((R.cells u).get i).bundles=(Packing.BundleDirectory.sourceRows home (R.order ⟨u,i⟩).val).map source)
    {Tag : Type} (G : Directory Tag (Fin J) (a.cube.cells+1))
    (originals : ∀ c : Fin a.cube.cells, ∀ j, Sum.inr j∈G.cellBoxes c.castSucc → home j=c)
    {pub : Arg → Word w} {entry : Memory w} {mac : TeamOpcode.Macros w 8} {regs : RoutingISA.Bank w}
    (H : OpenSuffix.Inputs) (ready : OpenSuffix.Ready H (pub 0).val (readings entry) w)
    (placed : OpenSuffix.Placement H a.cube a.before (pub 0).val (readings entry))
    (first : (pub 0).val+112≤a.cube.header.header) (opened : Returns OpenSuffix.code pub mac regs entry)
    {axis : Fin (a.cube.n+1)} {q : ReportCursor}
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter (pub 0).val ctl axis) (layouts u) (R.cells u) q)
    (seed : PreparedReportInput pub opened.val.2.2 (R.cells u) q description)
    (run : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (intervals : SiteIntervals (R.cells u) description a.cube.cellStride)
    (hostImage : ∀ j, (∃ c∈R.cells u,c.number=(home j).val) →
      (source j).delivered (layouts u) description (OpenSuffix.hostImage (pub 0).val (readings entry)) ∧
        (source j).SiteRoom (layouts u) w description) :
    ∀ c : Fin a.cube.cells, scan.owner raw c.val=scan.team → ∀ j, Sum.inr j∈G.cellBoxes c.castSucc →
      Delivered (description:=description) (readings run.val.2.2) (source j).header.siteSlot (layouts u).fieldWidth (source j).factors := by
  intro c mine j selected
  have below : c.val<scan.cells := by rw [count]; exact c.isLt
  let i : Fin (R.cells u).length := ⟨scan.before raw c.val,(scan.toLayout.before_strict raw below mine).trans_eq size⟩
  have localCell : R.order ⟨u,i⟩=c := by
    apply Fin.ext
    exact (R.number u i).symm.trans ((ordinal i).trans (global_at scan.toLayout raw below mine))
  have owner := originals c j selected
  have present : source j∈((R.cells u).get i).bundles := by
    rw [roster i,localCell]
    exact List.mem_map.mpr ⟨j,Packing.BundleDirectory.mem_sourceRows.mpr (congrArg Fin.val owner),rfl⟩
  obtain ⟨word,room⟩ := hostImage j ⟨(R.cells u).get i,List.get_mem ..,
    (R.number u i).trans ((congrArg Fin.val localCell).trans (congrArg Fin.val owner).symm)⟩
  exact a.host_to_report_body H ready placed first opened alloc seed run intervals i (source j) present word room

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenSuppliedRoom
section
/-! # The real sewn port bank and all original opaque rows fit the selected cell stride -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Branch Crossing Cover Shortening Shortening.Adaptive Packing PhysicalEpochs Packing.DeckGrid
open Diagonal Diagonal.CellEntries Diagonal.ExternalSew GridHosts TeamContraction TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP BorderVNP.Epoch BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r k pins link a regs w ec width s copies T d header Q : ℕ} (plan : SeedPlan S (k+1) r d T copies header Q)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => tileCount (Fintype.card (Cube D)) d
local notation "G₀" => tapeTemplate p fit pins
variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
    {σ : Type} [Fintype σ] (x : σ → Bool)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies=R+1)
local notation "M" => plan.compiled.machine
local notation "leaf" => plan.frozenLeaf G₀ order position W code siteID edgeID portID table x

local notation3 (prettyPrint := false) "geom" => (plan.execute G₀ order position σ).choose.eval x

variable {c : ℕ} (loads : plan.SewnCellLoads count link)
    (q : (packHistory (plan.frozenLeaf (tapeTemplate p fit pins) order position W code siteID edgeID portID table x)
      plan.compiled.machine.epoch T).Index)
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin c)
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins:=pins) p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "state" => ((packHistory leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((state).route.origin v))

include loads in
/-- The supplied bank is bounded by the expanded records of this very frozen leaf, including
all physical ports at its reached, numbered cell. -/
theorem frozen_signed_supplied_width (v : Fin c) :
    Packing.CellAddresses.suppliedSize net cell v ≤ TeamScales.width (k+1) (1/5) := by
  let tile (z : (net).Site) := reduceMove (depth S (d+1) T) ((state).route.origin z)
  have test : (fun z : (net).Site => cell z=v) = (fun z => tile z=number.symm v) :=
    funext fun _ => propext number.eq_symm_apply.symm
  have measured := (loads G₀ order position W code siteID edgeID portID table geom (leaf).property q (number.symm v)).2
  have supplied (prior payload : (net).Site → ℕ) :
      Packing.CellAddresses.suppliedSize net cell v ≤ localRecords net true prior payload (fun z => tile z=number.symm v) := by
    rw [←test]
    exact (Nat.le_add_left ..).trans (Packing.CellAddresses.wireCapacity_le net cell v prior payload)
  exact (supplied _ _).trans measured

include loads in
/-- Both size premises of private publication for the actual receiving cell. The full
scanner visits every original row. The cell writer retains just its own placed rows. -/
theorem frozen_signed_placement_extents {J bytes gap extent : ℕ} (original : Fin J → (net).Site)
    (full : ∀ supplied ≤ TeamScales.width (k+1) (1/5), supplied+gap+J*bytes ≤ extent) :
    ∀ v, (Packing.CellAddresses.suppliedSize net cell v+gap+
      (∑ j, if cell (original j)=v then bytes else 0) ≤ extent) ∧
      Packing.CellAddresses.suppliedSize net cell v+gap+J*bytes ≤ extent := by
  intro v
  have bound := full _ <| plan.frozen_signed_supplied_width p fit W position code siteID edgeID portID table x free
    count loads q number v
  have localRows : (∑ j, if cell (original j)=v then bytes else 0) ≤ J*bytes := by
    calc
      _ ≤ ∑ _ : Fin J, bytes := Finset.sum_le_sum fun j _ => by split <;> simp
      _ = _ := by simp
  exact ⟨(Nat.add_le_add_left localRows _).trans bound,bound⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

namespace Diagonal

open Crossing Cover Epoch TeamScales Packing DeckGrid Inherited Filter ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The actual stride pays for the supplied lanes, the signed report gap and
all original descriptions, even in a scanner that visits the entire original
roster independently of the actual placement. -/
theorem JointSchedule.eventually_frozen_supplied_directory (b : JointSchedule s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let T := epochs s.τ n
      let axes := Fintype.card (Cube D)
      let tiles := GridHosts.tileCount axes d
      let J := (epochCopies S)^T*tiles
      let bytes := seedDescriptionWidth n r axes d (header*logWidth r n)
        (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
      ∀ gap supplied : ℕ, gap ≤ n^2 → supplied ≤ TeamScales.width n (1/5:ℝ) →
        supplied+gap+J*bytes ≤ 3*(r*n)^2+1 := by
  filter_upwards [b.eventually_programSeedStorage header,b.eventually_lengths 0,eventually_ge_atTop 15] with n stored geom hn
  intro r d T axes tiles J bytes gap supplied hg hsup
  have pos : 1≤n := by omega
  have hr : 1≤r := stretch_one ..
  have rn : n≤r*n := Nat.le_mul_of_pos_left n hr
  have exponent : 2*(s.α:ℝ)≤1 := by linarith [s.alpha_small]
  have num : b.physical.teamsPred n+1 ≤ n := by
    exact_mod_cast geom.teams.2.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast pos) exponent).trans_eq (Real.rpow_one _))
  have teams : width n s.α * (epochCopies S)^T ≤ n := by
    rw [(b.sizes pos).1] at num
    exact num
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast pos
  have one : width n (1/5:ℝ) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have alpha : 0≤(s.α:ℝ) := by exact_mod_cast s.alpha_pos.le
  have ls : literal s.α n ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : 1-(s.α:ℝ)/3 ≤ 1)).trans_eq (Real.rpow_one _))
  have paid : J*bytes ≤ width n s.α*(epochCopies S)^T*r*(literal s.α n/2) := stored.2.2.2.2
  have tot : J*bytes ≤ (r*n)^2 := by
    calc
      _ ≤ n*r*n := paid.trans (Nat.mul_le_mul (Nat.mul_le_mul_right r teams) ((Nat.div_le_self _ _).trans ls))
      _ ≤ _ := by rw [Nat.mul_comm n r,pow_two]; exact Nat.mul_le_mul_left _ rn
  have small : supplied ≤ (r*n)^2 := by
    exact (hsup.trans one).trans (rn.trans (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hr pos)))
  have reserved := hg.trans (Nat.pow_le_pow_left rn 2)
  omega

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenRawWriter
section
/-! # Running one raw pin of the deployed signed reader -/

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
local notation3 (prettyPrint := false) "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation3 (prettyPrint := false) "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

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

open Packing.RoutingOutputs CubeHeaderInstall
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Tally Cube.LabelIndex Cube.MeanChoice Crossing Packing CellAddresses
open Directory.PrivateBank CellAddressPhysical CellAddressCircuit RoutingISA.Evaluator LocalRow TeamContraction.JointHeader CompactMachine

set_option maxHeartbeats 2400000 in
/-- On one exterior and at one team, authentic publication of arbitrary pin
digits yields the measured directory return. Every checked and allowed raw
declaration then supplies a writer on its exact final registers and memory. -/
theorem ChosenReader.deployedFrozenSites_raw_writer :
    let tiles := GridHosts.tileCount axes d
    let capacity := seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
    let desc := seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
    let A₀ := reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
    let dir := freeDirectory R r (StartupArena.literal A₀) link tiles
      (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
    let gap := 7*(Directory.Layout.candidates dir)
    let fresh := StartupArena.next A₀+gap
    let origin := Allocation.dest fresh reserve (Table.size t) o field
    let query := Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
    let guesses := Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
      (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
    let _ordinary := SignedTaskArena.withOrdinary S (fun _ => task) A₀
      (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
    let routed := routingExtension (signedBudgetWords rw exteriorBudget)
      dir origin task.cube.cables task.cube.cells
    let places := fun u : Fin (R+1) => reader.frozenTaskPlacement task A₀ u routed
    let pinned := fun u : Fin (R+1) => CubeHeaderInstall.pinFields (places u).extension
      (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
      (task.cube.h*task.cube.b) task.cube.header.blocks reserve
      (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
    let off := StartupArena.literal A₀/4
    let ell := GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
    let sitePlace := fun u : Fin (R+1) => ReaderPlacement.inArena A₀
      (places u).valuation (places u).entry (places u).totals (Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell)
    let deployed := reader.deployedFrozenSites physical P S fit W pos sites edges ports
      copies bundles headerFactor L t task exteriorBudget
    let slot₀ := adviceOffsetWith physical r 32 64 rw (k+1)
    let packet₀ := fun u : Fin (R+1) => reader.packetAt (sitePlace u)
    let op₀ := fun u : Fin (R+1) => (A₀).operands u slot₀ (packet₀ u)
    let args := fun u : Fin (R+1) => (A₀).unitAddresses slot₀ (packet₀ u)
    let machine := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let pub := (deployed).publicWords
    let registers := (deployed).registers
    let ar := task.cube
    let raw := SignedTaskArena.rawAddress A₀ (ar).header.profile (ar).n (ar).header.d (ar).header.cap
    let ctl := controlsBase origin (ar).cables (ar).cells (dir).entries ((dir).teams*(dir).sites)
    let tabs := bases origin (ar).cables (ar).cells (dir).entries
    ∀ (profile : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast (ar).n (ar).header.d (ar).header.cap)
    {dim nSites nPorts wordDepth portWidth bitWidth : ℕ} {Port σ : Type} [Fintype Port] [Fintype σ] {bits : Port → ℕ}
    (N : Network dim Port bits) (cell : N.Site → Fin (ar).cells) (amount : N.Site → ℕ)
    (siteID : N.Site ↪ Fin nSites) (edgeID : N.Edge ↪ Fin (ar).cables) (portID : Port ↪ Fin nPorts)
    (F : Fields nSites (ar).cables nPorts (ar).cells wordDepth portWidth bitWidth σ) {z : σ → Bool}
    (original : Fin (dir).entries ↪ N.Site) (live : (Fin (dir).teams × Fin (dir).sites) ↪ Port)
    (_liveWidth : ∀ l, bits (live l)=(dir).block) (bounds : dir.DestinationBounds)
    {col : Fin indexWidth → Bool} {extWire : Exterior R r link → Bool}
    (u : Fin (R+1)) (node : BootedPinStart SparseExterior.driver machine pub registers args col extWire u)
    (sub : Fin node.start.guessWidth → Bool),
    let dataGap := task.p.privateGap
    let rr := NativeDemands.rows N cell edgeID portID dir original live dataGap
    let rcv := NativeDemands.receiver N cell edgeID portID dir original live dataGap bounds
    let sz := fun i : Fin (rr).length => (rr)[i.val].width
    let rowPriv := NativeDemands.privatePair N cell edgeID portID dir original live dataGap
    let rowLive := NativeDemands.livePair N cell edgeID portID dir original live dataGap
    let f₀ := (machine).transferFrame u ((args) u).header ((args) u).dst
    let subRun := node.pins sub
    let used := node.used+traceCost (subRun).val.1
    let mac := install SparseExterior.driver (k+1) node.start.routines
    let init := processorMemory
      ((machine).processorFields u col extWire ((args) u).ibase ((args) u).hbase ((args) u).starbase) rw
    let Full := Returns (withStartup pinGeometry) ((pub) u) mac ((registers) u) init
    let header := padded (spelling (profile++DeclarationBits.spelling word) claims) pad
    let axis := Fin.ofNat ((ar).n+1) (readCode ((ar).n+1) word.1)
    let decl := Prod.mk axis (fun (p : Sym2 (Fin (ar).header.d)) (j : Fin ((ar).n+1)) =>
      readCode ((ar).header.cap+1) (word.2 p j))
    let supply := Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)
    let sWidth := Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => dataGap)
    let sId := reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)
    let host := Sum.elim supply (cell ∘ original)
    let key := numbered sId
    let sizes := Sum.elim sWidth (fun _ : Fin (dir).entries => (dir).description)
    let previous := routingExtension (task.extension raw u.val rw (signedBudgetWords rw exteriorBudget)) dir origin (ar).cables (ar).cells
    ∀ (_net : Represents N cell amount siteID edgeID portID F z) (_ids : ∀ c,(F.cells c).val=c.val)
    (_wireFit : ∀ c, guessedSize N cell c+siteSize N cell c amount+suppliedSize N cell c<2^bitWidth)
    (_hk : portWidth≤bitWidth) (_hb : bitWidth≤rw) (_positive : 0<(ar).cells)
    (_privateTail : (dir).entries*(dir).description≤(dir).teams*(dir).processors*((dir).literal/2))
    {pf : Pins.ProcessorFields (op₀ u).layout} {ad : AdviceLayout}
    (paths : (Fin node.start.guessWidth → Bool) ≃ Full)
    (_spells : ∀ v,(paths v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
    (ret : Full) (_digits : ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn sub)
    (_kept : BootResidence (F:=pf) A₀ u slot₀ (packet₀ u) f₀ ad ((pub) u) mac header init ((registers) u) sub ret.val.2.2)
    (_published : PublishedPin task dir N cell edgeID portID original live A₀ u slot₀ (packet₀ u) origin dataGap f₀ header pf
      ((pub) u) mac sub (subRun).val.2.1 (subRun).val.2.2 ret.val.2.1 ret.val.2.2 used (traceCost ret.val.1))
    (_img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) z origin (readings ret.val.2.2))
    (_controls : ∀ j : Fin 37, readings ret.val.2.2 (ctl+j.val)=task.controls j.val)
    (_shape : profile.length=reserve) (_length : (header).length=L.header) (_fitted : (op₀ u).Fits rw)
    (_ends : ctl+28≤(ar).header.header)
    (_words : Directory.ISA.wordBound (Directory.ISA.placementBound dir (tabs).privatePairs (tabs).livePairs (ar).cellStride)<2^rw)
    (_teamCount : (ar).teams=R+1) (_processors : 0<r)
    (guard : SelectedRawWriterRoom ar dir rw exteriorBudget (A₀).next reserve (Table.size t) o field)
    (_sparse : ExternalSew.intercellWidth N cell≤2*(dir).teams*exteriorBudget)
    {α ξ : ℝ} (_table : RouteTableInputs ar dir α ξ (k+1) rw (A₀).frame link),
    let label := meanPackedLabel N cell rcv sz (List.finRange (ar).cells) (ar).n (ar).header.d (Nat.zero_lt_of_lt guard.two)
    let mass := declarationWeight (ar).header.blocks (ar).b (ar).K (ar).h decl label rcv sz
    let group := fun j : Fin (ar).header.d => TeamNative.owner R mass j.val
    let owner := fun c : ℕ => if h:c<(ar).cells then group (label ⟨c,h⟩ axis) else 0
    paths sub=ret ∧
    ∃ (epoch : Returns epochPlacement ((pub) u) mac (subRun).val.2.1 (subRun).val.2.2)
      (published : Returns Directory.ISA.program ((pub) u) mac epoch.val.2.1 epoch.val.2.2) (mid : Memory rw)
      (scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) ((pub) u) mac
        (paths sub).val.2.1 (paths sub).val.2.2),
      let L := LabelIndex.layout (A₀).frame (readings scan.val.2.2)
      epoch.val.2.2=mid ∧ published.val.2.2=Directory.ISA.publish mid ((pub) u 0).val (A₀).next rr ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧
      used+traceCost epoch.val.1+traceCost published.val.1≤traceCost ret.val.1+deliveryScanTicks (dir).entries (dir).teams (dir).sites ∧
      scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks (dir).entries (dir).teams (dir).sites ∧
      ProfileRouteInputs pf f₀ ((pub) u) (Pins.extendGuess sub) published.val.2.2 ∧
      pf.header.length=((pub) u 0).val ∧ (∀ count,TablePointers ((ar).table (A₀).frame count) (readings published.val.2.2)) ∧
      Nonempty (SlottedWriter ar dir rowPriv rowLive (op₀ u).layout ((pub) u) mid (A₀).next host key sizes) ∧
      SignedPrep.PinnedRawInput («ar»:=ar) (D:=dir) (pp:=rowPriv) (lp:=rowLive) («pub»:=(pub) u) (slotted:=mid) (base:=(A₀).next)
        f₀ previous fresh (Table.size t) o field off ell ctl profile claims pad word R exteriorBudget ∧
      PublishedRowPlacement N cell rcv sz ((pub) u 0).val scan.val.2.2 ∧
      (declarationInRange word → broadcastAllowed R exteriorBudget (ar).header.blocks (ar).b (ar).K (ar).h label rcv sz word →
        Nonempty (SignedPrep.HeaderWriterReceipt ar dir rowPriv rowLive owner decl group (op₀ u).layout f₀ ((pub) u) mac
          scan.val.2.1 scan.val.2.2)) ∧
      L.cells=(ar).cells ∧ L.cableCount=(ar).cables ∧ L.deliveryCount=(rr).length ∧ L.labels=(ar).alphabet := by
  intro tiles capacity desc A₀ dir gap fresh origin query guesses ordinary routed places pinned off ell sitePlace deployed slot₀ packet₀ op₀ args machine pub registers ar raw ctl tabs
    profile claims pad word dim nSites nPorts wordDepth portWidth bitWidth Port σ _ _ bits
    N cell amount siteID edgeID portID F z original live liveWidth bounds col extWire u node sub
    dataGap rr rcv sz rowPriv rowLive f₀ subRun used mac init Full header axis decl supply sWidth sId host key sizes previous
    net ids wireFit hk hb positive privateTail pf ad paths spells ret digits kept published img controls shape length fitted ends words teamCount processors guard sparse α ξ table
    label mass group owner
  have sun : exteriorBudget<2^rw := by
    calc exteriorBudget ≤ 1000000*exteriorBudget := Nat.le_mul_of_pos_left _ (by decide)
         _ ≤ 1000000*exteriorBudget*(R+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos R)
         _ < 2^rw := guard.scaled
  obtain ⟨pubEq,installed,budget,teams,procs,lit,links,dst,team⟩ := reader.deployedFrozenSites_publication physical P S fit W pos
    sites edges ports copies bundles headerFactor L t task exteriorBudget u sun
  have span : (A₀).next+7*(dir).candidates≤origin := by
    change fresh ≤ Allocation.dest fresh reserve (Table.size t) o field
    unfold Allocation.dest Allocation.temp
    omega
  have eqret : paths sub=ret := by
    obtain ⟨v,hv⟩ := paths.surjective ret
    have traceEq := spells v
    rw [hv] at traceEq
    exact (List.ofFn_injective (traceEq.symm.trans digits)) ▸ hv
  let fixedPub := (op₀ u).bank (core (withDemandBase (task.routeBank (A₀).frame (ordinary.publicWords u)) (A₀).next)
    origin ar.cables ar.cells)
  have publicWords : pub u=fixedPub := pubEq
  have normalizedKept : BootResidence (F:=pf) A₀ u slot₀ (packet₀ u) f₀ ad fixedPub mac header init
      (registers u) sub ret.val.2.2 := by rw [←publicWords]; exact kept
  have normalizedRun : PublishedPin task dir N cell edgeID portID original live A₀ u slot₀ (packet₀ u) origin dataGap f₀
      header pf fixedPub mac sub subRun.val.2.1 subRun.val.2.2 ret.val.2.1 ret.val.2.2 used (traceCost ret.val.1) := by
    rw [←publicWords]; exact published
  let ref := NativeDemands.referenceBank N cell edgeID portID dir original live dataGap liveWidth
  have keys := NativeDemands.referenceBank_key N cell edgeID portID dir original live dataGap liveWidth
  have recvWords := NativeDemands.receiver_val N cell edgeID portID dir original live dataGap bounds
  have input := signed_published_row_input task dir A₀ u slot₀ (packet₀ u) (ordinary.publicWords u)
    (signedBudgetWords rw exteriorBudget) raw u.val rw fresh (Table.size t) o field off ell origin dataGap
    profile claims pad word R exteriorBudget ret.val.2.2 N cell amount siteID edgeID portID F original live
    rowPriv rowLive ref _ net ids wireFit hk hb positive liveWidth bounds (by decide : 0<2) privateTail sub mac
    subRun.val.2.1 subRun.val.2.2 ret.val.2.1 used (traceCost ret.val.1) normalizedKept normalizedRun
    (by simpa only [shape] using installed) dst length fitted img (fun j => controls (j.castLE (by decide))) span ends
    ⟨teams,procs,lit,links⟩ words (by simpa only [shape] using guard.template) guard.two (guard.replay _ table.frameBefore)
    rfl teamCount budget guard.million guard.scaled processors guard.rawSpace table (guard.labels _ sparse) keys recvWords
  rw [←pubEq] at input
  obtain ⟨epoch,publication,mid,atEpoch,pubAt,empty,paid,sources,stored,pointers,writer,rawInput,placed,
    ⟨scan,endState,time⟩,receipt,dims⟩ := input
  have memory := congrArg Prod.snd endState
  rw [←memory] at placed dims
  subst ret
  refine ⟨rfl,epoch,publication,mid,scan,atEpoch,pubAt,empty,paid,endState,time,sources,stored,pointers,writer,
    rawInput,placed,?_,dims⟩
  intro valid allowed
  rw [endState]
  exact receipt valid allowed

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedWriterScan
section
/-! # The actual geometry return and its signed directory scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries
open VPVNP BurstRAM VerifierNetwork RoutingISA RoutingISA.Pins RoutingISA.Transmission
open TeamContraction TeamContraction.ProcessorSlots GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit
open Packing.RoutingOutputs CubeHeaderInstall
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Tally Cube.LabelIndex Cube.MeanChoice CellAddresses
open Directory.PrivateBank CellAddressPhysical CellAddressCircuit RoutingISA.Evaluator LocalRow TeamContraction.JointHeader CompactMachine

/-- The selected geometry return, its placement epoch and its route-guarded
directory scan, with the original emitted rows and both native time bounds. -/
def ReturnedWriterScan {w R dim : ℕ} {Port I : Type*} [Fintype I] {bits : Port → ℕ}
    (ar : CubeArena.Layout) (dir : Directory.Layout) (rows : List Directory.Row)
    (pp lp : ℕ → ℕ × ℕ) {pins : Pins.Layout} (fields : Pins.ProcessorFields pins) (f : BroadcastFrame)
    (guess : ℕ → Bool) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    {code : Code} {regs : Bank w} {ram : Memory w} (saved ret : Returns code pub mac regs ram)
    (pinRegs : Bank w) (pinMem : Memory w) (used frame base : ℕ)
    (host : I → Fin ar.cells) (key : I ↪ ℕ) (widths : I → ℕ)
    (old : Fin 81 → Word w) (fresh gates outputs field off ell ctl : ℕ)
    (profile : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)
    (exterior : ℕ) (N : Network dim Port bits) (cell : N.Site → Fin ar.cells)
    (recv : Fin rows.length → Fin ar.cells) (size : Fin rows.length → ℕ)
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (owner : ℕ → Fin (R+1)) : Prop :=
  saved=ret ∧
  ∃ (epoch : Returns epochPlacement pub mac pinRegs pinMem)
    (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2) (mid : Memory w)
    (scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac saved.val.2.1 saved.val.2.2),
    let L := LabelIndex.layout frame (readings scan.val.2.2)
    epoch.val.2.2=mid ∧ published.val.2.2=Directory.ISA.publish mid (pub 0).val base rows ∧
    epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧
    used+traceCost epoch.val.1+traceCost published.val.1≤traceCost ret.val.1+deliveryScanTicks dir.entries dir.teams dir.sites ∧
    scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks dir.entries dir.teams dir.sites ∧
    ProfileRouteInputs fields f pub guess published.val.2.2 ∧
    fields.header.length=(pub 0).val ∧ (∀ count,TablePointers (ar.table frame count) (readings published.val.2.2)) ∧
    Nonempty (SlottedWriter ar dir pp lp pins pub mid base host key widths) ∧
    SignedPrep.PinnedRawInput (ar:=ar) (D:=dir) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=mid) (base:=base)
      f old fresh gates outputs field off ell ctl profile claims pad word R exterior ∧
    PublishedRowPlacement N cell recv size (pub 0).val scan.val.2.2 ∧
    (declarationInRange word → broadcastAllowed R exterior ar.header.blocks ar.b ar.K ar.h label recv size word →
      Nonempty (SignedPrep.HeaderWriterReceipt ar dir pp lp owner decl group pins f pub mac scan.val.2.1 scan.val.2.2)) ∧
    L.cells=ar.cells ∧ L.cableCount=ar.cables ∧ L.deliveryCount=rows.length ∧ L.labels=ar.alphabet

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenReturnedWriter
section
/-! # The returned directory writer on an equal sewn-network layout -/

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
local notation3 (prettyPrint := false) "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation3 (prettyPrint := false) "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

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

open Packing.RoutingOutputs CubeHeaderInstall
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Tally Cube.LabelIndex Cube.MeanChoice Crossing Packing CellAddresses
open Directory.PrivateBank CellAddressPhysical CellAddressCircuit RoutingISA.Evaluator LocalRow TeamContraction.JointHeader CompactMachine

set_option maxHeartbeats 2400000 in
/-- The actual installed boot keeps its original site, pin and register type
when the geometry proof obtains its cell and edge counts from the sewn
network. Equality of the two layouts identifies the writer receipts. -/
theorem ChosenReader.deployedFrozenSites_returned_writer (geometry : SignedTaskArena.Layout) (same : geometry=task) :
    let tiles := GridHosts.tileCount axes d
    let capacity := seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
    let desc := seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
    let A₀ := reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
    let dir := freeDirectory R r (StartupArena.literal A₀) link tiles
      (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
    let gap := 7*(Directory.Layout.candidates dir)
    let fresh := StartupArena.next A₀+gap
    let origin := Allocation.dest fresh reserve (Table.size t) o field
    let query := Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
    let guesses := Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
      (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
    let _ordinary := SignedTaskArena.withOrdinary S (fun _ => task) A₀
      (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
    let routed := routingExtension (signedBudgetWords rw exteriorBudget)
      dir origin task.cube.cables task.cube.cells
    let places := fun u : Fin (R+1) => reader.frozenTaskPlacement task A₀ u routed
    let pinned := fun u : Fin (R+1) => CubeHeaderInstall.pinFields (places u).extension
      (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
      (task.cube.h*task.cube.b) task.cube.header.blocks reserve
      (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
    let off := StartupArena.literal A₀/4
    let ell := GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
    let sitePlace := fun u : Fin (R+1) => ReaderPlacement.inArena A₀
      (places u).valuation (places u).entry (places u).totals (Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell)
    let deployed := reader.deployedFrozenSites physical P S fit W pos sites edges ports
      copies bundles headerFactor L t task exteriorBudget
    let slot₀ := adviceOffsetWith physical r 32 64 rw (k+1)
    let packet₀ := fun u : Fin (R+1) => reader.packetAt (sitePlace u)
    let op₀ := fun u : Fin (R+1) => (A₀).operands u slot₀ (packet₀ u)
    let args := fun u : Fin (R+1) => (A₀).unitAddresses slot₀ (packet₀ u)
    let machine := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let pub := (deployed).publicWords
    let registers := (deployed).registers
    let ar := geometry.cube
    let raw := SignedTaskArena.rawAddress A₀ (ar).header.profile (ar).n (ar).header.d (ar).header.cap
    let ctl := controlsBase origin (ar).cables (ar).cells (dir).entries ((dir).teams*(dir).sites)
    let tabs := bases origin (ar).cables (ar).cells (dir).entries
    ∀ (profile : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast (ar).n (ar).header.d (ar).header.cap)
    {dim nSites nPorts wordDepth portWidth bitWidth : ℕ} {Port σ : Type} [Fintype Port] [Fintype σ] {bits : Port → ℕ}
    (N : Network dim Port bits) (cell : N.Site → Fin (ar).cells) (amount : N.Site → ℕ)
    (siteID : N.Site ↪ Fin nSites) (edgeID : N.Edge ↪ Fin (ar).cables) (portID : Port ↪ Fin nPorts)
    (F : Fields nSites (ar).cables nPorts (ar).cells wordDepth portWidth bitWidth σ) {z : σ → Bool}
    (original : Fin (dir).entries ↪ N.Site) (live : (Fin (dir).teams × Fin (dir).sites) ↪ Port)
    (_liveWidth : ∀ l, bits (live l)=(dir).block) (bounds : dir.DestinationBounds)
    {col : Fin indexWidth → Bool} {extWire : Exterior R r link → Bool}
    (u : Fin (R+1)) (node : BootedPinStart SparseExterior.driver machine pub registers args col extWire u)
    (sub : Fin node.start.guessWidth → Bool),
    let dataGap := geometry.p.privateGap
    let rr := NativeDemands.rows N cell edgeID portID dir original live dataGap
    let rcv := NativeDemands.receiver N cell edgeID portID dir original live dataGap bounds
    let sz := fun i : Fin (rr).length => (rr)[i.val].width
    let rowPriv := NativeDemands.privatePair N cell edgeID portID dir original live dataGap
    let rowLive := NativeDemands.livePair N cell edgeID portID dir original live dataGap
    let f₀ := (machine).transferFrame u ((args) u).header ((args) u).dst
    let subRun := node.pins sub
    let used := node.used+traceCost (subRun).val.1
    let mac := install SparseExterior.driver (k+1) (TeamSiteEvents.macros (w:=rw) (siteLibrary SparseExterior.driver) (nativeClock (k+1)))
    let init := processorMemory
      ((machine).processorFields u col extWire ((args) u).ibase ((args) u).hbase ((args) u).starbase) rw
    let Full := Returns (withStartup pinGeometry) ((pub) u) mac ((registers) u) init
    let header := padded (spelling (profile++DeclarationBits.spelling word) claims) pad
    let axis := Fin.ofNat ((ar).n+1) (readCode ((ar).n+1) word.1)
    let decl := Prod.mk axis (fun (p : Sym2 (Fin (ar).header.d)) (j : Fin ((ar).n+1)) =>
      readCode ((ar).header.cap+1) (word.2 p j))
    let supply := Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin geometry.cube.cells → Fin geometry.cube.cells)
    let sWidth := Sum.elim (supplyWidth N cell) (fun _ : Fin geometry.cube.cells => dataGap)
    let sId := reserveID (C := geometry.cube.cells) (suppliedID N cell edgeID portID)
    let host := Sum.elim supply (cell ∘ original)
    let key := numbered sId
    let sizes := Sum.elim sWidth (fun _ : Fin (dir).entries => (dir).description)
    let previous := routingExtension (geometry.extension raw u.val rw (signedBudgetWords rw exteriorBudget)) dir origin (ar).cables (ar).cells
    ∀ (_net : Represents N cell amount siteID edgeID portID F z) (_ids : ∀ c,(F.cells c).val=c.val)
    (_wireFit : ∀ c, guessedSize N cell c+siteSize N cell c amount+suppliedSize N cell c<2^bitWidth)
    (_hk : portWidth≤bitWidth) (_hb : bitWidth≤rw) (_positive : 0<(ar).cells)
    (_privateTail : (dir).entries*(dir).description≤(dir).teams*(dir).processors*((dir).literal/2))
    {pf : Pins.ProcessorFields (op₀ u).layout} {ad : AdviceLayout}
    (paths : (Fin node.start.guessWidth → Bool) ≃ Full)
    (_spells : ∀ v,(paths v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
    (ret : Full) (_digits : ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn sub)
    (_kept : BootResidence (F:=pf) A₀ u slot₀ (packet₀ u) f₀ ad ((pub) u) mac header init ((registers) u) sub ret.val.2.2)
    (_published : PublishedPin geometry dir N cell edgeID portID original live A₀ u slot₀ (packet₀ u) origin dataGap f₀ header pf
      ((pub) u) mac sub (subRun).val.2.1 (subRun).val.2.2 ret.val.2.1 ret.val.2.2 used (traceCost ret.val.1))
    (_img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) z origin (readings ret.val.2.2))
    (_controls : ∀ j : Fin 37, readings ret.val.2.2 (ctl+j.val)=geometry.controls j.val)
    (_shape : profile.length=reserve) (_length : (header).length=L.header) (_fitted : (op₀ u).Fits rw)
    (_ends : ctl+28≤(ar).header.header)
    (_words : Directory.ISA.wordBound (Directory.ISA.placementBound dir (tabs).privatePairs (tabs).livePairs (ar).cellStride)<2^rw)
    (_teamCount : (ar).teams=R+1) (_processors : 0<r)
    (guard : SelectedRawWriterRoom ar dir rw exteriorBudget (A₀).next reserve (Table.size t) o field)
    (_sparse : ExternalSew.intercellWidth N cell≤2*(dir).teams*exteriorBudget)
    {α ξ : ℝ} (_table : RouteTableInputs ar dir α ξ (k+1) rw (A₀).frame link),
    let label := meanPackedLabel N cell rcv sz (List.finRange (ar).cells) (ar).n (ar).header.d (Nat.zero_lt_of_lt guard.two)
    let mass := declarationWeight (ar).header.blocks (ar).b (ar).K (ar).h decl label rcv sz
    let group := fun j : Fin (ar).header.d => TeamNative.owner R mass j.val
    let owner := fun c : ℕ => if h:c<(ar).cells then group (label ⟨c,h⟩ axis) else 0
    ReturnedWriterScan ar dir rr rowPriv rowLive pf f₀ (Pins.extendGuess sub) ((pub) u) mac
      (paths sub) ret subRun.val.2.1 subRun.val.2.2 used (A₀).frame (A₀).next host key sizes
      previous fresh (Table.size t) o field off ell ctl profile claims pad word exteriorBudget
      N cell rcv sz label decl group owner := by
  cases same
  intro tiles capacity desc A₀ dir gap fresh origin query guesses ordinary routed places pinned off ell sitePlace deployed slot₀ packet₀ op₀ args machine pub registers ar raw ctl tabs
    profile claims pad word dim nSites nPorts wordDepth portWidth bitWidth Port σ _ _ bits
    N cell amount siteID edgeID portID F z original live liveWidth bounds col extWire u node sub
  have result := reader.deployedFrozenSites_raw_writer physical P S fit W pos sites edges ports
    copies bundles headerFactor L t task exteriorBudget profile claims pad word N cell amount siteID edgeID
    portID F (z:=z) original live liveWidth bounds u node sub
  rw [←node.installed_routines_at] at result
  exact result

end Diagonal

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Fused.W0157
section


set_option maxHeartbeats 1200000

-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenOwnedBundleTransport
section
/-! # The full original marked site at the actual owned host scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator


variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

open CellSparse.Packet.Source


open DiagonalTallyCellReports

/-- Retain the complete original site, including every mark, tally and padding bit, across
the actual routed and owned-group runs on this receiving team. -/
theorem SharedWriters.owned_bundle_at (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (l : ReportLayout) (bundle : ReportBundle) (description : ℕ)
    (begins : ar.cellBank ≤ bundle.header.siteSlot) (ends : bundle.header.siteSlot+description ≤ ar.stop)
    (arrived : bundle.delivered l description (readings (H u).history.val.2.2)) :
    bundle.delivered l description (readings (F.output u)) := by
  have low : ar.publicBase ≤ ar.cellBank := (Nat.le_add_right ..).trans (OAI.Computability.BorderVNP.FiniteEvaluator.CubeAllocation.host_order ar).2.1
  intro bit
  have inRange := bit.isLt
  have stored := writer.owned_delivery_word symbols handoff receipt u (bundle.header.siteSlot+bit.val)
    (by omega) (Or.inl (by omega))
  exact (congrArg Fin.val stored).trans (arrived bit)

end TeamContraction

namespace FiniteEvaluator.CubeAllocation

open BorderVNP.Cube RoutingISA Packing Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs DiagonalTallyCellReports

/-- The host scatter writes only in the supplied prefix of each actual cable endpoint.
The complete original interval in its claimed cell therefore survives, including unused
padding and all tally-sidecar positions needed by the native signed report reader. -/
theorem hostImage_bundle_at (ar : CubeArena.Layout) (frame : ℕ) (returned : ℕ → ℕ)
    {D m s n d k b J P₀ origin : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin ar.cells) (aux : N.Site → ℕ)
    (sites : N.Site ↪ Fin s) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)
    (F : Fields s m n ar.cells d k b σ) {x : σ → Bool} {old : Fin J → Fin s} {live : Fin P₀ → Fin n}
    (rep : Represents N cell aux sites edges ports F x) (ids : ∀ c, (F.cells c).val=c.val)
    (room : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (space : ∀ c, suppliedSize N cell c ≤ ar.cellStride)
    {geo : ℕ → ℕ} (hdr : Header frame origin m ar.cells J returned) (img : Image F old live x origin geo)
    (sectionWords : ∀ z, origin ≤ z → z < origin+5*m → returned z=geo z)
    (pointer : returned (frame+72)=ar.hostDirectory)
    (banks : ∀ c<ar.cells, returned (ar.hostDirectory+2*c+1)=ar.cellBank+c*ar.cellStride)
    (c : Fin ar.cells) (l : ReportLayout) (bundle : ReportBundle) (description : ℕ)
    (above : ar.cellBank+c.val*ar.cellStride+suppliedSize N cell c ≤ bundle.header.siteSlot)
    (inside : bundle.header.siteSlot+description ≤ ar.cellBank+c.val*ar.cellStride+ar.cellStride)
    (entry : bundle.delivered l description returned) :
    bundle.delivered l description (OpenSuffix.hostImage frame returned) := by
  let base := ar.cellBank+c.val*ar.cellStride
  let offset := bundle.header.siteSlot-base
  have low : base+suppliedSize N cell c ≤ bundle.header.siteSlot := above
  have high : bundle.header.siteSlot+description ≤ base+ar.cellStride := inside
  have address : bundle.header.siteSlot=base+offset := by dsimp only [offset]; omega
  have ends := host_ends_supplied ar frame returned N cell aux sites edges ports F rep ids room hdr img sectionWords
  intro bit
  have bfit := bit.isLt
  have avoid := host_avoids_private ar frame returned (fun v => suppliedSize N cell v) space
    pointer banks ends c (offset+bit.val) (by omega) (by omega)
  have read := HostScatter.Layout.prefix_outside (HostScatter.Layout.fromFrame frame returned) returned
    (HostScatter.Layout.fromFrame frame returned).count (base+(offset+bit.val)) avoid
  change OpenSuffix.hostImage frame returned (bundle.header.siteSlot+bit.val)=_
  rw [address, Nat.add_assoc]
  exact read.trans (by simpa only [address,Nat.add_assoc] using entry bit)

end FiniteEvaluator.CubeAllocation


namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator Packing Crossing FiniteEvaluator
open CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs DiagonalTallyCellReports

/-- The actual data-writer, published seven-word directory and control-entry return together
transport every bit of a received original site into its physical signed report source. -/
theorem FrozenControlEntry.published_bundle_at {t : SignedTaskArena.Layout} {prog : OpenSuffix.Inputs}
    {frame current control offsets w raw gap origin : ℕ} {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {profile placed out : Memory w} {input written : ℕ → ℕ} {axis : Fin (t.cube.n+1)} {R : ℕ}
    (entry : NativeEntry t.cube frame control axis R input
      (readings (Directory.ISA.publish placed frame raw (dir.directory pp lp))) written)
    {D s n d k b P₀ : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin t.cube.cells) (aux : N.Site → ℕ)
    (sites : N.Site ↪ Fin s) (edges : N.Edge ↪ Fin t.cube.cables) (ports : P ↪ Fin n)
    (F : Fields s t.cube.cables n t.cube.cells d k b σ)
    {x : σ → Bool} {old : Fin dir.entries → Fin s} {live : Fin P₀ → Fin n}
    (controlEntry : FrozenControlEntry t prog frame current control offsets w (fun c => suppliedSize N cell c) written (readings out))
    (rep : Represents N cell aux sites edges ports F x) (ids : ∀ c, (F.cells c).val=c.val)
    (room : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (space : ∀ c, suppliedSize N cell c ≤ t.cube.cellStride)
    (hdr : Header frame origin t.cube.cables t.cube.cells dir.entries (readings profile))
    (image : Image F old live x origin (readings profile))
    (placement : (privateLayout frame origin t.cube.cables t.cube.cells dir.entries dir.description gap).Image
      (readings profile) dir.entries (readings placed))
    (first : frame+112 ≤ raw) (reserve : raw+7*dir.candidates ≤ origin)
    (geoEnd : origin+5*t.cube.cables ≤ t.cube.header.header)
    (l : ReportLayout) (bundle : ReportBundle) (c : Fin t.cube.cells)
    (above : t.cube.cellBank+c.val*t.cube.cellStride+suppliedSize N cell c ≤ bundle.header.siteSlot)
    (inside : bundle.header.siteSlot+dir.description ≤ t.cube.cellBank+c.val*t.cube.cellStride+t.cube.cellStride)
    (arrived : bundle.delivered l dir.description (readings out)) :
    bundle.delivered l dir.description (OpenSuffix.hostImage frame (readings out)) := by
  have kept : CubeAllocation.HostRetention t.cube frame
      (readings (Directory.ISA.publish placed frame raw (dir.directory pp lp))) written (readings out) :=
    ⟨controlEntry.retained.primary,
      fun z hi ne13 ne46 => (controlEntry.retained.lower z hi ne13 ne46).trans (entry.low z hi),
      controlEntry.retained.tables⟩
  have last := kept.header (published_routing_header pp lp placement hdr first reserve)
  apply CubeAllocation.hostImage_bundle_at t.cube frame (readings out) N cell aux sites edges ports F
    rep ids room space last image _ controlEntry.placement.pointer controlEntry.placement.bank c l bundle dir.description
    above inside arrived
  intro z lo hi
  exact (kept.geometry (by omega) z lo (hi.trans_le geoEnd)).trans
    (published_cable_words pp lp placement first reserve z lo hi)

end TeamContraction


namespace RoutingISA.Evaluator.SignedPrep

open DiagonalTallyCellReports DiagonalTallyCellReports.ReportDirectory

/-- Membership of an actual visited original bundle identifies its true receiving team,
also after changing report use flags, tally digits, or physical layout indices. -/
theorem SameReportCells.source_owner {l l' : ReportLayout} {C J : ℕ}
    {cs : List (ReportCell l)} {host : Fin J → Fin C} {payload : Fin J → ReportBundle}
    {team : ℕ} {who bank supply privateWidth : ℕ → ℕ} {digits : ℕ → Fin l'.gadgets → Fin l'.countWidth → Bool}
    (same : SameReportCells cs (sourceCells l' host payload team who bank supply privateWidth digits))
    (j : Fin J) (visited : ∃ c∈cs, (host j).val=c.number) : who (host j).val=team := by
  obtain ⟨c,inList,atCell⟩ := visited
  have member : (host j).val ∈ cs.map ReportCell.number :=
    List.mem_map.mpr ⟨c,inList,atCell.symm⟩
  rw [same.numbers] at member
  obtain ⟨row,arrived,num⟩ := List.mem_map.mp member
  obtain ⟨i,own,rfl⟩ := List.mem_map.mp arrived
  change i=(host j).val at num
  exact num ▸ of_decide_eq_true (List.mem_filter.mp own).2

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator


variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

open DiagonalTallyCellReports DiagonalTallyCellReports.ReportDirectory RoutingISA.Evaluator.SignedPrep

/-- Each actually visited site uses the delivery to its own routed team. The membership
test is read from the computed signed report directory, and the protected memory word
comes from the return on that same team for every original descriptor bit. -/
theorem SharedWriters.owned_report_deliveries (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) {l l' : ReportLayout} {J : ℕ} (description : ℕ) (host : Fin J → Fin ar.cells)
    (packets : Fin J → ReportBundle) {rows : List (ReportCell l)} {templatePackets : Fin J → ReportBundle}
    {who bank supply privateWidth : ℕ → ℕ} {digits : ℕ → Fin l'.gadgets → Fin l'.countWidth → Bool}
    (same : SameReportCells rows (sourceCells l' host templatePackets u.val who bank supply privateWidth digits))
    (ownerAt : ∀ c : Fin ar.cells, who c.val=(owner c.val).val)
    (begins : ∀ j, ar.cellBank ≤ (packets j).header.siteSlot)
    (ends : ∀ j, (packets j).header.siteSlot+description ≤ ar.stop)
    (delivered : ∀ j, (packets j).delivered l description (readings (H (owner (host j).val)).history.val.2.2)) :
    ∀ j, (∃ c∈rows, (host j).val=c.number) →
      (packets j).delivered l description (readings (F.output u)) := by
  intro j visited
  have atTeam : owner (host j).val=u := Fin.ext ((ownerAt _).symm.trans (same.source_owner j visited))
  have arrived := delivered j
  rw [atTeam] at arrived
  exact writer.owned_bundle_at symbols handoff receipt u l (packets j) description (begins j) (ends j) arrived

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalReportDelivery
section
/-! # Complete received original reports on the actual owned control entry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Crossing Packing CellAddresses DiagonalTallyCellReports RoutingISA

/-- All marked words in the routed receiving cell, their physical bank bounds, and the
room for interpreting the header, original factors and native tally sidecar. -/
structure OriginalReportDelivery {D C w teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (t : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin C) (hosts : Fin dir.entries → N.Site) (owner : ℕ → Fin teams)
    (issued : Fin teams → Memory w) (report : ReportLayout) (packets : Fin dir.entries → ReportBundle) : Prop where
  cells : C=t.cube.cells
  words : ∀ j, (packets j).delivered report dir.description (readings (issued (owner (cell (hosts j)).val)))
  supplied : ∀ c, suppliedSize N cell c ≤ t.cube.cellStride
  lower : ∀ j, t.cube.cellBank+(cell (hosts j)).val*t.cube.cellStride+suppliedSize N cell (cell (hosts j)) ≤
    (packets j).header.siteSlot
  upper : ∀ j, (packets j).header.siteSlot+dir.description ≤
    t.cube.cellBank+(cell (hosts j)).val*t.cube.cellStride+t.cube.cellStride
  site : ∀ j, (packets j).SiteRoom report w dir.description

/-- Transport the public enumeration to the cube parameter's definitionally indexed cell
type. This preserves the exact numeric addresses and works with controls indexed by the
allocator even when equality of the two rounded cover counts uses a depth equation. -/
theorem OriginalReportDelivery.onCube {D C w teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {t : SignedTaskArena.Layout} {dir : Directory.Layout} {N : Network D P bits} {cell : N.Site → Fin C}
    {hosts : Fin dir.entries → N.Site} {owner : ℕ → Fin teams} {issued : Fin teams → Memory w}
    {report : ReportLayout} {packets : Fin dir.entries → ReportBundle}
    (original : OriginalReportDelivery t dir N cell hosts owner issued report packets) :
    OriginalReportDelivery t dir N (Fin.cast original.cells ∘ cell) hosts owner issued report packets := by
  have h := original.cells
  subst C
  exact original

open VPVNP Diagonal.Layout RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator CellAddressCircuit CellAddressPhysical RoutingOutputs
open DiagonalTallyCellReports.ReportDirectory RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep


variable {R r time pins link inner n w : ℕ} {Edge : Type} {G : Wiring R r time pins link inner n Edge}
variable {pin : Fin pins → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
variable {H : Fin (R+1) → TeamHistory w} {layout : Fin (R+1) → Pins.Layout}
variable {t : SignedTaskArena.Layout}
variable {issuedDir : Packing.Directory.Layout} {issuedPP issuedLP : ℕ → ℕ × ℕ} {start stride : ℕ}
variable {f : ReturnedDelivery G pin ext L issuedDir issuedPP issuedLP owner start stride H layout}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {decl : LengthDeclaration t.cube.n t.cube.header.d}
variable {group : Fin t.cube.header.d → Fin (R+1)} {result : TeamRows.Returns (Fin (R+1)) t.cube w}
variable {owners : (Packet t.cube.n t.cube.header.d t.cube.header.blocks → Selector t.cube.n t.cube.K t.cube.h) →
  Fin t.cube.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s → ℕ} {count : ℕ}

/-- The marked-report premise of the actual returned report builder. A visited row's
receiving team is determined by the checked source directory, and the host scatter on
that execution changes only the supplied data before the indicated original report. -/
theorem OriginalReportDelivery.hostImage {D C : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {cell : N.Site → Fin C} {hosts : Fin dir.entries → N.Site}
    {report : ReportLayout} {packets : Fin dir.entries → ReportBundle}
    (original : OriginalReportDelivery t dir N cell hosts owner (fun u => (H u).history.val.2.2) report packets)
    (u : Fin (R+1)) (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) t.cube.header.blocks t.cube.K t.cube.h decl group)
    (handoff : OwnedHandoff f g src t.cube decl group template id count result)
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owners}
    (observed : ObservedOwned t.cube decl group result owners (f.receivedRows g group) q)
    {l' : ReportLayout} {rows : List (ReportCell report)} {source : Fin dir.entries → ReportBundle}
    {who bank supply privateWidth : ℕ → ℕ} {digits : ℕ → Fin l'.gadgets → Fin l'.countWidth → Bool}
    (same : SameReportCells rows (sourceCells l' (cell ∘ hosts) source u.val who bank supply privateWidth digits))
    (ownerAt : ∀ c : Fin C, who c.val=(owner c.val).val)
    {prog : OpenSuffix.Inputs} {frame current control offsets raw gap origin : ℕ}
    {axis : Fin (t.cube.n+1)} {input written : ℕ → ℕ} {profile placed : Memory w}
    (entry : NativeEntry t.cube frame control axis R input
      (readings (Directory.ISA.publish placed frame raw (dir.directory pp lp))) written)
    {sz np levels keyWidth field portsN : ℕ} {σ : Type} [Fintype σ]
    (aux : N.Site → ℕ) (sites : N.Site ↪ Fin sz) (edges : N.Edge ↪ Fin t.cube.cables) (ports : P ↪ Fin np)
    (F : Fields sz t.cube.cables np C levels keyWidth field σ) {x : σ → Bool} {live : Fin portsN → Fin np}
    (controlEntry : FrozenControlEntry t prog frame current control offsets w
      (fun c => suppliedSize N cell (Fin.cast original.cells.symm c)) written (readings (result.output u)))
    (rep : Represents N cell aux sites edges ports F x) (ids : ∀ c,(F.cells c).val=c.val)
    (room : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^field)
    (hdr : Header frame origin t.cube.cables C dir.entries (readings profile))
    (image : Image F (sites ∘ hosts) live x origin (readings profile))
    (placement : (privateLayout frame origin t.cube.cables C dir.entries dir.description gap).Image
      (readings profile) dir.entries (readings placed))
    (first : frame+112≤raw) (reserve : raw+7*dir.candidates≤origin) (geoEnd : origin+5*t.cube.cables≤t.cube.header.header) :
    ∀ j, (∃ c ∈ rows, (cell (hosts j)).val=c.number) →
      (packets j).delivered report dir.description (OpenSuffix.hostImage frame (readings (result.output u))) ∧
      (packets j).SiteRoom report w dir.description := by
  have equality := original.cells
  subst C
  have begins j : t.cube.cellBank ≤ (packets j).header.siteSlot := by have bound := original.lower j; omega
  have ends j : (packets j).header.siteSlot+dir.description ≤ t.cube.stop := by
    have bound := original.upper j
    have top := Nat.mul_le_mul_right t.cube.cellStride (cell (hosts j)).isLt
    rw [Nat.succ_mul] at top
    change _ ≤ t.cube.cellBank+t.cube.cells*t.cube.cellStride
    omega
  have held := writer.owned_report_deliveries symbols handoff observed u dir.description (cell ∘ hosts) packets
    same ownerAt begins ends original.words
  intro j visited
  refine ⟨?_,original.site j⟩
  exact controlEntry.published_bundle_at entry N cell aux sites edges ports F rep ids room original.supplied hdr image
    placement first reserve geoEnd report (packets j) (cell (hosts j)) (original.lower j) (original.upper j) (held j visited)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalReportParameters
section
/-! # Original description bytes in the receiver's local report layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Crossing Packing CellAddresses DiagonalTallyCellReports RoutingISA

/-- Changing the report scanner's other registers preserves each supplied
description, provided the field width and opaque-body capacity agree. -/
theorem OriginalReportDelivery.atReport {D C w teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {t t' : SignedTaskArena.Layout} {dir : Directory.Layout} {N : Network D P bits} {cell : N.Site → Fin C}
    {hosts : Fin dir.entries → N.Site} {owner : ℕ → Fin teams} {issued : Fin teams → Memory w}
    {report target : ReportLayout} {packets : Fin dir.entries → ReportBundle}
    (original : OriginalReportDelivery t dir N cell hosts owner issued report packets)
    (arena : t=t') (width : target.fieldWidth=report.fieldWidth) (capacity : target.bodyCap=report.bodyCap) :
    OriginalReportDelivery t' dir N cell hosts owner issued target packets := by
  subst t'
  refine ⟨original.cells,?_,original.supplied,original.lower,original.upper,?_⟩
  · intro j
    simpa only [ReportBundle.delivered,width,capacity] using original.words j
  · intro j
    obtain ⟨body,description,values,marked,padding,translated⟩ := original.site j
    exact ⟨by simpa only [capacity] using body,by simpa only [width,capacity] using description,
      by simpa only [width] using values,marked,padding,translated⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenReportOwnerWords
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Owner words of a returned report on the actual frozen writer -/

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator
open TeamContraction.ProcessorSlots FragmentRows TeamContraction BorderVNP.Cube TypedTaskBuilder

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {m : Memory w}
    (V : ReportsThrough pub mac reg m) (a : SignedTaskArena.Layout)
    {R team base offsets ctl live ports bundles bits description : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {q : ReportCursor} {cs : List (ReportCell l)} {banks : CellBanks.Layout}
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "H" => a.openInputs team base offsets ctl live ports bundles bits owner header
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)
local notation3 (prettyPrint := false) "cols" => a.controlRows team head offsets ctl live ports

/-- On this team's actual proposed report, the control pointer still addresses the frozen control vector
and every emitted owner word is the one written by the original native directory program. -/
theorem ReportsThrough.frozenNativeOwners {axis : Fin (a.cube.n+1)} {nativeControl : ℕ}
    {input original written : ℕ → ℕ} {supply : Fin a.cube.cells → ℕ}
    (native : NativeEntry a.cube base nativeControl axis R input original written)
    (who : ℕ → ℕ) (selected : ∀ c : Fin a.cube.cells,
      (a.cube.receivingOwner base axis R input c.val).val=who c.val)
    (frozen : FrozenControlEntry a H base head ctl offsets w supply written (readings m))
    (room : a.OpenRoom base offsets ctl live ports bundles (2^bits) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after banks l cs q) (bankStart : banks.bankStart=a.cube.cellBank)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) :
    readings V.reports.val.2.2 (head+92)=ctl ∧
      ∀ c : Fin a.cube.cells, (cols).owner (readings e.output) c.val=who c.val := by
  have same := frozen.frame
  subst base
  obtain ⟨_,_,image⟩ := native.image
  obtain ⟨hh,lab,gw,ow,pair,host,_,_⟩ := a.cube.writer_order
  have low := a.open_table_order
  have primary := room.primary
  have endCtl := room.controlEnd
  have afterFrame := frozen.frameEnd
  have opened := ((OpenSuffix.run _ frozen.ready).sound V.controls.property).2
  have keep (x : ℕ) (inBanks : x<a.cube.cellBank) (n35 : x≠head+35) (n90 : x≠head+90) :
      readings V.reports.val.2.2 x=readings m x := by
    have chart := seed.framePointer
    have saved := ScheduleClock.report_return_before_cells seed alloc V.reports
      (x:=x) (bankStart ▸ inBanks) (chart ▸ n35)
    exact (congrArg Fin.val saved).trans ((congrFun opened x).trans
      (a.open_image_low owner header frozen.placement x inBanks n90))
  have ptr := (keep (head+92) (by omega) (by omega) (by omega)).trans frozen.controlWord
  refine ⟨ptr,fun c => ?_⟩
  let x := a.cube.hostDirectory+2*c.val
  have hc := c.isLt
  have inside : x<a.cube.cellBank := by dsimp only [x]; omega
  have order := a.sparse_order room.cells
  have control : (f).control=ctl := ptr
  have emitted := e.original x (by rw [control]; dsimp only [x]; omega)
    (.inl (inside.trans_le (order.1.trans order.2.1)))
  have keepOwner := keep x inside (by dsimp only [x]; omega) (by dsimp only [x]; omega)
  have originalOwner := (image.hostRows c.val hc).1
  rw [Nat.mul_comm c.val 2] at originalOwner
  have table := frozen.retained.tables x (by dsimp only [x]; omega) (by dsimp only [x]; omega)
  exact emitted.trans (keepOwner.trans (table.trans (originalOwner.trans (selected c))))

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedBundleBankRoom
section
/-! # The two original-bundle banks following the selected signed cell packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open CellPacketGeometry Packing.RoutingOutputs GeometryAdvice TerminalCells

/-- The original-bundle payloads and their inverse ranks begin after every
word of the signed cell packet. The next arena can start at the real geometry
allocation's stop. This bounds all three sort regions at the same word
width used by the actual output instruction. -/
theorem signed_bundle_bank_room (fresh reserve gates cables cells originals live p d depth field w : ℕ) :
    let ordinary := signedGridOutputCount cables cells originals live 37 (Total p d)
    let outputs := ordinary+(2^depth+2^depth)
    let dest := Allocation.dest fresh reserve gates outputs field
    let ctrl := controlsBase dest cables cells originals live
    let start := packetBase dest cables cells originals live 37
    let payload := start+Total p d
    let inverse := payload+2^depth
    let next := Allocation.stop fresh reserve gates outputs field w
    next < 2^w →
      start=ctrl+37 ∧ payload=dest+ordinary ∧ inverse+2^depth=dest+outputs ∧
      ctrl+37 ≤ next ∧ payload+2^depth ≤ next ∧ inverse+2^depth ≤ next ∧
      start+2^p < 2^w ∧ 2^d ≤ 2^w ∧ start+Total p d < 2^w ∧ 2^depth ≤ 2^w := by
  intro ordinary outputs dest ctrl start payload inverse next fit
  have last : dest+outputs ≤ next := by
    change dest+outputs ≤ dest+outputs+_+_
    omega
  have packet : payload=dest+ordinary := by
    dsimp only [payload,start,ordinary,signedGridOutputCount,packetBase,controlsBase,bases,count]
    omega
  have endBanks : inverse+2^depth=dest+outputs := by dsimp only [inverse,outputs]; omega
  have positive : 0<(2:ℕ)^depth := by positivity
  have pubPositive : 0<(2:ℕ)^p := by positivity
  have descPositive : 0<(2:ℕ)^d := by positivity
  have ranks : inverse=payload+2^depth := rfl
  have total : start+((2^p+2^p)+(2^d+2^d))=payload := rfl
  have history : start=ctrl+37 := rfl
  omega

open RoutingISA.SignedTaskArena

/-- The real output offsets fill the open cell scanner's entire address
rectangle, including both original-bundle banks. Its only later allocation
bound is the task's own end, supplied by the selected signed task range. -/
theorem openRoom_of_appended_banks (t : Layout)
    (frame fresh reserve gates originals live p d depth field w chunks : ℕ) :
    let ordinary := signedGridOutputCount t.cube.cables t.cube.cells originals live 37 (Total p d)
    let outputs := ordinary+(2^depth+2^depth)
    let dest := Allocation.dest fresh reserve gates outputs field
    let ptr := bases dest t.cube.cables t.cube.cells originals
    let ctrl := controlsBase dest t.cube.cables t.cube.cells originals live
    let start := packetBase dest t.cube.cables t.cube.cells originals live 37
    let dirs := GeometryDirectories.published start p d (t.cube.cells+1) chunks ctrl (Total p d) depth
    let next := Allocation.stop fresh reserve gates outputs field w
    frame+112 ≤ fresh → t.cube.header.header = next → next<2^w →
      t.p.bundlePayload = dirs.bundlePayload → t.p.bundleInverse = dirs.bundleInverse →
      t.cube.cells+6*originals+t.cube.cells ≤ 2^depth → t.cube.cells ≤ t.p.report.cells →
      originals ≤ t.p.report.bundles → t.before.limit < 2^w →
      t.OpenRoom frame ptr.ends ctrl ptr.livePairs live originals (2^depth) w := by
  intro ordinary outputs dest ptr ctrl start dirs next low head stop first second markers cells bundles top
  have room := signed_bundle_bank_room fresh reserve gates t.cube.cables t.cube.cells originals live p d depth field w stop
  have after : fresh ≤ dest := by dsimp only [dest,Allocation.dest,Allocation.temp]; omega
  have address : ctrl+37 ≤ t.cube.header.header := head.symm ▸ room.2.2.2.1
  have host : t.cube.header.header ≤ t.cube.hostDirectory := by
    obtain ⟨_,_,_,_,_,_,_,_⟩ := t.cube.writer_order
    omega
  have crop : dest ≤ ptr.ends ∧ ptr.ends+2*t.cube.cables+t.cube.cells ≤ ctrl ∧
      dest ≤ ptr.livePairs ∧ ptr.livePairs+2*live+t.cube.cells ≤ ctrl := by
    dsimp only [ctrl,ptr,controlsBase,bases]
    omega
  have bank := t.open_table_order.1
  have lower := low.trans after
  have roomP : t.p.bundlePayload+2^depth ≤ t.cube.header.header := by
    rw [first,head]
    exact room.2.2.2.2.1
  have roomI : t.p.bundleInverse+2^depth ≤ t.cube.header.header := by
    rw [second,head]
    exact room.2.2.2.2.2.1
  exact ⟨by omega,by omega,by omega,by omega,by omega,address,roomP,roomI,markers,cells,bundles,top⟩

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenPacketNumerals
section
/-! # Numerical operands of the selected signed cell-packet emitter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch TeamScales Packing DeckGrid Packing.Inherited FrozenTape
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open EnrichedOuter ExternalSew CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.LiveWords
open CellPacketGeometry.SiteWords CellSparse.Packet GeometryAdvice TerminalCells
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}

/-- The printed scalar widths of the signed packet on a chosen length. Here
`header` is the bit width used by the original opaque factor descriptors. -/
structure FrozenPacketNumerals (e : PaidIdentity K D m) (number : e.Entry → ℕ)
    (gadgets header word scalar mass : ℕ) : Prop where
  operands : scalar < 2^word
  counts : 15*mass+gadgets*word ≤ 2^word
  tags : ProgramSchemas.signedTagCapacity (e:=e) < 2^word
  paid : BoxRoster.paidWordLimit e < 2^word
  three : 3 < 2^word
  scalarIDs : ∀ t, number t < 2^word
  gadgetCount : gadgets < 2^word
  headerWidth : header < 2^word

variable {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- All scalar, record-operand and report-count budgets hold simultaneously
for the actual schedule, before choosing a candidate, frozen history or team.
The same assertion applies at every extension of the short history width. -/
theorem JointSchedule.eventually_frozen_packet_numerals (b : JointSchedule s E deg Q A B j)
    (headerFactor gadgets : ℕ) (number : e.Entry → ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let length := S.publicProgramFactor^(epochs s.τ n)*initialMass (D:=D) n r d (TeamScales.width n s.α) headerFactor
      let birth := max 2 (max (TeamScales.width n s.α) (seedBoxCapacity n r (Fintype.card (Cube D)) d
        (Fintype.card (Direction (Fintype.card (Cube D))))))
      let coefficient := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
      let scalar := max (15*length) (SelectedSchedule.boundary S (d+1) (epochs s.τ n)).sites +
        max (max birth (coefficient*(length+1))) (max 1 (15*length))+1
      ∀ w ≥ 60*logWidth r n, FrozenPacketNumerals e number gadgets (headerFactor*logWidth r n) w scalar length := by
  filter_upwards [b.eventually_frozen_operand_room headerFactor number,
    b.eventually_signed_count_room headerFactor gadgets,
    eventually_ge_atTop (1+headerFactor+gadgets+ProgramSchemas.signedTagCapacity (e:=e))] with n fields counts hn
  intro r d length birth coefficient scalar w ext
  have hr : 1 ≤ r := stretch_one ..
  have nbits : n < 2^(logWidth r n) := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)
  have hc : 2^(logWidth r n) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have kfit : headerFactor < 2^(logWidth r n) := by omega
  have header : headerFactor*logWidth r n < 2^w := by
    have hh : headerFactor*logWidth r n < 2^(logWidth r n)*2^(logWidth r n) :=
      Nat.mul_lt_mul_of_lt_of_le kfit Nat.lt_two_pow_self.le (Nat.two_pow_pos _)
    exact hh.trans_le (by rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨operand,paid,three,ids⟩ := fields w ext
  exact ⟨operand,counts w ext,by omega,paid,three,ids,by omega,header⟩

variable {start T cells live short native H E₁ A₁ hooks : ℕ}
    {seed : Format} {dir : Directory.Layout} {count : dir.entries=(fan S)^T*dir.sites}
    {number : e.Entry → ℕ} {scalar mass head : ℕ}

set_option maxRecDepth 5000 in
/-- The operands of the public ordered source, including the spare cell and
all printed paid lookup tables. The two address bounds use the actual
allocation of the complete frame containing the final bundle sort banks. -/
theorem SignedPacketInputBounds.emitter_words
    (input : SignedPacketInputBounds S start T cells live short native H E₁ A₁ hooks seed dir count number)
    (numbers : FrozenPacketNumerals e number hooks head native scalar mass)
    (pos : 0 < (boundaryShape S start T).sites) (fragments cables : ℕ)
    (fragmentCount : fragments=2*(boundaryShape S start T).edges+6*live)
    (cableCount : cables=(boundaryShape S start T).edges+4*live) :
    let boxes := scheduledBoxes dir count number pos
    let source := (ProgramSchemas.epoch S start short seed T).schema.append (Sewn.schema fragments short)
    let lastTape := FinalTies.tieSchema cables live native
    let cap := ProgramSchemas.signedTagCapacity (e:=e)
    let report := FinalReports.Spare.reports (C:=cells) (g:=hooks) (digits:=native) (E:=Fin dir.entries)
    let priv := FinalReports.Spare.priv (C:=cells) (g:=hooks) (digits:=native) (E:=Fin dir.entries)
    ∀ (sh : ∀ j, (source.tags j).length≤cap) (th : ∀ j, (lastTape.tags j).length≤cap),
      let tpl := template source lastTape boxes sh th priv report
      tpl.recordDepth ≤ native ∧ (∑ i, (boxes i).length)<2^native ∧
        source.rows.length+lastTape.rows.length<2^native ∧ cap<2^native ∧ 3<2^native ∧
        (∀ i v, v∈boxWords (boxes i) → v<2^native) ∧
        (∀ c, (report c).length < 2^native) ∧ (∀ c r, r ∈ report c → r.length<2^native) ∧
        ∀ fresh reserve gates depth,
          let ordinary := signedGridOutputCount cables cells dir.entries live 37
            (Total tpl.publicDepth tpl.chunkDepth)
          let outputs := ordinary+(2^depth+2^depth)
          let dest := Allocation.dest fresh reserve gates outputs native
          let start := Retained.packetBase dest cables cells dir.entries live 37
          Allocation.stop fresh reserve gates outputs native native < 2^native →
            start+2^tpl.publicDepth < 2^native ∧ 2^tpl.chunkDepth ≤ 2^native ∧ head < 2^native := by
  subst fragments cables
  let shape := boundaryShape S start T
  intro boxes source lastTape cap report priv sh th tpl
  obtain ⟨_,_,_,_,sh₀,th₀,small,_,length,_,_,records,_,_⟩ := input pos
  have rows : source.rows.length+lastTape.rows.length<2^native := by
    simp only [roster,List.length_append,List.length_map,List.length_finRange,List.length_cons,List.length_nil] at length
    change shape.sites+1+source.rows.length+lastTape.rows.length < 2^native at length
    omega
  have tags : tpl.recordDepth ≤ native := records
  have reportFit := FinalReports.Spare.packet_lengths (C:=cells) (E:=Fin dir.entries) numbers.gadgetCount
    (Nat.lt_two_pow_self (n:=native))
  refine ⟨tags, (scheduledBoxes_count dir count number pos).trans_lt small,
    rows,numbers.tags,numbers.three,scheduledBoxes_literal_words dir count number pos numbers.paid numbers.three numbers.scalarIDs,
    reportFit.1,reportFit.2,?_⟩
  intro fresh reserve gates depth ordinary outputs dest start stopped
  have address := Retained.signed_bundle_bank_room fresh reserve gates (shape.edges+4*live) cells dir.entries live
    tpl.publicDepth tpl.chunkDepth depth native native stopped
  exact ⟨address.2.2.2.2.2.2.1,address.2.2.2.2.2.2.2.1,numbers.headerWidth⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenPacketDirectories
section
/-! # Fixed descriptor and original-bundle addresses of the signed geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited Packing.BankPacket Packing.Word FrozenTape LiveWords SiteWords

variable {a C cap d t : ℕ} {R B U V E Orig : Type}
variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))

/-- The native descriptor range uses the static number of chunk labels.
Every possible geometry, field assignment and anchored row order has exactly
this many reference rows, including the real spare-cell reservations. -/
theorem directory_reference_count (args : E → ℕ) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (cells : Fin a → Fin C) (off box : Fin a → ℕ)
    (ptr : Orig → (template S L boxes sh lh priv rep).Fields) :
    ((directory S L boxes sh lh priv rep args x y cells off box).referenceRows ptr).length =
      (template S L boxes sh lh priv rep).chunkLabels.length := by
  let T := template S L boxes sh lh priv rep
  let labels := cellOf S L x y cells
  let words := fun i => scalarArgs (cap := cap) S L x y off box ((roster a S L).get i)
  let G := T.directory labels args words
  have h := (T.chunkLabels_eval labels args words ptr).trans ((G.regroup_owners (anchor S L x y) ptr).symm)
  simpa only [directory,G,T,labels,words,List.length_map] using (congrArg List.length h).symm

end CellPacketGeometry.History

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open CellPacketGeometry LiveWords RoutingISA.SignedTaskArena Packing.RoutingOutputs GeometryAdvice
open Retained

variable {E I Orig : Type} {slots cells : ℕ} (tpl : Template E I Orig slots (cells+1))
    (origin cables originals live bundleBits : ℕ)

/-- The fixed native directory of the two signed geometry sorts and both
appended bundle banks. The descriptor stream includes its spare receiver.
The 37 controls and the six-word bundle reader count the real receivers. -/
def frozenPacketDirectories : GeometryDirectories :=
  GeometryDirectories.published (packetBase origin cables cells originals live 37)
    tpl.publicDepth tpl.chunkDepth (cells+1) tpl.chunkLabels.length
    (controlsBase origin cables cells originals live) (Total tpl.publicDepth tpl.chunkDepth) bundleBits

local notation3 (prettyPrint := false) "dirs" => frozenPacketDirectories tpl origin cables originals live bundleBits
local notation "start" => packetBase origin cables cells originals live 37
local notation3 (prettyPrint := false) "ordinary" =>
  TerminalCells.signedGridOutputCount cables cells originals live 37 (Total tpl.publicDepth tpl.chunkDepth)

/-- All five bases are positions in the one fixed output of the signed
terminal. The two bundle arrays follow the ordinary emitter consecutively. -/
theorem frozenPacketDirectories_locations :
    (dirs).sorted=descriptorBank start tpl.publicDepth ∧ (dirs).padded=2^tpl.chunkDepth ∧
    (dirs).stops=cells+1+3*tpl.chunkLabels.length ∧ (dirs).bundlePayload=origin+ordinary ∧
    (dirs).bundleInverse=origin+ordinary+2^bundleBits := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩ <;>
    dsimp only [frozenPacketDirectories,GeometryDirectories.published,TerminalCells.signedGridOutputCount,
      controlsBase,bases,count] <;> omega

/-- The raw ordinal of each of the two sort markers has the exact rank-bank
address consumed by the native task. The rank of a spare-cell marker is not
used by any of the real receivers. -/
theorem frozenPacketDirectories_markers (c : Fin cells) :
    let room := tpl.sort_rooms.2.1
    (dirs).sorted+(dirs).padded+c.val = descriptorBank start tpl.publicDepth+2^tpl.chunkDepth+
      (Markers.start room c.castSucc).val ∧
    (dirs).sorted+(dirs).padded+((dirs).stops+c.val)=descriptorBank start tpl.publicDepth+2^tpl.chunkDepth+
      (Markers.stop room c.castSucc).val ∧ (dirs).stops+cells≤(dirs).padded := by
  intro room
  obtain ⟨first,last,fit⟩ := GeometryDirectories.published_markers start tpl.publicDepth
    (controlsBase origin cables cells originals live) (Total tpl.publicDepth tpl.chunkDepth) bundleBits c.castSucc room
  exact ⟨first,last,(Nat.add_le_add_left (Nat.le_succ _) _).trans fit⟩

/-- A readback of the physical inverse permutation gives the two bounds used
by the task builder for every real cell. The start and exclusive stop in each
read use the spare-inclusive order of the actual descriptor sort. -/
theorem frozenPacketDirectories_of_inverse (mem : ℕ → ℕ)
    (rank : ∀ i : Fin (2^tpl.chunkDepth),
      mem (descriptorBank start tpl.publicDepth+(2^tpl.chunkDepth+i.val)) < 2^tpl.chunkDepth) :
    (dirs).MarkerBounds cells mem := by
  have h := tpl.sort_rooms.2.1
  rw [CellPacketGeometry.Schema.coords_length] at h
  have span : cells ≤ (dirs).stops ∧ (dirs).stops+cells ≤ (dirs).padded := by
    change cells ≤ cells+1+3*tpl.chunkLabels.length ∧ cells+1+3*tpl.chunkLabels.length+cells ≤ 2^tpl.chunkDepth
    omega
  refine ⟨span,fun c hc => ?_⟩
  let cell : Fin cells := ⟨c,hc⟩
  obtain ⟨a,b,_⟩ := frozenPacketDirectories_markers tpl origin cables originals live bundleBits cell
  change mem ((dirs).sorted+(dirs).padded+cell.val) < (dirs).padded ∧ mem ((dirs).sorted+(dirs).padded+((dirs).stops+cell.val)) < (dirs).padded
  have read (i : Fin (2^tpl.chunkDepth)) :
      mem (descriptorBank start tpl.publicDepth+2^tpl.chunkDepth+i.val) < 2^tpl.chunkDepth :=
    (congrArg mem (Nat.add_assoc (descriptorBank start tpl.publicDepth) (2^tpl.chunkDepth) i.val)).le.trans_lt (rank i)
  rw [a,b]
  exact ⟨read _,read _⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenOpenRoom
section
/-! # The whole receiving-cell scanner fits the selected signed task -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

/-- Both the end of the public geometry and the quota for the receiving
calls precede the reader's measured end address in this layout. -/
theorem Layout.open_limits {t : Layout} {w u v k : ℕ} (high : t.endAddress w u v k < 2^w) :
    t.cube.header.header < 2^w ∧ t.before.limit < 2^w := by
  have after : t.before.limit ≤ t.after.start := by
    change t.before.limit ≤ t.before.limit+3*t.cube.cells+7*t.cube.cells+
      t.p.scratchStride*t.cube.cells+t.p.burstStride*t.cube.cells
    omega
  have before : t.before.start ≤ t.before.limit := by rw [t.before.footprint]; omega
  have fresh : t.after.start ≤ t.after.fresh := by rw [t.after.footprint]; omega
  have endFit : t.tallyBits < 2^w := by
    unfold Layout.endAddress Layout.entry Layout.valuation DiagonalResidueRAM.gateBase at high
    omega
  have localFit : t.after.fresh ≤ t.tallyBits := by
    unfold Layout.tallyBits DiagonalTallyAllocation.AfterTasks.localBase
    omega
  have bound := (after.trans (fresh.trans localFit)).trans_lt endFit
  exact ⟨(t.open_table_order.1.trans (t.open_table_order.2.2.trans before)).trans_lt bound,bound⟩

end RoutingISA.SignedTaskArena

namespace Diagonal

open Branch Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena TeamContraction TeamContraction.ProcessorSlots
open GeometryAdvice CellPacketGeometry CellPacketGeometry.LiveWords Packing.RoutingOutputs PackedHistoryCircuit.Retained
open scoped Classical BorderVNP.Epoch.Cube
set_option maxRecDepth 5200
set_option maxHeartbeats 1800000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    {Entry I O : Type} {slots C : ℕ} (tpl : Template Entry I O slots (C+1))

/-- On the same frozen gate ceiling and static spare-inclusive descriptor
template, the scheduled signed task supplies the real receiving program's
frame, cable endpoints, live-pair and control blocks and both complete
marked original-bundle banks. The only numerical premise from the reader
is its already measured final end address. -/
theorem JointSchedule.frozenSignedTask_openRoom (n l size headerFactor profile ceiling field : ℕ)
    (initial : StartupArena) (dir : Directory.Layout) (u v gates : ℕ) :
    let r := stretch b.ρ n
    let R := b.physical.teamsPred n+1
    let W := b.physical.word n
    let start := CoverScale.initialDepth (Epoch.Cube D) r n
    let T := epochs s.τ n
    let V := CoverScale.sites (Epoch.Cube D) start
    let cables := (boundary S start T).edges+4*(R*V)
    let originals := (epochCopies S)^T*V
    let live := R*V
    let depth := BottomReports.BundleSort.markedDepth C originals
    let ordinary := PackedHistoryCircuit.TerminalCells.signedGridOutputCount cables C originals live 37 (Total tpl.publicDepth tpl.chunkDepth)
    let outputs := ordinary+(2^depth+2^depth)
    let fresh := initial.next+7*dir.candidates
    let dest := Allocation.dest fresh profile ceiling outputs field
    let dirs := SeedPlan.frozenPacketDirectories tpl dest cables originals live depth
    let task := b.frozenSignedTask cube n l size headerFactor initial dir profile ceiling outputs field dirs
    let ptr := bases dest cables C originals
    let ctrl := controlsBase dest cables C originals live
    ( (Epoch.Cube D → Deck (EnrichedOuter.depth S start T+1)) ≃ Fin C ) →
    task.endAddress W u v gates < 2^W →
      task.OpenRoom initial.frame ptr.ends ctrl ptr.livePairs live originals (2^depth) W := by
  intro r R W start T V cables originals live depth ordinary outputs fresh dest dirs task ptr ctrl cellNumber high
  have census : CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)=C :=
    (Fintype.card_congr cellNumber).trans (Fintype.card_fin _)
  have cells : task.cube.cells=C := census
  have edges : task.cube.cables=cables := rfl
  have direct := openRoom_of_appended_banks task initial.frame fresh profile ceiling originals live
    tpl.publicDepth tpl.chunkDepth depth field W tpl.chunkLabels.length
  dsimp only at direct
  rw [cells,edges] at direct
  have low : initial.frame+112 ≤ fresh := by
    dsimp only [fresh,StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
    omega
  have room := Layout.open_limits high
  have head : task.cube.header.header=Allocation.stop fresh profile ceiling outputs field W := rfl
  have stop : Allocation.stop fresh profile ceiling outputs field W < 2^W := head ▸ room.1
  refine direct low head stop rfl rfl (Nat.le_pow_clog (by decide : 1<2) _) ?_ le_rfl room.2
  change C ≤ task.cube.cells
  exact cells.ge

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenDirectoryExtent
section
/-! # Extent of the five directory fields in the signed geometry output -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open CellPacketGeometry LiveWords Packing.RoutingOutputs Retained

/-- The descriptor-bank base, its two size fields, and both appended bundle
bank bases fit within the output extent of the frozen packet. -/
theorem frozenPacketDirectories_extent {E I Orig : Type} {slots cells : ℕ}
    (tpl : Template E I Orig slots (cells+1)) (origin cables originals live bundleBits : ℕ) :
    let dirs := frozenPacketDirectories tpl origin cables originals live bundleBits
    let outputs := TerminalCells.signedGridOutputCount cables cells originals live 37
      (Total tpl.publicDepth tpl.chunkDepth)+(2^bundleBits+2^bundleBits)
    dirs.sorted ≤ origin+outputs ∧ dirs.padded ≤ origin+outputs ∧
      dirs.stops ≤ origin+outputs ∧ dirs.bundlePayload ≤ origin+outputs ∧ dirs.bundleInverse ≤ origin+outputs := by
  dsimp only
  obtain ⟨sorted,padded,stops,payload,inverse⟩ := frozenPacketDirectories_locations tpl origin cables originals live bundleBits
  have packet : packetBase origin cables cells originals live 37+Total tpl.publicDepth tpl.chunkDepth =
      origin+TerminalCells.signedGridOutputCount cables cells originals live 37 (Total tpl.publicDepth tpl.chunkDepth) := payload
  have marker : cells+1+3*tpl.chunkLabels.length ≤ 2^tpl.chunkDepth :=
    (Nat.le_add_right _ (cells+1)).trans (Nat.le_pow_clog (by decide : 1 < 2) _)
  rw [sorted,padded,stops,payload,inverse]
  let ordinary := TerminalCells.signedGridOutputCount cables cells originals live 37 (Total tpl.publicDepth tpl.chunkDepth)
  have extend : origin+ordinary ≤ origin+(ordinary+(2^bundleBits+2^bundleBits)) :=
    Nat.add_le_add_left (Nat.le_add_right _ _) _
  have prim : descriptorBank (packetBase origin cables cells originals live 37) tpl.publicDepth ≤ origin+ordinary := by
    rw [←packet]
    exact Nat.add_le_add_left (Nat.le_add_right _ _) _
  have pad : 2^tpl.chunkDepth ≤ origin+ordinary := by
    rw [←packet]
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  refine ⟨prim.trans extend,pad.trans extend,(marker.trans pad).trans extend,extend,?_⟩
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_right _ _) _) _

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedLocatedWriterRoom
section
/-! # Writer address bounds for the selected seven-word directory and signed packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Packing Packing.RoutingOutputs PackedHistoryCircuit.TerminalCells RoutingISA GeometryAdvice

/-- The appended output word count covers every routing operand, including
the control prefix read on the local dictionary branch. The same frontier
bounds every candidate and its full native cell stride. -/
theorem SelectedRawWriterRoom.located_writer_fields {ar : CubeArena.Layout} {dir : Directory.Layout}
    {w X next profile gates outputs field : ℕ}
    (room : SelectedRawWriterRoom ar dir w X next profile gates outputs field)
    (pack depth : ℕ) (words : outputs=signedGridOutputCount ar.cables ar.cells dir.entries (dir.teams*dir.sites) 37 pack+
      (2^depth+2^depth)) (short : dir.description≤dir.literal) :
    let origin := Allocation.dest (next+7*dir.candidates) profile gates outputs field
    let control := controlsBase origin ar.cables ar.cells dir.entries (dir.teams*dir.sites)
    let table := bases origin ar.cables ar.cells dir.entries
    control+37≤ar.header.header ∧
      Directory.ISA.wordBound (Directory.ISA.placementBound dir table.privatePairs table.livePairs ar.cellStride)<2^w := by
  intro origin control table
  have prefixSize : ar.cables*3+count ar.cables ar.cells dir.entries (dir.teams*dir.sites)+
      (ar.cells+(dir.entries+ar.cells)+37)≤outputs := by
    rw [words]
    unfold signedGridOutputCount
    have positive : 0<(2:ℕ)^depth := by positivity
    omega
  have frontier : control+37≤origin+outputs := by
    dsimp only [control,controlsBase,bases,count] at *
    omega
  have top := congrArg CubeHeaderInstall.Inputs.header room.template
  change ar.header.header=Allocation.stop (next+7*dir.candidates) profile gates outputs field w at top
  refine ⟨frontier.trans ?_,room.placement short prefixSize _ le_rfl⟩
  rw [top]
  change origin+outputs ≤ origin+outputs+_+_
  omega

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPrefixFinishCalibration
section
/-! # The physical directories and word sizes used after the signed calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open GeometryAdvice Packing.RoutingOutputs CellPacketGeometry TerminalCells
open TeamContraction.ProcessorSlots RoutingISA RoutingISA.SignedTaskArena

/-- In the public geometry output the primary descriptor sort follows the
37 scalar controls. Both fit before the routed packet bank, including the
entire padded primary payload. -/
theorem signed_finish_directories (t : Layout) (A : StartupArena)
    (candidates reserve gates originals live p d depth field w chunks : ℕ) :
    let fresh := A.next+7*candidates
    let ordinary := signedGridOutputCount t.cube.cables t.cube.cells originals live 37 (Total p d)
    let outputs := ordinary+(2^depth+2^depth)
    let dest := Allocation.dest fresh reserve gates outputs field
    let ctl := controlsBase dest t.cube.cables t.cube.cells originals live
    let start := packetBase dest t.cube.cables t.cube.cells originals live 37
    let dirs := GeometryDirectories.published start p d (t.cube.cells+1) chunks ctl (Total p d) depth
    t.cube.header.header = Allocation.stop fresh reserve gates outputs field w →
      t.p.sorted = dirs.sorted → t.p.padded = dirs.padded → t.cube.cells ≤ t.p.report.cells →
      t.SparsePlacement A.frame ctl ∧ t.p.sorted+t.p.padded ≤ t.cube.header.packetBase ∧
        ctl+37 ≤ t.cube.header.packetBase := by
  intro fresh ordinary outputs dest ctl start dirs base sorted padded cells
  have frame : A.frame+112 ≤ fresh := by
    dsimp only [fresh,StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
    omega
  have left : fresh ≤ dest := by dsimp only [dest,Allocation.dest,Allocation.temp]; omega
  have lower : dest ≤ ctl := by dsimp only [ctl,controlsBase,bases]; omega
  have low : A.frame+112 ≤ ctl := frame.trans (left.trans lower)
  have row : start=ctl+37 := rfl
  have spread : t.p.sorted=start+(2^p+2^p) ∧ t.p.padded=2^d := ⟨sorted,padded⟩
  have region : start+((2^p+2^p)+(2^d+2^d))=dest+ordinary := by
    dsimp only [ordinary,start,signedGridOutputCount,packetBase,controlsBase,bases,count,Total]
    omega
  have high : dest+ordinary ≤ t.cube.header.header := by
    calc
      dest+ordinary ≤ dest+outputs := Nat.add_le_add_left (Nat.le_add_right ..) _
      _ ≤ t.cube.header.header := by
        rw [base]
        change dest+outputs ≤ dest+outputs+_+_
        omega
  have head : t.cube.header.header ≤ t.cube.header.packetBase := by
    unfold CubeHeaderInstall.Inputs.packetBase; omega
  have bank := t.open_table_order.1
  have split : ctl+37 ≤ t.p.sorted := by rw [spread.1,row]; exact Nat.le_add_right ..
  have full : t.p.sorted+t.p.padded ≤ t.cube.header.header := by
    apply le_trans _ (region.le.trans high)
    rw [spread.1,spread.2]; omega
  have below : ctl+37 ≤ t.cube.header.header := split.trans ((Nat.le_add_right ..).trans full)
  exact ⟨⟨low,(low.trans (Nat.le_add_right ..)).trans split,Or.inl split,below.trans bank,full.trans bank,cells⟩,
    full.trans head,below.trans head⟩

end PackedHistoryCircuit.Retained

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Padding.Banks DiagonalTallyAllocation
open FiniteEvaluator VPVNP.BurstRAM

/-- The physical parameters allocate a full machine word for every count and
exactly the scalar argument width for every cube table. The vertex count seen
by the lookup is bounded by the complete enumeration reserved in this arena. -/
theorem physical_finish_widths (arena : CubeArena.Layout) (dirs : GeometryDirectories)
    (n bundles marked params exponentWidth gadgets w fieldWidth bodyCap frame ctl : ℕ)
    (id : TableEntry arena.n arena.b arena.h arena.K arena.s → ℕ)
    (pub : Arg → Word w) (owner : Fin arena.header.d → ℕ) (team demand : ℕ)
    (data : Data arena.n arena.header.d arena.header.blocks arena.b arena.h arena.K arena.s) :
    let task : Layout := ⟨arena,id,physicalParameters arena dirs n bundles marked params exponentWidth gadgets w fieldWidth bodyCap⟩
    (reportLayout task.before task.after frame ctl params fieldWidth bodyCap arena.stop).countWidth = w ∧
      Tally.argumentWidth arena.n arena.b arena.h arena.K arena.s = task.p.report.cubeWidth ∧
      (gadgetLookup task pub owner team demand data).frame.count ≤ task.p.report.vertices :=
  ⟨rfl,rfl,CubeAllocation.team_count arena data.axis owner team⟩

/-- The high-water word bounds the team number and the report dimension,
including a team with an empty actual vertex enumeration. -/
theorem Layout.finish_word_room (t : Layout) {w u v k : ℕ} (fit : t.endAddress w u v k < 2^w) :
    0 < w ∧ t.dim < 2^w ∧ t.cube.teams < 2^w ∧ t.before.limit < 2^w := by
  have teams : t.cube.teams ≤ t.cube.hostDirectory+2*t.cube.cells := by
    unfold CubeArena.Layout.hostDirectory CubeArena.Layout.pairDirectory CubeArena.Layout.ownerBase; omega
  have before := (teams.trans t.open_table_order.2.1).trans t.open_table_order.2.2
  have extent : t.before.start ≤ t.before.limit := by rw [t.before.footprint]; omega
  have between : t.before.limit ≤ t.after.start := by
    change t.before.limit ≤ t.before.limit+3*t.cube.cells+7*t.cube.cells+
      t.p.scratchStride*t.cube.cells+t.p.burstStride*t.cube.cells
    omega
  have post : t.after.start ≤ t.after.fresh := by rw [t.after.footprint]; omega
  have localBase : t.after.fresh ≤ t.after.localBase := Nat.le_add_right ..
  have one : 1 < 2^w := by
    unfold endAddress entry DiagonalResidueRAM.gateBase at fit
    omega
  have pos : 0 < w := by cases w with | zero => simp at one | succ n => omega
  unfold endAddress entry valuation tallyBits DiagonalResidueRAM.gateBase at fit
  exact ⟨pos,by omega,by omega,by omega⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end
end
