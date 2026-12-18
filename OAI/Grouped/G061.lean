module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G059
public import OAI.Grouped.G047
public import OAI.Fused.W0082
public import OAI.Fused.W0085
public import OAI.Fused.W0057
public import OAI.Grouped.G068
public import OAI.Fused.W0152
public import OAI.Grouped.G064
public import OAI.Fused.W0106
public import OAI.Fused.W0142
public import OAI.Fused.W0156
public import OAI.Grouped.G051
public import OAI.Grouped.G067
public import OAI.Grouped.G060
public import OAI.Fused.W0141
public import OAI.Grouped.G026
public import OAI.Fused.B0364
public import OAI.Compact.P118
public import OAI.Fused.W0094
public import OAI.Grouped.G065
public import OAI.Grouped.G037
public import OAI.Compact.P129
public import OAI.Grouped.G031
public import OAI.Grouped.G066
public import OAI.Grouped.G050
public import OAI.Fused.W0019
public import OAI.Fused.W0118
public import OAI.Grouped.G057
public import OAI.Fused.W0076

@[expose] public section

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalScheduledVisitFinish
section


/-! # Source-sized finish of the actual signed native visits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator Evaluator DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyRAM DiagonalTallyMaterialize BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Physical
open BorderVNP.Cube.Padding.Banks TeamContraction.ProcessorSlots TeamContraction.JointHeader
open TeamContraction.JointHeader.PositiveFields Evaluator.ScheduleClock Crossing
open TeamScales CellPacketGeometry
open scoped Classical

set_option quotPrecheck false

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : Layout) {R : ℕ} (teamCount : a.cube.teams=R+1) (team : Fin a.cube.teams)
    (offsets ctl live ports : ℕ) (owner : Fin a.cube.header.d → ℕ) (demand : ℕ)
    (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)
    (V : SignedPrep.Visits a.id pub mac s m)
    {Site E I Operand P : Type} [Fintype P] [Fintype Operand] {description p d B : ℕ}
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d}
    {recv : Operand → Fin a.cube.cells} {incoming : Operand → ℕ} {assigned : ℕ → ℕ}
local notation3 (prettyPrint := false) "parts" => (argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
local notation3 (prettyPrint := false) "X" => gadgetLookup a pub owner team.val demand A
local notation "head" => (pub 0).val
local notation3 (prettyPrint := false) "ctrl" => a.controlRows team.val head offsets ctl live ports
variable (src : SparseCallInput pub ((argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments).2.1.val.2.2)
    {f : FragmentRows.Layout} {routed : ℕ → ℕ}
    (S : SparseReportSources Site E I P a.cube decl label recv incoming assigned team.val description p d
      a.cube.teams a.p.parameters B src f routed (a.controlRows team.val (pub 0).val offsets ctl live ports)
      (readings ((argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments).1.val.2.2))
local notation3 (prettyPrint := false) "rs" => S.reportRows (team := Fin.cast teamCount team)
local notation3 (prettyPrint := false) "L" => S.layout
local notation3 (prettyPrint := false) "weights" => LocalRow.weightLayout a.cube head A.axis.val
local notation3 (prettyPrint := false) "teams" => LocalRow.teamLayout a.cube R

set_option maxHeartbeats 2100000 in
/-- At any supported return the physical ID scan and both actual sparse report
loops fit their selected phase charges. All counts are derived from the
same concrete task source and the original checked group-owner table. -/
theorem physicalPost_on_scheduled_visits {q : ReportCursor} {banks : CellBanks.Layout} {initialMem : ℕ → ℕ}
    (scheduled : GroupWeights.ScheduleResult weights teams initialMem assigned)
    (image : GroupWeights.PhysicalImage weights initialMem a.cube.header.blocks a.cube.b a.cube.K a.cube.h
      decl label recv incoming) (stored : ∀ i : Fin a.cube.header.d, owner i = assigned ((teams).owners+i.val))
    (X₀ : ℕ) (positive : 0<a.cube.h*a.cube.b) (alphabet : 0<a.cube.header.d)
    (pass : (TeamBudget.Layout.mk (R+1) X₀ (teams).totals).Passes assigned)
    (seed : PreparedReportInput pub V.controls.val.2.2 rs q description)
    (alloc : ReportAllocation a.before a.after banks (L) rs q)
    (deck : CubePacket.WordPrepared X a.id pub V.owned.val.2.2)
    (H : OpenSuffix.Inputs) (openPlace : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (openReady : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (packet : A.packetBase=a.cube.header.packetBase)
    (start : banks.bankStart=a.cube.cellBank) (count : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride)
    (zero : (L).zeroAddr=a.cube.stop) (wpos : 0<w) (dim : (L).parameters+(L).gadgets≤2^w) (width : (L).countWidth≤w)
    (source : ∀ c∈rs, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w)
    (sortedLo : head+112≤(ctrl).sorted) (sortedHi : (ctrl).sorted+(ctrl).padded≤a.cube.header.packetBase)
    (ctlLo : head+112≤ctl) (ctlHi : ctl+37≤a.cube.header.packetBase)
    {u v k : ℕ} (place : a.SparsePlacement head ctl)
    (fit : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (pointer : readings V.reports.val.2.2 (head+92)=ctl)
    (controls : ∀ j : Fin 37, readings V.reports.val.2.2 (ctl+j.val)=a.controls j.val)
    (nc : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).host.count=a.cube.cables)
    (nr : readings V.reports.val.2.2 (head+9)≤a.cube.maxRows) (cc : readings V.reports.val.2.2 (head+11)=a.cube.cells)
    (space : a.endAddress w u v k<2^w)
    (production : ProducedRoster a ctrl (readings (parts).1.val.2.2) S.places S.geometry S.extra src)
    {reserve axes groups hdrCap subt : ℕ} (startup : StartupArena)
    (fields : PositiveFields reserve axes groups hdrCap a.cube.teams a.dim subt)
    (initial : HeaderSeed a fields pub (rawAddress startup reserve axes groups hdrCap) team.val V.arguments.val.2.2)
    (headEq : head=startup.frame) (layout : (L).parameters=a.p.parameters ∧ (L).gadgets=a.p.report.gadgets)
    (vertices : (X).frame.count ≤ a.p.report.vertices)
    (digits : argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s ≤ a.p.report.cubeWidth)
    (ids : ∀ i,a.id (((X).visits i).entry demand)<(L).gadgets)
    (header : startup.header=PositiveFields.width reserve axes groups hdrCap a.cube.teams a.dim subt)
    (position : startup.next≤a.cube.header.header) (teamFit : a.cube.teams<2^w) (subtWidth : subt≤w)
    (call : Returns callOwnedCells pub mac V.arguments.val.2.1 V.arguments.val.2.2)
    (z : Returns (finishExpansion signedOccurrences) pub mac call.val.2.1 call.val.2.2)
    {batch length logPower readerTicks : ℕ} {α ξ : ℝ}
    (windows : a.FinishWindows batch w p d B X₀
      ⌈publicWork (a.cube.n+1) α batch length a.cube.teams⌉₊
      ⌈localWork (a.cube.n+1) logPower α ξ batch length a.cube.teams⌉₊ readerTicks) :
    let P₀ := ⌈publicWork (a.cube.n+1) α batch length a.cube.teams⌉₊
    let L₀ := ⌈localWork (a.cube.n+1) logPower α ξ batch length a.cube.teams⌉₊
    let W := argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
    let F := cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s W
    let H₀ := TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
    Nonempty (PinStart.PhysicalPost (d:=a.dim) (width:=subt) team a P₀ L₀ F H₀
      pub mac call.val.2.1 call.val.2.2 z) := by
  intro P₀ L₀ W F H₀
  let units := (a.cube.header.d^(a.cube.n+1))^2+X₀+1
  let powers := a.cube.teams*(a.p.parameters*B)
  obtain ⟨_,_,_,_,clock⟩ := finish_on_supported_visits a team offsets ctl live ports owner demand A V
    seed alloc deck H openPlace openReady packet start count stride zero wpos dim width source sortedLo sortedHi ctlLo ctlHi
    place fit pointer controls nc nr cc space S.places S.geometry S.extra ⟨src,production⟩ startup fields initial
    headEq layout vertices digits ids header position teamFit subtWidth call z
  have measured := S.finish_sizes (team:=Fin.cast teamCount team)
  let bits := (reportReturnEquiv seed mac V.controls.val.2.1).symm V.reports
  let tape := fun i => if h : i<(reportBits rs).length then bits ⟨i,h⟩ else false
  have same : teamWeighted (cellsOfTape rs bits)=teamWeighted rs := by
    change ((tapeCells tape 0 rs).map _).sum=_
    rw [tape_map tape (fun c => weightedCopies c.bundles) (fun c j => by simp [ReportCell.withTape,weightedCopies]) rs 0]
    rfl
  have nvisit := gadgetLookup_visited_le a pub owner R (Fin.cast teamCount team) demand A initialMem assigned
    scheduled image stored X₀ positive alphabet pass
  exact (clock (2^p+2^d) powers units (by simpa only [cellsOfTape,tapeCells_length] using measured.1)
    (same.le.trans measured.2) (Nat.succ_pos _)
    (nvisit.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))).2 P₀ L₀ windows.sorts windows.powers windows.units

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Fused.W0166
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalRegisteredWriterFacts
section
/-! # The writer certificate on the exact registered source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.Evaluator.SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment JointHeader PackedHistoryCircuit LocalRow Crossing
open DiagonalTallyPacketEmit FiniteEvaluator
open scoped BigOperators

variable {R r t d link inner n w volume : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (task : SignedTaskArena.Layout)
    (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame receivingBase : ℕ) (owner : ℕ → Fin (R+1)) (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)
    {I : Type*} [Fintype I] (host : I → Fin task.cube.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {dim : ℕ} {P A : Type*} {bits : P → ℕ} [Fintype A] (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
    (label : Fin task.cube.cells → Label (task.cube.n+1) task.cube.header.d) (recv : A → Fin task.cube.cells) (amount : A → ℕ)

set_option quotPrecheck false
local notation "ar" => task.cube
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1))
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "grp" => declaredTeam ar decl label recv amount R
local notation3 (prettyPrint := false) "own" => greedyOwner R task.cube.b task.cube.s label recv amount
local notation "count" => (D.directory pp lp).length
local notation "total" => count+task.cube.header.d.choose 2
local notation "X" => HeaderExterior skeleton header
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

variable (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header)
local notation3 (prettyPrint := false) "back" => (HeaderExterior.changeLayout skeleton wire same header).symm


set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

local notation3 (prettyPrint := false) "atSite(" x "," u ")" => CandidateSite («X»:=volume) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin (Subtype.val x) (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount
variable {G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
  pub mac reg mem host key sizes N cell label recv amount wire same}

/-- The writer returned by the selected lookup has the publication frame's
directory, both placements, owner map, group map and pin addresses. -/
theorem PreparationFrame.SelectedLookupSites.returnedSiteWriters
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence) (x : HeaderExterior wire header) (u : Fin (R+1)) :
    ReturnedWriters task.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner decl F.group
      (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)) (chosen.returnedSite x u).receipt.history := by
  have p := chosen.projection
  rw [p.directory,p.privatePairs,p.livePairs,p.owned,p.groupNumber,p.input,p.column,p.reference]
  exact (chosen.returnedSite x u).receipt.done

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPinnedSparseReportSource
section
/-! # A saved physical argument source on the particular attained public owner schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory

open TeamContraction BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w : ℕ} (a : SignedTaskArena.Layout)
    (id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix id)

local notation3 (prettyPrint := false) "pub" => (U agent).pub
local notation3 (prettyPrint := false) "frame" => ((U agent).pub 0).val
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local notation3 (prettyPrint := false) "v" => PinStart.visits id U p
local notation3 (prettyPrint := false) "orig" => (v).reports.val.2.2
local notation3 (prettyPrint := false) "buf" => (v).controls.val.2.2
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 orig).symm (v).arguments
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame frame (readings orig)

variable {fit : (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2)).Fits w
      (readings (PinStart.visits id U p).reports.val.2.2)}
    {cells : a.fragments.cells=(FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2)).cells}
    (e : SparseEmission a (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2))
      (PinStart.visits id U p).reports.val.2.2 fit cells)
    {offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool} (dir : Packing.Directory.Layout)
set_option quotPrecheck false
local notation "R" => a.controlRows agent.val frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before raw (R).cells
local notation "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) (Fin dir.entries) (a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2))
        (PinStart.visits id U p).reports.val.2.2 data i.val)
local notation "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local notation "field" => SparseEmission.globalCells (team:=agent.val) («frame»:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local notation "os" => fun i => field (idx i)
local notation "sl" => batchLayout a frame ctl num
local notation "task" => fun i => ((os) i).typed sl (src i).typed
local notation "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

variable {E I P A : Type} [Fintype P] [Fintype A] {wp wd copies H B : ℕ}
    (D : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (incoming : A → ℕ) (assigned : ℕ → ℕ)
    {J : ℕ} (L : ReportLayout) (home : Fin J → Fin a.cube.cells) (payload : Fin J → ReportBundle)
    (eb supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin L.gadgets → Fin L.countWidth → Bool)
    {q : ReportCursor}
local notation "baseRow" => sourceCell L home payload eb supply privateWidth digits
local notation "baseReports" => sourceCells L home payload agent.val ((R).owner raw) eb supply privateWidth digits
variable (seed : PreparedReportInput ((U agent).pub) (PinStart.visits id U p).controls.val.2.2
    (sourceCells L home payload agent.val ((a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports).owner
      (readings e.output)) eb supply privateWidth digits) q dir.description)
local notation "tape" => seed.returnedTape (v).reports
local notation "position" => returnedTapePosition R raw baseReports
local notation "atReported" => fun c : ℕ => (baseRow c).withTape tape (position c)
local notation "sample" => fun c : Fin a.cube.cells => (atReported) c.val
local notation "actualReports" => ((assignedReportReturnEquiv seed mac (v).controls.val.2.1).symm (v).reports).val
local notation "physOwner" => greedyOwner teams a.cube.b a.cube.s label recv incoming

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 5200 in
/-- Bind the native sparse input to the owner array selected by this actual
public weight run. The pre-scan records and original marks use only the genuine
physical grouping. The report and argument share a source with the caller's
previously recovered private-cell roster. -/
theorem SparseEmission.sourcesOnScheduledPrefix
    (native : PinStart.SparseSource id U p)
    (roster : ProducedRoster a R raw patch.placed patch.geometry patch.extra native.source)
    (owned : native.source.owned=os) (tasks : native.source.tasks=task)
    (facts : ReachedReportCells (n:=n) e patch row dir.description) (address : patch.built=(stages).2.1.val.2.2)
    {profile : ℕ → ℕ} {group : Fin a.cube.header.d → Fin (teams+1)}
    {family : TeamRows.Returns (Fin (teams+1)) a.cube w} {rowBits : Symbols a.cube.header.d → List Bool}
    {assignment : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) physOwner}
    (observed : ObservedOwned a.cube D group family physOwner rowBits assignment)
    (schedule : GroupWeights.ScheduleResult (LocalRow.weightLayout a.cube frame D.1.val) (LocalRow.teamLayout a.cube teams) profile assigned)
    (image : GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube frame D.1.val) profile
      a.cube.header.blocks a.cube.b a.cube.K a.cube.h D label recv incoming)
    {headerBits : ℕ} (header : Fin J → Packing.BottomReports.BundleHeader)
    (room : a.OpenRoom frame offsets ctl live ports J (2^headerBits) w)
    (place : OpenSuffix.Placement (a.openInputs agent.val frame offsets ctl live ports J headerBits home header)
      a.cube a.before frame (readings (v).owned.val.2.2))
    (ready : OpenSuffix.Ready (a.openInputs agent.val frame offsets ctl live ports J headerBits home header)
      frame (readings (v).owned.val.2.2) w)
    (ptr : readings orig (frame+92)=ctl)
    (ownerWord : ∀ c : Fin a.cube.cells, readings (v).owned.val.2.2 (a.cube.hostDirectory+2*c.val)=
      ((physOwner) assignment.1 (label c (chosen a.cube.b a.cube.s assignment.1))).val)
    {z ns ne np nc : ℕ} {bits : P → ℕ} (N : Network z P bits) (host : N.Site → Fin a.cube.cells)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (ord : N.CrossingEdge host ≃ Fin nc)
    (cables : CableRows N host edge port (f).host (readings orig))
    (pp lp : ℕ → ℕ × ℕ)
    (physicalRows : (List.range (f).count).map ((f).row (readings orig))=dir.directory pp lp)
    (located : RowLocations (dir.directory pp lp) (Fin.val : Fin a.cube.cells → ℕ) recv incoming)
    (boxRows : dir.OriginalBoxRows pp (fun c : Fin a.cube.cells => patch.placed c.val))
    (bundleEntry : Fin J ↪ Fin dir.entries) (sentTo : ∀ j, (pp (bundleEntry j).val).1=(home j).val)
    (literal : 0<dir.literal/2) (descriptionFits : dir.description≤dir.literal/2)
    (pairBound : ∀ pair, load (cablePair ord (crossSrc N host) (crossDst N host) label)
      (crossWidth N host ∘ ord.symm) pair ≤ a.cube.header.blocks*(a.cube.h*a.cube.b))
    (template : LiveWords.Template E I (Fin dir.entries) ns (a.cube.cells+1))
    (site : Fin ns → Fin (a.cube.cells+1)) (arg : E → ℕ) (emit : Fin ns → I → ℕ)
    (shape : TypedBatch.SourceFootprint (fun c => patch.placed c.val) (template.directory site arg emit))
    (pubRoom : (a.cube.cells+1)+template.atoms.length+(a.cube.cells+1) ≤ 2^wp)
    (descRoom : (a.cube.cells+1)+(Schema.coords template.chunkLabels.length).length+(a.cube.cells+1) ≤ 2^wd)
    (counts : ∀ c : Fin a.cube.cells, (patch.placed c.val).reports.length=L.gadgets)
    (fieldDigits : ∀ c : Fin a.cube.cells, ∀ g ∈ (patch.placed c.val).reports, g.length=L.countWidth)
    (body : ∀ c < (R).cells, (R).owner raw c=(R).team → ∀ j,
      (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors j)).length ≤ dir.description)
    (tailTable : a.before.tailWidths=L.tailWidths)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter frame ctl D.1) L baseReports q)
    (emitExtras : patch.extra=seedExtras (visitedReportRows R raw baseRow) q)
    (sourceMarks : ((c : {c : Fin a.cube.cells // (group (label c D.1)).val=agent.val}) × UsePositions (((sample) c.val).bundles)) ↪
      Diagonal.CellEntries.PowerSlot (Fin copies) (Fin H) B) :
    ∃ S : SparseReportSources (Fin dir.entries) E I P a.cube D label recv incoming assigned agent.val dir.description
      wp wd copies H B native.source f (readings orig) R raw,
      ProducedRoster a R raw S.places S.geometry S.extra native.source ∧
      PreparedReportInput pub buf (S.reportRows (team:=agent)) q dir.description ∧
      S.LocalReadback (team:=agent) patch.geometry patch.placed patch.extra field (sample) baseReports actualReports := by
  have axis : chosen a.cube.b a.cube.s assignment.1=D.1 := congrArg Prod.fst observed.observed.1
  have source (c : Fin a.cube.cells) : readings (v).owned.val.2.2 (a.cube.hostDirectory+2*c.val)=(group (label c D.1)).val := by
    rw [ownerWord c,axis,observed.allocation]
  have real := (v).scheduledOwners_at_emission a home header label recv incoming observed schedule image
    room place ready seed alloc e ptr source
  have legal : passesLengths a.cube.b a.cube.s assignment.1 D := (passesLengths_iff ..).mpr observed.observed.1.symm
  have scheduleOwner : scheduledCellOwner a.cube D label assigned=(fun c => (group (label c D.1)).val) := by
    funext c
    exact (greedyOwner_stored schedule assignment.1 legal label recv incoming image (label c D.1)).trans
      (congrArg (fun h => (h (label c D.1)).val) observed.allocation)
  have marks : ((c : {c : Fin a.cube.cells // scheduledCellOwner a.cube D label assigned c=agent.val}) × UsePositions (((sample) c.val).bundles)) ↪
      Diagonal.CellEntries.PowerSlot (Fin copies) (Fin H) B := scheduleOwner ▸ sourceMarks
  obtain ⟨S,scanned,prepared⟩ := SparseReportSources.reachedFromRoster id U p e dir patch row D label recv incoming assigned
    L home payload eb supply privateWidth digits tape position seed rfl facts address N host edge port ord cables pp lp physicalRows
    located boxRows bundleEntry sentTo literal descriptionFits pairBound template site arg emit shape pubRoom descRoom counts fieldDigits
    body real rfl tailTable alloc emitExtras marks native roster owned tasks
  exact ⟨S,SparseReportSources.LocalReadback.returnedRoster S patch.placed patch.geometry patch.extra field baseRow seed (v).reports
    (visitedReportRows_scan R raw baseRow).symm roster prepared scanned⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedArgumentWindow
section
/-! # The clock and the private report roster on the same attained schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory

open TeamContraction BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w : ℕ} (a : SignedTaskArena.Layout)
    (id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix id)

local notation3 (prettyPrint := false) "pub" => (U agent).pub
local notation3 (prettyPrint := false) "frame" => ((U agent).pub 0).val
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local notation3 (prettyPrint := false) "v" => PinStart.visits id U p
local notation3 (prettyPrint := false) "orig" => (v).reports.val.2.2
local notation3 (prettyPrint := false) "buf" => (v).controls.val.2.2
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 orig).symm (v).arguments
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame frame (readings orig)

variable {fit : (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2)).Fits w
      (readings (PinStart.visits id U p).reports.val.2.2)}
    {cells : a.fragments.cells=(FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2)).cells}
    (e : SparseEmission a (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2))
      (PinStart.visits id U p).reports.val.2.2 fit cells)
    {offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool} (dir : Packing.Directory.Layout)
set_option quotPrecheck false
local notation "R" => a.controlRows agent.val frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before raw (R).cells
local notation "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) (Fin dir.entries) (a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2))
        (PinStart.visits id U p).reports.val.2.2 data i.val)
local notation "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local notation "field" => SparseEmission.globalCells (team:=agent.val) («frame»:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local notation "os" => fun i => field (idx i)
local notation "sl" => batchLayout a frame ctl num
local notation "task" => fun i => ((os) i).typed sl (src i).typed
local notation "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

variable {E I P A : Type} [Fintype P] [Fintype A] {wp wd copies H B : ℕ}
    (D : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (incoming : A → ℕ) (assigned : ℕ → ℕ)
    {J : ℕ} (L : ReportLayout) (home : Fin J → Fin a.cube.cells) (payload : Fin J → ReportBundle)
    (eb supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin L.gadgets → Fin L.countWidth → Bool)
    {q : ReportCursor}
local notation "baseRow" => sourceCell L home payload eb supply privateWidth digits
local notation "baseReports" => sourceCells L home payload agent.val ((R).owner raw) eb supply privateWidth digits
variable (seed : PreparedReportInput ((U agent).pub) (PinStart.visits id U p).controls.val.2.2
    (sourceCells L home payload agent.val ((a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports).owner
      (readings e.output)) eb supply privateWidth digits) q dir.description)
local notation "tape" => seed.returnedTape (v).reports
local notation "position" => returnedTapePosition R raw baseReports
local notation "atReported" => fun c : ℕ => (baseRow c).withTape tape (position c)
local notation "sample" => fun c : Fin a.cube.cells => (atReported) c.val
local notation "actualReports" => ((assignedReportReturnEquiv seed mac (v).controls.val.2.1).symm (v).reports).val
local notation "physOwner" => greedyOwner teams a.cube.b a.cube.s label recv incoming

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5500 in
/-- Physical data saved when the signed arguments were produced on this very
prefix. Its packet, source rows and original marks are independent of the RAM
word array subsequently used to charge their public ownership schedule. -/
structure SparseEmission.IssuedReportData where
  /-- The sparse input retained from this actual argument prefix. -/
  native : PinStart.SparseSource id U p
  /-- The source compiler's original placed cells on this very input. -/
  roster : ProducedRoster a R raw patch.placed patch.geometry patch.extra native.source
  /-- Exact compressed inputs of the compact producer. -/
  owned : native.source.owned=os
  /-- Exact tasks submitted to the native dispatcher. -/
  tasks : native.source.tasks=task
  /-- Order, range, layout and private bounds of the emitted cell packets. -/
  facts : ReachedReportCells (n:=n) e patch row dir.description
  /-- The patched word image at the true typed-arguments cut. -/
  address : patch.built=(stages).2.1.val.2.2
  /-- Original observed processor of each frozen group. -/
  group : Fin a.cube.header.d → Fin (teams+1)
  /-- Native family of all owned-group program returns. -/
  family : TeamRows.Returns (Fin (teams+1)) a.cube w
  /-- The symbols shared by the physical processor histories. -/
  rowBits : Symbols a.cube.header.d → List Bool
  /-- The actual selected route and its source-side observations. -/
  assignment : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) physOwner
  /-- That route has the observed declaration, group owners and tape lengths. -/
  observed : ObservedOwned a.cube D group family physOwner rowBits assignment
  /-- Bit width of the report's physically opened source header. -/
  headerBits : ℕ
  /-- The header of each original bundled source. -/
  header : Fin J → Packing.BottomReports.BundleHeader
  /-- The opened controls and report array fit the selected native arena. -/
  room : a.OpenRoom frame offsets ctl live ports J (2^headerBits) w
  /-- Authentic control placement before the returned reports. -/
  place : OpenSuffix.Placement (a.openInputs agent.val frame offsets ctl live ports J headerBits home header)
    a.cube a.before frame (readings (v).owned.val.2.2)
  /-- Physical opened input at the owned program return. -/
  ready : OpenSuffix.Ready (a.openInputs agent.val frame offsets ctl live ports J headerBits home header)
    frame (readings (v).owned.val.2.2) w
  /-- Published control pointer read by the sparse emitter. -/
  pointer : readings orig (frame+92)=ctl
  /-- Owner numbers read from the pinned host, before the sparse compiler runs. -/
  ownerWord : ∀ c : Fin a.cube.cells, readings (v).owned.val.2.2 (a.cube.hostDirectory+2*c.val)=
    ((physOwner) assignment.1 (label c (chosen a.cube.b a.cube.s assignment.1))).val
  /-- Dimension of the actual sewn network. -/
  dim : ℕ
  /-- Number of static public geometry slots. -/
  sites : ℕ
  /-- Range of the supplied edge numbering. -/
  edges : ℕ
  /-- Range of the supplied port numbering. -/
  portCount : ℕ
  /-- Number of crossing cables in the allocated order. -/
  crossings : ℕ
  /-- Native bit width at each port. -/
  bits : P → ℕ
  /-- The network underlying the transmitted rows. -/
  network : Network dim P bits
  /-- Cell containing each site. -/
  host : network.Site → Fin a.cube.cells
  /-- The physical index of each edge. -/
  edge : network.Edge ↪ Fin edges
  /-- The physical index of each port. -/
  port : P ↪ Fin portCount
  /-- Stable enumeration of crossing cables. -/
  order : network.CrossingEdge host ≃ Fin crossings
  /-- The native cable rows represent the same numbered network. -/
  cables : CableRows network host edge port (f).host (readings orig)
  /-- Original private-entry placement read by the native directory. -/
  privatePlacement : ℕ → ℕ × ℕ
  /-- Live-entry placement read by the same directory. -/
  livePlacement : ℕ → ℕ × ℕ
  /-- The serialized physical raw rows of the fragment emitter. -/
  physicalRows : (List.range (f).count).map ((f).row (readings orig))=dir.directory privatePlacement livePlacement
  /-- Every transmitted bit has its real target and width in the directory. -/
  locations : RowLocations (dir.directory privatePlacement livePlacement) (Fin.val : Fin a.cube.cells → ℕ) recv incoming
  /-- Distinct hidden boxes occupy distinct original input entries. -/
  boxRows : dir.OriginalBoxRows privatePlacement (fun c : Fin a.cube.cells => patch.placed c.val)
  /-- The original source ordinal of each reported bundle. -/
  bundleEntry : Fin J ↪ Fin dir.entries
  /-- A source bundle is delivered to the cell housing its actual site. -/
  sentTo : ∀ j, (privatePlacement (bundleEntry j).val).1=(home j).val
  /-- Positive literal capacity in the transmitted private input. -/
  literal : 0<dir.literal/2
  /-- Original descriptions fit their literal slot. -/
  descriptionFits : dir.description≤dir.literal/2
  /-- Crossing bits fit each selected block of the true host group pair. -/
  pairBound : ∀ pair, load (cablePair order (crossSrc network host) (crossDst network host) label)
    (crossWidth network host ∘ order.symm) pair≤a.cube.header.blocks*(a.cube.h*a.cube.b)
  /-- The real public template, including its physically allocated spare row. -/
  template : LiveWords.Template E I (Fin dir.entries) sites (a.cube.cells+1)
  /-- Cell location of each native public template slot. -/
  site : Fin sites → Fin (a.cube.cells+1)
  /-- Actual values of ordinary geometry parameters. -/
  arg : E → ℕ
  /-- Values of the emitted static operands. -/
  emit : Fin sites → I → ℕ
  /-- Source packets agree with the complete published template. -/
  shape : TypedBatch.SourceFootprint (fun c => patch.placed c.val) (template.directory site arg emit)
  /-- Both sentinels and the full public word sort fit this depth. -/
  publicRoom : (a.cube.cells+1)+template.atoms.length+(a.cube.cells+1)≤2^wp
  /-- Both sentinels and all geometry descriptors fit their sort depth. -/
  descriptorRoom : (a.cube.cells+1)+(Schema.coords template.chunkLabels.length).length+(a.cube.cells+1)≤2^wd
  /-- Every cell has the declared gadget count vector. -/
  counts : ∀ c : Fin a.cube.cells, (patch.placed c.val).reports.length=L.gadgets
  /-- Its published count fields have the native width. -/
  digitsFit : ∀ c : Fin a.cube.cells, ∀ g ∈ (patch.placed c.val).reports, g.length=L.countWidth
  /-- Original box descriptions fit the submitted source rows. -/
  body : ∀ c < (R).cells, (R).owner raw c=(R).team → ∀ j,
    (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors j)).length≤dir.description
  /-- Sparse and report programs address the same tail-width table. -/
  tailTable : a.before.tailWidths=L.tailWidths
  /-- Native pre-scan allocation on the physical original rows. -/
  allocation : ReportAllocation a.before a.after (a.cube.cellWriter frame ctl D.1) L baseReports q
  /-- Exact supplemental records emitted from these original report sources. -/
  extras : patch.extra=seedExtras (visitedReportRows R raw baseRow) q
  /-- Each use on an original selected cell belongs to its unique marked power slot. -/
  marks : ((c : {c : Fin a.cube.cells // (group (label c D.1)).val=agent.val}) × UsePositions
    (((baseRow c.val.val).withTape (seed.returnedTape (PinStart.visits id U p).reports) (position c.val.val)).bundles)) ↪
      Diagonal.CellEntries.PowerSlot (Fin copies) (Fin H) B

variable {X budget : ℕ}
    (issued : SparseEmission.IssuedReportData (E:=E) (I:=I) (P:=P) (wp:=wp) (wd:=wd) (copies:=copies) (H:=H) (B:=B)
      a id U p e dir patch row D label recv incoming L home payload eb supply privateWidth digits seed)
    (published : PinStart.PublishedArgumentWindow a id U p D label recv incoming X dir.description wp wd copies H B
      (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2))
      (a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports) (readings e.output) budget)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5200 in
/-- The funded receipt on the fixed published grouping, fixed public owner RAM,
and fixed saved sparse source. Their other readbacks remain available directly. -/
theorem _root_.OAI.Computability.BorderVNP.RoutingISA.Evaluator.PinStart.issued_argument_at_publication :
    ∃ S : SparseReportSources (Fin dir.entries) E I P a.cube D label recv incoming published.assigned agent.val dir.description
        wp wd copies H B issued.native.source f (readings orig) R raw,
      ProducedRoster a R raw S.places S.geometry S.extra issued.native.source ∧
      PreparedReportInput pub buf (S.reportRows (team:=agent)) q dir.description ∧
      S.LocalReadback (team:=agent) patch.geometry patch.placed patch.extra field (sample) baseReports actualReports ∧
      traceCost (PinStart.afterRoute id U p).val.1+
        privateDirectoryTicks pub (PinStart.afterRoute id U p).val.2.2≤budget := by
  obtain ⟨S,roster,prepared,source⟩ := SparseEmission.sourcesOnScheduledPrefix a id U p e dir patch row D label recv incoming
    published.assigned L home payload eb supply privateWidth digits seed issued.native issued.roster issued.owned issued.tasks
    issued.facts issued.address issued.observed published.scheduled published.image issued.header issued.room issued.place
    issued.ready issued.pointer issued.ownerWord issued.network issued.host issued.edge issued.port issued.order issued.cables
    issued.privatePlacement issued.livePlacement issued.physicalRows issued.locations issued.boxRows issued.bundleEntry
    issued.sentTo issued.literal issued.descriptionFits issued.pairBound issued.template issued.site issued.arg issued.emit
    issued.shape issued.publicRoom issued.descriptorRoom issued.counts issued.digitsFit issued.body issued.tailTable
    issued.allocation issued.extras issued.marks
  exact ⟨S,roster,prepared,source,published.charge (Fin dir.entries) E I P issued.native S roster q prepared⟩

include issued published in
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5200 in
/-- The schedule, sparse packet, report assignment and argument cost belong to
one reached branch of the pinned native computation. -/
theorem _root_.OAI.Computability.BorderVNP.RoutingISA.Evaluator.PinStart.issued_argument_on_pinned_prefix :
    ∃ prof assigned : ℕ → ℕ, ∃ native : PinStart.SparseSource id U p,
      ∃ S : SparseReportSources (Fin dir.entries) E I P a.cube D label recv incoming assigned agent.val dir.description
        wp wd copies H B native.source f (readings orig) R raw,
        GroupWeights.ScheduleResult (LocalRow.weightLayout a.cube frame D.1.val) (LocalRow.teamLayout a.cube teams) prof assigned ∧
        GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube frame D.1.val) prof a.cube.header.blocks
          a.cube.b a.cube.K a.cube.h D label recv incoming ∧
        (TeamBudget.Layout.mk (teams+1) X a.cube.teamTotals).Passes assigned ∧
        ProducedRoster a R raw S.places S.geometry S.extra native.source ∧
        PreparedReportInput pub buf (S.reportRows (team:=agent)) q dir.description ∧
        S.LocalReadback (team:=agent) patch.geometry patch.placed patch.extra field (sample) baseReports actualReports ∧
        traceCost (PinStart.afterRoute id U p).val.1+
          privateDirectoryTicks pub (PinStart.afterRoute id U p).val.2.2≤budget := by
  obtain ⟨S,roster,prepared,source,cost⟩ := PinStart.issued_argument_at_publication a id U p e dir patch row D label recv
    incoming L home payload eb supply privateWidth digits seed issued published
  exact ⟨published.profile,published.assigned,issued.native,S,published.scheduled,published.image,published.pass,roster,
    prepared,source,cost⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEmittedReportTransport
section
/-! # Relabelling the report issued on one actual argument prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder
open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory
open TeamContraction BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w : ℕ} (a : SignedTaskArena.Layout)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) (u : Fin (teams+1)) (p : (U u).Prefix a.id)
    (dir : Packing.Directory.Layout) (offsets ctl live ports : ℕ) (E I P A : Type)
    [Fintype P] [Fintype A] (wp wd B J : ℕ)

set_option quotPrecheck false
local notation3 (prettyPrint := false) "vis" => PinStart.visits a.id U p
local notation3 (prettyPrint := false) "orig" => (vis).reports.val.2.2
local notation3 (prettyPrint := false) "fr" => FragmentRows.Layout.fromFrame ((U u).pub 0).val (readings orig)
local notation3 (prettyPrint := false) "scan" => a.controlRows u.val ((U u).pub 0).val offsets ctl live ports
local notation3 (prettyPrint := false) "stages" =>
  (argumentVisitsEquiv (U u).pub (CompactMachine.install SparseExterior.driver n (U u).routines)
    (vis).reports.val.2.1 orig).symm (vis).arguments

/-- The report issuer's actual emitter and its dependent operands, including the
original report seed and the roster returned at that emitter's argument cut. -/
structure EmittedReport where
  /-- The returned memory fits the fragment layout decoded from its own controls. -/
  fit : (fr).Fits w (readings orig)
  /-- The decoded layout has exactly the cells reserved by the signed arena. -/
  cells : a.fragments.cells=(fr).cells
  /-- The actual emitter and bucket program on the returned reports. -/
  emission : SparseEmission a fr orig fit cells
  /-- Physical bit function read to build the sparse cell rows. -/
  data : ℕ → ℕ → Bool
  /-- The placed cells and packet bodies installed by this emitter. -/
  patch : SparsePatch (w:=w) (Fin dir.entries) scan (readings emission.output)
  /-- Original cell inputs in the native compressed order. -/
  row : (i : Fin ((scan).toLayout.before (readings emission.output) a.cube.cells)) →
    SparseCell a fr orig data i.val
  /-- Lengths of the rows in the original public declaration. -/
  declaration : LengthDeclaration a.cube.n a.cube.header.d
  /-- The group labels of the original physical cells. -/
  label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d
  /-- Receiving cell for each physical incidence. -/
  recv : A → Fin a.cube.cells
  /-- Width of each incoming incidence. -/
  incoming : A → ℕ
  /-- Layout in which the original reports were formed. -/
  layout : ReportLayout
  /-- The receiving cell of each input bundle. -/
  home : Fin J → Fin a.cube.cells
  /-- The original bundles in source order. -/
  payload : Fin J → ReportBundle
  /-- The external bits counted at each source cell. -/
  external : ℕ → ℕ
  /-- The supplied bits counted at each source cell. -/
  supply : ℕ → ℕ
  /-- Width of the private argument at each source cell. -/
  privateWidth : ℕ → ℕ
  /-- Scalar report bits indexed by their original positions. -/
  digits : ℕ → Fin layout.gadgets → Fin layout.countWidth → Bool
  /-- The cursor used to open the original report tape. -/
  cursor : ReportCursor
  /-- The tape seed on the exact owned cell list scanned by the emitter. -/
  seed : PreparedReportInput (U u).pub (vis).controls.val.2.2
    (sourceCells layout home payload u.val ((scan).owner (readings emission.output)) external supply privateWidth digits)
    cursor dir.description
  /-- The input returned by the native sparse argument builder. -/
  launch : SparseEmission.NativeInputAt (team:=u.val) (frame:=((U u).pub 0).val) (offsets:=offsets) (ctl:=ctl)
    (live:=live) (ports:=ports) a.id U p emission patch row dir.description
  /-- The physical report assembled for that same input. -/
  issued : SparseEmission.IssuedReportData (E:=E) (I:=I) (P:=P) (wp:=wp) (wd:=wd) (copies:=a.cube.teams)
    (H:=a.p.parameters) (B:=B) a a.id U p emission dir patch row declaration label recv incoming
    layout home payload external supply privateWidth digits seed
  /-- Issuer and argument builder observed exactly the same native source. -/
  native_eq : issued.native=launch.native
  /-- The bucket registers equal the registers at the actual returned stage. -/
  bank_eq : emission.bank=(stages).1.val.2.1
  /-- The bucket RAM equals the RAM at the actual returned stage. -/
  output_eq : emission.output=(stages).1.val.2.2

variable {a U u p dir offsets ctl live ports E I P A wp wd B J}
local notation3 (prettyPrint := false) "rowAt(" task "," run ")" =>
  EmittedReport task U u run dir offsets ctl live ports E I P A wp wd B J

/-- The argument window uses the word array produced by this report's emitter. -/
abbrev EmittedReport.Window (d : rowAt(a,p)) (X budget : ℕ) :=
  PinStart.PublishedArgumentWindow a a.id U p d.declaration d.label d.recv d.incoming X dir.description
    wp wd a.cube.teams a.p.parameters B fr scan (readings d.emission.output) budget

/-- Relabel every operand together at an equal layout on the same recorded prefix. -/
def EmittedReport.reindex (d : rowAt(a,p)) {b : SignedTaskArena.Layout} (layoutEq : a=b)
    (q : (U u).Prefix b.id) (same : HEq p q) : rowAt(b,q) := by
  subst b
  obtain rfl := eq_of_heq same
  exact d

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEmittedNativeWindow
section
/-! # The paid window on the original emitted report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Evaluator VPVNP.BurstRAM BorderVNP.Cube Physical

variable {teams n w offsets ctl live ports wp wd B J X budget charge : ℕ}
    {a : SignedTaskArena.Layout} {U : Fin (teams+1) → PinStart SparseExterior.driver n w}
    {u : Fin (teams+1)} {p : (U u).Prefix a.id} {dir : Packing.Directory.Layout}
    {E I P A : Type} [Fintype P] [Fintype A]

/-- A window measured on the candidate's actual output gives the original
report's window at the issuer's rate. The four coordinates identify the same
declaration, cell labels, receiving cells and incoming widths. -/
def EmittedReport.windowFromNative
    (d : EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J)
    {decl : LengthDeclaration a.cube.n a.cube.header.d}
    {label : Fin a.cube.cells → Cube.Label (a.cube.n+1) a.cube.header.d}
    {recv : A → Fin a.cube.cells} {incoming : A → ℕ}
    (coordinates : (d.declaration,d.label,d.recv,d.incoming)=(decl,label,recv,incoming))
    (rate : budget=charge)
    (window : PinStart.PublishedArgumentWindow a a.id U p decl label recv incoming X dir.description wp wd
      a.cube.teams a.p.parameters B
      (FragmentRows.Layout.fromFrame ((U u).pub 0).val (readings (PinStart.visits a.id U p).reports.val.2.2))
      (a.controlRows u.val ((U u).pub 0).val offsets ctl live ports) (readings d.emission.output) budget) :
    d.Window X charge := by
  obtain ⟨declAt,rest⟩ := Prod.mk.inj coordinates
  obtain ⟨labelAt,rest⟩ := Prod.mk.inj rest
  obtain ⟨recvAt,widthAt⟩ := Prod.mk.inj rest
  subst decl label recv incoming charge
  exact window

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFundedReportAddresses
section
/-! # Relabelling the addresses of an already funded original report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder
open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory
open TeamContraction BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator
open CompactMachine CellMacro.Generator

set_option quotPrecheck false
local notation3 (prettyPrint := false) "visit(" a "," U "," p ")" => PinStart.visits (a : SignedTaskArena.Layout).id U p
local notation3 (prettyPrint := false) "memory(" a "," U "," p ")" => (visit(a,U,p)).reports.val.2.2
local notation3 (prettyPrint := false) "fragment(" a "," U "," u "," p ")" =>
  FragmentRows.Layout.fromFrame (((U) (u)).pub 0).val (readings memory(a,U,p))

variable {teams n w : ℕ} {a : SignedTaskArena.Layout}
    {U : Fin (teams+1) → PinStart SparseExterior.driver n w} {u : Fin (teams+1)} {p : (U u).Prefix a.id}
    {dir : Packing.Directory.Layout} {offsets ctl live ports : ℕ} {E I P A : Type}
    [Fintype P] [Fintype A] {wp wd B J : ℕ}

/-- The original source facts in the funded report constructor. The emitted
RAM, original seed, issued call and saved placement use the same witness. -/
abbrev EmittedReport.FundedFacts (d : EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J)
    {fit : (fragment(a,U,u,p)).Fits w (readings memory(a,U,p))}
    {cells : a.fragments.cells=(fragment(a,U,u,p)).cells}
    (emission : SparseEmission a (fragment(a,U,u,p)) (memory(a,U,p)) fit cells)
    (decl : LengthDeclaration a.cube.n a.cube.header.d) (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (incoming : A → ℕ) (home : Fin J → Fin a.cube.cells)
    (layout : ReportLayout) (payload : Fin J → ReportBundle) {Seed : Prop} (seed : Seed)
    (native : PinStart.SparseSource a.id U p) (owner : ℕ → ℕ) {Index : Type*} (index : Index → ℕ)
    (want : Index → CellInput) {tags rows : ℕ} (directory : SiteWords.Directory (Fin tags) (Fin dir.entries) (rows+1)) :=
  d.declaration=decl ∧ d.label=label ∧ d.recv=recv ∧ d.incoming=incoming ∧
    d.emission=emission ∧ d.home=home ∧ d.layout=layout ∧ d.payload=payload ∧ HEq d.seed seed ∧
    d.launch.native=native ∧ OwnerTable (U u).pub p.2.val.2.2 ⟨u.val,a.before.limit,a.cube.cells⟩ owner ∧
    (∀ i,d.launch.native.logicalAt (index i)=want i) ∧ Nonempty (SavedSparsePlacement directory d.launch.native.logicalAt)

local notation3 (prettyPrint := false) "report(" idx ")" =>
  EmittedReport a U u p dir (idx : ℕ × ℕ × ℕ).1 idx.2.1 idx.2.2 ports E I P A wp wd B J

/-- The original report and any dependent observation of it survive equal
offset, control, and live table addresses on the same task and prefix. -/
def EmittedReport.reindexExactAddressesWith {before after : ℕ × ℕ × ℕ} (same : before=after)
    (Q : (k : ℕ × ℕ × ℕ) → report(k) → Sort*) (d : report(before)) (receipt : Q before d) :
    (moved : report(after)) ×' Q after moved := by
  subst after
  exact ⟨d,receipt⟩

/-- Move the complete result of the funded issuer to its equal reader
addresses, with each original source read and geometric assignment intact. -/
def EmittedReport.atReportAddresses (a : SignedTaskArena.Layout) (dir : Packing.Directory.Layout)
    (before after : ℕ × ℕ × ℕ) (ports : ℕ) (same : before=after)
    {teams n w : ℕ} {U : Fin (teams+1) → PinStart SparseExterior.driver n w} {u : Fin (teams+1)}
    {p : (U u).Prefix a.id} {E I P A : Type} [Fintype P] [Fintype A] {wp wd B J : ℕ}
    {fit : (fragment(a,U,u,p)).Fits w (readings memory(a,U,p))}
    {cells : a.fragments.cells=(fragment(a,U,u,p)).cells}
    {emission : SparseEmission a (fragment(a,U,u,p)) (memory(a,U,p)) fit cells}
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d}
    {recv : A → Fin a.cube.cells} {incoming : A → ℕ} {home : Fin J → Fin a.cube.cells}
    {layout : ReportLayout} {payload : Fin J → ReportBundle} {Seed : Prop} {seed : Seed}
    {native : PinStart.SparseSource a.id U p} {owner : ℕ → ℕ} {Index : Type*} {index : Index → ℕ}
    {want : Index → CellInput} {tags rows : ℕ} {directory : SiteWords.Directory (Fin tags) (Fin dir.entries) (rows+1)}
    (source : {d : EmittedReport a U u p dir before.1 before.2.1 before.2.2 ports E I P A wp wd B J // d.FundedFacts emission decl label recv incoming home layout payload seed
      native owner index want directory}) :
    {d : EmittedReport a U u p dir after.1 after.2.1 after.2.2 ports E I P A wp wd B J // d.FundedFacts emission decl label recv incoming home layout payload seed
      native owner index want directory} := by
  subst after
  exact source

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalStoredOriginalFieldFacts
section
/-! # Coordinates, layout and payload of an original funded report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder
open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory
open TeamContraction BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator
open CompactMachine CellMacro.Generator

set_option quotPrecheck false
local notation3 (prettyPrint := false) "visit(" a "," U "," p ")" => PinStart.visits (a : SignedTaskArena.Layout).id U p
local notation3 (prettyPrint := false) "memory(" a "," U "," p ")" => (visit(a,U,p)).reports.val.2.2
local notation3 (prettyPrint := false) "fragment(" a "," U "," u "," p ")" =>
  FragmentRows.Layout.fromFrame (((U) (u)).pub 0).val (readings memory(a,U,p))

variable {teams n w : ℕ} {a : SignedTaskArena.Layout}
    {U : Fin (teams + 1) → PinStart SparseExterior.driver n w} {u : Fin (teams + 1)} {p : (U u).Prefix a.id}
    {dir : Packing.Directory.Layout} {offsets ctl live ports : ℕ} {E I P A : Type}
    [Fintype P] [Fintype A] {wp wd B J : ℕ}

local notation "report" => EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J

/-- The original funding receipt supplies the report coordinates, its layout in the chart,
and the saved payload used to bound its marks. -/
theorem EmittedReport.payStoredOriginalFields
    (decl : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n + 1) a.cube.header.d) (recv : A → Fin a.cube.cells)
    (incoming : A → ℕ) (home : Fin J → Fin a.cube.cells) (layout chart : ReportLayout) (payload : Fin J → ReportBundle)
    (coordinates marks : report → Prop)
    (paysCoordinates : ∀ d : report, d.declaration = decl → d.label = label →
      d.recv = recv → d.incoming = incoming → coordinates d)
    (paysMarks : ∀ d : report, d.payload = payload → marks d)
    (atChart : layout = chart)
    {fit : (fragment(a,U,u,p)).Fits w (readings memory(a,U,p))}
    {cells : a.fragments.cells = (fragment(a,U,u,p)).cells}
    (emission : SparseEmission a (fragment(a,U,u,p)) (memory(a,U,p)) fit cells)
    {Seed : Prop} (seed : Seed)
    (native : PinStart.SparseSource a.id U p) (owner : ℕ → ℕ) {Index : Type*} (index : Index → ℕ)
    (want : Index → CellInput) {tags rows : ℕ} (directory : SiteWords.Directory (Fin tags) (Fin dir.entries) (rows + 1))
    (original : {d : report // d.FundedFacts emission decl label recv incoming home layout payload
      seed native owner index want directory})
    : coordinates original.val ∧ original.val.layout = chart ∧ marks original.val := by
  obtain ⟨hDecl, hLabel, hRecv, hIncoming, _, _, hLayout, hPayload, _⟩ := original.property
  exact ⟨paysCoordinates original.val hDecl hLabel hRecv hIncoming,
    hLayout.trans atChart, paysMarks original.val hPayload⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFundedOriginalDemandRows
section
/-! # The same funded report on the original demand row indices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder
open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory
open TeamContraction BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator
open CompactMachine CellMacro.Generator

set_option quotPrecheck false
local notation3 (prettyPrint := false) "visit(" a "," U "," p ")" => PinStart.visits (a : SignedTaskArena.Layout).id U p
local notation3 (prettyPrint := false) "memory(" a "," U "," p ")" => (visit(a,U,p)).reports.val.2.2
local notation3 (prettyPrint := false) "fragment(" a "," U "," u "," p ")" =>
  FragmentRows.Layout.fromFrame (((U) (u)).pub 0).val (readings memory(a,U,p))

open Packing.RoutingOutputs

theorem rowFibre_eq {C : ℕ} {before after : List Packing.Directory.Row}
    (same : before=after) {src : Fin before.length → Fin C} {dst : Fin after.length → Fin C}
    (sameReceiver : HEq src dst)
    (Family : (rows : List Packing.Directory.Row) → (Fin rows.length → Fin C) → Type*) :
    Family before src=Family after dst := by
  subst after
  obtain rfl := eq_of_heq sameReceiver
  rfl

/-- Removing the cable-count cast in the original seven-word demand table
reindexes its receiver and width together. The funded report, its native
source and saved placement all come from the same physical input. -/
noncomputable def EmittedReport.atOriginalDemandRows (a : SignedTaskArena.Layout) {dim edgeCount physicalCount portCount : ℕ}
    {Port : Type} [Fintype Port] {width : Port → ℕ} (network : Network dim Port width)
    (cell : network.Site → Fin a.cube.cells) (edge : network.Edge ↪ Fin edgeCount)
    (bound : edgeCount=physicalCount) (port : Port ↪ Fin portCount) (dir : Packing.Directory.Layout)
    (original : Fin dir.entries ↪ network.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ Port) (gap : ℕ)
    {teams n w : ℕ} {U : Fin (teams+1) → PinStart SparseExterior.driver n w} {u : Fin (teams+1)}
    {p : (U u).Prefix a.id} {E I P : Type} [Fintype P] {wp wd B J offsets ctl start ports : ℕ}
    {fit : (fragment(a,U,u,p)).Fits w (readings memory(a,U,p))}
    {cells : a.fragments.cells=(fragment(a,U,u,p)).cells}
    {emission : SparseEmission a (fragment(a,U,u,p)) (memory(a,U,p)) fit cells}
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d}
     {home : Fin J → Fin a.cube.cells}
    {layout : ReportLayout} {payload : Fin J → ReportBundle} {Seed : Prop} {seed : Seed}
    {native : PinStart.SparseSource a.id U p} {owner : ℕ → ℕ} {Index : Type*} {index : Index → ℕ}
    {want : Index → CellInput} {tags rows : ℕ} {directory : SiteWords.Directory (Fin tags) (Fin dir.entries) (rows+1)}
    {destination : dir.DestinationBounds} :
  let padded := edge.trans (finCongr bound).toEmbedding
  let reportAt (rs : List Packing.Directory.Row) (receiver : Fin rs.length → Fin a.cube.cells) :=
    {d : EmittedReport a U u p dir offsets ctl start ports E I P (Fin rs.length) wp wd B J //
      d.FundedFacts emission decl label receiver (fun i => rs[i.val].width) home layout payload seed
        native owner index want directory}
  let originalReceiver := NativeDemands.receiver network cell edge port dir original live gap destination
  let paddedReceiver := NativeDemands.receiver network cell padded port dir original live gap destination
  reportAt (NativeDemands.rows network cell padded port dir original live gap) paddedReceiver →
    reportAt (NativeDemands.rows network cell edge port dir original live gap) originalReceiver := by
  intro padded reportAt originalReceiver paddedReceiver source
  have same := NativeDemands.rows_cast_cables network cell edge bound port dir original live gap
  have receivers : HEq paddedReceiver originalReceiver := by subst physicalCount; rfl
  exact cast (rowFibre_eq same receivers reportAt) source

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFundedEmittedReport
section
/-! # Carrying the selected original call and its geometric receipt together -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder
open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory
open TeamContraction BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w : ℕ} (a : SignedTaskArena.Layout)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) (u : Fin (teams+1)) (p : (U u).Prefix a.id)
    (dir : Packing.Directory.Layout) (offsets ctl live ports : ℕ) (E I P A : Type)
    [Fintype P] [Fintype A] (wp wd B J : ℕ)

set_option quotPrecheck false
local notation3 (prettyPrint := false) "vis" => PinStart.visits a.id U p
local notation3 (prettyPrint := false) "orig" => (vis).reports.val.2.2
local notation3 (prettyPrint := false) "fr" => FragmentRows.Layout.fromFrame ((U u).pub 0).val (readings orig)
local notation3 (prettyPrint := false) "scan" => a.controlRows u.val ((U u).pub 0).val offsets ctl live ports
local notation3 (prettyPrint := false) "stages" =>
  (argumentVisitsEquiv (U u).pub (CompactMachine.install SparseExterior.driver n (U u).routines)
    (vis).reports.val.2.1 orig).symm (vis).arguments


open CompactMachine CellMacro.Generator

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6500 in
/-- Package the same selected launch, issued input and two native return
banks. The geometric data and the original source reads remain attached to
the packet before the whole task is reindexed onto the physical arena. -/
noncomputable def EmittedReport.fromFundedSite
    {fit : (fr).Fits w (readings orig)} {cells : a.fragments.cells=(fr).cells}
    (emission : SparseEmission a fr orig fit cells)
    {data : ℕ → ℕ → Bool} (patch : SparsePatch (w:=w) (Fin dir.entries) scan (readings emission.output))
    (row : (i : Fin ((scan).toLayout.before (readings emission.output) a.cube.cells)) → SparseCell a fr orig data i.val)
    (declaration : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d) (recv : A → Fin a.cube.cells) (incoming : A → ℕ)
    (layout : ReportLayout) (home : Fin J → Fin a.cube.cells) (payload : Fin J → ReportBundle)
    (external supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin layout.gadgets → Fin layout.countWidth → Bool)
    (cursor : ReportCursor)
    (seed : PreparedReportInput (U u).pub (vis).controls.val.2.2
      (sourceCells layout home payload u.val ((scan).owner (readings emission.output)) external supply privateWidth digits)
      cursor dir.description)
    (launch : SparseEmission.NativeInputAt (a:=a) (team:=u.val) (frame:=((U u).pub 0).val) (offsets:=offsets)
      (ctl:=ctl) (live:=live) (ports:=ports) a.id U p emission patch row dir.description)
    {copies parameters : ℕ}
    (issued : SparseEmission.IssuedReportData (E:=E) (I:=I) (P:=P) (wp:=wp) (wd:=wd) (copies:=copies)
      (H:=parameters) (B:=B) a a.id U p emission dir patch row declaration label recv incoming layout home payload
      external supply privateWidth digits seed)
    (same : issued.native=launch.native) (banked : emission.bank=(stages).1.val.2.1)
    (emitted : emission.output=(stages).1.val.2.2) (copyCount : copies=a.cube.teams) (parameterCount : parameters=a.p.parameters)
    {tags rows₀ : ℕ} (originalDirectory : SiteWords.Directory (Fin tags) (Fin dir.entries) (rows₀+1))
    (shape : ∃ pl, TypedBatch.SourceShape pl originalDirectory ∧ patch.placed=History.Native.Terminal.placeAt pl)
    (owner : ℕ → ℕ) (owned : OwnerTable (U u).pub p.2.val.2.2 ⟨u.val,a.before.limit,a.cube.cells⟩ owner)
    {Index : Type*} (index : Index → ℕ) (want : Index → CellInput)
    (atCell : ∀ i, launch.native.logicalAt (index i)=want i) :
    {report : EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J //
      report.declaration=declaration ∧ report.label=label ∧ report.recv=recv ∧ report.incoming=incoming ∧
      report.emission=emission ∧ report.home=home ∧ report.layout=layout ∧ report.payload=payload ∧
      HEq report.seed seed ∧ report.launch.native=launch.native ∧
      OwnerTable (U u).pub p.2.val.2.2 ⟨u.val,a.before.limit,a.cube.cells⟩ owner ∧
      (∀ i,report.launch.native.logicalAt (index i)=want i) ∧
      Nonempty (SavedSparsePlacement originalDirectory report.launch.native.logicalAt)} := by
  subst copies
  subst parameters
  let report : EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J :=
    ⟨fit,cells,emission,data,patch,row,declaration,label,recv,incoming,layout,home,payload,external,supply,privateWidth,
      digits,cursor,seed,launch,issued,same,banked,emitted⟩
  refine ⟨report,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,HEq.rfl,rfl,owned,atCell,⟨⟨?_⟩⟩⟩
  exact SparseEmission.NativeInputAt.savedPlacement a.id U p emission patch row launch shape

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Fused.W0172
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenPrefixFinishCalibration
section
/-! # The selected signed finish fits the original reader and real geometry directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open DiagonalTallyAllocation BorderVNP.Cube

/-- Length-only data for the positive finish, common to all teams, histories
and private outcomes. The two directory bounds reach the packet base because
the installed problem may read that bank after the sparse instruction. -/
structure Layout.FinishAddresses (task : Layout) (initial : StartupArena)
    (ctl reserve axes groups cap width w query guesses gates : ℕ) : Prop where
  endFit : task.endAddress w query guesses gates < 2^w
  position : initial.next ≤ task.cube.header.header
  headerSize : initial.header = PositiveFields.width reserve axes groups cap task.cube.teams task.dim width
  widthFit : width ≤ w
  wordPos : 0<w
  reportDim : task.dim<2^w
  teamsFit : task.cube.teams<2^w
  place : task.SparsePlacement initial.frame ctl
  sortedHi : task.p.sorted+task.p.padded ≤ task.cube.header.packetBase
  ctlHi : ctl+37 ≤ task.cube.header.packetBase
  reportWidth : task.p.report.countWidth = w
  digitsFit : Tally.argumentWidth task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s = task.p.report.cubeWidth
  vertices : task.cube.vertexCap = task.p.report.vertices
  idFit : ∀ e, task.id e < task.p.report.gadgets
  controlAbove : initial.next ≤ ctl
  geometryAbove : initial.next ≤ task.p.sorted

end RoutingISA.SignedTaskArena

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP VPVNP.BurstRAM
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots GeometryAdvice _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

open PackedHistoryCircuit PackedHistoryCircuit.TerminalCells CellPacketGeometry Packing.RoutingOutputs VPVNP.VerifierNetwork

/-- One length threshold certifies the true signed call and finish addresses
of every admitted reader on the frozen installation. The public header and
the gate ceiling are fixed before an individual report return is chosen. -/
theorem JointSchedule.eventually_frozen_finish_addresses (φ : K →+* F) (q : ℕ)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k headerFactor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let W := b.physical.word n
      let link := b.physical.link n
      let lit := literal s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let entries := (epochCopies S)^T*V
      let reserve := SeedPlan.profileReserve r n
      let symbols := alphabet s.α n
      let X := (R+1)*exterior ((s.τ:ℝ)/5) r n
      let cap := declarationCap cube.pred symbols (blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1)))
        cube.b cube.h cube.width
      let lim := f (adviceScale b.σ b.ρ n)
      Nonempty (SeedPlan S n r (start-1) T (width n s.α) headerFactor Q) →
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r W W W (lim+6)), reader.charge≤c*(lim+1)^k →
        let par := pairedTableParameters (l+1) size
        let scalars := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
        let len := PositiveFields.width reserve cube.pred symbols cap (R+1) (par+scalars) W
        let initial : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
        let query := Fintype.card (Board.Physical par (lim+6) W (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
        let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
        ∀ (desc U degree field live p d depth chunks : ℕ),
          let ceiling := geometryGateCeiling U degree r n
          let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
          let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
          let cables := (boundary S start T).edges+4*((R+1)*V)
          let ordinary := signedGridOutputCount cables cells entries live 37 (Total p d)
          let outputs := ordinary+(2^depth+2^depth)
          let dest := Allocation.dest (initial.next+7*dir.candidates) reserve ceiling outputs field
          let ctl := controlsBase dest cables cells entries live
          let startWords := Retained.packetBase dest cables cells entries live 37
          let dirs := GeometryDirectories.published startWords p d (cells+1) chunks ctl (Total p d) depth
          let task := b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling outputs field dirs
          ∀ {Input History Port : Type} [Fintype Input] [Fintype History] [Fintype Port] {active : ℕ}
            (hist : Frame (Input ⊕ History) (Port ⊕ Unit)) (order : History ≃ Fin active) (fit : active ≤ reserve)
            (emit : Frame ((Input ⊕ Fin reserve) ⊕ Port) (Fin outputs × Fin field)) (x : Input → Bool),
            1 ≤ field → NativeGeometryReceipt U degree n r W (R+1) V entries hist order fit emit x →
            task.FinishAddresses initial ctl reserve cube.pred symbols cap W W query guesses reader.gates := by
  obtain ⟨_,_,calibrated⟩ := b.eventually_frozen_signed_task cube φ q f hf c k headerFactor
  filter_upwards [calibrated] with n selected
  intro l index r R W link lit start V T entries reserve symbols X cap lim seed size ord common chart _ _
    reader charged par scalars len initial query guesses desc U degree field live p d depth chunks
    ceiling dir cells cables ordinary outputs dest ctl startWords dirs task Input History Port _ _ _ active
    hist order fit emit x fieldPos receipt
  have outputRoom : GeometryAdviceRate.packetWords ceiling reserve outputs field*W ≤ r*width n (95/100:ℝ) :=
    (Nat.le_add_left ..).trans receipt.2.2.2
  have measured := selected l index seed chart reader charged desc ceiling outputs field dirs fieldPos outputRoom
  have endFit : task.endAddress W query guesses reader.gates < 2^W := measured.2.1
  have bounds := task.finish_word_room endFit
  obtain ⟨place,sortBound,ctlBound⟩ := Retained.signed_finish_directories task initial dir.candidates
    reserve ceiling entries live p d depth field W chunks rfl rfl rfl le_rfl
  have fromFresh : initial.next+7*dir.candidates ≤ dest := by dsimp only [dest,Allocation.dest,Allocation.temp]; omega
  have controlAbove : initial.next ≤ ctl := ((Nat.le_add_right ..).trans fromFresh).trans
    (by dsimp only [ctl,controlsBase,bases]; omega)
  have geometryAbove : ctl ≤ task.p.sorted := by
    change ctl ≤ (ctl+37)+(2^p+2^p)
    exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  exact ⟨endFit,measured.2.2.1,rfl,le_rfl,bounds.1,bounds.2.1,bounds.2.2.1,
    place,sortBound,ctlBound,rfl,rfl,rfl,
    fun e => (Fintype.equivFin (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width) (.inr e)).isLt,
    controlAbove,controlAbove.trans geometryAbove⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenSignedPostWindows
section
/-! # Post-call capacities of the selected signed geometry and reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP VPVNP.BurstRAM
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots GeometryAdvice _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

open PackedHistoryCircuit PackedHistoryCircuit.TerminalCells CellPacketGeometry Packing.RoutingOutputs VPVNP.VerifierNetwork

/-- At one length threshold, every admitted chart and frozen signed emitter
has the same public and local work windows. The capacities refer to the
actual task above its appended bank packet, including the separate reader
and the report widths of that chosen chart. -/
theorem JointSchedule.eventually_frozen_signed_post_windows (φ : K →+* F) (q : ℕ)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k headerFactor U degree lg : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let W := b.physical.word n
      let link := b.physical.link n
      let lit := literal s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let entries := (epochCopies S)^T*V
      let reserve := SeedPlan.profileReserve r n
      let symbols := alphabet s.α n
      let X := (R+1)*exterior ((s.τ:ℝ)/5) r n
      let cap := declarationCap cube.pred symbols (blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1)))
        cube.b cube.h cube.width
      let lim := f (adviceScale b.σ b.ρ n)
      Nonempty (SeedPlan S n r (start-1) T (width n s.α) headerFactor Q) →
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r W W W (lim+6)), reader.charge≤c*(lim+1)^k →
        let par := pairedTableParameters (l+1) size
        let scalars := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
        let len := PositiveFields.width reserve cube.pred symbols cap (R+1) (par+scalars) W
        let initial : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
        let query := Fintype.card (Board.Physical par (lim+6) W (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
        let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
        ∀ (desc field live p d depth chunks : ℕ),
          let ceiling := geometryGateCeiling U degree r n
          let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
          let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
          let cables := (boundary S start T).edges+4*((R+1)*V)
          let ordinary := signedGridOutputCount cables cells entries live 37 (Total p d)
          let outputs := ordinary+(2^depth+2^depth)
          let dest := Allocation.dest (initial.next+7*dir.candidates) reserve ceiling outputs field
          let ctl := controlsBase dest cables cells entries live
          let startWords := Retained.packetBase dest cables cells entries live 37
          let dirs := GeometryDirectories.published startWords p d (cells+1) chunks ctl (Total p d) depth
          let task := b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling outputs field dirs
          ∀ {Input History Port : Type} [Fintype Input] [Fintype History] [Fintype Port] {active : ℕ}
            (hist : Frame (Input ⊕ History) (Port ⊕ Unit)) (order : History ≃ Fin active) (fit : active ≤ reserve)
            (emit : Frame ((Input ⊕ Fin reserve) ⊕ Port) (Fin outputs × Fin field)) (x : Input → Bool),
            1 ≤ field → NativeGeometryReceipt U degree n r W (R+1) V entries hist order fit emit x →
            task.FinishAddresses initial ctl reserve cube.pred symbols cap W W query guesses reader.gates ∧
            task.FinishWindows r W p d (Nat.clog 2 (r*(2*l+1)+1)) (exterior ((s.τ:ℝ)/5) r n)
              ⌈RoutingISA.Evaluator.publicWork (cube.pred+1) s.α r n (R+1)⌉₊
              ⌈RoutingISA.Evaluator.localWork (cube.pred+1) lg s.α ((s.τ:ℝ)/5) r n (R+1)⌉₊ reader.charge := by
  filter_upwards [b.eventually_startup_post_rates (aux:=φ ∘ cube.table) (q:=q) cube f hf c k,
    b.eventually_frozen_finish_addresses cube φ q f hf c k headerFactor,eventually_ge_atTop 1] with n rates addresses hn
  intro l index r R W link lit start V T entries reserve symbols X cap lim seed size ord common chart _ _
    reader charged par scalars len initial query guesses desc field live p d depth chunks
    ceiling dir cells cables ordinary outputs dest ctl startWords dirs task Input History Port _ _ _ active
    hist order fit emit x fieldPos receipt
  have room := addresses l index seed chart reader charged desc U degree field live p d depth chunks
    hist order fit emit x fieldPos receipt
  let axes := Fintype.card (Epoch.Cube D)
  have cost := rates l index chart reader charged
    (Allocation.stop (initial.next+7*dir.candidates) reserve ceiling outputs field W) X
    cells cables dir.candidates reserve entries (DeckGrid.seedSiteCapacity n r axes (start-1))
    (headerFactor*logWidth r n)
    (BottomGridBank.bodyBudget (DeckGrid.seedBoxCapacity n r axes (start-1) (Fintype.card (DeckGrid.Direction axes))))
    (cube.cubeID G) dirs
  let bits := Nat.clog 2 (r*(2*l+1)+1)
  have slots : task.cube.teams*(task.p.parameters*bits) ≤ r := cost.1
  have emitted : Total p d ≤ outputs :=
    ((((Nat.le_add_left (Total p d) 37).trans (Nat.le_add_left ..)).trans (Nat.le_add_left ..)).trans
      (Nat.le_add_left ..)).trans (Nat.le_add_right ..)
  have ξle : (s.τ:ℝ)/5≤1 := by linarith [s.tau_small,s.alpha_small]
  have caps := RoutingISA.Evaluator.ScheduleClock.post_window_capacities (a:=cube.pred+1) (D:=lg) (α:=s.α) (ξ:=(s.τ:ℝ)/5)
    hn (stretch_one b.ρ n) (Nat.succ_pos R) ξle room.wordPos fieldPos emitted receipt.2.2.2 slots
  exact ⟨room,slots,cost.2,caps.1,caps.2.1,caps.2.2⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenReportSupplyStride
section
/-! # The returned source word and real report tail fit a single frozen cell bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open TeamScales DiagonalTallyCellReports Packing
open scoped BigOperators

private theorem groupWeight_le_total {J C : ℕ} (home : Fin J → Fin C) (source : Fin J → ReportBundle) (c : Fin C) :
    weightedCopies ((BundleDirectory.sourceRows home c.val).map source) ≤ ∑ j, (source j).useCount := by
  let f := fun j => (source j).useCount
  have sub : (BundleDirectory.sourceRows home c.val).Sublist (List.finRange J) := List.filter_sublist
  have charge := (sub.map f).sum_le_sum (fun x _ => Nat.zero_le x)
  simpa only [weightedCopies,List.map_map,Function.comp_def,List.finRange,List.map_ofFn,List.sum_ofFn,f] using charge

/-- A single receiving team's source report fits its actual cell stride.
Only the immutable original bundle roster is counted when bounding one
bucket of locally observed multiplicities. -/
theorem Layout.FinishWindows.reportSupplyStride {t : Layout} {r w p d expBits X P L reader n J : ℕ}
    (windows : t.FinishWindows r w p d expBits X P L reader) (hr : 1≤r) (hn : 1≤n)
    (word : t.p.report.countWidth=w) (uses : t.p.report.uses=t.cube.teams*(t.p.parameters*expBits))
    (stride : 3*(r*n)^2+1 ≤ t.cube.cellStride) (source : Fin J → ReportBundle)
    (home : Fin J → Fin t.cube.cells) (expanded : ∑ j,(source j).useCount ≤ t.p.report.uses)
    (m : ℕ → ℕ) (offsets : ℕ) (c : Fin t.cube.cells)
    (supplied : m (offsets+2*t.cube.cables+c.val) ≤ TeamScales.width n (1/5:ℝ)) :
    m (offsets+2*t.cube.cables+c.val) +
      (t.p.report.gadgets*t.p.report.countWidth + weightedCopies ((BundleDirectory.sourceRows home c.val).map source)) ≤ t.cube.cellStride := by
  have small : TeamScales.width n (1/5:ℝ) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1≤(n:ℝ)) (by norm_num : (1/5:ℝ)≤1)).trans_eq (Real.rpow_one _))
  have dim : t.p.report.gadgets ≤ t.dim+1 := (Nat.le_add_left ..).trans (Nat.le_succ _)
  have rectangle := windows.rectangle
  have counts : t.p.report.gadgets*t.p.report.countWidth ≤ r := by
    rw [word]
    calc
      _ ≤ (t.dim+1)*(w+1) := Nat.mul_le_mul dim (Nat.le_succ _)
      _ ≤ (512*(t.cube.teams+1))*((t.dim+1)*(w+1)) := Nat.le_mul_of_pos_left _ (by positivity)
      _ = 512*(t.cube.teams+1)*(t.dim+1)*(w+1) := by ring
      _ ≤ _ := (Nat.le_add_right ..).trans rectangle
  have bits := (groupWeight_le_total home source c).trans (expanded.trans (uses ▸ windows.slots))
  have square := Nat.le_self_pow (by decide : 2≠0) (r*n)
  have size := (Nat.le_mul_of_pos_left n hr).trans square
  have batches := (Nat.le_mul_of_pos_right r hn).trans square
  omega

end RoutingISA.SignedTaskArena

namespace Diagonal

open Crossing Branch Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open RoutingISA RoutingISA.SignedTaskArena GeometryAdvice TeamScales TeamContraction.ProcessorSlots
open DiagonalTallyCellReports
open scoped BigOperators

variable {F K : Type} [Field F] [Field K] {D M : ℕ} [NeZero D] {G : PaidIdentity F D M}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

/-- The selected arena's width, global occurrence capacity and cell stride
are exactly those used by the emitted local allocation. The threshold data
and original roster suffice for arbitrary receiving memory. -/
theorem JointSchedule.frozenSignedTask_reportSupplyStride (n l size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories) (hn : 1≤n) :
    let r := stretch b.ρ n
    let w := b.physical.word n
    let expBits := Nat.clog 2 (r*(2*l+1)+1)
    let task := b.frozenSignedTask cube n l size headerFactor initial dir profile ceiling outputs field dirs
    ∀ {p d X P L reader J : ℕ}, task.FinishWindows r w p d expBits X P L reader →
      ∀ (source : Fin J → ReportBundle) (home : Fin J → Fin task.cube.cells),
      (∑ j,(source j).useCount) ≤ task.p.report.uses → ∀ (m : ℕ → ℕ) (offsets : ℕ) (c : Fin task.cube.cells),
      m (offsets+2*task.cube.cables+c.val) ≤ TeamScales.width n (1/5:ℝ) →
      m (offsets+2*task.cube.cables+c.val) +
        (task.p.report.gadgets*task.p.report.countWidth + weightedCopies ((BundleDirectory.sourceRows home c.val).map source)) ≤ task.cube.cellStride := by
  intro r w expBits task p d X P L reader J windows source home expanded
  exact windows.reportSupplyStride (stretch_one b.ρ n) hn rfl rfl le_rfl source home expanded

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedPrefixAssembly
section
/-! # Building a positive-prefix finish from its returned source reports -/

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

variable {D w : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) {gen : Fragment IO} {n : ℕ} (S : PositiveTeam sa.id gen n w) (pr : S.Prefix) (control fieldWidth bodyCap : ℕ)
set_option quotPrecheck false
set_option autoImplicit false
local notation "pub" => S.pub
local notation "mac" => install gen n S.routines
local notation "visited" => prefixVisits S pr
local notation "reportL" => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local notation "nteams" => sa.cube.teams
variable {cell : N.Site → Fin sa.cube.cells}
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (team : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (rc : ReceivedRows (fun _ : Fin sa.cube.teams => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (t : Fin sa.cube.teams)

local notation "cursor" => sa.after.reportCursor
local notation "data" => pathBanks a sa.cube.header.packetBase sa.cube.singleBank
local notation "X" => gadgetLookup sa pub (Fin.val ∘ team) t.val D data

variable {reserve axes groups cap width : ℕ} (A : StartupArena)
    (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
local notation "raw" => rawAddress A reserve axes groups cap


set_option synthInstance.maxSize 4000
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

open SignedPrep

/-- Assemble the selected-team hardware record from the original returned
report cut, the immutable boot and owned deck, the measured public allocation
and the six scalar observations of the native report frame. -/
noncomputable def PrefixFinishRun.ofReportCut
    (src : ∀ u : Fin nteams, ReportAssignments (rc.cells u)) {description : ℕ}
    (cut : ReportArgumentCut (visited).reports (src t) cursor description)
    (bankControl : ℕ) (axis : Fin (sa.cube.n+1))
    (alloc : ReportAllocation sa.before sa.after (sa.cube.cellWriter (pub 0).val bankControl axis)
      reportL (rc.cells t) cursor)
    (sameFrame : (pub 0).val=A.frame)
    (header : HeaderSeed sa p pub raw t.val (visited).arguments.val.2.2)
    (deck : CubePacket.WordPrepared X sa.id pub (visited).owned.val.2.2)
    (inputs : OpenSuffix.Inputs)
    (openFields : OpenSuffix.Ready inputs (pub 0).val (readings (visited).owned.val.2.2) w ∧
      OpenSuffix.Placement inputs sa.cube sa.before (pub 0).val (readings (visited).owned.val.2.2))
    (markBounds : ∀ c∈rc.cells t, ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (offsets ctl live ports query guesses gates : ℕ)
    (addresses : sa.FinishAddresses A ctl reserve axes groups cap width w query guesses gates)
    (report : let bank := readings (visited).reports.val.2.2
      (FragmentRows.Layout.fromFrame (pub 0).val bank).Fits w bank ∧ bank ((pub 0).val+92)=ctl ∧
      (∀ i : Fin 37, bank (ctl+i.val)=sa.controls i.val) ∧
      (FragmentRows.Layout.fromFrame (pub 0).val bank).host.count=sa.cube.cables ∧
      bank ((pub 0).val+9) ≤ sa.cube.maxRows ∧ bank ((pub 0).val+11)=sa.cube.cells)
    {Orig : Type} (placed : ℕ → CellPacket.Placed Orig) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac (visited).reports.val.2.1
      (visited).reports.val.2.2).symm (visited).arguments
      ∃ input : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2, ScheduleClock.ProducedRoster sa
        (sa.controlRows t.val (pub 0).val offsets ctl live ports) (readings parts.1.val.2.2) placed geom extra input)
    (codes : ∀ e,sa.id e=(id e).val) :
    PrefixFinishRun sa S pr control fieldWidth bodyCap id team a rc t
      (fun u => (reportAssignmentEquiv (rc.cells u)).symm (src u)) A p := by
  have placement : sa.SparsePlacement (pub 0).val ctl := sameFrame.symm ▸ addresses.place
  have count : (X).frame.count ≤ sa.p.report.vertices :=
    (CubeAllocation.team_count sa.cube (data).axis (Fin.val ∘ team) t.val).trans_eq addresses.vertices
  exact ⟨sa.cube.cellWriter (pub 0).val bankControl axis,description,cut.seed,cut.chosen,alloc,rfl,rfl,rfl,
    sameFrame,header,deck,
    inputs,openFields.2,openFields.1,addresses.wordPos,addresses.reportDim.le,addresses.reportWidth.le,
    markBounds,offsets,ctl,live,ports,placement.primary,addresses.sortedHi,placement.beforeControl,
    addresses.ctlHi,query,guesses,gates,placement,report.1,report.2.1,report.2.2.1,report.2.2.2.1,
    report.2.2.2.2.1,report.2.2.2.2.2,Orig,placed,geom,extra,production,codes,count,addresses.digitsFit.le,
    addresses.headerSize,addresses.position,addresses.endFit,addresses.teamsFit,addresses.widthFit⟩

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOwnedPrefixAssembly
section
/-! # Preserving the owned header through the selected report and sparse calls -/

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

variable {D w : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) {gen : Fragment IO} {n : ℕ} (S : PositiveTeam sa.id gen n w) (pr : S.Prefix) (control fieldWidth bodyCap : ℕ)
set_option quotPrecheck false
set_option autoImplicit false
local notation "pub" => S.pub
local notation "mac" => install gen n S.routines
local notation "visited" => prefixVisits S pr
local notation "reportL" => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local notation "nteams" => sa.cube.teams
variable {cell : N.Site → Fin sa.cube.cells}
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (team : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (rc : ReceivedRows (fun _ : Fin sa.cube.teams => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (t : Fin sa.cube.teams)

local notation "cursor" => sa.after.reportCursor
local notation "data" => pathBanks a sa.cube.header.packetBase sa.cube.singleBank
local notation "X" => gadgetLookup sa pub (Fin.val ∘ team) t.val D data

variable {reserve axes groups cap width : ℕ} (A : StartupArena)
    (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
local notation "raw" => rawAddress A reserve axes groups cap


set_option synthInstance.maxSize 4000
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

open SignedPrep

/-- Starting at the actual owned cube and header, execute the selected
control, report and sparse argument programs. Their protected-memory bounds
supply the header at the return where the signed tally consumes it. -/
noncomputable def PrefixFinishRun.ofOwnedCut
    (src : ∀ u : Fin nteams, ReportAssignments (rc.cells u)) {description : ℕ}
    (cut : ReportArgumentCut (visited).reports (src t) cursor description)
    (offsets ctl live ports bundles bits₀ : ℕ)
    (owner : Fin bundles → Fin sa.cube.cells) (headers : Fin bundles → Packing.BottomReports.BundleHeader)
    (axis : Fin (sa.cube.n+1))
    (alloc : ReportAllocation sa.before sa.after (sa.cube.cellWriter (pub 0).val ctl axis)
      reportL (rc.cells t) cursor)
    (sameFrame : (pub 0).val=A.frame)
    (header : HeaderSeed sa p pub raw t.val (visited).owned.val.2.2)
    (deck : CubePacket.WordPrepared X sa.id pub (visited).owned.val.2.2)
    (openFields : OpenSuffix.Ready (sa.openInputs t.val (pub 0).val offsets ctl live ports bundles bits₀ owner headers) (pub 0).val (readings (visited).owned.val.2.2) w ∧
      OpenSuffix.Placement (sa.openInputs t.val (pub 0).val offsets ctl live ports bundles bits₀ owner headers) sa.cube sa.before (pub 0).val (readings (visited).owned.val.2.2))
    (markBounds : ∀ c∈rc.cells t, ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ)
    (addresses : sa.FinishAddresses A ctl reserve axes groups cap width w query guesses gates)
    (report : let bank := readings (visited).reports.val.2.2
      (FragmentRows.Layout.fromFrame (pub 0).val bank).Fits w bank ∧ bank ((pub 0).val+92)=ctl ∧
      (∀ i : Fin 37, bank (ctl+i.val)=sa.controls i.val) ∧
      (FragmentRows.Layout.fromFrame (pub 0).val bank).host.count=sa.cube.cables ∧
      bank ((pub 0).val+9) ≤ sa.cube.maxRows ∧ bank ((pub 0).val+11)=sa.cube.cells)
    {Orig : Type} (placed : ℕ → CellPacket.Placed Orig) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac (visited).reports.val.2.1
      (visited).reports.val.2.2).symm (visited).arguments
      ∃ input : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2, ScheduleClock.ProducedRoster sa
        (sa.controlRows t.val (pub 0).val offsets ctl live ports) (readings parts.1.val.2.2) placed geom extra input)
    (codes : ∀ e,sa.id e=(id e).val) :
    PrefixFinishRun sa S pr control fieldWidth bodyCap id team a rc t
      (fun u => (reportAssignmentEquiv (rc.cells u)).symm (src u)) A p := by
  have placement : sa.SparsePlacement (pub 0).val ctl := sameFrame.symm ▸ addresses.place
  let input := production.choose
  have issued := production.choose_spec
  have kept := ScheduleClock.keptToCalls_on_visits owner headers A visited axis openFields.2 openFields.1
    cut.seed alloc placement report.1 report.2.1 report.2.2.1 report.2.2.2.1 report.2.2.2.2.1
    report.2.2.2.2.2 addresses.endFit addresses.position addresses.controlAbove addresses.geometryAbove
    placed geom extra input issued
  rw [SignedPrep.visitsEquiv_outState] at kept
  have copied := kept.headerSeed p sameFrame addresses.headerSize header
  exact ofReportCut sa S pr control fieldWidth bodyCap id team a rc t A p src cut ctl axis alloc sameFrame
    copied deck _ openFields markBounds offsets ctl live ports query guesses gates addresses report
    placed geom extra ⟨input,issued⟩ codes

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidatePrefixRun
section
/-! # Finishing the original positive prefix from a returned candidate’s frozen controls -/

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

variable {D w : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) {gen : Fragment IO} {n : ℕ} (S : PositiveTeam sa.id gen n w) (pr : S.Prefix) (control fieldWidth bodyCap : ℕ)
set_option quotPrecheck false
set_option autoImplicit false
local notation "pub" => S.pub
local notation "mac" => install gen n S.routines
local notation "visited" => prefixVisits S pr
local notation "reportL" => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local notation "nteams" => sa.cube.teams
variable {cell : N.Site → Fin sa.cube.cells}
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (team : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (rc : ReceivedRows (fun _ : Fin sa.cube.teams => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (t : Fin sa.cube.teams)

local notation "cursor" => sa.after.reportCursor
local notation "data" => pathBanks a sa.cube.header.packetBase sa.cube.singleBank
local notation "X" => gadgetLookup sa pub (Fin.val ∘ team) t.val D data

variable {reserve axes groups cap width : ℕ} (A : StartupArena)
    (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
local notation "raw" => rawAddress A reserve axes groups cap


set_option synthInstance.maxSize 4000
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

open SignedPrep

/-- A frozen candidate already stores the actual selected controls and pointer
on the owned return. It therefore needs only the three original frame sizes
to continue its own emitted reports, cell arguments and tally. -/
noncomputable def PrefixFinishRun.ofCandidateOpen
    (src : ∀ u : Fin nteams, ReportAssignments (rc.cells u)) {description : ℕ}
    {sourceCursor : ReportCursor} (cut : ReportArgumentCut (visited).reports (src t) sourceCursor description)
    (offsets ctl live ports bundles bits₀ : ℕ)
    (owner : Fin bundles → Fin sa.cube.cells) (headers : Fin bundles → Packing.BottomReports.BundleHeader)
    (axis : Fin (sa.cube.n+1))
    (alloc : ReportAllocation sa.before sa.after (sa.cube.cellWriter (pub 0).val ctl axis)
      reportL (rc.cells t) cursor)
    (sameFrame : (pub 0).val=A.frame)
    (header : HeaderSeed sa p pub raw t.val (visited).owned.val.2.2)
    (deck : CubePacket.WordPrepared X sa.id pub (visited).owned.val.2.2)
    {base : ℕ} {supplied : Fin sa.cube.cells → ℕ} {initial : ℕ → ℕ}
    (frozen : TeamContraction.FrozenControlEntry sa (sa.openInputs t.val base offsets ctl live ports bundles bits₀ owner headers)
      base (pub 0).val ctl offsets w supplied initial (readings (visited).owned.val.2.2))
    (controlEnd : ctl+37 ≤ sa.cube.header.header) (controlAt : control=ctl)
    (markBounds : ∀ c∈rc.cells t, ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ)
    (addresses : sa.FinishAddresses A ctl reserve axes groups cap width w query guesses gates)
    (scalars : let m := readings (visited).owned.val.2.2
      m (base+7)=sa.cube.cables ∧ m (base+9) ≤ sa.cube.maxRows ∧ m (base+11)=sa.cube.cells)
    {Orig : Type} (placed : ℕ → CellPacket.Placed Orig) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac (visited).reports.val.2.1
      (visited).reports.val.2.2).symm (visited).arguments
      ∃ input : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2, ScheduleClock.ProducedRoster sa
        (sa.controlRows t.val (pub 0).val offsets ctl live ports) (readings parts.1.val.2.2) placed geom extra input)
    (codes : ∀ e,sa.id e=(id e).val) :
    PrefixFinishRun sa S pr control fieldWidth bodyCap id team a rc t
      (fun u => (reportAssignmentEquiv (rc.cells u)).symm (src u)) A p := by
  have baseEq := frozen.frame
  subst base
  have restored := cut.header_on_frozen_control sa owner headers (visited).controls (visited).reports
    header frozen controlEnd controlAt alloc rfl scalars.1 scalars.2.1 scalars.2.2
  exact ofOwnedCut sa S pr control fieldWidth bodyCap id team a rc t A p src restored.choose
    offsets ctl live ports bundles bits₀ owner headers axis alloc sameFrame header deck ⟨frozen.ready,frozen.placement⟩
    markBounds query guesses gates addresses restored.choose_spec.2 placed geom extra production codes

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointScheduledPost
section
/-! # The actual owned lookup, header and sampled scanner in a joint private return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP VPVNP.BurstRAM FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyRAM DiagonalTallyMaterialize BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Physical
open BorderVNP.Cube.Padding.Banks TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open TeamContraction.JointHeader.PositiveFields ScheduleClock Crossing TeamScales CellPacketGeometry
open RoutingISA.Transmission RoutingISA.CompactMachine CellMacro.Generator Diagonal.Layout
open Diagonal.ExternalSew.Fragments Routing Cube.Scatter Cube.TeamRows Cube.Scatter.Assignment
open DiagonalTallyPacketEmit SignedTaskArena
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

variable {w R n : ℕ} (a : SignedTaskArena.Layout) (U : Fin (R+1) → PinStart SparseExterior.driver n w)
    (active : JointPrefix a.id U) (teamCount : a.cube.teams=R+1) (teamSlot : Fin (R+1))
    (offsets ctl live ports : ℕ)
local notation3 (prettyPrint := false) "asTeam" => Fin.cast teamCount.symm teamSlot
local notation3 (prettyPrint := false) "pub" => (U teamSlot).pub
local notation3 (prettyPrint := false) "mac" => install SparseExterior.driver n (U teamSlot).routines
local notation3 (prettyPrint := false) "V" => visits a.id U (active teamSlot)

variable {r t pins link inner : ℕ} {Edge : Type} {G : Wiring R r t pins link inner n Edge}
    {pin : Fin pins → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {placeOwner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {hist : Fin (R+1) → TeamHistory w} {locations : Fin (R+1) → Pins.Layout}
    {f₀ : ReturnedDelivery G pin ext wire D pp lp placeOwner origin stride hist locations}
    {g : SharedRows.Layout} {beforeOwned : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {group : Fin a.cube.header.d → Fin (R+1)}
    {owners : (Packet a.cube.n a.cube.header.d a.cube.header.blocks → Selector a.cube.n a.cube.K a.cube.h) →
      Fin a.cube.header.d → Fin (R+1)} {template : DiagonalTallyPacketEmit.Frame} {rowCount : ℕ}
    (writers : SharedWriters f₀ g beforeOwned)
    (symbols : SymbolFrame g (beforeOwned anchor) a.cube.header.blocks a.cube.K a.cube.h decl group)
    (handoff : OwnedHandoff f₀ g beforeOwned a.cube decl group template a.id rowCount (visitedOwnedScans (ar:=a.cube) (fun i => visits a.id U (active i))))
    {route : NativeAssignments.Routed (b := a.cube.b) (s := a.cube.s) owners}
    (receipt : ObservedOwned a.cube decl group (visitedOwnedScans (ar:=a.cube) (fun i => visits a.id U (active i))) owners (f₀.receivedRows g group) route)
    (demand : ℕ)
local notation3 (prettyPrint := false) "owner" => Fin.valEmbedding ∘ owners route.1
local notation3 (prettyPrint := false) "A" => bankData route.2 a.cube.header.packetBase a.cube.singleBank
local notation3 (prettyPrint := false) "X" => gadgetLookup a pub owner teamSlot.val demand A
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "ctrl" => a.controlRows teamSlot.val head offsets ctl live ports
local notation3 (prettyPrint := false) "parts" => (argumentVisitsEquiv pub mac (V).reports.val.2.1 (V).reports.val.2.2).symm (V).arguments
variable {Site E I Operand P : Type} [Fintype P] [Fintype Operand] {description p d B : ℕ}
    {label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d}
    {recv : Operand → Fin a.cube.cells} {incoming : Operand → ℕ} {assigned : ℕ → ℕ}
    (src : SparseCallInput ((U teamSlot).pub) (sparseMemory a.id U (active teamSlot)))
    {f : FragmentRows.Layout} {routed : ℕ → ℕ}
    (S : SparseReportSources Site E I P a.cube decl label recv incoming assigned teamSlot.val description p d
      a.cube.teams a.p.parameters B src f routed (a.controlRows teamSlot.val ((U teamSlot).pub 0).val offsets ctl live ports)
      (readings ((argumentVisitsEquiv (U teamSlot).pub (install SparseExterior.driver n (U teamSlot).routines)
        (visits a.id U (active teamSlot)).reports.val.2.1 (visits a.id U (active teamSlot)).reports.val.2.2).symm
        (visits a.id U (active teamSlot)).arguments).1.val.2.2))
local notation3 (prettyPrint := false) "rs" => S.reportRows (team := teamSlot)
local notation3 (prettyPrint := false) "L" => S.layout
local notation3 (prettyPrint := false) "weights" => LocalRow.weightLayout a.cube head (A).axis.val
local notation3 (prettyPrint := false) "teams" => LocalRow.teamLayout a.cube R

variable {bundles b : ℕ} (bundleOwner : Fin bundles → Fin a.cube.cells)
    (bundleHeader : Fin bundles → Packing.BottomReports.BundleHeader)
local notation3 (prettyPrint := false) "H" => a.openInputs teamSlot.val head offsets ctl live ports bundles b bundleOwner bundleHeader

include teamCount writers symbols handoff receipt in
/-- The original public writer and owned scan supply the gadget words. The
same sampled-source allocation, protected header and real argument return
then give a bounded private finish for every later successful team return. -/
theorem post_on_received_joint_prefix {q : ReportCursor} (axis : Fin (a.cube.n+1)) {initialMem : ℕ → ℕ}
    (scheduled : GroupWeights.ScheduleResult weights teams initialMem assigned)
    (image : GroupWeights.PhysicalImage weights initialMem a.cube.header.blocks a.cube.b a.cube.K a.cube.h
      decl label recv incoming) (stored : ∀ i : Fin a.cube.header.d, owner i = assigned ((teams).owners+i.val))
    (X₀ : ℕ) (positive : 0<a.cube.h*a.cube.b) (alphabet : 0<a.cube.header.d)
    (pass : (TeamBudget.Layout.mk (R+1) X₀ (teams).totals).Passes assigned)
    (original : List (ReportCell L))
    (seed : PreparedReportInput pub (V).controls.val.2.2 original q description)
    (same : eraseReportBits original=eraseReportBits rs)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) (L) original q)
    (pointers : LookupPointers (a.lookupFrame (X).frame.count) a.after.ids head (beforeOwned teamSlot))
    (openPlace : OpenSuffix.Placement H a.cube a.before head (readings (V).owned.val.2.2))
    (openReady : OpenSuffix.Ready H head (readings (V).owned.val.2.2) w)
    (zero : (L).zeroAddr=a.cube.stop) (width : (L).countWidth≤w)
    (source : ∀ c∈original, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w)
    (fit : (FragmentRows.Layout.fromFrame head (readings (V).reports.val.2.2)).Fits w (readings (V).reports.val.2.2))
    (pointer : readings (V).reports.val.2.2 (head+92)=ctl)
    (controls : ∀ j : Fin 37, readings (V).reports.val.2.2 (ctl+j.val)=a.controls j.val)
    (nc : (FragmentRows.Layout.fromFrame head (readings (V).reports.val.2.2)).host.count=a.cube.cables)
    (nr : readings (V).reports.val.2.2 (head+9)≤a.cube.maxRows) (cc : readings (V).reports.val.2.2 (head+11)=a.cube.cells)
    (production : ProducedRoster a ctrl (readings (parts).1.val.2.2) S.places S.geometry S.extra src)
    {reserve axes groups hdrCap subt u v k : ℕ} (startup : StartupArena)
    (addresses : a.FinishAddresses startup ctl reserve axes groups hdrCap subt w u v k)
    (fields : PositiveFields reserve axes groups hdrCap a.cube.teams a.dim subt)
    (initial : HeaderSeed a fields pub (rawAddress startup reserve axes groups hdrCap) teamSlot.val (V).owned.val.2.2)
    (headEq : head=startup.frame) (layout : (L).parameters=a.p.parameters ∧ (L).gadgets=a.p.report.gadgets)
    {boot : Memory w} {entries indices : ℕ}
    (readerAtOwned : ReaderKept startup entries indices boot ((U teamSlot).pins (active teamSlot).1).val.2.2 (V).owned.val.2.2)
    (readerCopied : entries*w≤ startup.copied) (readerIndices : indices≤ startup.count)
    {batch length logPower readerTicks : ℕ} {α ξ : ℝ}
    (windows : a.FinishWindows batch w p d B X₀
      ⌈publicWork (a.cube.n+1) α batch length (R+1)⌉₊
      ⌈localWork (a.cube.n+1) logPower α ξ batch length (R+1)⌉₊ readerTicks) :
    let P₀ := ⌈publicWork (a.cube.n+1) α batch length (R+1)⌉₊
    let L₀ := ⌈localWork (a.cube.n+1) logPower α ξ batch length (R+1)⌉₊
    let F := cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
      (argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s)
    let H₀ := TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
    ReaderKept startup entries indices boot ((U teamSlot).pins (active teamSlot).1).val.2.2 (active teamSlot).2.val.2.2 ∧
    ∀ (call : Returns callOwnedCells pub mac (active teamSlot).2.val.2.1 (active teamSlot).2.val.2.2)
      (z : Returns (finishExpansion signedOccurrences) pub mac call.val.2.1 call.val.2.2),
    Nonempty (PinStart.PhysicalPost (d:=a.dim) (width:=subt) teamSlot a P₀ L₀ F H₀
      pub mac call.val.2.1 call.val.2.2 z) := by
  intro P₀ L₀ F H₀
  have place : a.SparsePlacement head ctl := headEq.symm ▸ addresses.place
  have dim : (L).parameters+(L).gadgets≤2^w := by
    rw [layout.1,layout.2]
    exact addresses.reportDim.le
  have vertices : (X).frame.count ≤ a.p.report.vertices :=
    (CubeAllocation.team_count a.cube (A).axis owner teamSlot.val).trans_eq addresses.vertices
  have idsRoom : a.after.packed ≤ 2^w := by
    apply le_trans _ addresses.endFit.le
    dsimp only [Layout.endAddress,Layout.entry,DiagonalResidueRAM.gateBase,Layout.valuation,Layout.tallyBits,
      AfterTasks.localBase,AfterTasks.fresh,AfterTasks.descriptors,AfterTasks.refs]
    omega
  have captured := writers.returned_gadget_lookup a symbols handoff receipt teamSlot demand pointers idsRoom vertices addresses.digitsFit.le
  have prepared := seed.of_same same
  have allocated := alloc.of_same same
  have kept := keptToCalls_on_visits bundleOwner bundleHeader startup V axis openPlace openReady prepared allocated
    place fit pointer controls nc nr cc addresses.endFit addresses.position addresses.controlAbove addresses.geometryAbove S.places S.geometry S.extra src production
  rw [SignedPrep.visitsEquiv_outState] at kept
  have copied := kept.headerSeed fields headEq addresses.headerSize initial
  constructor
  · rw [visits_state a.id U (active teamSlot)]
    have atFrame : KeptToCalls startup startup.frame (V).owned.val.2.2 (V).arguments.val.2.2 := headEq ▸ kept
    exact atFrame.reader readerAtOwned readerCopied readerIndices
  intro call z
  let called := callAtArguments a.id U (active teamSlot) call
  have nativeWindows : a.FinishWindows batch w p d B X₀
      ⌈publicWork (a.cube.n+1) α batch length a.cube.teams⌉₊
      ⌈localWork (a.cube.n+1) logPower α ξ batch length a.cube.teams⌉₊ readerTicks := by
    simpa only [teamCount] using windows
  have finish := physicalPost_on_scheduled_visits (logPower:=logPower) a teamCount asTeam offsets ctl live ports owner demand A V src S
    scheduled image stored X₀ positive alphabet pass prepared allocated captured H openPlace openReady rfl rfl rfl rfl
    zero addresses.wordPos dim width (report_positions_of_same same source) place.primary addresses.sortedHi place.beforeControl addresses.ctlHi place fit pointer controls nc nr cc addresses.endFit production
    startup fields copied headEq layout vertices addresses.digitsFit.le (fun i => (addresses.idFit _).trans_eq layout.2.symm) addresses.headerSize addresses.position
    addresses.teamsFit addresses.widthFit called z nativeWindows
  have actual : Nonempty (PhysicalPost (d:=a.dim) (width:=subt) teamSlot a
      ⌈publicWork (a.cube.n+1) α batch length a.cube.teams⌉₊
      ⌈localWork (a.cube.n+1) logPower α ξ batch length a.cube.teams⌉₊ F H₀
      pub mac call.val.2.1 call.val.2.2 z) :=
    finish.map (fun record => record.reindex teamCount rfl rfl)
  simpa only [P₀,L₀,F,H₀,teamCount] using actual

include teamCount writers symbols handoff receipt in
/-- Join the actually submitted sparse source and original allocation to
the same elected team schedule. The native scanner may have returned any
tape at this prefix. Each team supplies its own physical source readback. -/
theorem post_on_launched_joint_prefix {q : ReportCursor} (axis : Fin (a.cube.n+1)) {initialMem : ℕ → ℕ}
    (scheduled : GroupWeights.ScheduleResult (LocalRow.weightLayout a.cube head decl.1.val) teams initialMem assigned)
    (image : GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube head decl.1.val) initialMem a.cube.header.blocks a.cube.b a.cube.K a.cube.h
      decl label recv incoming) (selected : owners route.1 =
        greedyOwner (blocks:=a.cube.header.blocks) (K:=a.cube.K) (h:=a.cube.h) R a.cube.b a.cube.s label recv incoming route.1)
    (X₀ : ℕ) (positive : 0<a.cube.h*a.cube.b) (alphabet : 0<a.cube.header.d)
    (pass : (TeamBudget.Layout.mk (R+1) X₀ (teams).totals).Passes assigned)
    {physicalLayout : ReportLayout} {atCell : Fin a.cube.cells → ReportCell physicalLayout}
    {original sampled : List (ReportCell physicalLayout)} {sites : ℕ → CellPacket.Placed Site}
    {geometry : ℕ → ℕ} {extra : ℕ → List CellSparse.Record} {submitted : ℕ → SparseExterior.Owned}
    (readback : S.LocalReadback (team:=teamSlot) geometry sites extra submitted atCell original sampled)
    (seeded : PreparedReportInput pub (V).controls.val.2.2 rs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) physicalLayout original q)
    (pointers : LookupPointers (a.lookupFrame (X).frame.count) a.after.ids head (beforeOwned teamSlot))
    (openPlace : OpenSuffix.Placement H a.cube a.before head (readings (V).owned.val.2.2))
    (openReady : OpenSuffix.Ready H head (readings (V).owned.val.2.2) w)
    (zero : physicalLayout.zeroAddr=a.cube.stop) (width : physicalLayout.countWidth≤w)
    (source : ∀ c∈original, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w)
    (reported : IssuedReportFrame a pub (V).reports.val.2.2 offsets ctl (D.directory pp lp).length)
    (directoryRoom : (D.directory pp lp).length ≤ a.cube.maxRows)
    (production : ProducedRoster a ctrl (readings (parts).1.val.2.2) sites geometry extra src)
    {reserve axes groups hdrCap subt u v k : ℕ} (startup : StartupArena)
    (addresses : a.FinishAddresses startup ctl reserve axes groups hdrCap subt w u v k)
    (fields : PositiveFields reserve axes groups hdrCap a.cube.teams a.dim subt)
    (initial : HeaderSeed a fields pub (rawAddress startup reserve axes groups hdrCap) teamSlot.val (V).owned.val.2.2)
    (headEq : head=startup.frame) (layout : physicalLayout.parameters=a.p.parameters ∧ physicalLayout.gadgets=a.p.report.gadgets)
    {boot : Memory w} {entries indices : ℕ}
    (readerAtOwned : ReaderKept startup entries indices boot ((U teamSlot).pins (active teamSlot).1).val.2.2 (V).owned.val.2.2)
    (readerCopied : entries*w≤ startup.copied) (readerIndices : indices≤ startup.count)
    {batch length logPower readerTicks : ℕ} {α ξ : ℝ}
    (windows : a.FinishWindows batch w p d B X₀
      ⌈publicWork (a.cube.n+1) α batch length (R+1)⌉₊
      ⌈localWork (a.cube.n+1) logPower α ξ batch length (R+1)⌉₊ readerTicks) :
    let P₀ := ⌈publicWork (a.cube.n+1) α batch length (R+1)⌉₊
    let L₀ := ⌈localWork (a.cube.n+1) logPower α ξ batch length (R+1)⌉₊
    let F := cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
      (argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s)
    let H₀ := TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
    ReaderKept startup entries indices boot ((U teamSlot).pins (active teamSlot).1).val.2.2 (active teamSlot).2.val.2.2 ∧
    ∀ (call : Returns callOwnedCells pub mac (active teamSlot).2.val.2.1 (active teamSlot).2.val.2.2)
      (z : Returns (finishExpansion signedOccurrences) pub mac call.val.2.1 call.val.2.2),
    Nonempty (PinStart.PhysicalPost (d:=a.dim) (width:=subt) teamSlot a P₀ L₀ F H₀
      pub mac call.val.2.1 call.val.2.2 z) := by
  obtain ⟨fr,_,compacted,_,cells,cables,_,words,sparse⟩ := reported
  obtain ⟨fit,pointer,controls,nc,nr,cc⟩ := fr.postReportWords a compacted cells cables words sparse directoryRoom
  have layoutEq := readback.layoutEq
  subst physicalLayout
  have same : eraseReportBits original=eraseReportBits rs := eq_of_heq readback.same
  have originalSeed := seeded.of_same same.symm
  have production' : ProducedRoster a ctrl (readings (parts).1.val.2.2) S.places S.geometry S.extra src := by
    rw [readback.placedEq,readback.geometryEq,readback.extraEq]
    exact production
  have declaration : Routed.trueDeclaration a.cube.b a.cube.s route.1=decl := receipt.observed.1
  have valid : passesLengths a.cube.b a.cube.s route.1 decl :=
    (passesLengths_iff ..).mpr declaration.symm
  have localAxis : (A).axis=decl.1 := congrArg Prod.fst declaration
  have stored (i : Fin a.cube.header.d) : owner i=assigned ((teams).owners+i.val) := by
    change (owners route.1 i).val=_
    rw [selected]
    exact (greedyOwner_stored scheduled route.1 valid label recv incoming image i).symm
  have elected : GroupWeights.ScheduleResult weights teams initialMem assigned := by rw [localAxis]; exact scheduled
  have physical : GroupWeights.PhysicalImage weights initialMem a.cube.header.blocks a.cube.b a.cube.K a.cube.h
      decl label recv incoming := by rw [localAxis]; exact image
  exact post_on_received_joint_prefix a U active teamCount teamSlot offsets ctl live ports writers symbols handoff receipt
    demand src S bundleOwner bundleHeader axis elected physical stored X₀ positive alphabet pass original originalSeed same
    alloc pointers openPlace openReady zero width source fit pointer controls nc nr cc production' startup addresses fields
    initial headEq layout readerAtOwned readerCopied readerIndices windows

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEmittedReportFrame
section
/-! # The compact report frame recovered at the actual sparse emission -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Evaluator.ScheduleClock TeamContraction.ProcessorSlots

variable {w : ℕ} {task : SignedTaskArena.Layout} {pub : Arg → Word w} {m : Memory w}
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "f" => Layout.fromFrame ((pub 0).val) (readings m)

/-- The real fragment return and the installed scalar controls recover the
complete report frame. The row count is measured on the original report RAM. -/
theorem SparseEmission.issuedFrame
    {fit : (Layout.fromFrame ((pub 0).val) (readings m)).Fits w (readings m)}
    {cells : task.fragments.cells=(Layout.fromFrame ((pub 0).val) (readings m)).cells}
    (e : SparseEmission task f m fit cells)
    (A : StartupArena) {ctl offsets reserve axes groups cap width query guesses gates rows : ℕ}
    (addresses : task.FinishAddresses A ctl reserve axes groups cap width w query guesses gates)
    (atFrame : head=A.frame)
    (geometry : SparseGeometry task f offsets ctl)
    (words : ∀ i : Fin 37, readings m (ctl+i.val)=task.controls i.val)
    (count : (f).count=rows) : IssuedReportFrame task pub m offsets ctl rows := by
  have low : head+112 ≤ ctl := by
    rw [atFrame]
    apply le_trans _ addresses.controlAbove
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase StartupArena.broadcastBase StartupArena.dense
    omega
  let actual := FragmentDirectoryInput.ofArena pub m task fit geometry.control words low
    (geometry.controller.trans (arena_order task).1) e.cables e.raw cells.symm addresses.endFit
  exact ⟨actual,fit,count,rfl,cells,e.cables,rfl,words,geometry⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDeployedFeasiblePost
section
/-! # Numerical inputs of the native post on the selected frozen signed task -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP BurstRAM TeamContraction.ProcessorSlots DiagonalTallyAllocation

/-- Static inputs common to all issued arguments on one deployed signed tape.
The bounds refer both to the original startup and to the frozen geometry. -/
structure Layout.DeployedFeasiblePost (task : Layout) (A : StartupArena) (dir : Packing.Directory.Layout)
    (ctl reserve axes groups cap w query guesses gates indices r wp wd digits outside publicCost localCost reader teams parameters scalars : ℕ) : Prop where
  addresses : task.FinishAddresses A ctl reserve axes groups cap w w query guesses gates
  windows : task.FinishWindows r w wp wd digits outside publicCost localCost reader
  teamCount : task.cube.teams=teams
  dimension : task.dim=parameters+scalars
  parametersAt : task.p.parameters=parameters
  scalarsAt : task.p.report.gadgets=scalars
  positive : 0<task.cube.h*task.cube.b
  alphabet : 0<task.cube.header.d
  directories : ∀ pp lp, (dir.directory pp lp).length+task.cube.header.d.choose 2 ≤ task.cube.maxRows
  readerCopied : (6+3*gates+query)*w≤A.copied
  readerIndices : indices≤A.count
  frameRoom : A.frame+30<2^w

namespace Layout.DeployedFeasiblePost

variable {task : Layout} {A : StartupArena} {D : Packing.Directory.Layout}
    {ctl reserve axes groups cap w query guesses gates indices r wp wd digits outside publicCost localCost reader teams parameters scalars : ℕ}
    (fit : task.DeployedFeasiblePost A D ctl reserve axes groups cap w query guesses gates indices r wp wd digits
      outside publicCost localCost reader teams parameters scalars)

include fit in
/-- The true scanner uses this task's two scratch banks, the cube sentinel
and one full physical word for each submitted counter. -/
theorem report (frame : ℕ) :
    let L := reportLayout task.before task.after frame ctl task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop
    L.zeroAddr=task.cube.stop ∧ L.countWidth=w ∧ L.parameters=task.p.parameters ∧ L.gadgets=task.p.report.gadgets :=
  ⟨rfl,fit.addresses.reportWidth,rfl,rfl⟩

include fit in
/-- Reading ordinary operand zero of the deployed packet bank yields the
untruncated frame address of the retained startup. -/
theorem headOfOperands {bits off : ℕ} (u : Fin A.teams) (packet : ReferencePacket w bits)
    (ordinary bank : Arg → Word w) (issued : bank=(A.operands u off packet).bank ordinary) :
    (bank 0).val=A.frame := by
  rw [issued]
  change A.frame % (2^w)=A.frame
  exact Nat.mod_eq_of_lt ((Nat.le_add_right A.frame 30).trans_lt fit.frameRoom)

end Layout.DeployedFeasiblePost
end RoutingISA.SignedTaskArena

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP VPVNP.BurstRAM
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots GeometryAdvice _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

open PackedHistoryCircuit PackedHistoryCircuit.TerminalCells CellPacketGeometry Packing.RoutingOutputs VPVNP.VerifierNetwork

/-- One physical chart and geometry receipt supply all scalar, directory and
startup bounds needed by the issued post, uniformly over the later returned
preparations, routing selectors and report words. -/
theorem JointSchedule.eventually_deployed_feasible_post (φ : K →+* F) (q : ℕ)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k headerFactor U degree lg : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let W := b.physical.word n
      let link := b.physical.link n
      let lit := literal s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let entries := (epochCopies S)^T*V
      let reserve := SeedPlan.profileReserve r n
      let symbols := alphabet s.α n
      let X := (R+1)*exterior ((s.τ:ℝ)/5) r n
      let cap := declarationCap cube.pred symbols (blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1)))
        cube.b cube.h cube.width
      let lim := f (adviceScale b.σ b.ρ n)
      Nonempty (SeedPlan S n r (start-1) T (width n s.α) headerFactor Q) →
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r W W W (lim+6)), reader.charge≤c*(lim+1)^k →
        let par := pairedTableParameters (l+1) size
        let scalars := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
        let len := PositiveFields.width reserve cube.pred symbols cap (R+1) (par+scalars) W
        let initial : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
        let query := Fintype.card (Board.Physical par (lim+6) W (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
        let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
        ∀ (desc field live p d depth chunks : ℕ),
          let ceiling := geometryGateCeiling U degree r n
          let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
          let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
          let cables := (boundary S start T).edges+4*((R+1)*V)
          let ordinary := signedGridOutputCount cables cells entries live 37 (Total p d)
          let outputs := ordinary+(2^depth+2^depth)
          let dest := Allocation.dest (initial.next+7*dir.candidates) reserve ceiling outputs field
          let ctl := controlsBase dest cables cells entries live
          let startWords := Retained.packetBase dest cables cells entries live 37
          let dirs := GeometryDirectories.published startWords p d (cells+1) chunks ctl (Total p d) depth
          let task := b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling outputs field dirs
          ∀ {Input History Port : Type} [Fintype Input] [Fintype History] [Fintype Port] {active : ℕ}
            (hist : Frame (Input ⊕ History) (Port ⊕ Unit)) (order : History ≃ Fin active) (fit : active ≤ reserve)
            (emit : Frame ((Input ⊕ Fin reserve) ⊕ Port) (Fin outputs × Fin field)) (x : Input → Bool),
            1 ≤ field → NativeGeometryReceipt U degree n r W (R+1) V entries hist order fit emit x →
            task.DeployedFeasiblePost initial dir ctl reserve cube.pred symbols cap W query guesses reader.gates
              ((par+2)*(lim+6)) r p d (Nat.clog 2 (r*(2*l+1)+1)) (exterior ((s.τ:ℝ)/5) r n)
              ⌈RoutingISA.Evaluator.publicWork (cube.pred+1) s.α r n (R+1)⌉₊
              ⌈RoutingISA.Evaluator.localWork (cube.pred+1) lg s.α ((s.τ:ℝ)/5) r n (R+1)⌉₊
              reader.charge (R+1) par scalars := by
  filter_upwards [b.eventually_frozen_signed_post_windows cube φ q f hf c k headerFactor U degree lg,
    b.physical.eventually_nativePackets (G:=G) (aux:=φ ∘ cube.table) (q:=q) f hf c k 1,
    eventually_ge_atTop 1] with n selected packets hn
  intro l index r R W link lit start V T entries reserve symbols X cap lim seed size ord common chart _ _
    reader charged par scalars len initial query guesses desc field live p d depth chunks ceiling dir
    cells cables ordinary outputs dest ctl startWords dirs task Input History Port _ _ _ active
    hist order fit emit x fieldPos receipt
  obtain ⟨addr,windows⟩ := selected l index seed chart reader charged desc field live p d depth chunks
    hist order fit emit x fieldPos receipt
  have counted : reader.packetBitCount=W*(6+3*reader.gates+query+81)+(par+2)*(lim+6) := rfl
  let sample := reader.nativePacket 0 0 0 0 0 (fun _ => 0)
  have budget := packets chart reader charged 0 0 0 0 0 (fun _ => 0)
  change 1*(sample.bits.length+_+_+1+_) < r at budget
  let dummy : ReaderPlacement W := ⟨0,0,0,0,0,0,0,0,fun _ => 0⟩
  have bitCount : sample.bits.length=reader.packetBitCount := reader.packetAt_length dummy
  have copied : reader.packetBitCount≤r := by omega
  have litPos : 1 ≤ lit := Nat.le_floor (by
    simpa using Real.one_le_rpow (by exact_mod_cast hn : 1≤(n:ℝ))
      (show 0 ≤ 1-(s.α:ℝ)/3 by linarith [s.alpha_small]))
  have readPins : (par+2)*(lim+6) ≤ initial.count := by
    change _ ≤ r*lit
    exact ((Nat.le_add_left _ _).trans (counted ▸ copied)).trans (Nat.le_mul_of_pos_right _ litPos)
  have readEntries : (6+3*reader.gates+query)*W ≤ initial.copied := by
    change _ ≤ reader.packetBitCount
    rw [counted,Nat.mul_comm (6+3*reader.gates+query)]
    exact (Nat.mul_le_mul_left W (Nat.le_add_right _ 81)).trans (Nat.le_add_right _ _)
  have groupPos : 0 < alphabet s.α n := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hn : 0<(n:ℝ)) _)
  refine ⟨addr,windows,rfl,rfl,rfl,rfl,cube.block_pos,groupPos,?_,readEntries,readPins,?_⟩
  · intro pp lp
    change (dir.directory pp lp).length+symbols.choose 2 ≤ dir.candidates+symbols.choose 2
    exact Nat.add_le_add_right (dir.directory_length_le pp lp) _
  · exact (task.reader_room initial addr.position readPins readEntries addr.endFit).1

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedWriterReportFrame
section
/-! # Compacted row count of the same returned writer and report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Evaluator ScheduleClock SignedTaskArena TeamContraction.ProcessorSlots
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

variable {w teams : ℕ} {task : SignedTaskArena.Layout} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {original reported later : Memory w}
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "f" => Layout.fromFrame ((pub 0).val) (readings reported)

set_option maxHeartbeats 900000 in
/-- A report and its retained writer agree on the number of populated raw
rows in their common frame, including reports with arbitrary guessed bits. -/
theorem SparseEmission.issuedWriterFrame
    {fit : (Layout.fromFrame ((pub 0).val) (readings reported)).Fits w (readings reported)}
    {cells : task.fragments.cells=(Layout.fromFrame ((pub 0).val) (readings reported)).cells}
    (e : SparseEmission task f reported fit cells)
    (A : StartupArena) {ctl offsets reserve axes groups cap width query guesses gates : ℕ}
    (addresses : task.FinishAddresses A ctl reserve axes groups cap width w query guesses gates)
    (atFrame : head=A.frame)
    (geometry : SparseGeometry task f offsets ctl)
    (controls : ∀ i : Fin 37, readings reported (ctl+i.val)=task.controls i.val)
    {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {owner : ℕ → Fin (teams+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (teams+1)} {pinLayout : Pins.Layout}
    {r s : Bank w} {events : List (TeamRAM.Event w)}
    (W : WriterHistory task.cube.n (Tally.selectorWidth task.cube.n task.cube.K task.cube.h) pub mac r original events s later)
    (done : ReturnedWriters task.cube dir pp lp owner decl group pinLayout W)
    {before : ℕ → ℕ} (words : ReportWords task head (readings original) before (readings reported) true) :
    IssuedReportFrame task pub reported offsets ctl (dir.directory pp lp).length := by
  apply e.issuedFrame A addresses atFrame geometry controls
  have field := words.frame_word 9 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
  have same := done.low (head+9) (by have := words.primary; omega)
  exact field.trans ((congrArg Fin.val same).symm.trans done.emission.demand.count.symm)

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalLocalReportAllocation
section
/-! # Allocating a returning team's own original report directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports DiagonalTallyAllocation RoutingISA
open SignedTaskArena FiniteEvaluator ReportDirectory Packing.BundleDirectory
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical BigOperators

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {N leaves copies : ℕ} (origin : Fin N ≃ Fin leaves × (Fin q → Deck (depth+2)))
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s) (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    (slot base : Fin N → ℕ) (bank : Fin N → ℕ → Bool)
    (task : SignedTaskArena.Layout) (home : Fin N → Fin task.cube.cells)
    (teamNumbers : Fin leaves × Fin copies ↪ Fin task.cube.teams)
    (params : GrammarLabel (Fin n × Bool) (Fin g) n ↪ Fin task.p.parameters)
    {frame ctl team offsets live nports b w : ℕ}

local notation3 (prettyPrint := false) "src" => W.retainedBundle (copies:=copies) position origin code sites edges ports channels groups slot base bank
local notation3 (prettyPrint := false) "prog" => task.openInputs team frame offsets ctl live nports N b home (ReportBundle.header ∘ src)
local notation3 (prettyPrint := false) "dir" => task.bundleLayout frame ctl N
local notation3 (prettyPrint := false) "ctrl" => task.controlRows team frame offsets ctl live nports
local notation3 (prettyPrint := false) "rep" => reportLayout task.before task.after frame ctl task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop
local notation3 (prettyPrint := false) "reserve" => reportBounds task.cube (leaves*GridHosts.tileCount q depth)
  (seedSiteCapacity n r q depth) task.p.parameters (Nat.clog 2 (r*(2*d.val+1)+1)) task.p.report.gadgets w

include teamNumbers params in
/-- The scanner's original cell list is allocated on the memory of this team's
own opening. Each stable source row comes from its real wired seed. -/
theorem localDirectory_allocation (axis : Fin (task.cube.n+1)) (owned : ℕ → ℕ)
    (digits : ℕ → Fin task.p.report.gadgets → Fin task.p.report.countWidth → Bool)
    (room : task.OpenRoom frame offsets ctl live nports N (2^b) w)
    (place : OpenSuffix.Placement prog task.cube task.before frame owned)
    (layout : task.p.report=reserve)
    {wp wd X P L reader : ℕ}
    (windows : task.FinishWindows r w wp wd (Nat.clog 2 (r*(2*d.val+1)+1)) X P L reader)
    (rpos : 1≤r) (stride : 3*(r*n)^2+1 ≤ task.cube.cellStride)
    (supplied : ∀ c : Fin task.cube.cells, owned (offsets+2*task.cube.cables+c.val) ≤ TeamScales.width n (1/5)) :
    let initial := grouped dir home src (OpenSuffix.hostImage frame owned)
    let original := directoryCells dir ctrl rep home src initial digits
    ReportAllocation task.before task.after (task.cube.cellWriter frame ctl axis) rep original task.after.reportCursor := by
  have ranges := physicalReportRows_room (copies:=copies) (fun _ : Fin leaves => W) position origin code
    (fun _ => sites) (fun _ => edges) ports channels groups slot base bank task.cube teamNumbers params
    task.p.report.gadgets w home
  have expanded : (∑ j,(src j).useCount) ≤ task.p.report.uses := by
    rw [layout]
    exact ranges.2.2.1
  have word : task.p.report.countWidth=w := congrArg Bounds.countWidth layout
  have uses : task.p.report.uses=task.cube.teams*(task.p.parameters*Nat.clog 2 (r*(2*d.val+1)+1)) :=
    congrArg Bounds.uses layout
  have receive c := windows.reportSupplyStride rpos (Nat.zero_lt_of_lt d.isLt) word uses stride
    src home expanded owned offsets c (supplied c)
  apply task.signedDirectoryAllocation home src place room axis digits receive
  · rw [layout]
    exact ranges.2.2.2
  · rw [layout]
    exact ranges.2.1
  · rw [layout]
    exact ranges.2.2.1

end Packing.DeckGrid.WiredWitness

namespace RoutingISA.SignedTaskArena

open FiniteEvaluator DiagonalTallyCellReports ReportDirectory Evaluator Packing RoutingOutputs DiagonalTallyAllocation

variable (task : Layout) {frame origin ports bundles R b w : ℕ} (u : Fin (R+1))
    (axis : Fin (task.cube.n+1)) (home : Fin bundles → Fin task.cube.cells)
    (payload : Fin bundles → ReportBundle)
local notation "table" => bases origin task.cube.cables task.cube.cells bundles
local notation "ctl" => controlsBase origin task.cube.cables task.cube.cells bundles ports
local notation "rows" => task.controlRows u.val frame (Bases.ends table) ctl (Bases.livePairs table) ports
local notation "file" => task.bundleLayout frame ctl bundles
local notation "rep" => reportLayout task.before task.after frame ctl task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop
local notation3 (prettyPrint := false) "prog" => task.openInputs u.val frame (Bases.ends table) ctl (Bases.livePairs table) ports
  bundles b home (ReportBundle.header ∘ payload)

/-- The raw directory allocated on the owned return is precisely the
source-cell list submitted to the sparse report scanner on this prefix.
Each cell reads its bank, supplied width and private width from its
actual retained publication. -/
theorem Layout.localDirectory_sourceCells (prof initial written owned : ℕ → ℕ)
    (entry : NativeEntry task.cube frame ctl axis R prof initial written)
    (keep : CubeAllocation.HostRetention task.cube frame initial written owned)
    (place : OpenSuffix.Placement prog task.cube task.before frame owned)
    (room : task.OpenRoom frame (Bases.ends table) ctl (Bases.livePairs table) ports bundles (2^b) w)
    (after : ℕ → ℕ)
    (assignment : ∀ c : Fin task.cube.cells, (rows).owner after c.val=(task.cube.receivingOwner frame axis R prof c.val).val)
    (digits : ℕ → Fin task.p.report.gadgets → Fin task.p.report.countWidth → Bool) :
    let middle := grouped file home payload (OpenSuffix.hostImage frame owned)
    directoryCells file rows rep home payload middle digits =
      sourceCells rep home payload u.val ((rows).owner after)
        (fun c => task.cube.cellBank+c*task.cube.cellStride)
        (fun c => initial ((table).ends+2*task.cube.cables+c))
        (fun c => initial ((table).livePairs+2*ports+c)) digits := by
  intro middle
  apply directoryCells_sourceCells rep file rows home payload middle rfl
  intro c hc
  have words := task.signedReportColumns u axis home payload prof initial written owned entry keep place room ⟨c,hc⟩
  exact ⟨words.1.trans (assignment ⟨c,hc⟩).symm,words.2⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end
end
