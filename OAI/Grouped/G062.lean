module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G058
public import OAI.Compact.P129
public import OAI.Compact.P118
public import OAI.Grouped.G037
public import OAI.Compact.P132
public import OAI.Grouped.G039
public import OAI.Grouped.G034
public import OAI.Grouped.G057
public import OAI.Fused.W0106
public import OAI.Grouped.G056
public import OAI.Fused.W0099
public import OAI.Fused.W0088
public import OAI.Grouped.G035
public import OAI.Grouped.G033
public import OAI.Fused.B0285x1
public import OAI.Compact.P120
public import OAI.Fused.W0086
public import OAI.Grouped.G049
public import OAI.Grouped.G050
public import OAI.Fused.W0072a
public import OAI.Grouped.G045

@[expose] public section

-- CLEAN MODULE OAI.Compact.P135
section


-- ORIGINAL MODULE OAI.Fused.W0119
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedSparseFields
section
/-! # Compact signed sparse inputs on every actual returned report row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.SparseExterior RoutingISA.CompactMachine
open Cube.Physical DiagonalTallyCellReports DiagonalTallyAllocation CellSparse
open scoped Classical
set_option maxHeartbeats 1400000

variable {D R r literalWidth link V g edges entries desc w : ℕ}
    (arena : SignedTaskArena.Layout) (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin arena.fragments.cells) (edgeID : N.Edge ↪ Fin edges)
    (head base : ℕ) (old : Memory w) (actual : Fin arena.fragments.cells → Memory w)
    (hg : 0<g) (room : r*(2*literalWidth+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ)
    (place : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)
    (input : FreePort R r literalWidth → Bool) (ends : Bool → LiveBit N cell → Bool)
    {description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : Bank w}
    (banks : CellBanks.Layout) (alloc : ReportAllocation arena.before arena.after banks l cs q)
    (seed : PreparedReportInput pub m cs q description)
    (header : CellPacket.WordsAt (readings m) l.headers (cs.flatMap ReportCell.headerWords))
    (run : Returns prepareCellReports pub mac s m)
local notation3 (prettyPrint := false) "mem" => readings run.val.2.2
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings run.val.2.2)
local notation3 (prettyPrint := false) "supplied" => fun n : ℕ => mem ((f).supplied+n)
local notation3 (prettyPrint := false) "bank" => fillFree hg room input (fun _ => false)
local notation3 (prettyPrint := false) "data" => endData N cell edgeID finProdFinEquiv.toEmbedding bank ends
local notation3 (prettyPrint := false) "dir" => freeDirectory R r literalWidth link V g entries desc
local notation3 (prettyPrint := false) "publication" =>
  readings (Directory.ISA.publish old head base (Packing.Directory.Layout.directory dir pp lp))
local notation3 (prettyPrint := false) "chosen" => (assignedReportReturnEquiv seed mac s).symm run

open RoutingISA.FragmentRows
set_option maxRecDepth 7200

include place alloc header in
/-- The choices of honest sparse cells made on the *same* returned report memory
assemble into the actual globally indexed fields of the sparse argument writer.
The incoming rows may use every possible count digit and source-box bit. -/
theorem returned_sparse_fields (fits : (f).Fits w mem) (hCells : arena.fragments.cells=(f).cells)
    (e : SparseEmission arena f run.val.2.2 fits hCells) {team offsets ctl live ports : ℕ}
    (src : ReportAssignments cs) (returned : (assignedReportReturnEquiv seed mac s).symm run=src)
    (host : Fin cs.length → Fin arena.fragments.cells)
    (bankStart : banks.bankStart=arena.cube.cellBank) (stride : banks.stride=arena.cube.cellStride)
    (wiring : CableRows N cell edgeID finProdFinEquiv.toEmbedding (f).host mem)
    (counts : ∀ v : Fin arena.fragments.cells, supplied v.val=suppliedSize N cell v)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1≤(pp j.val).2)
    (bases : ∀ v : Fin arena.fragments.cells, mem ((f).host.cells+2*v.val+1)=arena.cube.cellBank+v.val*arena.cube.cellStride)
    (read : SourceWords N cell edgeID finProdFinEquiv.toEmbedding hg room lp arena.cube.cellBank arena.cube.cellStride
      input ends (fun v => readings (actual v)))
    (original : readings old (head+8)=base) (apart : head+9<base)
    (len : ((dir).directory pp lp).length<2^w)
    (words : ∀ j : Fin ((dir).directory pp lp).length, ∀ x∈((dir).directory pp lp)[j.val].words, x<2^w)
    (ptr : mem (head+8)=publication (head+8)) (total : mem (head+9)=publication (head+9))
    (kept : ∀ addr, base≤addr → addr<base+7*((dir).directory pp lp).length → mem addr=publication addr)
    {n : ℕ} (packet : Fin cs.length → CellSparse.Directory) (pw : Fin cs.length → ℕ)
    (hn : 1≤n) (hw : 0<w) (hw' : w≤n) (window : arena.p.scratchStride=SignedTaskArena.scratchWindow n) :
    let R := arena.controlRows team head offsets ctl live ports
    let count := R.toLayout.before (readings e.output) arena.cube.cells
    let proposed := fun i : Fin cs.length => src.val.get (Fin.cast src.length.symm i)
    ∀ (roster : count=cs.length),
    (∀ i : Fin count, (host (Fin.cast roster i)).val=RoutingISA.TypedTaskBuilder.globalCell R.toLayout (readings e.output) i.val) →
    (∀ i, let c := host i; let r := proposed i
      c.val=r.number ∧ actual c=run.val.2.2 ∧ mem ((f).host.cells+2*c.val+1)=r.external ∧ supplied c.val=r.supplied) →
    (∀ i, let c := host i; let rr := proposed i
      let field : SparseExterior.Field := ⟨rr.supplied,spans ((f).stream mem) data c.val,rr.bits⟩
      (CompactFrame.pack w (Packet.input (packet i) (pw i) field.bytes)).length≤TeamScales.width n (1/2)) →
    ∃ rows : (j : Fin count) → SparseCell arena f run.val.2.2 data j.val,
      (∀ j,(rows j).number=host (Fin.cast roster j) ∧ (rows j).tail=(proposed (Fin.cast roster j)).bits) ∧
      ∀ i : Fin cs.length, let c := host i
        ((e.globalCells (team:=team) (frame:=head) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports)
          rows c.val).field).values=
            List.ofFn (Placement.endSupply N cell c edgeID finProdFinEquiv.toEmbedding bank ends)++(proposed i).bits := by
  intro R count proposed roster ownerOrder owned paid
  have all (i : Fin cs.length) :
      ∃ v : SparseCell arena f run.val.2.2 data i.val,
        v.number=host i ∧ v.tail=(proposed i).bits ∧
        (v.owned (fit:=fits) (cells:=hCells)).field.values=
          List.ofFn (Placement.endSupply N cell (host i) edgeID finProdFinEquiv.toEmbedding bank ends)++(proposed i).bits := by
    obtain ⟨key,executing,addr,supply⟩ := owned i
    have same : (chosen).val[i.val]'(i.isLt.trans_eq (chosen).length.symm)=proposed i := by cases returned; rfl
    exact same ▸ exists_returned_sparse_cell arena N cell edgeID head base old actual hg room pp lp place input ends banks
      alloc seed header run i (host i) fits hCells (same.symm ▸ key) executing (same.symm ▸ addr) (same.symm ▸ supply)
      bankStart stride wiring counts privateAfter bases read original apart len words ptr total kept (packet i) hn hw hw'
      window (same.symm ▸ paid i)
  let rows (j : Fin count) := (all (Fin.cast roster j)).choose
  refine ⟨rows,fun j => ⟨(all _).choose_spec.1,(all _).choose_spec.2.1⟩,?_⟩
  intro i c
  let j := Fin.cast roster.symm i
  have eq : Fin.cast roster j=i := Fin.ext rfl
  have here : c.val=RoutingISA.TypedTaskBuilder.globalCell R.toLayout (readings e.output) j.val :=
    (congrArg (fun t => (host t).val) eq.symm).trans (ownerOrder j)
  rw [here,e.globalCells_at (team:=team) (frame:=head) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows j]
  exact (all i).choose_spec.2.2

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPaidReturnedSparseFields
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Paying honest sparse rows using their actual ordered source spans -/

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.SparseExterior RoutingISA.CompactMachine
open Cube.Physical DiagonalTallyCellReports DiagonalTallyAllocation CellSparse
open scoped Classical
set_option maxHeartbeats 1400000

variable {D R r literalWidth link V g edges entries desc w : ℕ}
    (arena : SignedTaskArena.Layout) (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin arena.fragments.cells) (edgeID : N.Edge ↪ Fin edges)
    (head base : ℕ) (old : Memory w) (actual : Fin arena.fragments.cells → Memory w)
    (hg : 0<g) (room : r*(2*literalWidth+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ)
    (place : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)
    (input : FreePort R r literalWidth → Bool) (ends : Bool → LiveBit N cell → Bool)
    {description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : Bank w}
    (banks : CellBanks.Layout) (alloc : ReportAllocation arena.before arena.after banks l cs q)
    (seed : PreparedReportInput pub m cs q description)
    (header : CellPacket.WordsAt (readings m) l.headers (cs.flatMap ReportCell.headerWords))
    (run : Returns prepareCellReports pub mac s m)
local notation3 (prettyPrint := false) "mem" => readings run.val.2.2
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings run.val.2.2)
local notation3 (prettyPrint := false) "supplied" => fun n : ℕ => mem ((f).supplied+n)
local notation3 (prettyPrint := false) "bank" => fillFree hg room input (fun _ => false)
local notation3 (prettyPrint := false) "data" => endData N cell edgeID finProdFinEquiv.toEmbedding bank ends
local notation3 (prettyPrint := false) "dir" => freeDirectory R r literalWidth link V g entries desc
local notation3 (prettyPrint := false) "publication" =>
  readings (Directory.ISA.publish old head base (Packing.Directory.Layout.directory dir pp lp))
local notation3 (prettyPrint := false) "chosen" => (assignedReportReturnEquiv seed mac s).symm run

open RoutingISA.FragmentRows
set_option maxRecDepth 7200

include place alloc header in
/-- Before the full argument is available, the report's actual publication already proves
ordered spans. A proposed-row budget may use them to pay the genuine sparse row constructor. -/
theorem paid_returned_sparse_fields (fits : (f).Fits w mem) (hCells : arena.fragments.cells=(f).cells)
    (e : SparseEmission arena f run.val.2.2 fits hCells) {team offsets ctl live ports : ℕ}
    (src : ReportAssignments cs) (returned : (assignedReportReturnEquiv seed mac s).symm run=src)
    (host : Fin cs.length → Fin arena.fragments.cells)
    (bankStart : banks.bankStart=arena.cube.cellBank) (stride : banks.stride=arena.cube.cellStride)
    (wiring : CableRows N cell edgeID finProdFinEquiv.toEmbedding (f).host mem)
    (counts : ∀ v : Fin arena.fragments.cells, supplied v.val=suppliedSize N cell v)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1≤(pp j.val).2)
    (bases : ∀ v : Fin arena.fragments.cells, mem ((f).host.cells+2*v.val+1)=arena.cube.cellBank+v.val*arena.cube.cellStride)
    (read : SourceWords N cell edgeID finProdFinEquiv.toEmbedding hg room lp arena.cube.cellBank arena.cube.cellStride
      input ends (fun v => readings (actual v)))
    (original : readings old (head+8)=base) (apart : head+9<base)
    (len : ((dir).directory pp lp).length<2^w)
    (words : ∀ j : Fin ((dir).directory pp lp).length, ∀ x∈((dir).directory pp lp)[j.val].words, x<2^w)
    (ptr : mem (head+8)=publication (head+8)) (total : mem (head+9)=publication (head+9))
    (kept : ∀ addr, base≤addr → addr<base+7*((dir).directory pp lp).length → mem addr=publication addr)
    {n : ℕ} (packet : Fin cs.length → CellSparse.Directory) (pw : Fin cs.length → ℕ)
    (hn : 1≤n) (hw : 0<w) (hw' : w≤n) (window : arena.p.scratchStride=SignedTaskArena.scratchWindow n) :
    let R := arena.controlRows team head offsets ctl live ports
    let count := R.toLayout.before (readings e.output) arena.cube.cells
    let proposed := fun i : Fin cs.length => src.val.get (Fin.cast src.length.symm i)
    ∀ (roster : count=cs.length),
    (∀ i : Fin count, (host (Fin.cast roster i)).val=RoutingISA.TypedTaskBuilder.globalCell R.toLayout (readings e.output) i.val) →
    (∀ i, let c := host i; let r := proposed i
      c.val=r.number ∧ actual c=run.val.2.2 ∧ mem ((f).host.cells+2*c.val+1)=r.external ∧ supplied c.val=r.supplied) →
    ((∀ i, SparseExterior.Ordered (supplied (host i).val) 0
        (spans ((f).stream mem) data (host i).val)) →
      ∀ i, let c := host i; let rr := proposed i
      let field : SparseExterior.Field := ⟨rr.supplied,spans ((f).stream mem) data c.val,rr.bits⟩
      (CompactFrame.pack w (Packet.input (packet i) (pw i) field.bytes)).length≤TeamScales.width n (1/2)) →
    ∃ rows : (j : Fin count) → SparseCell arena f run.val.2.2 data j.val,
      (∀ j,(rows j).number=host (Fin.cast roster j) ∧ (rows j).tail=(proposed (Fin.cast roster j)).bits) ∧
      ∀ i : Fin cs.length, let c := host i
        ((e.globalCells (team:=team) (frame:=head) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports)
          rows c.val).field).values=
            List.ofFn (Placement.endSupply N cell c edgeID finProdFinEquiv.toEmbedding bank ends)++(proposed i).bits := by
  intro R count proposed roster order owned pay
  have sorted (i : Fin cs.length) := (published_report_spans (entries:=entries) (desc:=desc) N cell edgeID head base old
    run.val.2.2 actual hg room pp lp arena.cube.cellBank arena.cube.cellStride place input ends (host i)
    (proposed i).bits wiring counts privateAfter bases read original apart len words ptr total kept).1
  exact returned_sparse_fields (entries:=entries) (desc:=desc) arena N cell edgeID head base old actual hg room
    pp lp place input ends banks alloc seed header run fits hCells e src returned host bankStart stride wiring counts
    privateAfter bases read original apart len words ptr total kept packet pw hn hw hw' window roster order owned (pay sorted)

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceReportSparseLaunch
section
/-! # Compact sparse cells launched from the actual selected report inverse -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyCellReports

/-- The actual report return, decoded in the received source's row order. -/
theorem ReportArgumentCut.assignment {w n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {mem : Memory w}
    {s : Bank w} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {ret : Returns prepareCellReports pub mac s mem} {rows : ReportAssignments cs}
    (cut : ReportArgumentCut ret rows q n) :
    (assignedReportReturnEquiv cut.seed mac s).symm ret=rows := by
  change reportAssignmentEquiv cs ((reportReturnEquiv cut.seed mac s).symm ret)=rows
  rw [←cut.chosen,Equiv.apply_symm_apply]

end RoutingISA.Evaluator.SignedPrep

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.SparseExterior RoutingISA.CompactMachine
open Cube.Physical DiagonalTallyCellReports DiagonalTallyAllocation CellSparse
open scoped Classical
set_option maxHeartbeats 1400000

variable {D R r literalWidth link V g edges entries desc w : ℕ}
    (arena : SignedTaskArena.Layout) (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin arena.fragments.cells) (edgeID : N.Edge ↪ Fin edges)
    (head base : ℕ) (old : Memory w) (actual : Fin arena.fragments.cells → Memory w)
    (hg : 0<g) (room : r*(2*literalWidth+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ)
    (place : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)
    (input : FreePort R r literalWidth → Bool) (ends : Bool → LiveBit N cell → Bool)
    {description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : Bank w}
    (banks : CellBanks.Layout) (alloc : ReportAllocation arena.before arena.after banks l cs q)
    (header : CellPacket.WordsAt (readings m) l.headers (cs.flatMap ReportCell.headerWords))
    (run : Returns prepareCellReports pub mac s m)
local notation3 (prettyPrint := false) "mem" => readings run.val.2.2
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings run.val.2.2)
local notation3 (prettyPrint := false) "supplied" => fun n : ℕ => mem ((f).supplied+n)
local notation3 (prettyPrint := false) "bank" => fillFree hg room input (fun _ => false)
local notation3 (prettyPrint := false) "data" => endData N cell edgeID finProdFinEquiv.toEmbedding bank ends
local notation3 (prettyPrint := false) "dir" => freeDirectory R r literalWidth link V g entries desc
local notation3 (prettyPrint := false) "publication" =>
  readings (Directory.ISA.publish old head base (Packing.Directory.Layout.directory dir pp lp))
local notation3 (prettyPrint := false) "chosen" => (assignedReportReturnEquiv seed mac s).symm run

open RoutingISA.FragmentRows
set_option maxRecDepth 7200


open RoutingISA.Evaluator.SignedPrep

/-- At the original control return, the source-ordered report cut supplies
both the physical inputs and the proposal equality of the sparse launcher. -/
noncomputable abbrev returnedSparseFieldsOnCut
    (src : ReportAssignments cs) (cut : ReportArgumentCut run src q description)
    (fits : (f).Fits w mem) (hCells : arena.fragments.cells=(f).cells)
    (e : SparseEmission arena f run.val.2.2 fits hCells) (team offsets ctl live ports : ℕ) :=
  returned_sparse_fields (entries:=entries) (desc:=desc) arena N cell edgeID head base old actual hg room pp lp place input ends banks alloc cut.seed header run
    fits hCells e (team:=team) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) src cut.assignment

end Diagonal.ExternalSew.Fragments

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)

set_option maxHeartbeats 170000
set_option maxRecDepth 6500


/-- On every jointly supported candidate, use the actual chronological control
and report return to provide an original source-ordered launcher cut; every
digit used by the subsequent compact field is this proposal's digit. -/
theorem PreparationFrame.sourceEquiv_sparse_proposal (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) (u : Fin (R+1)) :
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
    let raw := declaredWords ar owners decl q.val
    let a : Matching ar owners decl raw.val := ⟨q.val.val,q.val.property,rfl⟩
    let checked : Subtype (B raw).pins := ⟨a,(agree.pins raw a).mpr q.property⟩
    let data := (B raw).localRows checked u
    let v := (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    ∃ cut : ReportArgumentCut v.reports (reports u) data.cursor data.description,
      (assignedReportReturnEquiv cut.seed (mac full.1 u) v.controls.val.2.1).symm v.reports=reports u := by
  intro full raw a checked data v
  obtain ⟨cut⟩ := F.sourceEquiv_report_cut fixed S B agree q reports u
  exact ⟨cut,cut.assignment⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalProposedReportSeedWords
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Initial six-word rows and the chronological choices of a prepared report -/

namespace DiagonalTallyCellReports

open RoutingISA DiagonalTallyAllocation

private theorem headerWordCount {l : ReportLayout} (cs : List (ReportCell l)) :
    (cs.flatMap ReportCell.headerWords).length=6*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,ih]
                    change 6+6*cs.length=6*(cs.length+1)
                    omega

private theorem readSourceRows {l : ReportLayout} {w desc : ℕ} (cs : List (ReportCell l))
    (q : ReportCursor) (p : ℕ) (mem : ℕ → ℕ) (inputs : cellInputs w desc cs q p mem)
    (clear : ∀ t∈cellWrites cs q, ∀ j<6*cs.length, p+j<t.address ∨ t.address+t.data.length≤p+j) :
    CellPacket.WordsAt mem p (cs.flatMap ReportCell.headerWords) := by
  induction cs generalizing q p mem with
  | nil => intro i; exact Fin.elim0 i
  | cons c cs ih =>
    have head := inputs.1.1.row
    have tail := ih (c.after q) (p+6) (c.image q mem) inputs.2 (fun t ht j hj => by
      have keep := clear t (List.mem_append_right _ ht) (6+j)
        (by simp only [List.length_cons]; omega)
      simpa only [Nat.add_assoc] using keep)
    intro i
    change mem (p+i.val)=(c.headerWords++cs.flatMap ReportCell.headerWords)[i.val]
    by_cases h : i.val<c.headerWords.length
    · simpa only [List.getElem_append_left h] using head ⟨i.val,h⟩
    · have len : c.headerWords.length=6 := rfl
      have bound : i.val-6<(cs.flatMap ReportCell.headerWords).length := by
        have hi := i.isLt
        simp only [List.flatMap_cons,List.length_append,len] at hi
        omega
      have previous := tail ⟨i.val-6,bound⟩
      have idx : p+6+(i.val-6)=p+i.val := by omega
      rw [idx] at previous
      have preserved : c.image q mem (p+i.val)=mem (p+i.val) := by
        rw [ReportCell.writes_image]
        apply writes_outside
        intro t ht
        exact clear t (List.mem_append_left _ ht) i.val
          ((headerWordCount (c::cs)) ▸ i.isLt)
      rw [preserved] at previous
      simpa only [List.getElem_append_right (Nat.le_of_not_gt h),len] using previous

private theorem sampledHeaders {l : ReportLayout} (a : ℕ → Bool) (cs : List (ReportCell l)) (p : ℕ) :
    (tapeCells a p cs).flatMap ReportCell.headerWords=cs.flatMap ReportCell.headerWords := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih => simp only [tapeCells,List.flatMap_cons,ReportCell.withTape_headerWords,ih]

open Evaluator.SignedPrep VPVNP.BurstRAM

/-- A fitted scanner reads the actual initial six-word header of every row. Its preceding rows can
write the receiving banks and the packed output, while the header address remains between them. -/
theorem _root_.OAI.Computability.BorderVNP.RoutingISA.Evaluator.SignedPrep.PreparedReportInput.physicalHeaders
    {w desc : ℕ} {pub : Arg → Word w} {mem : Memory w} {l : ReportLayout}
    {cs : List (ReportCell l)} {q : ReportCursor} (seed : PreparedReportInput pub mem cs q desc)
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    (alloc : ReportAllocation pre post banks l cs q) :
    CellPacket.WordsAt (readings mem) l.headers (cs.flatMap ReportCell.headerWords) := by
  let a : ℕ → Bool := fun _ => false
  let rows := tapeCells a 0 cs
  have h := alloc.tape a 0
  have low : pre.merged≤pre.six := by simp only [BeforeTasks.six,BeforeTasks.four]; omega
  have high : pre.six+6*pre.bound.cells≤post.packed := by
    have fit := alloc.preBefore
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges] at fit
    simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]
    omega
  have size : rows.length≤pre.bound.cells := h.owned_le
  rw [←sampledHeaders a cs 0]
  apply readSourceRows rows q l.headers (readings mem) (seed.inputs a)
  intro t ht j hj
  rcases h.write_bank_interval t ht with left|right
  · exact Or.inr (by rw [alloc.headers]; omega)
  · have after := right.1
    exact Or.inl (by rw [alloc.headers]; omega)

end DiagonalTallyCellReports

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyCellReports

/-- The original report choices can be decoded with any fitted scanner on these same rows. -/
theorem ReportArgumentCut.assignmentWithSeed {w j n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {reg : Bank w} {mem : Memory w} {ret : Returns prepareCellReports pub mac reg mem}
    {l : ReportLayout} {cs : List (ReportCell l)} {src : ReportAssignments cs} {q p : ReportCursor}
    (cut : ReportArgumentCut ret src q j) (seed : PreparedReportInput pub mem cs p n) :
    (assignedReportReturnEquiv seed mac reg).symm ret=src := by
  have observed := (reportReturnEquiv_recover seed mac reg ret).symm.trans
    (reportReturnEquiv_recover cut.seed mac reg ret)
  have same := List.ofFn_injective observed
  change reportAssignmentEquiv cs ((reportReturnEquiv seed mac reg).symm ret)=src
  rw [same]
  exact cut.assignment

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedReportSplice
section
/-! # The native builder's ordered sidecar on every sampled report path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports



private theorem taped_take_cursor {l : ReportLayout} (tape : ℕ → Bool) (cs : List (ReportCell l))
    (p i : ℕ) (q : ReportCursor) :
    ((tapeCells tape p cs).take i).foldl (fun a c => c.after a) q=(cs.take i).foldl (fun a c => c.after a) q := by
  induction cs generalizing p i q with
  | nil => rfl
  | cons c cs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have after : (c.withTape tape p).after q=c.after q := OAI.Computability.BorderVNP.RoutingISA.Evaluator.ScheduleClock.bundleCursor_tape ..
      simp only [tapeCells,List.take_succ_cons,List.foldl_cons,after,ih]

/-- Arbitrary report guesses keep the actual cumulative cursor at each
visited ordinal, even for an empty bundle list. -/
theorem ReportAssignments.take_cursor {l : ReportLayout} {cs : List (ReportCell l)}
    (rows : ReportAssignments cs) (i : ℕ) (q : ReportCursor) :
    (rows.val.take i).foldl (fun a c => c.after a) q=(cs.take i).foldl (fun a c => c.after a) q := by
  let tape := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs tape=rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  rw [←same]
  exact taped_take_cursor _ cs 0 i q

end DiagonalTallyCellReports

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM DiagonalTallyCellReports DiagonalTallyAllocation CellSparse Packet

variable {w description : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} {a : SignedTaskArena.Layout} {banks : CellBanks.Layout} {rl : ReportLayout}
    {cs : List (ReportCell rl)} {q : ReportCursor} (alloc : ReportAllocation a.before a.after banks rl cs q)
    (seed : PreparedReportInput pub m cs q description) (r : Returns prepareCellReports pub mac s m) (i : Fin cs.length)
    {f : FragmentRows.Layout} {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells}
    (e : FragmentRows.SparseEmission a f r.val.2.2 fit cells) (b : TypedTaskBuilder.Layout) (next : Memory w)
    (image : readings next=b.published (readings e.output))
    (low : b.frame+112≤a.fragments.limit) (control : f.control+37≤a.fragments.limit)
    (high : a.before.limit≤b.calls ∧ a.before.limit≤b.tasks)
local notation3 (prettyPrint := false) "chosen" => (assignedReportReturnEquiv seed mac s).symm r
local notation3 (prettyPrint := false) "row" => (chosen).val[i.val]'(i.isLt.trans_eq (chosen).length.symm)
local notation3 (prettyPrint := false) "cursor" => ((chosen).val.take i.val).foldl (fun a c => c.after a) q

include alloc image low control high in
/-- Decode the live builder memory at the supplement and counter pointers
of this very sampled row. Both cursor and record order refer to the
actual return before fragment emission and compact task production. -/
theorem returned_binding_rows_at_builder :
    readBindingRows (readings next) (rl.supplement+(row).number*rl.supplementStride) (rl.counters+2*(row).number) =
      bindingRows (row).bundles ((row).localStart cursor) := by
  have saved := supplement_at_builder alloc seed r i e b next image low control high
  have number := congrArg ReportCell.number ((chosen).row_eq i)
  change (row).number=cs[i.val].number at number
  rw [number,(chosen).take_cursor i.val q,assigned_bindingRows (chosen) i]
  exact saved.readBindingRows

include alloc image low control high in
/-- The native typed packet appends the exact binding sequence at this
physical ordinal. This identifies every successful merged source, including
before any report guard has been tested. -/
theorem returned_typed_binding_rows {Site : Type} (o : CellPacket.Supplement.Batch.Owned Site)
    {taskBase ctlBase : ℕ} (parsed : MergeFields o taskBase ctlBase i.val next)
    (counters : o.layout.counters=rl.counters+2*(row).number)
    (supplement : o.layout.supplement=rl.supplement+(row).number*rl.supplementStride) :
    o.extra=bindingRows (row).bundles ((row).localStart cursor) := by
  have saved := supplement_at_builder alloc seed r i e b next image low control high
  have number := congrArg ReportCell.number ((chosen).row_eq i)
  change (row).number=cs[i.val].number at number
  rw [number] at counters supplement
  rw [(chosen).take_cursor i.val q,assigned_bindingRows (chosen) i]
  exact saved.mergeRows parsed counters supplement

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorReturnedRowOperands
section
/-! # The finite scalar cell's actual word counts and seven-word launch operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.FiniteFields

open Crossing Packing Packing.Inherited FrozenTape CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork FinalReports FiniteEvaluator RoutingISA
open scoped Classical BigOperators

variable {a m n C k w d entries : ℕ} {σ O : Type} [Fintype σ]
    (F : Fields a m n C d k w σ) (boxes : Fin a → List (Source.Box O)) (entry : Fin entries → Fin a)
    (arena stride gap desc g digits : ℕ)
    {D : ℕ} {P A : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → A) (number : A ≃ Fin C) (state : N.Site → Site)
    (sid : N.Site ↪ Fin a) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)
local notation "placedCell" => number ∘ cell
local notation3 (prettyPrint := false) "widths" => fun v => (state v).size
local notation3 (prettyPrint := false) "rowSite" c => Merged.site N cell c sid edges ports state

/-- Reindexing the cell names changes none of the native merged work, incoming, or
total widths; both enumerations are compared to the same natural slot number. -/
theorem numbered_bank_words (c : A) :
    guessedSize N placedCell (number c)+siteSize N placedCell (number c) widths = (rowSite c).work ∧
    suppliedSize N placedCell (number c) = (rowSite c).incoming := by
  let code := number.toEmbedding.trans Fin.valEmbedding
  have numeric := Merged.CellKey.bankSizes N placedCell Fin.valEmbedding (number c) state
  have original := Merged.CellKey.bankSizes N cell code c state
  exact ⟨congrArg₂ (·+·) (numeric.1.symm.trans original.1) (numeric.2.1.symm.trans original.2.1),
    numeric.2.2.symm.trans original.2.2⟩

variable {x : σ → Bool} (physical : Represents N (number ∘ cell) (fun v => (state v).size) sid edges ports F x)
    (sizeFit : ∀ c, guessedSize N (number ∘ cell) c+siteSize N (number ∘ cell) c (fun v => (state v).size)+
      suppliedSize N (number ∘ cell) c < 2^w)
    {cap h t : ℕ} {R B U V : Type} (S : Schema R B) (L : Schema U V)
    (sh : ∀ r, (S.tags r).length ≤ cap) (lh : ∀ r, (L.tags r).length ≤ cap)
    (sx : Pins R B h → Bool) (ly : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 (prettyPrint := false) "args" => operand F boxes entry arena stride gap desc g digits (x:=x)
local notation3 (prettyPrint := false) "dir" => History.directory S L boxes sh lh (priv g digits) (rep g digits)
  args sx ly cells off box

include physical sizeFit in
/-- The actual transposed finite-field report emitter writes precisely the named
cell's private work count and its bit-major scalar count positions. -/
theorem directory_named (c : A) (room : (rowSite c).size+digits*g ≤ 2^w) :
    (dir).privateWires (number c).castSucc=(rowSite c).work ∧
      (dir).reports (number c).castSucc=Reports.fields (rowSite c).size g digits := by
  obtain ⟨work,input⟩ := numbered_bank_words N cell number state sid edges ports c
  have size := congrArg₂ (·+·) work input
  change _ = (rowSite c).size at size
  have info := directory_real F boxes entry arena stride gap desc g digits N placedCell state sid edges ports
    physical sizeFit S L sh lh sx ly cells off box (number c) (size ▸ room)
  exact ⟨info.1.trans work,info.2.trans (congrArg (fun n => Reports.fields n g digits) size)⟩

end CellPacketGeometry.History.Native.FiniteFields

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.Inherited CellSparse Packet CellPacketGeometry CellPacketGeometry.SiteWords
open RoutingISA RoutingISA.CellPacket RoutingISA.CellPacket.Supplement RoutingISA.TypedTaskBuilder
open scoped Classical

variable {D C s e p slots : ℕ} {P A Orig : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → A) (number : A ≃ Fin C)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin e) (portID : P ↪ Fin p) (state : N.Site → Site)
    (owners : Fin s → Fin C) (aligned : ∀ v, owners (siteID v)=number (cell v))
    (D₀ : SiteWords.Directory (Fin slots) Orig (C+1)) (places : ℕ → Placed Orig)
    (shape : TypedBatch.SourceShape (fun c : Fin (C+1) => places c.val) D₀)
    (fs : Orig → List Factor) (g digits : ℕ) (c : A)
local notation3 (prettyPrint := false) "row" => site N cell c siteID edgeID portID state

include shape aligned in
/-- After the physical task scan chooses this global cell number, the rebasing of
the descriptor, external, scratch and burst pointers preserves the exact sparse
directory and work count consumed by the finite validator. The single directory
readback is the canonical row supplied by the terminal geometry return. -/
theorem produced_row_operands (l : CellControlRows.Layout) (mem : ℕ → ℕ) (geom : ℕ → ℕ)
    (i : ℕ) (ordinal : globalCell l.toLayout mem i=(number c).val)
    (orig : (places (number c).val).factors=fs)
    (actual : (D₀.placed (number c).castSucc 0 (fun _ => 0) fs 0 0 0 0 0 []).directory =
      FinalCell.directory (fun j => (owners j).val) N (fun v => (number (cell v)).val)
        siteID edgeID portID state (number c).val (D₀.reports (number c).castSucc))
    (fields : D₀.privateWires (number c).castSucc=(row).work ∧
      D₀.reports (number c).castSucc=Reports.fields (row).size g digits) :
    let owned := Batch.produced l mem places geom (fun _ => []) i
    owned.placed.directory=Placement.packet N cell c siteID edgeID portID state (Reports.fields (row).size g digits) ∧
      owned.placed.privateWires=(row).work := by
  have h := shape.privateWires (number c).castSucc
  have same : (places (number c).val).directory =
      (D₀.placed (number c).castSucc 0 (fun _ => 0) fs 0 0 0 0 0 []).directory := by
    change CellSparse.Directory.mk ((places (number c).val).boxes.map (Source.factors (places (number c).val).factors))
      (places (number c).val).rows (places (number c).val).reports = _
    rw [orig,show (places (number c).val).boxes = _ from shape.boxes (number c).castSucc,
      show (places (number c).val).rows = _ from shape.records (number c).castSucc,
      show (places (number c).val).reports = _ from shape.reports (number c).castSucc]
    rfl
  have source := (same.trans actual).trans (CellKey.packet_directory N cell c siteID
    (number.toEmbedding.trans Fin.valEmbedding) (fun j => (owners j).val) (fun v => congrArg Fin.val (aligned v))
    edgeID portID state (D₀.reports (number c).castSucc)).symm
  rw [fields.2] at source
  change (places (globalCell l.toLayout mem i)).directory = _ ∧ (places (globalCell l.toLayout mem i)).privateWires = _
  rw [ordinal]
  exact ⟨source,h.trans fields.1⟩

end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOwnedReportExtentRows
section
/-! # The report extent bound on the native owner's actual cell directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open VPVNP.BurstRAM Packing RoutingISA TypedTaskBuilder
open CellControlRows

/-- Reading the completed cell-control publisher, every reported row has
the stated supply and every owned global cell has an actual report row. -/
theorem directoryCells_published_inputs (d : BundleDirectory.Layout) (rows : CellControlRows.Layout) (l : ReportLayout)
    (home : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)
    (m : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    {w : ℕ} (room : rows.Room w) :
    let cs := directoryCells d rows l home source m counts
    (∀ r∈cs, rows.published m (rows.offsets+2*rows.cables+r.number)=r.supplied) ∧
    ∀ c<rows.cells, rows.published m (rows.banks+2*c)=rows.team → ∃ r∈cs,r.number=c := by
  intro cs
  have kept (c : ℕ) (hc : c<rows.cells) (z : ℕ) (hz : rows.inputs c z) : rows.published m z=m z := by
    have protectedWord := room.inputApart c hc z hz
    have diff : z≠rows.frame+90 := fun eq => protectedWord (.inr (.inr eq))
    rw [CellControlRows.Layout.published,Function.update_of_ne diff, image_outside rows m le_rfl protectedWord]
  constructor
  · intro r hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    let c := globalCell rows.toLayout m j.val
    have hc : c<rows.cells := (global_spec rows.toLayout m j.isLt).1
    exact kept c hc _ (.inr (.inr (.inl rfl)))
  · intro c hc own
    have orig : rows.toLayout.owner m c=rows.team := (kept c hc _ (.inl rfl)).symm.trans own
    let i : Fin (rows.before m rows.cells) := ⟨rows.before m c,rows.toLayout.before_strict m hc orig⟩
    refine ⟨directoryCell d rows l home source m counts (globalCell rows.toLayout m i),List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
    exact global_at rows.toLayout m hc orig

end DiagonalTallyCellReports.ReportDirectory

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Packing FiniteEvaluator BorderVNP.Cube DiagonalTallyAllocation DiagonalTallyCellReports
open ReportDirectory TeamContraction.JointHeader DiagonalResidueRAM Crossing Packing.Inherited Packing.CellAddresses CellSparse
open RoutingISA.Evaluator

variable (t : Layout) {w team frame offsets control live ports bundles b : ℕ}
variable (owner : Fin bundles → Fin t.cube.cells) (source : Fin bundles → ReportBundle)
variable (counts : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {mem : Memory w}

local notation "r" => reportLayout t.before t.after frame control t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation "d" => t.bundleLayout frame control bundles
local notation "rows" => t.controlRows team frame offsets control live ports
local notation "H" => t.openInputs team frame offsets control live ports bundles b owner (ReportBundle.header ∘ source)
local notation "host" => OpenSuffix.hostImage frame (readings mem)
local notation "cs" => directoryCells d rows r owner source (grouped d owner source host) counts

/-- Recover the complete owned roster and every supplied width from the
actual control return on which the next report traversal begins. -/
theorem Layout.signedReport_owned_inputs (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
    (base : (pub 0).val=frame) (ret : Returns SignedPrep.controls pub mac s mem) :
    (∀ r₀∈cs, readings ret.val.2.2 (offsets+2*t.cube.cables+r₀.number)=r₀.supplied) ∧
    ∀ c<t.cube.cells, readings ret.val.2.2 (t.cube.hostDirectory+2*c)=team →
      ∃ r₀∈cs,r₀.number=c := by
  have image := (OpenSuffix.control_return_facts H ready ret).2.2.2
  change readings ret.val.2.2=(rows).published (grouped d owner source (OpenSuffix.hostImage (pub 0).val (readings mem))) at image
  rw [base] at image
  rw [image]
  exact directoryCells_published_inputs d rows r owner source _ counts ready.controls

section Returned

open GeometryAdvice Packing.RoutingOutputs FragmentRows
variable {fresh profile gates outputs bitWidth descriptorColumn : ℕ}
local notation3 (prettyPrint := false) "head₀" => readings pub 0
local notation3 (prettyPrint := false) "origin₀" => Allocation.dest fresh profile gates outputs bitWidth
local notation3 (prettyPrint := false) "tables₀" => bases origin₀ t.cube.cables t.cube.cells bundles
local notation3 (prettyPrint := false) "ctl₀" => controlsBase origin₀ t.cube.cables t.cube.cells bundles ports
local notation3 (prettyPrint := false) "layout₀" => reportLayout t.before t.after head₀ ctl₀ t.p.parameters
  t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "bundle₀" => t.bundleLayout head₀ ctl₀ bundles
local notation3 (prettyPrint := false) "rows₀" => t.controlRows team head₀ (tables₀).ends ctl₀ (tables₀).livePairs ports
local notation3 (prettyPrint := false) "prog₀" => t.openInputs team head₀ (tables₀).ends ctl₀ (tables₀).livePairs ports
  bundles b owner (ReportBundle.header ∘ source)
local notation3 (prettyPrint := false) "cs₀" => directoryCells bundle₀ rows₀ layout₀ owner source
  (grouped bundle₀ owner source (OpenSuffix.hostImage head₀ (readings mem))) counts

/-- Source geometry of an arbitrary returned report run following this
actual control return. The real owned directory supplies both the complete
roster and its widths before any report digits are consumed. -/
theorem Layout.signedReport_task_geometry (ready : OpenSuffix.Ready prog₀ head₀ (readings mem) w)
    (opened : Returns SignedPrep.controls pub mac s mem) {banks : CellBanks.Layout} {q : ReportCursor} {description : ℕ}
    (alloc : ReportAllocation t.before t.after banks layout₀ cs₀ q)
    (seed : PreparedReportInput pub opened.val.2.2 cs₀ q description)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (start : head₀+112 ≤ fresh) (cap : t.cube.cells ≤ t.p.report.cells)
    (total : t.cube.cables*3+(RoutingOutputs.count t.cube.cables t.cube.cells bundles ports+
      ((t.cube.cells+(bundles+t.cube.cells))+(37+(descriptorColumn+2*t.p.padded)))) ≤ outputs)
    (cube : t.cube.header.header=Allocation.stop fresh profile gates outputs bitWidth w)
    (sorted : t.p.sorted=ctl₀+37+descriptorColumn)
    (ranks : (GeometryDirectories.mk t.p.sorted t.p.padded t.p.stops t.p.bundlePayload t.p.bundleInverse).MarkerBounds
      t.cube.cells (readings opened.val.2.2))
    (bank : banks.bankStart=t.cube.cellBank) (stride : banks.stride=t.cube.cellStride) :
    t.SparsePlacement head₀ ctl₀ ∧ TaskSourceGeometry t head₀ (tables₀).ends ctl₀ (readings report.val.2.2) (some team) := by
  obtain ⟨supply,roster⟩ := t.signedReport_owned_inputs owner source counts ready rfl opened
  obtain ⟨tape,rfl⟩ := (reportReturnEquiv seed mac opened.val.2.1).surjective report
  exact reportReturn_task_geometry_owned alloc seed mac opened.val.2.1 tape start cap total cube sorted ranks rfl bank
    stride supply team roster

end Returned
end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalWriterProfileClock
section
/-! # The two front windows of a team's paid writer on its calibrated route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical TeamContraction ScheduleClock

/-- Use the paid writer at the paired placement/directory scan's own
registers and RAM, including the four native words in its clock. -/
theorem HeaderWriterReceipt.scheduleAt
    {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {R w : ℕ}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
    {pins : Pins.Layout} {f : BroadcastFrame} {pub : Arg → Word w} {mac lib : TeamOpcode.Macros w 8}
    {s s' : Bank w} {m m' : Memory w} {frame : ℕ}
    (receipt : HeaderWriterReceipt ar D pp lp owner decl group pins f pub mac s m)
    (installed : mac=lib) (returned : (s,m)=(s',m')) (base : (pub 0).val=frame) :
    PublicSchedule ar D pp lp owner decl group pins pub lib s' m'
      (rawScheduleTicks ar frame f.dst decl.1.val R (D.directory pp lp).length (readings m')) True := by
  cases installed
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj returned
  subst frame
  exact receipt.done.publicSchedule receipt.cost

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open RoutingISA.CompactMachine ProcessorSlots BorderVNP.Cube Physical Tally PackedHistoryCircuit LocalRow
open Cube.MeanChoice Cube.LabelIndex Crossing RoutingISA.Evaluator.ScheduleClock TeamScales Finset

/-- The two front windows after calibrating the header, route rows and writer
on a joint prefix. The remaining measurements are the startup geometry and its
own directory scan; their output state fixes the subsequent group schedule. -/
def ProcessorSlots.BootedPinStart.ProfileClock {R r t d link inner n w : ℕ} {Edge : Type}
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    {ext : Exterior R r link → Bool} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun k => (B k).start)) (u : Fin (R+1))
    (header count geometry scanTicks : ℕ) (published : Bank w × Memory w) (budget : PhaseCharges) : Prop :=
  let mac := install SparseExterior.driver n (B u).start.routines
  let f := G.transferFrame u (args u).header (args u).dst
  let fields := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
  let v := PinStart.visits id (fun k => (B k).start) (a u)
  ∀ (runs : (Fin (B u).start.guessWidth → Bool) ≃ Returns (withStartup pinGeometry) (pub u) mac (reg u)
      (processorMemory fields w))
    (scan : Returns (.seq PrivatePlacement.program Packing.Directory.ISA.program) (pub u) mac
      (runs (a u).1).val.2.1 (runs (a u).1).val.2.2),
    (args u).header=header → w≤count → count≤r →
    (∀ g,(runs g).val.1.flatMap TeamRAM.Event.choices=List.ofFn g) →
    traceCost (runs (a u).1).val.1≤jointBudget count w+f.readTicks+2+
      (pinSetup.slots+17*(f.processors*f.literal)+1)+geometry →
    scan.val.2=published → traceCost scan.val.1 ≤ scanTicks →
    (B u).used+traceCost ((B u).pins (a u).1).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤
      budget.core+budget.before


section Returned

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun i => (B i).start)) (u : Fin (R+1))
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {frame : ℕ} {wire : WireLayout (R+1) r link}
    {header : ℕ} {label : Fin ar.cells → Label (ar.n+1) ar.header.d} {recv : Fin (D.directory pp lp).length → Fin ar.cells}
    {decl : LengthDeclaration ar.n ar.header.d} {α ξ : ℝ}
local notation3 (prettyPrint := false) "entries" => D.directory pp lp
local notation3 (prettyPrint := false) "amount" => fun i : Fin (entries).length => (entries)[i.val].width
local notation3 (prettyPrint := false) "group" => fun j : Fin ar.header.d => TeamNative.owner R
  (declarationWeight ar.header.blocks ar.b ar.K ar.h decl label recv amount) j.val
local notation3 (prettyPrint := false) "owner" => fun c : ℕ => if h:c<ar.cells then (group) (label ⟨c,h⟩ decl.1) else 0
local notation3 (prettyPrint := false) "row" => RouteRecords.combinedRow entries owner ar.header.blocks ar.K ar.h decl group
local notation3 (prettyPrint := false) "table" => ar.table frame ((entries).length+ar.header.d.choose 2)
local notation3 (prettyPrint := false) "visit(" i ")" => PinStart.visits id (fun j => (B j).start) (a i)

/-- The admitted load and a real local writer pay the two initial phases on
any calibrated layout for the physical memory of the entire tuple. -/
theorem ProcessorSlots.BootedPinStart.profileClock_of_writer
    {guess : Fin (R+1) → ℕ → Bool}
    (ready : SharedRoutePrepared G pin ext wire D pp lp owner ar.cellBank ar.cellStride table row pub
      (fun i => (visit(i)).profile.val.2.2) (fun i => (args i).dst) (fun i => (args i).ibase)
      (fun i => (args i).hbase) (fun i => (args i).starbase) guess)
    (same : wire.header=header) (linkFit : link=TeamScales.link ξ (R+1) n)
    (admitted : declarationCapacity R (exterior ξ r n) ar.header.blocks ar.b ar.K ar.h decl label recv amount)
    (hosts : ∀ i,(recv i).val=(entries)[i.val].cell) (pr : D.processors=r) (lit : D.literal=G.program.length+t)
    (literalRoom : D.literal≤TeamScales.literal α n)
    (pos : 0<D.processors) (fieldsPos : 0<D.fields) (two : D.fields≤2) (block : 0<D.block)
    {pins : Pins.Layout} {lib : TeamOpcode.Macros w 8} {published : Bank w × Memory w}
    (W : SignedPrep.HeaderWriterReceipt ar D pp lp owner decl group pins (G.transferFrame u header (args u).dst)
      (pub u) lib published.1 published.2)
    (installed : lib=install SparseExterior.driver n (B u).start.routines)
    (budget : PhaseCharges) (count geometry : ℕ) (bound : CoreAt α ξ n)
    (coreRoom : 2048*(exterior ξ r n+(R+1+1)^3+(table).count+r+1)≤budget.core)
    (beforeRoom : geometry+beforeDirectory (R+1) D.sites D.entries+
      rawScheduleTicks ar frame (args u).dst decl.1.val R (entries).length (readings published.2)≤budget.before) :
    BootedPinStart.ProfileClock (ar:=ar) id B a u header count geometry (deliveryScanTicks D.entries (R+1) D.sites)
      published budget := by
  dsimp only [BootedPinStart.ProfileClock]
  intro runs scan hdr wc cr words runCost scanState scanCost
  have load (v : Fin (R+1)) :
      (∑ i ∈ range (table).count, endpointWidth ((row) i) v.val) ≤
        3*r*(TeamScales.literal α n)+exterior ξ r n/256 := by
    calc
      _ ≤ 3*D.processors*D.literal+exterior ξ r n/256 := admitted.row_endpoints D pp lp label recv hosts pos fieldsPos two block v
      _ ≤ 3*D.processors*(TeamScales.literal α n)+exterior ξ r n/256 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ literalRoom) _
      _ = _ := by rw [pr]
  have paid := W.scheduleAt installed scanState.symm (show (pub u 0).val=frame from ready.base u)
  exact BootedPinStart.early_on_joint_prefix id B a u bound ready runs words geometry count D.sites runCost
    scan scanCost _ _ paid (hdr.trans same.symm) ready.teams linkFit (lit.symm.trans_le literalRoom)
    wc cr load budget coreRoom (by rw [congrArg Prod.snd scanState]; exact beforeRoom)

end Returned

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedHostReportBody
section
/-! # Report-bound original verifier bytes after the selected host scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM RoutingISA.Evaluator FiniteEvaluator DiagonalTallyCellReports CellSparse.Packet.Source


/-- A genuine report source on the emitted host image gives the original
verifier bytes at the same address in every returning signed report. Bounds
come from the complete native report's actual site intervals. -/
theorem Layout.host_to_report_body (a : Layout) {w description ctl : ℕ} {pub : Arg → Word w} {entry : Memory w}
    {reg : Bank w} {mac : TeamOpcode.Macros w 8} (H : OpenSuffix.Inputs)
    (ready : OpenSuffix.Ready H (pub 0).val (readings entry) w)
    (placed : OpenSuffix.Placement H a.cube a.before (pub 0).val (readings entry))
    (first : (pub 0).val+112≤a.cube.header.header) (opened : Returns OpenSuffix.code pub mac reg entry)
    {axis : Fin (a.cube.n+1)} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter (pub 0).val ctl axis) l cs q)
    (seed : PreparedReportInput pub opened.val.2.2 cs q description)
    (run : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (intervals : SiteIntervals cs description a.cube.cellStride)
    (i : Fin cs.length) (b : ReportBundle) (existsIn : b∈cs[i.val].bundles)
    (full : b.delivered l description (OpenSuffix.hostImage (pub 0).val (readings entry)))
    (room : b.SiteRoom l w description) :
    Delivered (description:=description) (readings run.val.2.2) b.header.siteSlot l.fieldWidth b.factors := by
  have hr := List.getElem_mem (l:=cs) i.isLt
  let c : Fin a.cube.cells := ⟨cs[i.val].number,alloc.bankNumber _ hr⟩
  let bank := a.cube.cellBank+c.val*a.cube.cellStride
  let start := b.header.siteSlot-bank
  obtain ⟨lower,upper⟩ := intervals _ hr b existsIn
  have base : cs[i.val].external=bank := (alloc.receiving _ hr).1
  rw [base] at lower upper
  have address : bank+start=b.header.siteSlot := by dsimp only [start]; omega
  have inBank : start+description≤a.cube.cellStride := by omega
  have original := (siteWithTally_read _ _ _ _ _ _ room.body room.descriptionRoom full).1
  have received : Delivered (description:=description) (readings opened.val.2.2) (bank+start) l.fieldWidth b.factors := by
    intro bit used
    let pos : Fin a.cube.cellStride := ⟨start+bit.val,by have := bit.isLt; omega⟩
    have kept := a.opened_host_word H ready placed first opened c pos
    change readings opened.val.2.2 (bank+(start+bit.val))=OpenSuffix.hostImage (pub 0).val (readings entry) (bank+(start+bit.val)) at kept
    rw [←Nat.add_assoc] at kept
    rw [kept,address]
    exact original bit used
  have tails (row : ReportCell l) (member : row∈cs) (same : row.number=c.val) : row.supplied+row.tailWidth≤ start := by
    have eqn : row=cs[i.val] := ReportAllocation.unique_number alloc member hr same
    rw [eqn]
    omega
  have kept := returned_opaque alloc seed run c start l.fieldWidth b.factors inBank tails received
  change Delivered (description:=description) (readings run.val.2.2) (bank+start) l.fieldWidth b.factors at kept
  rwa [address] at kept

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryTerminalFeeds
section
/-! # The terminal packet from the installed site program and genuine physical address fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening Shortening.PublicCapacity Packing Packing.Inherited FrozenTape
open CellSparse Packet CellAddressCircuit CellAddressPhysical CellAddresses VPVNP.VerifierNetwork ParseBatchSort
open PackedHistoryCircuit.Retained

variable {s : Shape} {n C d k w t : ℕ} {Z H R B E Orig : Type}
variable [Fintype Z] [Fintype H] [Fintype R] [Fintype B] [Fintype E]
variable (F : Fields s.sites s.edges n C d k w Z) (occupied : Fin s.edges → Z) (portUsed : Fin n → Bool)
variable (boxes : Fin s.sites → List (Source.Box Orig))
variable (old : Frame (Z ⊕ H) (Pins R B t)) (fields : Frame (Z ⊕ H) (E × Fin w)) (valid : Z)

/-- Use the chronological, already post-sewn program together with the
absolute final bindings and the physical cell, bit, and box prefix scans. -/
noncomputable def feeds : Feeds (Z ⊕ H) R B (FinalTies.Row s.edges n)
    (FinalTies.Row s.edges n × Fin 9 × Fin w) E s.sites t d k w where
  history := old
  binding := lift (FinalTies.terminalTape F occupied portUsed)
  table := lift ((TerminalTable.bank F boxes).select fun z => TerminalTable.pin z.1 z.2)
  field := fields
  valid := .inl valid

local notation3 "f₀" => feeds F occupied portUsed boxes old fields valid
variable (z : Z → Bool) (h : H → Bool) (cp : 0<C)
local notation3 "x₀" => Sum.elim z h

/-- The three per-site numerical table assumptions of the packet reducer are
actual physical cell, bit and stable box scans. -/
theorem table_values (room : ∀ c, (BankBoxOrdinal.table (fun j => (TerminalTable.cell F cp z j).val) boxes c).length < 2^w) :
    (∀ i, value (fun j => (f₀).table.eval x₀ (i,.inl j)) = (TerminalTable.cell F cp z i).val) ∧
    (∀ i b, value (fun j => (f₀).table.eval x₀ (i,.inr (b,j))) =
      (if b then TerminalTable.boxStart F boxes cp z else TerminalTable.bitStart F z) i) := by
  constructor
  · intro i
    simp only [feeds,lift_eval,Frame.select_eval]
    exact TerminalTable.bank_cell F boxes cp z i
  · intro i b
    cases b
    · simp only [feeds,lift_eval,Frame.select_eval,Bool.false_eq_true,ite_false]
      exact TerminalTable.bank_bits F boxes z i
    · simp only [feeds,lift_eval,Frame.select_eval,ite_true]
      exact TerminalTable.bank_boxes F boxes cp z room i

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (rows : Rows s N) (ports : P ↪ Fin n) (cell : N.Site → Fin C) (state : N.Site → Site)
variable (rep : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z)
variable (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)

include rep sizeFit in
/-- The true, emitted absolute final incidence tape realizes the entire
site-local binding list of the same sorted network directory. -/
theorem bindings (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (one : 1<2^w)
    (live : ∀ i, z (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports) (ordinal : ∀ i, (F.sites i).val=i.val) :
    (FinalTies.tieSchema s.edges n w).Section ((f₀).binding.eval x₀) (rows.site.trans Fin.valEmbedding)
      (FinalCell.binding N (fun v => (cell v).val) rows.site rows.edge ports state) := by
  have eqn : (f₀).binding.eval x₀ = (FinalTies.terminalTape F occupied portUsed).eval z :=
    funext fun j => lift_eval _ _ _ j
  rw [eqn]
  exact FinalTies.terminal_bindings F occupied portUsed N rows ports cell state z rep sizeFit incoming one live used ordinal

include rep sizeFit in
/-- On every actual host the computed two offsets are precisely those used by
the semantic final directory, including the relabeling of inherited box IDs. -/
theorem starts (fs : Orig → List Factor)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    :
    (∀ v, TerminalTable.bitStart F z (rows.site v) =
      siteBase N (fun v => (cell v).val) (cell v).val rows.site (fun v => (state v).size) ⟨v,rfl⟩) ∧
    (∀ v, TerminalTable.boxStart F boxes cp z (rows.site v) =
      FinalCell.firstBox rows.site (fun j => (TerminalTable.cell F cp z j).val) state v) := by
  have same i : (boxes i).length = (FinalCell.slots rows.site (fun v => (state v).boxes) i).length :=
    (List.length_map ..).symm.trans (congrArg List.length (resolved i))
  exact ⟨TerminalTable.bitStart_live F N cell rows.site rows.edge ports state rep sizeFit,fun v => by
    simp only [TerminalTable.boxStart,FinalCell.firstBox,same]⟩

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySignedReports
section
/-! # The signed private packet's genuine count slots on the terminal network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Packing Packing.Inherited FrozenTape CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork FinalReports DiagonalTallyCellReports
open PackedHistoryCircuit.Retained


variable {a m n C k w d entries cap t q : ℕ} {σ H R B U V : Type} [Fintype σ] [Fintype H]
variable (F : Fields a m n C d k w σ) (boxes : Fin a → List (Source.Box (Fin entries))) (entry : Fin entries → Fin a)
variable (arena stride gap desc g digits : ℕ)

/-- Expose the signed real and spare report fields and all genuine original
pointers on the same two-bus input as the final site programs. -/
noncomputable def liveFrame : Frame (σ ⊕ H) (Spare.Field C g digits (Fin entries) × Fin w) :=
  lift (frame F boxes entry arena stride gap desc g digits)

@[simp] theorem liveFrame_size :
    (liveFrame (H := H) F boxes entry arena stride gap desc g digits).size =
      (frame F boxes entry arena stride gap desc g digits).size := by simp [liveFrame]

variable (x : σ → Bool) (h : H → Bool)

theorem liveFrame_eval (p : Spare.Field C g digits (Fin entries)) (j : Fin w) :
    (liveFrame F boxes entry arena stride gap desc g digits).eval (Sum.elim x h) (p,j) =
      (frame F boxes entry arena stride gap desc g digits).eval x (p,j) := lift_eval ..

variable (S : Schema R B) (L : Schema U V) (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
variable (y : Pins R B t → Bool) (z : Pins U V q → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 "A₀" => fun (p : Spare.Field C g digits (Fin entries)) =>
  value (fun j => (liveFrame F boxes entry arena stride gap desc g digits).eval (Sum.elim x h) (p,j))
local notation3 (prettyPrint := false) "G₀" => directory S L boxes sh lh Spare.priv Spare.reports A₀ y z cells off box

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
variable (state : N.Site → Site) (sid : N.Site ↪ Fin a) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)
variable (physical : Represents N cell (fun v => (state v).size) sid edges ports F x)
variable (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^w)

include physical sizeFit in
/-- Exact physical count bank of the directory that the signed field-plus-pointer
frame supplies to the site-ordered packet compiler. -/
theorem directory_real (c : Fin C) (room : guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+
    suppliedSize N cell c+g*digits≤2^w) :
    (G₀).privateWires c.castSucc = FinalCell.privateBits N (fun v => (cell v).val) state c.val ∧
      (G₀).reports c.castSucc = countFields (FinalCell.countBase N (fun v => (cell v).val) state c.val) g digits := by
  have args : (A₀) = fun p => value (fun j =>
      (Spare.fields (g := g) (digits := digits) (CellAddressViews.frame F) (pointers F boxes entry arena stride gap desc)).eval x (p,j)) := by
    funext p
    simp only [liveFrame_eval,frame_eval]
  rw [args]
  exact Spare.emitted_real S L boxes sh lh y z cells off box N cell state sid edges ports F x physical sizeFit _ c room

/-- The skipped cell adds exactly one shared false word and an empty report list. -/
theorem directory_spare : (G₀).privateWires (Fin.last C)=0 ∧ (G₀).reports (Fin.last C)=[] := by
  obtain ⟨hp,hr⟩ := Spare.directory_spare S L boxes sh lh y z cells off box (A₀)
  rw [hp]
  refine ⟨?_,hr⟩
  simp only [liveFrame_eval,frame,Frame.subst_eval,Spare.fields_eval,Sum.elim_inl,Option.elim_none]
  exact zero_value

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0130
section


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryTerminalRate
section
/-! # Charging the concrete retained-history feeds and physical site lookup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open LiveWords Packing.Inherited FrozenTape CellSparse Packet VPVNP.VerifierNetwork

/-- One sparse lookup with three packed payload fields costs a cubic factor
in the largest address, field, and sort depth, per true reserved row. -/
theorem siteCost_cubic (a slots q k w W : ℕ) (hb : Nat.clog 2 ((a+1)+slots) ≤ W)
    (hq : q≤W) (hk : k≤W) (hw : w≤W) :
    siteCost a slots q k w ≤ 2000*((a+1)+slots+1)*(W+1)^3 := by
  let b := Nat.clog 2 ((a+1)+slots)
  have h : b≤W := hb
  have u : k+2*w ≤ 3*W := by omega
  have work : (q+1+(k+2*w))*8 + (((k+2*w)+b)+1+q) + b^2*(24*(((k+2*w)+b)+1+q)+1) +
      (k+2*w)*(60*q+16*(k+2*w)+33) + b^2*(24*((k+2*w)+b)+1) ≤ 1000*(W+1)^3 := by
    calc
      _ ≤ (W+1+(3*W))*8 + (((3*W)+W)+1+W) + W^2*(24*(((3*W)+W)+1+W)+1) +
          (3*W)*(60*W+16*(3*W)+33) + W^2*(24*((3*W)+W)+1) := by gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  exact (Nat.mul_le_mul (pow_clog_le ((a+1)+slots)) work).trans (by ring_nf; rfl)

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]
variable (F : Feeds σ R B U V E a d t k w) (S : Schema R B) (L : Schema U V)
variable (boxes : Fin a → List (Source.Box Orig)) (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
variable (hs : ∀ r, S.width r≤w) (hl : ∀ u, L.width u≤w)
variable (base : Fin (roster a S L).length → Fin (C+1))
variable (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
variable (pad : (roster a S L).length < 2^q) (dest H : ℕ)
local notation3 "T₀" => template S L boxes sh lh priv rep
local notation3 "vol₀" => sourceVolume S L boxes rep

/-- The true chronological packet circuit, including its actual cell/bit/box
lookup, has only a cubic logarithmic overhead on the fixed public source
volume in addition to the producing frames themselves. -/
theorem Feeds.ordered_cubic (W : ℕ) (wk : k≤W) (ww : w≤W) (wq : q≤W)
    (wp : (T₀).publicDepth≤W) (wd : (T₀).chunkDepth≤W) (wb : (T₀).recordDepth≤W)
    (wh : Nat.clog 2 ((roster a S L).length+(C+1))≤W)
    (ws : Nat.clog 2 ((a+1)+(roster a S L).length)≤W) :
    (F.ordered S L boxes sh lh priv rep hd ht room croom hs hl base pointer pad dest H).size ≤
      F.history.size+F.binding.size+F.table.size+F.field.size+16006010*vol₀*(W+1)^3 := by
  have coarse := F.ordered_size S L boxes sh lh priv rep hd ht room croom hs hl base pointer pad dest H W wk ww wq wp wd wb wh
  have mass : (a+1)+(roster a S L).length+1≤3*vol₀ := by simp only [sourceVolume,roster,List.length_append,List.length_map,List.length_cons,List.length_nil,List.length_finRange]; omega
  have slots : (roster a S L).length ≤ vol₀ := by simp only [sourceVolume,roster,List.length_append,List.length_map,List.length_cons,List.length_nil,List.length_finRange]; omega
  have lookup := (siteCost_cubic a (roster a S L).length q k w W ws wq wk ww).trans
    (Nat.mul_le_mul_right ((W+1)^3) (Nat.mul_le_mul_left 2000 mass))
  have width : q ≤ (W+1)^3 := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have anchors := Nat.mul_le_mul_right 8 (Nat.mul_le_mul slots width)
  have pos : 0<vol₀ := by unfold sourceVolume; omega
  have one : 0 < vol₀*(W+1)^3 := Nat.mul_pos pos (pow_pos (Nat.succ_pos _) _)
  simp only [Nat.mul_assoc] at lookup ⊢
  rw [show 16000000*vol₀*(W+1)^3 = 16000000*(vol₀*(W+1)^3) from Nat.mul_assoc ..] at coarse
  omega

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalActualPacketCost
section
/-! # Gate and output cost of the physically retained chronological packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.CellAddressCircuit Packing.RoutingOutputs
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork GeometryFrameEncoding
open CellPacketGeometry CellPacketGeometry.LiveWords CellPacketGeometry.History CellPacketGeometry.History.Native
open Packing.Inherited.FrozenTape CellSparse.Packet

variable {I X Y Move H Row₀ Payload₀ Row₁ Payload₁ Field Orig : Type} [Fintype I] [Fintype X] [Fintype Y]
  [Fintype Move] [Fintype H] [Fintype Row₀] [Fintype Payload₀] [Fintype Row₁] [Fintype Payload₁] [Fintype Field]
  {q d V E C b w L R n J v reserve a cap k dh dt qa : ℕ}
  (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C) (cf : C≤2^b)
  (p : Params) (vf : V≤2^w) (host width : Fin n → ℕ) (name : ℕ → ℕ → ℕ)
  (hb : b≤w) (old : Fin J → Fin V) (aux : Frame ((X ⊕ Fin reserve) ⊕ Y) (Fin V × Fin w))
  (read : RouteRows.Pins Move q (d+1) V E w → Y) (controls : Fin v → Fin (2^w))
  (keep : Frame ((X ⊕ Fin reserve) ⊕ Y) H)
  (F : Feeds ((Wires Move q d V E w b ⊕ Bool) ⊕ H) Row₀ Payload₀ Row₁ Payload₁ Field a dh dt k w)
  (S : Schema Row₀ Payload₀) (T : Schema Row₁ Payload₁) (boxes : Fin a → List (Source.Box Orig))
  (sh : ∀ r, (S.tags r).length≤cap) (th : ∀ r, (T.tags r).length≤cap)
  (priv : Fin (C+1) → Field) (rep : Fin (C+1) → List (List Field)) (hd : dh≤qa) (ht : dt≤qa)
  (room : a<2^qa) (croom : C<2^k) (hs : ∀ r, S.width r≤w) (hl : ∀ r, T.width r≤w)
  (base : Fin (roster a S T).length → Fin (C+1)) (pointer : Orig → (template S T boxes sh th priv rep).Fields)
  (pad : (roster a S T).length < 2^qa) (dest header : ℕ)

local notation3 (prettyPrint := false) "template₀" => template S T boxes sh th priv rep
local notation3 (prettyPrint := false) "packet₀" => F.ordered S T boxes sh th priv rep hd ht room croom hs hl base pointer pad dest header
local notation3 "cables" => E+p.slots
local notation3 "sites" => (p.R+1)*p.sites
local notation3 (prettyPrint := false) "src₀" => boundFrame enum number cf (Frame.initial (Sum.inr ∘ read)) aux
local notation3 (prettyPrint := false) "B₀" => FieldExport.fields (TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=E) vf cf host width) p name

omit [Fintype I] in
/-- Count every gate of the returned native terminal frame and every emitted
word bit. The four actual chronological producers, current auxiliary source,
and retained pin frame enter the shared term once. Their packet data include
the entire final binding table and signed report metadata. -/
theorem retainedFeed_bits (rows : 1+CellAddressCircuit.count V cables sites C+J+sites ≤ R)
    (key : keyWidth q (d+1) ≤ L) (widths : b≤L ∧ w≤L ∧ Nat.clog 2 R≤L)
    (wk : k≤L) (wa : qa≤L) (wp : (template₀).publicDepth≤L) (wd : (template₀).chunkDepth≤L)
    (wb : (template₀).recordDepth≤L) (wh : Nat.clog 2 ((roster a S T).length+(C+1))≤L)
    (wl : Nat.clog 2 ((a+1)+(roster a S T).length)≤L) :
    let o := Total (template₀).publicDepth (template₀).chunkDepth
    let out := cables*3+(RoutingOutputs.count cables C J sites+((C+(J+C))+(v+o)))
    let emit := Retained.emitter B₀ hb old id (Retained.privateControls B₀ old controls packet₀) (withSewnFields src₀) keep
    let shared := aux.size+keep.size+F.history.size+F.binding.size+F.table.size+F.field.size
    emit.size+out*w ≤ shared+(20000*R+16008000*sourceVolume S T boxes rep+v)*(L+1)^3 := by
  intro o out emit shared
  have packet := F.ordered_cubic S T boxes sh th priv rep hd ht room croom hs hl base pointer pad dest header L
    wk widths.2.1 wa wp wd wb wh wl
  have full := retainedPacket_bits enum number cf p vf host width name hb old aux read controls keep packet₀ rows key widths
  have count : o≤1280*sourceVolume S T boxes rep := (template₀).output_linear.trans
    ((Nat.mul_le_mul_left 20 (publicVolume_le_source S T boxes sh th priv rep)).trans_eq (by ring))
  have wide : w≤(L+1)^3 := widths.2.1.trans (by nlinarith [Nat.zero_le (L^2),Nat.zero_le (L^3)])
  have bits := Nat.mul_le_mul (Nat.add_le_add_left count (3*R+v)) wide
  have positive : 4≤4*R*(L+1)^3 := by
    have hr : 1≤R := by omega
    have hL : 1≤(L+1)^3 := Nat.succ_le_of_lt (pow_pos (by omega) _)
    exact (by decide : 4≤4*1*1).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) hL)
  change emit.size+out*w ≤ aux.size+keep.size+(packet₀).size+16000*R*(L+1)^3+4+(3*R+v+o)*w at full
  change (packet₀).size ≤ F.history.size+F.binding.size+F.table.size+F.field.size+
    16006010*sourceVolume S T boxes rep*(L+1)^3 at packet
  dsimp only [shared]
  simp only [Nat.add_mul,Nat.mul_assoc] at bits positive full packet ⊢
  omega

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryTerminalReturn
section
/-! # The single retained terminal execution publishes every actual cell packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse Packet
open CellAddressCircuit CellAddressPhysical CellAddresses VPVNP.VerifierNetwork ParseBatchSort LiveWords SiteWords
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM PackedHistoryCircuit
open Packing.RoutingOutputs

variable {s : Shape} {n C d k w t cap q J P active reserve control : ℕ}
variable {X Y Z H R B E Orig Saved : Type}
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype H] [Fintype R] [Fintype B] [Fintype E] [Fintype Saved]
variable (F : Fields s.sites s.edges n C d k w (Z ⊕ Bool)) (occupied : Fin s.edges → Z ⊕ Bool) (portUsed : Fin n → Bool)
variable (boxes : Fin s.sites → List (Source.Box Orig))
variable (old : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (FrozenTape.Pins R B t))
variable (fields : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (E × Fin w)) (valid : Z ⊕ Bool)
variable (S : FrozenTape.Schema R B)
local notation3 "L₀" => FinalTies.tieSchema s.edges n w
local notation3 "f₀" => feeds F occupied portUsed boxes old fields valid
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, ((FinalTies.tieSchema s.edges n w).tags r).length≤cap)
variable (priv : Fin (C+1) → E) (reports : Fin (C+1) → List (List E))
local notation3 (prettyPrint := false) "T₀" => template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
variable (hs : ∀ r, S.width r≤w) (oldKey : t≤q) (bindKey : d≤q) (siteRoom : s.sites<2^q) (keyRoom : C+1<2^k)
variable (base : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length → Fin (C+1))
variable (pointer : Orig → (template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports).Fields)
variable (pad : (roster s.sites S (FinalTies.tieSchema s.edges n w)).length<2^q) (hdr : ℕ)

variable (hk : k≤w) (original : Fin J → Fin s.sites) (livePorts : Fin P → Fin n) (controls : Fin control → Fin (2^w))
variable (src : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) (Z ⊕ Bool))
variable (keep : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) H)
variable (aug : VPVNP.VerifierNetwork.Frame (X ⊕ Y) (Saved ⊕ Unit)) (ord : Y ≃ Fin active) (fit : active≤reserve)
variable (x : X → Bool) (word : Fin reserve → Bool) (cp : 0<C)
local notation3 "y₀" => Retained.branch aug ord fit x word
local notation3 "z₀" => src.eval y₀
local notation3 "h₀" => keep.eval y₀
local notation3 "read₀" => Sum.elim z₀ h₀
local notation3 "c₀" => TerminalTable.cell F cp z₀
local notation3 "off₀" => TerminalTable.bitStart F z₀
local notation3 "box₀" => TerminalTable.boxStart F boxes cp z₀
local notation3 "field₀" => fun (i : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length) =>
  scalarArgs (cap := cap) S (FinalTies.tieSchema s.edges n w) (old.eval read₀) ((f₀).binding.eval read₀) off₀ box₀
    ((roster s.sites S (FinalTies.tieSchema s.edges n w)).get i)
local notation3 (prettyPrint := false) "G₀" => directory S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
  ((f₀).arguments read₀) (old.eval read₀) ((f₀).binding.eval read₀) c₀ off₀ box₀

variable {D : ℕ} {Port : Type} [Fintype Port] {bits : Port → ℕ} (N : Network D Port bits)
variable (rows : Rows s N) (ports : Port ↪ Fin n) (cell : N.Site → Fin C) (state : N.Site → Site)
variable {W : ℕ} {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {bank after : RoutingISA.Bank W}
variable {mem result : Memory W} {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
local notation3 "packetAt" => Retained.packetBase dest s.edges C J P control
local notation3 (prettyPrint := false) "emit₀" => (f₀).ordered S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports oldKey bindKey siteRoom
  (Nat.lt_trans (Nat.lt_succ_self C) keyRoom) hs (fun _ => le_rfl) base pointer pad packetAt hdr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- The semantic memory image at this stage is determined by exactly its returned packet words. -/
theorem published_ram (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (ram : ℕ → ℕ) (words : ∀ i : Fin (Total (T₀).publicDepth (T₀).chunkDepth), ram (packetAt+i.val) =
      value (fun j => (emit₀).eval read₀ (.inl (i,j)))) :
    Published (G₀) (T₀).publicDepth (T₀).chunkDepth packetAt hdr pointer ((T₀).arguments ((f₀).arguments read₀) field₀)
      ram ∧
    ∀ c : Fin C, ∀ slot publicBase descBase extBase scratch burst external,
      ((G₀).placed c.castSucc hdr slot fs publicBase descBase extBase scratch burst external).directory =
        FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val) rows.site rows.edge ports state c.val
          ((G₀).reports c.castSucc) := by
  have last := bindings F occupied portUsed boxes old fields valid z₀ h₀ N rows ports cell state physical sizeFit
    incoming (by omega) live used ordinal
  have room c : (BankBoxOrdinal.table (fun j => (c₀ j).val) boxes c).length < 2^w := by
    rw [BankBoxOrdinal.table_length]
    exact (Finset.sum_le_sum (fun i _ => by split <;> simp)).trans_lt boxRoom
  obtain ⟨tc,ts⟩ := table_values F occupied portUsed boxes old fields valid z₀ h₀ cp room
  obtain ⟨bits,ids⟩ := starts F boxes z₀ cp N rows ports cell state physical sizeFit fs resolved
  constructor
  · exact (f₀).buffers S (L₀) boxes sh lh priv reports read₀ c₀ off₀ box₀ N (fun v => (cell v).val)
      rows.site rows.edge ports state oldKey bindKey siteRoom keyRoom hs (fun _ => le_rfl) base pointer pad packetAt hdr
      fs hist last resolved bits ids tc ts wide boxRoom rowRoom capRoom three known reportRows vectors limit limitRoom
      bounds sourceRoom descRoom header _ words
  · intro c slot pb db eb sb bb ext
    exact placed_directory S (L₀) boxes sh lh priv reports ((f₀).arguments read₀) (old.eval read₀) ((f₀).binding.eval read₀)
      c₀ off₀ box₀ N (fun v => (cell v).val) rows.site rows.edge ports state c hdr slot fs pb db eb sb bb ext
      hist last resolved bits ids

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- The contiguous packet result words identify every descriptor and every
real cell's network directory. This also applies after a longer native
preparation whose RAM contains these same words. -/
theorem published_words (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (words : ∀ i : Fin (Total (T₀).publicDepth (T₀).chunkDepth), readings result (packetAt+i.val) =
      value (fun j => (emit₀).eval read₀ (.inl (i,j)))) :
    Published (G₀) (T₀).publicDepth (T₀).chunkDepth packetAt hdr pointer ((T₀).arguments ((f₀).arguments read₀) field₀)
      (readings result) ∧
    ∀ c : Fin C, ∀ slot publicBase descBase extBase scratch burst external,
      ((G₀).placed c.castSucc hdr slot fs publicBase descBase extBase scratch burst external).directory =
        FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val) rows.site rows.edge ports state c.val
          ((G₀).reports c.castSucc) :=
  published_ram F occupied portUsed boxes old fields valid S sh lh priv reports hs oldKey bindKey
    siteRoom keyRoom base pointer pad hdr (control:=control) src keep aug ord fit x word cp N rows ports cell state
    fs hist physical resolved sizeFit incoming ordinal live used wide boxRoom rowRoom capRoom three known
    reportRows vectors limit limitRoom bounds sourceRoom descRoom header (readings result) words

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- For the same native trace, expose the routing image and all per-cell packet
buffers, with exact identification of each real packet's network directory. -/
theorem returned (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (width : w≤W) (run : GeometryReturn pub mac bank mem fresh dest clock
      (emittedWords aug ord fit (Retained.emitter F hk original livePorts (Retained.privateControls F original controls emit₀)
        src keep) x word) es after result) :
    Image F original livePorts z₀ dest (readings result) ∧
    Published (G₀) (T₀).publicDepth (T₀).chunkDepth packetAt hdr pointer ((T₀).arguments ((f₀).arguments read₀) field₀)
      (readings result) ∧
    ∀ c : Fin C, ∀ slot publicBase descBase extBase scratch burst external,
      ((G₀).placed c.castSucc hdr slot fs publicBase descBase extBase scratch burst external).directory =
        FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val) rows.site rows.edge ports state c.val
          ((G₀).reports c.castSucc) := by
  obtain ⟨img,words⟩ := Retained.packet_return hk original livePorts keep aug ord fit x word F controls emit₀ src width run
  refine ⟨img,?_⟩
  exact published_words F occupied portUsed boxes old fields valid S sh lh priv reports hs oldKey bindKey siteRoom
    keyRoom base pointer pad hdr (control := control) src keep aug ord fit x word cp N rows ports cell state fs hist physical
    resolved sizeFit incoming ordinal live used wide boxRoom rowRoom capRoom three known reportRows vectors limit limitRoom
    bounds sourceRoom descRoom header words

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryProfileReturn
section
/-! # Cell packets and all control words on a complete native profile return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator

/-- The actual output memory of any returning pin-and-geometry path contains
the declared packet words. The proof also covers words on which acceptance is
discovered only by observing a return. -/
theorem ProfilePaths.words_of_return {w k o time dest : ℕ} {body : Code} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {bank : Bank w} {mem : Memory w} {ok : Prop} {words : Fin o → ℕ}
    {resident : (Fin k → Bool) → Memory w → Prop}
    (paths : ProfilePaths body k pub mac bank mem ok time dest words resident)
    (run : Returns body pub mac bank mem) :
    ∀ i, readings run.val.2.2 (dest+i.val) = words i := by
  obtain ⟨p,h⟩ := paths.outputs (paths.passes.mp ⟨run⟩)
  obtain ⟨g,rfl⟩ := p.surjective run
  exact (h g).2.2.2

end PackedHistoryCircuit

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse Packet
open CellAddressCircuit CellAddressPhysical CellAddresses VPVNP.VerifierNetwork ParseBatchSort LiveWords SiteWords
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM PackedHistoryCircuit
open Packing.RoutingOutputs VPVNP RoutingISA.Evaluator

variable {s : Shape} {n C d k w t cap q J P active reserve control : ℕ}
variable {X Y Z H R B E Orig Saved : Type}
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype H] [Fintype R] [Fintype B] [Fintype E] [Fintype Saved]
variable (F : Fields s.sites s.edges n C d k w (Z ⊕ Bool)) (occupied : Fin s.edges → Z ⊕ Bool) (portUsed : Fin n → Bool)
variable (boxes : Fin s.sites → List (Source.Box Orig))
variable (old : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (FrozenTape.Pins R B t))
variable (fields : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (E × Fin w)) (valid : Z ⊕ Bool)
variable (S : FrozenTape.Schema R B)
local notation3 "L₀" => FinalTies.tieSchema s.edges n w
local notation3 "f₀" => feeds F occupied portUsed boxes old fields valid
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, ((FinalTies.tieSchema s.edges n w).tags r).length≤cap)
variable (priv : Fin (C+1) → E) (reports : Fin (C+1) → List (List E))
local notation3 (prettyPrint := false) "T₀" => template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
variable (hs : ∀ r, S.width r≤w) (oldKey : t≤q) (bindKey : d≤q) (siteRoom : s.sites<2^q) (keyRoom : C+1<2^k)
variable (base : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length → Fin (C+1))
variable (pointer : Orig → (template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports).Fields)
variable (pad : (roster s.sites S (FinalTies.tieSchema s.edges n w)).length<2^q) (hdr : ℕ)

variable (hk : k≤w) (original : Fin J → Fin s.sites) (livePorts : Fin P → Fin n) (controls : Fin control → Fin (2^w))
variable (src : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) (Z ⊕ Bool))
variable (keep : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) H)
variable (aug : VPVNP.VerifierNetwork.Frame (X ⊕ Y) (Saved ⊕ Unit)) (ord : Y ≃ Fin active) (fit : active≤reserve)
variable (x : X → Bool) (word : Fin reserve → Bool) (cp : 0<C)
local notation3 "y₀" => Retained.branch aug ord fit x word
local notation3 "z₀" => src.eval y₀
local notation3 "h₀" => keep.eval y₀
local notation3 "read₀" => Sum.elim z₀ h₀
local notation3 "c₀" => TerminalTable.cell F cp z₀
local notation3 "off₀" => TerminalTable.bitStart F z₀
local notation3 "box₀" => TerminalTable.boxStart F boxes cp z₀
local notation3 "field₀" => fun (i : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length) =>
  scalarArgs (cap := cap) S (FinalTies.tieSchema s.edges n w) (old.eval read₀) ((f₀).binding.eval read₀) off₀ box₀
    ((roster s.sites S (FinalTies.tieSchema s.edges n w)).get i)
local notation3 (prettyPrint := false) "G₀" => directory S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
  ((f₀).arguments read₀) (old.eval read₀) ((f₀).binding.eval read₀) c₀ off₀ box₀

variable {D : ℕ} {Port : Type} [Fintype Port] {bits : Port → ℕ} (N : Network D Port bits)
variable (rows : Rows s N) (ports : Port ↪ Fin n) (cell : N.Site → Fin C) (state : N.Site → Site)
variable {W : ℕ} {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {bank after : RoutingISA.Bank W}
variable {mem result : Memory W} {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
local notation3 "packetAt" => Retained.packetBase dest s.edges C J P control
local notation3 (prettyPrint := false) "emit₀" => (f₀).ordered S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports oldKey bindKey siteRoom
  (Nat.lt_trans (Nat.lt_succ_self C) keyRoom) hs (fun _ => le_rfl) base pointer pad packetAt hdr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- Full positive preparations, including any fresh pin choices, expose the
cell assignments, routing arrays, declared control operands, every public
packet word and every opaque descriptor reference at their actual RAM
addresses. This applies before subsequent private cells are evaluated. -/
theorem prepared_packet (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (width : w≤W) (constants : ∀ bit, src.eval y₀ (.inr bit) = bit)
    {body : Code} {guess time : ℕ} {ok : Prop} {resident : (Fin guess → Bool) → Memory W → Prop}
    (paths : ProfilePaths body guess pub mac bank mem ok time dest
      (emittedWords aug ord fit (Retained.emitter F hk original livePorts (Retained.privateControls F original controls emit₀)
        src keep) x word) resident)
    (run : Returns body pub mac bank mem) :
    let out := readings run.val.2.2
    Image F original livePorts z₀ dest out ∧
    (∀ i : Fin (C+(J+C)), out (dest+s.edges*3+RoutingOutputs.count s.edges C J P+i.val) =
      value (fun j => (privateViews F original).eval z₀ (i,j))) ∧
    (∀ i, out (controlsBase dest s.edges C J P+i.val) = (controls i).val) ∧
    Published (G₀) (T₀).publicDepth (T₀).chunkDepth packetAt hdr pointer ((T₀).arguments ((f₀).arguments read₀) field₀)
      out ∧
    ∀ c : Fin C, ∀ slot publicBase descBase extBase scratch burst external,
      ((G₀).placed c.castSucc hdr slot fs publicBase descBase extBase scratch burst external).directory =
        FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val) rows.site rows.edge ports state c.val
          ((G₀).reports c.castSucc) := by
  intro out
  have wordImage := paths.words_of_return run
  obtain ⟨routing,owners,ctl,bytes⟩ := Retained.packet_image_of_words F hk width original livePorts controls emit₀ src keep
    y₀ constants dest run.val.2.2 wordImage
  refine ⟨routing,owners,ctl,?_⟩
  exact published_words F occupied portUsed boxes old fields valid S sh lh priv reports hs oldKey bindKey siteRoom
    keyRoom base pointer pad hdr (control := control) src keep aug ord fit x word cp N rows ports cell state fs hist physical
    resolved sizeFit incoming ordinal live used wide boxRoom rowRoom capRoom three known reportRows vectors limit limitRoom
    bounds sourceRoom descRoom header bytes

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSignedBundleOutput
section
/-! # Publishing and reading the two sorted bundle-header banks after the signed cell packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open Crossing Packing Packing.BottomReports RoutingISA VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM
open RoutingISA.Evaluator GeometryFrameEncoding ParseBatchSort Packing.CellAddressCircuit
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

variable {Γ : Type} [Fintype Γ] {o extra w : ℕ}

/-- Consecutive output words from two frames over the same public input.
Adding the second field preserves every address of the first. -/
noncomputable def appendWords (first : Frame Γ (Fin o × Fin w)) (second : Frame Γ (Fin extra × Fin w)) :
    Frame Γ (Fin (o+extra) × Fin w) :=
  (parallelFrame first second).select fun z =>
    Fin.addCases (fun i => Sum.inl (i,z.2)) (fun i => Sum.inr (i,z.2)) z.1

theorem appendWords_size (first : Frame Γ (Fin o × Fin w)) (second : Frame Γ (Fin extra × Fin w)) :
    (appendWords first second).size = first.size+second.size := by
  simp [appendWords,parallelFrame_size]

theorem appendWords_first (first : Frame Γ (Fin o × Fin w)) (second : Frame Γ (Fin extra × Fin w))
    (x : Γ → Bool) (i : Fin o) (b : Fin w) :
    (appendWords first second).eval x (i.castAdd extra,b) = first.eval x (i,b) := by
  simp only [appendWords,Frame.select_eval,Fin.addCases_left,parallelFrame_eval_inl]

theorem appendWords_second (first : Frame Γ (Fin o × Fin w)) (second : Frame Γ (Fin extra × Fin w))
    (x : Γ → Bool) (i : Fin extra) (b : Fin w) :
    (appendWords first second).eval x (Fin.natAdd o i,b) = second.eval x (i,b) := by
  simp only [appendWords,Frame.select_eval,Fin.addCases_right,parallelFrame_eval_inr]

end PackedHistoryCircuit.Retained

namespace PackedHistoryCircuit

open Crossing Packing Packing.BottomReports RoutingISA VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM
open RoutingISA.Evaluator GeometryFrameEncoding ParseBatchSort Packing.CellAddressCircuit
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

variable {X Y V Z : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype Z]
    {reserve active o w J s m n d k b : ℕ} (hist : Frame (X ⊕ Y) (V ⊕ Unit)) (ord : Y ≃ Fin active)
    (fit : active≤reserve) (x : X → Bool) (word : Fin reserve → Bool)
    (first : Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin w)) (src : Frame ((X ⊕ Fin reserve) ⊕ V) Z)
    (banks : CellBanks.Layout) (F : Fields s m n banks.cells d k w Z)
    (old : Fin J → Fin s) (desc gap : ℕ) (shape : Fin J → BundleSort.Shape) (valid : Frame Z Unit)

local notation3 (prettyPrint := false) "bankWords" => (BundleSort.headerBanks banks F b old desc gap shape valid).subst src
local notation3 (prettyPrint := false) "both" => Retained.appendWords first bankWords
local notation3 (prettyPrint := false) "input" => Retained.branch hist ord fit x word
local notation3 (prettyPrint := false) "prepared" => BundleSort.source banks.cells b
  (BundleSort.geometryHeaders F old desc (BundleSort.bankConfig banks gap valid) shape)

/-- The same physical path publishes the unchanged cell packet, the sorted
header payload and its inverse marker ranks. Reconstruction has the same
running time, original private choices and preserved lower memory in both
components of this conclusion. -/
theorem ProfilePaths.split_headerBanks
    {CodeBits native time dest : ℕ} {code : Code} {pub : Arg → Word native} {mac : TeamOpcode.Macros native 8}
    {bank : RoutingISA.Bank native} {mem : Memory native} {ok : Prop} {resident : (Fin CodeBits → Bool) → Memory native → Prop}
    (paths : ProfilePaths code CodeBits pub mac bank mem ok time dest (emittedWords hist ord fit both x word) resident) :
    ProfilePaths code CodeBits pub mac bank mem ok time dest (emittedWords hist ord fit first x word) resident ∧
      ∀ (run : Returns code pub mac bank mem) (i : Fin (2^b+2^b)),
        readings run.val.2.2 (dest+o+i.val) = value (fun t =>
          (CellPacketGeometry.geometry prepared).eval (src.eval input) (.inl (i,t))) := by
  constructor
  · refine ⟨paths.passes,fun good => ?_,paths.memory⟩
    obtain ⟨E,all⟩ := paths.outputs good
    refine ⟨E,fun g => ⟨(all g).1,(all g).2.1,(all g).2.2.1,fun i => ?_⟩⟩
    have read := (all g).2.2.2 (i.castAdd (2^b+2^b))
    simpa only [emittedWords,Fin.val_castAdd,Retained.appendWords_first] using read
  · intro path i
    have read := paths.words_of_return path (Fin.natAdd o i)
    simpa only [emittedWords,Fin.val_natAdd,Retained.appendWords_second,Frame.subst_eval,BundleSort.headerBanks,
      Frame.select_eval,Retained.branch,Nat.add_assoc] using read

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeTerminalCell
section
/-! # Restoring the true owned cell from the native terminal geometry return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse Packet
open CellAddressCircuit CellAddressPhysical CellAddresses VPVNP.VerifierNetwork ParseBatchSort LiveWords SiteWords
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM PackedHistoryCircuit
open Packing.RoutingOutputs DiagonalTallyCellReports RoutingISA.SparseExterior RoutingISA.CompactMachine

variable {s : Shape} {n C d k w t cap q J P active reserve control : ℕ}
variable {X Y Z H R B E Orig Saved : Type}
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype H] [Fintype R] [Fintype B] [Fintype E] [Fintype Saved]
variable (F : Fields s.sites s.edges n C d k w (Z ⊕ Bool)) (occupied : Fin s.edges → Z ⊕ Bool) (portUsed : Fin n → Bool)
variable (boxes : Fin s.sites → List (Source.Box Orig))
variable (old : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (FrozenTape.Pins R B t))
variable (fields : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (E × Fin w)) (valid : Z ⊕ Bool)
variable (S : FrozenTape.Schema R B)
local notation3 "L₀" => FinalTies.tieSchema s.edges n w
local notation3 "f₀" => feeds F occupied portUsed boxes old fields valid
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, ((FinalTies.tieSchema s.edges n w).tags r).length≤cap)
variable (priv : Fin (C+1) → E) (reports : Fin (C+1) → List (List E))
local notation3 (prettyPrint := false) "T₀" => template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
variable (hs : ∀ r, S.width r≤w) (oldKey : t≤q) (bindKey : d≤q) (siteRoom : s.sites<2^q) (keyRoom : C+1<2^k)
variable (base : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length → Fin (C+1))
variable (pointer : Orig → (template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports).Fields)
variable (pad : (roster s.sites S (FinalTies.tieSchema s.edges n w)).length<2^q) (hdr : ℕ)

variable (hk : k≤w) (original : Fin J → Fin s.sites) (livePorts : Fin P → Fin n) (controls : Fin control → Fin (2^w))
variable (src : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) (Z ⊕ Bool))
variable (keep : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) H)
variable (aug : VPVNP.VerifierNetwork.Frame (X ⊕ Y) (Saved ⊕ Unit)) (ord : Y ≃ Fin active) (fit : active≤reserve)
variable (x : X → Bool) (word : Fin reserve → Bool) (cp : 0<C)
local notation3 "y₀" => Retained.branch aug ord fit x word
local notation3 "z₀" => src.eval y₀
local notation3 "h₀" => keep.eval y₀
local notation3 "read₀" => Sum.elim z₀ h₀
local notation3 "c₀" => TerminalTable.cell F cp z₀
local notation3 "off₀" => TerminalTable.bitStart F z₀
local notation3 "box₀" => TerminalTable.boxStart F boxes cp z₀
local notation3 "field₀" => fun (i : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length) =>
  scalarArgs (cap := cap) S (FinalTies.tieSchema s.edges n w) (old.eval read₀) ((f₀).binding.eval read₀) off₀ box₀
    ((roster s.sites S (FinalTies.tieSchema s.edges n w)).get i)
local notation3 (prettyPrint := false) "G₀" => directory S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
  ((f₀).arguments read₀) (old.eval read₀) ((f₀).binding.eval read₀) c₀ off₀ box₀

variable {D : ℕ} {Port : Type} [Fintype Port] {bits : Port → ℕ} (N : Network D Port bits)
variable (rows : Rows s N) (ports : Port ↪ Fin n) (cell : N.Site → Fin C) (state : N.Site → Site)
variable {W : ℕ} {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {bank after : RoutingISA.Bank W}
variable {mem result : Memory W} {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
local notation3 "packetAt" => Retained.packetBase dest s.edges C J P control
local notation3 (prettyPrint := false) "emit₀" => (f₀).ordered S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports oldKey bindKey siteRoom
  (Nat.lt_trans (Nat.lt_succ_self C) keyRoom) hs (fun _ => le_rfl) base pointer pad packetAt hdr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- A single genuine geometry return fixes both the public routing image and the
private packet directory for every real cell. After the sparse byte decoder, that
cell's input comprises its original private wires, full restored supply, and the
actual count-and-use tail of its owning team's report. -/
theorem returned_owned_cell (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (width : w≤W) (run : GeometryReturn pub mac bank mem fresh dest clock
      (emittedWords aug ord fit (Retained.emitter F hk original livePorts (Retained.privateControls F original controls emit₀)
        src keep) x word) es after result)
    (places : Fin (C+1) → CellPacket.Placed Orig) (shape : TypedBatch.SourceShape places G₀)
    (c : Fin C) (originalTables : (places c.castSucc).factors=fs)
    (l : ReportLayout) (r : ReportCell l) (cursor : LocalReportCursor)
    (reportFields : (G₀).privateWires c.castSucc = FinalCell.privateBits N (fun v => (cell v).val) state c.val ∧
      (G₀).reports c.castSucc=countFields (FinalCell.countBase N (fun v => (cell v).val) state c.val) l.gadgets l.countWidth)
    (field : SparseExterior.Field) (supply : List Bool) (restored : field.values=supply++r.bits) :
    logicalCell (places c.castSucc) (bindingRows r.bundles cursor) field =
      FinalCell.withWiring
        (FinalCell.cellInput N (fun v => (cell v).val) rows.site rows.edge ports (fun i => (c₀ i).val) state c.val
          l.gadgets l.countWidth (supply++r.bits)) (bindingRows r.bundles cursor) := by
  obtain ⟨_,_,actual⟩ := returned F occupied portUsed boxes old fields valid S sh lh priv reports hs oldKey bindKey siteRoom
    keyRoom base pointer pad hdr hk original livePorts controls src keep aug ord fit x word cp N rows ports cell state fs
    hist physical resolved sizeFit incoming ordinal live used wide boxRoom rowRoom capRoom three known reportRows vectors limit
    limitRoom bounds sourceRoom descRoom header width run
  let p := places c.castSucc
  have canonical := actual c (fun _ => 0) 0 0 0 0 0 []
  have placed : p.directory=((G₀).placed c.castSucc hdr (fun _ => 0) fs 0 0 0 0 0 []).directory := by
    change CellSparse.Directory.mk (p.boxes.map (Source.factors p.factors)) p.rows p.reports =
      CellSparse.Directory.mk (((G₀).cellBoxes c.castSucc).map (Source.factors fs)) ((G₀).cellRecords c.castSucc)
        ((G₀).reports c.castSucc)
    simp only [p,shape.boxes,shape.records,shape.reports,originalTables]
  have target := placed.trans canonical
  rw [reportFields.2] at target
  have privateBits := (shape.privateWires c.castSucc).trans reportFields.1
  change CellInput.mk (BottomReports.appendRows p.directory _) (places c.castSucc).privateWires field.values = _
  rw [target,privateBits,restored]
  rfl

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySignedPlacements
section
/-! # The actual ordered signed descriptor operand at every packet placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse CellSparse.Packet
open CellSparse.Packet.Source FinalReports SiteWords VPVNP.BurstRAM RoutingISA CellPacket
open Packing.CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork

variable {s : Shape} {n C d k w t J : ℕ} {Z H R B : Type} [Fintype Z] [Fintype H] [Fintype R] [Fintype B]
    (F : Fields s.sites s.edges n C d k w Z) (occupied : Fin s.edges → Z) (portUsed : Fin n → Bool)
    (boxes : Fin s.sites → List (Source.Box (Fin J)))
    (old : Frame (Z ⊕ H) (FrozenTape.Pins R B t))
    (entry : Fin J → Fin s.sites) (arena stride gap desc g digits : ℕ) (valid : Z)
    (z : Z → Bool) (saved : H → Bool)

local notation3 (prettyPrint := false) "src" => liveFrame (H:=H) F boxes entry arena stride gap desc g digits
local notation3 (prettyPrint := false) "feed" => Terminal.feeds (s:=s) F occupied portUsed boxes old src valid
local notation3 (prettyPrint := false) "args" => (feed).arguments (Sum.elim z saved)
local notation3 (prettyPrint := false) "slot" => fun j : Fin J => value (fun b => (frame F boxes entry arena stride gap desc g digits).eval z (.inr j,b))

variable {a : ℕ} {I : Type} (T : LiveWords.Template (Spare.Field C g digits (Fin J)) I (Fin J) a (C+1))
    (read : Fin a → I → ℕ)
local notation3 (prettyPrint := false) "ref" => (fun j : Fin J => Sum.inl (Sum.inr j) : Fin J → T.Fields)

/-- The dynamic input read by each opaque reference is the actual signed
pointer selected by the address circuit. This identity includes zero and
does not require the factor body at this key to pass its later checks. -/
theorem sourcePointer (i : Fin J) : T.arguments args read (ref i) = slot i := by
  apply congrArg value
  funext b
  exact liveFrame_eval F boxes entry arena stride gap desc g digits z saved (.inr i) b

variable {p chunk dest header : ℕ} (mem : ℕ → ℕ) (dir : Directory (Fin a) (Fin J) (C+1))
    (fs : Fin J → List Factor) (ext scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool)

/-- Read the distinct markers, original descriptor pointer columns, and
cell metadata directly from the jointly published signed words. The
external, scratch and burst addresses come from the real task table. -/
theorem sourcePlacements (published : Published dir p chunk dest header ref (T.arguments args read) mem) :
    ∃ fit : C+1+dir.words.length+(C+1) ≤ 2^p,
    ∃ space : C+1+(Schema.coords (dir.referenceRows ref).length).length+(C+1) ≤ 2^chunk,
      let cells := atRanges (dest:=dest) (H:=header) dir ref fit space mem slot fs ext scratch burst external
      TypedBatch.SourceShape cells dir ∧
        ∀ c, CellMemory (cells c) ((cells c).publicBase+((Supplement.prefixParts (cells c)).flatMap Part.publicBuffer).length)
          (descriptorBank dest p+mem (descriptorBank dest p+(2^chunk+(Markers.stop space c).val))) mem := by
  exact published.places dir ref mem slot fs ext scratch burst external
    (sourcePointer F occupied portUsed boxes old entry arena stride gap desc g digits valid z saved T read)

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySignedSourceDestination
section
/-! # The numerical slot of a signed template reference at its native receiving cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses Directory Directory.PrivateBank RoutingISA
open scoped Classical

/-- Every native private destination consists of the supplied prefix, the report gap,
and the earlier original rows in this cell, even for an empty description. -/
theorem private_displacement {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (dir : Directory.Layout) (host : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (old : ℕ → ℕ) (names : ∀ i : Fin dir.entries, old i.val=(cell (host i)).val) (j : Fin dir.entries) :
    (destination N cell edge port dir host live gap (.inl j)).2 =
      suppliedSize N cell (cell (host j))+gap+PrivatePlacement.prefixCounts old dir.description j.val (cell (host j)).val := by
  let sc := Sum.elim (fun x : SuppliedWord N cell => x.1) (id : Fin C → Fin C)
  let sizes := Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap)
  let key := reserveID (C:=C) (suppliedID N cell edge port)
  have placed := base_private sc (cell ∘ host) key sizes dir.description old names j
  have volume : DataSlabs.size sc sizes (cell (host j))=suppliedSize N cell (cell (host j))+gap := by
    rw [show DataSlabs.size sc sizes _=_ from reservedSize (fun x : SuppliedWord N cell => x.1)
      (supplyWidth N cell) gap (cell (host j)),dataSlabs_size]
  exact placed.trans (congrArg (· + _) volume)

end Packing.RoutingOutputs.NativeDemands

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse CellSparse.Packet
open CellSparse.Packet.Source FinalReports SiteWords RoutingISA CellPacket
open Packing.CellAddresses Packing.CellAddressPhysical Packing.CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

/-- Reading an original reference through the genuine signed template gives the
absolute bank address computed from the named terminal network's native destination.
The address is independent of the saved history bus and scalar-reader payload. -/
theorem template_native_destination {s : Shape} {n C d k w t D a : ℕ} {Z H R B I P : Type}
    [Fintype Z] [Fintype H] [Fintype R] [Fintype B] [Fintype P] {bits : P → ℕ}
    (dir : Directory.Layout) (F : Fields s.sites s.edges n C d k w Z) (occupied : Fin s.edges → Z)
    (portUsed : Fin n → Bool) (boxes : Fin s.sites → List (Source.Box (Fin dir.entries)))
    (bus : Frame (Z ⊕ H) (FrozenTape.Pins R B t)) (entry : Fin dir.entries → Fin s.sites)
    (arena stride gap g digits : ℕ) (valid : Z) (z : Z → Bool) (saved : H → Bool)
    (T : LiveWords.Template (Spare.Field C g digits (Fin dir.entries)) I (Fin dir.entries) a (C+1))
    (read : Fin a → I → ℕ) (N : Network D P bits) (cell : N.Site → Fin C) (state : N.Site → Site)
    (sid : N.Site ↪ Fin s.sites) (eid : N.Edge ↪ Fin s.edges) (pid : P ↪ Fin n)
    (phys : Represents N cell (fun v => (state v).size) sid eid pid F z)
    (sizes : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^w)
    (host : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (names : ∀ j, entry j=sid (host j)) (fits : arena+C*stride<2^w)
    (extents : ∀ c : Fin C, Nat.le (suppliedSize N cell c+gap+dir.entries*dir.description) stride) (j : Fin dir.entries) :
    let packet := liveFrame F boxes entry arena stride gap dir.description g digits
    let args := (Terminal.feeds (s:=s) F occupied portUsed boxes bus packet valid).arguments (Sum.elim z saved)
    T.arguments args read (.inl (.inr j)) =
      arena+(cell (host j)).val*stride+(RoutingOutputs.NativeDemands.destination N cell eid pid dir host live gap (.inl j)).2 := by
  intro packet args
  let c := cell (host j)
  let old := fun i : ℕ => if h : i<dir.entries then (cell (host ⟨i,h⟩)).val else 0
  have owners (i : Fin dir.entries) : old i.val=(cell (host i)).val := dite_eq_left i.isLt
  have displacement := RoutingOutputs.NativeDemands.private_displacement N cell eid pid dir host live gap old owners j
  have interval := RoutingOutputs.NativeDemands.private_description_interval N cell eid pid dir host live gap j
  have offset : (RoutingOutputs.NativeDemands.destination N cell eid pid dir host live gap (.inl j)).2 ≤ stride :=
    (Nat.le_add_right ..).trans (interval.2.trans (extents c))
  have endWord := Nat.mul_le_mul_right stride (show c.val+1≤C from c.isLt)
  rw [Nat.succ_mul] at endWord
  have limit : arena+stride*c.val+suppliedSize N cell c+gap+PrivatePlacement.prefixCounts old dir.description j.val c.val<2^w := by
    rw [Nat.mul_comm stride c.val]
    change (RoutingOutputs.NativeDemands.destination N cell eid pid dir host live gap (.inl j)).2 =
      suppliedSize N cell c+gap+PrivatePlacement.prefixCounts old dir.description j.val c.val at displacement
    omega
  have strideBound : stride < 2^w := (Nat.le_mul_of_pos_left stride (Nat.zero_lt_of_lt c.isLt)).trans_lt
    ((Nat.le_add_left ..).trans_lt fits)
  have volume : dir.entries*dir.description<2^w :=
    ((Nat.le_add_left ..).trans (extents c)).trans_lt strideBound
  have len : dir.description≤dir.entries*dir.description := Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt j.isLt)
  have mask (u : Fin C) : (∑ i : Fin dir.entries, if cell (host i)=u then dir.description else 0)<2^w := by
    have bound : (∑ i : Fin dir.entries, if cell (host i)=u then dir.description else 0) ≤ dir.entries*dir.description := by
      calc
        _ ≤ ∑ _ : Fin dir.entries, dir.description := Finset.sum_le_sum fun i _ => by split <;> simp
        _ = _ := by simp
    exact bound.trans_lt volume
  have atSlot := pointer_read F boxes entry arena stride gap dir.description g digits N cell state sid eid pid z phys
    sizes host names old owners (len.trans_lt volume) mask j limit
  refine (sourcePointer F occupied portUsed boxes bus entry arena stride gap dir.description g digits valid z saved T read j).trans
    (atSlot.trans ?_)
  rw [displacement]
  simp only [Nat.mul_comm stride (cell (host j)).val,Nat.add_assoc]

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorGeometryFieldRuntime
section
/-! # Field pointer pins on the shared saved-history input and the real placement RAM -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.FiniteFields

open Crossing Packing Packing.Inherited FrozenTape CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork FinalReports RoutingISA

variable {a m n C k w d entries A : ℕ} {σ H O : Type} [Fintype σ] [Fintype H]
    (F : Fields a m n C d k w σ) (boxes : Fin a → List (Source.Box O)) (entry : Fin entries → Fin a)
    (arena stride gap desc g digits : ℕ)

/-- The public terminal bus supplies all field pins, alongside the independently
saved historical row tape of the native geometry emitter. -/
noncomputable def liveFrame : Frame (σ ⊕ H) (Spare.Field C g digits (Fin entries) × Fin w) :=
  PackedHistoryCircuit.Retained.lift (frame F boxes entry arena stride gap desc g digits)

/-- Adding the saved-history pin bus preserves every selected field bit. -/
theorem liveFrame_eval (x : σ → Bool) (tape : H → Bool) (p : Spare.Field C g digits (Fin entries) × Fin w) :
    (liveFrame F boxes entry arena stride gap desc g digits).eval (Sum.elim x tape) p =
      (frame F boxes entry arena stride gap desc g digits).eval x p :=
  PackedHistoryCircuit.Retained.lift_eval _ x tape p

/-- The saved-history input bus requires no further gates for the finite field words. -/
theorem liveFrame_size :
    (liveFrame (H:=H) F boxes entry arena stride gap desc g digits).size =
      (frame F boxes entry arena stride gap desc g digits).size :=
  PackedHistoryCircuit.Retained.lift_size _

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (aux : N.Site → ℕ) (sid : N.Site ↪ Fin a) (edge : N.Edge ↪ Fin m) (port : P ↪ Fin n)
    {x : σ → Bool} (physical : Represents N cell aux sid edge port F x) (code : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (host : Fin entries → N.Site) (sites : ∀ i, entry i=sid (host i)) (live : Fin A → P)
    (head origin : ℕ) (before placed mem : ℕ → ℕ)
local notation "pl" => RoutingOutputs.privateLayout head origin m C entries desc gap

include physical code fit sites in
/-- The finite emitter's original-site word agrees with the physical RAM reader,
including the global placement row and the absolute receiving-bank address. -/
theorem pointer_runtime (tape : H → Bool)
    (geo : RoutingOutputs.Image F (sid ∘ host) (port ∘ live) x origin before)
    (image : (pl).Image before entries placed) (bounds : (pl).Fits w before)
    (i : Fin entries) (ptr : mem (head+64)=(pl).raw)
    (row : Directory.ISA.placement mem (pl).raw i=Directory.ISA.placement placed (pl).raw i)
    (receive : mem (mem (head+72)+2*(cell (host i)).val+1)=arena+stride*(cell (host i)).val)
    (room : opaqueFrameSlot mem head i < 2^w) :
    value (fun b => (liveFrame F boxes entry arena stride gap desc g digits).eval (Sum.elim x tape)
      (pointerField g digits i,b))=opaqueFrameSlot mem head i := by
  simpa only [liveFrame_eval,frame,Frame.select_eval,transpose,pointerField,SignedFields.pointer_bits,
    SignedFields.pointers,Frame.subst_eval] using
    OpaqueSlots.fromBank_runtime F N cell aux sid edge port physical code fit entry host sites live head origin
      arena stride gap desc before placed mem boxes geo image bounds i ptr row receive room

end CellPacketGeometry.History.Native.FiniteFields

namespace CellPacketGeometry.History.Native.FiniteFields

open Crossing Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse CellSparse.Packet
open CellSparse.Packet.Source FinalReports SiteWords VPVNP.BurstRAM RoutingISA CellPacket
open Packing.CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork

variable {s : Shape} {n C d k w t J : ℕ} {Z H R B : Type} [Fintype Z] [Fintype H] [Fintype R] [Fintype B]
    (F : Fields s.sites s.edges n C d k w Z) (occupied : Fin s.edges → Z) (portUsed : Fin n → Bool)
    (boxes : Fin s.sites → List (Source.Box (Fin J)))
    (old : Frame (Z ⊕ H) (FrozenTape.Pins R B t))
    (entry : Fin J → Fin s.sites) (arena stride gap desc g digits : ℕ) (valid : Z)
    (z : Z → Bool) (saved : H → Bool)

local notation3 (prettyPrint := false) "src" => liveFrame (H:=H) F boxes entry arena stride gap desc g digits
local notation3 (prettyPrint := false) "feed" => Terminal.feeds (s:=s) F occupied portUsed boxes old src valid
local notation3 (prettyPrint := false) "args" => (feed).arguments (Sum.elim z saved)
local notation3 (prettyPrint := false) "slot" => fun j : Fin J => value (fun b => (frame F boxes entry arena stride gap desc g digits).eval z (pointerField g digits j,b))

variable {a : ℕ} {I : Type} (T : LiveWords.Template (Spare.Field C g digits (Fin J)) I (Fin J) a (C+1))
    (read : Fin a → I → ℕ)
local notation3 (prettyPrint := false) "ref" => (fun j : Fin J => Sum.inl (Sum.inr j) : Fin J → T.Fields)

/-- The dynamic input read by each opaque reference is the actual finite-field
pointer selected by the address circuit. This identity includes zero and
does not require the factor body at this key to pass its later checks. -/
theorem sourcePointer (i : Fin J) : T.arguments args read (ref i) = slot i := by
  apply congrArg value
  funext b
  exact liveFrame_eval F boxes entry arena stride gap desc g digits z saved (pointerField g digits i,b)


open CellAddressPhysical CellAddresses RoutingOutputs

variable {D ports : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (aux : N.Site → ℕ) (sid : N.Site ↪ Fin s.sites)
    (edge : N.Edge ↪ Fin s.edges) (port : P ↪ Fin n) (physical : Represents N cell aux sid edge port F z)
    (code : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (host : Fin J → N.Site) (sites : ∀ i, entry i=sid (host i)) (live : Fin ports → P)
    (head origin : ℕ) (before placed mem : ℕ → ℕ)
local notation3 (prettyPrint := false) "layout" => privateLayout head origin s.edges C J desc gap

include physical code fit sites in
/-- The opaque reference in the emitted directory points to the address actually read
by the native receiver, including its physical cell bank and original row offset. -/
theorem sourcePointer_runtime (i : Fin J)
    (geo : Image F (sid ∘ host) (port ∘ live) z origin before)
    (image : (layout).Image before J placed) (bounds : (layout).Fits w before)
    (ptr : mem (head+64)=(layout).raw)
    (row : Directory.ISA.placement mem (layout).raw i=Directory.ISA.placement placed (layout).raw i)
    (receive : mem (mem (head+72)+2*(cell (host i)).val+1)=arena+stride*(cell (host i)).val)
    (room : opaqueFrameSlot mem head i < 2^w) :
    T.arguments args read (ref i) = opaqueFrameSlot mem head i := by
  have actual := pointer_runtime F boxes entry arena stride gap desc g digits N cell aux sid edge port
    physical code fit host sites live head origin before placed mem saved geo image bounds i ptr row receive room
  have reported := sourcePointer F occupied portUsed boxes old entry arena stride gap desc g digits valid z saved T read i
  exact reported.trans ((congrArg (ParseBatchSort.value (w:=w))
    (funext (fun bit => (liveFrame_eval F boxes entry arena stride gap desc g digits z saved (pointerField g digits i,bit)).symm))).trans actual)

end CellPacketGeometry.History.Native.FiniteFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorReturnedTerminalOperands
section
/-! # Field-valued private operands from a returning native terminal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse Packet
open CellAddressCircuit CellAddressPhysical CellAddresses VPVNP.VerifierNetwork ParseBatchSort LiveWords SiteWords
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM PackedHistoryCircuit
open Packing.RoutingOutputs FiniteEvaluator RoutingISA.CellPacket RoutingISA.CellPacket.Supplement
open RoutingISA.TypedTaskBuilder

variable {s : Shape} {n C d k w t cap q J P active reserve control g digits : ℕ}
variable {X Y Z H R B Orig Saved : Type}
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype H] [Fintype R] [Fintype B] [Fintype Saved]
variable (F : Fields s.sites s.edges n C d k w (Z ⊕ Bool)) (occupied : Fin s.edges → Z ⊕ Bool) (portUsed : Fin n → Bool)
variable (boxes : Fin s.sites → List (Source.Box Orig))
variable (old : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (FrozenTape.Pins R B t))
variable (original : Fin J → Fin s.sites) (arena stride gap desc : ℕ) (valid : Z ⊕ Bool)
local notation3 (prettyPrint := false) "fields" => FiniteFields.liveFrame (H:=H) F boxes original arena stride gap desc g digits
variable (S : FrozenTape.Schema R B)
local notation3 (prettyPrint := false) "L₀" => FinalTies.tieSchema s.edges n w
local notation3 (prettyPrint := false) "f₀" => feeds F occupied portUsed boxes old fields valid
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, ((FinalTies.tieSchema s.edges n w).tags r).length≤cap)
local notation3 (prettyPrint := false) "priv" => FiniteFields.priv (C:=C) (entries:=J) g digits
local notation3 (prettyPrint := false) "reports" => FiniteFields.rep (C:=C) (entries:=J) g digits
local notation3 (prettyPrint := false) "T₀" => template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
variable (hs : ∀ r, S.width r≤w) (oldKey : t≤q) (bindKey : d≤q) (siteRoom : s.sites<2^q) (keyRoom : C+1<2^k)
variable (base : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length → Fin (C+1))
variable (pointer : Orig → (template S (FinalTies.tieSchema s.edges n w) boxes sh lh
  (FiniteFields.priv (C:=C) (entries:=J) g digits) (FiniteFields.rep (C:=C) (entries:=J) g digits)).Fields)
variable (pad : (roster s.sites S (FinalTies.tieSchema s.edges n w)).length<2^q) (hdr : ℕ)

variable (hk : k≤w) (livePorts : Fin P → Fin n) (controls : Fin control → Fin (2^w))
variable (src : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) (Z ⊕ Bool))
variable (keep : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) H)
variable (aug : VPVNP.VerifierNetwork.Frame (X ⊕ Y) (Saved ⊕ Unit)) (ord : Y ≃ Fin active) (fit : active≤reserve)
variable (x : X → Bool) (word : Fin reserve → Bool) (cp : 0<C)
local notation3 (prettyPrint := false) "y₀" => Retained.branch aug ord fit x word
local notation3 (prettyPrint := false) "z₀" => src.eval y₀
local notation3 (prettyPrint := false) "h₀" => keep.eval y₀
local notation3 (prettyPrint := false) "read₀" => Sum.elim z₀ h₀
local notation3 (prettyPrint := false) "c₀" => TerminalTable.cell F cp z₀
local notation3 (prettyPrint := false) "off₀" => TerminalTable.bitStart F z₀
local notation3 (prettyPrint := false) "box₀" => TerminalTable.boxStart F boxes cp z₀
local notation3 (prettyPrint := false) "field₀" => fun (i : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length) =>
  scalarArgs (cap := cap) S (FinalTies.tieSchema s.edges n w) (old.eval read₀) ((f₀).binding.eval read₀) off₀ box₀
    ((roster s.sites S (FinalTies.tieSchema s.edges n w)).get i)
local notation3 (prettyPrint := false) "G₀" => directory S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
  ((f₀).arguments read₀) (old.eval read₀) ((f₀).binding.eval read₀) c₀ off₀ box₀

variable {D : ℕ} {Port : Type} [Fintype Port] {bits : Port → ℕ} (N : Network D Port bits)
variable (rows : Rows s N) (ports : Port ↪ Fin n) (A : Type) (semantic : N.Site → A) (number : A ≃ Fin C) (state : N.Site → Site)
local notation3 (prettyPrint := false) "cell" => number ∘ semantic
variable {W : ℕ} {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {bank after : RoutingISA.Bank W}
variable {mem result : Memory W} {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
local notation3 (prettyPrint := false) "packetAt" => Retained.packetBase dest s.edges C J P control
local notation3 (prettyPrint := false) "emit₀" => (f₀).ordered S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports oldKey bindKey siteRoom
  (Nat.lt_trans (Nat.lt_succ_self C) keyRoom) hs (fun _ => le_rfl) base pointer pad packetAt hdr

/-- Extend a physical real-or-spare cell table to the native natural-numbered scan. -/
def placeAt {O : Type} (p : Fin (C+1) → Placed O) (j : ℕ) : Placed O :=
  p ⟨min j C,Nat.lt_succ_of_le (min_le_right ..)⟩

private theorem placeAt_slot {O : Type} (p : Fin (C+1) → Placed O) (c : Fin (C+1)) :
    placeAt p c.val = p c :=
  congrArg p (Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ c.isLt)))

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private theorem reported_operands {ram : ℕ → ℕ} (fs : Orig → List Factor)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
(slot : Orig → ℕ) (address : ∀ j, (T₀).arguments ((f₀).arguments read₀) field₀ (pointer j)=slot j)
    (externalBase scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool)
    (published : Published G₀ (T₀).publicDepth (T₀).chunkDepth packetAt hdr pointer
      ((T₀).arguments ((f₀).arguments read₀) field₀) ram)
    (canonical : ∀ c : Fin C, ∀ sl pb db eb sb bb ext,
      ((G₀).placed c.castSucc hdr sl fs pb db eb sb bb ext).directory =
        FinalCell.directory (fun j => (c₀ j).val) N (fun v => (cell v).val) rows.site rows.edge ports state
          c.val ((G₀).reports c.castSucc)) :
    ∃ fitPublic fitDescriptors,
      let places := atRanges (p := (T₀).publicDepth) (d := (T₀).chunkDepth) (dest := packetAt) (H := hdr) G₀ pointer fitPublic fitDescriptors
        ram slot fs externalBase scratch burst external
      (∀ j, CellMemory (places j) ((places j).publicBase+
          ((Supplement.prefixParts (places j)).flatMap Source.Part.publicBuffer).length)
        (descriptorBank packetAt (T₀).publicDepth+ram (descriptorBank packetAt (T₀).publicDepth+
          (2^(T₀).chunkDepth+(Markers.stop fitDescriptors j).val))) ram) ∧
      ∀ (l : CellControlRows.Layout) (source : ℕ → ℕ) (geom : ℕ → ℕ) (i : ℕ) (c : A),
        globalCell l.toLayout source i = (number c).val →
        (Merged.site N semantic c rows.site rows.edge ports state).size+digits*g ≤ 2^w →
        let p := (Batch.produced l source (placeAt places) geom (fun _ => []) i).placed
        let logical := Merged.site N semantic c rows.site rows.edge ports state
        p.directory = Placement.packet N semantic c rows.site rows.edge ports state (Reports.fields logical.size g digits) ∧
          p.privateWires = logical.work := by
  obtain ⟨fitPublic,fitDescriptors,real,memory⟩ := published.places G₀ pointer ram
    slot fs externalBase scratch burst external address
  refine ⟨fitPublic,fitDescriptors,?_⟩
  intro places
  refine ⟨memory,?_⟩
  intro l source geom i c owned countFit p logical
  have shape : TypedBatch.SourceShape (fun c : Fin (C+1) => placeAt places c.val) G₀ := by
    simpa only [placeAt_slot] using real
  have factors : (placeAt places (number c).val).factors=fs := by
    rw [show (number c).val = (number c).castSucc.val from rfl,placeAt_slot]
    rfl
  have actual := canonical (number c) (fun _ => 0) 0 0 0 0 0 []
  have numeric := FiniteFields.directory_named F boxes original arena stride gap desc g digits N semantic number state
    rows.site rows.edge ports physical sizeFit S (L₀) sh lh (old.eval read₀) ((f₀).binding.eval read₀)
    c₀ off₀ box₀ c countFit
  have args : (f₀).arguments read₀ = FiniteFields.operand F boxes original arena stride gap desc g digits (x:=z₀) := by
    funext v
    apply congrArg (ParseBatchSort.value (w:=w))
    funext bit
    exact FiniteFields.liveFrame_eval F boxes original arena stride gap desc g digits z₀ h₀ (v,bit)
  apply Merged.produced_row_operands N semantic number rows.site rows.edge ports state c₀
    (fun v => TerminalTable.cell_live F N cell rows.site rows.edge ports state cp physical v)
    G₀ (placeAt places) shape fs g digits c l source geom i owned factors actual
  rw [args]
  exact numeric

/-- The real geometry subroutine fixes the marker memory and launch operands of every compact finite-field row. -/
theorem returned_finite_operands (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (width : w≤W) (run : GeometryReturn pub mac bank mem fresh dest clock
      (emittedWords aug ord fit (Retained.emitter F hk original livePorts (Retained.privateControls F original controls emit₀)
        src keep) x word) es after result)
    (slot : Orig → ℕ) (address : ∀ j, (T₀).arguments ((f₀).arguments read₀) field₀ (pointer j)=slot j)
    (externalBase scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool) :
    ∃ fitPublic fitDescriptors,
      let places := atRanges (p := (T₀).publicDepth) (d := (T₀).chunkDepth) (dest := packetAt) (H := hdr) G₀ pointer fitPublic fitDescriptors
        (readings result) slot fs externalBase scratch burst external
      (∀ j, CellMemory (places j) ((places j).publicBase+
          ((Supplement.prefixParts (places j)).flatMap Source.Part.publicBuffer).length)
        (descriptorBank packetAt (T₀).publicDepth+readings result (descriptorBank packetAt (T₀).publicDepth+
          (2^(T₀).chunkDepth+(Markers.stop fitDescriptors j).val))) (readings result)) ∧
      ∀ (l : CellControlRows.Layout) (source : ℕ → ℕ) (geom : ℕ → ℕ) (i : ℕ) (c : A),
        globalCell l.toLayout source i = (number c).val →
        (Merged.site N semantic c rows.site rows.edge ports state).size+digits*g ≤ 2^w →
        let p := (Batch.produced l source (placeAt places) geom (fun _ => []) i).placed
        let logical := Merged.site N semantic c rows.site rows.edge ports state
        p.directory = Placement.packet N semantic c rows.site rows.edge ports state (Reports.fields logical.size g digits) ∧
          p.privateWires = logical.work := by
  have receive := returned F occupied portUsed boxes old fields valid S sh lh priv reports hs oldKey bindKey siteRoom
    keyRoom base pointer pad hdr hk original livePorts controls src keep aug ord fit x word cp N rows ports cell state fs
    hist physical resolved sizeFit incoming ordinal live used wide boxRoom rowRoom capRoom three known reportRows vectors limit
    limitRoom bounds sourceRoom descRoom header width run
  exact reported_operands (F := F) (occupied := occupied) (portUsed := portUsed) (boxes := boxes)
    (old := old) (original := original) (arena := arena) (stride := stride) (gap := gap) (desc := desc)
    (valid := valid) (S := S) (sh := sh) (lh := lh) (pointer := pointer) (hdr := hdr)
    (src := src) (keep := keep) (aug := aug) (ord := ord) (fit := fit) (x := x) (word := word) (cp := cp)
    (N := N) (rows := rows) (ports := ports) (A := A) (semantic := semantic) (number := number) (state := state)
    fs physical sizeFit slot address externalBase scratch burst external receive.2.1 receive.2.2

/-- The complete front-receipt words determine the same finite-field launch data. -/
theorem returned_finite_operands_of_words (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (width : w≤W)
    (constants : ∀ bit, src.eval y₀ (.inr bit)=bit)
    (front : ∀ i, readings result (dest+i.val) = ParseBatchSort.value (fun j =>
      (Retained.emitter F hk original livePorts (Retained.privateControls F original controls emit₀)
        src keep).eval y₀ (i,j)))
    (slot : Orig → ℕ) (address : ∀ j, (T₀).arguments ((f₀).arguments read₀) field₀ (pointer j)=slot j)
    (externalBase scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool) :
    ∃ fitPublic fitDescriptors,
      let places := atRanges (p := (T₀).publicDepth) (d := (T₀).chunkDepth) (dest := packetAt) (H := hdr) G₀ pointer fitPublic fitDescriptors
        (readings result) slot fs externalBase scratch burst external
      (∀ j, CellMemory (places j) ((places j).publicBase+
          ((Supplement.prefixParts (places j)).flatMap Source.Part.publicBuffer).length)
        (descriptorBank packetAt (T₀).publicDepth+readings result (descriptorBank packetAt (T₀).publicDepth+
          (2^(T₀).chunkDepth+(Markers.stop fitDescriptors j).val))) (readings result)) ∧
      ∀ (l : CellControlRows.Layout) (source : ℕ → ℕ) (geom : ℕ → ℕ) (i : ℕ) (c : A),
        globalCell l.toLayout source i = (number c).val →
        (Merged.site N semantic c rows.site rows.edge ports state).size+digits*g ≤ 2^w →
        let p := (Batch.produced l source (placeAt places) geom (fun _ => []) i).placed
        let logical := Merged.site N semantic c rows.site rows.edge ports state
        p.directory = Placement.packet N semantic c rows.site rows.edge ports state (Reports.fields logical.size g digits) ∧
          p.privateWires = logical.work := by
  have sectionWords := Retained.packet_image_of_words F hk width original livePorts controls emit₀ src keep
    y₀ constants dest result front
  have receive := published_words F occupied portUsed boxes old fields valid S sh lh priv reports hs oldKey bindKey
    siteRoom keyRoom base pointer pad hdr (control := control) src keep aug ord fit x word cp N rows ports cell state
    fs hist physical resolved sizeFit incoming ordinal live used wide boxRoom rowRoom capRoom three known reportRows
    vectors limit limitRoom bounds sourceRoom descRoom header sectionWords.2.2.2
  exact reported_operands (F := F) (occupied := occupied) (portUsed := portUsed) (boxes := boxes)
    (old := old) (original := original) (arena := arena) (stride := stride) (gap := gap) (desc := desc)
    (valid := valid) (S := S) (sh := sh) (lh := lh) (pointer := pointer) (hdr := hdr)
    (src := src) (keep := keep) (aug := aug) (ord := ord) (fit := fit) (x := x) (word := word) (cp := cp)
    (N := N) (rows := rows) (ports := ports) (A := A) (semantic := semantic) (number := number) (state := state)
    fs physical sizeFit slot address externalBase scratch burst external receive.1 receive.2

/-- The returned packet words in an arbitrary native memory image determine all field launch operands. -/
theorem returned_finite_operands_in_ram (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (ram : ℕ → ℕ) (packetWords : ∀ i : Fin (Total (T₀).publicDepth (T₀).chunkDepth), ram (packetAt+i.val) =
      ParseBatchSort.value (fun j => (emit₀).eval read₀ (.inl (i,j))))
    (slot : Orig → ℕ) (address : ∀ j, (T₀).arguments ((f₀).arguments read₀) field₀ (pointer j)=slot j)
    (externalBase scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool) :
    ∃ fitPublic fitDescriptors,
      let places := atRanges (p := (T₀).publicDepth) (d := (T₀).chunkDepth) (dest := packetAt) (H := hdr) G₀ pointer fitPublic fitDescriptors
        ram slot fs externalBase scratch burst external
      (∀ j, CellMemory (places j) ((places j).publicBase+
          ((Supplement.prefixParts (places j)).flatMap Source.Part.publicBuffer).length)
        (descriptorBank packetAt (T₀).publicDepth+ram (descriptorBank packetAt (T₀).publicDepth+
          (2^(T₀).chunkDepth+(Markers.stop fitDescriptors j).val))) ram) ∧
      ∀ (l : CellControlRows.Layout) (source : ℕ → ℕ) (geom : ℕ → ℕ) (i : ℕ) (c : A),
        globalCell l.toLayout source i = (number c).val →
        (Merged.site N semantic c rows.site rows.edge ports state).size+digits*g ≤ 2^w →
        let p := (Batch.produced l source (placeAt places) geom (fun _ => []) i).placed
        let logical := Merged.site N semantic c rows.site rows.edge ports state
        p.directory = Placement.packet N semantic c rows.site rows.edge ports state (Reports.fields logical.size g digits) ∧
          p.privateWires = logical.work := by
  have receive := published_ram F occupied portUsed boxes old fields valid S sh lh priv reports hs oldKey bindKey
    siteRoom keyRoom base pointer pad hdr (control := control) src keep aug ord fit x word cp N rows ports cell state
    fs hist physical resolved sizeFit incoming ordinal live used wide boxRoom rowRoom capRoom three known reportRows
    vectors limit limitRoom bounds sourceRoom descRoom header ram packetWords
  exact reported_operands (F := F) (occupied := occupied) (portUsed := portUsed) (boxes := boxes)
    (old := old) (original := original) (arena := arena) (stride := stride) (gap := gap) (desc := desc)
    (valid := valid) (S := S) (sh := sh) (lh := lh) (pointer := pointer) (hdr := hdr)
    (src := src) (keep := keep) (aug := aug) (ord := ord) (fit := fit) (x := x) (word := word) (cp := cp)
    (N := N) (rows := rows) (ports := ports) (A := A) (semantic := semantic) (number := number) (state := state)
    fs physical sizeFit slot address externalBase scratch burst external receive.1 receive.2

/-- After placement uses the scratch prefix, the retained packet suffix still determines each field-valued launch. -/
theorem returned_finite_operands_of_packet_words (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (packetWords : ∀ i : Fin (Total (T₀).publicDepth (T₀).chunkDepth), readings result (packetAt+i.val) =
      ParseBatchSort.value (fun j => (emit₀).eval read₀ (.inl (i,j))))
    (slot : Orig → ℕ) (address : ∀ j, (T₀).arguments ((f₀).arguments read₀) field₀ (pointer j)=slot j)
    (externalBase scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool) :
    ∃ fitPublic fitDescriptors,
      let places := atRanges (p := (T₀).publicDepth) (d := (T₀).chunkDepth) (dest := packetAt) (H := hdr) G₀ pointer fitPublic fitDescriptors
        (readings result) slot fs externalBase scratch burst external
      (∀ j, CellMemory (places j) ((places j).publicBase+
          ((Supplement.prefixParts (places j)).flatMap Source.Part.publicBuffer).length)
        (descriptorBank packetAt (T₀).publicDepth+readings result (descriptorBank packetAt (T₀).publicDepth+
          (2^(T₀).chunkDepth+(Markers.stop fitDescriptors j).val))) (readings result)) ∧
      ∀ (l : CellControlRows.Layout) (source : ℕ → ℕ) (geom : ℕ → ℕ) (i : ℕ) (c : A),
        globalCell l.toLayout source i = (number c).val →
        (Merged.site N semantic c rows.site rows.edge ports state).size+digits*g ≤ 2^w →
        let p := (Batch.produced l source (placeAt places) geom (fun _ => []) i).placed
        let logical := Merged.site N semantic c rows.site rows.edge ports state
        p.directory = Placement.packet N semantic c rows.site rows.edge ports state (Reports.fields logical.size g digits) ∧
          p.privateWires = logical.work :=
  returned_finite_operands_in_ram F occupied portUsed boxes old original arena stride gap desc valid S sh lh hs
    oldKey bindKey siteRoom keyRoom base pointer pad hdr (control:=control) src keep aug ord fit x word cp N rows
    ports A semantic number state fs hist physical resolved sizeFit incoming ordinal live used wide boxRoom rowRoom
    capRoom three known reportRows vectors limit limitRoom bounds sourceRoom descRoom header (readings result) packetWords
    slot address externalBase scratch burst external

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Fused.W0123
section


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedNamedWidthRead
section
/-! # The two assigned private widths at a named geometry state

The source word valuation reads the original named geometry and the physical
work and extent of each private program. Its static port header and expanded
record bound are carried at the same state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Packing.Inherited.WorkWords InheritedBank
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop}
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
local notation3 "At" j => NamedState.Admissible (src.NamedGood last high V E w cap keep) j
local notation3 "Words" j => WithWidths (src.StatePins last high V E w j) (V j) w

/-- The full assigned geometry, both physical widths, static port addresses
and genuine expanded load at the scheduled inner state. -/
structure WidthRead (bound : ℕ → ℕ) (j : ℕ) (a : At j) (old : Site.Programs a.val.placed.pack.layout)
    (y : (Words j) → Bool) : Prop where
  /-- The geometry subarray is the named state's assigned valuation. -/
  geometry : y ∘ Sum.inl = a.val.words
  /-- Both columns cover every occupied row and give zero on every vacant row. -/
  widths : ∀ b, Covers a.val.names.sites (fun v => if b then (old v).program.size else (old v).program.work)
    (assignedColumn b) y
  /-- The recursively nested port table uses the actual layout and owner names. -/
  ports : (header.nested k V j).Reads a.val.placed.pack.layout a.val.names.sites (Parallel.nestedPorts k leaf j)
  /-- The actual placed programs meet the expanded record bound at this level. -/
  capacity : RecordsWithin a.val.placed old.bankFields true (bound j)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNamedWidths
section
/-! # Child width operands of the named frozen-tape node

A public parallel site row decodes into its child and original row. Its work
and extent fields alias the assigned width bits of that child. The same
child valuation supplies the physical geometry. The private program at the
parallel input has exactly the incoming width certified by its lineage.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open ParseBatchSort Shortening.PublicParallel WorkWords VPVNP.VerifierNetwork
open scoped Classical

variable {σ : Type*} {k V w : ℕ}

/-- A work or extent bit at the public flat site row, selected from the
corresponding child's shared geometry-and-width input rectangle. -/
def childWidth {Geo : Type} (pin : Fin k → WithWidths Geo V w → σ) (extent : Bool)
    (z : Fin (k*V)) (bit : Fin w) : σ :=
  let a := finProdFinEquiv.symm z
  pin a.1 (.inr (a.2,extent,bit))

/-- Every flattened public slot selects its own child, site, field and bit. -/
theorem childWidth_flat {Geo : Type} (pin : Fin k → WithWidths Geo V w → σ) (extent : Bool)
    (i : Fin k) (z : Fin V) (bit : Fin w) :
    childWidth pin extent (flat i z) bit = pin i (.inr (z,extent,bit)) := by
  simp only [childWidth,flat,Equiv.symm_apply_apply]

/-- Every actual assigned child width is recovered without gates; vacant
public names remain zero across the disjoint flat array. -/
theorem childWidth_covers {Geo : Type} [Fintype Geo] [Fintype σ] {X : Fin k → Type*}
    (pin : Fin k → WithWidths Geo V w → σ) (extent : Bool) (x : σ → Bool)
    (names : ∀ i, X i ↪ Fin V) (amount : ∀ i, X i → ℕ)
    (h : ∀ i,WorkWords.Covers (names i) (amount i) (assignedColumn extent) (x ∘ pin i)) :
    WorkWords.Covers (parallelName names) (fun z => amount z.1 z.2)
      (Frame.initial (fun z : Fin (k*V) × Fin w => childWidth pin extent z.1 z.2)) x := by
  constructor
  · rintro ⟨i,v⟩
    change value (fun j => (Frame.initial _).eval x (flat i (names i v),j)) = _
    simpa only [Frame.initial_eval,childWidth_flat,assignedColumn,Function.comp_apply] using (h i).live v
  · intro z hz
    obtain ⟨⟨i,row⟩,rfl⟩ := finProdFinEquiv.surjective z
    have hole : row ∉ Set.range (names i) := fun hr => hz ((parallelName_mem names i row).mpr hr)
    change value (fun j => (Frame.initial _).eval x (flat i row,j)) = 0
    simpa only [Frame.initial_eval,childWidth_flat,assignedColumn,Function.comp_apply] using (h i).hole row hole

/-- The full flattened input column is a projection of existing pins. -/
theorem childWidth_frame_size {Geo : Type} [Fintype σ] (pin : Fin k → WithWidths Geo V w → σ) (extent : Bool) :
    (Frame.initial (fun z : Fin (k*V) × Fin w => childWidth pin extent z.1 z.2)).size = 0 := rfl

end Packing.Inherited.FrozenTape

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicParallel
open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.Inherited.FrozenTape
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop}
variable (i : Fin b) (c : Fin k → NamedState.Admissible (src.NamedGood last high V E w cap keep) i.val)
variable (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np) (bound : ℕ → ℕ)
variable {σ : Type*} (x : σ → Bool)
variable (pin : Fin k → WithWidths (src.StatePins last high V E w i.val) (V i.val) w → σ)
variable (previous : ∀ j, WidthRead header leaf bound i.val (c j) (old j) (x ∘ pin j))
include previous

/-- On every genuine named child valuation the flat raw parallel pack has
exactly the work, extent and incoming operands required by the frozen node's
image theorem. The child geometry is the original named geometry. -/
theorem frozen_node_widths :
    let p := raw (fun j => (c j).val.placed)
    let names := parallelName (fun j => (c j).val.names.sites)
    let states (v : p.layout.Site) := (old v.1 v.2).program
    (∀ j, x ∘ pin j ∘ Sum.inl = (c j).val.words) ∧
    (∀ v : p.layout.Site, ParseBatchSort.value (x ∘ childWidth pin false (names v)) = (states v).work) ∧
    (∀ v : p.layout.Site, ParseBatchSort.value (x ∘ childWidth pin true (names v)) = (states v).size) ∧
    ∀ v : p.layout.Site,(states v).incoming = incoming p.layout v := by
  intro p names states
  refine ⟨fun j => (previous j).geometry,?_,?_,?_⟩
  · rintro ⟨j,v⟩
    have read := ((previous j).widths false).live v
    change ParseBatchSort.value (fun z => x (childWidth pin false (flat j ((c j).val.names.sites v)) z)) = _
    simpa only [childWidth_flat,assignedColumn,VPVNP.VerifierNetwork.Frame.initial_eval,Function.comp_apply,
      Bool.false_eq_true,ite_false] using read
  · rintro ⟨j,v⟩
    have read := ((previous j).widths true).live v
    change ParseBatchSort.value (fun z => x (childWidth pin true (flat j ((c j).val.names.sites v)) z)) = _
    simpa only [childWidth_flat,assignedColumn,VPVNP.VerifierNetwork.Frame.initial_eval,Function.comp_apply,
      ite_true] using read
  · rintro ⟨j,v⟩
    exact (old j v).size.trans ((Inherited.Parallel.incoming_eq (fun j => (c j).val.placed.pack.layout) j v).symm)

/-- The assigned work and extent both read zero on a vacant public parallel row. -/
theorem frozen_width_hole (field : Bool) (row : Fin (k*V i.val))
    (vacant : row ∉ Set.range (parallelName fun j => (c j).val.names.sites)) :
    ParseBatchSort.value (x ∘ childWidth pin field row) = 0 := by
  obtain ⟨⟨j,a⟩,rfl⟩ := finProdFinEquiv.surjective row
  have ha : a ∉ Set.range (c j).val.names.sites :=
    fun h => vacant ((parallelName_mem (fun j => (c j).val.names.sites) j a).mpr h)
  change ParseBatchSort.value (fun bit => x (childWidth pin field (flat j a) bit)) = 0
  simpa only [childWidth_flat,assignedColumn,VPVNP.VerifierNetwork.Frame.initial_eval,Function.comp_apply] using
    ((previous j).widths field).hole a ha

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNamedRead
section
/-! # Geometry, both width fields and immutable record image of an attained named node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited Packing.Inherited.FrozenTape
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (header : WorkWords.Ports np) (leaf : P ↪ Fin np) (bound : ℕ → ℕ) (j : ℕ) (S : Format)
    (a : NamedState.Admissible (path.NamedGood last high V E w cap keep) j)
    (programs : Site.Programs a.val.placed.pack.layout)
    (y : S.Output (path.StatePins last high V E w j) (V j) w w → Bool)

/-- The complete saved public valuation and its actual family of private programs. -/
structure Read : Prop where
  /-- True selected geometry, both private width columns, original port attachments and tile loads. -/
  widths : WidthRead header leaf bound j a programs (y ∘ Sum.inl)
  /-- All and only the actual site programs' public marked record fields at their saved names. -/
  tape : S.schema.Image (y ∘ Sum.inr) (a.val.names.sites.trans Fin.valEmbedding) (fun v => (programs v).program)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkNamedKernel
section
/-! # The fixed work-augmented inner compiler on the actual named schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicParallel
open Shortening.PublicEndpoints Packing Packing.Inherited Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes)

local notation3 "Seeds" i => Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (Fin.val i+1))
local notation3 "Words" j => WithWidths (src.StatePins last high V E w j) (V j) w
local notation3 "Pins" => Pin (Cube D) (fun i => (src.pattern i).bins.Bin) (src.asPath.depth last high) e.count (fun _ => w)
local notation3 "At" j => NamedState.Admissible (src.NamedGood last high V E w cap keep) j
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1)))))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w)

/-- Static seed code chosen before the scheduler's children and guesses. -/
noncomputable abbrev widthSeed (i : Fin b) : (Seeds i) ≃ Fin (Fintype.card (Seeds i)) :=
  r.directorySeed i

/-- Native work kernel before the schedule's histogram coordinate reindexing. -/
noncomputable def widthNode (i : Fin b) : Frame (LocalPins k (Words i.val) ((Seeds i) × Fin e.count × Fin w))
    (Result (Words (i.val+1))) :=
  jointAt (n := Fintype.card (Seeds i)) (A := Seeds i) (Old := src.StatePins last high V E w i.val)
    (B := Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (src.asPath.depth last high (i.val+1)+1) ⊕ ↥(src.catalog (i.val+1)))
    (V := V i.val) (V' := V (i.val+1)) (E := E (i.val+1)) (k := k) (w := w) e (r.widthSeed i).toEmbedding (header.nested k V i.val) (rect i) (fits i) (nodes i)

/-- Gate family used by the inner physical tree. Profile wires are reindexed
in precisely the order of the normalized program's own codec. -/
noncomputable def widthSteps : Steps k b (fun j => Words j) Pins :=
  fun j hj => scheduled (r.widthNode header rect fits ⟨j,hj⟩)
    (pinEquiv (I := Cube D) (B := fun i => (src.pattern i).bins.Bin) (depth := src.asPath.depth last high)
      (e := e) (fun _ => w) ⟨j,hj⟩) id


end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkNamed
section
/-! # The true width and port image of the fixed named node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicParallel
open Shortening.PublicEndpoints Packing Packing.Inherited Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes)

local notation3 (prettyPrint := false) "Seeds" i => Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "Words" j => WithWidths (src.StatePins last high V E w j) (V j) w
local notation3 (prettyPrint := false) "Pins" => Pin (Cube D) (fun i => (src.pattern i).bins.Bin) (src.asPath.depth last high) e.count (fun _ => w)
local notation3 (prettyPrint := false) "At" j => NamedState.Admissible (src.NamedGood last high V E w cap keep) j
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1)=siteCapacity e (k*V i.val) (Fintype.card (Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1)))))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w)

variable (seeds : ∀ i : Fin b, (Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1))) → ℕ) (number : e.Entry → ℕ) (bound : ℕ → ℕ)
variable (base : (PortTable.mk np leaf header).Widths bits w) (positive : ∀ i : Fin b, 0 < bound i.val)
variable (growth : ∀ i : Fin b, loadMultiplier e*(src.pattern i).record*k*bound i.val ≤ bound (i.val+1))
variable (word : ∀ i : Fin b, 2*bound (i.val+1) < 2^w)
variable (i : Fin b) (c : Fin k → NamedState.Admissible (src.NamedGood last high V E w cap keep) i.val)
variable (q : (r.program.stage i c).Index e)
variable (old : ∀ j, Site.Programs (c j).val.placed.pack.layout) (y : Fin k → WithWidths (src.StatePins last high V E w i.val) (V i.val) w → Bool)
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "dir" => r.directory i c q
local notation3 (prettyPrint := false) "g" => (r.program.codec r.fits).word i.val i.isLt c q
local notation3 (prettyPrint := false) "native" => NamedReceipt.word st (r.fits i c) q
local notation3 (prettyPrint := false) "port" => Parallel.nestedPorts k leaf i.val
local notation3 (prettyPrint := false) "ids" => Parallel.portRows k port
local notation3 (prettyPrint := false) "tape" => (st).privatePrograms e q old (dir).sites (dir).cables ids (seeds i) number
local notation3 (prettyPrint := false) "result" => r.program.advance i c q
local notation3 (prettyPrint := false) "assign" => Sum.elim (fun z : Fin k × Words i.val => y z.1 z.2)
local notation3 (prettyPrint := false) "out" => ((r.widthSteps header rect fits i.val i.isLt).eval (assign g)) ∘ Sum.inl

include base positive growth word in
/-- The raw work node on the true histogram word computes both fields at the
actual second dense save, for the very same private programs as the named geometry. -/
theorem widthNode_read (previous : ∀ j, WidthRead header leaf bound i.val (c j) (old j) (y j)) :
    WidthRead header leaf bound (i.val+1) result
      (r.program.savePrivatePrograms r.saveNames (r.privateSiteRows leaf seeds) number i c q old)
      ((r.widthNode header rect fits i).eval (assign native) ∘ Sum.inl) := by
  have oldGeo : (fun z : Fin k × src.StatePins last high V E w i.val => y z.1 (.inl z.2)) =
      fun z => (c z.1).val.words z.2 := funext fun z => congrFun (previous z.1).geometry z.2
  have hrows := (r.directorySeed_spec i c q).1
  have hs : (dir).sites.trans (finCongr (rect i)).toEmbedding =
      siteRows e (st).input (parallelName fun j => (c j).val.names.sites) (r.widthSeed i).toEmbedding :=
    DFunLike.ext _ _ fun v => Fin.ext (hrows v)
  have ep := r.geometry_endpoints i c q
  let T := loadMultiplier e*(src.pattern i).record*k*bound i.val
  have capT : 2*T < 2^w := (Nat.mul_le_mul_left 2 (growth i)).trans_lt (word i)
  let data := fun j => (old j).bankFields
  let fields := header.nested k V i.val
  have fieldOK := header.nested_widths leaf k V base i.val
  have prevOK := fun j => (previous j).ports
  have branch := jointAt_image (Old := src.StatePins last high V E w i.val)
    (B := Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (src.asPath.depth last high (i.val+1)+1) ⊕ ↥(src.catalog (i.val+1)))
    e fields (rect i) (fits i) st q old (fun j => (c j).val.names.sites) dir
    (r.widthSeed i).toEmbedding port (seeds i) number (nodes i) y (r.fits i c) hs
    (fun j => (previous j).widths true) (by rw [oldGeo]; exact ep)
    prevOK fieldOK.fit fieldOK.holes data (positive i) (r.installed i c).records
    (fun j => (previous j).capacity) (fun _ _ => ⟨le_rfl,le_rfl⟩) capT
  constructor
  · have geom := branch.1
    rw [oldGeo] at geom
    exact geom.trans (r.geometry_words i c q)
  · intro b
    let measure (s : Site) := if b then s.size else s.work
    exact Covers.stored dir (result).val.names (r.stored i c q) (r.saved_names i c q) tape
      (assignedColumn b) _ measure (branch.2 b)
  · let p := (st).result e q
    have hp : (fields.parallel k (V i.val)).Reads p.pack.layout (dir).sites ids := by
      constructor
      · rintro ⟨j,a⟩
        have he := finProdFinEquiv.symm_apply_apply (j,port a)
        change (finProdFinEquiv.symm (finProdFinEquiv (j,port a))).1.val*V i.val +
          fields.host (finProdFinEquiv.symm (finProdFinEquiv (j,port a))).2 = _
        rw [he,(prevOK j).attach a,hrows]
        change j.val*V i.val+_ = _+V i.val*j.val
        ac_rfl
      · exact (header.nested_widths leaf k V base (i.val+1)).live
      · exact (header.nested_widths leaf k V base (i.val+1)).holes
    exact Ports.Reads.stored p (result).val.placed dir (result).val.names (r.stored i c q)
      _ _ (r.saved_names i c q) hp
  · have ht := (st).privatePrograms_bankWithin e q old (dir).sites (dir).cables ids (seeds i) number data
      (r.installed i c).records true (positive i) (fun j => (previous j).capacity) (fun _ _ => ⟨le_rfl,le_rfl⟩)
    have stored := bankWithin_stored (fin' := portFintype (P := P) (k := k) (b := i.val+1)) ((st).result e q) (result).val.placed dir (r.stored i c q)
      tape true T ht
    exact fun t => (stored t).trans (growth i)

include base positive growth word in
/-- Reindexing the node's guess wires gives the same readback on the normalized
inner compiler's public history encoding. -/
theorem widthSteps_read (previous : ∀ j, WidthRead header leaf bound i.val (c j) (old j) (y j)) :
    WidthRead header leaf bound (i.val+1) result
      (r.program.savePrivatePrograms r.saveNames (r.privateSiteRows leaf seeds) number i c q old) out := by
  let localGuess := pinEquiv (I := Cube D) (B := fun i => (src.pattern i).bins.Bin) (depth := src.asPath.depth last high)
    (e := e) (fun _ => w) i
  have hw : g ∘ localGuess = native := word_at_pin (B := fun i => (src.pattern i).bins.Bin)
    (lev := src.asPath.depth last high) (w := fun _ => w) i st (r.fits i c) q
  have wire := scheduled_eval (r.widthNode header rect fits i) localGuess id (fun z : Fin k × Words i.val => y z.1 z.2) g
  rw [hw] at wire
  have outEq : out = (r.widthNode header rect fits i).eval (assign native) ∘ Sum.inl :=
    funext fun z => congrFun wire (.inl z)
  rw [outEq]
  exact r.widthNode_read header leaf rect fits seeds number bound base positive growth word i c q old y previous

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkNamedCost
section
/-! # Sparse work overhead on the named compiler's canonical histogram pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicParallel
open Shortening.PublicEndpoints Packing Packing.Inherited Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes)

local notation3 "Seeds" i => Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (Fin.val i+1))
local notation3 "Words" j => WithWidths (src.StatePins last high V E w j) (V j) w
local notation3 "Pins" => Pin (Cube D) (fun i => (src.pattern i).bins.Bin) (src.asPath.depth last high) e.count (fun _ => w)
local notation3 "At" j => NamedState.Admissible (src.NamedGood last high V E w cap keep) j
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1)))))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w)

/-- The actual scheduled geometry is shared. All additional gates are charged
to its live-capacity rectangle, the grouped ports and the seed population. -/
theorem widthSteps_cubic (i : Fin b) {R W : ℕ}
    (rows : 1+CellAddressCircuit.count (V (i.val+1)) (E (i.val+1)) (k*Parallel.nestedCapacity k np i.val) (V (i.val+1)) ≤ R)
    (seeds : Fintype.card (Seeds i) ≤ R) (width : w ≤ W) (depth : Nat.clog 2 R ≤ W) :
    (r.widthSteps header rect fits i.val i.isLt).size ≤ (nodes i).size +
      (4100+100*(2*e.count+1+birthNodes e))*R*(W+1)^3 := by
  have size : (r.widthSteps header rect fits i.val i.isLt).size = (r.widthNode header rect fits i).size :=
    scheduled_size ..
  rw [size]
  exact jointAt_cubic e (r.widthSeed i).toEmbedding (header.nested k V i.val) (rect i) (fits i)
    (nodes i) rows seeds width depth

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkSelectedScanCost
section
/-! # Sparse gate cost of a grouped exterior directory on the selected word width -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity Packing Packing.Inherited
open Packing.Inherited.WorkWords EnrichedOuter TeamScales
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m np : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
variable {start : ℕ}

/-- Each copy of each grouped original port has a slot in the site's actual old
rectangle. The same inequality holds on all intermediate source levels. -/
theorem widthPorts_le (base : np ≤ CoverScale.sites (Cube D) start) (t j : ℕ) :
    Parallel.nestedCapacity S.fanIn (portCapacity S np t) j ≤ (before S start t j).sites := by
  rw [path_count]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ base)).trans ((FrozenTape.ports_fit S start).2 t j)

/-- A bounded site, cable and grouped port rectangle pays for the work and extent scans. -/
theorem widthCharge_cubic {s n w L : ℕ} (edge : ℕ) (ports : n ≤ s) (sites : s ≤ 2^w)
    (edges : edge ≤ 2^w) (word : w = 60*L) (hL : 1 ≤ L) :
    Prep.charge s edge n w ≤ 32000*(s+edge+1)*66^3*L^3 := by
  let R := 8*(s+edge+1)
  have rs : 1+CellAddressCircuit.count s edge n s ≤ R := by dsimp [CellAddressCircuit.count,R]; omega
  have log : Nat.clog 2 R ≤ w+5 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have pos : 0<2^w := by positivity
    dsimp only [R]
    norm_num
    omega
  have size := Prep.charge_cubic rs (show w ≤ w+5 by omega) log
  have bits : w+5+1 ≤ 66*L := by omega
  apply size.trans ((Nat.mul_le_mul_left (4000*R) (Nat.pow_le_pow_left bits 3)).trans_eq ?_)
  dsimp only [R]
  ring

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkSeedCost
section
/-! # Sparse gate budget of the repeated bottom work and extent initializer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords.BottomPrep

open Shortening.PublicEndpoints Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork

variable {V E n w : ℕ} {σ Geo Data : Type} [Fintype σ] [Fintype Geo]
    (geom : Frame σ Geo) (read : Inputs Data V E w w → Geo) (ports : Ports n)
    (fits : V ≤ 2^w) (occupied : Fin V → Bool) (copies fine report : ℕ)

/-- Count every gate of the repeated bottom box initializer, including its physical
geometry and both incidence scans, with the one leaf flag charged to the same rectangle. -/
theorem frame_rowWork (tiles L : ℕ) (small : geom.size ≤ 2) (groups : n ≤ V) (cables : E ≤ 2^w)
    (word : w = 60*L) (hL : 1 ≤ L) :
    (frame geom read ports fits occupied copies fine report).size+1 ≤
      rowWork (3+64000*66^3) tiles L 3 ⟨V,E⟩ := by
  have counted := frame_size geom read ports fits occupied copies fine report
  have scan := widthCharge_cubic E groups fits cables word hL
  let s : Shape := ⟨V,E⟩
  have used : V+E+1 ≤ s.volume tiles := by dsimp only [s,Shape.volume]; omega
  have size := Nat.mul_le_mul_right (L^3) (Nat.mul_le_mul_right (66^3) (Nat.mul_le_mul_left 32000 used))
  have base : 1 ≤ s.volume tiles*L^3 := Nat.mul_pos ((by omega : 1 ≤ V+E+1).trans used) (Nat.pow_pos hL)
  calc
    _ ≤ 3+2*(32000*s.volume tiles*66^3*L^3) := by
      have cost := scan.trans size
      omega
    _ ≤ 3*(s.volume tiles*L^3)+2*(32000*s.volume tiles*66^3*L^3) :=
      Nat.add_le_add_right (by omega) _
    _ = _ := by unfold rowWork; dsimp only [s]; ring

end Packing.Inherited.WorkWords.BottomPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkSeedFrame
section
/-! # The joint work, extent and geometry circuit at the grouped seed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.WorkWords Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open Shortening.PreparedBins TeamContraction SelectedSchedule
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 500000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*TeamScales.logWidth r n
local notation "B" => SelectedSchedule.boundary S (d+1)
local notation "O" => Pins S (d+1) B w 0
local notation "size₀" => seedSiteCapacity n r axes d
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "data₀" => AddressCircuit.ProductSlots axes (depth S (d+1) 0+1)
local notation "header" => WorkWords.grouped tiles extent

include plan in
theorem seedFit : (B 0).sites ≤ 2^w := by
  rw [gridShape_zero]
  exact plan.fits

abbrev endPin : Shortening.PublicEndpoints.Inputs (AddressCircuit.ProductSlots axes (depth S (d+1) 0+1))
    (B 0).sites (B 0).edges w w → O := fun j => .inr (.inr j)

variable {σ : Type} [Fintype σ] (base : Frame σ (Pins S (d+1) (boundary S (d+1)) (60*TeamScales.logWidth r n) 0))

/-- The physical seed initializer augmented by the two incidence passes for the real
one-copy fine and report padding. It is shared by every private verifier and table. -/
noncomputable def seedWidthFrame : Frame σ (OuterWidthPins S (d+1) B w 0) :=
  BottomPrep.frame (Geo := O) (Data := data₀) (V := (B 0).sites) (E := (B 0).edges)
    («w» := w) (n := tiles) base (endPin (n := n) (r := r) (d := d) S) header (seedFit S plan)
    (fun _ => true) copies (3*size₀) size₀

/-- The explicit cost of the geometric initializer and both width passes. -/
theorem seedWidthFrame_size : (seedWidthFrame S plan base).size ≤ base.size +
    2*Prep.charge (B 0).sites (B 0).edges tiles w :=
  BottomPrep.frame_size (Geo := O) (Data := data₀) (V := (B 0).sites) (E := (B 0).edges)
    («w» := w) (n := tiles) base (endPin (n := n) (r := r) (d := d) S) header (seedFit S plan)
    (fun _ => true) copies (3*size₀) size₀

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkMeasuredSeed
section
/-! # Rectangular gate bound at the width-bearing grouped seed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.PublicCapacity
open Packing Packing.Inherited.WorkWords SelectedSchedule Diagonal TeamScales Filter
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {σ : Type} [Fintype σ]

/-- Every two-gate geometric initializer of the actual grouped seed pays for its two full
width passes and leaf guard within the bottom rectangle. -/
theorem seedWidthFrame_rowWork
    (base : Frame σ (Pins S (d+1) (SelectedSchedule.boundary S (d+1)) (60*logWidth r n) 0)) (small : base.size ≤ 2)
    (edgeFit : (boundary S (d+1) 0).edges ≤ 2^(60*logWidth r n)) (hL : 1 ≤ logWidth r n) :
    (seedWidthFrame S plan base).size+1 ≤ rowWork (3+64000*66^3) (CoverScale.sites (Cube D) (d+1))
      (logWidth r n) 3 (bottom (D:=D) (d+1)) := by
  unfold seedWidthFrame
  apply BottomPrep.frame_rowWork _ _ _ _ _ _ _ _ _ _ small _ edgeFit rfl hL
  rw [gridShape_zero]
  exact le_rfl

/-- The cable range in the initial width computation follows uniformly from the calibrated
cover. Thus the cubic leaf bound holds for every realized seed plan at the chosen depth. -/
theorem eventually_seedWidthFrame_rowWork {a x : ℕ} (scales : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let d := CoverScale.initialDepth (Cube D) r n-1
      let L := logWidth r n
      ∀ {T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
        {σ : Type} [Fintype σ] (base : Frame σ (Pins S (d+1) (boundary S (d+1)) (60*L) 0)),
        base.size ≤ 2 → (seedWidthFrame S plan base).size+1 ≤
          rowWork (3+64000*66^3) (CoverScale.sites (Cube D) (d+1)) L 3 (bottom (D:=D) (d+1)) := by
  filter_upwards [eventually_boundaries S scales,eventually_ge_atTop 1] with n rows hn
  intro r hr d L T copies headerFactor Q plan σ _ base small
  have hs : 1 ≤ CoverScale.initialDepth (Cube D) r n := Nat.succ_pos _
  have depth : d+1 = CoverScale.initialDepth (Cube D) r n := by dsimp only [d]; omega
  let start := CoverScale.initialDepth (Cube D) r n
  have hL : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (by decide : 1≤Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr]))
  have fit : r*n ≤ 2^(60*L) := by
    have pow : 2*n*r ≤ 2^L := by
      rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
      exact Nat.le_pow_clog (by decide) _
    exact (show r*n ≤ 2*n*r by nlinarith).trans (pow.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  apply seedWidthFrame_rowWork S plan base small _ hL
  rw [depth]
  exact (show (boundary S start 0).edges ≤ (boundary S start 0).volume (CoverScale.sites (Cube D) start)
    by dsimp only [Shape.volume]; omega).trans (((rows r hr).1 0 (Nat.zero_le _)).trans fit)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSeedInitial
section
/-! # Initial frozen-row, geometry and width frame of the actual grouped seed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar SelectedSchedule TeamScales
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2600000
set_option maxRecDepth 7500

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "B" => SelectedSchedule.boundary S (d+1)
local notation "O" => Pins S (d+1) B w 0
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation3 "channels" => (groupedGridRows G axes d order position copies).edge
local notation3 "groups" => (Equiv.refl (Fin tiles)).toEmbedding
local notation3 "rs₀" => FrozenTape.Seed.rows n r order position channels groups copies
local notation3 "key₀" => order.symm.toEmbedding.trans (Fin.castLEEmb plan.fits)

/-- The initial physical immutable-row format before any choice of private
routed query witness, sidecar or coefficient table. -/
noncomputable abbrev seedFormat (copies : ℕ) := Format.bottom
  (FrozenTape.Seed.rows n r order position (groupedGridRows G axes d order position copies).edge groups copies) 0 w

variable {σ : Type} [Fintype σ] (base : Frame σ (Pins S (d+1) (SelectedSchedule.boundary S (d+1)) (60*logWidth r n) 0))

local notation3 "fmt" => seedFormat G order position copies

/-- The actual initial public frame, sharing the geometric and width pass and
appending the literal original sparse records in the same physical row names. -/
noncomputable def seedTapeFrame : Frame σ (ProgramSchemas.outerPins S (d+1) w fmt 0) :=
  parallelFrame (seedWidthFrame S plan base) (Bottom.frame rs₀ 0 w key₀)

/-- Publishing the original sparse box references and ties adds at most two
constant gates to the real measured grouped-grid frame. -/
theorem seedTapeFrame_size :
    (seedTapeFrame S plan G order position base).size ≤ (seedWidthFrame S plan base).size+2 := by
  exact (parallelFrame_size (seedWidthFrame S plan base) (Bottom.frame rs₀ 0 w key₀)).le.trans
    (Nat.add_le_add_left (Bottom.frame_size (σ:=σ) rs₀ 0 w key₀) _)

/-- The gate coefficient and exponent at the base precede the verifier witness
and even its public input assignment. -/
theorem seedTapeFrame_rowWork (small : base.size ≤ 2) (edgeFit : (B 0).edges ≤ 2^w) (hL : 1 ≤ logWidth r n) :
    (seedTapeFrame S plan G order position base).size+1 ≤ rowWork (5+64000*66^3)
      (CoverScale.sites (Cube D) (d+1)) (logWidth r n) 3 (bottom (D:=D) (d+1)) := by
  have widths := seedWidthFrame_rowWork S plan base small edgeFit hL
  have two := seedTapeFrame_size S plan G order position base
  let vol := (bottom (D:=D) (d+1)).volume (CoverScale.sites (Cube D) (d+1))
  have vpos : 0 < vol := by unfold vol Shape.volume; omega
  have unit : 1 ≤ vol*(logWidth r n)^3 := Nat.mul_pos vpos (Nat.pow_pos hL)
  unfold rowWork at widths ⊢
  change _ ≤ (5+64000*66^3)*vol*(logWidth r n)^3
  have calcEq : (5+64000*66^3)*vol*(logWidth r n)^3 =
      (3+64000*66^3)*vol*(logWidth r n)^3 + 2*(vol*(logWidth r n)^3) := by ring
  rw [calcEq]
  change _ ≤ (3+64000*66^3)*vol*(logWidth r n)^3 at widths
  omega

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end
end
