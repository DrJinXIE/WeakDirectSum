module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Fused.W0118
public import OAI.Fused.W0141
public import OAI.Grouped.G069
public import OAI.Grouped.G053
public import OAI.Fused.W0136
public import OAI.Grouped.G067
public import OAI.Fused.W0110
public import OAI.Grouped.G070
public import OAI.Grouped.G068
public import OAI.Fused.W0144
public import OAI.Grouped.G051
public import OAI.Grouped.G058
public import OAI.Grouped.G052
public import OAI.Fused.W0142
public import OAI.Grouped.G063
public import OAI.Grouped.G059

@[expose] public section

-- CLEAN MODULE OAI.Fused.W0175
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateFragmentRoom
section
/-! # The fragment directory of one returning candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option quotPrecheck false
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock Routing
open BorderVNP.Cube Physical Tally TeamContraction JointHeader PackedHistoryCircuit
open FiniteEvaluator CellMacro.Generator DiagonalTallyAllocation DiagonalTallyCellReports
open Packing Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs GeometryAdvice
open DiagonalTallyPacketEmit

variable {R w budget s np bits lenBits cellBits dim : ℕ} {P σ : Type*} [Fintype P] [Fintype σ]
    {widths : P → ℕ} (task : SignedTaskArena.Layout) {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration task.cube.n task.cube.header.d} {group : Fin task.cube.header.d → Fin (R+1)}
    {frame receiving : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub ep : Arg → Word w} {mac em : TeamOpcode.Macros w 8} {reg bank : Bank w} {mem before : Memory w}
    {I : Type*} [Fintype I] {host : I → Fin task.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {N : Network dim P widths} {cell : N.Site → Fin task.cube.cells} {A : Type*} {recv : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : CandidateSite (R:=R) (X:=budget) task.cube D pp lp raw owner decl group frame receiving pins fields f guess pub mac reg mem
      host key sizes N cell recv amount)
    {prof gates words width tail gap bankBits : ℕ} {original : Fin D.entries → N.Site} {live : Fin (D.teams*D.sites) → P}
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin np)
    (F : Fields s task.cube.cables np task.cube.cells cellBits lenBits bits σ) {x : σ → Bool}
local notation3 (prettyPrint := false) "first" => receiving+7*D.candidates
local notation3 (prettyPrint := false) "origin" => Allocation.dest first prof gates words width
local notation3 (prettyPrint := false) "tables" => bases origin task.cube.cables task.cube.cells D.entries
local notation3 (prettyPrint := false) "ctl" => controlsBase origin task.cube.cables task.cube.cells D.entries (D.teams*D.sites)
local notation3 (prettyPrint := false) "prior" => readings site.published.val.2.2
local notation3 (prettyPrint := false) "written" => readings site.receipt.history.dataInput

/-- The arbitrary report returned on this candidate's owned memory yields its
complete issued directory, all 37 controls and the sparse receiving geometry. The only
run after the owned return used here is the control opener and report reader. -/
theorem CandidateSite.issuedFragmentRoom (u : Fin (R+1))
    (opened : Returns Evaluator.SignedPrep.controls ep em bank before)
    (reported : Returns prepareCellReports ep em opened.val.2.1 opened.val.2.2)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {banks : CellBanks.Layout}
    {description : ℕ} (hdr : Fin D.entries → BottomReports.BundleHeader)
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fieldFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (allocation : ∀ c, suppliedSize N cell c+gap ≤ task.cube.cellStride)
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings site.geometry))
    (place : (privateLayout frame origin task.cube.cables task.cube.cells D.entries D.description gap).Image
      (readings site.geometry) D.entries (readings site.middle))
    (geomHeader : Header frame origin task.cube.cables task.cube.cells D.entries (readings site.geometry))
    {readerIn readerGuess readerGates : ℕ} (high : task.endAddress w readerIn readerGuess readerGates < 2^w)
    (reserve : task.cube.header.header=Allocation.stop first prof gates words width w)
    (complete : task.cube.cables*3+(RoutingOutputs.count task.cube.cables task.cube.cells D.entries (D.teams*D.sites)+
      ((task.cube.cells+(D.entries+task.cube.cells))+(37+tail))) ≤ words)
    {input : ℕ → ℕ} {home : Fin D.entries → Fin task.cube.cells} (native : NativeEntry task.cube frame ctl decl.1 R input prior written)
    (control : FrozenControlEntry task (task.openInputs u.val frame (tables).ends ctl (tables).livePairs
      (D.teams*D.sites) D.entries bankBits home hdr) frame (ep 0).val ctl (tables).ends w
      (fun c => suppliedSize N cell c) written (readings before))
    (seed : PreparedReportInput ep opened.val.2.2 cs q description)
    (alloc : ReportAllocation task.before task.after banks l cs q) (bankAt : banks.bankStart=task.cube.cellBank) :
    IssuedReportFrame task ep reported.val.2.2 (tables).ends ctl (D.directory pp lp).length := by
  have head : readings ep 0=frame := control.frame
  have low : frame+112≤receiving := site.origin ▸ site.placement.rawStart
  have rawAt : readings site.middle (frame+8)=receiving := site.origin ▸ site.placement.pointers.1
  have actual : readings (Directory.ISA.publish site.middle frame receiving (D.directory pp lp))=prior := by
    rw [site.actual,site.origin]
  have header := published_routing_header pp lp place geomHeader low (by unfold Allocation.dest Allocation.temp; omega)
  have ends := site.rows.choose_spec.choose
  rw [site.origin] at ends
  have keep : CubeAllocation.HostRetention task.cube frame prior written (readings before) :=
    ⟨control.retained.primary,fun j hj h₀ h₁ => (control.retained.lower j hj h₀ h₁).trans (native.low j hj),control.retained.tables⟩
  have one (j : ℕ) (small : j<112) (ne₁ : j≠13) (ne₂ : j≠46) : prior (frame+j)=readings before (frame+j) :=
    (keep.lower _ (by have := keep.primary; omega) (by omega) (by omega)).symm
  have room : ctl+37 ≤ task.cube.header.header := by
    rw [reserve]
    unfold RoutingOutputs.count at complete
    dsimp only [controlsBase,bases,Allocation.stop,Allocation.packed,Allocation.dense]
    omega
  have controlsAt (i : Fin 37) : written (ctl+i.val)=task.controls i.val :=
    (control.retained.lower _ (by have := i.isLt; omega) (by have := control.frameEnd; omega)
      (by have := control.frameEnd; omega)).symm.trans (control.controls i)
  have rest := task.signed_fragment_room ep u opened reported N cell aux siteID edgeID portID F D pp lp
    receiving prof gates words width tail (geom:=site.geometry) (placed:=site.middle) («written»:=written)
    (input:=input) (gap:=gap) (original:=original) (live:=live) (bankBits:=bankBits) (l:=l) (cs:=cs) (q:=q)
    («banks»:=banks) (description:=description) home hdr rep codes fieldFit
    (fun c => (Nat.le_add_right _ _).trans (allocation c)) image (head.symm ▸ place)
    high reserve complete (head.symm ▸ low) (head.symm ▸ rawAt) site.input.records controlsAt decl.1
  dsimp only at rest
  rw [head] at rest
  have ready := control.ready
  change OpenSuffix.Ready _ (readings ep 0) _ _ at ready
  rw [head] at ready
  rw [actual] at header rest
  have clean := rest header
    ((one 92 (by decide) (by decide) (by decide)).trans control.controlWord)
    ((one 72 (by decide) (by decide) (by decide)).trans control.placement.pointer)
    ends native keep ready control.placement seed alloc bankAt
  change ∃ fr : FragmentDirectoryInput ep reported.val.2.2, _
  simpa only [show (ep 0).val=frame from head] using clean

/-- The arbitrary report returned on this candidate's owned memory yields its
actual compact delivery count, sparse offsets and cell directory. The only
run after the owned return used here is the control opener and report reader. -/
theorem CandidateSite.fragmentRoom (u : Fin (R+1))
    (opened : Returns Evaluator.SignedPrep.controls ep em bank before)
    (reported : Returns prepareCellReports ep em opened.val.2.1 opened.val.2.2)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {banks : CellBanks.Layout}
    {description : ℕ} (hdr : Fin D.entries → BottomReports.BundleHeader)
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fieldFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (allocation : ∀ c, suppliedSize N cell c+gap ≤ task.cube.cellStride)
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings site.geometry))
    (place : (privateLayout frame origin task.cube.cables task.cube.cells D.entries D.description gap).Image
      (readings site.geometry) D.entries (readings site.middle))
    (geomHeader : Header frame origin task.cube.cables task.cube.cells D.entries (readings site.geometry))
    {readerIn readerGuess readerGates : ℕ} (high : task.endAddress w readerIn readerGuess readerGates < 2^w)
    (reserve : task.cube.header.header=Allocation.stop first prof gates words width w)
    (complete : task.cube.cables*3+(RoutingOutputs.count task.cube.cables task.cube.cells D.entries (D.teams*D.sites)+
      ((task.cube.cells+(D.entries+task.cube.cells))+(37+tail))) ≤ words)
    {input : ℕ → ℕ} {home : Fin D.entries → Fin task.cube.cells} (native : NativeEntry task.cube frame ctl decl.1 R input prior written)
    (control : FrozenControlEntry task (task.openInputs u.val frame (tables).ends ctl (tables).livePairs
      (D.teams*D.sites) D.entries bankBits home hdr) frame (ep 0).val ctl (tables).ends w
      (fun c => suppliedSize N cell c) written (readings before))
    (seed : PreparedReportInput ep opened.val.2.2 cs q description)
    (alloc : ReportAllocation task.before task.after banks l cs q) (bankAt : banks.bankStart=task.cube.cellBank) :
    ∃ fr : FragmentDirectoryInput ep reported.val.2.2, fr.layout.count=(D.directory pp lp).length ∧
      task.fragments.cells=fr.layout.cells ∧ fr.layout.host.count=task.cube.cables ∧
      FragmentRows.SparseGeometry task fr.layout (tables).ends ctl := by
  obtain ⟨fr,_,count,_,cells,cables,_,_,geo⟩ := site.issuedFragmentRoom task aux siteID edgeID portID F u opened
    reported hdr rep codes fieldFit allocation image place geomHeader high reserve complete native control seed alloc bankAt
  exact ⟨fr,count,cells,cables,geo⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedCandidateFragment
section
/-! # The staged frozen source of a candidate fragment directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open CellMacro.Generator
open scoped Classical

set_option maxRecDepth 6100
set_option maxHeartbeats 1200000

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}

variable {N t cell recv size raw site origin state siteID edgeID portID F original live host hdr body factors bank slot}

/-- On one candidate, its staged publication and capacity give the physical
fragment directory produced by every returned control and report. The actual
issued gate table fixes all four geometric inputs. -/
theorem CandidateReportPublication.issuedFrameOnReturn
    (K : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    (C : CandidateReportCapacity N t cell recv size raw site origin state siteID edgeID portID F
      host hdr body factors bank slot (x:=x) (gap:=gap))
    {q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      (b:=t.cube.b) (s:=t.cube.s) owns}
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) (b:=b) q)
    (u : Fin (R+1))
    (first : (site u).fresh=receiving+7*d.candidates)
    (located : origin u=GeometryAdvice.Allocation.dest (site u).fresh (site u).profile.length
      (site u).gates (site u).outputs (site u).width)
    (sized : TerminalCells.signedGridOutputCount t.cube.cables t.cube.cells d.entries (d.teams*d.sites) 37 0 ≤ (site u).outputs)
    (geomHeader : Header (base(u)) (origin u) t.cube.cables t.cube.cells d.entries (readings (site u).geometry))
    (advance : Returns controls (ep u) (em u) (er u) (out u))
    (report : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {L : ReportLayout} {cells : List (ReportCell L)} {cursor : ReportCursor} {banks : CellBanks.Layout} {description : ℕ}
    (seed : PreparedReportInput (ep u) advance.val.2.2 cells cursor description)
    (alloc : ReportAllocation t.before t.after banks L cells cursor) (baseBank : banks.bankStart=t.cube.cellBank) :
    ScheduleClock.IssuedReportFrame t (ep u) report.val.2.2 (tables(u)).ends (ctl(u)) (d.directory pp lp).length := by
  have input := (site u).input
  rw [K.literal u] at input
  have entry := (site u).receipt.native_entry t (site u).placement (f u) (K.old u) (origin u) t.cube.cables t.cube.cells
    K.pin K.subtotal (site u).fresh (site u).gates (site u).outputs (site u).width (site u).off (site u).ell
    (site u).control (site u).profile (site u).claims (site u).pad raw (site u).actual input
  have saved := opening.2 u
  have placed := K.place u
  have image := K.image u
  rw [(site u).origin] at geomHeader placed saved entry
  rw [K.address u] at entry
  rw [first] at located
  have reserve : t.cube.header.header=GeometryAdvice.Allocation.stop (receiving+7*d.candidates)
      (site u).profile.length (site u).gates (site u).outputs (site u).width w := by
    rw [←first]
    exact congrArg (fun h => h.header) (site u).input.geometry
  rw [located] at image placed saved entry geomHeader ⊢
  exact (site u).issuedFragmentRoom t (fun v => Site.size (state v)) siteID edgeID portID F u advance report
    (tail:=0) hdr (C.net u) C.codes C.widths C.allocation image placed geomHeader C.endFit reserve sized
    entry saved seed alloc baseBank

/-- The compacted roster and the physical cell and cable dimensions of the
candidate's returned sparse frame. -/
theorem CandidateReportPublication.fragmentOnReturn
    (K : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    (C : CandidateReportCapacity N t cell recv size raw site origin state siteID edgeID portID F
      host hdr body factors bank slot (x:=x) (gap:=gap))
    {q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      (b:=t.cube.b) (s:=t.cube.s) owns}
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) (b:=b) q)
    (u : Fin (R+1))
    (first : (site u).fresh=receiving+7*d.candidates)
    (located : origin u=GeometryAdvice.Allocation.dest (site u).fresh (site u).profile.length
      (site u).gates (site u).outputs (site u).width)
    (sized : TerminalCells.signedGridOutputCount t.cube.cables t.cube.cells d.entries (d.teams*d.sites) 37 0 ≤ (site u).outputs)
    (geomHeader : Header (base(u)) (origin u) t.cube.cables t.cube.cells d.entries (readings (site u).geometry))
    (advance : Returns controls (ep u) (em u) (er u) (out u))
    (report : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {L : ReportLayout} {cells : List (ReportCell L)} {cursor : ReportCursor} {banks : CellBanks.Layout} {description : ℕ}
    (seed : PreparedReportInput (ep u) advance.val.2.2 cells cursor description)
    (alloc : ReportAllocation t.before t.after banks L cells cursor) (baseBank : banks.bankStart=t.cube.cellBank) :
    ∃ fr : ScheduleClock.FragmentDirectoryInput (ep u) report.val.2.2, fr.layout.count=(d.directory pp lp).length ∧
      t.fragments.cells=fr.layout.cells ∧ fr.layout.host.count=t.cube.cables ∧
      FragmentRows.SparseGeometry t fr.layout (tables(u)).ends (ctl(u)) := by
  obtain ⟨fr,_,count,_,cells,cables,_,_,geo⟩ :=
    K.issuedFrameOnReturn C opening u first located sized geomHeader advance report seed alloc baseBank
  exact ⟨fr,count,cells,cables,geo⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidatePublishedOwners
section
/-! # The owner words on a single opened candidate publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open CellMacro.Generator
open scoped Classical

set_option maxRecDepth 6100
set_option maxHeartbeats 1200000

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}

variable {N t cell recv size raw site origin state siteID edgeID portID F original live host hdr body factors bank slot}

/-- The actual native owner of the chosen route is the owner retained by a returned report
and its subsequent stable sparse emission. -/
theorem CandidateReportPublication.proposedOwnersOnReturn
    (K : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    {q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      (b:=t.cube.b) (s:=t.cube.s) owns}
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) (b:=b) q)
    (ownerAt : ∀ c : Fin t.cube.cells, routedOwnerWord t.cube owns label q c.val=(owner c.val).val)
    (u : Fin (R+1)) (advance : Returns controls (ep u) (em u) (er u) (out u))
    (report : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {L : ReportLayout} {cs : List (ReportCell L)} {cursor : ReportCursor} {banks : CellBanks.Layout}
    {description : ℕ} (seed : PreparedReportInput (ep u) advance.val.2.2 cs cursor description)
    (alloc : ReportAllocation t.before t.after banks L cs cursor) (bankAt : banks.bankStart=t.cube.cellBank)
    {fit : (FragmentRows.Layout.fromFrame (ep u 0).val (readings report.val.2.2)).Fits w (readings report.val.2.2)}
    {cc : t.fragments.cells=(FragmentRows.Layout.fromFrame (ep u 0).val (readings report.val.2.2)).cells}
    (emission : FragmentRows.SparseEmission t (FragmentRows.Layout.fromFrame (ep u 0).val
      (readings report.val.2.2)) report.val.2.2 fit cc) :
    ∀ c : Fin t.cube.cells,
      (t.controlRows u.val (ep u 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)).owner
        (readings emission.output) c.val=(owns q.1 (label c (chosen t.cube.b t.cube.s q.1))).val := by
  have input := (site u).input
  rw [K.literal u] at input
  have native := (site u).receipt.native_entry t (site u).placement (f u) (K.old u) (origin u) t.cube.cables t.cube.cells
    K.pin K.subtotal (site u).fresh (site u).gates (site u).outputs (site u).width (site u).off (site u).ell
    (site u).control (site u).profile (site u).claims (site u).pad raw (site u).actual input
  have selected := fun c => (congrArg Fin.val ((site u).receipt.owners c)).trans (ownerAt c).symm
  have actual := (ReportsThrough.mk advance report).frozenNativeOwners t host hdr native
    (routedOwnerWord t.cube owns label q) selected (opening.2 u) (K.space u) seed alloc bankAt emission
  exact fun c => (actual.2 c).trans (routedOwnerWord_at t.cube owns label q c)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateNamedEmissionOwners
section
/-! # Receiving owners at the group labels of the original packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open CellMacro.Generator
open scoped Classical

set_option maxRecDepth 6100
set_option maxHeartbeats 1200000

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}

variable {N t cell recv size raw site origin state siteID edgeID portID F original live host hdr body factors bank slot}

/-- Read an original packet's group label at the native chosen coordinate. The
greedy owner table is the one used by this report's physical return. -/
theorem CandidateReportPublication.proposedOwnersAtLabels
    (K : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    {q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      (b:=t.cube.b) (s:=t.cube.s) owns}
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) (b:=b) q)
    (ownerAt : ∀ c : Fin t.cube.cells, routedOwnerWord t.cube owns label q c.val=(owner c.val).val)
    {named : Fin t.cube.cells → Label (t.cube.n+1) t.cube.header.d}
    (names : named=label)
    (u : Fin (R+1)) (advance : Returns controls (ep u) (em u) (er u) (out u))
    (report : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {L : ReportLayout} {cs : List (ReportCell L)} {cursor : ReportCursor} {banks : CellBanks.Layout}
    {description : ℕ} (seed : PreparedReportInput (ep u) advance.val.2.2 cs cursor description)
    (alloc : ReportAllocation t.before t.after banks L cs cursor) (bankAt : banks.bankStart=t.cube.cellBank)
    {fit : (FragmentRows.Layout.fromFrame (ep u 0).val (readings report.val.2.2)).Fits w (readings report.val.2.2)}
    {cc : t.fragments.cells=(FragmentRows.Layout.fromFrame (ep u 0).val (readings report.val.2.2)).cells}
    (emission : FragmentRows.SparseEmission t (FragmentRows.Layout.fromFrame (ep u 0).val
      (readings report.val.2.2)) report.val.2.2 fit cc) :
    ∀ c : Fin t.cube.cells,
      (t.controlRows u.val (ep u 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)).owner
        (readings emission.output) c.val=(owns q.1 (named c (chosen t.cube.b t.cube.s q.1))).val := by
  subst named
  exact K.proposedOwnersOnReturn opening ownerAt u advance report seed alloc bankAt emission

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedCandidateReportGeometry
section
/-! # Original wire and cell records at a candidate's returned report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open CellMacro.Generator Diagonal.ExternalSew.Fragments
open scoped Classical

set_option maxRecDepth 6100
set_option maxHeartbeats 1200000

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}

variable {N t cell recv size raw site origin state siteID edgeID portID F original live host hdr body factors bank slot}

/-- The physical signed report preserves the original cable rows and every
cell's supply count and receiving-bank pointer, including on a rejected proposal. -/
theorem CandidateReportPublication.reportGeometry
    (K : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    (C : CandidateReportCapacity N t cell recv size raw site origin state siteID edgeID portID F
      host hdr body factors bank slot (x:=x) (gap:=gap))
    {q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      (b:=t.cube.b) (s:=t.cube.s) owns}
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) (b:=b) q)
    (u : Fin (R+1))
    (located : origin u=GeometryAdvice.Allocation.dest (site u).fresh (site u).profile.length
      (site u).gates (site u).outputs (site u).width)
    (sized : TerminalCells.signedGridOutputCount t.cube.cables t.cube.cells d.entries (d.teams*d.sites) 37 0 ≤ (site u).outputs)
    (geomHeader : Header (base(u)) (origin u) t.cube.cables t.cube.cells d.entries (readings (site u).geometry))
    (advance : Returns controls (ep u) (em u) (er u) (out u))
    (report : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {L : ReportLayout} {cells : List (ReportCell L)} {cursor : ReportCursor} {banks : CellBanks.Layout} {description : ℕ}
    (seed : PreparedReportInput (ep u) advance.val.2.2 cells cursor description)
    (alloc : ReportAllocation t.before t.after banks L cells cursor) (baseBank : banks.bankStart=t.cube.cellBank) :
    let ram := readings report.val.2.2
    let fields := FragmentRows.Layout.fromFrame (ep u 0).val ram
    SignedTaskArena.ReportWords t (ep u 0).val (readings (site u).published.val.2.2)
      (readings (site u).receipt.history.dataInput) ram true ∧
      CableRows N cell edgeID portID fields.host ram ∧
      (∀ c : Fin t.cube.cells, ram (fields.supplied+c.val)=suppliedSize N cell c) ∧
      ∀ c : Fin t.cube.cells, ram (fields.host.cells+2*c.val+1)=t.cube.cellBank+c.val*t.cube.cellStride := by
  let v := site u
  have pinned := v.input
  rw [K.literal u] at pinned
  have native := v.receipt.native_entry t v.placement (f u) (K.old u) (origin u) t.cube.cables t.cube.cells
    K.pin K.subtotal v.fresh v.gates v.outputs v.width v.off v.ell v.control v.profile v.claims v.pad raw v.actual pinned
  have ctl := opening.2 u
  let init := readings v.published.val.2.2
  let written := readings v.receipt.history.dataInput
  have keep : CubeAllocation.HostRetention t.cube (base(u)) init written (readings (out u)) :=
    ⟨ctl.retained.primary,fun j hj h₀ h₁ => (ctl.retained.lower j hj h₀ h₁).trans (native.low j hj),ctl.retained.tables⟩
  have actual : readings (Packing.Directory.ISA.publish v.middle (base(u)) receiving (d.directory pp lp))=init := by
    dsimp only [init]
    rw [v.actual]
  have retained := t.signed_report_words (team:=u.val) (offsets:=(tables(u)).ends) (ctl:=ctl(u))
    (live:=(tables(u)).livePairs) (ports:=d.teams*d.sites) (b:=b) host hdr advance report seed
    (ctl.frame.symm ▸ keep) (by simpa only [ctl.frame] using ctl.ready)
    (by simpa only [ctl.frame] using ctl.placement) alloc baseBank
  have keepOriginal : SignedTaskArena.ReportWords t (base(u))
      (readings (Packing.Directory.ISA.publish v.middle (base(u)) receiving (d.directory pp lp))) written
      (readings report.val.2.2) true := by
    rw [actual,←ctl.frame]
    exact retained
  have visible := published_routing_header pp lp (K.place u) geomHeader (K.low u) (K.reserve u)
  have hostPtr := (keep.open_frame 72 (by decide)).symm.trans ctl.placement.pointer
  have stop : origin u+5*t.cube.cables+t.cube.cells≤t.cube.header.header := by
    have cap := congrArg (fun h => h.header) v.input.geometry
    change t.cube.header.header=GeometryAdvice.Allocation.stop v.fresh v.profile.length v.gates v.outputs v.width w at cap
    rw [cap,located]
    dsimp only [v,GeometryAdvice.Allocation.stop,GeometryAdvice.Allocation.packed,GeometryAdvice.Allocation.dense]
    dsimp only [TerminalCells.signedGridOutputCount,Packing.RoutingOutputs.count] at sized
    omega
  obtain ⟨scheduled,_,assignment⟩ := native.image
  have received := keepOriginal.returnedGeometry t N cell (fun v => Site.size (state v)) siteID edgeID portID F d pp lp
    (C.net u) C.codes C.widths (K.image u) (K.place u) (K.low u) (K.reserve u) stop visible
    (by rw [actual]; exact hostPtr) assignment
  refine ⟨retained,?_⟩
  rw [ctl.frame]
  exact received

/-- The same returned memory supplies both the fragment opened by the
native processor and the surviving wire, supply, and bank tables. -/
theorem CandidateReportPublication.reportFrameGeometry
    (K : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    (C : CandidateReportCapacity N t cell recv size raw site origin state siteID edgeID portID F
      host hdr body factors bank slot (x:=x) (gap:=gap))
    {q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      (b:=t.cube.b) (s:=t.cube.s) owns}
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) (b:=b) q)
    (u : Fin (R+1))
    (first : (site u).fresh=receiving+7*d.candidates)
    (located : origin u=GeometryAdvice.Allocation.dest (site u).fresh (site u).profile.length
      (site u).gates (site u).outputs (site u).width)
    (sized : TerminalCells.signedGridOutputCount t.cube.cables t.cube.cells d.entries (d.teams*d.sites) 37 0 ≤ (site u).outputs)
    (geomHeader : Header (base(u)) (origin u) t.cube.cables t.cube.cells d.entries (readings (site u).geometry))
    (advance : Returns controls (ep u) (em u) (er u) (out u))
    (report : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {L : ReportLayout} {cells : List (ReportCell L)} {cursor : ReportCursor} {banks : CellBanks.Layout} {description : ℕ}
    (seed : PreparedReportInput (ep u) advance.val.2.2 cells cursor description)
    (alloc : ReportAllocation t.before t.after banks L cells cursor) (baseBank : banks.bankStart=t.cube.cellBank) :
    let ram := readings report.val.2.2
    let fields := FragmentRows.Layout.fromFrame (ep u 0).val ram
    ScheduleClock.IssuedReportFrame t (ep u) report.val.2.2 (tables(u)).ends (ctl(u)) (d.directory pp lp).length ∧
    SignedTaskArena.ReportWords t (ep u 0).val (readings (site u).published.val.2.2)
      (readings (site u).receipt.history.dataInput) ram true ∧
      CableRows N cell edgeID portID fields.host ram ∧
      (∀ c : Fin t.cube.cells, ram (fields.supplied+c.val)=suppliedSize N cell c) ∧
      ∀ c : Fin t.cube.cells, ram (fields.host.cells+2*c.val+1)=t.cube.cellBank+c.val*t.cube.cellStride :=
  ⟨K.issuedFrameOnReturn C opening u first located sized geomHeader advance report seed alloc baseBank,
    K.reportGeometry C opening u located sized geomHeader advance report seed alloc baseBank⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedOwnerSourceWords
section
/-! # The source owner measured at the selected group of a returned cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open CellMacro.Generator
open scoped Classical

set_option maxRecDepth 6100
set_option maxHeartbeats 1200000

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}

variable {N t cell recv size raw site origin state siteID edgeID portID F original live host hdr body factors bank slot}

/-- The observed owner word of each native sparse-emission row is the numerical owner
of its selected group in the original published source. -/
theorem CandidateReportPublication.proposedOwnersAtSource
    (K : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    {q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      (b:=t.cube.b) (s:=t.cube.s) owns}
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) (b:=b) q)
    (ownerAt : ∀ c : Fin t.cube.cells, routedOwnerWord t.cube owns label q c.val=(owner c.val).val)
    {named : Fin t.cube.cells → Label (t.cube.n+1) t.cube.header.d}
    (names : named=label)
    {sourceOwner : (Packet t.cube.n t.cube.header.d t.cube.header.blocks →
        Selector t.cube.n t.cube.K t.cube.h) → Fin t.cube.header.d → Fin (R+1)}
    (allocated : greedyOwner (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      R t.cube.b t.cube.s label recv size=sourceOwner)
    (u : Fin (R+1)) (advance : Returns controls (ep u) (em u) (er u) (out u))
    (report : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {L : ReportLayout} {cs : List (ReportCell L)} {cursor : ReportCursor} {banks : CellBanks.Layout}
    {description : ℕ} (seed : PreparedReportInput (ep u) advance.val.2.2 cs cursor description)
    (alloc : ReportAllocation t.before t.after banks L cs cursor) (bankAt : banks.bankStart=t.cube.cellBank)
    {fit : (FragmentRows.Layout.fromFrame (ep u 0).val (readings report.val.2.2)).Fits w (readings report.val.2.2)}
    {cc : t.fragments.cells=(FragmentRows.Layout.fromFrame (ep u 0).val (readings report.val.2.2)).cells}
    (emission : FragmentRows.SparseEmission t (FragmentRows.Layout.fromFrame (ep u 0).val
      (readings report.val.2.2)) report.val.2.2 fit cc) :
    ∀ c : Fin t.cube.cells,
      (t.controlRows u.val (ep u 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)).owner
        (readings emission.output) c.val=(sourceOwner q.1 (named c (chosen t.cube.b t.cube.s q.1))).val := by
  subst sourceOwner
  exact K.proposedOwnersAtLabels opening ownerAt names u advance report seed alloc bankAt emission

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalReportFrameTerm
section
/-! # Reading the original report frame from its publication, capacity and opening -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Lean Meta Elab Term

/-- Fill the physical machine indices from the three native records themselves, stopping
at the team binder of the frame theorem. -/
private meta def originalFrameApplication (published capacity opened : Expr) : MetaM Expr := do
  let head ← mkConstWithFreshMVarLevels ``CandidateReportPublication.reportFrameGeometry
  forallTelescope (← inferType head) fun args _ => do
    let mut values : Std.HashMap FVarId Expr := {}
    for (name, actual) in [(`K, published), (`C, capacity), (`opening, opened)] do
      let some operand ← args.findM? fun v => return (← v.fvarId!.getDecl).userName == name |
        throwError "missing native operand {name}"
      let formalType ← inferType operand
      let some c := formalType.getAppFn.constName? | throwError "expected a native record"
      let some actualType ← whnfUntil (← inferType actual) c | throwError "operand {name} is not a {c}"
      unless ← isDefEq formalType.getAppFn actualType.getAppFn do throwError "native record universe mismatch"
      values := values.insert operand.fvarId! actual
      for formal in formalType.getAppArgs, native in actualType.getAppArgs do
        if formal.isFVar then values := values.insert formal.fvarId! native
    let mut terms := #[]
    for x in args do
      let name := (← x.fvarId!.getDecl).userName
      if name == `u then return mkAppN head terms
      let some value := values[x.fvarId!]? | throwError "native records did not specify {name}"
      terms := terms.push value
    throwError "missing original team binder"

/-- The native publication, capacity and opening keep every site and team argument of the report theorem. -/
elab (name := originalRoomFrame) "originalRoomFrame% " p:term:max c:term:max o:term:max : term => do
  originalFrameApplication (← elabTerm p none) (← elabTerm c none) (← elabTerm o none)

/-- Extract the witness to an existentially supplied native report record, with its
return coordinates taken directly from the installed frame. -/
syntax "originalReportEvidence% " term:max " at " "[" term,* "]" : term
elab_rules : term
  | `(originalReportEvidence% $family at [$[$coords],*]) => do
    let result := mkAppN (← elabTerm family none) (← coords.mapM fun coord => elabTerm coord none)
    let some info ← whnfUntil (← inferType result) ``Nonempty |
      throwError "expected a returned native report witness"
    let .const _ levels := info.getAppFn | throwError "expected Nonempty"
    return mkApp2 (mkConst ``Classical.choice levels) info.getAppArgs.back! result

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateOwnedScalars
section
/-! # Native frame scalars at a returned candidate's owned output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "bodyAt(" u ")" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (bank u j)
local notation3 (prettyPrint := false) "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "key" => fun v : N.Site => (cell v).val
local notation3 (prettyPrint := false) "aux" => fun v : N.Site => Site.size (state v)
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "source" => routedSourceReports t.cube N cell owns slot label (fun u => report(u))
  host frozen (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)
local notation3 (prettyPrint := false) "prog(" u ")" => t.openInputs (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs
  (d.teams*d.sites) d.entries b host hdr
local notation3 (prettyPrint := false) "rows(" u ")" => t.controlRows (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
local notation3 (prettyPrint := false) "ret(" u ")" => OpenSuffix.hostImage (base(u)) (readings (out u))
local notation3 (prettyPrint := false) "cs(" u ")" => directoryCells (t.bundleLayout (base(u)) (ctl(u)) d.entries)
  (rows(u)) (report(u)) host (bodyAt(u)) (grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries) host (bodyAt(u)) (ret(u))) (counts u)
local notation3 (prettyPrint := false) "roster(" u "," c ")" => (Packing.BundleDirectory.sourceRows host (c).val).map (bodyAt(u))

set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

/-- The owned output's three fragment lengths come from the candidate's
published directory and the actual retained writer. This holds before a
report tape or any private cell report has been accepted. -/
theorem ReturnedCandidateReports.ownedFrameCounts {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q) (u : Fin (R+1)) (cap : d.candidates ≤ t.cube.maxRows) :
    let m := readings (out u)
    m (base(u)+7)=t.cube.cables ∧ m (base(u)+9)≤t.cube.maxRows ∧ m (base(u)+11)=t.cube.cells := by
  intro m
  have loaded := (site u).input
  rw [actual.literal u] at loaded
  have native := (site u).receipt.native_entry t (site u).placement (f u) (actual.old u) (origin u)
    t.cube.cables t.cube.cells actual.pin actual.subtotal (site u).fresh (site u).gates (site u).outputs
    (site u).width (site u).off (site u).ell (site u).control (site u).profile (site u).claims
    (site u).pad raw (site u).actual loaded
  have kept := (actual.opened.2 u).retained
  have low := kept.primary
  have read (i : ℕ) (hi : i<112) (a : i≠13) (b : i≠46) :
      m (base(u)+i) = readings (site u).published.val.2.2 (base(u)+i) :=
    (kept.lower _ (by omega) (by omega) (by omega)).trans (native.low _ (by omega))
  have dims := (site u).dimensions
  have relocate (i : ℕ) := congrArg (fun base => readings (site u).published.val.2.2 (base+i)) (site u).origin
  exact ⟨(read 7 (by decide) (by decide) (by decide)).trans ((relocate 7).trans dims.2.1),
    (read 9 (by decide) (by decide) (by decide)).le.trans
      ((relocate 9).le.trans (dims.2.2.1.le.trans ((d.directory_length_le pp lp).trans cap))),
    (read 11 (by decide) (by decide) (by decide)).trans ((relocate 11).trans dims.1)⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateAtReturnedSource
section
/-! # The actual returned report certificate of the chosen source prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction
open Diagonal.ExternalSew.Fragments

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open _root_.OAI.Computability.BorderVNP.Cube Physical Tally MeanChoice GroupWeights LocalRow SignedPrep DiagonalTallyPacketEmit
open Crossing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open Packing.BottomReports DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory

variable {D w R X r teams pinsCount link inner n : ℕ} {Edge : Type} {G : Wiring R r teams pinsCount link inner n Edge}
    {L : WireLayout (R+1) r link} {header : List Bool} {pin : Fin pinsCount → Bool} (fixed : Block (R+1))
    (t : SignedTaskArena.Layout) {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin t.cube.cells) (recv : A → Fin t.cube.cells) (size : A → ℕ)
    {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout}
    {fields : HeaderExterior L header → (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {bf : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {representative : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap) (positive : 0<t.cube.header.d)
    (site : ∀ z u, CandidateSite (X:=X) t.cube d pp lp raw representative
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      group initialBase receiving (pins u) (fields z u) (bf u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides key sizes N cell recv size)
    (F : PreparationFrame G L t.cube
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      header pin pub mac reg mem)
    (template : Frame) (origin : Fin (R+1) → ℕ)
    {cb lb widthO outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Packing.Inherited.Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (geom : Fields ns t.cube.cables np t.cube.cells cb lb widthO σ)
    (input : HeaderExterior L header → Fin (R+1) → σ → Bool)
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) {b gap : ℕ}
    (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))

local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d positive
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
local notation3 (prettyPrint := false) "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "report(" x "," u ")" => reportLayout t.before t.after x (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "source" => routedSourceReports t.cube N cell owns slot label
  (fun u => report(initialBase,u)) host frozen (fun c => suppliedSize N (fun v => (cell v).val) c)
  (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))

variable (builders : F.Builders fixed t.id (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size)) (agree : F.SourceAgreement fixed (routedSourceReports t.cube N cell (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size) slot (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout t.before t.after initialBase (controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop) host (fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))) builders)
  (q : {v : Declared t.cube (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size) (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)) (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))) // (routedSourceReports t.cube N cell (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size) slot (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout t.before t.after initialBase (controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop) host (fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))).pins v.val}) (reports : (routedSourceReports t.cube N cell (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size) slot (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout t.before t.after initialBase (controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop) host (fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))).actual q.val.val)
  (publication : F.LookupPublication t)
local notation3 (prettyPrint := false) "slots" =>
  (publication.directory.directory publication.privatePlacement publication.livePlacement).length+t.cube.header.d.choose 2
local notation3 (prettyPrint := false) "operands" => declaredWords t.cube owns decl q.val
local notation3 (prettyPrint := false) "replayZ" => F.replay fixed operands
local notation3 (prettyPrint := false) "full" => (F.sourceEquiv fixed source builders agree).symm ⟨q,reports⟩
local notation3 (prettyPrint := false) "vis" => fun u => (visitsEquiv t.id (pub full.1 u) (mac full.1 u)
  (reg full.1 u) (mem full.1 u)).symm (full.2 u)
local notation3 (prettyPrint := false) "scan" => visitedOwnedScans (ar:=t.cube) vis

set_option maxHeartbeats 2200000
set_option maxRecDepth 8500
set_option autoImplicit false

/-- The candidate selected by the admitted frame on the replay's actual
owned row run is available on the exact control state of this source inverse.
It carries the actual writer, typed source roster and per-team sparse program
used by the same machine before any report check. -/
theorem PreparationFrame.sourceEquiv_returnedCandidate
    (reached : F.CandidateReportsOnReplay (b:=b) (gap:=gap) (outputs:=outputs) fixed t N cell recv size raw positive site template
      (publication.directory.directory publication.privatePlacement publication.livePlacement).length origin
      state siteID edgeID portID geom input original live host hdr body factors slot)
    (common : ∀ u,readings (pub replayZ.1 u) 0=publication.frame)
    (room : t.after.packed ≤ 2^w) (values : CubeConstants.valueBound t.id<2^w)
    (space : t.cube.ReplayRoom w publication.frame)
    (scanner : ∀ u : Fin (R+1),t.cube.ScannerWords (readings (pub replayZ.1 u) 0) u.val (decl).1.val
      (fun j => (F.group j).val) (readings (pub replayZ.1 u)) (F.source replayZ.1 u) (decl).2)
    (constant : ∀ u,CubeConstants.Fields
      (CubeConstants.inArena template t.cube.stop t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s)
      (readings (pub replayZ.1 u) 0) (CubeConstants.idBase t.cube.stop t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s)
      (F.source replayZ.1 u))
    (scheduled : F.group=owns q.val.val.1) :
    ∃ bank : Fin (R+1) → Fin d.entries → ℕ → Bool,
      ∃ digits : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool,
        Nonempty (ReturnedCandidateReports N t cell recv size raw (site full.1) origin state siteID edgeID portID geom
          original live host hdr body factors bank (b:=b) (gap:=gap) slot (ep:=(scan).pub) (em:=(scan).macros)
          (er:=(scan).finalRegs) (out:=(scan).output) digits (outputs:=outputs) (x:=input full.1) q.val.val) := by
  let record (anchor : HeaderExterior L header) (route : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns)
      (run : TeamRows.Returns (Fin (R+1)) t.cube w) :=
    ∃ bank : Fin (R+1) → Fin d.entries → ℕ → Bool,
      ∃ digits : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool,
        Nonempty (ReturnedCandidateReports N t cell recv size raw (site anchor) origin state siteID edgeID portID geom
          original live host hdr body factors bank (b:=b) (gap:=gap) slot (ep:=run.pub) (em:=run.macros)
          (er:=run.finalRegs) (out:=run.output) digits (outputs:=outputs) (x:=input anchor) route)
  exact F.sourceEquiv_recovered_candidate t fixed source builders agree q reports publication template record
    reached common room values space scanner constant scheduled

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateOwnedReadback
section
/-! # The owned lookup and copied subtotal from the candidate's actual signed publisher -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace TeamContraction


open PackedHistoryCircuit
open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena FiniteEvaluator
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} (sa : SignedTaskArena.Layout) {decl : LengthDeclaration sa.cube.n sa.cube.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w}
    {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks →
      Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1)}
    (S : SourceReports sa.cube owners) (F : PreparationFrame G L sa.cube decl header pin pub mac reg mem)
    (B : F.Builders fixed sa.id owners) (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared sa.cube owners decl // S.pins v.val}) (reports : S.actual q.val.val)

local notation3 (prettyPrint := false) "full" => (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
local notation3 (prettyPrint := false) "raw" => declaredWords sa.cube owners decl q.val
local notation3 (prettyPrint := false) "z" => F.replay fixed raw
local notation3 (prettyPrint := false) "physical" => (B raw).owned.symm ⟨q.val.val,q.val.property,rfl⟩
local notation3 (prettyPrint := false) "family" => ownedHistory sa.cube (pub z.1) (mac z.1)
  (fun u => ((B raw).constants u).val.2.1) (fun u => ((B raw).constants u).val.2.2) physical
local notation3 (prettyPrint := false) "visited" => fun u =>
  (visitsEquiv sa.id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)

local notation3 (prettyPrint := false) "data" => bankData q.val.val.2 sa.cube.header.packetBase sa.cube.singleBank
local notation3 (prettyPrint := false) "numbering" => Fin.valEmbedding ∘ owners q.val.val.1

variable (publication : F.LookupPublication sa) (template : Frame)
local notation3 (prettyPrint := false) "entries" =>
  (publication.directory.directory publication.privatePlacement publication.livePlacement).length
local notation3 (prettyPrint := false) "slots" => entries+sa.cube.header.d.choose 2
local notation3 (prettyPrint := false) "pack" =>
  CubeConstants.inArena template sa.cube.stop sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s
local notation3 (prettyPrint := false) "ids" =>
  CubeConstants.idBase sa.cube.stop sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s

open PackedHistoryCircuit LocalRow Crossing

include template in
/-- The recovered shared transmission installs the lookup deck and preserves the
subtotal of the chosen candidate on its very same owned return. All private
report guesses use the one public candidate writer and the original signed
packet. -/
theorem PreparationFrame.sourceEquiv_candidateOwnedReadback
    {X : ℕ} {D₀ : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {word : Broadcast sa.cube.n sa.cube.header.d sa.cube.header.cap} {representative : ℕ → Fin (R+1)}
    {group₀ : Fin sa.cube.header.d → Fin (R+1)} {base₀ receiving : ℕ} {pins₀ : Pins.Layout}
    {fields₀ : Pins.ProcessorFields pins₀} {copy : BroadcastFrame} {guess : ℕ → Bool}
    {I : Type*} [Fintype I] {host : I → Fin sa.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {depth : ℕ} {P A : Type*} {bits : P → ℕ} {N : Crossing.Network depth P bits} {cell : N.Site → Fin sa.cube.cells}
    {recv : A → Fin sa.cube.cells} {amount : A → ℕ} (u : Fin (R+1))
    (candidate : CandidateSite (X:=X) sa.cube D₀ pp lp word representative decl group₀ base₀ receiving
      pins₀ fields₀ copy guess (pub z.1 u) (mac z.1 u) (reg z.1 u) (mem z.1 u) host key sizes N cell recv amount)
    (sourceRAM : F.source z.1 u=readings candidate.receipt.history.sharedInput)
    (A₀ : StartupArena) {res side blocks cap hdrWidth : ℕ}
    (packet : PositiveFields res side blocks cap sa.cube.teams sa.dim hdrWidth) (previous : Fin 81 → Word w)
    (origin : ℕ)
    (signed : candidate.old=routingExtension (sa.extension (rawAddress A₀ res side blocks cap) u.val hdrWidth previous)
      D₀ origin sa.cube.cables sa.cube.cells)
    (bitsRead : padded (spelling (candidate.profile++DeclarationBits.spelling word) candidate.claims)
      candidate.pad=packet.bits)
    (head : (pub z.1 u 0).val=A₀.frame) (dest : copy.dst=A₀.broadcastBase)
    (size : A₀.header=PositiveFields.width res side blocks cap sa.cube.teams sa.dim hdrWidth)
    (secondary : A₀.next ≤ sa.cube.header.header) {query guesses gates : ℕ}
    (endFit : sa.endAddress w query guesses gates<2^w) (teamCount : sa.cube.teams=R+1)
    (teamsFit : sa.cube.teams<2^w) (widthFit : hdrWidth≤w) (wordPos : 0<w)
    (common : ∀ v,readings (pub z.1 v) 0=publication.frame)
    (room : sa.after.packed ≤ 2^w) (values : CubeConstants.valueBound sa.id<2^w)
    (replayRoom : sa.cube.ReplayRoom w publication.frame)
    (words : ∀ v : Fin (R+1), SharedCubeWords sa decl F.group v.val (readings (pub z.1 v)) (F.source z.1 v) entries)
    (scheduled : F.group=owners q.val.val.1) (demand : ℕ)
    (capacity : (CubeVisits.teamList (data).axis sa.cube.header.blocks numbering u.val).length ≤ sa.p.report.vertices)
    (digitsFit : Tally.argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s ≤ sa.p.report.cubeWidth) :
    (pub full.1 u 0).val=A₀.frame ∧
      CubePacket.WordPrepared (gadgetLookup sa (pub full.1 u) numbering u.val demand data)
        sa.id (pub full.1 u) (visited u).owned.val.2.2 ∧
      HeaderSeed sa packet (pub full.1 u) (rawAddress A₀ res side blocks cap) u.val (visited u).owned.val.2.2 := by
  obtain ⟨H,f,writer,rows,handoff⟩ := publication.replayedOwnership sa fixed S F B q template common room values
    replayRoom (fun v => (words v).scanner) (fun v => (words v).fields template)
  have receipt := F.replay_observed_owned sa fixed S B q template slots f writer rows handoff scheduled
  have seed := candidate.sharedHeaderSeed sa A₀ packet previous origin u.val signed bitsRead head dest size secondary
    endFit teamsFit (by rw [teamCount]; exact u.isLt) widthFit wordPos
  have copied := writer.returned_header_seed sa A₀ packet (F.frame z.1) handoff receipt u
    candidate.receipt.history.sharedInput head size secondary seed (fun j _ => congrFun sourceRAM j)
  have deck := writer.returned_gadget_lookup sa (F.frame z.1) handoff receipt u demand ((words u).lookup _)
    room capacity digitsFit
  let ok (fam : TeamRows.Returns (Fin (R+1)) sa.cube w) :=
    (fam.pub u 0).val=A₀.frame ∧ CubePacket.WordPrepared (gadgetLookup sa (fam.pub u) numbering u.val demand data)
      sa.id (fam.pub u) (fam.output u) ∧ HeaderSeed sa packet (fam.pub u)
      (rawAddress A₀ res side blocks cap) u.val (fam.output u)
  exact (congrArg ok (F.sourceEquiv_owned_history fixed S B agree q reports)).mpr ⟨head,deck,copied⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedSiteOwnedReadback
section
/-! # Native lookup and header at the calendar's attained signed sites -/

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

open RoutingISA.SignedTaskArena Physical.NativeLedger RoutingISA.Evaluator.SignedPrep
open DiagonalTallyCellReports

variable {res : ℕ} (arena : ProcessorSlots.StartupArena)
    (packet : PositiveFields res task.cube.n task.cube.header.d task.cube.header.cap task.cube.teams task.dim w)
    (previous : Fin 81 → VPVNP.BurstRAM.Word w) (origin fresh gates outputs field off ell ctl : ℕ)
    (fixed : Routing.Block (R+1))
    (source : SourceReports task.cube (greedyOwner R task.cube.b task.cube.s label recv amount))
    (F : PreparationFrame G wire task.cube (Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1)) (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))) header pin (pub ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (mac ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (reg ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (mem ∘ (HeaderExterior.changeLayout skeleton wire same header).symm))
    (B : F.Builders fixed task.id (greedyOwner R task.cube.b task.cube.s label recv amount)) (agree : F.SourceAgreement fixed source B)
    (q : {v : Declared task.cube (greedyOwner R task.cube.b task.cube.s label recv amount) (Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1)) (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))) // source.pins v.val}) (reports : source.actual q.val.val)

local notation3 (prettyPrint := false) "rawBase" => rawAddress arena res task.cube.n task.cube.header.d task.cube.header.cap
local notation3 (prettyPrint := false) "old(" u ")" => routingExtension (task.extension rawBase (Fin.val u) w previous)
  D origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "payload" => declaredWords ar own decl q.val
local notation3 (prettyPrint := false) "replayed" => F.replay fixed payload
local notation3 (prettyPrint := false) "full" => (F.sourceEquiv fixed source B agree).symm ⟨q,reports⟩
local notation3 (prettyPrint := false) "visited" u => (visitsEquiv task.id ((pub ∘ back) full.1 u)
  ((mac ∘ back) full.1 u) ((reg ∘ back) full.1 u) ((mem ∘ back) full.1 u)).symm (full.2 u)
local notation3 (prettyPrint := false) "banks" => bankData q.val.val.2 task.cube.header.packetBase task.cube.singleBank
local notation3 (prettyPrint := false) "numbers" => Fin.valEmbedding ∘ own q.val.val.1

/-- On the actually attained signed site, decode the raw copied header and the native
lookup without introducing a separate execution of the geometry interpreter. The
extra observations on the returned trace can include its 37 signed control fields. -/
theorem PreparationFrame.SelectedLookupSites.signedOwnedReadback
    {Trace : HeaderExterior skeleton header → Fin (R+1) → Type}
    (state : ∀ x u, Trace x u → RoutingISA.Bank w × VPVNP.BurstRAM.Memory w)
    (charge : ∀ x u, Trace x u → ℕ × ℕ)
    (tail : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Trace x u → Prop)
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase
      owner word pub mac reg mem host key sizes N cell label recv amount wire same (fun x u site =>
        ∃ trace : Trace x u,
          site.OnReturn old(u) fresh gates outputs field off ell ctl (List.ofFn packet.profile)
              (DiagonalTallyRAM.broadcast w packet.rawCounts) 0 (state x u trace).1 (state x u trace).2
              (charge x u trace).1 (charge x u trace).2 ∧ tail x u site trace))
    (cube : word=packet.cube) (valid : declarationInRange word) (axes : task.cube.header.a=task.cube.n+1)
    (base : frame=arena.frame) (size : arena.header=PositiveFields.width res task.cube.n task.cube.header.d
      task.cube.header.cap task.cube.teams task.dim w)
    (secondary : arena.next ≤ task.cube.header.header) {query guesses reader : ℕ}
    (endFit : task.endAddress w query guesses reader<2^w) (space : task.after.packed≤2^w)
    (teamCount : task.cube.teams=R+1) (teamsFit : task.cube.teams<2^w) (wordPos : 0<w)
    (values : CubeConstants.valueBound task.id<2^w) (room : task.cube.ReplayRoom w frame)
    (u : Fin (R+1)) (destination : dst u=arena.broadcastBase)
    (demand : ℕ)
    (capacity : (CubeVisits.teamList (banks).axis task.cube.header.blocks numbers u.val).length≤task.p.report.vertices)
    (digits : Tally.argumentWidth task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s≤task.p.report.cubeWidth) :
    (((pub ∘ back) full.1 u) 0).val=arena.frame ∧
      CubePacket.WordPrepared (gadgetLookup task ((pub ∘ back) full.1 u) numbers u.val demand banks)
        task.id ((pub ∘ back) full.1 u) (visited u).owned.val.2.2 ∧
      HeaderSeed task packet ((pub ∘ back) full.1 u) rawBase u.val (visited u).owned.val.2.2 := by
  let x := back (replayed).1
  let candidate := chosen.site x u
  obtain ⟨r,attained,_⟩ := chosen.attained x u
  have headerRead : padded (spelling (candidate.profile++DeclarationBits.spelling word) candidate.claims)
      candidate.pad=packet.bits := by
    rw [show candidate.profile=List.ofFn packet.profile from attained.copiedProfile,
      show candidate.claims=DiagonalTallyRAM.broadcast w packet.rawCounts from attained.copiedClaims,
      show candidate.pad=0 from attained.padding,cube]
    exact packet.bits_eq_emitted.symm
  have fields := chosen.sharedCubeWords (fun y j => by
    obtain ⟨r,assigned,_⟩ := chosen.attained y j
    exact ⟨previous,origin,task.cube.cables,task.cube.cells,rawBase,w,assigned.oldWords⟩) valid axes space
  have groups := F.groupMap ar label recv amount chosen.projection.groupNumber q.val
  exact F.sourceEquiv_candidateOwnedReadback task fixed source B agree q reports chosen.publication (task.lookupFrame 0)
    u candidate (chosen.projection.image (replayed).1 u) arena packet previous origin attained.oldWords headerRead
    (candidate.origin.trans base) destination size secondary endFit teamCount teamsFit le_rfl wordPos
    (chosen.commonFrame (replayed).1) space values room (fields (replayed).1) groups demand capacity digits

end TeamContraction

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Fused.W0173
section


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenBundleWordReadback
section
/-! # Reading all original bundle words from the installed signed output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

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

/-- The original-bundle payload and inverse ranks are read solely from
the actual words at the destination. Either sorted bank can be inspected
without any assumption on the execution that produced those words. -/
theorem headerBanks_of_returned_words (ram : ℕ → ℕ) (dest payload : ℕ) (start : payload=dest+o)
    (written : ∀ i, ram (dest+i.val)=emittedWords hist ord fit both x word i) :
    ∀ i : Fin (2^b+2^b), ram (payload+i.val)=value (fun t =>
      (CellPacketGeometry.geometry prepared).eval (src.eval input) (.inl (i,t))) := by
  intro i
  rw [start]
  simpa only [emittedWords,Fin.val_natAdd,Retained.appendWords_second,Frame.subst_eval,BundleSort.headerBanks,
    Frame.select_eval,Retained.branch,Nat.add_assoc] using written (Fin.natAdd o i)

end PackedHistoryCircuit.Retained

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.History.Native CellPacketGeometry.LiveWords
open Packing.CellAddresses Packing.CellAddressPhysical Packing.RoutingOutputs CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ParseBatchSort
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies : ℕ}
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (σ : Type) [Fintype σ] {reserve : ℕ}
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d

local notation "w" => 60*logWidth r n
local notation "sh" => boundaryShape S (d+1) T
local notation "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "epochFmt" => ProgramSchemas.epoch S (d+1) w fmt T
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "J" => (fan S)^T * tiles
local notation "g₁" => inputBlockWidth r n axes d
variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (extend : 60*logWidth r n ≤ packetWidth)
    (dir : Directory.Layout) (number : e.Entry → ℕ) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (ownerFits : k ≤ packetWidth)
local notation3 (prettyPrint := false) "publicDir" => {dir with sites := tiles, entries := J}
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local notation3 (prettyPrint := false) "old₁" => (originalPins sitePos offs : Fin J → Fin (sh).sites)
local notation3 (prettyPrint := false) "schema₁" => (epochFmt).schema.append (Sewn.schema (2*(sh).edges+6*(R+1)*tiles) w)
local notation3 (prettyPrint := false) "final₁" => FinalTies.tieSchema ((sh).edges+4*(R+1)*tiles) ((R+1)*tiles) packetWidth

variable {qbits tagCap control : ℕ} (arena stride gap desc gadgets digits : ℕ) (controls : Fin control → Fin (2^packetWidth))
    (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
    (keyFits : 60*logWidth r n≤qbits) (sitesFit : (boundaryShape S (d+1) T).sites<2^qbits)
    (keysFit : cells+1<2^k) (sw : ∀ j, ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).width j≤packetWidth)
    (pad : (roster (boundaryShape S (d+1) T).sites ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))) (FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth)).length<2^qbits) (dest hdr : ℕ)

local notation3 (prettyPrint := false) "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "tpl₁" => template schema₁ final₁ boxes₁ hs hf priv₁ reports₁

local notation3 (prettyPrint := false) "first" => frozenPacketEmitter (reserve := reserve) S G order position σ actual count
  cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits sitesFit keysFit
  sw pad dest hdr
local notation3 (prettyPrint := false) "o₁" => signedGridOutputCount ((sh).edges+4*(R+1)*tiles) cells J ((R+1)*tiles)
  control (Total (tpl₁).publicDepth (tpl₁).chunkDepth)
local notation3 (prettyPrint := false) "pre" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (sh).edges) vf cf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "raw" => FieldExport.fields pre (fieldSewParams actual axes d) (attachedName offs copies)
local notation3 (prettyPrint := false) "route₀" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFmt
local notation3 (prettyPrint := false) "extent₀" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFmt true
local notation3 (prettyPrint := false) "primary" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₀ extent₀)
local notation3 (prettyPrint := false) "signedSource" => stagedSource raw primary
local notation3 (prettyPrint := false) "signedFields" => Fields.widenWidths (stagedFields raw) extend (Sum.inr false)

variable (bankLayout : CellBanks.Layout) (bundleBits : ℕ)
    (shapes : Fin ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d) → BottomReports.BundleSort.Shape)
local notation3 (prettyPrint := false) "banks" => ({ bankLayout with cells := cells } : CellBanks.Layout)
local notation3 (prettyPrint := false) "valid" => VPVNP.VerifierNetwork.Frame.initial (fun _ : Unit => Sum.inr true)
local notation3 (prettyPrint := false) "headers" => BottomReports.BundleSort.headerBanks banks signedFields bundleBits old₁
  desc gap shapes valid

omit [Fintype Edge] in
/-- At the absolute published directory of the frozen chronological emitter,
the two original-bundle arrays equal the true sorted source at every index.
The assertion only asks for wordwise readback at that emitter's destination. -/
theorem frozen_bundle_words_at {Y : Type} [Fintype Y] {active : ℕ}
    (hist : Frame (σ ⊕ Y) ((epochFmt).Output (Boundary.Pins S (d+1) (boundaryShape S (d+1)) w T) (sh).sites w w ⊕ Unit))
    (ord : Y ≃ Fin active) (fit : active≤reserve) (x : σ → Bool) (word : Fin reserve → Bool)
    (fixed : control=37) (ram : ℕ → ℕ)
    (written : ∀ i, ram (dest+i.val)=emittedWords hist ord fit
      (frozenPacketWithBundles (reserve:=reserve) S G order position σ actual count cellNumber vf cf hg short extend
        dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits sitesFit keysFit sw pad dest hdr
        bankLayout bundleBits shapes) x word i) :
    let dirs := frozenPacketDirectories tpl₁ dest ((sh).edges+4*(R+1)*tiles) J ((R+1)*tiles) bundleBits
    let read := Retained.branch hist ord fit x word
    let source := BottomReports.BundleSort.source cells bundleBits (BottomReports.BundleSort.geometryHeaders
      signedFields old₁ desc (BottomReports.BundleSort.bankConfig banks gap valid) shapes)
    ∀ i : Fin (2^bundleBits+2^bundleBits), ram (dirs.bundlePayload+i.val) =
      value (fun z => (CellPacketGeometry.geometry source).eval ((signedSource).eval read) (.inl (i,z))) := by
  intro dirs read source
  have start : dirs.bundlePayload = dest+o₁ := by
    have h := (frozenPacketDirectories_locations tpl₁ dest ((sh).edges+4*(R+1)*tiles) J ((R+1)*tiles) bundleBits).2.2.2.1
    exact h.trans (congrArg (fun c : ℕ => dest+signedGridOutputCount ((sh).edges+4*(R+1)*tiles) cells J ((R+1)*tiles) c
      (Total (tpl₁).publicDepth (tpl₁).chunkDepth)) fixed.symm)
  exact Retained.headerBanks_of_returned_words hist ord fit x word first signedSource banks signedFields old₁ desc gap
    shapes valid ram dest dirs.bundlePayload start written

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedReportCutDecoder
section
/-! # Recovering the full starting machine and prefix from the supported decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)


private theorem pair_of_start_digits_return {A A' : PinStart gen n w}
    (eqn : A=A') (p : A.Prefix id) (q : A'.Prefix id)
    (digits : List.ofFn p.1=List.ofFn q.1) (ending : p.2.val=q.2.val) :
    (⟨A,p⟩ : Σ M : PinStart gen n w, M.Prefix id) = ⟨A',q⟩ := by
  subst A'
  have hd := List.ofFn_injective digits
  obtain ⟨pd,pr⟩ := p
  obtain ⟨qd,qr⟩ := q
  change pd=qd at hd
  subst qd
  obtain rfl : pr=qr := Subtype.ext ending
  rfl

set_option maxHeartbeats 450000 in
/-- Even for an abstract bare decoder, its recovered exterior, pin digits
and chronological return determine the whole supported positive prefix.
This identifies every intermediate report or argument return on that prefix. -/
theorem PreparedHistoryDecoder.supported_restored_pair
    (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (Route : Hist → Type) (Report : (Fin d → Bool) → (q : Hist) → Route q → Type)
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth U ib hb sb guess id i ⟨code q,c,claim⟩) ≃
          Σ v : Route q,Report i q v)

    (i : Fin d → Bool) (q : Hist) (v : Route q) (c : Fin ((R+1)*dim*tally) → Bool)
    (a : Report i q v) (u : Fin (R+1)) :
    let team := supportedTeam id B limit burst room next
    let found := decoder.supported limit burst room next Route Report routed
    let z := found.val.symm ⟨i,q,v,c,a⟩
    let seen := (routed i q c).symm ⟨v,a⟩
    let hdr := positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
    let ext := hdr.symm ⟨(⟨code q,seen.1,c⟩ : Fields),seen.2.1⟩
    let original : (B ext u).start.Prefix id := ⟨_,seen.2.2 u⟩
    (⟨(team z.1 u).start,z.2 u⟩ : Σ M : PinStart gen n w, M.Prefix id)=⟨(B ext u).start,original⟩ := by
  intro team found z seen hdr ext original
  have h := found.property i q v c a
  have e : (⟨z.1.val,z.1.property.1⟩ : {x // PositiveExterior G args pin w x})=ext := Subtype.ext h.1
  have starts := (supportedTeam_start id B limit burst room next z.1 u).trans (congrArg (fun y => (B y u).start) e)
  exact pair_of_start_digits_return gen id starts (z.2 u) original ((h.2 u).2) ((h.2 u).1)


open RoutingISA.Evaluator.SignedPrep DiagonalTallyCellReports

set_option maxHeartbeats 450000 in
/-- Use the report and argument input observed on this route directly
on the corresponding prefix of the selected supported machine. -/
theorem PreparedHistoryDecoder.supported_reportCut
    (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (Route : Hist → Type) (Report : (Fin d → Bool) → (q : Hist) → Route q → Type)
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth U ib hb sb guess id i ⟨code q,c,claim⟩) ≃
          Σ v : Route q,Report i q v)

    (i : Fin d → Bool) (q : Hist) (v : Route q) (c : Fin ((R+1)*dim*tally) → Bool)
    (a : Report i q v) (u : Fin (R+1)) {l : ReportLayout} {cs : List (ReportCell l)}
    (rows : ReportAssignments cs) (cur : ReportCursor) (desc : ℕ) :
    let team := supportedTeam id B limit burst room next
    let found := decoder.supported limit burst room next Route Report routed
    let z := found.val.symm ⟨i,q,v,c,a⟩
    let seen := (routed i q c).symm ⟨v,a⟩
    let hdr := positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
    let ext := hdr.symm ⟨(⟨code q,seen.1,c⟩ : Fields),seen.2.1⟩
    let original : (B ext u).start.Prefix id := ⟨_,seen.2.2 u⟩
    Nonempty (ReportArgumentCut ((B ext u).start.visited original).reports rows cur desc) →
      Nonempty (ReportArgumentCut ((team z.1 u).start.visited (z.2 u)).reports rows cur desc) := by
  let observation (s : Σ M : PinStart gen n w, M.Prefix id) :=
    Nonempty (ReportArgumentCut (s.1.visited s.2).reports rows cur desc)
  exact (congrArg observation (PreparedHistoryDecoder.supported_restored_pair gen id G pub reg pin L headerWidth code args fixed hw size base fit B
    decoder limit burst room next Route Report routed i q v c a u)).mpr

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRegisteredReportCut
section
/-! # Report inputs on the registered family of physical decoder routes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine SignedPrep Routing JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter DiagonalTallyCellReports

set_option autoImplicit false
set_option maxRecDepth 8500


/-- The fitted report scanner and sparse argument program belonging to one
team of a jointly supported physical prefix. -/
def jointReportCutAt {R n w axes boxes lanes copies symbols : ℕ} {X : Type} {gen : Fragment IO}
    {id : TableEntry axes boxes lanes copies symbols → ℕ}
    (T : X → Fin (R+1) → PositiveTeam id gen n w) (z : JointBeforeCells T) (u : Fin (R+1))
    {l : ReportLayout} {cs : List (ReportCell l)} (rows : ReportAssignments cs) : Prop :=
  ∃ cur desc, Nonempty (ReportArgumentCut ((T z.1 u).start.visited (z.2 u)).reports rows cur desc)

variable {R r t d link inner n w reserve dim width : ℕ} {Edge Hist : Type} (gen : Fragment IO)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (args : Fin (R+1) → UnitAddresses)
    (fixed : Block (R+1)) (positive : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (ar : CubeArena.Layout) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (hdr : L.header=PositiveFields.width reserve ar.n ar.header.d
      (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim width)
    (code : Hist ↪ (Fin reserve → Bool))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)
    (owners : Hist → (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (source : (h : Hist) → SourceReports ar (owners h))

local notation "I" => Fin d → Bool
local notation "Claim" => Fin ((R+1)*dim*width) → Bool
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation3 (prettyPrint := false) "digits" => fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl
local notation3 (prettyPrint := false) "routes" => fun h : Hist =>
  {v : Routed (b:=ar.b) (s:=ar.s) (owners h) // (source h).pins v}
local notation3 (prettyPrint := false) "proposals" => fun (_ : I) (h : Hist) (v : routes h) =>
  (source h).actual v.val

variable (allowed : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → RawBroadcast ar → Prop)
    (template : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → DiagonalTallyPacketEmit.Frame)
    (entries : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → ℕ)
    (frames : ∀ i h c, AdmittedPinnedFrames G args pin L fixed positive size base fit ar hdr (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id
      (owners h) (source h) i (code h) c (allowed i h c) (template i h c) (entries i h c))
    (checked : ∀ i h c v, ParsedPreCall G args pin L fixed positive size base fit hdr (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i
      ⟨code h,v,c⟩ → LocalRow.declarationInRange v ∧ allowed i h c v)
    (honest : ∀ i h c (v : Routed (b:=ar.b) (s:=ar.s) (owners h)), allowed i h c (routeBroadcast ar (owners h) v).val)

set_option maxHeartbeats 300000 in
/-- The route supplied to the decoder at each pin, history and subtotal is
the joint preparation equivalence of the admitted physical frame. -/
noncomputable def admittedReportRoutes (i : I) (h : Hist) (c : Claim) :
    (Σ v : RawBroadcast ar, ParsedPreCall G args pin L fixed positive size base fit hdr U ib hb sb digits id i
      ⟨code h,v,c⟩) ≃ Σ v : routes h, proposals i h v :=
  (frames i h c).preparations G args pin L fixed positive size base fit ar hdr U ib hb sb digits id
    (owners h) (source h) i (code h) c (allowed i h c) (template i h c) (entries i h c) (checked i h c) (honest i h c)

local notation3 (prettyPrint := false) "registered" => admittedReportRoutes gen G pub reg pin L args fixed positive
  size base fit ar id hdr code B owners source allowed template entries frames checked honest

variable (decoder : PreparedHistoryDecoder gen id G pub reg pin L hdr code args fixed positive size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (x : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun y v => (B y v).start) id ext}) (u : Fin (R+1)),
      let node := B ⟨x.val,x.property.1⟩ u
      PositiveContinuation id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)

set_option maxHeartbeats 400000 in
private theorem supportedOnRoute
    (routed : ∀ i h c, (Σ v : RawBroadcast ar,
      ParsedPreCall G args pin L fixed positive size base fit hdr U ib hb sb digits id i ⟨code h,v,c⟩) ≃
      Σ v : routes h, proposals i h v)
    (i : I) (h : Hist) (v : routes h) (c : Claim) (reports : proposals i h v) (u : Fin (R+1)) :
    pinnedReportCutAt G args pin L fixed positive size base fit ar hdr U ib hb sb digits id i (code h) c
        ((routed i h c).symm ⟨v,reports⟩) u (reports u) →
      jointReportCutAt (supportedTeam id B limit burst room next)
        ((decoder.supported limit burst room next routes proposals routed).val.symm ⟨i,h,v,c,reports⟩) u (reports u) := by
  rintro ⟨cur,desc,cut⟩
  exact ⟨cur,desc,PreparedHistoryDecoder.supported_reportCut gen id G pub reg pin L hdr code args fixed positive size base fit B
    decoder limit burst room next routes proposals routed i h v c reports u (reports u) cur desc cut⟩

set_option maxHeartbeats 700000 in
/-- Every unscreened report and subtotal on the registered decoder reaches
the genuine scanner and argument launcher on its supported positive team. -/
theorem PreparedHistoryDecoder.admitted_reportCut (i : I) (h : Hist) (v : routes h) (c : Claim)
    (reports : proposals i h v) (u : Fin (R+1)) :
    jointReportCutAt (supportedTeam id B limit burst room next)
      ((decoder.supported limit burst room next routes proposals registered).val.symm ⟨i,h,v,c,reports⟩) u (reports u) := by
  apply supportedOnRoute gen G pub reg pin L args fixed positive size base fit ar id hdr code B owners source
    decoder limit burst room next registered i h v c reports u
  dsimp only [admittedReportRoutes]
  have cut := (frames i h c).reportCut G args pin L fixed positive size base fit ar hdr U ib hb sb digits id
    (owners h) (source h) i (code h) c (allowed i h c) (template i h c) (entries i h c)
    (checked i h c) (honest i h c) v reports u
  with_reducible exact cut

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedSourceRoster
section
/-! # The real sparse roster from the bare routed tuple on a supported team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CellMacro.Generator CompactMachine ScheduleClock BorderVNP.Cube

/-- Public operand words, fragment publication memory, and built argument
memory on exactly the two recorded sparse preparation visits. -/
noncomputable def argumentRosterCut {n w axes b h K letters : ℕ} {gen : Fragment IO}
    {id : TableEntry axes b h K letters → ℕ} (M : PinStart gen n w) (p : M.Prefix id) :
    (Arg → Word w) × Memory w × Memory w :=
  let visit := M.visited p
  let parts := (argumentVisitsEquiv M.pub (install gen n M.routines) visit.reports.val.2.1 visit.reports.val.2.2).symm
    visit.arguments
  (M.pub,parts.1.val.2.2,parts.2.1.val.2.2)

end RoutingISA.Evaluator.PinStart

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)


open RoutingISA.Evaluator.ScheduleClock DiagonalTallyCellReports _root_.OAI.Computability.BorderVNP.Cube.Physical.NativeLedger

variable (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport
      (fun x u => (B x u).start) id ext}) (u : Fin (R+1)), let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)
    {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
          (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl)
          id i ⟨code q,c,claim⟩) ≃ Σ v : Route q,Report i q v)
    (f : PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report) (u : Fin (R+1))

local notation3 (prettyPrint := false) "T" => supportedTeam id B limit burst room next
local notation3 (prettyPrint := false) "activePrefix" => (decoder.supported limit burst room next Route Report routed).val.symm f
local notation3 (prettyPrint := false) "bare" => routedBareTuple routed f

set_option maxHeartbeats 500000 in
/-- The funded bare input and the supported team have exactly the same
public word bank, fragment rows RAM and sparse-call input RAM. -/
theorem PreparedHistoryDecoder.supported_sparseCut :
    ((T (activePrefix).1 u).start.argumentRosterCut ((activePrefix).2 u)) =
      (B (bare).1 u).start.argumentRosterCut ((bare).2 u) := by
  obtain ⟨i,h,v,c,reports⟩ := f
  let observe (z : Σ M : PinStart gen n w, M.Prefix id) := z.1.argumentRosterCut z.2
  exact congrArg observe (PreparedHistoryDecoder.supported_restored_pair gen id G pub reg pin L headerWidth
    code args fixed hw size base fit B decoder limit burst room next Route Report routed i h v c reports u)

set_option maxHeartbeats 500000 in
/-- Transport the funded launcher's actual source on its post-builder RAM
with the same rows, placement, geometry and supplemental records. The
target is precisely the `production` field of the positive finish. -/
theorem PreparedHistoryDecoder.supported_producedRoster (sa : SignedTaskArena.Layout) (rows : CellControlRows.Layout)
    {Site : Type} (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) :
    let orig := (B (bare).1 u).start.argumentRosterCut ((bare).2 u)
    let st := T (activePrefix).1 u
    let pr := (activePrefix).2 u
    let v := prefixVisits st pr
    let parts := (argumentVisitsEquiv st.pub (install gen n st.routines) v.reports.val.2.1 v.reports.val.2.2).symm v.arguments
    (∃ src : SparseCallInput orig.1 orig.2.2, ProducedRoster sa rows (readings orig.2.1) placed geom extra src) →
      ∃ src : SparseCallInput st.pub parts.2.1.val.2.2,
        ProducedRoster sa rows (readings parts.1.val.2.2) placed geom extra src := by
  let isProduced (s : (Arg → Word w) × Memory w × Memory w) :=
    ∃ src : SparseCallInput s.1 s.2.2, ProducedRoster sa rows (readings s.2.1) placed geom extra src
  exact (congrArg isProduced (PreparedHistoryDecoder.supported_sparseCut gen id G pub reg pin L headerWidth code
    args fixed hw size base fit B decoder limit burst room next routed f u)).mpr

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedFundedRoster
section
/-! # The funded native roster on a restored supported prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)


open RoutingISA.Evaluator.ScheduleClock DiagonalTallyCellReports _root_.OAI.Computability.BorderVNP.Cube.Physical.NativeLedger

variable (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport
      (fun x u => (B x u).start) id ext}) (u : Fin (R+1)), let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id SparseExterior.driver n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)
    {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
          (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl)
          id i ⟨code q,c,claim⟩) ≃ Σ v : Route q,Report i q v)
    (f : PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report) (u : Fin (R+1))

local notation3 (prettyPrint := false) "T" => supportedTeam id B limit burst room next
local notation3 (prettyPrint := false) "activePrefix" => (decoder.supported limit burst room next Route Report routed).val.symm f
local notation3 (prettyPrint := false) "bare" => routedBareTuple routed f

open RoutingISA.FragmentRows CellSparse CellSparse.Packet CellPacket.Supplement SignedTaskArena

local notation3 (prettyPrint := false) "starts" => fun j => (B (bare).1 j).start
local notation3 (prettyPrint := false) "nativeCut" => (B (bare).1 u).start.argumentRosterCut ((bare).2 u)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 6500 in
/-- The original funded fragment and its chosen patch also issue the call
on the supported inverse of this very source, report tape and subtotal. -/
theorem PreparedHistoryDecoder.supported_fundedRoster
    {sa : SignedTaskArena.Layout} {fr : FragmentRows.Layout} {orig : Memory w}
    {fit₀ : fr.Fits w (readings orig)} {cells : sa.fragments.cells=fr.cells}
    (e : SparseEmission sa fr orig fit₀ cells) {team frame offsets ctl live ports : ℕ}
    {data : ℕ → ℕ → Bool} {Site : Type}
    (patch : SparsePatch Site (sa.controlRows team frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((sa.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) sa.cube.cells)) →
      SparseCell sa fr orig data i.val) {description : ℕ}
    (launch : SparseEmission.NativeInputAt id starts ((bare).2 u) e patch row description)
    (atMemory : e.output=(nativeCut).2.1) :
    let st := T (activePrefix).1 u
    let pr := (activePrefix).2 u
    let vis := prefixVisits st pr
    let parts := (argumentVisitsEquiv st.pub (install SparseExterior.driver n st.routines)
      vis.reports.val.2.1 vis.reports.val.2.2).symm vis.arguments
    ∃ src : SparseCallInput st.pub parts.2.1.val.2.2,
      ProducedRoster sa (sa.controlRows team frame offsets ctl live ports) (readings parts.1.val.2.2)
        patch.placed patch.geometry patch.extra src := by
  apply PreparedHistoryDecoder.supported_producedRoster SparseExterior.driver id G pub reg pin L headerWidth code args
    fixed hw size base fit B decoder limit burst room next routed f u sa (sa.controlRows team frame offsets ctl live ports)
    patch.placed patch.geometry patch.extra
  exact ⟨launch.native.source,launch.rosterOnVisits id starts ((bare).2 u) e patch row atMemory⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 6500 in
/-- The same physical patch supplies the positive team's control rows,
including its own frame read from public operand zero on that prefix. -/
theorem PreparedHistoryDecoder.supported_fundedPatch
    {sa : SignedTaskArena.Layout} {fr : FragmentRows.Layout} {orig : Memory w}
    {fit₀ : fr.Fits w (readings orig)} {cells : sa.fragments.cells=fr.cells}
    (e : SparseEmission sa fr orig fit₀ cells) {team offsets ctl live ports : ℕ}
    {data : ℕ → ℕ → Bool} {Site : Type}
    (patch : SparsePatch Site (sa.controlRows team ((nativeCut).1 0).val offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((sa.controlRows team ((nativeCut).1 0).val offsets ctl live ports).toLayout.before (readings e.output) sa.cube.cells)) →
      SparseCell sa fr orig data i.val) {description : ℕ}
    (launch : SparseEmission.NativeInputAt id starts ((bare).2 u) e patch row description)
    (atMemory : e.output=(nativeCut).2.1) :
    let st := T (activePrefix).1 u
    let pr := (activePrefix).2 u
    let vis := prefixVisits st pr
    let parts := (argumentVisitsEquiv st.pub (install SparseExterior.driver n st.routines)
      vis.reports.val.2.1 vis.reports.val.2.2).symm vis.arguments
    ∃ (Orig : Type) (placed : ℕ → CellPacket.Placed Orig) (geometry : ℕ → ℕ) (extras : ℕ → List CellSparse.Record)
      (src : SparseCallInput st.pub parts.2.1.val.2.2),
      ProducedRoster sa (sa.controlRows team (st.pub 0).val offsets ctl live ports) (readings parts.1.val.2.2)
        placed geometry extras src := by
  intro st pr vis parts
  have same := PreparedHistoryDecoder.supported_sparseCut SparseExterior.driver id G pub reg pin L headerWidth
    code args fixed hw size base fit B decoder limit burst room next routed f u
  have frame : (st.pub 0).val=((nativeCut).1 0).val := congrArg (fun a => (a.1 0).val) same
  obtain ⟨src,issued⟩ := PreparedHistoryDecoder.supported_fundedRoster id G pub reg pin L headerWidth code
    args fixed hw size base fit B decoder limit burst room next routed f u e patch row launch atMemory
  refine ⟨Site,patch.placed,patch.geometry,patch.extra,src,?_⟩
  exact (congrArg (fun base => ProducedRoster sa (sa.controlRows team base offsets ctl live ports)
    (readings parts.1.val.2.2) patch.placed patch.geometry patch.extra src) frame).mpr issued

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "transfer" =>
  @PreparedHistoryDecoder.supported_fundedPatch R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols
    Edge Hist id G pub reg pin L headerWidth code args fixed hw size base fit B decoder limit burst room next Route Report routed

/-- The decoded program fixes its own public and private operands when
applying the funded patch observation to the original proposal. -/
theorem PreparedHistoryDecoder.fundedRouteObserver : type_of% (transfer) := transfer

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedPostInputs
section
/-! # Simultaneous owned header, reader and source lookup on the selected public return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator ProcessorSlots

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    (sa : SignedTaskArena.Layout)
    {decl : LengthDeclaration sa.cube.n sa.cube.header.d} {group : Fin sa.cube.header.d → Fin (R+1)}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) →
      Fin sa.cube.header.d → Fin (R+1)} {template : Frame} {rows : ℕ}

open CellMacro.Generator RoutingISA.CompactMachine RoutingISA.Evaluator RoutingISA.Pins JointHeader SignedTaskArena
open PackedHistoryCircuit

variable {pub : Fin (R+1) → Arg → Word w}
  {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
  (B : (u : Fin (R+1)) → BootedPinStart SparseExterior.driver G pub reg args pin ext u)
  (active : (u : Fin (R+1)) → (B u).start.Prefix sa.id) (u : Fin (R+1))
local notation3 (prettyPrint := false) "history" => PinStart.ownedVisits (ar:=sa.cube) (fun t => (B t).start) active
local notation3 (prettyPrint := false) "V" => PinStart.visits sa.id (fun t => (B t).start) (active u)
local notation3 (prettyPrint := false) "afterPin" => ((B u).pins (active u).1).val.2
set_option maxRecDepth 7500
set_option maxHeartbeats 2200000


variable {exteriorHeader : List Bool}
    {publicAt : HeaderExterior L exteriorHeader → Fin (R+1) → Arg → Word w}
    {macAt : HeaderExterior L exteriorHeader → Fin (R+1) → TeamOpcode.Macros w 8}
    {regsAt : HeaderExterior L exteriorHeader → Fin (R+1) → Bank w}
    {memAt : HeaderExterior L exteriorHeader → Fin (R+1) → Memory w}
    (F : PreparationFrame G L sa.cube decl exteriorHeader pin publicAt macAt regsAt memAt)


open Crossing BorderVNP.Packing BorderVNP.Packing.RoutingOutputs RoutingISA.LocalRow

local notation3 (prettyPrint := false) "machine" => install SparseExterior.driver n (B u).start.routines

/-- All protected post operands use one selected preparation frame, its own
replayed origin and the identical emitted writer. The lookup is valid for
every subsequent gadget count on the actual local team. -/
theorem PreparationFrame.ReturnedOwnershipAt.postInputs
    {v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners}
    (origin : HeaderExterior L exteriorHeader)
    (owned : F.ReturnedOwnershipAt sa origin ext template rows v history)
    (A : StartupArena) {res side blocks hdrCap digits : ℕ}
    (p : PositiveFields res side blocks hdrCap sa.cube.teams sa.dim digits)
    (dest entries indices : ℕ)
    (read : BootedPinStart.PublishedSourceReadback sa B active u A p dest entries indices)
    (index₀ : Fin A.teams) (slot : ℕ) (reference : ReferencePacket w d) (copy : BroadcastFrame)
    (advice : AdviceLayout) (fields : Pins.ProcessorFields (A.operands index₀ slot reference).layout)
    (header : List Bool)
    (sameLayout : (A.operands index₀ slot reference).layout =
      G.pinLayout u (args u).ibase (args u).hbase (args u).starbase)
    {geo : Memory w}
    (resident : BootResidence (F:=fields) A index₀ slot reference copy advice (pub u)
      (install SparseExterior.driver n (B u).start.routines)
      header (processorMemory (G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase) w)
      (reg u) (active u).1 geo)
    (gap : ℕ)
    {D ports : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin sa.cube.cells) (edgeID : N.Edge ↪ Fin sa.cube.cables)
    (portID : P ↪ Fin ports) (original : Fin F.dataDir.entries → N.Site)
    (live : (Fin F.dataDir.teams × Fin F.dataDir.sites) ↪ P) (preRegs : Bank w) (usedPin profCost : ℕ)
    (sources : PublishedPin sa F.dataDir N cell edgeID portID original live A index₀ slot reference dest gap copy header
      fields (pub u) machine (active u).1 afterPin.1 afterPin.2 preRegs geo usedPin profCost)
    (epoch : Returns epochPlacement (pub u) machine afterPin.1 afterPin.2)
    (published : Returns Directory.ISA.program (pub u) machine epoch.val.2.1 epoch.val.2.2)
    {s z : Bank w} {after : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory sa.cube.n (Tally.selectorWidth sa.cube.n sa.cube.K sa.cube.h) (pub u) machine s
      published.val.2.2 es z after)
    (written : ReturnedWriters sa.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner decl F.group
      (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)) W)
    (source : F.source origin u=readings W.sharedInput)
    (base : Fin 81 → Word w) (area cables cells raw team subtotal fresh slots gates outputs width off ell : ℕ)
    (literal : reference.extension=signedProfileExtension sa base F.dataDir area cables cells raw team subtotal
      fresh slots gates outputs width off ell)
    (room : sa.after.packed≤2^w) (head : (pub u 0).val+112 ≤ sa.cube.header.header) :
    (ReaderKept A entries indices (B u).memory afterPin.2 (V).owned.val.2.2 ∧
      HeaderSeed sa p (pub u) (rawAddress A res side blocks hdrCap) u.val (V).owned.val.2.2) ∧
      ∀ count, LookupPointers (sa.lookupFrame count) sa.after.ids (pub u 0).val (F.source origin u) := by
  obtain ⟨before,publishedBoot⟩ := read F origin owned index₀ slot reference copy advice fields header sameLayout
    resident gap N cell edgeID portID original live preRegs usedPin profCost sources epoch published W written source
  rw [literal] at publishedBoot
  refine ⟨before,fun count => ?_⟩
  rw [source]
  exact written.signed_lookup sa W base area cables cells raw team subtotal fresh slots gates outputs width off ell count
    publishedBoot room head

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedDispatch
section
/-! # Native issuance through the positive scheduler's actual dispatch table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.CoreDirectory

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.CellDispatch DiagonalTallyCellReports CellMacro.Generator
open scoped Classical

variable {D cn cd cb ch cK sym R : ℕ} {P X Raw Hist : Type} [Fintype P] {bits : P → ℕ}
    {N : Hist → Network D P bits} {blocks : Hist → ℕ} (B : ∀ q, CoreDirectory (N q) cn cd (blocks q) cb ch cK R)
    (pin : Raw → Ports bits) (reported : ∀ q,Fin (B q).siteRows → ℕ)
    (bundles : ∀ q, Fin (B q).cells → List Bundle)
    (shape : Raw → (q : Hist) → (B q).Route sym → Fin (R+1) → ReportLayout)
    (received : ∀ i q v, ReceivedRows (shape i q v) (B q).cells)

local notation3 (prettyPrint := false) "src(" i "," q "," v "," z ")" =>
  (received i q v).assigned (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z
local notation3 (prettyPrint := false) "order(" i "," q "," v "," z ")" =>
  (received i q v).physicalReportEquiv (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z (received i q v).cells (fun _ => rfl)

variable {dims digits k w : ℕ} {id : TableEntry cn cb ch cK sym → ℕ}
    (S : X → Fin (R+1) → PositiveTeam id SparseExterior.driver k w)
    (prep : JointBeforeCells S ≃ PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
      (fun q => (B q).Route sym) (Proposals B shape received))

local notation3 (prettyPrint := false) "Fields" => PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
  (fun q => (B q).Route sym) (Proposals B shape received)


open RoutingISA.CompactMachine VPVNP.BurstRAM
variable (f : PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
    (fun q => (B q).Route sym) (Proposals B shape received))
local notation3 (prettyPrint := false) "access" => prep.symm f
local notation3 (prettyPrint := false) "net" => N f.2.1
local notation3 (prettyPrint := false) "core" => B f.2.1
local notation3 (prettyPrint := false) "rr" => received f.1 f.2.1 f.2.2.1
local notation3 (prettyPrint := false) "native" => order(f.1,f.2.1,f.2.2.1,(fun _ _ => false)) f.2.2.2.2
local notation3 (prettyPrint := false) "actualCall" =>
  (rr).sourceCall net (core).cell (core).siteID (core).edgeID (core).portID (core).programs (core).owners (core).slot
    (pin f.1) (reported f.2.1) (bundles f.2.1) f.2.2.1.val (fun _ _ => false) native
/-- The real sparse cell read on the chosen issuing team identifies the native
zero-bank call at its compact ordinal. The dispatcher checks the reached owner
before consulting the source's logical field. -/
noncomputable def issuedFromDispatch
    (who : Fin (core).cells → Fin (R+1))
    (owned : ∀ u (i : Fin ((rr).cells u).length), who ((rr).order ⟨u,i⟩)=u)
    (published : Fin (R+1) → ℕ → CellInput) (base : Fin (R+1) → ℕ)
    (table : ∀ u,OwnerTable (S (access).1 u).pub ((S (access).1 u).postMemory ((access).2 u))
      ⟨u.val,base u,(core).cells⟩ (PositiveTeam.ownerWord who))
    (read : ∀ u, let p := (access).2 u
      let T := S (access).1 u
      let row := Frame.ofMemory T.pub (T.postMemory p)
      ∀ c<row.count,readings (T.postMemory p) (row.address c)=row.team → (T.generated p).cell c=published u c)
    (seen : ∀ u (i : Fin ((rr).cells u).length), published u ((rr).order ⟨u,i⟩).val=actualCall u i) :
    Issued B pin reported bundles shape received S prep f := by
  apply ReceivedRows.NativeCallInputs.ofSourceCall
  intro u i
  let c := (rr).order ⟨u,i⟩
  let row := Frame.ofMemory (S (access).1 u).pub ((S (access).1 u).postMemory ((access).2 u))
  have frame : row=⟨u.val,base u,(core).cells⟩ := (table u).frame
  have size : c.val<row.count := by rw [frame]; exact c.isLt
  have tag := (table u).atRow c.val c.isLt
  have whoAt : who c=u := owned u i
  rw [PositiveTeam.ownerWord,dite_eq_left c.isLt,whoAt] at tag
  have owner : readings ((S (access).1 u).postMemory ((access).2 u)) (row.address c.val)=row.team := by
    rw [frame]
    exact tag
  exact (read u c.val size owner).trans (seen u i)

end Cube.Physical.NativeAssignments.CoreDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedIssuedSource
section
/-! # Issued all-zero private banks on the supported native continuations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator BorderVNP.Cube
open PinStart CellDispatch ScheduleClock
open scoped Classical
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option maxHeartbeats 2600000

variable {R r t d link inner n w dim box lanes selectors symbols : ℕ} {Edge : Type}
    (id : TableEntry dim box lanes selectors symbols → ℕ)
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
local notation3 (prettyPrint := false) "X" => {ext // PositiveExterior G args pin w ext ∧
  preCallSupport (fun x u => (B x u).start) id ext}
local notation3 (prettyPrint := false) "bt(" x ", " u ")" => B ⟨Subtype.val x,(Subtype.property x).1⟩ u
local notation3 (prettyPrint := false) "U(" x ")" => fun u => BootedPinStart.start (bt(x,u))
local notation3 (prettyPrint := false) "used(" x ")" => fun u => BootedPinStart.used (bt(x,u))
local notation3 (prettyPrint := false) "logical(" src ")" => fun i => SparseExterior.logicalCell
  ((SparseSource.arguments src).placed i) ((SparseSource.arguments src).extra i) ((SparseSource.arguments src).field i)

variable (limit burst : ℕ) (cap : TeamScales.width n (1/2)≤burst)
    (source : NativeSources id B)


open Crossing Packing.Inherited Packing.BottomReports Packing.CellAddresses
open Cube.Physical Cube.Physical.NativeAssignments DiagonalTallyCellReports

variable (selected : NativeCalls id B limit burst cap source)
    {D axisCount : ℕ} {P Hist Raw : Type} [Fintype P] {bits : P → ℕ}
    {N : Hist → Network D P bits} {blocks : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) dim axisCount (blocks h) box lanes selectors R)
    (portSource : Raw → Ports bits) (siteOwner : ∀ h,Fin (core h).siteRows → ℕ)
    (bottom : ∀ h, Fin (core h).cells → List Bundle)
    (charts : Raw → (h : Hist) → (core h).Route symbols → Fin (R+1) → ReportLayout)
    (received : ∀ i h v, ReceivedRows (charts i h v) (core h).cells)
local notation3 (prettyPrint := false) "teams" => supportedTeam id B limit burst cap selected.next
local notation3 (prettyPrint := false) "choices" => CoreDirectory.Proposals core charts received
variable {axes digits : ℕ}
    (prepare : JointBeforeCells (supportedTeam id B limit burst cap selected.next) ≃ PreparedFields Raw Hist (Fin ((R+1)*axes*digits) → Bool)
      (fun h => (core h).Route symbols) (CoreDirectory.Proposals core charts received))
    (out : PreparedFields Raw Hist (Fin ((R+1)*axes*digits) → Bool)
      (fun h => (core h).Route symbols) (CoreDirectory.Proposals core charts received))
local notation3 (prettyPrint := false) "start" => prepare.symm out
local notation3 (prettyPrint := false) "i₀" => out.1
local notation3 (prettyPrint := false) "h₀" => out.2.1
local notation3 (prettyPrint := false) "route₀" => out.2.2.1
local notation3 (prettyPrint := false) "path" => out.2.2.1.val
local notation3 (prettyPrint := false) "rr" => received i₀ h₀ route₀
local notation3 (prettyPrint := false) "execCore" => core h₀
local notation3 (prettyPrint := false) "reports" =>
  (rr).physicalReportEquiv (N h₀) (execCore).cell (execCore).siteID (execCore).edgeID (execCore).portID
    (execCore).programs (execCore).owners (execCore).slot (portSource i₀) (siteOwner h₀) (bottom h₀) path
    (fun _ _ => false) (rr).cells (fun _ => rfl) out.2.2.2.2
local notation3 (prettyPrint := false) "actualCall" =>
  (rr).sourceCall (N h₀) (execCore).cell (execCore).siteID (execCore).edgeID (execCore).portID
    (execCore).programs (execCore).owners (execCore).slot (portSource i₀) (siteOwner h₀) (bottom h₀) path
    (fun _ _ => false) reports

/-- On the supported continuation chosen for each boot, read the true three-word
owner table, the published sparse source and its preserved per-cell input before
guessing any private wire. This assembles the native all-false issuer required
by the core decoder on the inverse of the same prepared source tuple. -/
noncomputable def NativeCalls.issuedOnPrefix
    (who : Fin (execCore).cells → Fin (R+1)) (base : Fin (R+1) → ℕ)
    (owner : ∀ u (i : Fin ((rr).cells u).length), who ((rr).order ⟨u,i⟩)=u)
    (table : ∀ u, OwnerTable ((teams (start).1 u).pub) ((teams (start).1 u).postMemory ((start).2 u))
      ⟨u.val,base u,(execCore).cells⟩ (PositiveTeam.ownerWord who))
    (readback : ∀ u (i : Fin ((rr).cells u).length),
      (source (start).1 (start).2 u).logicalAt ((rr).order ⟨u,i⟩).val=actualCall u i) :
    CoreDirectory.Issued core portSource siteOwner bottom charts received teams prepare out := by
  exact CoreDirectory.issuedFromDispatch core portSource siteOwner bottom charts received teams prepare out who owner
    (fun u => (source (start).1 (start).2 u).logicalAt) base table (selected.reads (start).1 (start).2) readback

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBeforeIssuedCalls
section
/-! # The physical owner and cell facts kept with a pre-continuation sparse source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.CoreDirectory

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.CellDispatch DiagonalTallyCellReports CellMacro.Generator
open scoped Classical

variable {D cn cd cb ch cK sym R : ℕ} {P X Raw Hist : Type} [Fintype P] {bits : P → ℕ}
    {N : Hist → Network D P bits} {blocks : Hist → ℕ} (B : ∀ q, CoreDirectory (N q) cn cd (blocks q) cb ch cK R)
    (pin : Raw → Ports bits) (reported : ∀ q,Fin (B q).siteRows → ℕ)
    (bundles : ∀ q, Fin (B q).cells → List Bundle)
    (shape : Raw → (q : Hist) → (B q).Route sym → Fin (R+1) → ReportLayout)
    (received : ∀ i q v, ReceivedRows (shape i q v) (B q).cells)

local notation3 (prettyPrint := false) "src(" i "," q "," v "," z ")" =>
  (received i q v).assigned (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z
local notation3 (prettyPrint := false) "order(" i "," q "," v "," z ")" =>
  (received i q v).physicalReportEquiv (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z (received i q v).cells (fun _ => rfl)


open RoutingISA.CompactMachine VPVNP.BurstRAM
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
variable {dims digits : ℕ}
    (preparation : PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
      (fun q => (B q).Route sym) (Proposals B shape received))
local notation3 (prettyPrint := false) "input" => preparation.1
local notation3 (prettyPrint := false) "h₀" => preparation.2.1
local notation3 (prettyPrint := false) "v₀" => preparation.2.2.1
local notation3 (prettyPrint := false) "rc" => received input h₀ v₀
local notation3 (prettyPrint := false) "K₀" => B h₀
local notation3 (prettyPrint := false) "physical" => order(input,h₀,v₀,(fun _ _ => false)) preparation.2.2.2.2

/-- Local observations before selecting the private continuation. Both the owner
column and the logical cell refer to the same original routed RAM and report. -/
structure IssuedReceipt (u : Fin (R+1)) {w : ℕ} (pub : Arg → Word w) (mem : Memory w)
    (address : ℕ) (who : Fin (K₀).cells → Fin (R+1)) (logical : ℕ → CellInput) where
  ownerTable : OwnerTable pub mem ⟨u.val,address,(K₀).cells⟩ (PositiveTeam.ownerWord who)
  source : ∀ i : Fin ((rc).cells u).length, logical ((rc).order ⟨u,i⟩).val =
    (rc).sourceCall (N h₀) (K₀).cell (K₀).siteID (K₀).edgeID (K₀).portID (K₀).programs (K₀).owners (K₀).slot
      (pin input) (reported h₀) (bundles h₀) (v₀).val (fun _ _ => false) physical u i

end Cube.Physical.NativeAssignments.CoreDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAcquiredIssuedCalls
section
/-! # All source-indexed receipts issue the supported positive private calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)
    (portSource : (Fin d → Bool) → Ports bits) (ownedSite : ∀ h, Fin (core h).siteRows → ℕ)
    (bottom : ∀ h, Fin (core h).cells → List Bundle)
    (charts : (Fin d → Bool) → (h : Hist) → (core h).Route symbols → Fin (R+1) → ReportLayout)
    (rc : ∀ i h v, ReceivedRows (charts i h v) (core h).cells)
    (who : ∀ h, (core h).Route symbols → Fin (core h).cells → Fin (R+1))
    (owner : ∀ (i : Fin d → Bool) (h : Hist) (v : (core h).Route symbols) (u : Fin (R+1)) (j : Fin ((rc i h v).cells u).length),
      who h v ((rc i h v).order ⟨u,j⟩)=u)
    (taskBase : ℕ)
    (routed : ∀ (i : Fin d → Bool) (h : Hist) (c : Fin ((R+1)*dim*tally) → Bool), (Σ p : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code h,p,c⟩) ≃
        Σ v : (core h).Route symbols, CoreDirectory.Proposals core charts rc i h v)
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)

local notation3 (prettyPrint := false) "Router" => (fun h : Hist => (core h).Route symbols)
local notation3 (prettyPrint := false) "Report" => CoreDirectory.Proposals core charts rc
local notation3 (prettyPrint := false) "Bare" => ((x : {ext // PositiveExterior G args pin w ext}) ×
  ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Parsed" => PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool)
  Router Report
local notation3 (prettyPrint := false) "front(" f ")" => routedBareTuple routed f
local notation3 (prettyPrint := false) "Inputs(" z ")" =>
  ∀ u, PinStart.SparseSource id (fun j => (B (Sigma.fst z) j).start) (Sigma.snd z u)
local notation3 (prettyPrint := false) "Has(" f "," z "," ns ")" =>
  PLift (∀ u : Fin (R+1), CoreDirectory.IssuedReceipt core portSource ownedSite bottom charts rc f u (pub u)
    ((Sigma.snd z u).2.val.2.2) taskBase (who (Sigma.fst (Sigma.snd f)) (Sigma.fst (Sigma.snd (Sigma.snd f))))
      ((ns u).logicalAt))

set_option maxHeartbeats 850000 in
/-- Read the original supported tuple once, before choosing a continuation.
Its retained owner words and source cells issue the true all-zero private bank
on every inverse prepared candidate. Both arrays are carried by the same
original sparse source for each native processor. -/
noncomputable def PreparedHistoryDecoder.acquiredIssued
    (saved : Parsed → (z : Bare) → Inputs(z) → Type*)
    (acquire : ∀ f : Parsed, Σ native : Inputs(front(f)), Has(f,front(f),native) × saved f (front(f)) native)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2)≤burst) :
    let record := fun (g : Parsed) (z : Bare) (ss : Inputs(z)) => Has(g,z,ss) × saved g z ss
    let deployed := decoder.issuedNativeFamily routed record acquire
    ∀ (calls : NativeCalls id B limit burst privateSize deployed) (f : Parsed),
      let prep := (decoder.supported limit burst privateSize calls.next Router Report routed).val
      let actual := prep.symm f
      let z : Bare := ⟨⟨actual.1.val,actual.1.property.1⟩,actual.2⟩
      CoreDirectory.Issued core portSource ownedSite bottom charts rc (supportedTeam id B limit burst privateSize calls.next)
        prep f × Has(f,z,(deployed actual.1 actual.2)) × saved f z (deployed actual.1 actual.2) := by
  intro record deployed calls f prep actual z
  have facts := decoder.issuedFamilyFacts routed limit burst privateSize calls.next record acquire f
  refine ⟨?_,facts⟩
  exact NativeCalls.issuedOnPrefix id B limit burst privateSize deployed calls core portSource ownedSite bottom charts rc prep f
    (who f.2.1 f.2.2.1) (fun _ => taskBase) (owner f.1 f.2.1 f.2.2.1)
    (fun u => (facts.1.down u).ownerTable) (fun u => (facts.1.down u).source)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedOnDecoder
section
/-! # Apply the issued-source theorem on the decoder's own startup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)
    (portSource : (Fin d → Bool) → Ports bits) (ownedSite : ∀ h, Fin (core h).siteRows → ℕ)
    (bottom : ∀ h, Fin (core h).cells → List Bundle)
    (charts : (Fin d → Bool) → (h : Hist) → (core h).Route symbols → Fin (R+1) → ReportLayout)
    (rc : ∀ i h v, ReceivedRows (charts i h v) (core h).cells)
    (who : ∀ h, (core h).Route symbols → Fin (core h).cells → Fin (R+1))
    (owner : ∀ (i : Fin d → Bool) (h : Hist) (v : (core h).Route symbols) (u : Fin (R+1)) (j : Fin ((rc i h v).cells u).length),
      who h v ((rc i h v).order ⟨u,j⟩)=u)
    (taskBase : ℕ)
    (routed : ∀ (i : Fin d → Bool) (h : Hist) (c : Fin ((R+1)*dim*tally) → Bool), (Σ p : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code h,p,c⟩) ≃
        Σ v : (core h).Route symbols, CoreDirectory.Proposals core charts rc i h v)
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

/-- On the physical decoder the input layout, initial registers, word fit and
boot provenance are determined by that decoder. Only the selected core and
frozen source family remain to be provided at deployment. -/
noncomputable abbrev PreparedHistoryDecoder.issuedAtCore :=
  PreparedHistoryDecoder.acquiredIssued id G pub reg pin L headerWidth code args fixed hw size base fit B
    core portSource ownedSite bottom charts rc who owner taskBase routed decoder

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end
end
