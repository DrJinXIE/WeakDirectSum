module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G056
public import OAI.Compact.P120
public import OAI.Grouped.G033
public import OAI.Fused.W0076
public import OAI.Grouped.G021
public import OAI.Grouped.G047
public import OAI.Grouped.G053
public import OAI.Fused.W0084
public import OAI.Grouped.G055
public import OAI.Grouped.G054
public import OAI.Fused.W0087
public import OAI.Fused.B0312
public import OAI.Fused.W0074
public import OAI.Grouped.G048
public import OAI.Grouped.G046
public import OAI.Grouped.G042
public import OAI.Grouped.G039
public import OAI.Fused.B0371x1b
public import OAI.Grouped.G032
public import OAI.Grouped.G051
public import OAI.Grouped.G049
public import OAI.Grouped.G050
public import OAI.Grouped.G026
public import OAI.Compact.P015
public import OAI.Grouped.G031
public import OAI.Fused.W0086
public import OAI.Fused.W0057
public import OAI.Fused.W0069
public import OAI.Grouped.G037
public import OAI.Fused.B0357
public import OAI.Fused.W0082
public import OAI.Grouped.G040
public import OAI.Grouped.G052
public import OAI.Compact.P129
public import OAI.Grouped.G001
public import OAI.Fused.B0324
public import OAI.Grouped.G025
public import OAI.Compact.P132
public import OAI.Grouped.G041

@[expose] public section

-- CLEAN MODULE OAI.Fused.W0093
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedOpaqueReportRetention
section
/-! # Received original descriptions survive arbitrary signed report choices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation CellPacket CellSparse CellSparse.Packet.Source

variable {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}

/-- Every report store is disjoint from an original descriptor byte following
the sampled tail in the receiving cell. The allocation places every other
cell's stores in its own stride; a cell without a report also satisfies this. -/
theorem ReportAllocation.opaque_word (alloc : ReportAllocation pre post banks l cs q)
    (c : Fin banks.cells) (start : ℕ) (j : ℕ) (room : start+j<banks.stride)
    (reserved : ∀ row∈cs, row.number=c.val → row.supplied+row.tailWidth ≤ start) :
    ∀ z∈prepareWrites cs q, banks.bank c.val+start+j<z.address ∨ z.address+z.data.length≤banks.bank c.val+start+j := by
  have lim := Nat.mul_le_mul_right banks.stride c.isLt
  rw [Nat.succ_mul] at lim
  have before := alloc.bankBefore
  have loc : banks.bank c.val+start+j<pre.start := by dsimp only [CellBanks.Layout.bank]; omega
  have frame := alloc.frameBefore
  have mid : pre.start≤pre.limit := by rw [pre.footprint]; omega
  have packed : post.start≤post.packed ∧ post.packed≤post.refs ∧ post.refs≤post.descriptors := by
    simp only [AfterTasks.descriptors,AfterTasks.refs,AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]
    omega
  intro z hz
  rw [prepareWrites,List.mem_append] at hz
  rcases hz with body|last
  · rcases cellWrites_range cs q z body with stream|⟨other,ho,hc⟩
    · simp only [cursorRange,ReportWrite.within,alloc.initial] at stream
      left
      have := alloc.preBefore
      omega
    · rcases hc with supp|counters|width|tail
      · left
        have bound := supp.1
        rw [alloc.supplement] at bound
        simp only [BeforeTasks.supplement,BeforeTasks.tailWidths] at bound
        omega
      · left
        have bound := counters.1
        rw [alloc.counters] at bound
        simp only [BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths] at bound
        omega
      · left
        have bound := width.1
        rw [alloc.widths] at bound
        change pre.start+other.number≤z.address at bound
        omega
      · obtain ⟨left,right⟩ := tail
        obtain ⟨addr,size⟩ := alloc.receiving other ho
        rcases lt_trichotomy other.number c.val with early|same|later
        · have ord := Nat.mul_le_mul_right banks.stride early
          rw [Nat.succ_mul] at ord
          simp only [CellBanks.Layout.bank] at addr ⊢
          right; omega
        · have tailLength := reserved other ho same
          rw [same] at addr
          right; omega
        · have ord := Nat.mul_le_mul_right banks.stride later
          rw [Nat.succ_mul] at ord
          simp only [CellBanks.Layout.bank] at addr ⊢
          left; omega
  · obtain rfl := List.mem_singleton.mp last
    right
    change l.frame+35+1≤banks.bank c.val+start+j
    simp only [CellBanks.Layout.bank]
    omega

/-- Every actual returning count/use history retains the opaque verifier
header and body already delivered into this receiver's bank. -/
theorem returned_opaque {w description packet : ℕ} {pub : Arg → Word w} {m : Memory w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub m cs q description) (r : Returns prepareCellReports pub mac s m)
    (c : Fin banks.cells) (start head : ℕ) (fs : List Factor)
    (room : start+packet≤banks.stride)
    (tail : ∀ row∈cs, row.number=c.val → row.supplied+row.tailWidth ≤ start)
    (delivered : Delivered (description:=packet) (readings m) (banks.bank c.val+start) head fs) :
    Delivered (description:=packet) (readings r.val.2.2) (banks.bank c.val+start) head fs := by
  let equiv := assignedReportReturnEquiv seed mac s
  let rows := equiv.symm r
  let bits := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs bits=rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have actual : ReportAllocation pre post banks l rows.val q := same ▸ alloc.tape _ _
  have tailsFit (row : ReportCell l) (member : row ∈ rows.val) (number : row.number=c.val) : row.supplied+row.tailWidth ≤ start := by
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp member
    let i : Fin cs.length := Fin.cast rows.length j
    have eqn := rows.row_eq i
    have hn := congrArg ReportCell.number eqn
    have hw := congrArg ReportCell.supplied eqn
    have ht := congrArg ReportCell.tailWidth eqn
    simp only [ReportCell.withTape_tailWidth] at ht
    exact (congrArg₂ Nat.add hw ht).le.trans (tail cs[i.val] (List.getElem_mem _) (hn.symm.trans number))
  have image := (assignedReportReturnEquiv_spec seed mac s rows).2
  rw [show assignedReportReturnEquiv seed mac s rows=r from equiv.apply_symm_apply r,prepareWrites_image] at image
  intro j used
  rw [image]
  exact (writes_outside _ _ _ (actual.opaque_word c start j.val (by have := j.isLt; omega) tailsFit)).trans (delivered j used)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedOwnedOpaque
section
/-! # The received original body on the complete signed owned and report suffix -/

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


/-- The actual returned transmission's opaque word range remains available
after the cube constants and local or remote owned-group computation. -/
theorem SharedWriters.owned_delivered (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (c : Fin ar.cells) (start head description : ℕ) (fs : List CellSparse.Factor)
    (room : start+description≤ar.cellStride)
    (arrived : Delivered (description:=description) (readings (H u).history.val.2.2)
      (ar.cellBank+c.val*ar.cellStride+start) head fs) :
    Delivered (description:=description) (readings (F.output u)) (ar.cellBank+c.val*ar.cellStride+start) head fs := by
  intro bit use
  let addr := ar.cellBank+c.val*ar.cellStride+start+bit.val
  have higher : ar.publicBase≤ar.cellBank := (Nat.le_add_right ..).trans (OAI.Computability.BorderVNP.FiniteEvaluator.CubeAllocation.host_order ar).2.1
  have cap := Nat.mul_le_mul_right ar.cellStride c.isLt
  rw [Nat.succ_mul] at cap
  have upper : addr<ar.stop := by
    change ar.cellBank+c.val*ar.cellStride+start+bit.val<ar.cellBank+ar.cells*ar.cellStride
    have h := bit.isLt
    omega
  have eqn := writer.owned_delivery_word symbols handoff receipt u addr (by dsimp only [addr]; omega) (Or.inl upper)
  exact (congrArg Fin.val eqn).trans (arrived bit use)

end TeamContraction

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM RoutingISA.Evaluator FiniteEvaluator Packing Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs BorderVNP.Cube
open CellSparse.Packet.Source (Delivered)


variable (a : Layout) {team frame offsets control live portCount bundles b bits : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → BottomReports.BundleHeader)
    {D s m n d k J A origin : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {width : P → ℕ}
    (N : Network D P width) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n a.cube.cells d k bits σ) {x : σ → Bool} {original : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^bits)
    (space : ∀ c, suppliedSize N cell c ≤ a.cube.cellStride)
local notation "H" => a.openInputs team frame offsets control live portCount bundles b owner header

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {entry : Memory w}
    {geo : ℕ → ℕ} (atFrame : (pub 0).val=frame)
    (old : Header frame origin m a.cube.cells J (readings entry)) (image : Image F original ports x origin geo)
    (retained : ∀ z, origin ≤ z → z<origin+5*m → readings entry z=geo z)
    (first : frame+112 ≤ a.cube.header.header)
    (ready : OpenSuffix.Ready (a.openInputs team frame offsets control live portCount bundles b owner header)
      frame (readings entry) w)
    (placed : OpenSuffix.Placement (a.openInputs team frame offsets control live portCount bundles b owner header)
      a.cube a.before frame (readings entry))
    (opened : Returns OpenSuffix.code pub mac reg entry)

open DiagonalTallyCellReports

include rep codes fit space old image retained atFrame first ready placed in
/-- On any returning opening and report trace the delivered verifier
description is readable on the owning team's actual post-report memory,
whether or not the later private check accepts. Each reported tail fits
before the offset at which the original literal was delivered. -/
theorem Layout.reported_delivered {axis : Fin (a.cube.n+1)} {reportDescription packet : ℕ}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    (allocation : ReportAllocation a.before a.after (a.cube.cellWriter frame control axis) l cs q)
    (seed : PreparedReportInput pub opened.val.2.2 cs q reportDescription)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (c : Fin a.cube.cells) (start head : ℕ) (fs : List CellSparse.Factor)
    (low : suppliedSize N cell c ≤ start) (room : start+packet ≤ a.cube.cellStride)
    (tail : ∀ row∈cs, row.number=c.val → row.supplied+row.tailWidth ≤ start)
    (received : Delivered (description:=packet) (readings entry) (a.cube.cellBank+c.val*a.cube.cellStride+start) head fs) :
    Delivered (description:=packet) (readings report.val.2.2) (a.cube.cellBank+c.val*a.cube.cellStride+start) head fs := by
  have atOpen := a.opened_delivered owner header N cell aux siteID edgeID portID F rep codes fit space
    atFrame old image retained first ready placed opened c start head fs low room received
  exact returned_opaque allocation seed report c start head fs room tail atOpen

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBootedRouteDecoding
section
/-! # The pre-call decoder on the physical signed bodies of all supported teams -/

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

/-- The pre-call decoder fixes the entire joint native start before the
post-call clocks, generated cells and paid reader have been chosen. -/
structure PreparedHistoryDecoder where
  /-- Decode and restore the physical exterior and each bare prefix. -/
  bare :
    ∀ (Route : Hist → Type) (Report : (Fin d → Bool) → (q : Hist) → Route q → Type)
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth U ib hb sb guess id i ⟨code q,c,claim⟩) ≃
          Σ v : Route q,Report i q v),
    {decode : ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id)) ≃
      PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report //
      ∀ i q v claim report,
        let z := decode.symm ⟨i,q,v,claim,report⟩
        let recovered := (routed i q claim).symm ⟨v,report⟩
        z.1.val=recovered.2.1.val ∧ ∀ u : Fin (R+1),
          (z.2 u).2.val=(recovered.2.2 u).val ∧ List.ofFn (z.2 u).1=List.ofFn ((G.jointGuess ib hb sb).symm i u)}

section Support

variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}

/-- Retain precisely the same joint decoder when the returning teams have
been certified. Its physical-support reindexing only forgets the now witnessed
fact that each team can return. -/
noncomputable def PreparedHistoryDecoder.supported
    (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B) :
  ∀ (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (Route : Hist → Type) (Report : (Fin d → Bool) → (q : Hist) → Route q → Type)
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth U ib hb sb guess id i ⟨code q,c,claim⟩) ≃
          Σ v : Route q,Report i q v),
    {decode : JointBeforeCells (supportedTeam id B limit burst room next) ≃
      PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report //
      ∀ i q v claim report,
        let z := decode.symm ⟨i,q,v,claim,report⟩
        let recovered := (routed i q claim).symm ⟨v,report⟩
        z.1.val=recovered.2.1.val ∧ ∀ u : Fin (R+1),
          (z.2 u).2.val=(recovered.2.2 u).val ∧ List.ofFn (z.2 u).1=List.ofFn ((G.jointGuess ib hb sb).symm i u)}

 := by
  intro limit burst room next Route Report routed
  let team := supportedTeam id B limit burst room next
  have membership (y : {ext // PositiveExterior G args pin w ext}) :=
    PinStart.preCallSupport_iff (id := id) U y.val y.property
  let start := supportedTeam_start id B limit burst room next
  let before := PinStart.positivePrefixes U membership team start
  let bare := decoder.bare Route Report routed
  refine ⟨before.trans bare.val,?_⟩
  intro i q v claim r
  let issued := bare.val.symm ⟨i,q,v,claim,r⟩
  have fields := bare.property i q v claim r
  exact ⟨(PinStart.positivePrefixes_symm_wire U membership team start issued).trans fields.1,
    fun u => ⟨(PinStart.positivePrefixes_symm_return U membership team start issued u).trans ((fields.2 u).1),
      (PinStart.positivePrefixes_symm_digits U membership team start issued u).trans ((fields.2 u).2)⟩⟩

/-- Reading a supported tuple first forgets the certificate that all teams
can return, then invokes the original pre-call decoder. -/
theorem PreparedHistoryDecoder.supported_apply
    (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth U ib hb sb guess id i ⟨code q,c,claim⟩) ≃
          Σ v : Route q,Report i q v)
    (z : JointBeforeCells (supportedTeam id B limit burst room next)) :
    (decoder.supported limit burst room next Route Report routed).val z =
      (decoder.bare Route Report routed).val
        (PinStart.positivePrefixes U (fun y => PinStart.preCallSupport_iff (id := id) U y.val y.property)
          (supportedTeam id B limit burst room next) (supportedTeam_start id B limit burst room next) z) := rfl

end Support

/-- Recognition on one actual booted team's native preparation decides the
whole published history. The remaining routing inversion works independently
at every valid decoded history, raw pin and proposed subtotal. -/
noncomputable def decodePreparedHistory
    (recognize : ∀ (p : Fields) (z : HeaderExterior L p.bits) (u : Fin (R+1))
      (node : BootedPinStart gen G pub reg args pin z.val u), node.start.Prefix id → ∃ q, code q=p.profile) :
    PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B := by
  constructor
  intro Route Report routed
  have accepted (raw : Fin d → Bool) (p : Fields) (run : ParsedPreCall G args pin L fixed hw size base fit
      headerWidth U ib hb sb guess id raw p) : ∃ q, code q=p.profile := by
    let headers := positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
    let y := headers.symm ⟨p,run.1⟩
    let node := B y 0
    exact recognize p run.1 0 node ⟨(G.jointGuess ib hb sb).symm raw 0,run.2 0⟩
  refine ⟨jointPreparedFields G args pin L fixed hw size base fit headerWidth U ib hb sb guess code accepted routed,?_⟩
  intro i q v claim report
  let prep := jointPreparedFields G args pin L fixed hw size base fit headerWidth U ib hb sb guess code accepted routed
  let z := prep.symm ⟨i,q,v,claim,report⟩
  have row := jointPreparedFields_symm_wire G args pin L fixed hw size base fit headerWidth U ib hb sb guess
    code accepted routed i q v claim report
  refine ⟨row,fun u => ⟨jointPreparedFields_symm_return G args pin L fixed hw size base fit headerWidth U ib hb sb
    guess code accepted routed i q v claim report u,?_⟩⟩
  have digits := jointPreparedFields_symm_pin G args pin L fixed hw size base fit headerWidth U ib hb sb guess
    code accepted routed i q v claim report u
  exact congrArg List.ofFn digits

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBootedProfilePublication
section
/-! # Signed placement and directory outputs of a particular booted physical pin -/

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
    (postPin : Bank w) (pinMem : Memory w) (preRegs : Bank w) (prePlace : Memory w) (usedPin profCost : ℕ)

local notation "B" => a.operands u slot packet
local notation "loc" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
local notation "controlBase" => controlsBase origin task.cube.cables task.cube.cells dir.entries (dir.teams*dir.sites)
local notation3 (prettyPrint := false) "sc" => Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)
local notation "sw" => Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
local notation "si" => reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)

set_option maxRecDepth 5500
set_option maxHeartbeats 2200000

/-- A returned placement followed by the directory writer, at the same pin
and geometry memory. The receipts carry the real routing and label tables. -/
def PublishedPin : Prop :=
    ∃ (epoch : Returns epochPlacement pub mac postPin pinMem)
      (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
      (mid lastMem : Memory w),
      let pp := Directory.ISA.placement (readings mid) (loc).raw
      let lp := Directory.ISA.placement (readings mid) (tabs).livePairs
      let rows := dir.directory pp lp
      let lab := LabelIndex.layout a.frame (readings lastMem)
      epoch.val.2.2=mid ∧ published.val.2.2=lastMem ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧ published.val.1.flatMap TeamRAM.Event.choices=[] ∧
      usedPin+traceCost epoch.val.1+traceCost published.val.1 ≤
        profCost+deliveryScanTicks dir.entries dir.teams dir.sites ∧
      lastMem=Directory.ISA.publish mid a.frame a.next rows ∧ (loc).Fits w (readings prePlace) ∧
      (loc).Image (readings prePlace) dir.entries (readings mid) ∧
      ProfileRouteInputs fields f pub (Pins.extendGuess v) lastMem ∧ BootPins pub f packet.extension hdr lastMem ∧
      fields.header.length=(pub 0).val ∧ (∀ count,TablePointers (task.cube.table a.frame count) (readings lastMem)) ∧
      (∃ writer : SlottedWriter task.cube dir pp lp (B).layout pub mid a.next (Sum.elim sc (cell ∘ original))
        (numbered si) (Sum.elim sw (fun _ => dir.description)), ∀ key,
        writer.placement.key key = key.elim Sum.inr (fun j => Sum.inl (Sum.inl (suppliedPort N cell (live j))))) ∧
      (∃ (count : lab.cells=task.cube.cells) (ep : Endpoints lab (readings lastMem))
        (edges : N.CrossingEdge cell ↪ Fin lab.cableCount) (del : Fin rows.length ≃ Fin lab.deliveryCount)
        (recv : Fin rows.length → Fin task.cube.cells), (∀ i,(recv i).val=rows[i.val].cell) ∧
        RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables lab (readings lastMem) ep)
          (finCongr count.symm) (edges.sumMap del.toEmbedding)) ∧
      ∃ scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac preRegs prePlace,
        scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks dir.entries dir.teams dir.sites

section Physical

variable {R r t link inner n : ℕ} {Edge : Type} {gen : Fragment CellMacro.Generator.IO}
    {G : Wiring R r t d link inner n Edge} {pubs : Fin (R+1) → Arg → Word w}
    {registers : Fin (R+1) → RoutingISA.Bank w} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin d → Bool} {wire : Exterior R r link → Bool} {teamID : Fin (R+1)}
    (run : BootedPinStart gen G pubs registers args pin wire teamID)
local notation3 (prettyPrint := false) "mac₀" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
local notation3 (prettyPrint := false) "lib" => install gen n mac₀
local notation3 (prettyPrint := false) "L₀" => G.pinLayout teamID (args teamID).ibase (args teamID).hbase (args teamID).starbase
local notation3 (prettyPrint := false) "f₀" => G.transferFrame teamID (args teamID).header (args teamID).dst
local notation3 (prettyPrint := false) "F₀" => G.processorFields teamID pin wire (args teamID).ibase (args teamID).hbase (args teamID).starbase
local notation3 (prettyPrint := false) "initial" => processorMemory F₀ w
local notation3 (prettyPrint := false) "pubs₀" => pubs teamID
local notation3 (prettyPrint := false) "bank₀" => registers teamID
variable {s k b depth : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c, (F.cells c).val=c.val)
    (wireFit : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^b)
    (liveWidth : ∀ j,bits (live j)=dir.block)
    (other : Arg → Word w) (old : Fin 81 → Word w) (extent raw team subtotalWidth fresh reserve gates outputs width off ell : ℕ)
    (A : AdviceLayout) (guess : Fin (G.pinLayout teamID (args teamID).ibase (args teamID).hbase (args teamID).starbase).guessWidth → Bool)
include net ids wireFit liveWidth in
/-- The concrete boot dictionary authenticates the pin of the geometry
run. All 28 emitted signed controls are available on that same memory. -/
theorem booted_profile_publication {o time : ℕ} {words : Fin o → ℕ}
    (paths : ProfilePaths (withStartup pinGeometry) (L₀).guessWidth pubs₀ lib bank₀ initial True time origin words
      (BootResidence (F:=fields) a u slot packet f₀ A pubs₀ lib hdr initial bank₀))
    (images : ∀ ret : Returns (withStartup pinGeometry) pubs₀ lib bank₀ initial,
      Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings ret.val.2.2) ∧
        ∀ i : Fin 28, readings ret.val.2.2 (controlBase+i.val)=task.controls i.val)
    (pubEq : pubs₀=(B).bank (core (withDemandBase (task.routeBank a.frame other) a.next) origin task.cube.cables task.cube.cells))
    (installed : packet.extension=signedProfileExtension task old dir origin task.cube.cables task.cube.cells
      raw team subtotalWidth fresh reserve gates outputs width off ell)
    (fits : (B).Fits w) (room : task.cube.stop<2^w) (widthOne : 1<2^w) (hk : k≤b) (hw : b≤w)
    (cells : 0<task.cube.cells) (cellsFit : task.cube.cells≤2^w)
    (span : a.next+7*dir.candidates≤origin) (rawRoom : a.next+7*dir.candidates≤task.cube.header.header)
    (dt : dir.teams=a.teams) (dp : dir.processors=a.processors) (dl : dir.literal=a.literal) (ll : dir.link=a.link)
    (fieldsPos : 0<dir.fields) (two : dir.fields≤2) (teamsPos : 0<dir.teams)
    (procs : dir.processors≤dir.sites) (entries : dir.entries≤dir.teams*dir.sites)
    (payload : dir.entries*dir.description≤dir.teams*dir.processors*(dir.literal/2))
    (bounded : dir.DestinationBounds)
    (localRoom : ∀ c, suppliedSize N cell c+gap+(∑ j,if cell (original j)=c then dir.description else 0) ≤ task.cube.cellStride)
    (globalRoom : ∀ c, suppliedSize N cell c+gap+dir.entries*dir.description≤extent)
    (ctrl : controlBase+8<2^w) (wordRoom : Directory.ISA.wordBound (Directory.ISA.placementBound dir (loc).raw (tabs).livePairs extent)<2^w)
    (dst : (f₀).dst=a.broadcastBase) (length : hdr.length=a.header) (gap₀ : task.controls 8=gap) :
    ∃ ret : Returns (withStartup pinGeometry) pubs₀ lib bank₀ initial,
      ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn guess ∧ traceCost ret.val.1≤time ∧
      BootResidence (F:=fields) a u slot packet f₀ A pubs₀ lib hdr initial bank₀ guess ret.val.2.2 ∧
      (∀ i : Fin 28, readings ret.val.2.2 (controlBase+i.val)=task.controls i.val) ∧
      PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f₀ hdr fields pubs₀ lib
        guess (run.pins guess).val.2.1 (run.pins guess).val.2.2 ret.val.2.1 ret.val.2.2
        (run.used+traceCost (run.pins guess).val.1) (traceCost ret.val.1) := by
  obtain ⟨profile,eff⟩ := paths.outputs trivial
  let ret := profile guess
  have read := paths.memory ret guess (eff guess).1
  obtain ⟨img,controls⟩ := images ret
  have gapRead := (controls ⟨8,by decide⟩).trans gap₀
  have boot := run.boot
  rw [siteLibrary_installed gen n] at boot
  refine ⟨ret,(eff guess).1,(eff guess).2.1,read,controls,?_⟩
  exact signed_profile_publication task dir N cell aux siteID edgeID portID F x net ids wireFit original live liveWidth
    a u slot packet other old origin gap extent raw team subtotalWidth fresh reserve gates outputs width off ell
    boot run.stable run.positive run.pins (fun v => (run.outputs v).1) profile (fun v => (eff v).1) guess
    pubEq installed fits room widthOne hk hw cells cellsFit span rawRoom dt dp dl ll fieldsPos two teamsPos procs
    entries payload bounded localRoom globalRoom ctrl wordRoom dst length fields read img gapRead

end Physical
end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDecodedPrefixOwnership
section
/-! # Recovering every native prefix from the prepared history decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CellMacro.Generator BorderVNP.Cube
variable {R n w axes box lanes choices symbols : ℕ} {X : Type}
    {id : TableEntry axes box lanes choices symbols → ℕ} {gen : Fragment IO}
    (U : X → Fin (R+1) → PinStart gen n w)

private theorem prefix_ext {S : PinStart gen n w} {a b : S.Prefix id}
    (pins : List.ofFn a.1=List.ofFn b.1) (returns : a.2.val=b.2.val) : a=b := by
  obtain ⟨i,v⟩ := a
  obtain ⟨j,z⟩ := b
  obtain rfl : i=j := List.ofFn_injective pins
  exact congrArg (Sigma.mk i) (Subtype.ext returns)

/-- The exterior, raw pin word and chronological machine return determine the whole native prefix tuple. -/
theorem joint_prefix_ext {a b : Σ x : X,(u : Fin (R+1)) → (U x u).Prefix id}
    (wire : a.1=b.1) (pins : ∀ u, List.ofFn (a.2 u).1=List.ofFn (b.2 u).1)
    (returns : ∀ u, (a.2 u).2.val=(b.2 u).2.val) : a=b := by
  obtain ⟨x,p⟩ := a
  obtain ⟨y,t⟩ := b
  change x=y at wire
  subst y
  apply congrArg (Sigma.mk x)
  exact funext fun u => prefix_ext (pins u) (returns u)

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

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)

/-- Restore the actual entire native tuple underlying a decoded history. The same exterior and each
team's actual pin and full chronological return are retained. This lets predicates on the complete
owned visit and all subsequent report stages use the returned source tuple directly. -/
theorem PreparedHistoryDecoder.bare_restored (i : Fin d → Bool) (q : Hist) (v : Route q)
    (claim : Fin ((R+1)*dim*tally) → Bool) (rows : Report i q v) :
    let source := (routed i q claim).symm ⟨v,rows⟩
    let x := (headers).symm ⟨(⟨code q,source.1,claim⟩ : Fields),source.2.1⟩
    let actual := fun u => (⟨(G.jointGuess ib hb sb).symm i u, source.2.2 u⟩ : (B x u).start.Prefix id)
    (decoder.bare Route Report routed).val.symm ⟨i,q,v,claim,rows⟩ = ⟨x,actual⟩ := by
  intro source x actual
  have h := (decoder.bare Route Report routed).property i q v claim rows
  apply PinStart.joint_prefix_ext (id:=id) U
  · exact Subtype.ext h.1
  · exact fun u => (h.2 u).2
  · exact fun u => (h.2 u).1

/-- Forgetting support on the restored tuple gives precisely the complete physical bare return
at the same decoded fields, on every team simultaneously. -/
theorem PreparedHistoryDecoder.supported_bare_symm
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (f : PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report) :
    let P := PinStart.positivePrefixes U (fun y => PinStart.preCallSupport_iff (id:=id) U y.val y.property)
      (supportedTeam id B limit burst room next) (supportedTeam_start id B limit burst room next)
    P ((decoder.supported limit burst room next Route Report routed).val.symm f) =
      (decoder.bare Route Report routed).val.symm f := by
  intro P
  apply (decoder.bare Route Report routed).val.injective
  rw [Equiv.apply_symm_apply]
  exact (decoder.supported_apply limit burst room next routed _).symm.trans (Equiv.apply_symm_apply _ f)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedPrefixInputs
section
/-! # Issued physical inputs on every bare and supported native tuple -/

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

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val

/-- Reindex a physical receipt from each original issued report tuple to all
chronological pre-call tuples. The dependent carrier may refer to the team
states, returned RAM, complete report tape and any source produced there. -/
noncomputable def PreparedHistoryDecoder.issuedInputs (Data : Bare → Sort*)
    (assembled : ∀ f : Issued, Data ((decode).symm f)) (z : Bare) : Data z :=
  (Equiv.piCongrLeft' Data decode).symm assembled z

/-- The construction retains the source value and its dependent physical
witnesses at the exact inverse image of the issued fields. -/
theorem PreparedHistoryDecoder.issuedInputs_symm (Data : Bare → Sort*)
    (assembled : ∀ f : Issued, Data ((decode).symm f)) (f : Issued) :
    decoder.issuedInputs routed Data assembled ((decode).symm f)=assembled f :=
  congrFun ((Equiv.piCongrLeft' Data decode).apply_symm_apply assembled) f

variable (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun x u => (B x u).start) id ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)) node.start.bank node.memory node.pins node.used limit)
local notation3 (prettyPrint := false) "forget" =>
  PinStart.positivePrefixes U (fun x => PinStart.preCallSupport_iff (id:=id) U x.val x.property)
    (supportedTeam id B limit burst privateSize next) (supportedTeam_start id B limit burst privateSize next)
local notation3 (prettyPrint := false) "rest" f =>
  (decoder.supported limit burst privateSize next Route Report routed).val.symm f

/-- The same physical construction on the supported team tuple agrees with the
bare source even when its dependent state or ownership table varies with the
returned pins and report guesses. -/
theorem PreparedHistoryDecoder.issuedInputs_supported (Data : Bare → Type*)
    (assembled : ∀ f : Issued, Data ((decode).symm f)) (f : Issued) :
    (⟨forget (rest f),decoder.issuedInputs routed Data assembled (forget (rest f))⟩ : Sigma Data) =
      ⟨(decode).symm f,assembled f⟩ := by
  rw [PreparedHistoryDecoder.supported_bare_symm gen id G pub reg pin L headerWidth code args fixed hw size base fit B routed decoder limit burst privateSize next f]
  exact congrArg (Sigma.mk ((decode).symm f)) (decoder.issuedInputs_symm routed Data assembled f)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenHeaderTransport
section
/-! # Transporting a published profile to its emitted header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots GeometryAdvice
open Packing RoutingOutputs Crossing CellMacro.Generator RoutingISA.CompactMachine

/-- The profile paths and their pin publication survive the identification of the parsed
header with its emitted spelling, on the same hardware, memories and clocks. -/
theorem published_return_at_header {D p w d g o : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {task : SignedTaskArena.Layout} {dir : Directory.Layout} {N : Network D P bits}
    {cell : N.Site → Fin task.cube.cells} {edgeID : N.Edge ↪ Fin task.cube.cables} {portID : P ↪ Fin p}
    {original : Fin dir.entries → N.Site} {live : (Fin dir.teams × Fin dir.sites) ↪ P}
    {a : StartupArena} {u : Fin a.teams} {slot : ℕ} {packet : ReferencePacket w d} {origin gap : ℕ}
    {f : BroadcastFrame} {adv : AdviceLayout} {fields : Pins.ProcessorFields (a.operands u slot packet).layout}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {v : Fin g → Bool}
    {bank postPin preRegs : Bank w} {initial pinMem prePlace : Memory w} {time dest usedPin profCost : ℕ}
    {words : Fin o → ℕ} {old new : List Bool} (same : old = new)
    (paths : ProfilePaths (withStartup pinGeometry) g pub mac bank initial True time dest words
      (BootResidence (F := fields) a u slot packet f adv pub mac old initial bank))
    (published : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f old fields
      pub mac v postPin pinMem preRegs prePlace usedPin profCost) :
    ProfilePaths (withStartup pinGeometry) g pub mac bank initial True time dest words
      (BootResidence (F := fields) a u slot packet f adv pub mac new initial bank) ∧
    PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f new fields
      pub mac v postPin pinMem preRegs prePlace usedPin profCost := by
  cases same
  exact ⟨paths, published⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedIssuedInputs
section
/-! # Native sources on the actual restored broadcast, pins and reports -/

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

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val


/-- Original complete tuple from the routed report inverse. In particular the
public bank, register file and final report memory of each team are those of
the actual pinned return. -/
noncomputable def routedBareTuple (f : Issued) : Bare :=
  let i := f.1
  let q := f.2.1
  let v := f.2.2.1
  let claim := f.2.2.2.1
  let rows := f.2.2.2.2
  let source := (routed i q claim).symm ⟨v,rows⟩
  let x := (headers).symm ⟨(⟨code q,source.1,claim⟩ : Fields),source.2.1⟩
  ⟨x,fun u => ⟨(G.jointGuess ib hb sb).symm i u,source.2.2 u⟩⟩

/-- Rewrite the bare decoder inverse to the original physical return even
when the cell directories and their dependent witnesses vary with history. -/
theorem PreparedHistoryDecoder.bare_eq_routed (f : Issued) :
    (decode).symm f = routedBareTuple routed f := by
  rcases f with ⟨i,q,v,claim,reports⟩
  exact PreparedHistoryDecoder.bare_restored gen id G pub reg pin L headerWidth code args fixed hw size base fit B routed decoder i q v claim reports

/-- Read every issued field from the same bare tuple and use the actual
native routed returns as the definitional inverse. -/
noncomputable def PreparedHistoryDecoder.issuedEquiv : Bare ≃ Issued where
  toFun := decode
  invFun := routedBareTuple routed
  left_inv z := (decoder.bare_eq_routed routed ((decode) z)).symm.trans ((decode).symm_apply_apply z)
  right_inv f := (congrArg (decode) (decoder.bare_eq_routed routed f).symm).trans ((decode).apply_symm_apply f)

/-- Assemble native input data on each source tuple, before any team crosses
into a private cell. This covers fields as well as ownership receipts whose
types mention the actual final RAM. -/
noncomputable def PreparedHistoryDecoder.issuedNative (Data : Bare → Sort*)
    (build : ∀ f : Issued, Data (routedBareTuple routed f)) (z : Bare) : Data z :=
  (Equiv.piCongrLeft' Data (decoder.issuedEquiv routed)).symm build z

/-- Reading the recovered tuple returns exactly the physical source payload. -/
theorem PreparedHistoryDecoder.issuedNative_routed (Data : Bare → Sort*)
    (build : ∀ f : Issued, Data (routedBareTuple routed f)) (f : Issued) :
    decoder.issuedNative routed Data build (routedBareTuple routed f) = build f :=
  congrFun ((Equiv.piCongrLeft' Data (decoder.issuedEquiv routed)).apply_symm_apply build) f

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Fused.W0105
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalTimedSiteColumns
section
/-! # All live reader columns on the single sewn startup and its real clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamScales TeamSite
open Branch Crossing MvPolynomial TeamContraction TeamContraction.ProcessorSlots
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {common : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch common} [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
variable {R r mult tally w pins e m g : ℕ} {Q Γ : Type} [Fintype Q] {α ξ : ℝ}
variable (reader : ChosenReader chart (R+1) r mult tally w pins)
variable (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
local notation "P" => Code.program (withStartup eval)
local notation "physical" => TimedProcessor.machine P lib mark
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pins
local notation "l" => link ξ (R+1) (k+1)
local notation "a" => freeWidth physical α 32 64 r w (k+1)
local notation "off" => adviceOffsetWith physical r 32 64 w (k+1)
variable (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark) ((withStartup eval).slots+1) 64 32 α ξ r (k+1) R w e)
variable (L : Routing.WireLayout (R+1) r (link ξ (R+1) (k+1)))
local notation "arena" => reader.startupArenaWith (n:=(k+1)) (reg:=64) physical a l L.header
variable (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word w)
local notation "place" => fun u : Fin (R+1) => ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "pack" => fun u : Fin (R+1) => reader.packetAt (place u)
variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)


open CellEntries ResiduePins ResidueIndex ResidueBox

local notation "pdim" => pairedTableParameters (k+1) s
local notation3 (prettyPrint := false) "live" j => (boxPinCodec pdim reader.rankFits reader.boxFits).encode j
local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros lib ((k+1)^25+1)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
/-- Split every reader column into its unit and positive branches on the very
same installed field packet. The real boot fits its native cutoffs, and every
exterior rejected by a team header check has zero joint positive contribution.
The remaining-index expression uses exactly the sewn parse tape. -/
theorem ChosenReader.jointSiteColumns (modes : AllocatedPacketModes eval lib mark geo L.header reader.packetBitCount pack)
    (ready : AllocatedPacketReady eval lib mark geo L.header reader.packetBitCount pack)
    (rejects : AllocatedPacketRejects eval lib mark geo L.header reader.packetBitCount pack)
    (extra : Fin (R+1) → Arg → Word w) (regs : Fin (R+1) → Bank w)
    (advice : Fin (R+1) → Fin r → Bool) (free : Fin (R+1) → Fin r → Fin a → Bool) :
    let S := TimedProcessor.scaleData P lib mark geo extra regs advice free
    let T := reader.startupSitesWith physical P S place geo.fits D boot geom bootBits geomBits strings L.header
    let G := SewnTape.wiring (k:=k) (regs:=64) (w:=w) (ec:=e) (width:=w+1) physical geo.fits
      (T.enrichedFree physical P (k+1) e l) indexWidth
    let args := fun u => (arena).unitAddresses off (pack u)
    (∀ u, let ad := args u
      ad.Fitted G u (pack u) (T.publicWords u) off ∧
      packetUnitBudget ad.advice.count w (G.transferFrame u ad.header ad.dst)
        (G.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ T.limit.val) ∧
    ∀ j : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin pdim) (chart.pinRadius (R+1) r),
      signedContraction G.slot (live j) = (if (live j)=(live reader.star) then 1 else 0)+
        ∑ ext, ∏ u, positiveMaskedNativeValue G eval mac T.publicWords T.registers args (live j)
          T.limit.val T.burst.val ((k+1)^25) ext u ∧
      ∀ ext, ¬ PositiveExterior G args (live j) w ext →
        (∏ u, positiveMaskedNativeValue G eval mac T.publicWords T.registers args (live j)
          T.limit.val T.burst.val ((k+1)^25) ext u)=0 := by
  intro S T G args
  have ok := reader.sewn_startup_checks eval lib mark geo L valuation entry totals extension D boot geom bootBits
    geomBits strings ready rejects extra regs advice free
  refine ⟨ok.1,fun j => ⟨?_,ok.2 (live j)⟩⟩
  exact reader.sewn_startup_modes eval lib mark geo L valuation entry totals extension D boot geom bootBits geomBits
    strings modes extra regs advice free (live j)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPhysicalSparseReportRead
section
/-! # Identifying the signed report recovered by the native sparse packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation CellSparse CellSparse.Packet


/-- Decode an arbitrary actual sparse-report return at its native ordinal.
Both the counters and the raw digits refer to this very returning state. -/
theorem returned_report_binding {w description : ℕ} {l : ReportLayout}
    {cs : List (ReportCell l)} {q : ReportCursor} {pub : Arg → Word w} {m : Memory w}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    (alloc : ReportAllocation pre post banks l cs q) (seed : PreparedReportInput pub m cs q description)
    {mac : TeamOpcode.Macros w 8} {s : Bank w} (r : Returns prepareCellReports pub mac s m) :
    let rows := ((assignedReportReturnEquiv seed mac s).symm r).val
    ∀ i : Fin rows.length, rows[i.val].BindingReadback
      ((rows.take i.val).foldl (fun a c => c.after a) q) (readings r.val.2.2) := by
  intro rows i
  have actual := assignedReportReturn_bindingReadback alloc seed mac s ((assignedReportReturnEquiv seed mac s).symm r) i
  rwa [Equiv.apply_symm_apply] at actual

/-- On a shared returned report RAM, the sparse cell's entire physical
suffix is the sampled count and use string, including unused zero digits. -/
theorem ReportCell.BindingReadback.sparseTail {w : ℕ} {mem : Memory w} {l : ReportLayout}
    {report : ReportCell l} {cursor : ReportCursor}
    (readback : report.BindingReadback cursor (readings mem))
    {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {data : ℕ → ℕ → Bool} {i : ℕ}
    (c : FragmentRows.SparseCell a f mem data i) (global : c.number.val=report.number)
    (tailBase : a.before.tailWidths=l.tailWidths)
    (bank : readings mem (f.host.cells+2*c.number.val+1)=report.external)
    (supply : readings mem (f.supplied+c.number.val)=report.supplied) : c.tail=report.bits := by
  have len := c.tailLength
  rw [tailBase,global,readback.width] at len
  have same : c.tail.length=report.bits.length := len.symm.trans report.bits_length.symm
  apply List.ext_getElem same
  intro j hj hj'
  have observed := readback.bits ⟨j,by simpa using hj'⟩
  have physical := c.reports j hj
  rw [bank,supply] at physical
  rw [List.getElem_map] at observed
  have flags : c.tail[j].toNat=report.bits[j].toNat := physical.symm.trans observed
  cases h : c.tail[j] <;> cases h' : report.bits[j] <;> simp_all

/-- Recover the binding rows from the native supplement source and its two
published counters. The decoder uses only the builder's input memory. -/
def readBindingRows (mem : ℕ → ℕ) (supp ctr : ℕ) : List Record :=
  let fields := List.ofFn (fun j : Fin (mem (ctr+1)) => mem (supp+j.val))
  ((list readRecord (mem ctr :: fields)).map Prod.fst).getD []

/-- Read the actual source record sequence before the task builder splices
it onto a private directory. No prior decoded record sequence is required. -/
theorem ReportCell.SupplementStored.readBindingRows {l : ReportLayout} {c : ReportCell l}
    {q : ReportCursor} {mem : ℕ → ℕ} (stored : c.SupplementStored q mem) :
    readBindingRows mem (l.supplement+c.number*l.supplementStride) (l.counters+2*c.number) =
      bindingRows c.bundles (c.localStart q) := by
  let rs := bindingRows c.bundles (c.localStart q)
  obtain ⟨resident,recordCount,wordCount⟩ := stored
  have fields : List.ofFn (fun j : Fin (mem (l.counters+2*c.number+1)) =>
      mem (l.supplement+c.number*l.supplementStride+j.val)) = rs.flatMap record := by
    apply List.ext_getElem (by simpa only [List.length_ofFn] using wordCount)
    intro j hj hr
    rw [List.getElem_ofFn]
    exact resident ⟨j,hr⟩
  have parsed : list readRecord (rs.length :: rs.flatMap record) = some (rs,[]) := by
    simpa only [fieldList,List.append_nil] using list_append record readRecord record_append rs []
  change DiagonalTallyCellReports.readBindingRows _ _ _=rs
  unfold DiagonalTallyCellReports.readBindingRows
  rw [fields,recordCount]
  change ((list readRecord (rs.length :: rs.flatMap record)).map Prod.fst).getD [] = rs
  rw [parsed]
  rfl

/-- Uniqueness of the variable-length record sequence in the real typed
packet. Actual record and word counts are separate native address fields. -/
private theorem records_eq {xs ys : List Record} (count : xs.length=ys.length)
    (body : xs.flatMap record=ys.flatMap record) : xs=ys := by
  let d (rows : List Record) : Directory := ⟨[],rows,[]⟩
  have equal : words (d xs) 0=words (d ys) 0 := by simp [words,d,fieldList,count,body]
  have decoded := congrArg parse equal
  rw [parse_words,parse_words] at decoded
  exact congrArg (fun p : ℕ × Directory => p.2.records) (Option.some.inj decoded)

/-- The supplement retained through the true argument-building prefix
contains exactly the ordered bindings written by the chosen report. -/
theorem ReportCell.SupplementStored.mergeRows {w table controls i : ℕ} {Slot : Type}
    {o : CellPacket.Supplement.Batch.Owned Slot} {m : Memory w}
    {l : ReportLayout} {c : ReportCell l} {q : ReportCursor}
    (saved : c.SupplementStored q (readings m))
    (merge : Evaluator.ScheduleClock.MergeFields o table controls i m)
    (counter : o.layout.counters=l.counters+2*c.number)
    (source : o.layout.supplement=l.supplement+c.number*l.supplementStride) :
    o.extra=bindingRows c.bundles (c.localStart q) := by
  obtain ⟨bits,rc,wc⟩ := saved
  have count := merge.privateCount
  have len := merge.privateWords
  rw [counter,rc] at count
  rw [counter,wc] at len
  apply records_eq count.symm
  apply List.ext_getElem len.symm
  intro j hj hj'
  have first := merge.original.supp ⟨j,hj⟩
  rw [source] at first
  exact first.symm.trans (bits ⟨j,hj'⟩)

end DiagonalTallyCellReports

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited
open RoutingISA RoutingISA.SparseExterior RoutingISA.CompactMachine Cube.Physical CellSparse
open DiagonalTallyCellReports
open scoped Classical

variable {D R r literalWidth link V g m n entries desc w : ℕ}
variable (arena : SignedTaskArena.Layout) (N : Network D (FreeBlock R V) (fun _ => g))
variable (cell : N.Site → Fin arena.fragments.cells) (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
variable (head base : ℕ) (old returned : Memory w)
local notation "f" => FragmentRows.Layout.fromFrame head (readings returned)
variable (fits : (FragmentRows.Layout.fromFrame head (readings returned)).Fits w (readings returned))
variable (cells : arena.fragments.cells=(FragmentRows.Layout.fromFrame head (readings returned)).cells)
variable (rows : CableRows N cell edgeID portID (FragmentRows.Layout.fromFrame head (readings returned)).host (readings returned))
variable (hg : 0<g) (room : r*(2*literalWidth+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ)
variable (place : LivePlacement N cell edgeID portID lp)
local notation "supplied" => (fun c : ℕ => (readings returned) (FragmentRows.Layout.supplied f+c))
variable (counts : ∀ c, (readings returned) ((FragmentRows.Layout.fromFrame head (readings returned)).supplied+c.val)=suppliedSize N cell c)
variable (privateAfter : ∀ j : Fin entries, (readings returned) ((FragmentRows.Layout.fromFrame head (readings returned)).supplied+(pp j.val).1) ≤ (pp j.val).2)
variable (input : FreePort R r literalWidth → Bool) (ends : Bool → LiveBit N cell → Bool)
local notation "bank" => fillFree hg room input (fun _ => false)
local notation "data" => endData N cell edgeID portID bank ends
local notation "dir" => freeDirectory R r literalWidth link V g entries desc
local notation "published" => readings (Directory.ISA.publish old head base (Packing.Directory.Layout.directory dir pp lp))

include rows place counts privateAfter in
/-- The compact source attached to an actual native cell restores its routed
bank followed by exactly the bits selected by the physical report scan. -/
theorem owned_report_values {ordinal : ℕ} (c : FragmentRows.SparseCell arena f returned data ordinal)
    {l : ReportLayout} (report : ReportCell l) (cursor : ReportCursor)
    (readback : report.BindingReadback cursor (readings returned))
    (global : c.number.val=report.number) (tailBase : arena.before.tailWidths=l.tailWidths)
    (external : (readings returned) ((f).host.cells+2*c.number.val+1)=report.external)
    (width : (readings returned) ((f).supplied+c.number.val)=report.supplied)
    (original : readings old (head+8)=base) (apart : head+9 < base)
    (rowRoom : ((dir).directory pp lp).length < 2^w)
    (words : ∀ i : Fin ((dir).directory pp lp).length, ∀ x ∈ ((dir).directory pp lp)[i.val].words, x<2^w)
    (ptr : (readings returned) (head+8)=published (head+8)) (num : (readings returned) (head+9)=published (head+9))
    (kept : ∀ addr, base ≤ addr → addr < base+7*((dir).directory pp lp).length → (readings returned) addr=published addr) :
    (c.owned (fit:=fits) (cells:=cells)).field.values =
      List.ofFn (Placement.endSupply N cell c.number edgeID portID bank ends) ++ report.bits := by
  have actual := emitted_owned_values (entries:=entries) (desc:=desc) arena N cell edgeID portID head base old (readings returned)
    fits cells rows hg room pp lp place counts privateAfter input ends c.number
    ((readings returned) ((f).host.cells+2*c.number.val+1)) c.tail original apart rowRoom words ptr num kept c.ordered
  exact actual.trans (congrArg (List.append _) (readback.sparseTail c global tailBase external width))

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedSparseCell
section
/-! # Sparse cell launch from the actual returned weighted-use report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation
open scoped Classical

private theorem six_at {l : ReportLayout} (m : ℕ → ℕ) (cs : List (ReportCell l)) (base : ℕ)
    (input : CellPacket.WordsAt m base (cs.flatMap ReportCell.headerWords)) (i : Fin cs.length) :
    CellPacket.WordsAt m (base+6*i.val) cs[i.val].headerWords := by
  induction cs generalizing base with
  | nil => exact i.elim0
  | cons c tail ih =>
    change CellPacket.WordsAt m base (c.headerWords++tail.flatMap ReportCell.headerWords) at input
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using input.left
    · have rest := ih (base+c.headerWords.length) input.right j
      have len : c.headerWords.length=6 := rfl
      simpa only [List.getElem_cons_succ,Fin.val_succ,len,Nat.mul_succ,Nat.add_assoc,
        Nat.add_left_comm,Nat.add_comm] using rest

/-- A genuine report return preserves the initial six-word header of every
owned cell, in its original team-local ordinal. -/
theorem returned_report_header {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)}
    {q : ReportCursor} {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : Bank w}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    (alloc : ReportAllocation pre post banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (input : CellPacket.WordsAt (readings m) l.headers (cs.flatMap ReportCell.headerWords))
    (r : Returns prepareCellReports pub mac s m) (i : Fin cs.length) :
    let rows := (assignedReportReturnEquiv seed mac s).symm r
    CellPacket.WordsAt (readings r.val.2.2) (pre.six+6*i.val)
      (rows.val[i.val]'(i.isLt.trans_eq rows.length.symm)).headerWords := by
  intro rows
  let e := assignedReportReturnEquiv seed mac s
  let tape := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs tape=rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have alloc' : ReportAllocation pre post banks l (cellsOfTape cs tape) q := alloc.tape _ _
  rw [same] at alloc'
  have image := (assignedReportReturnEquiv_spec seed mac s rows).2
  rw [show assignedReportReturnEquiv seed mac s rows=r from e.apply_symm_apply r,prepareWrites_image] at image
  have head := six_at (readings m) cs l.headers input i
  rw [alloc.headers] at head
  have saved := congrArg ReportCell.headerWords (rows.row_eq i)
  rw [ReportCell.withTape_headerWords] at saved
  rw [saved]
  intro j
  have hj : j.val<6 := j.isLt
  have hi := i.isLt.trans_le alloc.owned_le
  have band : pre.merged≤pre.six ∧ pre.six+6*pre.bound.cells≤pre.limit := by
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four]
    omega
  have last : post.start≤post.packed := by
    simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]
    omega
  have frame : l.frame+35<pre.six := by
    have := alloc.frameBefore
    have := alloc.bankBefore
    simp only [BeforeTasks.six,BeforeTasks.four,BeforeTasks.merged,BeforeTasks.counters,
      BeforeTasks.supplement,BeforeTasks.tailWidths]
    omega
  rw [image]
  refine (writes_outside _ _ _ ?_).trans (head j)
  intro z hz
  rw [prepareWrites,List.mem_append] at hz
  rcases hz with yes|yes
  · rcases alloc'.outsideMiddle z yes with lo|upper
    · exact Or.inr (lo.trans (by omega))
    · exact Or.inl (by have := alloc.preBefore; omega)
  · obtain rfl := List.mem_singleton.mp yes
    exact Or.inr (by change l.frame+35+1 ≤ pre.six+6*i.val+j.val; omega)

/-- Construct the original compact sparse row on the scanner's own returned
memory, at its actual global ordinal. Its suffix is chosen by the native
execution. The initial record header supplies both six-word fields. -/
noncomputable def sparseCellOfReportReturn {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)}
    {q : ReportCursor} {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : Bank w}
    (a : SignedTaskArena.Layout) (banks : CellBanks.Layout) (f : FragmentRows.Layout) (data : ℕ → ℕ → Bool)
    (alloc : ReportAllocation a.before a.after banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (input : CellPacket.WordsAt (readings m) l.headers (cs.flatMap ReportCell.headerWords))
    (r : Returns prepareCellReports pub mac s m) (i : Fin cs.length) (c : Fin a.fragments.cells) :
    let mem := r.val.2.2
    let rows := (assignedReportReturnEquiv seed mac s).symm r
    let row := rows.val[i.val]'(i.isLt.trans_eq rows.length.symm)
    c.val=row.number →
    readings mem (f.host.cells+2*c.val+1)=row.external →
    readings mem (f.supplied+c.val)=row.supplied →
    banks.bankStart=a.cube.cellBank → banks.stride=a.cube.cellStride →
    SparseExterior.Ordered row.supplied 0 (Diagonal.ExternalSew.Fragments.spans (f.stream (readings mem)) data c.val) →
    (∀ span ∈ Diagonal.ExternalSew.Fragments.spans (f.stream (readings mem)) data c.val, span.Reads mem) →
    (SparseExterior.encode row.supplied row.bits 0
      (Diagonal.ExternalSew.Fragments.spans (f.stream (readings mem)) data c.val)).length≤a.fragments.stride →
    FragmentRows.SparseCell a f mem data i.val := by
  intro mem rows row num addr width start stride ordered sources extent
  let e := assignedReportReturnEquiv seed mac s
  let tape := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs tape=rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have alloc' : ReportAllocation a.before a.after banks l (cellsOfTape cs tape) q := alloc.tape _ _
  rw [same] at alloc'
  have recv := alloc'.receiving row (List.getElem_mem _)
  have read := returned_report_binding alloc seed r ⟨i.val,i.isLt.trans_eq rows.length.symm⟩
  have six := returned_report_header alloc seed input r i
  refine ⟨c,row.bits,?_,?_,?_,?_,?_,width ▸ ordered,sources,?_,width ▸ extent⟩
  · rw [addr,recv.1,CellBanks.Layout.bank,start,stride,num]
  · rw [width,ReportCell.bits_length,←stride]
    exact recv.2
  · simpa only [Nat.add_zero,ReportCell.headerWords,List.getElem_cons_zero,num] using six ⟨0,(by decide : 0<6)⟩
  · rw [width]
    exact six ⟨2,(by decide : 2<6)⟩
  · rw [←alloc.widths,num,ReportCell.bits_length]
    exact read.width
  · intro j hj
    rw [addr,width]
    change readings mem (row.external+row.supplied+j)=row.bits[j].toNat
    have bits : CellPacket.WordsAt (readings mem) (row.external+row.supplied) (row.bits.map Bool.toNat) := read.bits
    simpa only [List.getElem_map] using bits ⟨j,by simpa using hj⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReportSupplyPreserved
section
/-! # The true input prefix of a receiving cell survives every report store -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation

variable {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}

theorem ReportAllocation.unique_number (alloc : ReportAllocation pre post banks l cs q)
    {c v : ReportCell l} (hc : c∈cs) (hv : v∈cs) (number : c.number=v.number) : c=v := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hv
  obtain ⟨rows,names⟩ := alloc.owned
  have agree : rows i=rows j := Fin.ext ((names i).symm.trans (number.trans (names j)))
  exact congrArg cs.get (rows.injective agree)

private theorem ReportAllocation.before_tail (alloc : ReportAllocation pre post banks l cs q)
    {c v : ReportCell l} (hc : c∈cs) (hv : v∈cs) (j : Fin c.supplied) (s : ReportWrite)
    (writer : s.within (v.external+v.supplied) (v.external+v.supplied+v.tailWidth)) :
    c.external+j.val<s.address ∨ s.address+s.data.length≤c.external+j.val := by
  have jSmall := j.isLt
  obtain ⟨lo,hi⟩ := writer
  rcases lt_trichotomy c.number v.number with earlier|same|later
  · obtain ⟨start,size⟩ := alloc.receiving c hc
    obtain ⟨next,_⟩ := alloc.receiving v hv
    have endLe := Nat.mul_le_mul_right banks.stride earlier
    rw [Nat.succ_mul] at endLe
    simp only [CellBanks.Layout.bank] at start next
    omega
  · obtain rfl := alloc.unique_number hc hv same
    omega
  · obtain ⟨start,size⟩ := alloc.receiving v hv
    obtain ⟨next,_⟩ := alloc.receiving c hc
    have endLe := Nat.mul_le_mul_right banks.stride later
    rw [Nat.succ_mul] at endLe
    simp only [CellBanks.Layout.bank] at start next
    omega

/-- Every counted or weighted use entry is appended after the supplied
bits of its own bank. No other owned cell can overwrite this input range. -/
theorem ReportAllocation.suppliedPrefix (alloc : ReportAllocation pre post banks l cs q)
    (c : ReportCell l) (owned : c∈cs) (j : Fin c.supplied) :
    ∀ s∈prepareWrites cs q, c.external+j.val<s.address ∨ s.address+s.data.length≤c.external+j.val := by
  have ready := (alloc.banksOrdered c owned).1
  rw [alloc.widths] at ready
  change c.external+c.supplied+c.tailWidth ≤ pre.start at ready
  have index := j.isLt
  have bank := (alloc.receiving c owned).1
  have frame := alloc.frameBefore
  have mid : pre.start≤pre.limit := by rw [pre.footprint]; omega
  have packed : post.start≤post.packed ∧ post.packed≤post.refs ∧ post.refs≤post.descriptors := by
    simp only [AfterTasks.descriptors,AfterTasks.refs,AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,
      AfterTasks.lookupRows]
    omega
  intro z hz
  rw [prepareWrites,List.mem_append] at hz
  rcases hz with body|last
  · rcases cellWrites_range cs q z body with stream|⟨v,hv,cell⟩
    · simp only [cursorRange,ReportWrite.within,alloc.initial] at stream
      left
      have := alloc.preBefore
      omega
    · simp only [cellRange] at cell
      rcases cell with supp|counters|width|tail
      · left
        have low := supp.1
        rw [alloc.supplement] at low
        simp only [BeforeTasks.supplement,BeforeTasks.tailWidths] at low
        omega
      · left
        have low := counters.1
        rw [alloc.counters] at low
        simp only [BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths] at low
        omega
      · left
        have low := width.1
        rw [alloc.widths] at low
        change pre.start+v.number≤z.address at low
        omega
      · exact alloc.before_tail owned hv j z tail
  · obtain rfl := List.mem_singleton.mp last
    right
    change l.frame+35+1≤c.external+j.val
    simp only [CellBanks.Layout.bank] at bank
    omega

/-- On any returning report path, all originally supplied values in an
owned cell are exactly the words in memory before sampling its report. -/
theorem returned_report_supply {w description : ℕ} {pub : Arg → Word w} {m : Memory w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub m cs q description) (r : Returns prepareCellReports pub mac s m)
    (i : Fin cs.length) (j : Fin cs[i.val].supplied) :
    readings r.val.2.2 (cs[i.val].external+j.val)=readings m (cs[i.val].external+j.val) := by
  let e := assignedReportReturnEquiv seed mac s
  let rows := e.symm r
  let tape := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs tape=rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have newAlloc : ReportAllocation pre post banks l rows.val q := same ▸ alloc.tape _ _
  let i' : Fin rows.val.length := Fin.cast rows.length.symm i
  let row := rows.val[i'.val]
  have addr := congrArg ReportCell.external (rows.row_eq i)
  change row.external=cs[i.val].external at addr
  have size := congrArg ReportCell.supplied (rows.row_eq i)
  change row.supplied=cs[i.val].supplied at size
  have image := (assignedReportReturnEquiv_spec seed mac s rows).2
  rw [show assignedReportReturnEquiv seed mac s rows=r from e.apply_symm_apply r,prepareWrites_image] at image
  rw [image,←addr]
  exact writes_outside _ _ _ (newAlloc.suppliedPrefix row (List.getElem_mem _) (j.cast size.symm))

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedHostSupply
section
/-! # The scattered endpoint and free-literal words after the signed report scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube DiagonalTallyCellReports DiagonalTallyAllocation
open FiniteEvaluator CompactMachine

/-- The public controls and the actual report scanner after an owned return. The
returned report may serve a fit proof before its sparse argument writer is run. -/
structure ReportsThrough {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) where
  /-- The host copies and public cell controls start at the returning owned registers and memory. -/
  controls : Returns SignedPrep.controls pub mac s m
  /-- The cell report scanner starts from that actual control return. -/
  reports : Returns prepareCellReports pub mac controls.val.2.1 controls.val.2.2

variable {w description : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (V : ReportsThrough pub mac s m) {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

/-- Every supplied source word remains exactly the one copied by the
host from its selected packet or singleton. This compares the actual
intermediate host image with the actual memory after both later blocks. -/
theorem ReportsThrough.report_host_word (a : CubeArena.Layout) (H : OpenSuffix.Inputs)
    (ready : OpenSuffix.Ready H (pub 0).val (readings m) w)
    (placed : OpenSuffix.Placement H a pre (pub 0).val (readings m))
    (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (i : Fin cs.length) (j : Fin cs[i.val].supplied) :
    readings V.reports.val.2.2 (cs[i.val].external+j.val) =
      OpenSuffix.hostImage (pub 0).val (readings m) (cs[i.val].external+j.val) := by
  rw [returned_report_supply alloc seed V.reports i j]
  have member : cs[i.val]∈cs := List.getElem_mem _
  have low := (alloc.banksOrdered cs[i.val] member).1
  rw [alloc.widths] at low
  change cs[i.val].external+cs[i.val].supplied+cs[i.val].tailWidth≤pre.start at low
  have below : cs[i.val].external+j.val<pre.start := by have bound := j.isLt; omega
  have window : pre.start ≤ pre.four ∧ pre.start≤pre.six ∧ pre.start≤pre.ranges ∧ pre.start≤pre.bundleTable := by
    simp only [BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four,
      BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]
    omega
  apply HostScatter.read_host_after_controls H ready V.controls.property
  · exact Or.inl (below.trans_le (placed.ranges ▸ window.2.2.1))
  · exact Or.inl (below.trans_le (placed.bundles ▸ window.2.2.2))
  · rw [CellControlRows.Layout.outputs,placed.four,placed.six,ready.controlBase,seed.framePointer]
    have frame := alloc.frameBefore
    have bank := (alloc.receiving cs[i.val] member).1
    simp only [CellBanks.Layout.bank] at bank
    omega


/-- Discard the argument return from an already completed signed visit. -/
def Visits.throughReports {n b h copies symbols : ℕ} {id : TableEntry n b h copies symbols → ℕ}
    (V : Visits id pub mac s m) : ReportsThrough pub mac V.owned.val.2.1 V.owned.val.2.2 :=
  ⟨V.controls,V.reports⟩

variable {n b h copies symbols : ℕ} {id : TableEntry n b h copies symbols → ℕ}
    (visit : Visits id pub mac s m)

/-- Every supplied source word remains exactly the one copied by the
host from its selected packet or singleton. This compares the actual
intermediate host image with the actual memory after both later blocks. -/
theorem Visits.report_host_word (a : CubeArena.Layout) (H : OpenSuffix.Inputs)
    (ready : OpenSuffix.Ready H (pub 0).val (readings visit.owned.val.2.2) w)
    (placed : OpenSuffix.Placement H a pre (pub 0).val (readings visit.owned.val.2.2))
    (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub visit.controls.val.2.2 cs q description)
    (i : Fin cs.length) (j : Fin cs[i.val].supplied) :
    readings visit.reports.val.2.2 (cs[i.val].external+j.val) =
      OpenSuffix.hostImage (pub 0).val (readings visit.owned.val.2.2) (cs[i.val].external+j.val) := by
  exact visit.throughReports.report_host_word a H ready placed alloc seed i j

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedSparseCell
section
/-! # Source intervals of the sparse call on a published signed report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited
open RoutingISA RoutingISA.SparseExterior RoutingISA.CompactMachine Cube.Physical
open scoped Classical

variable {D R r literalWidth link V g m C entries desc w : ℕ}
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m)
    (head base : ℕ) (old returned : Memory w) (actual : Fin C → Memory w)
    (hg : 0<g) (room : r*(2*literalWidth+R*link) ≤ V*g)
    (pp lp : ℕ → ℕ × ℕ) (origin stride : ℕ)
    (place : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)
    (input : FreePort R r literalWidth → Bool) (ends : Bool → LiveBit N cell → Bool)
local notation3 (prettyPrint := false) "mem" => readings returned
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings returned)
local notation3 (prettyPrint := false) "supplied" => fun c : ℕ => (readings returned) ((f).supplied+c)
local notation3 (prettyPrint := false) "bank" => fillFree hg room input (fun _ => false)
local notation3 (prettyPrint := false) "data" => endData N cell edgeID finProdFinEquiv.toEmbedding bank ends
local notation3 (prettyPrint := false) "dir" => freeDirectory R r literalWidth link V g entries desc
local notation3 (prettyPrint := false) "published" =>
  readings (Directory.ISA.publish old head base (Packing.Directory.Layout.directory dir pp lp))

include place in
/-- The actual sparse emitter reads pairwise ordered logical intervals and their
true physical payloads at the selected recipient. The encoded-word bound uses
their actual span count, occupied bit count, and the report's literal tail. -/
theorem published_report_spans (c : Fin C) (tail : List Bool)
    (rows : CableRows N cell edgeID finProdFinEquiv.toEmbedding (f).host mem)
    (counts : ∀ v : Fin C, supplied v.val=suppliedSize N cell v)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (bases : ∀ v : Fin C, mem ((f).host.cells+2*v.val+1)=origin+v.val*stride)
    (read : SourceWords N cell edgeID finProdFinEquiv.toEmbedding hg room lp origin stride input ends
      (fun v => readings (actual v)))
    (original : readings old (head+8)=base) (apart : head+9<base)
    (length : ((dir).directory pp lp).length<2^w)
    (words : ∀ i : Fin ((dir).directory pp lp).length, ∀ x∈((dir).directory pp lp)[i.val].words, x<2^w)
    (ptr : mem (head+8)=published (head+8)) (num : mem (head+9)=published (head+9))
    (kept : ∀ addr, base≤addr → addr<base+7*((dir).directory pp lp).length → mem addr=published addr) :
    let ss := spans ((f).stream mem) data c.val
    Ordered (supplied c.val) 0 ss ∧ (∀ span ∈ ss, span.Reads (actual c)) ∧
      (encode (supplied c.val) tail 0 ss).length ≤ (2*w+4)*(ss.length+1)+2*(ss.map (fun u => u.bits.length)).sum+
        tail.length := by
  intro ss
  have written := FragmentRows.stream_from_published old head base dir pp lp mem original apart length words ptr num kept
  have order : Ordered (supplied c.val) 0 ss := by
    dsimp only [ss]
    have width : readings returned ((f).supplied+c.val)=suppliedSize N cell c := counts c
    rw [written,width]
    exact physical_spans_ordered (entries:=entries) (desc:=desc) N cell edgeID pp lp place supplied counts
      privateAfter hg room rows data c
  refine ⟨order,?_,encode_length tail ss order (returned ((f).supplied+c.val)).isLt⟩
  exact published_span_reads (entries:=entries) (desc:=desc) N cell edgeID finProdFinEquiv.toEmbedding head base old mem
    actual hg room pp lp origin stride place input ends c rows counts privateAfter bases read original apart length words
    ptr num kept

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedSparseReportLaunch
section
/-! # A returned signed report launches its authentic compact native cell -/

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
    (run : Returns prepareCellReports pub mac s m) (i : Fin cs.length) (c : Fin arena.fragments.cells)
local notation3 (prettyPrint := false) "mem" => readings run.val.2.2
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings run.val.2.2)
local notation3 (prettyPrint := false) "supplied" => fun n : ℕ => mem ((f).supplied+n)
local notation3 (prettyPrint := false) "bank" => fillFree hg room input (fun _ => false)
local notation3 (prettyPrint := false) "data" => endData N cell edgeID finProdFinEquiv.toEmbedding bank ends
local notation3 (prettyPrint := false) "dir" => freeDirectory R r literalWidth link V g entries desc
local notation3 (prettyPrint := false) "publication" =>
  readings (Directory.ISA.publish old head base (Packing.Directory.Layout.directory dir pp lp))
local notation3 (prettyPrint := false) "chosen" => (assignedReportReturnEquiv seed mac s).symm run
local notation3 (prettyPrint := false) "report" => (chosen).val[i.val]'(i.isLt.trans_eq (chosen).length.symm)
local notation3 (prettyPrint := false) "ss" => spans ((f).stream mem) data c.val
local notation3 (prettyPrint := false) "field" => (⟨(report).supplied,ss,(report).bits⟩ : SparseExterior.Field)

include place alloc header in
/-- From an arbitrary scanner return, take the global row which its real
header names. The published seven-word directory and scattered native
source words determine its sparse spans. The clocked private packet bound
pays its physical byte window. Its restored value includes every logical
lane of the original end assignment, followed by exactly this report. -/
theorem exists_returned_sparse_cell (fits : (f).Fits w mem) (hCells : arena.fragments.cells=(f).cells)
    (global : c.val=(report).number) (executing : actual c=run.val.2.2)
    (address : mem ((f).host.cells+2*c.val+1)=(report).external) (sup : supplied c.val=(report).supplied)
    (bankStart : banks.bankStart=arena.cube.cellBank) (stride : banks.stride=arena.cube.cellStride)
    (rows : CableRows N cell edgeID finProdFinEquiv.toEmbedding (f).host mem)
    (counts : ∀ v : Fin arena.fragments.cells, supplied v.val=suppliedSize N cell v)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1≤(pp j.val).2)
    (bases : ∀ v : Fin arena.fragments.cells, mem ((f).host.cells+2*v.val+1)=arena.cube.cellBank+v.val*arena.cube.cellStride)
    (read : SourceWords N cell edgeID finProdFinEquiv.toEmbedding hg room lp arena.cube.cellBank arena.cube.cellStride
      input ends (fun v => readings (actual v)))
    (original : readings old (head+8)=base) (apart : head+9<base)
    (len : ((dir).directory pp lp).length<2^w)
    (words : ∀ j : Fin ((dir).directory pp lp).length, ∀ x∈((dir).directory pp lp)[j.val].words, x<2^w)
    (ptr : mem (head+8)=publication (head+8)) (num : mem (head+9)=publication (head+9))
    (kept : ∀ addr, base≤addr → addr<base+7*((dir).directory pp lp).length → mem addr=publication addr)
    {n p : ℕ} (packet : CellSparse.Directory) (hn : 1≤n) (hw : 0<w) (hw' : w≤n)
    (window : arena.p.scratchStride=SignedTaskArena.scratchWindow n)
    (paid : (CompactFrame.pack w (Packet.input packet p (field).bytes)).length≤TeamScales.width n (1/2)) :
    ∃ v : FragmentRows.SparseCell arena f run.val.2.2 data i.val, v.number=c ∧ v.tail=(report).bits ∧
      (v.owned (fit:=fits) (cells:=hCells)).field.values=
        List.ofFn (Placement.endSupply N cell c edgeID finProdFinEquiv.toEmbedding bank ends)++(report).bits := by
  have stream := published_report_spans (entries:=entries) (desc:=desc) N cell edgeID head base old run.val.2.2
    actual hg room pp lp arena.cube.cellBank arena.cube.cellStride place input ends c (report).bits rows counts
    privateAfter bases read original apart len words ptr num kept
  have order : SparseExterior.Ordered (report).supplied 0 ss := sup ▸ stream.1
  have sources : ∀ span ∈ ss, span.Reads run.val.2.2 := executing ▸ stream.2.1
  have occupied := (SignedTaskArena.windows_of_packet packet field hn hw hw' paid).1
  have extent : (SparseExterior.encode (report).supplied (report).bits 0 ss).length ≤ arena.fragments.stride :=
    occupied.trans_eq window.symm
  let v := sparseCellOfReportReturn arena banks f data alloc seed header run i c global address sup bankStart stride
    order sources extent
  refine ⟨v,rfl,rfl,?_⟩
  let pos : Fin (chosen).val.length := ⟨i.val,i.isLt.trans_eq (chosen).length.symm⟩
  let cursor := ((chosen).val.take i.val).foldl (fun a c => c.after a) q
  have reportRead : (report).BindingReadback cursor mem := returned_report_binding alloc seed run pos
  exact owned_report_values (entries:=entries) (desc:=desc) arena N cell edgeID finProdFinEquiv.toEmbedding head base old run.val.2.2
    fits hCells rows hg room pp lp place counts privateAfter input ends v report cursor reportRead global alloc.widths.symm
    address sup original apart len words ptr num kept

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedSparseTeams
section
/-! # The supported signed teams read the exact sparse cells of every complete tuple -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator BorderVNP.Cube
open PinStart CellDispatch ScheduleClock
open scoped Classical
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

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

/-- Select one true private continuation at each supported team. On all
joint preparations, regardless of later rejection or a zero scalar, its
dispatched cell at an owned ordinal is exactly the cell decoded from the
sparse packet prepared on that tuple. The same prefix may be compared
with any number of different complete tuples. -/
theorem exists_sparse_teams (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
    (charges : PhaseCharges)
    (fits : charges.core+charges.before+charges.argumentsCalls+charges.finish+charges.reader ≤ limit)
    (measured : ∀ x : X, JointClock id (U(x)) (used(x)) charges)
    (source : ∀ (x : X) (a : JointPrefix id (U(x))) u, SparseSource id (U(x)) (a u)) :
    ∃ next : (x : X) → (u : Fin (R+1)) →
      let b := bt(x,u)
      PositiveContinuation id SparseExterior.driver n (pub u) b.start.routines b.start.bank b.memory b.pins b.used limit,
    ∀ (x : X) (a : JointPrefix id (U(x))) u,
      let team := supportedTeam id B limit burst cap next x u
      let frame := Frame.ofMemory team.pub (team.postMemory (a u))
      ∀ i < frame.count, readings (team.postMemory (a u)) (frame.address i)=frame.team →
        (team.generated (a u)).cell i = (logical(source x a u)) i := by
  let ok (x : X) : jointSupport id (U(x)) :=
    (preCallSupport_iff (fun z u => (B z u).start) x.val x.property.1).mp x.property.2
  let candidate (x : X) (u : Fin (R+1)) :=
    joint_sparse_continuation_on_inputs id (U(x)) (used(x)) charges (ok x) fits (measured x) (source x) u
  refine ⟨fun x u => (candidate x u).choose,?_⟩
  exact fun x a u => (candidate x u).choose_spec a

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedNativeCalls
section
/-! # The selected native sparse continuations and their readbacks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator BorderVNP.Cube
open PinStart CellDispatch ScheduleClock
open scoped Classical
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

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

universe u v

/-- A selected native continuation with its absolute boot bound and
the exact post-call readout certified for that continuation. -/
structure SelectedCalls (paidBound : Prop) {Continuations : Type u} (readback : Continuations → Prop) where
  /-- The original absolute boot times fit the deployed limit. -/
  paid : paidBound
  /-- The continuations selected on all genuinely productive exteriors. -/
  next : Continuations
  /-- The cell readback on every attained tuple for these same continuations. -/
  reads : readback next

abbrev selectedBy {cost : Type v} {fits measured : cost → Prop}
    {continuations : Type u} {reads : continuations → Prop} (paid : Prop)
    (_ : ∀ c, fits c → measured c → ∃ k, reads k) := SelectedCalls paid reads

/-- Sparse sources of the actual complete tuples at the common physical boot. -/
abbrev NativeSources := ∀ (x : X) (p : JointPrefix id (U(x))) u, SparseSource id (U(x)) (p u)

/-- The selected family uses exactly the joint sparse team's native readback
predicate, on the prefix domain measured by the original boot. -/
abbrev NativeCalls (source : NativeSources id B) :=
  selectedBy (∀ x u, (B x u).used≤limit)
    (fun charges fits measured => exists_sparse_teams id B limit burst cap charges fits measured source)

/-- Select the continuations once, before inspecting any private result. -/
noncomputable def nativeCalls (source : NativeSources id B)
    (paid : ∀ v u, (B v u).used≤limit) (charges : PhaseCharges)
    (fits : charges.core+charges.before+charges.argumentsCalls+charges.finish+charges.reader≤limit)
    (measured : ∀ x : X, JointClock id (U(x)) (used(x)) charges) : NativeCalls id B limit burst cap source :=
  let checked := exists_sparse_teams id B limit burst cap charges fits measured source
  ⟨paid,checked.choose,checked.choose_spec⟩

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeSelectedContinuation
section
/-! # The native continuation of a supported, booted team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator BorderVNP.Cube
open PinStart CellDispatch ScheduleClock
open scoped Classical

variable {R r t d link inner n w dim box lanes selectors symbols : ℕ} {Edge : Type}
    (id : TableEntry dim box lanes selectors symbols → ℕ)
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (limit : ℕ)

/-- A physical continuation for each team in the actually supported exterior,
at the installed native routines and the original post-boot bank and memory. -/
def NativeNext : Type :=
  (x : {ext // PositiveExterior G args pin w ext ∧ preCallSupport (fun z u => (B z u).start) id ext}) →
  (u : Fin (R+1)) →
  let boot := B ⟨x.val,x.property.1⟩ u
  PositiveContinuation id SparseExterior.driver n (pub u)
    (TeamSiteEvents.macros (w := w) (siteLibrary SparseExterior.driver) (nativeClock n))
    boot.start.bank boot.memory boot.pins boot.used limit

variable (burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst) (source : NativeSources id B)
    (calls : NativeCalls id B limit burst cap source)

/-- Read the continuation chosen together with its genuine sparse input rows. -/
noncomputable def nativeNext : NativeNext id B limit := calls.next

/-- The rows certified by the sparse team are attached to this literal continuation. -/
theorem nativeNext_eq : nativeNext id B limit burst cap source calls = calls.next := rfl

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSubdivisionBirthInputs
section
/-! # Physical birth words on the installed endpoint subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Shortening Diagonal.CellEntries Diagonal.ExternalSew PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity DirectoryCircuit Site.Programs

open scoped Classical

variable {D ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (progs : Site.Programs N)

/-- The zero-level and parent port enumerations sort the same incoming fields. -/
theorem birthInput_instance {D ne np : ℕ} {P : Type} {bits : P → ℕ} (f g : Fintype P)
    (N : Network D P bits) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (progs : @Site.Programs D P f bits N) (v : N.Site) (x : PowerInput N) :
    @birthInput D ne np P g bits N edges ports v (@changePrivateInstance D P bits N f g progs v) x =
      @birthInput D ne np P f bits N edges ports v (progs v) x := by
  obtain rfl : g = f := Subsingleton.elim _ _
  rfl

/-- A saved layout equality transports the numerical input together with its checker. -/
theorem birthInput_same {Q : Network D P bits} {sh : Shape} (h : N = Q)
    (rows : Rows sh N) (v : N.Site) (x : PowerInput Q) :
    birthInput Q (RowTrace.sameRows h rows).edge ports ((Retains.ofEq h).site v)
      (samePrivatePrograms h progs _) x =
      birthInput N rows.edge ports v (progs v) ((sameStorage h).powerInput x) := by
  subst Q
  rfl

/-- Changing the ambient port capacity preserves the word when its occupied numeric names agree. -/
theorem birthInput_portNumbered {np' : ℕ} (ports' : P ↪ Fin np') (cap : np' = np)
    (names : ∀ a, (ports' a).val = (ports a).val) (v : N.Site) (x : PowerInput N) :
    birthInput N edges ports' v (progs v) x = birthInput N edges ports v (progs v) x := by
  subst np'
  obtain rfl : ports' = ports := DFunLike.ext _ _ fun a => Fin.ext (names a)
  rfl

/-- The ordered subdivision cuts deliver the actual first or last hop selected at
the retained endpoint, also when a cable loops back to the same original site. -/
theorem birthInput_subdivide {nc : ℕ} (route : N.WireRoutes) (next : (N.subdivide route).Edge ↪ Fin nc)
    (v : N.Site) (x : PowerInput (N.subdivide route)) :
    birthInput (N.subdivide route) next ports (.inl v)
      (Subdivision.subdividePrivatePrograms N route edges next ports progs (.inl v)) x =
      birthInput N edges ports v (progs v) (x.beforeSubdivision route v) := by
  let wire := fun e : Incident (N.subdivide route) (.inl v) => x.edges e.val
  let port := fun p : Attached (N.subdivide route) (.inl v) => x.ports p.val
  have same : Subdivision.oldWires N route v wire = fun u : Incident N v => (x.beforeSubdivision route v).edges u.val := by
    funext e j
    by_cases h : N.src e.val = v <;> simp [Subdivision.oldWires,PowerInput.beforeSubdivision,h,wire]
  exact congrArg (fun a => extendWork ((progs v).retention.readInput (a ∘ Fin.cast (progs v).size)))
    ((Subdivision.read_inputs N route v edges next ports wire port).trans
      (congrArg (fun z => inputWords N edges ports v z (Subdivision.oldPorts N route v port)) same))

end Packing.Inherited.Site.Lineage

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Diagonal.ExternalSew Diagonal.CellEntries Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Site.Lineage PublicCapacity


open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P]
    {bits : P → ℕ} {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows) {oldCap newCap : ℕ}
    (oldPort : Port (fan S) P t ↪ Fin oldCap) (nextPort : Port (fan S) P (t+1) ↪ Fin newCap)
    (fieldRows : E.FieldRows rows oldPort nextPort)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)

/-- The attained child directory preserves every native birth lane on the endpoint
words reconstructed through its actual subdivision and sparse save. -/
theorem installedPrivatePrograms_birthInput (i : Fin (fan S)) (v : (c i).val.pack.layout.Site)
    (x : PowerInput (E.view 0 ((E.run c).flat i)).pack.layout) :
    let run := E.run c
    let host := (enrichedInstalledHosts run.flat run.initialSites run.originalPack i).site v
    birthInput (E.view 0 (run.flat i)).pack.layout (fieldRows.layout.edges 0 (run.flat i)) (rows.ports 0) host
      (E.installedPrivatePrograms rows c old i host) x =
      birthInput (c i).val.pack.layout (c i).val.rows.edge oldPort v (old i v)
        (EnrichedSiteReplay.installedPowerInput run i v x) := by
  intro run host
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let port₀ : Port (fan S) P t ↪ Fin (rows.nPort 0) := rows.ports 0
  let prior := samePrivatePrograms orig (old i)
  let r := a.routes.routes S.radius
  let f₀ := portFintype (k := fan S) (P := P) (b := t)
  let f₁ := portFintype (k := S.fanIn) (P := Port (fan S) P t) (b := 0)
  let prior' := @changePrivateInstance D _ _ a.pack.layout f₀ f₁ prior
  let v' := (Retains.ofEq orig).site v
  let sub := @Subdivision.subdividePrivatePrograms D _ _ _ _ f₁ _ a.pack.layout r raw.edge new.edge port₀ prior'
  let before := (sameStorage saved).powerInput x
  let original := before.beforeSubdivision r v'
  have agree : (sameStorage orig).powerInput original = EnrichedSiteReplay.installedPowerInput run i v x :=
    congrArg (fun u => (sameStorage orig).powerInput (before.beforeSubdivision r u)) (OAI.Computability.BorderVNP.Diagonal.CellEntries.EnrichedOuterReplay.sameHost orig v).symm
  rw [←agree]
  exact (birthInput_numbered _ (E.installedFieldRows c i).edge port₀ host (E.installedPrivatePrograms rows c old i host)
    _ (fieldRows.inputCap c) (fieldRows.inputRows c i) x).trans
    ((@birthInput_same D _ _ f₁ _ _ port₀ sub _ _ saved new (.inl v') x).trans
    ((@birthInput_subdivide D _ _ _ f₁ _ _ raw.edge port₀ prior' _ r new.edge v' before).trans
    ((birthInput_instance f₀ f₁ _ raw.edge port₀ prior v' original).trans
    ((birthInput_same _ port₀ (old i) orig (c i).val.rows v original).trans
    (birthInput_portNumbered _ (c i).val.rows.edge oldPort (old i) port₀ fieldRows.inputPortCap fieldRows.inputPorts v _)))))

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Compact.P068
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubeTeamOwnedGeometryWords
section


/-! # Word room for the real intercell traffic and the checked group thresholds -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open TeamScales Filter

/-- Both scaled capacity thresholds and the label optimizer's full score envelope
fit the paper's word width. The incoming literal rows and the crossing wires use
the same processor count and the same exterior scale. -/
theorem eventually_publication_words {α ξ : ℝ} (hα : 0 < α) (a : ℕ) (small : α*a < 1/10^6)
    (nonneg : 0 ≤ ξ) (gap : ξ < α/3) :
    ∀ᶠ k : ℕ in atTop, ∀ (D : Packing.Directory.Layout) (w wires : ℕ),
      let X := exterior ξ D.processors k
      D.DestinationBounds → D.literal = literal α k → D.teams ≤ k → logWidth D.processors k^2 ≤ w →
      wires ≤ 2*D.teams*X →
      1000000 < 2^w ∧ 1000000*X*D.teams < 2^w ∧
        wordEnvelope (labelCount α a k) (wires+D.teams*((D.fields+1)*(D.processors*D.literal))) < 2^w := by
  filter_upwards [eventually_envelope hα a small nonneg 1000000 0, eventually_literals_le gap 3] with k room lanes
  intro D w wires X bounds lit teamCount wide cables
  let maxVolume := 1000000*(X*D.teams+1)
  have fit : wordEnvelope (labelCount α a k) maxVolume < 2^w := by
    simpa only [Nat.zero_add] using room D.processors D.teams w 0 maxVolume bounds.processors teamCount wide
      (Nat.zero_le _) le_rfl
  have few : D.fields+1 ≤ 3 := by have := bounds.fields; omega
  have data : (D.fields+1)*(D.processors*D.literal) ≤ X :=
    (Nat.mul_le_mul_right _ few).trans (by simpa only [←Nat.mul_assoc,lit] using lanes D.processors)
  have widthBound : wires+D.teams*((D.fields+1)*(D.processors*D.literal)) ≤ maxVolume := by
    have h := Nat.mul_le_mul_left D.teams data
    have hc : wires ≤ 2*(X*D.teams) := by simpa only [Nat.mul_assoc,Nat.mul_comm D.teams X] using cables
    rw [Nat.mul_comm D.teams X] at h
    dsimp only [maxVolume]
    omega
  have less : maxVolume ≤ wordEnvelope (labelCount α a k) maxVolume := by
    unfold wordEnvelope
    have base : maxVolume ≤ (maxVolume+1)^2 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
    have pos : 0 < (labelCount α a k+1)^6 := pow_pos (by omega) _
    exact base.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans (Nat.le_mul_of_pos_right _ pos))
  have limit := less.trans_lt fit
  refine ⟨?_,?_,lt_of_le_of_lt ?_ fit⟩
  · dsimp only [maxVolume] at limit
    omega
  · dsimp only [maxVolume] at limit
    rw [Nat.mul_assoc]
    omega
  · unfold wordEnvelope
    gcongr

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0097
section


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorFragmentReportWords
section
/-! # Original words at a finite scalar reporter return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open FiniteEvaluator Packing BorderVNP.Cube VPVNP.BurstRAM RoutingISA.Evaluator ScheduleClock


/-- The immutable part of the primary frame and the actual cell bank pointers
at a scalar report exit. A signed report may additionally write the descriptor count at frame word 35. -/
structure ReportWords (a : Layout) (frame : ℕ) (initial written result : ℕ → ℕ) (signed : Bool := false) : Prop where
  primary : frame+112 ≤ a.cube.header.header
  lower : ∀ x < a.cube.header.header, x≠frame+13 → x≠frame+46 → x≠frame+90 → (signed = true → x≠frame+35) → result x=initial x
  banks : ∀ c<a.cube.cells, result (a.cube.hostDirectory+c*2+1)=written (a.cube.hostDirectory+c*2+1)

variable (a : Layout) {team frame offsets control live ports bundles b : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (hdr : Fin bundles → BottomReports.BundleHeader)
local notation "H" => a.openInputs team frame offsets control live ports bundles b owner hdr

/-- A chronological report can only touch its assigned banks and report
directories. Below those banks the opened control count is the one extra
primary word changed by the four opening passes. -/
theorem Layout.report_words {w : ℕ} {s : Bank w} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {entry : Memory w} {initial written : ℕ → ℕ} (base : (pub 0).val=frame)
    (keep : CubeAllocation.HostRetention a.cube frame initial written (readings entry))
    (valid : OpenSuffix.Ready (H) frame (readings entry) w)
    (place : OpenSuffix.Placement (H) a.cube a.before frame (readings entry))
    (opened : Returns OpenSuffix.code pub mac s entry) {banks : CellBanks.Layout} {scalars digits : ℕ} {source : ℕ → ℕ}
    (dir : Reports.Directory pub opened.val.2.2 a.before banks (a.controlRows team frame offsets control live ports)
      source scalars digits) (bankAt : banks.bankStart=a.cube.cellBank)
    (reported : Returns prepareReports pub mac opened.val.2.1 opened.val.2.2) :
    ReportWords a frame initial written (readings reported.val.2.2) := by
  have atFrame : OpenSuffix.Ready (H) (pub 0).val (readings entry) w := by simpa only [base] using valid
  have img := ((OpenSuffix.run (H) atFrame).sound opened.property).2
  rw [base] at img
  have opening (x : ℕ) (low : x<a.cube.cellBank) (ne : x≠frame+90) :
      readings reported.val.2.2 x=readings entry x :=
    (dir.low reported _ (bankAt.symm ▸ low)).trans ((congrFun img x).trans (a.open_image_low owner hdr place x low ne))
  obtain ⟨headBelow,_,_,hostBelow,_,_⟩ := OAI.Computability.BorderVNP.FiniteEvaluator.CubeAllocation.host_order a.cube
  refine ⟨keep.primary,fun x hx n13 n46 n90 _ => (opening x (hx.trans_le headBelow) n90).trans
    (keep.lower x hx n13 n46),?_⟩
  intro c hc
  obtain ⟨first,pubEnd,link,ownerEnd,pairEnd,hostEnd,_,_⟩ := a.cube.writer_order
  have before := keep.primary
  have inTable : a.cube.publicBase ≤ a.cube.hostDirectory+c*2+1 ∧
      a.cube.hostDirectory+c*2+1 < a.cube.records := by omega
  exact (opening _ (by omega) (by omega)).trans (keep.tables _ inTable.1 inTable.2)

variable {a : Layout} {initial written result : ℕ → ℕ} {signed : Bool} (h : ReportWords a frame initial written result signed)

include h

/-- Original primary words outside the three updated counters. -/
theorem ReportWords.frame_word (j : ℕ) (old : j<112) (a13 : j≠13) (a46 : j≠46) (a90 : j≠90)
    (a35 : signed = true → j≠35 := by simp) :
    result (frame+j)=initial (frame+j) := by
  have low := h.primary
  exact h.lower _ (by omega) (by omega) (by omega) (by omega) (by intro hs; have := a35 hs; omega)

/-- The whole geometry buffer survives the report below the secondary arena. -/
theorem ReportWords.geometry (x : ℕ) (lo : frame+112 ≤ x) (hi : x<a.cube.header.header) : result x=initial x :=
  h.lower x hi (by omega) (by omega) (by omega) (by intro; omega)

/-- All native label chooser frame words remain available at the later report. -/
theorem ReportWords.labelLayout : LabelIndex.layout frame result = LabelIndex.layout frame initial := by
  dsimp only [LabelIndex.layout]
  congr 1 <;> exact h.frame_word _ (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)

/-- Endpoints decoded by the reported fragment generator are exactly the
earlier populated endpoints, including all zero-width cable slots. -/
theorem ReportWords.endpoints (e : LabelIndex.Endpoints (LabelIndex.layout frame initial) initial)
    {origin cableCount raw count : ℕ} (cables : initial (frame+6)=origin) (edges : initial (frame+7)=cableCount)
    (delivery : initial (frame+8)=raw) (entries : initial (frame+9)=count)
    (cableLow : frame+112 ≤ origin) (cableHigh : origin+3*cableCount ≤ a.cube.header.header)
    (rawLow : frame+112 ≤ raw) (rawHigh : raw+7*count ≤ a.cube.header.header) :
    LabelIndex.Endpoints (LabelIndex.layout frame result) result := by
  rw [h.labelLayout]
  constructor
  · intro i hi
    have src := (e.cables i hi).1
    have dst := (e.cables i hi).2
    change i < initial (frame+7) at hi
    rw [edges] at hi
    dsimp only [LabelIndex.cableAt,LabelIndex.layout] at src dst ⊢
    rw [cables] at src dst ⊢
    rw [h.geometry (origin+i*3) (by omega) (by omega),h.geometry (origin+i*3+1) (by omega) (by omega)]
    exact ⟨src,dst⟩
  · intro i hi
    have row := e.deliveries i hi
    change i < initial (frame+9) at hi
    rw [entries] at hi
    dsimp only [LabelIndex.deliveryAt,LabelIndex.layout] at row ⊢
    rw [delivery] at row ⊢
    rw [h.geometry (raw+i*7+4) (by omega) (by omega)]
    exact row

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorReportedFragmentInput
section
/-! # The actual fragment directory on a finite report matrix return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator RoutingISA.Evaluator ScheduleClock BorderVNP.Cube Packing Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs GeometryAdvice

variable {W w s n d k D : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (pub : Arg → Word W) (reported : Memory W) (a : Layout)
    (N : Network D P bits) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cube.cables) (portID : P ↪ Fin n)
    (F : Fields s a.cube.cables n a.cube.cells d k w σ) {x : σ → Bool}
    (dir : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (raw profile gates words width tail : ℕ)

local notation "head" => readings pub 0
local notation "rows" => (dir.directory pp lp)
local notation "firstFree" => (raw+7*dir.candidates)
local notation "origin" => (Allocation.dest firstFree profile gates words width)
local notation "tables" => (bases origin a.cube.cables a.cube.cells dir.entries)
local notation "ctl" => (controlsBase origin a.cube.cables a.cube.cells dir.entries (dir.teams*dir.sites))

set_option maxHeartbeats 500000 in
/-- The fragment input on a real report exit, using the original physical
geometry, the private placement, and the retained directory of the native
writer. In particular all thirty-seven controls still read their emitted
values, and the fragment width field addresses the genuine cable table. -/
theorem ReportWords.fragment_input {signed : Bool} {geom placed : Memory W} {written input : ℕ → ℕ} {teams gap : ℕ}
    {original : Fin dir.entries → N.Site} {live : Fin (dir.teams*dir.sites) → P}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fits : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (stride : ∀ c, suppliedSize N cell c ≤ a.cube.cellStride)
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings geom))
    (place : (privateLayout head origin a.cube.cables a.cube.cells dir.entries dir.description gap).Image
      (readings geom) dir.entries (readings placed))
    {readerIn readerGuess readerGates : ℕ} (high : a.endAddress W readerIn readerGuess readerGates < 2^W)
    (cube : a.cube.header.header=Allocation.stop firstFree profile gates words width W)
    (complete : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells dir.entries (dir.teams*dir.sites)+
      ((a.cube.cells+(dir.entries+a.cube.cells))+(37+tail))) ≤ words)
    (base : head+112 ≤ raw) (rawAt : readings placed (head+8)=raw)
    (capacity : (rows).length+a.cube.header.d.choose 2 ≤ a.cube.maxRows)
    (controlWords : ∀ i : Fin 37, written (ctl+i.val)=a.controls i.val)
    (axis : Fin (a.cube.n+1)) :
    let initial := readings (Directory.ISA.publish placed head raw rows)
    Header head origin a.cube.cables a.cube.cells dir.entries initial →
    initial (head+92)=ctl → initial (head+72)=a.cube.hostDirectory →
    LabelIndex.Endpoints (LabelIndex.layout head initial) initial →
    NativeEntry a.cube head ctl axis teams input initial written →
    ReportWords a head initial written (readings reported) signed →
    ∃ fr : FragmentDirectoryInput pub reported,
      fr.bucket=a.fragments.bucket (fr.layout.stream (readings reported)).length ∧
      a.fragments.cells=fr.layout.cells ∧ fr.layout.host.count=a.cube.cables ∧ fr.layout.count≤a.cube.maxRows ∧
      fr.control=ctl ∧ (∀ i : Fin 37, readings reported (ctl+i.val)=a.controls i.val) ∧
      FragmentRows.SparseGeometry a fr.layout (tables).ends ctl := by
  intro initial header control bank endpoints entry retained
  have rawBound := dir.directory_length_le pp lp
  have start : firstFree ≤ origin := by dsimp only [Allocation.dest,Allocation.temp]; omega
  have before : ctl+37 ≤ a.cube.header.header :=
    cube ▸ FragmentRows.controls_before_header (fresh:=firstFree) (u:=profile) (k:=gates) (b:=width) (w:=W) complete
  have offsets : origin+5*a.cube.cables+a.cube.cells ≤ ctl ∧
      (tables).ends+2*a.cube.cables+a.cube.cells ≤ ctl := by
    dsimp only [controlsBase,bases]
    omega
  obtain ⟨startLimit,_,_,lastQuad⟩ := FragmentRows.arena_order a
  have limit := (FragmentRows.fragment_limit_le a W readerIn readerGuess readerGates).trans_lt high
  have countFits : (rows).length < 2^W := by omega
  have countAt : initial (head+9)=(rows).length := by
    change (Directory.ISA.publish placed head raw rows (head+9)).val=_
    rw [Directory.ISA.publish,Function.update_self]
    exact Nat.mod_eq_of_lt countFits
  have originalAt : initial (head+8)=raw :=
    (congrArg Fin.val (CableTriples.published_outside placed head raw rows (head+8) (by omega) (.inl (by omega)))).trans rawAt
  have saved (j : ℕ) (hj : j<112) (n13 : j≠13) (n46 : j≠46) (n90 : j≠90) (n35 : j≠35) :=
    retained.frame_word j hj n13 n46 n90 (fun _ => n35)
  have header' : Header head origin a.cube.cables a.cube.cells dir.entries (readings reported) :=
    ⟨(saved 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans header.cables,
     (saved 7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans header.edges,
     (saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans header.cells,
     (saved 64 (by decide) (by decide) (by decide) (by decide) (by decide)).trans header.privatePairs,
     (saved 65 (by decide) (by decide) (by decide) (by decide) (by decide)).trans header.livePairs,
     (saved 87 (by decide) (by decide) (by decide) (by decide) (by decide)).trans header.ends⟩
  have ctrl := (saved 92 (by decide) (by decide) (by decide) (by decide) (by decide)).trans control
  have host := (saved 72 (by decide) (by decide) (by decide) (by decide) (by decide)).trans bank
  have rawPtr := (saved 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans originalAt
  have rowCount := (saved 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans countAt
  have wordsKept (i : Fin 37) : readings reported (ctl+i.val)=a.controls i.val := by
    have hi := i.isLt
    exact (retained.geometry _ (by omega) (by omega)).trans
      ((entry.low _ (by omega)).symm.trans (controlWords i))
  have geomKept (z : ℕ) (lo : origin ≤ z) (hi : z<origin+5*a.cube.cables+a.cube.cells) :
      readings reported z=readings geom z :=
    (retained.geometry z (by omega) (by omega)).trans
      (published_geometry pp lp place base start z lo (by dsimp only [bases]; omega))
  have ep := retained.endpoints endpoints header.cables header.edges originalAt countAt
    (by omega) (by omega) base (by omega)
  obtain ⟨scheduled,_,assigned⟩ := entry.image
  let fr := FragmentDirectoryInput.ofPublication pub reported a N cell aux siteID edgeID portID F rep codes fits stride
    dir pp lp raw profile gates words width tail high cube complete header' ctrl wordsKept base rawPtr rowCount
    (by omega) host image geomKept axis assigned retained.banks ep
  have e : fr.layout.host.count=a.cube.cables := header'.edges
  have n : fr.layout.count≤a.cube.maxRows := rowCount.trans_le (by omega)
  have sup : fr.layout.supplied=(tables).ends+2*a.cube.cables := by
    change readings reported (head+87)+2*readings reported (head+7)=_
    rw [header'.ends,header'.edges]
  exact ⟨fr,rfl,header'.cells.symm,e,n,rfl,wordsKept,ctrl,before,host,sup,sup ▸ offsets.2⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCellKey
section
/-! # Actual cell bank addresses under an injective public numbering -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged.CellKey

open Crossing Packing Packing.Inherited Packing.CellAddresses



open scoped Classical

variable {D s m np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (code : C ↪ ℕ) (c : C)
local notation3 "key" => fun v => code (cell v)

private def inside : N.InsideEdge key (code c) ≃ N.InsideEdge cell c :=
  Equiv.subtypeEquivRight fun _ => by simp only [code.injective.eq_iff]

private def boundary : Boundary N key (code c) ≃ Boundary N cell c where
  toFun e := ⟨⟨e.val.val,fun h => e.val.property (congrArg code h)⟩,
    e.property.imp (fun h => code.injective h) (fun h => code.injective h)⟩
  invFun e := ⟨⟨e.val.val,fun h => e.val.property (code.injective h)⟩,
    e.property.imp (congrArg code) (congrArg code)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def supplied : Supplied N key (code c) ≃ Supplied N cell c :=
  Equiv.sumCongr (boundary N cell code c) (Equiv.subtypeEquivRight fun _ => code.injective.eq_iff)

variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin np) (state : N.Site → Site)
local notation3 "size" => fun u => (state u).size

omit [Fintype P] in
private theorem supplied_number (t : Supplied N key (code c)) :
    suppliedRow N key (code c) edgeID portID t = suppliedRow N cell c edgeID portID (supplied N cell code c t) := by
  rcases t with e | p
  · have ends : endRow N key (code c) edgeID e = endRow N cell c edgeID (boundary N cell code c e) := by
      simp only [endRow,Function.Embedding.coeFn_mk,boundary,Equiv.coe_fn_mk,code.injective.eq_iff]
    exact congrArg (fun z : Fin m ⊕ Fin m => ((finSumFinEquiv (Sum.inl (finSumFinEquiv z) :
      Fin (m+m) ⊕ Fin np)) : ℕ)) ends
  · rfl

omit [Fintype P] in
private theorem supplied_start (i : Fintype (Supplied N key (code c))) (j : Fintype (Supplied N cell c))
    (t : Supplied N key (code c)) :
    @CellSlabs.start _ i (suppliedRow N key (code c) edgeID portID) (suppliedWidth N key (code c)) t =
      @CellSlabs.start _ j (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (supplied N cell code c t) :=
  @OAI.Computability.BorderVNP.Packing.Inherited.FinalTies.start_congr _ _ i j (supplied N cell code c) _ _ _ _ (supplied_number N cell code c edgeID portID)
    (fun z => by cases z <;> rfl) t

/-- Numeric private and supplied bank sizes are independent of the injective cell name. -/
theorem bankSizes : guessedSize N key (code c)=guessedSize N cell c ∧ siteSize N key (code c) size=siteSize N cell c size ∧
    suppliedSize N key (code c)=suppliedSize N cell c := by
  refine ⟨?_,?_,?_⟩
  · unfold guessedSize
    convert! Fintype.sum_equiv (inside N cell code c) (fun e => N.width e.val) (fun e => N.width e.val)
      (fun _ => rfl) using 1
    exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · let eqv : {v : N.Site // key v=code c} ≃ {v : N.Site // cell v=c} :=
      Equiv.subtypeEquivRight fun _ => code.injective.eq_iff
    unfold siteSize
    convert! Fintype.sum_equiv eqv (fun v => (state v.val).size) (fun v => (state v.val).size) (fun _ => rfl)
      using 1
    exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · unfold suppliedSize
    convert! Fintype.sum_equiv (supplied N cell code c) (suppliedWidth N key (code c)) (suppliedWidth N cell c)
      (fun z => by cases z <;> rfl) using 1
    exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)

/-- First address of the supplied bank after internal wires and site slabs. -/
theorem external : externalBase N key (code c) size = externalBase N cell c size := by
  obtain ⟨g,s,_⟩ := bankSizes N cell code c state
  exact congrArg₂ Nat.add g s

/-- First address of a selected site slab after an injective renaming. -/
theorem site (v : {v : N.Site // cell v = c}) :
    siteBase N key (code c) siteID size ⟨v.val,congrArg code v.property⟩ = siteBase N cell c siteID size v := by
  let eqv : {v : N.Site // (code (cell v)) = (code c)} ≃ {v : N.Site // cell v = c} :=
    Equiv.subtypeEquivRight fun _ => code.injective.eq_iff
  apply congrArg₂ Nat.add (bankSizes N cell code c state).1
  apply @OAI.Computability.BorderVNP.Packing.Inherited.FinalTies.start_congr _ _ _ _ eqv <;> intro _ <;> rfl

private theorem wire (v : {v : N.Site // cell v = c}) (e : Incident N v.val) :
    wireBase N key (code c) edgeID portID size ⟨v.val,congrArg code v.property⟩ e =
      wireBase N cell c edgeID portID size v e := by
  by_cases h : cell (N.src e.val) = cell (N.dst e.val)
  · simp only [wireBase,h,dite_true]
    apply @OAI.Computability.BorderVNP.Packing.Inherited.FinalTies.start_congr _ _ _ _ (inside N cell code c) <;> intro _ <;> rfl
  · have hn : code (cell (N.src e.val)) ≠ code (cell (N.dst e.val)) := fun H => h (code.injective H)
    simp only [wireBase,h,hn,dite_false]
    apply congrArg₂ Nat.add (external N cell code c state)
    apply supplied_start N cell code c edgeID portID

private theorem port (v : {v : N.Site // cell v = c}) (p : Attached N v.val) :
    portBase N key (code c) edgeID portID size ⟨v.val,congrArg code v.property⟩ p =
      portBase N cell c edgeID portID size v p := by
  apply congrArg₂ Nat.add (external N cell code c state)
  apply supplied_start N cell code c edgeID portID

/-- The natural-labelled private cell binding and the finite-labelled physical emitter have
the same entire record list, including empty incidences and both classes of cable endpoints. -/
theorem binding_key (v : N.Site) :
    Placement.ties N key (code (cell v)) siteID edgeID portID state ⟨v,rfl⟩ =
      Placement.ties N cell (cell v) siteID edgeID portID state ⟨v,rfl⟩ := by
  unfold Placement.ties
  apply List.map_congr_left
  intro r _
  have hs := site N cell code (cell v) siteID state ⟨v,rfl⟩
  rcases r with e | p
  · have hw := wire N cell code (cell v) edgeID portID state ⟨v,rfl⟩ e
    simp only [Placement.tie,OAI.Computability.BorderVNP.Packing.Inherited.Placement.offset,Placement.physicalStart,Sum.elim_inl,hs,hw]
  · have hp := port N cell code (cell v) edgeID portID state ⟨v,rfl⟩ p
    simp only [Placement.tie,OAI.Computability.BorderVNP.Packing.Inherited.Placement.offset,Placement.physicalStart,Sum.elim_inr,hs,hp]

end FiniteEvaluator.Merged.CellKey

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCellKeyDirectory
section
/-! # Identifying the real natural-numbered packet with an arbitrarily named field cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged.CellKey

open Crossing Packing Packing.Inherited Packing.Inherited.Placement CellSparse

open scoped Classical

variable {D ns : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)

abbrev Resident := {v : N.Site // cell v=c}
private def slot : Resident N cell c ↪ Fin ns := (Function.Embedding.subtype _).trans siteID

private theorem ordered :
    (orderedSites N cell c siteID).Pairwise (fun x y => siteID x.val < siteID y.val) := by
  let id := slot N cell c siteID
  let _ := LinearOrder.lift' id id.injective
  let fin : Fintype (Resident N cell c) := @Subtype.fintype _ (fun v => cell v=c)
    (fun _ => Classical.propDecidable _) N.finiteSite
  exact (Finset.sortedLT_sort (@Finset.univ _ fin)).pairwise

private theorem prefix_total (state : N.Site → Site) (v : Resident N cell c) :
    boxBase N cell c siteID state v.val = ∑ u : Resident N cell c,
      if siteID u.val < siteID v.val then (state u.val).boxes.length else 0 := by
  let xs := orderedSites N cell c siteID
  rw [boxBase,dite_eq_left v.property,List.length_flatMap]
  have whole : xs.toFinset=Finset.univ := by ext u; simp [xs,orderedSites]
  exact prefix_sum (slot N cell c siteID) xs (Finset.sort_nodup _ _) whole (ordered N cell c siteID)
    (fun u => (state u.val).boxes.length) v (by simp [xs,orderedSites])

variable (code : C ↪ ℕ) (owner : Fin ns → ℕ) (aligned : ∀ v, owner (siteID v)=code (cell v))

include aligned in
/-- Filtering the padded public table returns the original sites in their actual sparse ID order. -/
theorem ordered_public : (orderedSites N cell c siteID).map Subtype.val = FinalCell.sites siteID owner (code c) := by
  let left := (orderedSites N cell c siteID).map Subtype.val
  have hleft : left.Nodup := (Finset.sort_nodup _ _).map Subtype.val_injective
  have perm : left.Perm (FinalCell.sites siteID owner (code c)) :=
    (List.perm_ext_iff_of_nodup hleft (FinalCell.sites_nodup siteID owner _)).2 (by
      intro v
      rw [mem_padded N (fun v => code (cell v)) (code c) siteID owner aligned v,code.injective.eq_iff]
      constructor
      · rintro h
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
        exact u.property
      · intro h
        exact List.mem_map.mpr ⟨⟨v,h⟩,by simp [orderedSites],rfl⟩)
  let _ := LinearOrder.lift' siteID siteID.injective
  have a : left.Pairwise (· ≤ ·) := List.pairwise_map.mpr ((ordered N cell c siteID).imp (fun h => le_of_lt h))
  have b : (FinalCell.sites siteID owner (code c)).Pairwise (· ≤ ·) := (padded_lt N (code c) siteID owner).imp (fun h => le_of_lt h)
  exact perm.eq_of_pairwise' a b

include aligned in
/-- The true sparse box ordinal computed in the numeric cell equals the original site's box prefix. -/
theorem first_box (state : N.Site → Site) (v : Resident N cell c) :
    boxBase N cell c siteID state v.val=FinalCell.firstBox siteID owner state v.val := by
  let key := fun u => code (cell u)
  let ev : Resident N cell c ≃ Resident N key (code c) :=
    Equiv.subtypeEquivRight (fun _ => code.injective.eq_iff.symm)
  let vn := ev v
  have h := boxBase_public N key (code c) siteID owner aligned state vn
  have both := (prefix_total N key (code c) siteID state vn).symm.trans h
  refine (prefix_total N cell c siteID state v).trans (Eq.trans ?_ both)
  let term (u : N.Site) := if siteID u < siteID v.val then (state u).boxes.length else 0
  convert! Fintype.sum_equiv ev (fun u => term u.val) (fun u => term u.val) (fun _ => rfl) using 1
  exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)

include aligned in
/-- The complete physically numbered field directory equals the merged mathematical packet
at the original named cell. This includes rebased interval records, private box IDs and every report address. -/
theorem packet_directory [Fintype P] {M np : ℕ} (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np)
    (state : N.Site → Site) (reports : List (List ℕ)) :
    Placement.packet N cell c siteID edgeID portID state reports =
      FinalCell.directory owner N (fun v => code (cell v)) siteID edgeID portID state (code c) reports := by
  let xs := orderedSites N cell c siteID
  have order := ordered_public N cell c siteID code owner aligned
  unfold Placement.packet FinalCell.directory mergedSiteDirectory Directory.mergeSites
  rw [←order,List.flatMap_map,List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro v _
  have box := first_box N cell c siteID code owner aligned state v
  rcases v with ⟨v,hv⟩
  subst c
  unfold siteRows FinalCell.binding
  rw [box,binding_key N cell code siteID edgeID portID state v]
  have slab := site N cell code (cell v) siteID state ⟨v,rfl⟩
  exact congrArg (fun a => (state v).placedRows a (FinalCell.firstBox siteID owner state v) ++
    Placement.ties N cell (cell v) siteID edgeID portID state ⟨v,rfl⟩) slab.symm

end FiniteEvaluator.Merged.CellKey

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorMergedEmitted
section
/-! # The genuine geometry-emitted field validator in the numeric owned-cell table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Crossing Shortening CellSparse Packet Packing Packing.Inherited FrozenTape LiveWords SiteWords
open FiniteEvaluator FiniteEvaluator.Merged RoutingISA
open scoped Classical

variable {a C cap d t : ℕ} {R B U V E Orig A : Type}
    (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length ≤ cap) (lh : ∀ r, (L.tags r).length ≤ cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
    (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 "G₀" => directory S L boxes sh lh priv rep args x y cells off box

variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → A) (number : A ≃ Fin C) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin n)
    (portID : P ↪ Fin p) (state : N.Site → Site)
local notation3 "code" => number.toEmbedding.trans Fin.valEmbedding
local notation3 "key" => fun v => (number (cell v)).val
local notation3 "s₀" c => Merged.site N cell c siteID edgeID portID state

/-- The true sparse geometry compiler writes the merged validator of the
original field cell, even when that cell is named by an arbitrary semantic
type. Its literal box roster, immutable history records, rebased bindings
and bit-major report addresses are read in native row order. -/
theorem emitted_validator {F : Type*} [Fintype F] (c : A) (digits H : ℕ)
    (slot : Orig → ℕ) (fs : Orig → List Factor) (pub desc ext scratch burst : ℕ)
    (input : Fin (s₀ c).incoming → Bool) (claim : Fin (Fintype.card F) → Fin digits → Bool)
    (named : ∀ v, cells (siteID v)=number (cell v))
    (historical : S.Image x (siteID.trans Fin.valEmbedding) state)
    (final : L.Section y (siteID.trans Fin.valEmbedding) (FinalCell.binding N key siteID edgeID portID state))
    (table : ∀ i, (boxes i).map (Source.factors fs)=FinalCell.slots siteID (fun v => (state v).boxes) i)
    (bitBase : ∀ v, off (siteID v)=CellAddresses.siteBase N key (key v) siteID (fun z => (state z).size) ⟨v,rfl⟩)
    (boxBase : ∀ v, box (siteID v)=FinalCell.firstBox siteID (fun j => (cells j).val) state v)
    (privateWidth : (G₀).privateWires (number c).castSucc=(s₀ c).work)
    (report : (G₀).reports (number c).castSucc=Reports.fields (s₀ c).size (Fintype.card F) digits) :
    TypedBatch.cellInput ((G₀).placed (number c).castSucc H slot fs pub desc ext scratch burst
      (List.ofFn input++FiniteScalarRounds.stream F claim))=Merged.validator (s₀ c) digits input claim := by
  have body := placed_directory S L boxes sh lh priv rep args x y cells off box N key siteID edgeID portID state
    (number c) H slot fs pub desc ext scratch burst (List.ofFn input++FiniteScalarRounds.stream F claim)
    historical final table bitBase boxBase
  rw [report] at body
  have source := body.trans (CellKey.packet_directory N cell c siteID code (fun j => (cells j).val)
    (fun v => congrArg Fin.val (named v)) edgeID portID state _).symm
  rw [← Merged.report_directory] at source
  unfold TypedBatch.cellInput Merged.validator
  rw [source]
  exact congrArg (fun k => (⟨_,k,List.ofFn input++FiniteScalarRounds.stream F claim⟩ : CompactMachine.CellInput)) privateWidth

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedReportPrivateSlotBound
section
/-! # The actual allocated interval of every original signed report descriptor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses Directory Directory.PrivateBank RoutingISA

open scoped Classical

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)

/-- An actual original description occupies a subinterval of its receiving
cell's private descriptor store, after both the supplied inputs and report gap. -/
theorem private_description_interval (j : Fin dir.entries) :
    let c := cell (old j)
    let offset := (destination N cell edge port dir old live gap (.inl j)).2
    suppliedSize N cell c+gap ≤ offset ∧ offset+dir.description ≤ suppliedSize N cell c+gap+dir.entries*dir.description := by
  intro c offset
  let sc := Sum.elim (fun x : SuppliedWord N cell => x.1) (id : Fin C → Fin C)
  let sizes := Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap)
  let key := reserveID (C:=C) (suppliedID N cell edge port)
  let byRow (i : ℕ) := if h : i<dir.entries then (cell (old ⟨i,h⟩)).val else 0
  have decode (i : Fin dir.entries) : byRow i.val=(cell (old i)).val := dite_eq_left i.isLt
  have eq : offset=DataSlabs.size sc sizes c+PrivatePlacement.prefixCounts byRow dir.description j.val c.val :=
    base_private sc (cell ∘ old) key sizes dir.description byRow decode j
  have volume : DataSlabs.size sc sizes c=suppliedSize N cell c+gap := by
    rw [show DataSlabs.size sc sizes c=_ from reservedSize (fun x : SuppliedWord N cell => x.1) (supplyWidth N cell) gap c,
      dataSlabs_size]
  have prefixBound := prefix_le byRow dir.description j.val c.val
  have endBound := Nat.mul_le_mul_right dir.description (show j.val+1≤dir.entries from j.isLt)
  rw [Nat.add_mul,Nat.one_mul] at endBound
  omega

end Packing.RoutingOutputs.NativeDemands

namespace DiagonalTallyCellReports.ReportDirectory

open Crossing Packing Packing.CellAddresses Packing.BundleDirectory RoutingISA
open Packing.RoutingOutputs.NativeDemands
open scoped Classical

/-- All compact rows of an actual routed source have disjoint report and
descriptor regions once the report tail and per-cell volume fit the native
arena. The private header address is the one from the typed native demand. -/
theorem source_description_intervals {D C ns np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ns) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap start stride : ℕ) (l : ReportLayout) (src : Fin dir.entries → ReportBundle)
    (state : N.Site → Packing.Inherited.Site) (team : ℕ) (who size : ℕ → ℕ) (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (slots : ∀ j, (src j).header.siteSlot=start+(cell (old j)).val*stride+
      (destination N cell edge port dir old live gap (.inl j)).2)
    (strideBound : ∀ c : Fin C, suppliedSize N cell c+gap+dir.entries*dir.description ≤ stride) :
    let key := fun v => (cell v).val
    let rows := sourceCells l (cell ∘ old) src team who (fun c => start+c*stride) (fun n => suppliedSize N key n) size digits
    (∀ c∈rows,c.tailWidth≤gap) → SiteIntervals rows dir.description stride := by
  intro key rows tail c hc b hb
  have mem := hc
  change c ∈ ((List.range C).filter _).map _ at mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  change b ∈ (sourceRows (cell ∘ old) i).map src at hb
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
  have eq : (cell (old j)).val=i := mem_sourceRows.mp hj
  let home := cell (old j)
  have keyWidth : suppliedSize N key i=suppliedSize N cell home := by
    rw [←eq]
    exact (FiniteEvaluator.Merged.CellKey.bankSizes N cell Fin.valEmbedding home state).2.2
  have within := private_description_interval N cell edge port dir old live gap j
  have reportGap := tail _ hc
  have storage := strideBound home
  change start+i*stride+suppliedSize N key i+_≤(src j).header.siteSlot ∧
    (src j).header.siteSlot+dir.description ≤ start+i*stride+stride
  rw [slots,eq,keyWidth]
  dsimp only [home] at storage ⊢
  omega

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCanonicalFragmentPlacements
section
/-! # Canonical private and live entries at a returned fragment bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing RoutingISA Directory CellAddresses CellAddressCircuit CellAddressPhysical
open Diagonal.ExternalSew

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
local notation3 (prettyPrint := false) "priv" => privatePair N cell edge port dir old live gap

/-- Once the report's supplied column has been read, every canonical original cell box
starts past it. The stronger displacement includes every bit of its reserved report gap. -/
theorem private_after_returned_supply (out : ℕ → ℕ) (base : ℕ)
    (counts : ∀ c : Fin C, out (base+c.val)=suppliedSize N cell c) (j : Fin dir.entries) :
    out (base+(priv j.val).1)+gap ≤ (priv j.val).2 := by
  have hk := keyPair N cell edge port dir old live gap (.inl j)
  have owner : (priv j.val).1=(cell (old j)).val := congrArg Prod.fst hk
  have slot : (priv j.val).2=(destination N cell edge port dir old live gap (.inl j)).2 := congrArg Prod.snd hk
  rw [owner,counts,slot]
  exact (private_description_interval N cell edge port dir old live gap j).1

end Packing.RoutingOutputs.NativeDemands

namespace Diagonal.ExternalSew

open Crossing Packing Packing.RoutingOutputs Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank


variable {D C ne np R V g r w link J desc : ℕ}
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C)
    (edge : N.Edge ↪ Fin ne) (port : FreeBlock R V ↪ Fin np) (old : Fin J ↪ N.Site) (gap : ℕ)
local notation3 (prettyPrint := false) "dir" => freeDirectory R r w link V g J desc
local notation3 (prettyPrint := false) "live" => Function.Embedding.refl (FreeBlock R V)

/-- The canonical signed directory locates every free block by its supplied-port slab
even if its cell has emitted no positive private description. -/
theorem live_pair_slots :
    LivePlacement N cell edge port (NativeDemands.livePair N cell edge port dir old live gap) := by
  intro a
  refine (NativeDemands.keyPair N cell edge port dir old live gap (.inr a)).trans ?_
  apply Prod.ext
  · rfl
  change DataSlabs.base
    (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) id) (cell ∘ old))
    (numbered (reserveID (C:=C) (suppliedID N cell edge port)))
    (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap)) (fun _ : Fin J => desc))
    (.inl (.inl (suppliedPort N cell a)))=_
  rw [base_supplied,reserve_val,base_supplied]
  exact dataSlabs_base N cell edge port _ (.inr ⟨a,rfl⟩)

/-- The signed live directory uses the actual supplied row and offset of every
free block, as measured by the original returned geometry. -/
theorem canonical_live_placement {ns levels k b rw : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ)
    (site : N.Site ↪ Fin ns) (F : Fields ns ne np C levels k b σ) (x : σ → Bool)
    (net : Represents N cell aux site edge port F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^b)
    (frame origin : ℕ) (before after : ℕ → ℕ)
    (img : Image F (site ∘ old) (port ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout frame origin ne C J desc gap).Image before J after)
    (room : (privateLayout frame origin ne C J desc gap).Fits rw before) :
    LivePlacement N cell edge port (NativeDemands.livePair N cell edge port dir old live gap) := by
  have keys := NativeDemands.returned_key_placements N cell edge port dir old live gap (fun _ => rfl)
    aux site F x net ids wireFit frame origin before after img run room
  have actual := live_placement_of_image N cell edge port aux site F net ids wireFit old frame origin desc gap before after img run
  exact fun a => (keys (.inr a)).trans (actual a)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSparsePatchedCells
section
/-! # Field-cell preparation on the actual patched and compressed RAM

The original chunk headers and private sections are read before the
supplemental splice. The sparse writer then replaces the exterior operands.
The same returned memory gives the owner, scalar report lengths, packet
descriptors and compressed bits required by the two finite private calls.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.SparseTasks

open VPVNP.BurstRAM RoutingISA Evaluator CellPacket CellPacket.Supplement

variable {w : ℕ} {pub : Arg → Word w} {m : Memory w} (X : Inputs pub m)

/-- Frame, count and scalar tail fields at the actual RAM after the supplemental patch. -/
structure PatchedFields (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (mem : Memory w) : Prop where
  frame : l.Fields (readings mem)
  width : readings mem (l.frame+30)=w
  count : readings mem (l.frame+90)=l.before raw l.cells
  owners : ∀ c < l.cells, readings mem (l.call c)=l.owner raw c
  tails : ∀ c < l.cells, readings mem (l.tails+c)=raw (l.tails+c)

/-- Transport the genuine task publication through the supplemental stores.
The rank and owner words come from the native builder on the exact stable
bucket image. The tail words remain the actual per-global-cell report sizes. -/
theorem Inputs.patched_fields {Site : Type} (ready : X.Ready) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (src : ℕ → Batch.Owned Site) (merge : X.merge=fun i => (src i).cell)
    (width : X.bucketImage (X.tasks.frame+30)=w)
    (control : ∀ k < 8, ¬X.tasks.outputAt (X.tasks.control+k))
    (apart : Reports.MetaOutside X.tasks X.count src) : PatchedFields X.tasks X.bucketImage X.patched := by
  let l := X.tasks
  have built := X.built_words ready mac s
  have keep (a : ℕ) (h : ∀ i < X.count, (src i).cell.Outside a) :
      readings X.patched a=l.published X.bucketImage a := by
    have original := congrArg Fin.val (Batch.preserve X.built X.merge (i:=0) (Nat.zero_le X.count)
      a (fun i _ hi => merge ▸ h i hi))
    exact original.trans (congrFun built a)
  have frame (k : ℕ) (hk : k < 112) (ne : k≠90) :
      readings X.patched (l.frame+k)=X.bucketImage (l.frame+k) :=
    (keep _ (fun i hi => (apart i hi).1 k hk)).trans (l.published_field X.bucketImage ready.taskRoom ne hk)
  have header (k : ℕ) (hk : k < 8) : readings X.patched (l.control+k)=X.bucketImage (l.control+k) :=
    (keep _ (fun i hi => (apart i hi).2.1 k hk)).trans (Batch.task_published_outside l X.bucketImage _ (control k hk))
  have live : l.Fields (readings X.patched) := by
    obtain ⟨a,b,c,d,e,f,g,h⟩ := ready.taskFields.outer
    obtain ⟨i,j,k,p,q,r,t,v⟩ := ready.taskFields.header
    exact ⟨⟨(frame 0 (by decide) (by decide)).trans a,(frame 7 (by decide) (by decide)).trans b,
      (frame 14 (by decide) (by decide)).trans c,(frame 15 (by decide) (by decide)).trans d,
      (frame 72 (by decide) (by decide)).trans e,(frame 87 (by decide) (by decide)).trans f,
      (frame 89 (by decide) (by decide)).trans g,(frame 92 (by decide) (by decide)).trans h⟩,
      ⟨(header 0 (by decide)).trans i,(header 1 (by decide)).trans j,(header 2 (by decide)).trans k,
       (header 3 (by decide)).trans p,(header 4 (by decide)).trans q,(header 5 (by decide)).trans r,
       (header 6 (by decide)).trans t,(header 7 (by decide)).trans v⟩⟩
  refine ⟨live,(frame 30 (by decide) (by decide)).trans width,?_,?_,?_⟩
  · exact (keep _ (fun i hi => (apart i hi).1 90 (by decide))).trans (Function.update_self ..)
  · intro c hc
    exact (keep _ (fun i hi => ((apart i hi).2.2 c hc).2)).trans (l.published_owner X.bucketImage ready.taskRoom hc)
  · intro c hc
    exact (keep _ (fun i hi => ((apart i hi).2.2 c hc).1)).trans
      (Batch.task_published_outside l X.bucketImage _ (ready.taskRoom.input c hc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))

/-- Genuine patched task headers, original descriptors and private chunk
sources suffice for both finite calls at the computed compressed memory. -/
theorem Inputs.cells_prepared {Site : Type} {F : Type*} [Fintype F] {n : ℕ}
    (ready : X.Ready) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (src : ℕ → Batch.Owned Site) (fields : ℕ → SparseExterior.Field) (digits : ℕ → ℕ)
    (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool)
    (merge : X.merge=fun i => (src i).cell) (width : X.bucketImage (X.tasks.frame+30)=w)
    (controlClear : ∀ k < 8, ¬X.tasks.outputAt (X.tasks.control+k)) (splice : Reports.MetaOutside X.tasks X.count src)
    (count : X.count=X.tasks.before X.bucketImage X.tasks.cells) (total : X.exterior.count=X.count)
    (table : X.exterior.tasks=X.tasks.tasks)
    (original : ∀ i < X.count, ScheduleClock.MergeFields (src i) X.tasks.tasks X.controls i X.built)
    (ranges : ScheduleClock.MergeRanges src X.count X.tasks.tasks X.controls)
    (safe : SparseExterior.Protected X.exterior X.owned (fun i => (src i).typed))
    (apart : Reports.SparseMetaOutside X.tasks X.exterior X.owned)
    (arenas : X.tasks.Arenas X.bucketImage w (fun i => (X.owned i).typed X.exterior (src i).typed))
    (control : X.tasks.SourceRange X.tasks.control 8) (tails : X.tasks.SourceRange X.tasks.tails X.tasks.cells)
    (call : ∀ i < X.count, (src i).callRow=X.tasks.call (TypedTaskBuilder.globalCell X.tasks X.bucketImage i))
    (zero : ∀ i < X.count, (src i).extra=[])
    (field : ∀ i < X.count, (X.owned i).field=fields (TypedTaskBuilder.globalCell X.tasks X.bucketImage i))
    (data : ∀ i < X.count, (X.owned i).field.tail=FiniteScalarRounds.stream F (claims i))
    (tail : ∀ i < X.count, X.bucketImage (X.tasks.tails+TypedTaskBuilder.globalCell X.tasks X.bucketImage i)=
      (FiniteScalarRounds.stream F (claims i)).length)
    (scalar : ∀ i < X.count, 2*digits i*Fintype.card F < CompactMachine.nativeClock n)
    (cap : ∀ i < X.count, (((X.owned i).typed X.exterior (src i).typed).cell.burst w).length≤TeamScales.width n (1/2))
    (legal : ∀ i < X.count, (src i).placed.directory.ProfileWidths ∧
      SparseExterior.clock w (src i).placed.directory (src i).placed.privateWires (X.owned i).field ≤ n^25) :
    let cells := Reports.sparseInputs X.tasks X.bucketImage (fun i => (X.owned i).supplemental X.exterior (src i)) fields digits claims
    Cells.Prepared cells pub X.imageMemory n (.sparse fields) ∧
      ∀ c < X.tasks.cells, readings X.imageMemory (X.tasks.call c)=X.tasks.owner X.bucketImage c := by
  intro cells
  let ret := (return_unique X ready mac s).exists.choose
  have final := (return_facts X ready ret).2.2
  have wordEq := X.eq_imageMemory ret.val.2.2 final
  have post : readings X.imageMemory=X.image := wordEq ▸ final
  have scalars := X.patched_fields ready mac s src merge width controlClear splice
  have source (i : ℕ) (hi : i < X.exterior.count) :
      (src i).typed.Stored X.patched X.exterior.tasks i ∧
      WordsAt (readings X.patched) (src i).typed.cell.descriptorBase (descriptors (src i).typed.cell.chunks) ∧
      ∀ c ∈ (src i).typed.cell.chunks, c.Stored (readings X.patched) := by
    rw [Inputs.patched,merge,table]
    exact ranges.sources X.built original i (total ▸ hi)
  have readyCells := Reports.sparsePrepared pub X.patched X.imageMemory X.tasks X.bucketImage src X.exterior
    X.owned fields digits claims ready.taskFrame scalars.frame scalars.width scalars.count (total.trans count) table post
    safe apart ready.taskRoom arenas control tails (fun i hi => (source i hi).1)
    (fun i hi => (source i hi).2.1) (fun i hi => (source i hi).2.2) scalars.owners
    (total ▸ call) (total ▸ zero) (total ▸ field) (fun i hi => field i (total ▸ hi) ▸ data i (total ▸ hi))
    (fun i hi => (scalars.tails _ (TypedTaskBuilder.global_spec X.tasks X.bucketImage (count ▸ total ▸ hi)).1).trans (tail i (total ▸ hi)))
    (total ▸ scalar) (total ▸ cap) (total ▸ legal)
  refine ⟨readyCells,?_⟩
  intro c hc
  have actual := SparseExterior.written_preserve X.exterior X.owned (readings X.patched) (i:=0)
    (Nat.zero_le X.exterior.count) (X.tasks.call c) (fun j _ hj => ((apart j hj).2.2 c hc).2)
  exact (congrFun post _).trans (actual.trans (scalars.owners c hc))

end FiniteEvaluator.SparseTasks

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSparseCellWindows
section
/-! # Compressed field-cell operands in the actual signed task windows

The public owner and scratch starts are read from the seven-word task table.
The fixed-stride compressed region lies strictly below that table. The
frame, scalar tail words and global call owner survive all sparse updates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Evaluator DiagonalTallyAllocation FiniteEvaluator SparseExterior CellPacket.Supplement


variable (a : Layout) (team frame offsets ctl count w : ℕ) (raw : ℕ → ℕ)
variable (os : ℕ → SparseExterior.Owned)
local notation "l" => a.tasks team frame offsets ctl
local notation "sl" => batchLayout a frame ctl count

/-- Every scalar and call field needed after exterior encoding is outside
all sparse writes. Both the allocation header and the per-cell scalar tails
are true retained input ranges of the private dispatcher. -/
theorem Layout.field_windows (place : a.SparsePlacement frame ctl)
    (global : ∀ i < count, (os i).global<a.fragments.cells) (width : ∀ i < count, (os i).field.bytes.length≤a.fragments.stride) :
    Reports.SparseMetaOutside l sl os ∧ (l).SourceRange ctl 8 ∧ (l).SourceRange (l).tails (l).cells ∧
      ∀ k < 8, ¬(l).outputAt (ctl+k) := by
  have ord := a.sparse_order place.cells
  have early := place.beforeControl
  have base := place.beforeBank
  have frag : a.fragments.start≤a.fragments.external := by
    dsimp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors,FragmentArena.Layout.triples,
      FragmentArena.Layout.pairs,FragmentArena.Layout.quads]; omega
  have below : ctl+8≤a.fragments.external := by omega
  have extent : a.before.tailWidths+a.cube.cells≤a.before.limit := by
    rw [a.before.footprint]
    change a.before.start+a.cube.cells≤a.before.start+16*a.p.report.cells+_+_
    have h := place.cells
    omega
  have old : a.fragments.limit≤a.before.tailWidths := le_rfl
  have limit : a.fragments.external≤a.fragments.limit := by
    dsimp only [FragmentArena.Layout.limit,FragmentArena.Layout.counts]; omega
  have calls : a.before.limit≤(l).scratch := by
    change a.before.limit≤a.before.limit+3*a.cube.cells+7*a.cube.cells
    omega
  have tailLo : a.fragments.limit≤a.before.limit := old.trans ((Nat.le_add_right ..).trans extent)
  refine ⟨?_,⟨(below.trans limit).trans (tailLo.trans calls),.inl ((below.trans limit).trans tailLo)⟩,
    ⟨extent.trans calls,.inl extent⟩,?_⟩
  · intro i hi
    have safe {addr : ℕ} (h : inputRegion a count addr) := inputRegion_outside a frame ctl count os global width hi h
    refine ⟨fun k hk => safe (.inl (by change frame+k<a.fragments.external; omega)),
      fun k hk => safe (.inl (by change ctl+k<a.fragments.external; omega)),?_⟩
    intro c hc
    change c<a.cube.cells at hc
    refine ⟨safe (.inr (.inl ⟨?_,?_⟩)),safe (.inr (.inl ⟨?_,?_⟩))⟩
    · change a.fragments.limit≤a.before.tailWidths+c; omega
    · change a.before.tailWidths+c<a.before.limit+3*a.cube.cells; omega
    · change a.fragments.limit≤a.before.limit+3*c; omega
    · change a.before.limit+3*c<a.before.limit+3*a.cube.cells; omega
  · intro k hk
    change ¬((a.before.limit+3*a.cube.cells ≤ ctl+k ∧ _) ∨
      (∃ c < a.cube.cells, ctl+k=a.before.limit+3*c) ∨ ctl+k=frame+90)
    rintro (⟨_,_⟩|⟨c,_,_⟩|h) <;> omega

/-- The observed seven task words determine the allocator's scratch, burst
and dispatch row for the genuine compact rank. -/
private theorem task_starts (t : TypedTaskBuilder.Layout) (mem : ℕ → ℕ) (built : Memory w)
    (room : t.Room mem w) (published : readings built=t.published mem) (i : ℕ) (hi : i<t.before mem t.cells)
    (row : TypedBatch.Task) (stored : row.Stored built t.tasks i) :
    let c := TypedTaskBuilder.globalCell t mem i
    row.callRow=t.call c ∧ row.cell.scratchBase=t.scratch+t.scratchStride*c ∧
      row.cell.burstBase=t.bursts+t.burstStride*c := by
  intro c
  obtain ⟨hc,own,rank⟩ := TypedTaskBuilder.global_spec t mem hi
  change t.before mem c=i at rank
  have get (k : Fin 7) : readings built (t.tasks+7*i+k.val)=(t.row mem c)[k.val]'(by simpa only [TypedTaskBuilder.Layout.row,List.length_cons,List.length_nil] using k.isLt) := by
    have selected := t.image_word mem room hc le_rfl own k
    have fresh := room.outputs.2
    rw [rank] at selected
    rw [published,TypedTaskBuilder.Layout.published,Function.update_of_ne (by omega : t.tasks+7*i+k.val≠t.frame+90)]
    exact selected
  obtain ⟨_,_,_,_,scratch,burst,call⟩ := stored
  exact ⟨call.symm.trans (get 6),scratch.symm.trans (get 4),burst.symm.trans (get 5)⟩

/-- All allocation fields for the sparse finite private cell call follow from
the real seven-word headers, their source-window endpoints and compressed
payload sizes. The global cells are recovered by compact rank. -/
theorem Layout.compressed_arenas {Site : Type} (src : ℕ → Batch.Owned Site) (built : Memory w)
    (room : (l).Room raw w) (published : readings built=(l).published raw)
    (card : count=(l).before raw (l).cells) (stored : ∀ i < count, (src i).typed.Stored built (l).tasks i)
    (global : ∀ i < count, (os i).global<a.fragments.cells)
    (width : ∀ i < count, (os i).field.bytes.length≤a.fragments.stride)
    (descriptors : ∀ i < count, (src i).typed.cell.descriptorBase+3*(src i).typed.cell.chunks.length≤a.before.limit)
    (chunks : ∀ i < count, ∀ c ∈ (src i).typed.cell.chunks, c.endSource≤a.before.limit)
    (sizes : ∀ i < count, ((os i).typed sl (src i).typed).cell.payload.length≤a.p.scratchStride ∧
      (((os i).typed sl (src i).typed).cell.burst w).length≤a.p.burstStride) :
    (l).Arenas raw w (fun i => (os i).typed sl (src i).typed) ∧
      ∀ i < count, (src i).callRow=(l).call (TypedTaskBuilder.globalCell l raw i) := by
  have starts (i : ℕ) (hi : i<count) := task_starts w l raw built room published i (card ▸ hi) (src i).typed (stored i hi)
  have below : a.fragments.counts≤a.before.limit := by
    rw [a.before.footprint]
    have before : a.before.start=a.fragments.limit := rfl
    have after : a.fragments.counts≤a.fragments.limit := by dsimp only [FragmentArena.Layout.limit]; omega
    omega
  have source (base size : ℕ) (small : base+size≤a.before.limit) : (l).SourceRange base size :=
    ⟨small.trans (by change a.before.limit≤a.before.limit+3*a.cube.cells+7*a.cube.cells; omega),.inl small⟩
  constructor
  · constructor
    · change a.before.limit+3*a.cube.cells≤a.before.limit+3*a.cube.cells+7*a.cube.cells; omega
    · exact le_rfl
    · exact le_rfl
    · exact fun i hi => starts i (card ▸ hi)
    · exact fun i hi => source _ _ (descriptors i (card ▸ hi))
    · intro i hi
      exact source _ _ ((output_windows a frame ctl count os global width i (card ▸ hi)).2.1.trans below)
    · intro i hi c hc
      have e := chunks i (card ▸ hi) c hc
      exact ⟨e.trans (by change a.before.limit≤a.before.limit+3*a.cube.cells+7*a.cube.cells; omega),.inl e⟩
    · exact fun i hi => sizes i (card ▸ hi)
  · exact fun i hi => (starts i hi).1

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSparseCellSections
section
/-! # Original finite cell sections in the signed sparse arena

The genuine geometric prefix, private box chunks, patched geometry suffix
and merged count occupy their published ranges. Their endpoints protect
the metadata and supply the input bounds of the sparse finite dispatcher.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Evaluator CellSparse CellSparse.Packet CellPacket CellPacket.Supplement
open DiagonalTallyAllocation FiniteEvaluator SparseExterior TypedTaskBuilder

variable {Site : Type} (a : Layout)

/-- Bounds on the actual original chunk stream and patched geometric suffix.
These are read from their published locations in the signed sparse arena. -/
structure Layout.CellSections (o : Batch.Owned Site) : Prop where
  prefixEnd : o.placed.descriptorBase+(descriptors (prefixChunks o.placed)).length=o.layout.tail
  descriptors : o.layout.tail+12≤a.fragments.external
  inputs : ∀ c ∈ prefixChunks o.placed, c.endSource≤a.fragments.external
  geometry : o.geometry+1+(o.placed.rows.flatMap record).length+(fieldList vector o.placed.reports).length≤a.fragments.external
  merged : a.fragments.limit≤o.layout.merged ∧ o.layout.merged+1≤a.before.limit
  supplement : a.fragments.limit≤o.layout.supplement ∧ o.layout.supplement+(o.extra.flatMap record).length≤a.before.limit

/-- All patched descriptor, original-box, geometry and count sources end below
the typed task windows, including empty records. -/
theorem Layout.CellSections.ranges {o : Batch.Owned Site} (sections : a.CellSections o) :
    o.typed.cell.descriptorBase+3*o.typed.cell.chunks.length≤a.before.limit ∧
      ∀ c ∈ o.typed.cell.chunks, c.endSource≤a.before.limit := by
  have low : a.fragments.external≤a.before.limit := by
    rw [a.before.footprint]
    have start : a.before.start=a.fragments.limit := rfl
    have room : a.fragments.external≤a.fragments.limit := by dsimp only [FragmentArena.Layout.limit,FragmentArena.Layout.counts]; omega
    omega
  have prefixEnd := sections.prefixEnd
  rw [descriptors_length] at prefixEnd
  constructor
  · change o.placed.descriptorBase+3*(prefixChunks o.placed++tailChunks o.layout o.placed o.geometry o.extra).length≤_
    rw [List.length_append,show (tailChunks o.layout o.placed o.geometry o.extra).length=4 from rfl,Nat.mul_add,←Nat.add_assoc,prefixEnd]
    exact sections.descriptors.trans low
  · intro c hc
    change c ∈ prefixChunks o.placed++tailChunks o.layout o.placed o.geometry o.extra at hc
    rcases List.mem_append.mp hc with before|after
    · exact (sections.inputs c before).trans low
    · simp only [tailChunks,List.mem_cons,List.not_mem_nil,or_false] at after
      have geom := sections.geometry.trans low
      have merged := sections.merged.2
      have supplement := sections.supplement.2
      rcases after with rfl|rfl|rfl|rfl <;> simp only [Chunk.endSource,List.length_cons,List.length_nil] <;> omega

variable {w : ℕ} (team frame offsets ctl live ports : ℕ) (raw : ℕ → ℕ)
variable (placed : ℕ → Placed Site) (geometry : ℕ → ℕ) (extra : ℕ → List Record)
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "src" => Batch.produced R raw placed geometry extra
local notation "taskCount" => TypedTaskBuilder.Layout.before (CellControlRows.Layout.toLayout R) raw (TypedTaskBuilder.Layout.cells (CellControlRows.Layout.toLayout R))

/-- All primary words, eight task controls, per-cell report tails and global
call owners are disjoint from the real merged counts and twelve patched
descriptor words of every owned cell. -/
theorem Layout.produced_meta (place : a.SparsePlacement frame ctl)
    (room : (R).toLayout.Room raw w)
    (span : ∀ c < (R).cells, raw ((R).sorted+(R).padded+((R).stops+c))-raw ((R).sorted+(R).padded+c)-1=
      3*((placed c).parts.length+3)) : Reports.MetaOutside (R).toLayout taskCount src := by
  have order := a.sparse_order place.cells
  have frag : a.fragments.start≤a.fragments.limit := by rw [a.fragments.footprint]; omega
  have bank : a.cube.cellBank≤a.before.merged := order.1.trans (order.2.1.trans (frag.trans order.2.2.1))
  have tails : a.before.tailWidths+a.cube.cells≤a.before.merged := by
    have cells := place.cells
    dsimp only [BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement]
    change a.before.tailWidths+a.cube.cells≤a.before.tailWidths+a.p.report.cells+_+_
    omega
  have low : a.cube.cellBank≤a.before.tailWidths := order.1.trans (order.2.1.trans frag)
  have limit : a.before.merged+a.cube.cells≤a.before.limit :=
    order.2.2.2.1.trans ((Nat.le_add_right ..).trans order.2.2.2.2.1)
  intro i hi
  obtain ⟨merged,_,endAt,beginAt⟩ := produced_addresses R raw placed geometry extra room hi span
  have gc : globalCell (R).toLayout raw i<a.cube.cells := (global_spec (R).toLayout raw hi).1
  change (src i).layout.merged=a.before.merged+globalCell (R).toLayout raw i at merged
  change (src i).layout.tail+12<a.p.sorted+a.p.padded at endAt
  change a.p.sorted≤(src i).layout.tail at beginAt
  have before := place.beforeBank
  have primary := place.primary
  have ctlStart := place.beforeControl
  have sorted := place.sortedBank
  have away (z : ℕ) (sort : z<a.p.sorted ∨ a.p.sorted+a.p.padded≤z)
      (mrg : z<a.before.merged ∨ a.before.merged+a.cube.cells≤z) : (src i).cell.Outside z := by
    change z≠(src i).layout.merged ∧ (z<(src i).layout.tail ∨ (src i).layout.tail+12≤z)
    omega
  refine ⟨fun j hj => away (frame+j) (.inl (by omega)) (.inl (by omega)),?_,?_⟩
  · intro j hj
    have sep := place.controller
    exact away (ctl+j) (by omega) (.inl (by omega))
  · intro c hc
    change c<a.cube.cells at hc
    exact ⟨away (a.before.tailWidths+c) (.inr (by omega)) (.inl (by omega)),
      away (a.before.limit+3*c) (.inr (by omega)) (.inr (by omega))⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedProducedSections
section
/-! # Source intervals of the actual signed sparse tasks

The public packet supplies the geometry beneath the sorted marker bank. Each
opaque chunk instead uses its receiving site's bounded slot. After the two
sources are concatenated, only the per-cell supplement and its merged count
address the later report allocation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Evaluator Evaluator.ScheduleClock CellPacket CellPacket.Supplement CellSparse
open CellSparse.Packet CellSparse.Packet.Source DiagonalTallyAllocation TypedTaskBuilder


variable {Site : Type} {w : ℕ} (a : Layout) (team frame offsets ctl live ports : ℕ)
    (raw : ℕ → ℕ) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)

set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "src" => Batch.produced R raw p geom extra
local notation "num" => (R).before raw (R).cells

/-- In native owner order every row of the genuine descriptor prefix and all
supplemental/merged operands lie in the sparse writer's protected source regions.
Only opaque slots that occur in a particular cell's packet require a bound. -/
theorem Layout.produced_signed_sections (place : a.SparsePlacement frame ctl)
    (room : (R).toLayout.Room raw w)
    (span : ∀ c < (R).cells, raw ((R).sorted+(R).padded+((R).stops+c))-raw ((R).sorted+(R).padded+c)-1 =
      3*((p c).parts.length+3))
    (publicEnd : ∀ c < (R).cells, (p c).publicBase+((p c).parts.flatMap Part.publicBuffer).length ≤ (R).sorted)
    (geometry : ∀ c < (R).cells, geom c=(p c).publicBase+((prefixParts (p c)).flatMap Part.publicBuffer).length)
    (slots : ∀ c < (R).cells, ∀ j, Sum.inr j ∈ (p c).boxes →
      (p c).slot j+(p c).headerWidth+(boxBody ((p c).factors j)).length ≤ a.fragments.external)
    (supp : ∀ c < (R).cells, ((extra c).flatMap record).length ≤ (R).stride)
    (ends : ∀ i < num, (src i).placed.descriptorBase+(descriptors (prefixChunks (src i).placed)).length=(src i).layout.tail)
    {i : ℕ} (hi : i < num) : a.CellSections (src i) := by
  let c := globalCell (R).toLayout raw i
  have hc : c < (R).cells := (global_spec (R).toLayout raw hi).1
  have order := a.sparse_order place.cells
  have stop : a.fragments.start ≤ a.fragments.external := by
    dsimp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors,FragmentArena.Layout.triples,
      FragmentArena.Layout.pairs,FragmentArena.Layout.quads]
    omega
  have sorted : (R).sorted+(R).padded ≤ a.fragments.external :=
    place.sortedBank.trans (order.1.trans (order.2.1.trans stop))
  have positions := produced_addresses R raw p geom extra room hi span
  have whole : (p c).parts=prefixParts (p c)++[.publicWords (fieldList record (p c).rows++fieldList vector (p c).reports)] := rfl
  have atEnd := publicEnd c hc
  rw [whole,List.flatMap_append,List.flatMap_singleton] at atEnd
  simp only [Part.publicBuffer,List.length_append] at atEnd
  have old := chunk_intervals (p c).slot (p c).headerWidth (p c).factors (prefixParts (p c)) (p c).publicBase
    (R).sorted 0 a.fragments.external (by omega) (by
      intro j member
      have inside : Sum.inr j ∈ (p c).boxes := by
        obtain h | h := List.mem_cons.mp member
        · contradiction
        · obtain ⟨b,hb,eq⟩ := List.mem_map.mp h
          cases b with
          | inl fs => contradiction
          | inr k => cases eq; exact hb
      exact ⟨Nat.zero_le _,slots c hc j inside⟩)
  have lower : a.fragments.limit ≤ a.before.supplement := Nat.le_add_right ..
  have total := Nat.mul_le_mul_right a.before.bound.supplementStride (Nat.succ_le_of_lt (hc.trans_le place.cells))
  rw [Nat.succ_mul] at total
  change c*a.before.bound.supplementStride+a.before.bound.supplementStride ≤ a.before.bound.cells*a.before.bound.supplementStride at total
  have tail : a.before.supplement+a.before.bound.cells*a.before.bound.supplementStride ≤ a.before.limit := by
    change a.before.counters ≤ a.before.limit
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four,BeforeTasks.merged]
    omega
  have upper := supp c hc
  change ((extra c).flatMap record).length ≤ a.before.bound.supplementStride at upper
  refine ⟨ends i hi,positions.2.2.1.le.trans sorted,?_,?_,?_,?_⟩
  · intro chunk member
    rcases old chunk member with lo | ⟨_,h⟩
    · exact lo.trans ((Nat.le_add_right ..).trans sorted)
    · exact h
  · change geom c+1+((p c).rows.flatMap record).length+(fieldList vector (p c).reports).length ≤ a.fragments.external
    rw [geometry c hc]
    simp only [fieldList,List.length_cons] at atEnd ⊢
    omega
  · change a.fragments.limit ≤ a.before.merged+c ∧ a.before.merged+c+1 ≤ a.before.limit
    have bound : c+1 ≤ a.cube.cells := hc
    have merged := order.2.2.1
    have later := order.2.2.2.1
    have last := order.2.2.2.2.1
    omega
  · change a.fragments.limit ≤ a.before.supplement+a.before.bound.supplementStride*c ∧
      a.before.supplement+a.before.bound.supplementStride*c+((extra c).flatMap record).length ≤ a.before.limit
    rw [Nat.mul_comm a.before.bound.supplementStride c]
    omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0114
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalOuterBirthInputs
section
/-! # Original physical birth lanes through the attained enriched outer history

At each tracked power slot, its private program and its mathematical selected
table pull the very same incidence words back through the entire replay.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Diagonal.ExternalSew Diagonal.CellEntries Diagonal.CellEntries.EnrichedOuterReplay
open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Site.Lineage PublicCapacity

open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

universe u
variable {D m start T exp : ℕ} [NeZero D] {K E P Team Param Gadget : Type} [Field K] [Field E]
    [Fintype P] [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, State S start P bits shape W t → Prop} {deep : S.floor+1+S.drop*T ≤ start}
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

/-- Enumerate the tracked team labels in the same nested order as the replay. -/
noncomputable local instance {n : ℕ} : Fintype (Port (fan S) Team n) := Replay.batchFinite (fan S) Team n

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {width : ℕ → ℕ}
    (M : Epoch.{u} deep ht good V width) (rows : M.F.SiteRows) {oldCap newCap : ℕ}
    (oldPort : Port (fan S) P t ↪ Fin oldCap) (nextPort : Port (fan S) P (t+1) ↪ Fin newCap)
    (fieldRows : M.FieldRows rows oldPort nextPort) (number : e.Entry → ℕ)
    (c : Fin (fan S) → Admissible good t)
    (old : ∀ j, @Site.Programs D _ (portFintype (k := fan S) (P := P) (b := t)) _ (c j).val.pack.layout)
    (tag : ∀ i, Tracked (Port (fan S) Team t) Param Gadget exp (c i).val.pack.layout)

include fieldRows in
/-- Every saved birth input lane at the selected power slot is the lane
read by the same retained child program before this epoch. -/
theorem privatePrograms_birthInput (q : (M.choice c).Index) (w : PowerSlot (Port (fan S) Team (t+1)) Param exp)
    (x : PowerInput ((M.choice c).term q).val.pack.layout) :
    let : Fintype (Port (fan S) P t) := portFintype
    let : Fintype (Port (fan S) P (t+1)) := portFintype
    let v := (emit M y hy pos c tag q).words.site w
    let v' := (tag w.1.1).words.site (w.1.2,w.2)
    birthInput ((M.choice c).term q).val.pack.layout ((M.choice c).term q).val.rows.edge nextPort
      v (M.privatePrograms rows c old number q v) x =
      birthInput (c w.1.1).val.pack.layout (c w.1.1).val.rows.edge oldPort v' (old w.1.1 v')
        (emitPowerInput y hy pos M c tag q w x) := by
  let : Fintype (Port (fan S) P t) := portFintype
  let : Fintype (Port (fan S) P (t+1)) := portFintype
  let run := M.run c
  let init := M.installedPrivatePrograms rows c old
  let input := fun i => EnrichedSiteReplay.installed run i (tag i)
  let final := ((M.choice c).term q).val.pack.layout
  let v := (emit M y hy pos c tag q).words.site w
  let v' := (tag w.1.1).words.site (w.1.2,w.2)
  let edge := fieldRows.layout.edges S.rounds (run.root q)
  let port := Flat.portRows S.rounds (rows.ports S.rounds)
  let progs := M.privatePrograms rows c old number q
  let f₁ := portFintype (k := fan S) (P := P) (b := t+1)
  let f₀ := instFintypeProd (Fin (fan S)) (Port (fan S) P t)
  let flatProgs := M.F.flatPrivatePrograms M.saveNames rows number run.flat init q
  have atFinal := birthInput_numbered final edge nextPort v (progs v) _ fieldRows.outputCap (fieldRows.outputRows c q) x
  have atPorts := birthInput_portNumbered final edge port progs nextPort fieldRows.outputPortCap fieldRows.outputPorts v x
  have changed := birthInput_instance f₀ f₁ final edge port flatProgs v x
  let before := DenseReplay.flatPowerInput M.F y hy pos (EnrichedSiteReplay.storage M.saveNames) run.flat input q w x
  have hi := M.installedPrivatePrograms_birthInput rows oldPort nextPort fieldRows c old w.1.1 v' before
  have hs := installed_power_site M c tag w.1.1 (w.1.2,w.2)
  have atInit : birthInput (M.view 0 (run.flat w.1.1)).pack.layout (fieldRows.layout.edges 0 (run.flat w.1.1)) (rows.ports 0)
      ((input w.1.1).words.site (w.1.2,w.2)) (init w.1.1 _) before =
      birthInput (c w.1.1).val.pack.layout (c w.1.1).val.rows.edge oldPort v' (old w.1.1 v')
        (EnrichedSiteReplay.installedPowerInput run w.1.1 v' before) :=
    (congrArg (fun s => birthInput (M.view 0 (run.flat w.1.1)).pack.layout (fieldRows.layout.edges 0 (run.flat w.1.1))
      (rows.ports 0) s (init w.1.1 s) before) hs).trans hi
  have pulled := M.F.flatPrivatePrograms_birthInput M.saveNames rows fieldRows.layout number y hy pos run.flat init input q w x
  exact (atFinal.trans (atPorts.trans changed)).trans (pulled.trans atInit)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {width : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V width) (rows : ∀ n hn, (M n hn).F.SiteRows)
    {cap : ℕ → ℕ} (ports : ∀ n, Port (fan S) P n ↪ Fin (cap n))
    (fieldRows : ∀ n hn, (M n hn).FieldRows (rows n hn) (ports n) (ports (n+1)))
    (number : e.Entry → ℕ)

abbrev geometry (n : ℕ) (a : Admissible good n) := a.val.pack.layout

include fieldRows in
/-- The physical birth input at a power slot after the actual indexed outer step. -/
theorem stepPrivatePrograms_birthInput (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, @Site.Programs D _ (portFintype (k := fan S) (P := P) (b := n)) _ (c j).val.pack.layout)
    (tag : ∀ i, Tracked (Port (fan S) Team n) Param Gadget exp (c i).val.pack.layout)
    (q : (M.epoch n c).Index) (w : PowerSlot (Port (fan S) Team (n+1)) Param exp)
    (x : PowerInput ((M.epoch n c).term q).val.pack.layout) :
    let : Fintype (Port (fan S) P n) := portFintype
    let : Fintype (Port (fan S) P (n+1)) := portFintype
    let v := (advance M y hy pos n c tag q).words.site w
    let v' := (tag w.1.1).words.site (w.1.2,w.2)
    birthInput ((M.epoch n c).term q).val.pack.layout ((M.epoch n c).term q).val.rows.edge (ports (n+1))
      v (M.stepPrivatePrograms rows number hn c old q v) x =
      birthInput (c w.1.1).val.pack.layout (c w.1.1).val.rows.edge (ports n) v' (old w.1.1 v')
        (advancePowerInput y hy pos M n hn c tag w q x) := by
  let : Fintype (Port (fan S) P n) := portFintype
  let : Fintype (Port (fan S) P (n+1)) := portFintype
  let state := fun a : Admissible good (n+1) => Tracked (Port (fan S) Team (n+1)) Param Gadget exp a.val.pack.layout
  let env := fun a : Admissible good (n+1) => PowerInput a.val.pack.layout → PowerInput (c w.1.1).val.pack.layout
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  let value (a : Admissible good (n+1)) (t : state a) (p : Site.Programs a.val.pack.layout) (x' : PowerInput a.val.pack.layout) :=
    birthInput a.val.pack.layout a.val.rows.edge (ports (n+1)) (t.words.site w) (p _) x'
  let prior (x' : PowerInput (c w.1.1).val.pack.layout) := birthInput (c w.1.1).val.pack.layout (c w.1.1).val.rows.edge
    (ports n) ((tag w.1.1).words.site (w.1.2,w.2)) (old w.1.1 _) x'
  have carry {z z' : ProfileSum (Admissible good (n+1))} (he : z=z') (f : ∀ j, state (z'.term j))
      (g : ∀ j, env (z'.term j)) (p : family z') (ok : ∀ j x', value _ (f j) (p j) x' = prior (g j x')) :
      ∀ j x', value _ (OAI.Computability.BorderVNP.Diagonal.CellEntries.FactoryReplay.move (V := state) he.symm f j) (Eq.mpr (congrArg family he) p j) x' =
        prior (OAI.Computability.BorderVNP.Diagonal.CellEntries.FactoryReplay.move (V := env) he.symm g j x') := by
    subst z'
    exact ok
  unfold advance
  rw [dite_eq_left hn]
  exact carry (dite_eq_left hn) (emit (M n hn) y hy pos c tag)
    (fun j => emitPowerInput y hy pos (M n hn) c tag j w) ((M n hn).privatePrograms (rows n hn) c old number)
    (fun j => (M n hn).privatePrograms_birthInput y hy pos (rows n hn) (ports n) (ports (n+1)) (fieldRows n hn) number c old tag j w) q x

variable {Hidden : Type} (bottom : Admissible good 0)
    (base : @Site.Programs D _ (portFintype (k := fan S) (P := P) (b := 0)) _ bottom.val.pack.layout)
    (seed : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

include fieldRows in
/-- All original birth lanes agree on the actual retained owner and row-major
leaf through the complete selected outer history. -/
theorem historyPrivatePrograms_birthInput (n : ℕ) (hn : n≤T) (z : Fin ((fan S)^n) → Hidden)
    (q : (packHistory bottom M.epoch n).Index) (w : PowerSlot (Port (fan S) Team n) Param exp)
    (x : PowerInput ((packHistory bottom M.epoch n).term q).val.pack.layout) :
    let : Fintype (Port (fan S) P n) := portFintype
    let a := (packHistory bottom M.epoch n).term q
    let v := (Outer.term (geometry (good := good)) bottom M.epoch seed (advance M y hy pos) n z q).words.site w
    let : Fintype (Port (fan S) P 0) := portFintype
    let idx := portEquiv (fan S) Team n w.1
    let old := (seed (z idx.1)).words.site (idx.2,w.2)
    birthInput a.val.pack.layout a.val.rows.edge (ports n) v (M.historyPrivatePrograms rows number bottom base n hn q v) x =
      birthInput bottom.val.pack.layout bottom.val.rows.edge (ports 0) old (base old)
        (historyPowerInput y hy pos M bottom seed n hn z q w x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let h := Nat.lt_of_succ_le hn
    let H := packHistory bottom M.epoch n
    let c := fun j : Fin (fan S) => H.term (q.1 j)
    let sub := fun j : Fin (fan S) => fun i => z (copyIndex (fan S) n (j,i))
    let tag := fun j => Outer.term (geometry (good := good)) bottom M.epoch seed (advance M y hy pos) n (sub j) (q.1 j)
    let old := fun j => M.historyPrivatePrograms rows number bottom base n h.le (q.1 j)
    exact (M.stepPrivatePrograms_birthInput y hy pos rows ports fieldRows number n h c old tag q.2 w x).trans
      (ih h.le (sub w.1.1) (q.1 w.1.1) (w.1.2,w.2) _)

include fieldRows in
/-- In the flattened outer directory each retained native birth lane equals its
original input lane on the reconstructed original leaf. -/
theorem terminalPrivatePrograms_birthInput (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden)
    (w : PowerSlot (Port (fan S) Team T) Param exp)
    (x : PowerInput (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout) :
    let : Fintype (Port (fan S) P T) := portFintype
    let a := (packHistory bottom M.epoch T).term q
    let v := (terminal M y hy pos bottom seed q z).words.site w
    let : Fintype (Port (fan S) P 0) := portFintype
    let idx := portEquiv (fan S) Team T w.1
    let old := (seed (z idx.1)).words.site (idx.2,w.2)
    birthInput (flattenPack T a.val.pack).layout a.val.rows.edge (Flat.portRows T (ports T))
      v (M.terminalPrivatePrograms rows number bottom base q v) x =
      birthInput bottom.val.pack.layout bottom.val.rows.edge (ports 0) old (base old)
        (historyPowerInput y hy pos M bottom seed T le_rfl z q w ⟨x.edges,nestedPorts bits (fan S) T x.ports⟩) := by
  let : Fintype (Port (fan S) P T) := portFintype
  let a := (packHistory bottom M.epoch T).term q
  let v := (terminal M y hy pos bottom seed q z).words.site w
  exact (birthInput_flat T a.val.pack a.val.rows.edge (ports T) v
    (M.historyPrivatePrograms rows number bottom base T le_rfl q v) x).trans
    (M.historyPrivatePrograms_birthInput y hy pos rows ports fieldRows number bottom base seed T le_rfl z q w _)

end Machine
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCubeStartupWorkspace
section
/-! # The selected cube's public workspace before routing the actual descriptors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA.CubeArena
open TeamContraction.ProcessorSlots _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {a extra E dlog Q A B j : ℕ}

/-- The complete common prefix alone fits a rounded physical link before any
route table or private payload is formed. -/
theorem JointSchedule.eventually_startup_header {s : EpochScales S a extra}
    (b : JointSchedule.{u} s E dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      ∀ len : ℕ, (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) → len ≤ r*b.physical.link n := by
  have pos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have fit := Routing.eventually_fit_block (α := s.α) (ξ := (s.τ:ℝ)/5) (by positivity)
    (by linarith only [s.tau_small,s.alpha_small])
  filter_upwards [b.eventually_lengths 0,fit,eventually_ge_atTop 1] with n lengths small hn
  intro r len header
  let R := b.physical.teamsPred n+1
  have hR : 2 < R := lengths.teams.1
  let zero : Fin R → Fin R → ℕ := fun _ _ => 0
  let team : Fin R := ⟨0,by omega⟩
  have bound := small r R len hR (stretch_one ..) lengths.teams.2 header zero
    (fun u => by simp [Routing.demand,zero]) team team
  have eq : b.physical.link n = TeamScales.link ((s.τ:ℝ)/5) R n := by
    dsimp only [R]
    rw [(b.sizes hn).1]
    rfl
  rw [eq]
  omega

set_option maxRecDepth 4000 in
/-- The startup arena, true seven-word demand reservation, compiled geometry
scratch, and selected cube arena fit at one threshold. Only the physical slot
and geometry-packet inputs enter the estimate. The budget precedes every
actual geometry output or data placement. -/
theorem JointSchedule.eventually_cube_startup_workspace {K : Type*} [Field K] (cube : FixedCube K)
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
        initial.frame+112 ≤ initial.next ∧ base ≤ 2*r*n ∧ 0 < arena.header.d ∧ 0 < arena.header.blocks ∧
          1000000 < 2^w ∧ 1000000*X < 2^w ∧ arena.stop < 2^w ∧
          ∀ pp lp, (dir.directory pp lp).length+symbols.choose 2 ≤ arena.maxRows := by
  have ha : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have ht : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have space := eventually_cover_workspace_fields (Epoch.Cube D) ha s.alpha_small ht s.tau_small
    (epochCopies_pos S) s.copy_rate
  filter_upwards [b.eventually_startup_header,b.eventually_selected_cube_workspace cube,space,
    b.eventually_word_capacity 1 1,eventually_ge_atTop 1] with n headerRoom cubeRoom cover word hn
  intro r R w ξ X symbols start V T cells cables dir len copied slots profile gates outputs width lenFit
    copiedFit slotsPos slotsLo slotsHi nt nr ne nf nb nl widthPos charged initial base sizes arena
  have hr := stretch_one b.ρ n
  have count := (b.sizes hn).1
  change R = TeamScales.teams s.α s.τ (epochCopies S) n at count
  have hl : b.physical.link n = TeamScales.link ξ R n := by rw [count]; rfl
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have blockExp : 0 ≤ 1-ξ/3 := by dsimp only [ξ]; linarith only [s.tau_small,s.alpha_small]
  have blockPos : 1 ≤ block ξ n := Nat.le_floor (by simpa using Real.one_le_rpow one blockExp)
  have positiveW : 1 ≤ w := by
    have wide := word.2.2.1
    change 1*(r*n+1)^1 < 2^w at wide
    by_contra! bad
    rw [show w = 0 by omega,pow_zero,pow_one,one_mul] at wide
    omega
  let actual : StartupArena := ⟨TeamScales.teams s.α s.τ (epochCopies S) n,r,literal s.α n,
    TeamScales.link ξ (TeamScales.teams s.α s.τ (epochCopies S) n) n,len,copied⟩
  have identical : initial = actual := by dsimp only [initial,actual]; rw [hl,count]
  have enough : len ≤ r*actual.link := by simpa only [actual,← count,← hl] using headerRoom len lenFit
  have support := cover r len copied w slots profile gates outputs width dir hr slotsPos slotsLo slotsHi
    (nt.trans count) nr ne nf nb nl enough (copiedFit.trans (Nat.le_mul_of_pos_right _ blockPos)) word.1
    widthPos positiveW charged
  change actual.frame+112 ≤ actual.next ∧ GeometryAdvice.Allocation.stop (actual.next+7*dir.candidates)
    profile gates outputs width w ≤ 2*r*n ∧ _ at support
  rw [← identical] at support
  exact ⟨support.1,support.2.1,cubeRoom dir initial.next profile gates outputs width support.2.1⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCubePublicationRoom
section
/-! # Actual optimizer scores and compact directory words at the joint schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}

/-- A single selected logarithmic-power word pays the address field width
and the full squared logarithm of the native label arithmetic. -/
theorem JointSchedule.eventually_directory_word (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop, let L := logWidth (stretch b.ρ n) n
      16*(L+2) ≤ b.physical.word n ∧ L^2 ≤ b.physical.word n := by
  filter_upwards [eventually_ge_atTop (2^32),eventually_ge_atTop 1] with n large hn
  intro L
  let r := stretch b.ρ n
  have hr := stretch_one b.ρ n
  have lo : 32 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth n r,
      ← Nat.clog_pow 2 32 (by decide)]
    exact Nat.clog_mono_right _ (large.trans ((show n ≤ 2*n by omega).trans (Nat.le_mul_of_pos_right _ hr)))
  have lower : 16*(L+2) ≤ L^2 := by
    have k := Nat.mul_le_mul_right L lo
    rw [pow_two]
    omega
  have square : L^2 ≤ b.physical.word n :=
    Nat.pow_le_pow_right (by omega : 0 < L) (by omega : 2 ≤ (E+1)+1)
  exact ⟨lower.trans square,square⟩

/-- The true initial cover supplies at least one tile per processor, while
the number of inherited bundles never exceeds the physical team count. -/
theorem JointSchedule.eventually_directory_cover (b : JointSchedule.{u} s E dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let V := CoverScale.sites (Epoch.Cube D) (CoverScale.initialDepth (Epoch.Cube D) r n)
      r ≤ V ∧ V ≤ r*n ∧ (epochCopies S)^(epochs s.τ n) ≤ b.physical.teamsPred n+1 := by
  filter_upwards [b.eventually_lengths 0,eventually_rpow_gap (by norm_num : (0:ℝ) < 9/10)
    (CoverScale.factor (Epoch.Cube D)),eventually_ge_atTop 1] with n length cut hn
  intro r V
  rw [Real.rpow_zero,mul_one] at cut
  have fpos : (0:ℝ) < CoverScale.factor (Epoch.Cube D) := by
    exact_mod_cast zero_lt_one.trans (CoverScale.one_lt_factor (Epoch.Cube D))
  have low : (r:ℝ) ≤ V := ((le_div_iff₀ fpos).mpr (mul_le_mul_of_nonneg_left cut (by positivity))).trans
    length.cover.2.2.1.le
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have high := length.cover.2.2.2.1.trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le one (by norm_num : (9/10:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)) (Nat.cast_nonneg r))
  have copies : 1 ≤ TeamScales.width n s.α := by
    have αpos : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
    apply Nat.le_floor
    simpa using Real.one_le_rpow one αpos.le
  refine ⟨by exact_mod_cast low,by exact_mod_cast high,?_⟩
  rw [(b.sizes hn).1]
  exact Nat.le_mul_of_pos_left _ copies

/-- The calibrated signed geometry bounds both the concrete packed label score
and every compact seven-word directory field. The size test here is the output
length of the actual geometry exporter. Its address bounds use the real final
cell and cable counts supplied to that exporter. -/
theorem JointSchedule.eventually_cube_publication_room {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let w := b.physical.word n
      let R := b.physical.teamsPred n+1
      let ξ := (s.τ:ℝ)/5
      let X := exterior ξ r n
      let V := CoverScale.sites (Epoch.Cube D) (CoverScale.initialDepth (Epoch.Cube D) r n)
      ∀ (dir : Directory.Layout) (slots wires base profile gates outputs width cables cells gap : ℕ),
        dir.DestinationBounds → dir.teams = R → dir.processors = r → dir.sites = V →
        dir.entries = (epochCopies S)^(epochs s.τ n)*V → dir.literal = literal s.α n →
        dir.link = TeamScales.link ξ R n → dir.block = blockWidth slots V →
        0 < slots → r*dir.literal ≤ slots → slots ≤ r*n → dir.description ≤ dir.literal/2 →
        dir.entries*dir.description ≤ dir.teams*r*(dir.literal/2) → gap ≤ n^2 → wires ≤ 2*R*X →
        let live := dir.teams*dir.sites
        let fresh := base+7*dir.candidates
        let origin := GeometryAdvice.Allocation.dest fresh profile gates outputs width
        let stop := GeometryAdvice.Allocation.stop fresh profile gates outputs width w
        let table := RoutingOutputs.bases origin cables cells dir.entries
        cables*3+RoutingOutputs.count cables cells dir.entries live+((cells+(dir.entries+cells))+37) ≤ outputs →
        stop ≤ 2*r*n → stop < 2^w →
        Cube.LabelIndex.wordEnvelope (Cube.labelCount s.α (cube.pred+1) n)
          (wires+dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^w ∧
        fresh ≤ origin ∧ RoutingOutputs.controlsBase origin cables cells dir.entries live+36 < 2^w ∧
        TeamScales.width n (1/5)+gap+dir.entries*dir.description ≤ 3*(r*n)^2 ∧
        Directory.ISA.wordBound (Directory.ISA.placementBound dir table.privatePairs table.livePairs (3*(r*n)^2)) < 2^w := by
  have αpos : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τpos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have ξpos : 0 ≤ (s.τ:ℝ)/5 := by positivity
  have optimizer := Cube.LabelIndex.eventually_publication_words αpos (cube.pred+1) s.alpha_cube ξpos s.label_slack.1
  filter_upwards [b.eventually_directory_word,b.eventually_directory_cover,b.eventually_cube_primitives cube,
    optimizer,eventually_ge_atTop 1] with n machine cover scaled label hn
  intro r w R ξ X V dir slots wires base profile gates outputs width cables cells gap bound teams proc sites
    entries literalEq linkEq blockEq pos enough short desc tail gapFit wire live fresh origin stop table out stopBound stopFit
  have team : dir.teams ≤ n := teams ▸ scaled.2.2.1
  have actual := label dir w wires bound literalEq team (proc ▸ machine.2) (by simpa only [teams,proc] using wire)
  have bundles : dir.entries ≤ dir.teams*dir.sites := by
    rw [entries,teams,sites]
    exact Nat.mul_le_mul_right _ cover.2.2
  exact ⟨actual.2.2,output_directory_room dir hn (stretch_one ..) αpos.le ξpos team proc bound.fields
    literalEq (teams ▸ linkEq) (sites ▸ cover.1) (sites ▸ cover.2.1) (sites ▸ blockEq) pos enough short
    desc bundles tail gapFit machine.1 out stopBound stopFit⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPhysicalGeometryClock
section
/-! # Native geometry and delivery clocks at the actual selected processor word

The sparse Boolean geometry compiler can use short address fields internally.
Its emitted packet is serialized at the hardware word of the joint schedule.
The logarithmic exponent chosen before the schedule pays for that word
together with the emitter's own polynomial overhead.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit PackedHistoryCircuit.Normalized
open VPVNP.VerifierNetwork GeometryAdviceRate
open scoped Classical BorderVNP.Epoch.Cube



universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
variable {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}

set_option maxRecDepth 5000 in
/-- At the chosen stretched batch, admit the genuine interpreter at any numerical
gate count bounded by the Boolean budget, including a length-only reservation. -/
theorem JointSchedule.eventually_numeric_geometry_charge
    (b : JointSchedule.{u} s (E+1) dlog Q A B j) (degree : ℕ) (power : degree+(E+2) ≤ dlog)
    (H : ℝ) (nonneg : 0 ≤ H) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let w := b.physical.word n
      let R := b.physical.teamsPred n+1
      let V := CoverScale.sites (Epoch.Cube D) (CoverScale.initialDepth (Epoch.Cube D) r n)
      let J := (epochCopies S)^(epochs s.τ n)*V
      ∀ {g k reserve o field : ℕ},
        1 ≤ field → k ≤ 4*g →
        ((g+reserve+o*field:ℕ):ℝ) ≤
          H*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^degree →
        let bits := packetWords k reserve o field*w
        let work := GeometryAdviceRate.ticks k reserve o field w+bits+reserve+deliveryScanTicks J R V
        (work:ℝ) < r*(n:ℝ)^(93/100:ℝ) ∧
          GeometryAdviceRate.ticks k reserve o field w+bits ≤ r*TeamScales.width n (95/100:ℝ) := by
  let C : ℝ := 3072*(H+1)*2
  let cost : ℕ := RoutingISA.PrivatePlacement.setup.slots+Directory.ISA.setup.slots+8*Directory.ISA.candidate.slots+200
  let coeff : ℝ := 2*C+2*cost
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have tau : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  filter_upwards [b.eventually_lengths 0,b.eventually_directory_cover,eventually_ge_atTop 1,
    eventually_rpow_gap (by norm_num : (925/1000:ℝ)<93/100) (coeff+1),
    eventually_le_rounded_width (by norm_num : (93/100:ℝ)<95/100) (by norm_num : (0:ℝ)<95/100)
      (by norm_num : (0:ℝ)<1) 1] with n length cover hn gap rounded
  intro r w R V J g k reserve o field fieldPos count size bits work
  let L := logWidth r n
  let N := (n:ℝ)^(925/1000:ℝ)
  have hr := stretch_one b.ρ n
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have npos := zero_lt_one.trans_le one
  have lpos : 1 ≤ L := (indexWidths hr hn).1
  have lreal : 1 ≤ (L:ℝ) := by exact_mod_cast lpos
  have word : (w:ℝ) ≤ 1*(L:ℝ)^(E+2) := by
    change ((L^(E+2):ℕ):ℝ) ≤ _
    simp
  have measured := charge_bound (σ := 92/100) (E := E+2) (D := degree) (by norm_num)
    hr hn fieldPos count size word
  rw [show (1:ℝ)+1=2 by norm_num] at measured
  change (GeometryAdviceRate.ticks k reserve o field w + bits:ℕ) ≤
    (r:ℝ)*(C*(n:ℝ)^(92/100:ℝ)*(L:ℝ)^(degree+(E+2))) at measured
  have logs : (L:ℝ)^(degree+(E+2)) ≤ (n:ℝ)^((s.τ:ℝ)/2000) :=
    (pow_le_pow_right₀ lreal power).trans length.logs
  have base : (n:ℝ)^(92/100:ℝ)*(L:ℝ)^(degree+(E+2)) ≤ N := calc
    _ ≤ (n:ℝ)^(92/100:ℝ)*(n:ℝ)^((s.τ:ℝ)/2000) := by gcongr
    _ = (n:ℝ)^((92/100:ℝ)+(s.τ:ℝ)/2000) := (Real.rpow_add npos _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one (by linarith only [s.tau_small,s.alpha_small])
  have geometry : (GeometryAdviceRate.ticks k reserve o field w + bits:ℕ) ≤ (r:ℝ)*(C*N) := by
    apply measured.trans
    rw [mul_assoc C]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left base hC) (Nat.cast_nonneg r)
  have jfit : J ≤ R*V := Nat.mul_le_mul_right V cover.2.2
  have rowBound : ((R*V:ℕ):ℝ) ≤ (r:ℝ)*N := calc
    _ ≤ (n:ℝ)^(2*(s.α:ℝ))*(r*(n:ℝ)^(9/10:ℝ)) := by
      rw [Nat.cast_mul]
      exact mul_le_mul length.teams.2 length.cover.2.2.2.1 (Nat.cast_nonneg _) (by positivity)
    _ = (r:ℝ)*(n:ℝ)^(2*(s.α:ℝ)+9/10) := by rw [Real.rpow_add npos]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by linarith only [s.alpha_small])) (Nat.cast_nonneg r)
  have rpos : 0 < (r:ℝ) := by exact_mod_cast hr
  have nval : 1 ≤ N := Real.one_le_rpow one (by norm_num)
  have rN : 1 ≤ (r:ℝ)*N := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hr) nval
  have scan : (deliveryScanTicks J R V:ℝ) ≤ 2*cost*((r:ℝ)*N) := calc
    _ ≤ (cost:ℝ)*(((R*V:ℕ):ℝ)+1) := by exact_mod_cast scan_bound J R V jfit
    _ ≤ (cost:ℝ)*(2*((r:ℝ)*N)) := mul_le_mul_of_nonneg_left (by linarith only [rowBound,rN]) (Nat.cast_nonneg cost)
    _ = _ := by ring
  have wpos : 1 ≤ w := Nat.one_le_pow _ _ lpos
  have reserved : reserve ≤ bits := (show reserve ≤ packetWords k reserve o field by unfold packetWords; omega).trans
    (Nat.le_mul_of_pos_right _ wpos)
  have add : (reserve:ℝ) ≤ (r:ℝ)*(C*N) := ((Nat.cast_le (α := ℝ)).mpr
    (reserved.trans (Nat.le_add_left bits (GeometryAdviceRate.ticks k reserve o field w)))).trans geometry
  have all : (work:ℝ) ≤ (r:ℝ)*(coeff*N) := by
    change ((GeometryAdviceRate.ticks k reserve o field w+bits+reserve+deliveryScanTicks J R V:ℕ):ℝ) ≤ _
    rw [Nat.cast_add,Nat.cast_add]
    dsimp only [coeff]
    nlinarith only [geometry,add,scan]
  have strict : coeff*N < (n:ℝ)^(93/100:ℝ) := by
    change (coeff+1)*N ≤ _ at gap
    nlinarith only [gap,zero_lt_one.trans_le nval]
  have final := all.trans_lt (mul_lt_mul_of_pos_left strict rpos)
  refine ⟨final,?_⟩
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  exact ((Nat.cast_le (α := ℝ)).mpr (show GeometryAdviceRate.ticks k reserve o field w+bits ≤ work by
    dsimp only [work]; omega)).trans (final.le.trans (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using rounded) (Nat.cast_nonneg r)))

set_option maxRecDepth 5000 in
/-- The whole physical packet, its native evaluation, the reserved profile and
both genuine delivery scans fit the 0.93 bound on the already selected batch.
The threshold precedes the query and wire types as well as the sparse frames.
-/
theorem JointSchedule.eventually_geometry_reconstruction_charge
    (b : JointSchedule.{u} s (E+1) dlog Q A B j) (degree : ℕ) (power : degree+(E+2) ≤ dlog)
    (H : ℝ) (nonneg : 0 ≤ H) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let w := b.physical.word n
      let R := b.physical.teamsPred n+1
      let V := CoverScale.sites (Epoch.Cube D) (CoverScale.initialDepth (Epoch.Cube D) r n)
      let J := (epochCopies S)^(epochs s.τ n)*V
      ∀ {X Y P : Type*} [Fintype X] [Fintype Y] [Fintype P] {active reserve o field : ℕ}
        (history : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ reserve)
        (emit : Frame ((X ⊕ Fin reserve) ⊕ P) (Fin o × Fin field)) (x : X → Bool),
        1 ≤ field →
        ((history.size+emit.size+3*(reserve-active)+3+reserve+o*field:ℕ):ℝ) ≤
          H*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^degree →
        let g := (geometryTable history order fit emit x).size
        let bits := packetWords g reserve o field*w
        let work := GeometryAdviceRate.ticks g reserve o field w+bits+reserve+deliveryScanTicks J R V
        (work:ℝ) < r*(n:ℝ)^(93/100:ℝ) ∧
          GeometryAdviceRate.ticks g reserve o field w+bits ≤ r*TeamScales.width n (95/100:ℝ) := by
  filter_upwards [b.eventually_numeric_geometry_charge degree power H nonneg] with n charge
  intro r w R V J X Y P _ _ _ active reserve o field hist order fit emit x fieldPos size
  exact charge fieldPos (exportRows_size hist order fit emit x) size

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPhysicalGeometryStripe
section
/-! # Geometry-stripe placement at the selected RAM word on the true processor literal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Packing PackedHistoryCircuit.Normalized
open GeometryAdviceRate TeamContraction TeamContraction.ProcessorSlots VPVNP

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}

/-- The complete physical program prefix, the geometry bit stripe and the
original private half-literal occupy disjoint parts of the same processor
word. The charged packet is serialized at the true joint-schedule width.
The result holds for each fixed signed or field-valued hardware program. -/
theorem JointSchedule.eventually_geometry_literal_stripe (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (power : E+2 ≤ dlog) (p : UniversalMachine.Program) (args regs : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let w := b.physical.word n
      ∀ bits : ℕ, bits ≤ r*width n (95/100:ℝ) →
        entryLiteral p (w+1) n (prefixCapacity r args regs w n+1) < literal s.α n/4 ∧
        bits ≤ r*stripeWidth bits r ∧ stripeWidth bits r ≤ literal s.α n/8 ∧
        literal s.α n/4+stripeWidth bits r ≤ literal s.α n-literal s.α n/2 := by
  let C := (UniversalMachine.programPrefix p).length+(args+regs+12)+12+16
  have exponent : 0 < 1-(s.α:ℝ)/3 := by linarith only [s.alpha_small]
  filter_upwards [b.eventually_lengths 0,eventually_ge_atTop 1,
    eventually_le_rounded_width (by linarith only [s.tau_small,s.alpha_small] : (s.τ:ℝ)/2000 < 1-(s.α:ℝ)/3) exponent
      (by norm_num : (0:ℝ) < 1/8) C,
    eventually_le_rounded_width (by linarith only [s.alpha_small] : (95/100:ℝ) < 1-(s.α:ℝ)/3) exponent
      (by norm_num : (0:ℝ)<1) 16,
    eventually_le_rounded_width exponent exponent (by norm_num : (0:ℝ)<1) 8] with n lengths hn head stripe floor
  intro r w bits paid
  let L := logWidth r n
  let pre := entryLiteral p (w+1) n (prefixCapacity r args regs w n+1)
  have hr := stretch_one b.ρ n
  have hL : 1 ≤ L := (indexWidths hr hn).1
  have smallW : (w:ℝ) ≤ (n:ℝ)^((s.τ:ℝ)/2000) := by
    change ((L^(E+2):ℕ):ℝ) ≤ _
    rw [Nat.cast_pow]
    exact (pow_le_pow_right₀ (by exact_mod_cast hL : (1:ℝ) ≤ L) power).trans lengths.logs
  have Lw : L ≤ w := Nat.le_self_pow (by omega : E+2 ≠ 0) L
  have wpos := hL.trans Lw
  have preW : pre ≤ C*w := calc
    _ ≤ (UniversalMachine.programPrefix p).length + (args+regs+12)*w + 12*L+16 := prefix_le p args regs w hr hn
    _ ≤ (UniversalMachine.programPrefix p).length*w + (args+regs+12)*w + 12*w+16*w :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ wpos) _) (Nat.mul_le_mul_left 12 Lw))
        (Nat.le_mul_of_pos_right _ wpos)
    _ = _ := by simp only [C,Nat.add_mul]
  have preScale : (pre:ℝ) ≤ (C:ℝ)*(n:ℝ)^((s.τ:ℝ)/2000) :=
    (show (pre:ℝ) ≤ (C:ℝ)*w by exact_mod_cast preW).trans
      (mul_le_mul_of_nonneg_left smallW (Nat.cast_nonneg _))
  have litRoom : 8*pre ≤ literal s.α n := by
    change (C:ℝ)*(n:ℝ)^((s.τ:ℝ)/2000) ≤ (1/8:ℝ)*literal s.α n at head
    exact_mod_cast (show (8:ℝ)*pre ≤ literal s.α n by linarith only [preScale,head])
  have low : 8 ≤ literal s.α n := by simpa only [Real.rpow_zero,mul_one,one_mul,literal,←Nat.cast_ofNat (R := ℝ),Nat.cast_le] using floor
  have nOne : (1:ℝ) ≤ n := by exact_mod_cast hn
  have count : 1 ≤ width n (95/100:ℝ) := Nat.le_floor (by simpa using Real.one_le_rpow nOne (by norm_num : (0:ℝ) ≤ 95/100))
  have str : stripeWidth bits r ≤ width n (95/100:ℝ) := max_le count ((ceilDiv_le_iff_le_mul hr).mpr paid)
  have bound : 16*width n (95/100:ℝ) ≤ literal s.α n := by
    have rounded : (width n (95/100:ℝ):ℝ) ≤ (n:ℝ)^(95/100:ℝ) := Nat.floor_le (by positivity)
    have rhs : (16:ℝ)*(n:ℝ)^(95/100:ℝ) ≤ (literal (s.α:ℝ) n:ℝ) := by
      simpa only [literal,one_mul] using stripe
    have cap : (16:ℝ)*width n (95/100:ℝ) ≤ literal s.α n :=
      (mul_le_mul_of_nonneg_left rounded (by norm_num : (0:ℝ) ≤ 16)).trans rhs
    exact_mod_cast cap
  exact ⟨by change pre < _; omega,stripe_capacity bits hr,by omega,by omega⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPhysicalGeometryComponents
section
/-! # Paying for the true sparse terminal emitter on the augmented geometry history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork GeometryAdviceRate
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
variable {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}


/-- The total Boolean circuit and output width from the charged history and
the additional terminal emitter. The reserved profile is exactly the floor
of the geometry budget, independent of the current branch. -/
theorem geometry_size_of_components {n r hist active emit o field mult rows degree U : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r)
    (paid : ((mult*hist+active:ℕ):ℝ) ≤ r*(n:ℝ)^(92/100:ℝ))
    (rowFit : (rows:ℝ) ≤ r*(n:ℝ)^(92/100:ℝ))
    (cost : hist+emit+o*field ≤ mult*hist+U*rows*(logWidth r n)^degree) :
    let reserve := SeedPlan.profileReserve r n
    ((hist+emit+3*(reserve-active)+3+reserve+o*field:ℕ):ℝ) ≤
      ((U:ℝ)+8)*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^degree := by
  intro reserve
  let Z := (r:ℝ)*(n:ℝ)^(92/100:ℝ)
  let L := logWidth r n
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have zpos : 1 ≤ Z := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hr) (Real.one_le_rpow one (by norm_num))
  have logs : 1 ≤ (L:ℝ)^degree := one_le_pow₀ (by exact_mod_cast (indexWidths hr hn).1)
  have reserveFit : (reserve:ℝ) ≤ Z := Nat.floor_le (by positivity)
  have padding : ((reserve-active:ℕ):ℝ) ≤ Z := ((Nat.cast_le (α := ℝ)).mpr (Nat.sub_le reserve active)).trans reserveFit
  have gates : ((hist+emit+o*field:ℕ):ℝ) ≤ Z + U*Z*(L:ℝ)^degree := by
    apply ((Nat.cast_le (α := ℝ)).mpr cost).trans
    rw [Nat.cast_add,Nat.cast_mul (U*rows),Nat.cast_mul U,Nat.cast_pow]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rowFit (Nat.cast_nonneg U)) (by positivity))
    exact ((Nat.cast_le (α := ℝ)).mpr (Nat.le_add_right (mult*hist) active)).trans paid
  have zlog : Z ≤ Z*(L:ℝ)^degree := le_mul_of_one_le_right (zero_le_one.trans zpos) logs
  rw [mul_assoc ((U:ℝ)+8) (r:ℝ) ((n:ℝ)^(92/100:ℝ))]
  change _ ≤ ((U:ℝ)+8)*Z*(L:ℝ)^degree
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at gates ⊢
  nlinarith only [gates,padding,reserveFit,zpos,zlog]

/-- Combine the charged augmented history, the reserved profile and the terminal
routing-row polynomial on the same actual branch. A public projection charged
to the history can occur in the emitter through the fixed multiplier Q. -/
theorem JointSchedule.eventually_geometry_component_charge
    (b : JointSchedule.{u} s (E+1) dlog Q A B j) (degree U : ℕ) (power : degree+(E+2) ≤ dlog) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let w := b.physical.word n
      let R := b.physical.teamsPred n+1
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let t := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start t)
      let J := (epochCopies S)^t*V
      let rows := routingRows (boundary S start t) cells J (R*V)
      let reserve := SeedPlan.profileReserve r n
      ∀ {X Y P : Type*} [Fintype X] [Fintype Y] [Fintype P] {active o field mult : ℕ}
        (history : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ reserve)
        (emit : Frame ((X ⊕ Fin reserve) ⊕ P) (Fin o × Fin field)) (x : X → Bool),
        1 ≤ field → ((mult*history.size+active:ℕ):ℝ) ≤ r*(n:ℝ)^(92/100:ℝ) →
        history.size+emit.size+o*field ≤ mult*history.size+U*rows*(logWidth r n)^degree →
        let g := (geometryTable history order fit emit x).size
        let bits := packetWords g reserve o field*w
        (GeometryAdviceRate.ticks g reserve o field w+bits+reserve+deliveryScanTicks J R V:ℕ) <
          (r:ℝ)*(n:ℝ)^(93/100:ℝ) ∧
          GeometryAdviceRate.ticks g reserve o field w+bits ≤ r*TeamScales.width n (95/100:ℝ) := by
  filter_upwards [b.eventually_geometry_reconstruction_charge degree power (U+8) (by positivity),
    eventually_compiled_dimensions S s,eventually_ge_atTop 1] with n clock dimensions hn
  intro r w R start V t cells J rows reserve X Y P _ _ _ active o field mult hist ord fit emit x fieldPos paid cost g bits
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr := stretch_one b.ρ n
  have rr := (dimensions r hr).2.1
  have count := (b.sizes hn).1
  change R = TeamScales.teams s.α s.τ (S.fanIn^S.rounds) n at count
  rw [← count] at rr
  have rowFit : (rows:ℝ) ≤ r*(n:ℝ)^(92/100:ℝ) := rr.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le one (by norm_num)) (Nat.cast_nonneg r))
  exact clock hist ord fit emit x fieldPos (geometry_size_of_components hn hr paid rowFit cost)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedBlankLayout
section
/-! # Choosing the signed header before the private routed payload and the live pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Branch Crossing VPVNP TeamScales TeamContraction JointHeader Routing
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {extra E dlog Q A B j : ℕ} (cube : FixedCube K) {s : EpochScales S (cube.pred+1) extra}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

/-- The same fixed header fits every chart reader at all sufficiently large
lengths. A preliminary layout has zero traffic and this positive header
extent, fixed before either input pin or a routed private assignment. Every
later true routing layout of this extent yields exactly the same header-only
exterior on the original physical wires. -/
theorem JointSchedule.eventually_blank_signed_layout (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (adv : ℕ → ℕ) (poly : PolynomiallyBounded adv) (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let T := adv (adviceScale b.σ b.ρ n)
      let symbols := alphabet s.α n
      let X := (R+1)*exterior ((s.τ:ℝ)/5) r n
      let blocks := blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1))
      let cap := declarationCap cube.pred symbols blocks cube.b cube.h cube.width
      let reserve := SeedPlan.profileReserve r n
      let tally := b.physical.tally n
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {C : CommonField e aux q l size ord} (chart : AdvisedBranch C)
        [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
        (reader : ChosenReader chart (R+1) r (b.physical.multBits n) tally (b.physical.word n) (T+6)),
        reader.charge ≤ c*(T+1)^k →
        let dim := pairedTableParameters (l+1) size+Fintype.card (e.Entry ⊕ ι)
        let len := PositiveFields.width reserve cube.pred symbols cap (R+1) dim tally
        ∃ blank : WireLayout (R+1) r (b.physical.link n),
          blank.header = len ∧ 0<blank.header ∧ blank.width=(fun _ _ => 0) ∧
          ∀ (later : WireLayout (R+1) r (b.physical.link n)) (same : later.header=blank.header)
            (bits : List Bool) (old : bits.length=blank.header),
            exterior blank bits old (fun _ _ _ => false) =
              exterior later bits (old.trans same.symm) (fun _ _ _ => false) := by
  filter_upwards [b.eventually_lengths 0,b.eventually_startup_header,
    b.eventually_common_route_header (aux := aux) (q := q) cube adv poly c k] with n bounds fits header
  intro r R T symbols X blocks cap reserve tally l size ord C chart _ _ reader paid dim len
  have actual := header.2 chart reader paid
  have room : len ≤ r*b.physical.link n := fits _ actual.2.1
  let blank := headerOnly (List.replicate len false) bounds.teams.1 (by simpa using room)
  have length : blank.header=len := List.length_replicate
  refine ⟨blank,length,length.symm ▸ actual.1,rfl,?_⟩
  intro later same bits old
  exact (exterior_zero blank bits old).trans (exterior_zero later bits (old.trans same.symm)).symm

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryGateCeiling
section
/-! # A length-only gate ceiling for self-addressed geometry output

The seed compiler's measured Boolean bound determines the ceiling before
any absolute pointer is embedded. The four-way lowering and the physical
interpreter use this same ceiling for every choice of pins and emitter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Cover Packing PackedHistoryCircuit VPVNP.VerifierNetwork GeometryAdviceRate
open PackedHistoryCircuit.Normalized.SelectedSchedule

/-- Public pre-lowering gate allowance depending only on the selected batch,
input length and fixed polynomial of the emitter. -/
noncomputable def geometryGateBudget (U degree r n : ℕ) : ℕ :=
  ⌊((U:ℝ)+8)*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^degree⌋₊

/-- Actual reserved number of AND/NOT gate records in the physical packet. -/
noncomputable def geometryGateCeiling (U degree r n : ℕ) := 4*geometryGateBudget U degree r n

variable {X Y V : Type*} [Fintype X] [Fintype Y] [Fintype V]

/-- Every admissible concrete frame fits one common gate allocation. The
output references and reserved profile also fit the numerical charge of that
same allocation. This estimate permits the frames to contain addresses
computed from the common ceiling itself. -/
theorem geometry_reserve_components {active o field mult rows degree U n r : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r)
    (history : Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ SeedPlan.profileReserve r n)
    (emit : Frame ((X ⊕ Fin (SeedPlan.profileReserve r n)) ⊕ V) (Fin o × Fin field)) (x : X → Bool)
    (paid : ((mult*history.size+active:ℕ):ℝ) ≤ r*(n:ℝ)^(92/100:ℝ))
    (rowFit : (rows:ℝ) ≤ r*(n:ℝ)^(92/100:ℝ))
    (cost : history.size+emit.size+o*field ≤ mult*history.size+U*rows*(logWidth r n)^degree) :
    let reserve := SeedPlan.profileReserve r n
    let ceiling := geometryGateCeiling U degree r n
    let t := geometryTable history order fit emit x
    t.size ≤ ceiling ∧ (t.reserve ceiling).size = ceiling ∧
      ((geometryGateBudget U degree r n+reserve+o*field:ℕ):ℝ) ≤
        (2*((U:ℝ)+8))*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^degree := by
  intro reserve ceiling t
  let mass := ((U:ℝ)+8)*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^degree
  have charge := geometry_size_of_components hn hr paid rowFit cost
  have natCharge := Nat.le_floor charge
  change history.size+emit.size+3*(reserve-active)+3+reserve+o*field ≤ geometryGateBudget U degree r n at natCharge
  have gates : history.size+emit.size+3*(reserve-active)+3 ≤ geometryGateBudget U degree r n := by omega
  have admitted := (exportRows_size history order fit emit x).trans (Nat.mul_le_mul_left 4 gates)
  have aux : reserve+o*field ≤ geometryGateBudget U degree r n := by omega
  have cap : (geometryGateBudget U degree r n:ℝ) ≤ mass := Nat.floor_le (by positivity)
  refine ⟨admitted,t.reserve_size ceiling admitted,?_⟩
  have bound : ((geometryGateBudget U degree r n+reserve+o*field:ℕ):ℝ) ≤ mass+mass := by
    rw [Nat.add_assoc,Nat.cast_add]
    exact add_le_add cap (((Nat.cast_le (α := ℝ)).mpr aux).trans cap)
  apply bound.trans_eq
  dsimp only [mass]
  ring

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReservedGeometryClock
section
/-! # The reserved sparse geometry at the chosen joint batch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork GeometryAdviceRate
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
variable {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}


/-- Combine the charged augmented history, the reserved profile and the terminal
routing-row polynomial on the same actual branch. A public projection charged
to the history can occur in the emitter through the fixed multiplier Q. -/
theorem JointSchedule.eventually_reserved_geometry_charge
    (b : JointSchedule.{u} s (E+1) dlog Q A B j) (degree U : ℕ) (power : degree+(E+2) ≤ dlog) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let w := b.physical.word n
      let R := b.physical.teamsPred n+1
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let t := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start t)
      let J := (epochCopies S)^t*V
      let rows := routingRows (boundary S start t) cells J (R*V)
      let reserve := SeedPlan.profileReserve r n
      ∀ {X Y P : Type*} [Fintype X] [Fintype Y] [Fintype P] {active o field mult : ℕ}
        (history : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ reserve)
        (emit : Frame ((X ⊕ Fin reserve) ⊕ P) (Fin o × Fin field)) (x : X → Bool),
        1 ≤ field → ((mult*history.size+active:ℕ):ℝ) ≤ r*(n:ℝ)^(92/100:ℝ) →
        history.size+emit.size+o*field ≤ mult*history.size+U*rows*(logWidth r n)^degree →
        let table := geometryTable history order fit emit x
        let ceiling := geometryGateCeiling U degree r n
        let bits := packetWords ceiling reserve o field*w
        table.size ≤ ceiling ∧ (table.reserve ceiling).size=ceiling ∧
        (GeometryAdviceRate.ticks ceiling reserve o field w+bits+reserve+deliveryScanTicks J R V:ℕ) <
          (r:ℝ)*(n:ℝ)^(93/100:ℝ) ∧
          GeometryAdviceRate.ticks ceiling reserve o field w+bits ≤ r*TeamScales.width n (95/100:ℝ) := by
  filter_upwards [b.eventually_numeric_geometry_charge degree power (2*(U+8)) (by positivity),
    eventually_compiled_dimensions S s,eventually_ge_atTop 1] with n clock dimensions hn
  intro r w R start V t cells J rows reserve X Y P _ _ _ active o field mult hist ord fit emit x fieldPos paid cost table ceiling bits
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr := stretch_one b.ρ n
  have rr := (dimensions r hr).2.1
  have count := (b.sizes hn).1
  change R = TeamScales.teams s.α s.τ (S.fanIn^S.rounds) n at count
  rw [← count] at rr
  have rowFit : (rows:ℝ) ≤ r*(n:ℝ)^(92/100:ℝ) := rr.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le one (by norm_num)) (Nat.cast_nonneg r))
  obtain ⟨rawSize,reservedSize,size⟩ := geometry_reserve_components hn hr hist ord fit emit x paid rowFit cost
  exact ⟨rawSize,reservedSize,clock fieldPos (Nat.le_refl ceiling) size⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedProfilePlacement
section
/-! # The signed profile's two physical stripes and its reserved geometry addresses

The signed reference is already carried in the single distributed reference bit.
The optional first stripe therefore has zero width. The second stripe stores the
whole reserved geometry table. Its inputs, outputs and resulting native memory
use the same allocation, after the seven-word demand rows on the true bottom grid.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA GeometryAdvice GeometryAdviceRate
open TeamContraction TeamContraction.ProcessorSlots VPVNP
open scoped Classical BorderVNP.Epoch.Cube

/-- The signed reference reader uses the dedicated one-bit field per processor. -/
def signedBootStripe (start : ℕ) : Stripe := ⟨start,0,0,0⟩

universe u
variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra}

set_option maxHeartbeats 1200000 in
/-- At a single threshold, every paid reserved table occupies the correct second
stripe and has an addressable end sentinel. The directory has exactly one row
per expanded leaf and initial tile, two true input fields and the selected
cover block width. All supplied gate numbers may already include padding. -/
theorem JointSchedule.eventually_signed_profile_placement (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (power : E+2 ≤ dlog) (physical : UniversalMachine.Program) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let w := b.physical.word n
      let link := b.physical.link n
      let lit := literal s.α n
      let start := freeStartWith physical r 32 64 w n
      let free := FieldProcessor.freeWidth physical s.α 32 64 r w n
      let V := CoverScale.sites (Epoch.Cube D) (CoverScale.initialDepth (Epoch.Cube D) r n)
      let entries := (epochCopies S)^epochs s.τ n*V
      ∀ (desc len copied reserve gates outputs bits : ℕ), (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) → copied ≤ r →
        1 ≤ bits → packetWords gates reserve outputs bits*w ≤ r*width n (95/100:ℝ) →
        let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
        let arena : StartupArena := ⟨R+1,r,lit,link,len,copied⟩
        let fresh := arena.next+7*dir.candidates
        let ell := stripeWidth (packetWords gates reserve outputs bits*w) r
        JointRoom dir start free (signedBootStripe start) (Allocation.stripe fresh reserve gates outputs bits (lit/4) ell) ∧
        Allocation.stop fresh reserve gates outputs bits w < 2^w := by
  filter_upwards [b.eventually_geometry_literal_stripe power physical 32 64,
    b.eventually_cube_startup_workspace cube,b.eventually_word_capacity 2 1,eventually_ge_atTop 1]
      with n stripes space cap hn
  intro r R w link lit start free V entries desc len copied reserve gates outputs bits head hc hb cost dir arena fresh ell
  have h := stripes _ cost
  have hs : start < lit/4 := h.1
  have hu : start ≤ lit := hs.le.trans (Nat.div_le_self ..)
  have hr : 1 ≤ r := stretch_one ..
  have ha : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have exp : 1-(s.α:ℝ)/3 ≤ 1 := by linarith
  have litBound : lit ≤ n := Nat.floor_le_of_le (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ)) exp)
  have cell := space dir len copied (r*n) reserve gates outputs bits head hc (Nat.mul_pos hr hn)
    (Nat.mul_le_mul_left _ litBound) le_rfl rfl rfl rfl (by exact Nat.le_refl 2) rfl rfl hb cost
  have bound : 2*(r*n+1)^1 < 2^w := cap.2.2.1
  refine ⟨⟨?_,le_rfl,hs.le,?_⟩,?_⟩
  · change start+(lit-start) = lit
    omega
  · exact h.2.2.2
  · have address : 2*r*n < 2^w := by
      rw [Nat.mul_assoc]
      simpa only [pow_one] using (Nat.mul_le_mul_left 2 (Nat.le_succ (r*n))).trans_lt (by simpa only [pow_one] using bound)
    exact cell.2.1.trans_lt address

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedPlacementWords
section
/-! # Seven-word directory placement and the complete selected cell stride -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA RoutingISA.CubeArena ExternalSew
open Packing.RoutingOutputs
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}

/-- The placement writer can scan the whole actual stride, including its final sentinel.
The receiving and live pointer bases are the physical positions in the gate program's
packet. The estimate is simultaneous in the later private row width and all cell ranks. -/
theorem JointSchedule.eventually_selected_placement_words (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let w := b.physical.word n
      let V := CoverScale.sites (Epoch.Cube D) (CoverScale.initialDepth (Epoch.Cube D) r n)
      let entries := (epochCopies S)^(epochs s.τ n)*V
      ∀ (desc next profile gates outputs field cables cells : ℕ),
        let dir := freeDirectory R r (literal s.α n) (b.physical.link n) V (blockWidth (r*n) V) entries desc
        let fresh := next+7*dir.candidates
        let origin := GeometryAdvice.Allocation.dest fresh profile gates outputs field
        let base := GeometryAdvice.Allocation.stop fresh profile gates outputs field w
        let tabs := bases origin cables cells entries
        desc ≤ n → base ≤ 2*r*n →
        cables*3+RoutingOutputs.count cables cells entries (dir.teams*V)+(cells+(entries+cells)+37) ≤ outputs →
        ∀ extent ≤ 3*(r*n)^2+1,
          Directory.ISA.wordBound (Directory.ISA.placementBound dir tabs.privatePairs tabs.livePairs extent) < 2^w := by
  filter_upwards [b.eventually_directory_cover,b.eventually_word_capacity (32*32^4) 8,
    eventually_ge_atTop 1] with n cover space hn
  intro r R w V entries desc next profile gates outputs field cables cells dir fresh origin base tabs descFit baseFit output extent cap
  let U := r*n
  let Z := U+1
  have hr : 0 < r := stretch_one ..
  have nz : n ≤ U := Nat.le_mul_of_pos_left _ hr
  have Upos : 0 < U := Nat.mul_pos hr hn
  have Vpos := hr.trans_le cover.1
  have candidates : dir.candidates ≤ 2*U := by
    simpa only [U,Nat.mul_assoc] using (candidates_le_geometry_stop dir next profile gates outputs field w).trans baseFit
  have αpos : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have lit : dir.literal ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
      (show (1:ℝ)-(s.α:ℝ)/3 ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
  let ξ := (s.τ:ℝ)/5
  have ξpos : 0 ≤ ξ := by dsimp only [ξ]; exact div_nonneg (by exact_mod_cast s.tau_pos.le) (by norm_num)
  have bound := exterior_links_le ξ dir.teams n
  have linkEq : dir.link = TeamScales.link ξ dir.teams n := by
    change b.physical.link n = TeamScales.link ξ (R+1) n
    rw [(b.sizes hn).2.1,← (b.sizes hn).1]
  have peers : (dir.teams-1)*dir.link ≤ n := by
    rw [linkEq]
    exact bound.trans (Nat.floor_le_of_le ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
      (show 1-ξ ≤ 1 by linarith)).trans_eq (Real.rpow_one _)))
  have block : dir.block ≤ U := (ceilDiv_le_iff_le_mul Vpos).mpr (Nat.le_mul_of_pos_left _ Vpos)
  have site : dir.sites ≤ U := cover.2.1
  have stride : dir.stride ≤ 3*U := by
    change 2*dir.literal+(dir.teams-1)*dir.link ≤ 3*U
    omega
  have whole : controlsBase origin cables cells entries (dir.teams*V)+37 ≤ base := by
    dsimp only [controlsBase,bases,RoutingOutputs.count] at output ⊢
    change _ ≤ origin+outputs+GeometryOutput.packetCount profile gates outputs field*w+GeometryOutput.packetCount profile gates outputs field
    omega
  have tableFit : tabs.privatePairs ≤ 2*U ∧ tabs.livePairs ≤ 2*U := by
    dsimp only [tabs,controlsBase,bases] at whole ⊢
    have top : base ≤ 2*U := by simpa only [U,Nat.mul_assoc] using baseFit
    omega
  have un : U ≤ Z^2 := by
    rw [pow_two]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have larger : U^2 ≤ Z^2 := Nat.pow_le_pow_left (Nat.le_succ U) _
  have one : 1 ≤ Z^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have descFit₀ : dir.description ≤ n := descFit
  change extent ≤ 3*U^2+1 at cap
  have p : Directory.ISA.placementBound dir tabs.privatePairs tabs.livePairs extent+1 ≤ 32*Z^2 := by
    dsimp only [Directory.ISA.placementBound]
    omega
  change 32*(Directory.ISA.placementBound dir tabs.privatePairs tabs.livePairs extent+1)^4 < 2^w
  calc
    _ ≤ 32*(32*Z^2)^4 := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left p 4)
    _ = (32*32^4)*Z^8 := by ring
    _ < _ := space.2.2.1

end Diagonal

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0115
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedControlReadback
section
/-! # Reading the actual independently selected epoch and public writer memory -/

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
    (postPin : Bank w) (pinMem : Memory w) (preRegs : Bank w) (prePlace : Memory w) (usedPin profCost : ℕ)

local notation "loc" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
set_option maxHeartbeats 1450000

/-- An original preparation may enumerate its epoch and directory independently
from the physical publication certificate. Their actual memories still carry
the same private placement, complete run's pin inputs and 81 signed fields. -/
theorem PublishedPin.actual_readback
    (sources : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem preRegs prePlace usedPin profCost)
    (epoch : Returns epochPlacement pub mac postPin pinMem)
    (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2) :
    let mid := epoch.val.2.2
    let lastMem := published.val.2.2
    let pp := Directory.ISA.placement (readings mid) (loc).raw
    let lp := Directory.ISA.placement (readings mid) (tabs).livePairs
    lastMem=Directory.ISA.publish mid a.frame a.next (dir.directory pp lp) ∧
      (loc).Image (readings prePlace) dir.entries (readings mid) ∧
      ProfileRouteInputs fields f pub (Pins.extendGuess v) lastMem ∧ BootPins pub f packet.extension hdr lastMem := by
  obtain ⟨e,p,mid,lastMem,placed,atPub,firstEmpty,secondEmpty,_,written,_,image,routed,booted,_⟩ := sources
  have first := SignedPrep.return_eq_of_empty pub mac (show epochPlacement.nativeOnly=true by decide) e epoch firstEmpty
  subst epoch
  have second := SignedPrep.return_eq_of_empty pub mac (show Directory.ISA.program.nativeOnly=true by decide) p published secondEmpty
  subst published
  subst mid
  subst lastMem
  exact ⟨written,image,routed,booted⟩

/-- The separately selected site's real middle RAM carries the frozen private
placement, and its actual pre-placement geometry fits the word. -/
theorem PublishedPin.private_geometry
    (sources : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem preRegs prePlace usedPin profCost)
    (epoch : Returns epochPlacement pub mac postPin pinMem)
    (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
    (mid : Memory w) (actual : epoch.val.2.2=mid) :
    (loc).Fits w (readings prePlace) ∧ (loc).Image (readings prePlace) dir.entries (readings mid) := by
  have readback := PublishedPin.actual_readback task dir N cell edgeID portID original live a u slot packet origin
    gap f hdr fields pub mac v postPin pinMem preRegs prePlace usedPin profCost sources epoch published
  obtain ⟨_,_,_,_,_,_,_,_,_,_,fitted,_⟩ := sources
  exact ⟨fitted,actual ▸ readback.2.1⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedSlottedReadback
section
/-! # Recovering the native slotted writer on the returned directory -/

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
    (postPin : Bank w) (pinMem : Memory w) (preRegs : Bank w) (prePlace : Memory w) (usedPin profCost : ℕ)

local notation "loc" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
set_option maxHeartbeats 1450000

/-- Recover the actual placement, room, and native slotted writer from a
profile's physical publication, even when the candidate stores the common
mathematical placement for its later scheduler. -/
theorem PublishedPin.actual_slotted
    (sources : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem preRegs prePlace usedPin profCost)
    (epoch : Returns epochPlacement pub mac postPin pinMem)
    (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2) :
    let mid := epoch.val.2.2
    let pp := Directory.ISA.placement (readings mid) (loc).raw
    let lp := Directory.ISA.placement (readings mid) (tabs).livePairs
    published.val.2.2=Directory.ISA.publish mid a.frame a.next (dir.directory pp lp) ∧
    (loc).Fits w (readings prePlace) ∧ (loc).Image (readings prePlace) dir.entries (readings mid) ∧
    Nonempty (SlottedWriter task.cube dir pp lp (a.operands u slot packet).layout pub mid a.next
      (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
        (cell ∘ original))
      (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
      (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) := by
  obtain ⟨e,p,mid,last,placed,atPub,empty,empty₂,_,written,fit,image,_,_,_,_,⟨writer,_⟩,_⟩ := sources
  have first := SignedPrep.return_eq_of_empty pub mac (show epochPlacement.nativeOnly=true by decide) e epoch empty
  subst epoch
  have second := SignedPrep.return_eq_of_empty pub mac (show Directory.ISA.program.nativeOnly=true by decide) p published empty₂
  subst published
  subst mid
  subst last
  exact ⟨written,fit,image,⟨writer⟩⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedHostCoordinates
section
/-! # Identifying the registered pin state across equal native layouts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Packing PackedHistoryCircuit TeamContraction JointHeader ProcessorSlots
open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator TeamSite
open CellMacro.Generator

/-- Transfer the original geometry header to the same physical memory in an equal layout. -/
theorem headerAtRegisteredMemory {w frame origin entries : ℕ} {ar br : SignedTaskArena.Layout}
    {mem seen : Memory w}
    (header : RoutingOutputs.Header frame origin ar.cube.cables ar.cube.cells entries (readings mem))
    (same : ar=br) (memory : seen=mem) :
    RoutingOutputs.Header frame origin br.cube.cables br.cube.cells entries (readings seen) := by
  cases same
  exact memory ▸ header

/-- The pin publication belongs to the same returned registers, memory and charged profile. -/
theorem pinAtRegisteredState {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {task : SignedTaskArena.Layout} {dir : Directory.Layout} {N : Network D P bits}
    {cell : N.Site → Fin task.cube.cells} {edge : N.Edge ↪ Fin task.cube.cables} {port : P ↪ Fin p}
    {original : Fin dir.entries → N.Site} {live : (Fin dir.teams × Fin dir.sites) ↪ P}
    {a : StartupArena} {u : Fin a.teams} {slot : ℕ} {packet : ReferencePacket w d} {origin gap : ℕ}
    {f : BroadcastFrame} {hdr : List Bool} {fields : Pins.ProcessorFields (a.operands u slot packet).layout}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {v : Fin g → Bool}
    {postPin regs rr : Bank w} {pinMem mem seen : Memory w} {used cost consumed charged : ℕ} {br : SignedTaskArena.Layout}
    (pin : PublishedPin task dir N cell edge port original live a u slot packet origin gap f hdr fields pub mac v
      postPin pinMem regs mem used cost)
    (same : task=br) (hr : rr=regs) (hm : seen=mem) (hp : consumed=used) (hc : charged=cost) :
    PublishedPin br dir N
      (cast (congrArg (fun ar : CubeArena.Layout => N.Site → Fin ar.cells) (congrArg SignedTaskArena.Layout.cube same)) cell)
      (cast (congrArg (fun ar : CubeArena.Layout => N.Edge ↪ Fin ar.cables) (congrArg SignedTaskArena.Layout.cube same)) edge)
      port original live a u slot packet origin gap f hdr fields pub mac v postPin pinMem rr seen consumed charged := by
  cases same
  exact hr ▸ hm ▸ hp ▸ hc ▸ pin

open Packing.RoutingOutputs RoutingISA.SignedTaskArena GeometryFrameEncoding
open VPVNP.VerifierNetwork

/-- The original placement passes certify both capacity and the actual memory at its return. -/
theorem publishedHostPlacement {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {task : SignedTaskArena.Layout} {dir : Directory.Layout} {N : Network D P bits}
    {cell : N.Site → Fin task.cube.cells} {edge : N.Edge ↪ Fin task.cube.cables} {port : P ↪ Fin p}
    {original : Fin dir.entries → N.Site} {live : (Fin dir.teams × Fin dir.sites) ↪ P}
    {a : StartupArena} {u : Fin a.teams} {slot : ℕ} {packet : ReferencePacket w d} {origin gap : ℕ}
    {f : BroadcastFrame} {hdr : List Bool} {fields : Pins.ProcessorFields (a.operands u slot packet).layout}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {v : Fin g → Bool}
    {postPin regs : Bank w} {pinMem mem seen middle : Memory w} {used cost : ℕ} {br : SignedTaskArena.Layout}
    (pin : PublishedPin task dir N cell edge port original live a u slot packet origin gap f hdr fields pub mac v
      postPin pinMem regs mem used cost)
    (layout : task=br) (epoch : Returns epochPlacement pub mac postPin pinMem)
    (publication : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
    (geometry : seen=mem) (middleEq : epoch.val.2.2=middle) :
    (privateLayout a.frame origin br.cube.cables br.cube.cells dir.entries dir.description gap).Fits w (readings seen) ∧
    (privateLayout a.frame origin br.cube.cables br.cube.cells dir.entries dir.description gap).Image
      (readings seen) dir.entries (readings middle) := by
  cases layout
  rw [geometry,←middleEq]
  have run := PublishedPin.actual_slotted task dir N cell edge port original live a u slot packet origin gap f hdr
    fields pub mac v postPin pinMem regs mem used cost pin epoch publication
  exact ⟨run.2.1,run.2.2.1⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedCanonicalHost
section
/-! # The occupied placement keys and canonical writer on a returned calendar pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open Packing.RoutingOutputs.NativeDemands
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w) (preRegs : Bank w) (prePlace : Memory w) (usedPin profCost : ℕ)

local notation "loc" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
set_option maxHeartbeats 1450000

local notation3 (prettyPrint := false) "canonP" => NativeDemands.privatePair N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "canonL" => NativeDemands.livePair N cell edgeID portID dir original live gap

/-- The actual pin geometry and the chosen epoch/directory returns give the
semantic placement keys, the native writer using those keys, and the precise
published memory. Only occupied keys are compared. -/
theorem PublishedPin.canonicalSlottedReturn
    (pin : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields pub mac
      v postPin pinMem preRegs prePlace usedPin profCost)
    (epoch : Returns epochPlacement pub mac postPin pinMem)
    (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
    {ns cb lb wb : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (ids : N.Site ↪ Fin ns)
    (geom : Fields ns task.cube.cables p task.cube.cells cb lb wb σ) (x : σ → Bool)
    (rep : Packing.CellAddressPhysical.Represents N cell aux ids edgeID portID geom x) (cells : ∀ c,(geom.cells c).val=c.val)
    (width : ∀ j,bits (live j)=dir.block)
    (small : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^wb)
    (image : Image geom (ids ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings prePlace))
    (bounds : dir.DestinationBounds) :
    let mid := epoch.val.2.2
    let old := Directory.ISA.placement (readings mid) (loc).raw
    let resident := Directory.ISA.placement (readings mid) (tabs).livePairs
    (∀ j,dir.keyPlacement old resident j=dir.keyPlacement canonP canonL j) ∧
      published.val.2.2=Directory.ISA.publish mid a.frame a.next (dir.directory canonP canonL) ∧
      Nonempty (SlottedWriter task.cube dir canonP canonL (a.operands u slot packet).layout pub mid a.next
        (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
          (cell ∘ original))
        (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
        (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) := by
  intro mid old resident
  obtain ⟨actual,fit,placed,⟨writer⟩⟩ := PublishedPin.actual_slotted task dir N cell edgeID portID original live a u slot
    packet origin gap f hdr fields pub mac v postPin pinMem preRegs prePlace usedPin profCost pin epoch published
  have keys := NativeDemands.returned_key_placements N cell edgeID portID dir original live gap width aux ids geom x
    rep cells small a.frame origin (readings prePlace) (readings mid) image placed fit
  have same (j : dir.DestinationKey) : dir.keyPlacement old resident j=dir.keyPlacement canonP canonL j := (keys j).symm
  exact ⟨same,actual.trans (congrArg (Directory.ISA.publish mid a.frame a.next)
    (dir.directory_congr_keys old resident canonP canonL bounds same)),⟨writer.withKeyPlacements same⟩⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedHistoryTags
section
/-! # All original work predicates and birth observations on the terminal history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Diagonal.ExternalSew Diagonal.CellEntries Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Site.Programs PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube

attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

universe u

variable {D m start T exp : ℕ} [NeZero D] {K E P Team Param Gadget Hidden : Type} [Field K] [Field E] [Fintype P]
    [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, State S start P bits shape W t → Prop} {deep : S.floor+1+S.drop*T ≤ start}
    {V : ℕ → ℕ → Type} [∀ j i, Fintype (V j i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ t ht, (M t ht).F.SiteRows) {cap : ℕ → ℕ}
    (ports : ∀ t, Port (fan S) P t ↪ Fin (cap t))
    (layout : ∀ t ht, (M t ht).FieldRows (rows t ht) (ports t) (ports (t+1)))
    (y : e.Entry → E) (hy : ∀ p : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry p = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y p = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)


include layout in
/-- One actual machine step transports its private programs, specialized tags
and retained host map together along the very same dependent profile choice. -/
theorem stepPrivatePrograms_tagModels {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout)
    (tags : ∀ j, @Tracked _ _ _ (Port (fan S) Team n) Param Gadget (Replay.batchFinite (fan S) Team n) inferInstance exp ((c j).val.pack.layout))
    (pred : ∀ j, (c j).val.pack.layout.Site → (ℕ → Bool) → Prop)
    (prior : ∀ j, TagModels (c j).val.pack.layout (c j).val.rows.edge (ports n) (old j) (@Tracked.tags _ _ _ (Port (fan S) Team n) Param Gadget (Replay.batchFinite (fan S) Team n) inferInstance exp _ (tags j)) num (pred j))
    (q : (M.epoch n c).Index) :
    TagModels ((M.epoch n c).term q).val.pack.layout ((M.epoch n c).term q).val.rows.edge (ports (n+1))
      (M.stepPrivatePrograms rows (num ∘ pos) hn c old q) (@Tracked.tags _ _ _ (Port (fan S) Team (n+1)) Param Gadget (Replay.batchFinite (fan S) Team (n+1)) inferInstance exp _ (EnrichedOuterReplay.advance M y hy pos n c tags q)) num
      (carryPred (enrichedStepHosts M hn c q).site (fun v => pred v.1 v.2)) := by
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  let hosts (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) →
    Retains (parallelPacks fun i => (c i).val.pack).layout (z.term j).val.pack.layout
  let tracks := fun z : Admissible good (n+1) => @Tracked _ _ _ (Port (fan S) Team (n+1)) Param Gadget (Replay.batchFinite (fan S) Team (n+1)) inferInstance exp (z.val.pack.layout)
  let models (z : ProfileSum (Admissible good (n+1))) (p : family z) (h : hosts z) (a : ∀ j, tracks (z.term j)) :=
    ∀ j, TagModels (z.term j).val.pack.layout (z.term j).val.rows.edge (ports (n+1)) (p j) (@Tracked.tags _ _ _ (Port (fan S) Team (n+1)) Param Gadget (Replay.batchFinite (fan S) Team (n+1)) inferInstance exp _ (a j)) num
      (carryPred (h j).site (fun v => pred v.1 v.2))
  have carry {z t : ProfileSum (Admissible good (n+1))} (e : z=t) (p : family t) (h : hosts t)
      (a : ∀ j, tracks (t.term j)) (ok : models t p h a) :
      models z ((congrArg family e).mpr p) ((congrArg hosts e).mpr h) (OAI.Computability.BorderVNP.Diagonal.CellEntries.FactoryReplay.move (V:=tracks) e.symm a) := by
    subst t
    exact ok
  have eqn : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  unfold EnrichedOuterReplay.advance
  rw [dite_eq_left hn]
  exact carry eqn ((M n hn).privatePrograms (rows n hn) c old (num ∘ pos))
    (enrichedEpochHosts ((M n hn).run c) (M n hn).saveNames) (EnrichedOuterReplay.emit (M n hn) y hy pos c tags)
    ((M n hn).privatePrograms_tagModels (rows n hn) (ports n) (ports (n+1)) (layout n hn) y hy pos num c old tags pred prior) q

variable (bottom : Admissible good 0) (progs : Site.Programs bottom.val.pack.layout)
    (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)
    (condition : Hidden → bottom.val.pack.layout.Site → (ℕ → Bool) → Prop)
    (seed : ∀ h, TagModels bottom.val.pack.layout bottom.val.rows.edge (ports 0) progs (base h).tags num (condition h))

include layout seed in
/-- Every original private birth obeys exactly its own copy's predicate throughout
the complete attained public history, on the physical sparse edge and port names. -/
theorem historyPrivatePrograms_tagModels (n : ℕ) (hn : n≤T) (q : (packHistory bottom M.epoch n).Index)
    (z : Fin ((fan S)^n) → Hidden) :
    let state := ((packHistory bottom M.epoch n).term q).val
    let tag := Outer.term (fun _ (s : Admissible good _) => s.val.pack.layout) bottom M.epoch base
      (EnrichedOuterReplay.advance M y hy pos) n z q
    let names := originalNames (k:=fan S) (fun _ : Unit => bottom.val.pack) n (fun _ => ())
    let pred := fun v => condition (z (names v).1) (names v).2
    TagModels state.pack.layout state.rows.edge (ports n) (M.historyPrivatePrograms rows (num ∘ pos) bottom progs n hn q)
      (@Tracked.tags _ _ _ (Port (fan S) Team n) Param Gadget (Replay.batchFinite (fan S) Team n) inferInstance exp _ tag) num (carryPred (enrichedNestedHosts M bottom n hn q).site pred) := by
  induction n with
  | zero =>
    intro state tag names pred v
    exact (seed (z 0) v).congrPred fun g => (carryPred_old (Retains.id bottom.val.pack.layout).site pred v (extendWork g)).symm
  | succ n ih =>
    intro state tag names pred
    let h := Nat.lt_of_succ_le hn
    let H := packHistory bottom M.epoch n
    let c i := H.term (q.1 i)
    let old i := M.historyPrivatePrograms rows (num ∘ pos) bottom progs n h.le (q.1 i)
    let block (i : Fin (fan S)) (j : Fin ((fan S)^n)) := z (copyIndex (fan S) n (i,j))
    let child i := Outer.term (fun _ (s : Admissible good _) => s.val.pack.layout) bottom M.epoch base
      (EnrichedOuterReplay.advance M y hy pos) n (block i) (q.1 i)
    let orig := originalNames (k:=fan S) (fun _ : Unit => bottom.val.pack) n (fun _ => ())
    let keep i := enrichedNestedHosts M bottom n h.le (q.1 i)
    let childPred i := carryPred (keep i).site (fun v => condition (block i (orig v).1) (orig v).2)
    have next := M.stepPrivatePrograms_tagModels rows ports layout y hy pos num h c old child childPred
      (fun i => ih h.le (q.1 i) (block i)) q.2
    have lifts : carryPred (Retains.parallel keep).site pred = (fun v => childPred v.1 v.2) :=
      carryPred_parallel keep pred
    have join := (congrArg (carryPred (enrichedStepHosts M h c q.2).site) lifts.symm).trans
      (carryPred_trans (Retains.parallel keep).site (enrichedStepHosts M h c q.2).site pred)
    intro v
    exact (next v).congrPred fun g => Iff.of_eq (congrFun (congrFun join v) (extendWork g))

include layout seed in
/-- The row-major flattened terminal presents every original independent work
predicate on its actual retained physical host, and every scalar read belongs
to the specialized tag at that site's exact incidence input. -/
theorem terminalPrivatePrograms_tagModels (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((fan S)^T) → Hidden) :
    let state := ((packHistory bottom M.epoch T).term q).val
    TagModels (flattenPack T state.pack).layout state.rows.edge (Flat.portRows T (ports T))
      (M.terminalPrivatePrograms rows (num ∘ pos) bottom progs q)
      (@Tracked.tags _ _ _ (Port (fan S) Team T) Param Gadget (Replay.batchFinite (fan S) Team T) inferInstance exp _ (@Tracked.flat _ _ _ _ _ _ _ (Replay.batchFinite (fan S) Team T) inferInstance _ _ _ (EnrichedOuterReplay.terminal M y hy pos bottom base q z))) num
      (carryPred (enrichedOuterHosts M bottom q).site (fun v => condition (z v.1) v.2)) := by
  intro state
  let orig := originalNames (k:=fan S) (fun _ : Unit => bottom.val.pack) T (fun _ => ())
  let nested := enrichedNestedHosts M bottom T le_rfl q
  let pred := fun v : (parallelPacks fun _ : Fin ((fan S)^T) => bottom.val.pack).layout.Site =>
    condition (z v.1) v.2
  let tag := EnrichedOuterReplay.terminal M y hy pos bottom base q z
  let p : Pack D _ _ (Entry Param Gadget) := ⟨state.pack.layout,@Tracked.tags _ _ _ (Port (fan S) Team T) Param Gadget (Replay.batchFinite (fan S) Team T) inferInstance exp _ tag⟩
  have old := M.historyPrivatePrograms_tagModels rows ports layout y hy pos num bottom progs base condition seed T le_rfl q z
  have flat := TagModels.flatten T p state.rows.edge (ports T)
    (M.historyPrivatePrograms rows (num ∘ pos) bottom progs T le_rfl q) num (carryPred nested.site (pred ∘ orig)) old
  have same : carryPred nested.site (pred ∘ orig) = carryPred (enrichedOuterHosts M bottom q).site pred := by
    rw [←carryPred_equiv orig pred]
    exact carryPred_trans orig.symm.toEmbedding nested.site pred
  intro v
  exact (flat v).congrPred fun g => Iff.of_eq (congrFun (congrFun same v) (extendWork g))

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPointerReportRead
section
/-! # The signed source operand after a real native report on the selected packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Packing Packing.Inherited CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork RoutingISA

variable {σ Orig Port : Type} [Fintype σ] [Fintype Port]
    {s m n d k w entries D : ℕ} {bits : Port → ℕ} (a : SignedTaskArena.Layout)
    (F : Fields s m n a.cube.cells d k w σ) (boxes : Fin s → List (Source.Box Orig)) (entry : Fin entries → Fin s)
    (N : Network D Port bits) (cell : N.Site → Fin a.cube.cells) (state : N.Site → Site)
    (sites : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : Port ↪ Fin n)
    (x : σ → Bool) (physical : Represents N cell (fun v => (state v).size) sites edge port F x)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^w)
    (host : Fin entries → N.Site) (hosts : ∀ i, entry i=sites (host i))
    (old : ℕ → ℕ) (owners : ∀ i, old i.val=(cell (host i)).val)

open VPVNP.BurstRAM RoutingISA.Evaluator DiagonalTallyCellReports CellSparse.Packet.Source

include physical sizeFit hosts owners in
/-- The emitted original-site operand still points to the verifier body after
a complete native signed report. The selected quadratic gap absorbs every
charged report in this cell and every other cell uses its own stride. -/
theorem returned_pointer_body {order desc gadgets digits : ℕ} (hn : 1≤order)
    (wordFit : a.cube.stop < 2^w)
    (capacity : ∀ c, suppliedSize N cell c+order^2+
      (∑ j : Fin entries, if cell (host j)=c then desc else 0) ≤ a.cube.cellStride)
    (i : Fin entries) {frameBase ctl : ℕ} {axis : Fin (a.cube.n+1)}
    {l : ReportLayout} {reports : List (ReportCell l)} {q : ReportCursor} {mount : ℕ}
    {mem : Memory w} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : RoutingISA.Bank w}
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter frameBase ctl axis) l reports q)
    (seed : PreparedReportInput pub mem reports q mount) (r : Returns prepareCellReports pub mac reg mem)
    (tails : ∀ row∈reports, row.number=(cell (host i)).val → row.supplied=suppliedSize N cell (cell (host i)) ∧
      row.supplied+row.tailWidth≤TeamScales.width order (1/4))
    (hdr : ℕ) (fs : List Factor) :
    let slot := value (fun j => (frame F boxes entry a.cube.cellBank a.cube.cellStride (order^2) desc gadgets digits).eval x (.inr i,j))
    Delivered (description:=desc) (readings mem) slot hdr fs →
      Delivered (description:=desc) (readings r.val.2.2) slot hdr fs := by
  intro slot arrived
  let c := cell (host i)
  let bank := (a.cube.cellWriter frameBase ctl axis).bank c.val
  let start := slot-bank
  have limits := pointer_report_gap a F boxes entry N cell state sites edge port x physical sizeFit host hosts old owners
    (order^2) desc gadgets digits wordFit capacity i
  have low (t : ℕ) (ht : t≤order^2) : bank+suppliedSize N cell c+t ≤ slot := by
    simpa only [bank,CellBanks.Layout.bank,CubeArena.Layout.cellWriter,Nat.mul_comm c.val a.cube.cellStride] using limits.1 t ht
  have top : slot+desc≤bank+a.cube.cellStride := by
    simpa only [bank,CellBanks.Layout.bank,CubeArena.Layout.cellWriter,Nat.mul_comm c.val a.cube.cellStride] using limits.2.1
  have baseWord := low 0 (Nat.zero_le _)
  have address : bank+start=slot := by dsimp only [start]; omega
  have quart : TeamScales.width order (1/4) ≤ order := Nat.floor_le_of_le (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ (order:ℝ)) (by norm_num : (1/4:ℝ)≤1))
  have budget : order≤order^2 := by nlinarith
  have reserved (row : ReportCell l) (member : row∈reports) (same : row.number=c.val) :
      row.supplied+row.tailWidth ≤ start := by
    obtain ⟨width,charge⟩ := tails row member same
    change row.supplied=suppliedSize N cell c at width
    have enough := low row.tailWidth (by omega)
    omega
  have read : Delivered (description:=desc) (readings mem) (bank+start) hdr fs := address ▸ arrived
  have save := returned_opaque alloc seed r c start hdr fs (by change start+desc≤a.cube.cellStride; omega) reserved read
  change Delivered (description:=desc) (readings r.val.2.2) (bank+start) hdr fs at save
  rwa [address] at save

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedOwnedAddress
section
/-! # The original signed descriptor on the actual owned and report returns -/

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


/-- Transfer a complete original verifier body from the actual routed
receiver to the returned team's owned-group memory at the emitted address. -/
theorem SharedWriters.owned_body_at (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (addr head description : ℕ) (fs : List CellSparse.Factor)
    (begins : ar.cellBank≤addr) (ends : addr+description≤ar.stop)
    (arrived : Delivered (description:=description) (readings (H u).history.val.2.2) addr head fs) :
    Delivered (description:=description) (readings (F.output u)) addr head fs := by
  intro b used
  have above : ar.publicBase≤ar.cellBank := (Nat.le_add_right ..).trans (OAI.Computability.BorderVNP.FiniteEvaluator.CubeAllocation.host_order ar).2.1
  have byte := b.isLt
  have kept := writer.owned_delivery_word symbols handoff receipt u (addr+b.val) (by omega) (Or.inl (by omega))
  exact (congrArg Fin.val kept).trans (arrived b used)

end TeamContraction

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM RoutingISA.Evaluator FiniteEvaluator Packing Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs BorderVNP.Cube
open CellSparse.Packet.Source (Delivered)


variable (a : Layout) {team frame offsets control live portCount bundles b bits : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → BottomReports.BundleHeader)
    {D s m n d k J A origin : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {width : P → ℕ}
    (N : Network D P width) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n a.cube.cells d k bits σ) {x : σ → Bool} {original : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^bits)
    (space : ∀ c, suppliedSize N cell c ≤ a.cube.cellStride)
local notation "H" => a.openInputs team frame offsets control live portCount bundles b owner header

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {entry : Memory w}
    {geo : ℕ → ℕ} (atFrame : (pub 0).val=frame)
    (oldFrame : Header frame origin m a.cube.cells J (readings entry)) (image : Image F original ports x origin geo)
    (retained : ∀ z, origin ≤ z → z<origin+5*m → readings entry z=geo z)
    (first : frame+112 ≤ a.cube.header.header)
    (ready : OpenSuffix.Ready (a.openInputs team frame offsets control live portCount bundles b owner header)
      frame (readings entry) w)
    (placed : OpenSuffix.Placement (a.openInputs team frame offsets control live portCount bundles b owner header)
      a.cube a.before frame (readings entry))
    (opened : Returns OpenSuffix.code pub mac reg entry)

open DiagonalTallyCellReports

include rep codes fit space oldFrame image retained atFrame first ready placed in
/-- A true receiving address above this cell's supplied prefix and every
emitted report choice survives the opened host controls and signed report.
Both endpoints are actual native returns, with the same original ordinal. -/
theorem Layout.reported_body_at {axis : Fin (a.cube.n+1)} {reportDescription packet : ℕ}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    (allocation : ReportAllocation a.before a.after (a.cube.cellWriter frame control axis) l cs q)
    (seed : PreparedReportInput pub opened.val.2.2 cs q reportDescription)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (c : Fin a.cube.cells) (slot head : ℕ) (fs : List CellSparse.Factor)
    (low : a.cube.cellBank+c.val*a.cube.cellStride+suppliedSize N cell c≤ slot)
    (high : slot+packet≤a.cube.cellBank+c.val*a.cube.cellStride+a.cube.cellStride)
    (tails : ∀ row∈cs, row.number=c.val → a.cube.cellBank+c.val*a.cube.cellStride+row.supplied+row.tailWidth≤ slot)
    (received : Delivered (description:=packet) (readings entry) slot head fs) :
    Delivered (description:=packet) (readings report.val.2.2) slot head fs := by
  let bank := a.cube.cellBank+c.val*a.cube.cellStride
  let start := slot-bank
  have addr : bank+start=slot := by dsimp only [bank,start]; omega
  have old : Delivered (description:=packet) (readings entry) (bank+start) head fs := addr ▸ received
  have rowBound (row : ReportCell l) (member : row∈cs) (same : row.number=c.val) : row.supplied+row.tailWidth≤ start := by
    have enough := tails row member same
    dsimp only [start,bank]
    omega
  have save := a.reported_delivered owner header N cell aux siteID edgeID portID F rep codes fit space
    atFrame oldFrame image retained first ready placed opened allocation seed report c start head fs
    (by dsimp only [start,bank]; omega) (by dsimp only [start,bank]; omega) rowBound old
  change Delivered (description:=packet) (readings report.val.2.2) (bank+start) head fs at save
  rwa [addr] at save

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedProducedSafety
section
/-! # Disjoint signed task ranges on the native owner scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Evaluator Evaluator.ScheduleClock CellPacket CellPacket.Supplement CellSparse
open CellSparse.Packet CellSparse.Packet.Source DiagonalTallyAllocation TypedTaskBuilder SparseExterior

variable {Site : Type} {w : ℕ} (a : Layout) (team frame offsets ctl live ports : ℕ)
    (raw : ℕ → ℕ) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (m : Memory w) (cells : ℕ → SparseExterior.Owned)

set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "num" => (R).before raw (R).cells
local notation "src" => Batch.produced R raw p geom extra
local notation "sl" => batchLayout a frame ctl num
local notation "cell" => fun i => cells (globalCell (R).toLayout raw i)
local notation "task" => fun i => ((cell) i).typed sl (src i).typed

/-- The true seven-word task row, the occupied source intervals and two real
allocator strides supply all three memory-disjointness premises of the signed
argument serializer. Rows may be empty and the same cell's two private
bursts retain their original source addresses. -/
theorem Layout.produced_sparse_safety (place : a.SparsePlacement frame ctl) (room : (R).toLayout.Room raw w)
    (image : readings m=(R).toLayout.published raw)
    (span : ∀ c < (R).cells, raw ((R).sorted+(R).padded+((R).stops+c))-raw ((R).sorted+(R).padded+c)-1=
      3*((p c).parts.length+3))
    (rank : ∀ c c' : Fin (R).cells, c<c' → raw ((R).sorted+(R).padded+((R).stops+c.val)) <
      raw ((R).sorted+(R).padded+c'.val))
    (sections : MergeSections R p geom extra)
    (rows : ∀ i < num, MergeFields (src i) (R).tasks (R).four i m)
    (bounds : ∀ i < num, a.CellSections (src i))
    (globals : ∀ c < (R).cells, (R).owner raw c=(R).team → (cells c).global=c)
    (bytes : ∀ c < (R).cells, (R).owner raw c=(R).team → (cells c).field.bytes.length ≤ a.fragments.stride)
    (fits : ∀ i < num, ((task) i).cell.payload.length≤a.p.scratchStride ∧ (((task) i).cell.burst w).length≤a.p.burstStride) :
    MergeRanges src num (R).tasks (R).four ∧
    (∀ i < num, ∀ addr, TypedSources (src i).typed addr → inputRegion a num addr) ∧
    (R).toLayout.Arenas raw w task := by
  have arena := MergeArena.of_signed_layout R a team frame offsets ctl rfl place.cells place.sortedBank rfl rfl rfl rfl rfl
  have merge := MergeRanges.of_sections R raw p geom extra arena sections room span rank (fun i hi => (rows i hi).prefixEnd)
  have global (i : ℕ) (hi : i < num) : ((cell) i).global<a.fragments.cells := by
    have hc := (global_spec (R).toLayout raw hi).1
    exact (globals _ hc (global_spec (R).toLayout raw hi).2.1) ▸ hc
  have lengths (i : ℕ) (hi : i < num) := bytes _ (global_spec (R).toLayout raw hi).1 (global_spec (R).toLayout raw hi).2.1
  have rectangles := a.compressed_arenas team frame offsets ctl num w raw cell src m room image rfl
    (fun i hi => (rows i hi).task) global lengths
    (fun i hi => (bounds i hi).ranges.1) (fun i hi => (bounds i hi).ranges.2) fits
  refine ⟨merge,?_,rectangles.1⟩
  intro i hi addr touched
  let b := bounds i hi
  exact supplemental_inputRegion a num (src i) b.prefixEnd b.descriptors b.inputs b.geometry b.merged b.supplement touched

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedLaunchedCells
section
/-! # The signed argument source on the attained sparse emission and task return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {w n : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    {Site : Type} {pub : Arg → Word w} (mac : TeamOpcode.Macros w 8) (s : Bank w)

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

set_option maxHeartbeats 1400000 in
/-- The canonical sparse argument input and its submitted logical cells are
chosen on the actual post-report RAM. Every consumed row is the one assigned
to this team's compact ordinal. The same sampled report bits, immutable
geometry, private clock and physical packed words feed the native evaluator. -/
theorem SparseEmission.signed_call_input {u v k : ℕ}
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
      ((logical) c).directory.ProfileWidths ∧ SparseExterior.clock w ((logical) c).directory ((logical) c).privateWires (field c).field ≤ n^25) :
    ∃ arg : SparseCallInput pub patch.built, ∃ decoded : SparseArgumentCells n arg,
      decoded.rows.cells=logical ∧
      decoded.rows.payload=(fun c => Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes) ∧
      ProducedRoster a R raw patch.placed patch.geometry patch.extra arg ∧
      arg.count=num ∧ arg.owned=os ∧ arg.tasks=task ∧ (∀ i : Fin num, arg.owned i.val=(row i).owned (fit:=fit) (cells:=cells)) ∧
      ∀ r : Returns (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac s patch.built,
        ∃ result : GeneratedCells SparseExterior.driver n pub r.val.2.2,
          result.cell=logical ∧ result.payload=decoded.rows.payload ∧
          let f := CellDispatch.Frame.ofMemory pub r.val.2.2
          f.base+3*f.count≤2^w := by
  let p := patch.placed
  let gs := patch.geometry
  let extra := patch.extra
  have bounds := e.globalCells_bounds row ownerOrder
  have receipt := e.globalCells_initial row ownerOrder patch place geo limit
  have span := patch.span
  have order := a.sparse_order place.cells
  have part : a.fragments.start ≤ a.fragments.external ∧ a.fragments.external ≤ a.fragments.limit := by
    dsimp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors,FragmentArena.Layout.triples,
      FragmentArena.Layout.pairs,FragmentArena.Layout.quads,FragmentArena.Layout.limit,FragmentArena.Layout.counts]
    omega
  have addresses : (R).sorted+(R).padded ≤ a.before.merged ∧ ctl+37 ≤ a.before.merged ∧
      ctl+37 ≤ a.fragments.start ∧ frame+112 ≤ a.fragments.start := by
    have bankStart := order.1.trans order.2.1
    have bankMerged := bankStart.trans (part.1.trans (part.2.trans order.2.2.1))
    exact ⟨place.sortedBank.trans bankMerged,place.beforeBank.trans bankMerged,
      place.beforeBank.trans bankStart,place.beforeControl.trans ((Nat.le_add_right ..).trans (place.beforeBank.trans bankStart))⟩
  have high₀ : a.before.merged+a.cube.cells ≤ a.before.limit := order.2.2.2.1.trans
    ((Nat.le_add_right ..).trans order.2.2.2.2.1)
  have calls := patch.room.calls
  change a.before.limit+3*a.cube.cells<2^w at calls
  have four : a.before.four+4*a.cube.cells≤a.before.limit := by
    have cap := Nat.mul_le_mul_left 4 place.cells
    change 4*a.cube.cells ≤ 4*a.before.bound.cells at cap
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six]
    omega
  have width : raw (frame+30)=w := by
    rw [e.original _ (by rw [geo.control]; have := place.beforeControl; omega) (.inl (by omega))]
    exact word
  have loaded (j : ℕ) (hj : j ∈ [11,17,31,32,34,35,36]) : raw (ctl+j)=a.controls j := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rw [e.original _ (by rw [geo.control]; omega) (.inl (by omega))]
    exact controls ⟨j,by omega⟩
  have hiSupp : a.fragments.external ≤ (R).supplemental := part.2.trans (Nat.le_add_right ..)
  have sections := MergeSections.of_public_private R p gs extra description publicEnd geometry (fun c hc j hj => by
    obtain ⟨lo,hi,body⟩ := originals c hc j hj
    exact ⟨lo,hi.trans hiSupp,body⟩) sup
  have zones (i : ℕ) (hi : i < num) := a.produced_signed_sections team frame offsets ctl live ports raw p gs extra place patch.room span
    publicEnd geometry (fun c hc j hj => by
      obtain ⟨_,hi,body⟩ := originals c hc j hj
      dsimp only [p]
      omega) sup (fun j hj => (stored j hj).prefixEnd) hi
  obtain ⟨ranges,regions,arenas⟩ := a.produced_sparse_safety team frame offsets ctl live ports raw p gs extra
    patch.built field place patch.room patch.image span rank sections stored zones (fun c hc own => (bounds c hc own).1)
    (fun c hc own => (bounds c hc own).2.1) sizes
  have cap := produced_call_cap (w:=w) (n:=n) a R raw p gs extra field (fun c hc own => (paid c hc own).1)
  have mergedLimit : a.before.merged ≤ a.before.limit := (Nat.le_add_right _ _).trans high₀
  have frameMerged := addresses.2.2.2.trans (part.1.trans (part.2.trans order.2.2.1))
  have controlCalls := addresses.2.1.trans mergedLimit
  have controlTasks : ctl+37 ≤ (R).tasks := controlCalls.trans (Nat.le_add_right ..)
  let input := SparseCallInput.ofOwned (n:=n) pub mac s patch.built a R raw p gs extra field fp taskFields patch.room
    patch.image width (show ctl+36<2^w by omega) (four.trans (by omega)) rfl rfl rfl rfl place.cells loaded span
    ⟨place.primary,frameMerged⟩ ⟨addresses.1.trans mergedLimit,high₀⟩ place.beforeControl ⟨controlCalls,controlTasks⟩ place.controller
    (.inl addresses.2.1) (addresses.2.2.2.trans part.1) stored ranges (fun c hc own => (bounds c hc own).1)
    (fun c hc own => (bounds c hc own).2.1) (fun c hc own => (bounds c hc own).2.2.1)
    (fun c hc own => (bounds c hc own).2.2.2.1) (fun c hc own => (bounds c hc own).2.2.2.2)
    receipt regions arenas cap
  let actual : SparseArgumentCells n input :=
    SparseCallInput.ofOwnedCells pub mac s patch.built a R raw p gs extra field (fun c hc own => (paid c hc own).2)
  have roster : ProducedRoster a R raw p gs extra input := SparseCallInput.ofOwned_roster a R raw p gs extra field
  refine ⟨input,actual,rfl,rfl,roster,rfl,rfl,rfl,fun i => e.globalCells_at row i,?_⟩
  intro r
  rw [input.return_memory r]
  have packed := actual.rows.packed
  have frameKept := input.typed.control.survives.1
  refine ⟨⟨actual.rows.cells,actual.rows.payload,?_⟩,rfl,rfl,?_⟩
  · rw [frameKept]
    exact packed
  · rw [frameKept]
    exact actual.extent

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedSparseVisit
section
/-! # The sparse patch on the real signed argument history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM FragmentRows SignedTaskArena CellPacket

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (a : SignedTaskArena.Layout)
local notation "head" => readings pub 0
local notation "f" => FragmentRows.Layout.fromFrame (readings pub 0) (readings m)

/-- Split a genuine returning argument trace once. The emitter and the patch
obtained from its first two returns name exactly the live memory of its last
three native producers, for all original and supplemental cell descriptors. -/
theorem signed_argument_patch {ctl u v k team offsets live ports : ℕ} (x : Returns SignedPrep.arguments pub mac s m)
    (fit : (f).Fits w (readings m)) (pointer : readings m (head+92)=ctl)
    (words : ∀ i : Fin 37, readings m (ctl+i.val)=a.controls i.val)
    (before : head+112 ≤ ctl) (start : ctl+37 ≤ a.fragments.quads)
    (cables : (f).host.count=a.cube.cables) (raw : readings m (head+9)≤a.cube.maxRows)
    (cells : readings m (head+11)=a.cube.cells) (high : a.endAddress w u v k<2^w) :
    let visits := (argumentVisitsEquiv pub mac s m).symm x
    let R := a.controlRows team head offsets ctl live ports
    ∃ e : SparseEmission a f m fit cells.symm, e.bank=visits.1.val.2.1 ∧ e.output=visits.1.val.2.2 ∧
      ∀ (Site : Type) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record),
      R.toLayout.Fields (readings e.output) → R.toLayout.Room (readings e.output) w →
      (∀ c < R.cells, readings e.output (R.sorted+R.padded+(R.stops+c))-readings e.output (R.sorted+R.padded+c)-1 =
        3*((p c).parts.length+3)) →
      ∃ patch : SparsePatch (w:=w) Site R (readings e.output), patch.placed=p ∧ patch.geometry=geom ∧ patch.extra=extra ∧
        patch.built=visits.2.1.val.2.2 ∧ ∃ last : Returns
          (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac visits.2.1.val.2.1 patch.built,
          last.val.2.2=x.val.2.2 := by
  intro visits R
  obtain ⟨e,bank,mem⟩ := emission_of_return pub mac s m a fit pointer words before start cables raw cells high visits.1.property
  refine ⟨e,bank,mem,?_⟩
  intro Site p geom extra fields room span
  have checked := TypedTaskBuilder.program_run pub mac e.bank e.output R.toLayout rfl fields room
  obtain ⟨es,t,mt,run,_,image⟩ := checked
  rw [bank,mem] at run
  have state := (visits.2.1.property.unique_of_deterministic (by decide) run).2.2
  let patch : SparsePatch (w:=w) Site R (readings e.output) :=
    ⟨visits.2.1.val.2.2,p,geom,extra,room,(congrArg readings state).trans image,span⟩
  refine ⟨patch,rfl,rfl,rfl,rfl,visits.2.2,?_⟩
  have finish := argumentVisitsEquiv_val pub mac s m visits
  rw [show argumentVisitsEquiv pub mac s m visits=x from Equiv.apply_symm_apply ..] at finish
  exact (congrArg (fun z => z.2.2) finish).symm

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedProducerMergeRows
section
/-! # The two real task headers on a returning signed report and fragment scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM FragmentRows SignedTaskArena CellPacket CellPacket.Supplement
open DiagonalTallyAllocation DiagonalTallyCellReports TypedTaskBuilder

variable {w description team frame offsets ctl live ports : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout}
    {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {s : Bank w} {mac : TeamOpcode.Macros w 8}
    {source : ℕ → ℕ}
local notation "R" => a.controlRows team frame offsets ctl live ports

/-- Both the four supplemental control words and the seven typed task words
are the physical rows for the same compact owned ordinal after an arbitrary
signed report, real fragment sort, and native task builder. -/
theorem signed_producer_merge_rows {Site : Type} (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q description) (r : Returns prepareCellReports pub mac s m)
    {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f r.val.2.2 fit cells)
    (patch : SparsePatch (w:=w) Site (R) (readings e.output))
    (controls : (R).Room w) (image : readings m=(R).published source)
    (physical : banks.bankStart=a.cube.cellBank) (frameEq : rl.frame=frame)
    (place : a.SparsePlacement frame ctl) (geomPhysical : SparseGeometry a f offsets ctl)
    {i : ℕ} (member : i<(R).before (readings e.output) (R).cells) :
    let raw := readings e.output
    let c := globalCell (R).toLayout raw i
    let o := Batch.produced (R) raw patch.placed patch.geometry patch.extra i
    raw ((R).offsets+2*(R).cables+c)+raw ((R).tails+c)=(patch.placed c).external.length →
      o.typed.Stored patch.built (R).tasks i ∧
      WordsAt (readings patch.built) ((R).four+4*i) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords] ∧
      o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length=o.layout.tail := by
  intro src c o wires
  let equiv := reportReturnEquiv seed mac s
  let tape := equiv.symm r
  have returned := (reportReturnEquiv_spec seed mac s tape).2.2
  rw [show reportReturnEquiv seed mac s tape=r from equiv.apply_symm_apply r, prepareWrites_image] at returned
  have lowRead (z : ℕ) (below : z<banks.bankStart) (away : z≠rl.frame+35) : readings r.val.2.2 z=readings m z := by
    rw [returned]
    exact (alloc.tape _ _).prepare_geometry_word _ _ below away
  have midRead (z : ℕ) (lower : a.before.merged≤z) (upper : z<a.before.limit) : readings r.val.2.2 z=readings m z := by
    rw [returned]
    apply writes_outside
    intro x hx
    rw [prepareWrites,List.mem_append] at hx
    rcases hx with yes|yes
    · rcases (alloc.tape _ _).outsideMiddle x yes with lo|hi
      · exact .inr (lo.trans lower)
      · have above : a.after.start≤a.after.packed := by
          simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
        exact .inl (upper.trans_le (alloc.preBefore.trans (above.trans hi)))
    · obtain rfl := List.mem_singleton.mp yes
      have frameLo := alloc.frameBefore
      have bank := alloc.bankBefore
      have middle : a.before.start≤a.before.merged := by
        simp only [BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]; omega
      exact .inr (by change rl.frame+35+1≤z; omega)
  have writer := a.cube.writer_order
  have order := a.sparse_order place.cells
  have base := place.beforeControl
  have below := place.beforeBank
  have above : a.cube.pairBase≤a.cube.cellBank := Nat.le_add_right ..
  have owners (j : ℕ) (hj : j<(R).cells) : (R).owner src j=(R).owner source j := by
    let addr := (R).banks+2*j
    have jlt : j<a.cube.cells := hj
    have start : addr < banks.bankStart := by dsimp only [addr]; change a.cube.hostDirectory+2*j<banks.bankStart; rw [physical]; omega
    have hi : addr < a.fragments.start := (physical ▸ start).trans_le (order.1.trans order.2.1)
    have after : a.cube.header.header ≤ addr := by dsimp only [addr]; change _ ≤ a.cube.hostDirectory+2*j; omega
    have clear : addr ≠ (f).control+29 := by
      have bound := geomPhysical.controller
      rw [geomPhysical.control]
      omega
    have beforeRow : readings m addr=source addr := by
      rw [image,CellControlRows.Layout.published]
      have away := controls.inputApart j hj addr (.inl rfl)
      rw [Function.update_of_ne (fun eq => away (.inr (.inr eq))),CellControlRows.image_outside _ _ le_rfl away]
    have earlier := geomPhysical.controller
    change src addr=source addr
    exact (e.original addr clear (Or.inl hi)).trans ((lowRead addr start (by rw [frameEq]; omega)).trans beforeRow)
  have lower : a.fragments.limit≤a.before.four := by
    have off : a.fragments.limit=a.before.tailWidths := rfl
    have bounds := a.before.ordered
    omega
  have frag : a.fragments.start≤a.fragments.limit := by rw [a.fragments.footprint]; omega
  have held (j : ℕ) (hj : j<(R).before source (R).cells) (k : ℕ) (hk : k<4) :
      src ((R).four+4*j+k)=(R).published source ((R).four+4*j+k) := by
    have jl : j<a.cube.cells := hj.trans_le ((R).before_le source (R).cells)
    have enough : a.cube.cells≤a.before.bound.cells := place.cells
    have bound := a.before.ordered.2.2.2.2.1
    let addr := (R).four+4*j+k
    have lo : a.before.four≤addr := by change _ ≤ a.before.four+4*j+k; omega
    have clear : addr ≠ (f).control+29 := by rw [geomPhysical.control]; omega
    change src addr=(R).published source addr
    rw [←image]
    exact (e.original addr clear (Or.inr (lower.trans lo))).trans (midRead addr (by have := a.before.ordered; omega) (by change a.before.four+4*j+k<a.before.limit; omega))
  have apart (j : ℕ) (hj : j<(R).before src (R).cells) (k : ℕ) (hk : k<4) : ¬(R).outputAt ((R).four+4*j+k) := by
    let addr := (R).four+4*j+k
    have jl : j<a.cube.cells := hj.trans_le ((R).before_le src (R).cells)
    have pay := a.before.ordered.2.2.2.2.1
    have num : a.cube.cells ≤ a.before.bound.cells := place.cells
    have lo : a.before.four≤addr := by change _ ≤ a.before.four+4*j+k; omega
    have high : addr < a.before.limit := by change a.before.four+4*j+k < _; omega
    change ¬(R).outputAt addr
    rintro (⟨x,_⟩|⟨idx,_,eqn⟩|eqn)
    · change a.before.limit+3*a.cube.cells ≤ addr at x
      omega
    · change addr=a.before.limit+3*idx at eqn
      omega
    · change addr=frame+90 at eqn
      omega
  have cellRange := (global_spec (R).toLayout src member).1
  have span : src ((R).sorted+(R).padded+((R).stops+c))-src ((R).sorted+(R).padded+c)-1=
      3*((patch.placed c).parts.length+3) := patch.span c cellRange
  exact Batch.producer_rows (R) source src patch.built patch.placed patch.geometry patch.extra controls patch.room
    patch.image owners held apart member (by change src ((R).sorted+(R).padded+c)<src ((R).sorted+(R).padded+((R).stops+c)); omega) span wires

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end
end
end
