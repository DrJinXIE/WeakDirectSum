module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G026
public import OAI.Grouped.G023
public import OAI.Grouped.G043
public import OAI.Grouped.G040
public import OAI.Grouped.G042
public import OAI.Grouped.G037
public import OAI.Grouped.G046
public import OAI.Grouped.G039
public import OAI.Fused.W0030
public import OAI.Compact.P103
public import OAI.Grouped.G036
public import OAI.Grouped.G045
public import OAI.Grouped.G041
public import OAI.Grouped.G044
public import OAI.Fused.W0032
public import OAI.Grouped.G035
public import OAI.Grouped.G032
public import OAI.Grouped.G034
public import OAI.Grouped.G030
public import OAI.Grouped.G018

@[expose] public section

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalCellReportCountChoice
section


/-! # The unique native little-endian count spelling in each physical report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse VPVNP.TapeWord VPVNP.BurstRAM


open scoped Classical

theorem bank_words (pre tail : List Bool) :
    literalBitsAt (fun i => (lookup (pre++tail) i).toNat) pre.length tail := by
  intro i
  have hi : i.val < tail.length := by simpa using i.isLt
  simp [lookup,List.head?_drop,hi]

/-- Actual bit-bank readback of the supplemental count and use choices,
separating the RAM array address from the index in the private assignment. -/
theorem ReportCell.bankRead {l : ReportLayout} (c : ReportCell l) (pre : List Bool) :
    (∀ g j, lookup (pre++c.bits) (pre.length+g.val*l.countWidth+j.val) = c.counts g j) ∧
      useBitsAt (fun i => (lookup (pre++c.bits) i).toNat) (pre.length+l.gadgets*l.countWidth) c.bundles := by
  let m := fun i => (lookup (pre++c.bits) i).toNat
  have hh : literalBitsAt m pre.length c.bits := bank_words pre c.bits
  rw [literalBitsAt,ReportCell.bits,List.map_append] at hh
  refine ⟨fun g j => ?_,use_bits m _ _ ?_⟩
  · have b := count_bits m pre.length c.counts hh.left g j
    change (lookup (pre++c.bits) (pre.length+g.val*l.countWidth+j.val)).toNat = (c.counts g j).toNat at b
    cases hv : lookup (pre++c.bits) (pre.length+g.val*l.countWidth+j.val) <;>
      cases hf : c.counts g j <;> simp [hv,hf] at b ⊢
  · simpa [literalBitsAt,List.length_flatten,List.map_ofFn,Function.comp_def,List.ofFn_const] using hh.right

/-- The unique count spelling for every ID, including IDs occurring zero times. -/
noncomputable def observationCounts (obs : List (Bool × Option ℕ)) (g d : ℕ) : Fin g → Fin d → Bool :=
  fun i => VPVNP.RAMSerialization.wordBits d ⟨(obs.filterMap Prod.snd).count i.val % 2^d,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

private theorem count_value (obs : List (Bool × Option ℕ)) (g d : ℕ)
    (hfit : ∀ i : Fin g, (obs.filterMap Prod.snd).count i.val < 2^d) (i : Fin g) :
    value (List.ofFn (observationCounts obs g d i)) = (obs.filterMap Prod.snd).count i.val :=
  (value_wordBits ⟨_,Nat.mod_lt _ (Nat.two_pow_pos _)⟩).trans (Nat.mod_eq_of_lt (hfit i))

/-- At a fixed local observation the actual native count check passes exactly
on its canonical finite-width spelling. Range-checking includes zero-valued
gadget rows. -/
theorem ReportCell.checkedCounts {l : ReportLayout} (c : ReportCell l) (pre : List Bool)
    (obs : List (Bool × Option ℕ)) (range : ∀ i ∈ obs.filterMap Prod.snd, i < l.gadgets)
    (fit : ∀ i : Fin l.gadgets, (obs.filterMap Prod.snd).count i.val < 2^l.countWidth) :
    countsValid (lookup (pre++c.bits)) (countFields pre.length l.gadgets l.countWidth) obs ↔
      c.counts = observationCounts obs l.gadgets l.countWidth := by
  let fields := countFields pre.length l.gadgets l.countWidth
  have hlen : fields.length = l.gadgets := countFields_length ..
  have hd (i : Fin fields.length) : word (lookup (pre++c.bits)) fields[i] =
      value (List.ofFn (c.counts (Fin.cast hlen i))) := by
    have r : fields[i] = List.ofFn (fun j : Fin l.countWidth => pre.length+i.val*l.countWidth+j.val) := by
      change (List.ofFn (fun k : Fin l.gadgets => List.ofFn (fun j : Fin l.countWidth =>
        pre.length+k.val*l.countWidth+j.val)))[i.val] = _
      rw [List.getElem_ofFn]
    rw [r,OAI.Computability.BorderVNP.DiagonalTallyOperandArray.word_eq_value,List.map_ofFn]
    exact congrArg value (congrArg List.ofFn (funext fun j => (c.bankRead pre).1 (Fin.cast hlen i) j))
  constructor
  · intro h
    funext i
    apply countBits_unique
    rw [count_value _ _ _ fit i]
    let z := Fin.cast hlen.symm i
    have eq := (hd z).symm.trans (h.2 z).symm
    have cast : Fin.cast hlen z = i := Fin.ext rfl
    rw [cast] at eq
    exact eq
  · intro h
    refine ⟨fun i hi => (range i hi).trans_eq hlen.symm,fun z => ?_⟩
    rw [hd z,h,count_value _ _ _ fit]
    rfl

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Fused.W0045
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyGadgetReadback
section
/-! # Raw gadget position lookup from the signed evaluator's owned cube receipts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks DiagonalTallyPacketEmit
open VPVNP.BurstRAM FiniteEvaluator

variable {w : ℕ} (a : Layout) (pub : Arg → Word w) (owner : Fin a.cube.header.d → ℕ) (team demand : ℕ)
variable (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)

local notation "cnt" => List.length (CubeVisits.teamList A.axis a.cube.header.blocks owner team)
local notation "scan" => a.cube.scanner (Fin.val (pub 0)) team A.axis.val a.cube.rowSelectorBits
local notation "fr" => a.lookupFrame cnt
local notation "actual" => CubeTriple.visits (l:=scan) A owner
local notation "ptr" => CubeConstants.idBase a.cube.stop a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s

/-- The natural-word input stores each gadget's actual position ID and the three words
for each visited corner in the team's native order. -/
noncomputable def gadgetLookup : CubePacket.Inputs a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s ℕ :=
  CubeDeck.inputs a.id fr a.cube.stop actual a.after.ids demand

/-- Read the true finite recipe and arbitrary gadget ID words installed by the native
constant program. Every owned-vertex argument is provided by the same physical
return, in the exact order in which its triples were written. -/
theorem wordPrepared_after_owned (original out : Memory w)
    (receipt : CubeTriple.Readback (l:=scan) A owner a.cube.powerBase a.cube.vertexBase a.cube.publicBase original out)
    (installed : CubeDeck.WordsAt fr a.cube.stop a.id (readings original))
    (initial : DiagonalTallyPacketEmit.Frame.resident {fr with count:=readings original ((pub 0).val+46)}
      (readings pub) (readings original))
    (tablePtr : (original ((pub 0).val+47)).val=ptr) (idPtr : (original ((pub 0).val+71)).val=a.after.ids)
    (packet : A.packetBase=a.cube.header.packetBase) (capacity : cnt ≤ a.cube.vertexCap)
    (reserved : cnt ≤ a.p.report.vertices)
    (digits : argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s ≤ a.p.report.cubeWidth)
    (primary : (pub 0).val+112 ≤ a.cube.header.header) (word : a.after.packed ≤ 2^w) :
    CubePacket.WordPrepared (gadgetLookup a pub owner team demand A) a.id pub out := by
  have place : a.cube.publicBase ≤ a.cube.stop := by
    have parts := a.cube.separated
    have pairs : a.cube.pairBase ≤ a.cube.cellBank := Nat.le_add_right ..
    exact parts.2.2.2.1.trans (pairs.trans parts.2.2.2.2.2)
  have deck := CubeDeck.WordsAt.preserve fr a.cube.stop a.id installed fr
    (fun k lo _ => congrArg Fin.val (receipt.above k (place.trans lo)))
  have resident := receipt.resident fr (pub:=pub) rfl rfl initial
  obtain ⟨frameRoom,tableRoom,tripleRoom,bankRoom,outputRoom,separate,idRoom⟩ :=
    a.lookup_rooms A packet capacity reserved digits primary word
  apply CubeDeck.wordPrepared a.id fr a.cube.stop a.id actual a.after.ids demand pub out deck resident
    receipt.triples receipt.banks ((receipt.field 47 (by decide) (by decide)).trans tablePtr)
    ((receipt.field 71 (by decide) (by decide)).trans idPtr) frameRoom tableRoom tripleRoom _ outputRoom separate idRoom
  intro i
  exact bankRoom ((CubeVisits.teamList A.axis a.cube.header.blocks owner team).get i).1

/-- Both the task and private-call stages transport the actual raw gadget deck via the
address footprint. Private signs and choice bits have no shared-memory effects. -/
theorem wordPrepared_after_calls {P : CubePacket.Inputs a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s ℕ}
    {initial before : Memory w} (prepared : CubePacket.WordPrepared P a.id pub initial)
    (preparation : ∀ k,CubePacket.ReadAt P pub k → before k=initial k)
    {mac : TeamOpcode.Macros w 8} {s es t mt} (run : Runs pub mac callOwnedCells s before es t mt) :
    CubePacket.WordPrepared P a.id pub mt := by
  rw [CellDispatch.memory_after_owned_calls run]
  exact CubePacket.WordPrepared.transfer P prepared preparation

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyGadgetHandoff
section
/-! # Raw gadget IDs on the actual returned route and owned-row history -/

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
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)} (sa : SignedTaskArena.Layout)
variable {decl : LengthDeclaration sa.cube.n sa.cube.header.d} {group : Fin sa.cube.header.d → Fin (R+1)}
variable {F : TeamRows.Returns (Fin (R+1)) sa.cube w}
variable {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) →
  Fin sa.cube.header.d → Fin (R+1)} {template : Frame} {count : ℕ}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9000 in
/-- From the original transmission and an actual owned return, recover the complete
raw gadget lookup precondition on the original team's output memory. The installed
words are the fixed position IDs chosen for this shortening identity. -/
theorem SharedWriters.returned_gadget_lookup (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) sa.cube.header.blocks sa.cube.K sa.cube.h decl group)
    (handoff : OwnedHandoff f g src sa.cube decl group template sa.id count F)
    {q : NativeAssignments.Routed (b := sa.cube.b) (s := sa.cube.s) owners}
    (receipt : ObservedOwned sa.cube decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (demand : ℕ) :
    let data := bankData q.2 sa.cube.header.packetBase sa.cube.singleBank
    let numbering := Fin.valEmbedding ∘ owners q.1
    let amount := (CubeVisits.teamList data.axis sa.cube.header.blocks numbering u.val).length
    let lookup := SignedTaskArena.gadgetLookup sa (F.pub u) numbering u.val demand data
    LookupPointers (sa.lookupFrame amount) sa.after.ids (readings (F.pub u) 0) (src u) →
    sa.after.packed ≤ 2^w → amount ≤ sa.p.report.vertices →
    Tally.argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s ≤ sa.p.report.cubeWidth →
      CubePacket.WordPrepared lookup sa.id (F.pub u) (F.output u) := by
  intro data numbering amount lookup pointers fit capacity width
  let fr := sa.lookupFrame amount
  obtain ⟨deck,initial,tablePtr,idPtr⟩ := writer.owned_word_boot handoff u fr sa.after.ids rfl rfl rfl rfl pointers
  have read := writer.owned_readback symbols handoff receipt u
  have shape : decl=Assignment.Routed.trueDeclaration sa.cube.b sa.cube.s q.1 := receipt.observed.1.symm
  rw [shape] at read
  have cap := CubeAllocation.team_count sa.cube data.axis numbering u.val
  have primary : (F.pub u 0).val+112 ≤ sa.cube.header.header := handoff.pub u ▸ (handoff.room u).primary
  exact SignedTaskArena.wordPrepared_after_owned sa (F.pub u) numbering u.val demand data
    (F.input u) (F.output u) read deck initial tablePtr idPtr rfl cap capacity width primary fit

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedLookupRegions
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Address regions of the genuine signed lookup after the owned schedule -/

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator DiagonalTallyPacketEmit BorderVNP.Cube BorderVNP.Cube.Tally
open BorderVNP.Cube.Padding.Banks

variable {w : ℕ} (a : Layout) (pub : Arg → Word w) (owner : Fin a.cube.header.d → ℕ)
    (team demand : ℕ) (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)

/-- Every read of the raw gadget ID computation, including its selected
packet-bank references, lies in one of the three actual signed-arena regions. -/
theorem gadgetLookup_readAt {addr : ℕ} (packet : A.packetBase=a.cube.header.packetBase)
    (read : CubePacket.ReadAt (gadgetLookup a pub owner team demand A) pub addr) :
    (∃ j ∈ CubePacket.frameWords, addr=(pub 0).val+j) ∨
    (a.cube.header.packetBase ≤ addr ∧ addr<a.cube.cellBank) ∨
    (a.cube.stop ≤ addr ∧ addr<CubeConstants.arenaEnd a.cube.stop a.id) := by
  let f := a.lookupFrame ((CubeVisits.teamList A.axis a.cube.header.blocks owner team).length)
  let scan := a.cube.scanner (pub 0).val team A.axis.val a.cube.rowSelectorBits
  have cap := CubeAllocation.team_count a.cube A.axis owner team
  exact CubeAllocation.read_location_numbered a.cube a.id a.id f a.after.ids rfl A packet cap
    (CubeTriple.visits (l:=scan) A owner) (fun i => ⟨((CubeVisits.teamList A.axis a.cube.header.blocks owner team).get i).1,rfl⟩)
    demand pub read

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTypedTallyReader
section
/-! # Exact readback of the scalar coordinates in the typed path assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {T r mult w pin : ℕ} (reader : ChosenReader chart (T+1) r mult w w pin)

local notation "par" => pairedTableParameters (k+1) s
local notation "J" => G.Entry ⊕ ι
local notation "query" => Board.Physical par pin w J
local notation "guess" => Guess (Fin par) reader.gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)
local notation "bits" => (par+2)*pin

/-- The actual gate reader sees the typed scalar multiplicities after the
physical serializer has written the dense coordinate array. Its indexing
uses the same scalar enumeration for shortening and cube entries. -/
noncomputable def readerImageOfTypedPacketTally {sites t link inner length B : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (extension : Fin 81 → Word w)
    (W : Wiring T sites t bits link inner length Edge) (star : ℕ) (ext : Exterior T sites link → Bool)
    (row col : Fin bits → Bool) (f : BroadcastFrame) (off copied : ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (hdr : List Bool) (bank : Bank w) (boot out : Memory w)
    (selected : Pins.Return pub mac bank boot) (tape : selected.val.1.flatMap TeamRAM.Event.choices=List.ofFn row)
    (tally : Tally (Fin (T+1)) (Fin par) J B) :
    let u := Fintype.card query
    let v := Fintype.card guess
    let start := l.entry w u v reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    let source := W.processorFields 0 col ext A.ibase A.hbase star
    let pins := W.pinLayout 0 A.ibase A.hbase star
    BootHeaderState source f ⟨off,copied,A.dense⟩ packet pub hdr bank boot →
    pub 20=word w start → (pub 0).val=A.frame → A.frame+30<2^w →
    pins.stride<2^w → sites*(W.program.length+t)<2^w → bits ≤ sites*(W.program.length+t) →
    Pins.LoopFits w pins → Pins.Separated pins →
    ReaderKept A packet.entry.length bits boot selected.val.2.2 out →
    A.ibase+bits ≤ l.tallyBits → A.hbase+bits ≤ l.tallyBits →
    A.dense+(6+3*reader.gates+u)*w ≤ l.tallyBits → l.endAddress w u v reader.gates < 2^w →
    (∀ c : Fin (par+Fintype.card J), ∀ j<w,
      out (l.tallyBits+(c.val*w+j)) = word w (((∑ a : Fin (T+1),DiagonalTallyRAM.tallyRow (tally.numberScalars (Fintype.equivFin J)) a c).testBit j).toNat)) →
      ReaderImage reader pub out row col tally.exponents (fun x ↦ ∑ a : Fin (T+1),tally.counts a x) := by
  intro u v start packet source pins loaded op frame fr stride total room fits sep kept rowRoom colRoom denseRoom endRoom sums
  let numeric := tally.numberScalars (Fintype.equivFin J)
  have image := readerImageOfPacketTally reader l A pdim gdim extension W star ext row col f off copied pub
    mac hdr bank boot out selected tape numeric loaded op frame fr stride total room fits sep kept
    rowRoom colRoom denseRoom endRoom sums
  have counts : (fun x : J => ∑ i : Fin (T+1), numeric.counts i (Fintype.equivFin J x)) =
      fun x => ∑ i : Fin (T+1), tally.counts i x := by
    funext x
    simp only [numeric, Tally.numberScalars, Equiv.symm_apply_apply]
  rw [counts] at image
  exact image

/-- Specialization to the basic signed task extension. -/
noncomputable abbrev readerImageOfTypedTally {sites t link inner length B : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (raw team subt : ℕ) (old : Fin 81 → Word w) :=
  readerImageOfTypedPacketTally (sites := sites) (t := t) (link := link) (inner := inner) (length := length)
    (B := B) (Edge := Edge) reader l A pdim gdim (l.extension raw team subt old)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyGadgetOperands
section
/-! # The actual signed lookup deck produces the complete native tally operand list -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks DiagonalTallyPacketEmit
open VPVNP.BurstRAM FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports DiagonalTallyRAM

variable {w : ℕ} (a : Layout) (pub : Arg → Word w) (owner : Fin a.cube.header.d → ℕ) (team demand : ℕ)
variable (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)

local notation "lookup" => gadgetLookup a pub owner team demand A

/-- Compose the actual post-private-call raw gadget deck with the verified cell
operand scan. Only the additional cell count, descriptor base and parameter width
are read from the suffix controls. All packet triples, bits and IDs are already
certified by the owned-group receipt. -/
theorem gadgetOperands {banks : CellBanks.Layout} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    (alloc : ReportAllocation a.before a.after banks l cs q)
    (bankStart : banks.bankStart=a.cube.cellBank) (bankCount : banks.cells=a.cube.cells)
    (bankStride : banks.stride=a.cube.cellStride) (zeroAddr : l.zeroAddr=a.cube.stop)
    (frame : (pub 0).val=l.frame) (mac : TeamOpcode.Macros w 8) (s : Bank w) (mem : Memory w)
    (prepared : CubePacket.WordPrepared lookup a.id pub mem)
    (report : DiagonalTallyMaterialize.supplied mem (cellEnd cs q) q.descriptors (cellOperands cs q))
    (count : (mem (l.frame+35)).val=(cellOperands cs q).length)
    (table : (mem (l.frame+44)).val=a.after.descriptors) (params : (mem (l.frame+95)).val=l.parameters)
    (vertices : (lookup).frame.count ≤ a.p.report.vertices)
    (digits : argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s ≤ a.p.report.cubeWidth)
    (frameRoom : l.frame+101<a.after.start) (room : a.after.fresh<2^w)
    (idCap : ∀ i, a.id (((lookup).visits i).entry demand)<l.gadgets)
    (dim : l.parameters+l.gadgets ≤ 2^w) :
    let X := lookup
    let cells := cellOperands cs q
    let suffix := a.after.suffixFrame cells.length X.frame.count l.zeroAddr l.parameters
    let os := cells++suffix.packetOperands l.frame (a.cube.stop+1) (fun i => a.id ((X.visits i).entry demand))
    ∃ es t mt, Runs pub mac (.seq producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands) s mem es t mt ∧
      traceCost es ≤ selectedOperandsTicks X.frame.count X.frame.width ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      DiagonalTallyMaterialize.supplied mt a.after.fresh a.after.descriptors os ∧
      (mt (l.frame+35)).val=os.length ∧ os.length ≤ a.after.bound.operands ∧
      (∀ k,operandReads a.after.descriptors os k → outsidePointers l.frame k ∧ k≠l.frame+34) ∧
      ∀ k,k<a.after.start → k≠l.frame+35 → mt k=mem k := by
  intro X cells suffix os
  have lits := a.literal_bounds
  have lower : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr := by
    rw [bankStart,bankCount,bankStride,zeroAddr,lits.1]
  have oneLo : banks.bankStart ≤ a.cube.stop+1 := by rw [bankStart]; have := lits.1; omega
  have frameFields := prepared.frame
  change X.frame.resident (readings pub) (readings mem) at frameFields
  obtain ⟨ct,_,_,_,_,z,_,_,_⟩ := frameFields
  simp only [readings,frame] at ct z
  have addr : (mem (l.frame+47)).val=X.table := frame ▸ prepared.tableWord
  have dest : (mem (l.frame+71)).val=a.after.ids := frame ▸ prepared.dstWord
  have before (i : Fin X.frame.count) (r : Reference) (hr : r∈recipe (X.visits i).selector (X.visits i).vertex a.cube.b a.cube.s) :
      r.address (X.visits i).base l.zeroAddr (a.cube.stop+1)<a.after.start := by
    rw [zeroAddr]
    exact prepared.below i r hr
  have capacity (i : Fin X.frame.count) : l.parameters+a.id ((X.visits i).entry demand)<2^w :=
    (Nat.add_lt_add_left (idCap i) _).trans_le dim
  let frame' := {(a.after.packetFrame X.frame.count X.frame.triples X.frame.recipes l.zeroAddr (a.cube.stop+1)
    (Fintype.card (Vertex (a.cube.n+1)))) with width:=argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s}
  have correct : frame'=X.frame := by unfold frame'; rw [zeroAddr]; rfl
  have args := alloc.selectedOperands pub mac s mem X.visits a.id demand X.frame.triples X.frame.recipes (a.cube.stop+1)
    X.table frame vertices digits lower (by rw [zeroAddr]; omega) oneLo lits.2 report frameRoom room addr
    prepared.tableFit prepared.deck (zeroAddr ▸ prepared.zero) prepared.one prepared.banks before capacity
  exact args (by change frame'.resident _ _; rw [correct]; exact prepared.frame)
    (by change frame'.Fits _ _ _; rw [correct,←frame]; exact prepared.fits)
    (by change frame'.recipeAt _ _ _ _ _ _; rw [correct]; exact prepared.recipe)
    prepared.triples ⟨count,ct,table,dest,zeroAddr ▸ z,params⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedLookupReports
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Signed table IDs survive every actual local report assignment -/

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation DiagonalTallyMaterialize DiagonalTallyRAM

variable {w : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}

/-- A cell publishes its guessed tail inside its receive bank. All remaining
report writes start in the pre-task or later descriptor allocation. -/
theorem ReportAllocation.bank_or_pre (h : ReportAllocation pre post banks l cs q)
    (seg : ReportWrite) (hs : seg ∈ cellWrites cs q) :
    seg.address+seg.data.length ≤ banks.bankStart+banks.cells*banks.stride ∨ pre.start ≤ seg.address := by
  rcases cellWrites_range cs q seg hs with streams|⟨c,hc,r⟩
  · right
    have a : pre.start ≤ pre.limit := by rw [pre.footprint]; omega
    have b := h.preBefore
    have p : post.start ≤ post.packed := by
      simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
    have t : post.packed ≤ post.refs := by unfold AfterTasks.refs; omega
    have u : post.refs ≤ post.descriptors := by unfold AfterTasks.descriptors; omega
    simp only [cursorRange,h.initial,ReportWrite.within] at streams
    omega
  · obtain ⟨base,room⟩ := h.receiving c hc
    have ordinal := Nat.mul_le_mul_right banks.stride (h.bankNumber c hc)
    rw [Nat.succ_mul] at ordinal
    change c.external = banks.bankStart+c.number*banks.stride at base
    simp only [cellRange,ReportWrite.within,h.widths,h.supplement,h.counters,
      BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths] at r
    omega

/-- All reported assignments, including rows later rejected by their cells,
preserve each protected primary, incoming packet or fixed-deck operand. -/
theorem ReportAllocation.read_before_tasks (h : ReportAllocation pre post banks l cs q)
    {m : Memory w} {pub : Arg → Word w} {description : ℕ}
    (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (r : Returns prepareCellReports pub mac s m) (addr : ℕ)
    (clear : addr ≠ l.frame+35) (early : addr<banks.bankStart ∨
      (banks.bankStart+banks.cells*banks.stride ≤ addr ∧ addr<pre.start)) :
    r.val.2.2 addr=m addr := by
  let E := assignedReportReturnEquiv seed mac s
  let rows := E.symm r
  let tape := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs tape = rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have actual : ReportAllocation pre post banks l rows.val q := same ▸ h.tape _ _
  have image := (assignedReportReturnEquiv_spec seed mac s rows).2
  change readings (E (E.symm r)).val.2.2=_ at image
  rw [E.apply_symm_apply,prepareWrites_image] at image
  apply Fin.ext
  change readings r.val.2.2 addr=readings m addr
  rw [image]
  apply writes_outside
  intro seg hs
  rcases List.mem_append.mp hs with cell|last
  · have lo := actual.aboveBankStart seg cell
    have gap := actual.bank_or_pre seg cell
    omega
  · rcases List.mem_singleton.mp last with rfl
    change addr<l.frame+35 ∨ l.frame+35+1 ≤ addr
    omega

end DiagonalTallyCellReports

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports
open RoutingISA.Evaluator BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : Layout) (owner : Fin a.cube.header.d → ℕ) (team demand : ℕ)
    (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)
local notation "X" => gadgetLookup a pub owner team demand A
local notation "deckEnd" => CubeConstants.arenaEnd a.cube.stop a.id

/-- At every actual report return the fixed cube ID, selected references, and
all their source words are the ones recovered on the original owned return. -/
theorem wordPrepared_on_reports (V : SignedPrep.Visits a.id pub mac s m)
    (H : OpenSuffix.Inputs)
    (prepared : CubePacket.WordPrepared X a.id pub V.owned.val.2.2)
    (packet : A.packetBase=a.cube.header.packetBase)
    (primary : (pub 0).val+112 ≤ a.cube.header.packetBase)
    (placement : OpenSuffix.Placement H a.cube a.before (pub 0).val (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H (pub 0).val (readings V.owned.val.2.2) w)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {banks : CellBanks.Layout} {description : ℕ}
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after banks l cs q)
    (frame : l.frame=(pub 0).val) (start : banks.bankStart=a.cube.cellBank)
    (count : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride) :
    CubePacket.WordPrepared X a.id pub V.reports.val.2.2 := by
  have past : a.cube.stop ≤ deckEnd := by simp only [CubeConstants.arenaEnd,CubeConstants.idBase]; omega
  have locus {j : ℕ} (read : CubePacket.ReadAt X pub j) := gadgetLookup_readAt a pub owner team demand A packet read
  have controls := OpenSuffix.placed_words H a.cube a.before deckEnd X ready placement V.controls.property
    primary past a.constants_le_before (fun _ => locus)
  apply CubePacket.WordPrepared.transfer X prepared
  intro addr read
  refine Eq.trans (alloc.read_before_tasks seed mac _ V.reports addr ?_ ?_) (controls addr read)
  · rcases locus read with ⟨j,hj,rfl⟩ | h | h
    · simp only [CubePacket.frameWords,List.mem_cons,List.not_mem_nil,or_false] at hj
      omega
    · omega
    · have headEnd := alloc.frameBefore
      have banksEnd := a.literal_bounds.1
      omega
  · rcases locus read with ⟨j,hj,rfl⟩ | h | h
    · left
      have hr := alloc.frameBefore
      simp only [CubePacket.frameWords,List.mem_cons,List.not_mem_nil,or_false] at hj
      omega
    · exact Or.inl (start ▸ h.2)
    · right
      rw [start,count,stride,a.literal_bounds.1]
      exact ⟨h.1,h.2.trans_le a.constants_le_before⟩

end RoutingISA.SignedTaskArena

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation DiagonalTallyMaterialize DiagonalTallyRAM

variable {w : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {a : SignedTaskArena.Layout} {banks : CellBanks.Layout}
    (alloc : ReportAllocation a.before a.after banks l cs q)

include alloc

/-- Reads of a report operand occupy a receive bank, an allocated supplement
word, or a post-task descriptor word. None intersects the fragment tables. -/
theorem ReportAllocation.signedOperand_region (addr : ℕ) (read : operandReads q.descriptors (cellOperands cs q) addr)
    (start : banks.bankStart=a.cube.cellBank) (count : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride)
    (zero : l.zeroAddr=a.cube.stop) :
    a.cube.cellBank ≤ addr ∧ (addr<a.fragments.start ∨ (a.fragments.limit≤addr ∧ addr<a.before.merged) ∨
      a.after.start≤addr) := by
  have cubeEnd := a.literal_bounds
  have zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr := by rw [start,count,stride,zero,cubeEnd.1]
  have zeroHi : l.zeroAddr<a.before.start := by rw [zero]; omega
  have loc := alloc.read_extent zeroLo zeroHi read
  have pp : a.after.start ≤ a.after.packed := by
    simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
  have base : a.fragments.limit=a.before.start := rfl
  have low : a.cube.stop < a.fragments.start := by
    change a.cube.stop < CubeConstants.arenaEnd a.cube.stop a.id
    simp only [CubeConstants.arenaEnd,CubeConstants.idBase]
    omega
  refine ⟨start ▸ loc.1,?_⟩
  rcases cell_reads_covered cs q addr read with ⟨seg,hs,lo,hi⟩|rfl
  · have disjoint := alloc.bank_or_pre seg hs
    rw [start,count,stride,cubeEnd.1] at disjoint
    rcases loc.2.1 with small|big <;> omega
  · omega

variable {m : Memory w} {pub : Arg → Word w} {description : ℕ}
    (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8) (s : Bank w)

/-- The true guessed owned-cell report supplies the exact descriptor inputs
and their count on its returning memory, for every possible proposed report. -/
theorem receivedOperands (r : Returns prepareCellReports pub mac s m)
    (start : banks.bankStart=a.cube.cellBank) (count : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride)
    (zeroAddr : l.zeroAddr=a.cube.stop) (zero : (m l.zeroAddr).val=0) (wpos : 0<w)
    (dim : l.parameters+l.gadgets ≤ 2^w) (width : l.countWidth ≤ w)
    (source : ∀ c∈cs, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w) :
    let rr := cellsOfTape cs ((reportReturnEquiv seed mac s).symm r)
    supplied r.val.2.2 (cellEnd rr q) q.descriptors (cellOperands rr q) ∧
      (r.val.2.2 ((pub 0).val+35)).val=(cellOperands rr q).length := by
  let E := reportReturnEquiv seed mac s
  intro rr
  have lo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr := by rw [start,count,stride,zeroAddr,a.literal_bounds.1]
  have hi : l.zeroAddr<a.before.start := zeroAddr ▸ (Nat.le_add_right a.cube.stop 1).trans_lt a.literal_bounds.2
  have got := reportReturnEquiv_supplied alloc seed mac s (E.symm r) lo hi zero wpos dim width source
  have post := (reportReturnEquiv_spec seed mac s (E.symm r)).2.2
  change supplied (E (E.symm r)).val.2.2 _ _ _ at got
  change readings (E (E.symm r)).val.2.2=_ at post
  rw [E.apply_symm_apply] at got post
  refine ⟨got,?_⟩
  change readings r.val.2.2 ((pub 0).val+35)=_
  rw [seed.framePointer,post,Function.update_self]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTagProgramRead
section
/-! # Pointwise reads of original private site programs on parallel and sorted tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Shortening PublicParallel Parallel DirectoryCircuit Diagonal.CellEntries
open scoped Classical

variable {D M np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Param Gadget : Type*}

/-- A local tagged table and the original private checker at this site
agree at each physically ordered input, with its independent original
choices fixed. Later retention adds forced words to the current bank. -/
def TagModel (N : Network D P bits) (rows : N.Edge ↪ Fin M) (ports : P ↪ Fin np) (v : N.Site)
    (p : Site.Lineage (Inherited.incoming N v)) (compatible : (Fin p.birth.work → Bool) → Prop)
    (tags : N.Tables (Entry Param Gadget)) (number : Gadget ↪ ℕ) : Prop :=
  ∀ z x, Nonempty (TagRead p.birth (p.retention.readInput (inputWords N rows ports v z x ∘ Fin.cast p.size))
    compatible (tags v z x) number)

/-- Reading the physically retained work yields the same tags and
occurrences as the birth program, including its forced staging suffixes. -/
theorem TagModel.current {N : Network D P bits} {rows : N.Edge ↪ Fin M} {ports : P ↪ Fin np} {v : N.Site}
    {p : Site.Lineage (Inherited.incoming N v)} {compatible : (Fin p.birth.work → Bool) → Prop}
    {tags : N.Tables (Entry Param Gadget)} {number : Gadget ↪ ℕ}
    (model : TagModel N rows ports v p compatible tags number) (loc : p.birth.Local) (z x) :
    Nonempty (TagRead p.program (inputWords N rows ports v z x ∘ Fin.cast p.size)
      (fun g => compatible (p.retention.original g)) (tags v z x) number) := by
  obtain ⟨h⟩ := model z x
  exact ⟨h.retained p.retention loc _⟩

/-- A child site's private input vector and its true tag agree on each
copy of a disjoint parallel input. The old row and port orders are reused. -/
theorem TagModel.parallel {copies : ℕ} (p : Fin copies → Pack D P bits (Entry Param Gadget))
    (rows : ∀ i, (p i).layout.Edge ↪ Fin M) (ports : P ↪ Fin np) (i : Fin copies) (v : (p i).layout.Site)
    (s : Site.Lineage (Inherited.incoming (p i).layout v)) (compatible : (Fin s.birth.work → Bool) → Prop)
    (number : Gadget ↪ ℕ) (h : TagModel (p i).layout (rows i) ports v s compatible (p i).table number) :
    let L := Packing.parallelPacks p
    TagModel L.layout (parallelName rows) (portRows copies ports) ⟨i,v⟩
      (s.castWidth (incoming_eq (fun j => (p j).layout) i v).symm) compatible L.table number := by
  intro L z x
  have atWord (k : Fin s.program.incoming) := parallel_inputWords (fun j => (p j).layout) rows ports i v z x
    (Fin.cast s.size k)
  exact (congrArg (fun word => Nonempty (TagRead s.birth (s.retention.readInput word) compatible
    (L.table ⟨i,v⟩ z x) number)) (funext atWord)).mpr (h _ _)

/-- Sorting the edge directory preserves the physical incoming words and
the original checker, with its full pointwise fiber. -/
theorem TagModel.dense (p : Pack D P bits (Entry Param Gadget)) (rows : p.layout.Edge ↪ Fin M)
    (ports : P ↪ Fin np) (v : p.layout.Site) (s : Site.Lineage (Inherited.incoming p.layout v))
    (compatible : (Fin s.birth.work → Bool) → Prop) (number : Gadget ↪ ℕ)
    (h : TagModel p.layout rows ports v s compatible p.table number) :
    let L := densePack p rows
    TagModel L.layout (CutCircuit.denseRows p.layout rows) ports v (s.castWidth (dense_incoming p.layout rows v).symm)
      compatible L.table number := by
  intro L z x
  have atWord (k : Fin s.program.incoming) := dense_inputWords p.layout rows ports v z x (Fin.cast s.size k)
  exact (congrArg (fun word => Nonempty (TagRead s.birth (s.retention.readInput word) compatible
    (L.table v z x) number)) (funext atWord)).mpr (h _ _)

end Packing.Inherited.Site.Lineage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTagReadRetained
section
/-! # Pointwise tagged birth reads through a true retained crossing site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals Diagonal.CellEntries MvPolynomial

open scoped Classical

variable {D m ne nf np : ℕ} [NeZero D] {K E : Type} [Field K] [Field E] {Param Gadget : Type}
    (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      eval₂Hom (Int.castRingHom E) y f = 0)
    {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (name : A → ℕ)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (v : p.layout.Site) (oldID : p.layout.Edge ↪ Fin ne)
    (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin nf) (ports : P ↪ Fin np)

local notation3 "net" => (output e p bin perm positive first q).layout
local notation3 "cuts" => Layer.orderedCuts p oldID ports v e bin perm name positive first q nextID

/-- The lineage physically retained by the interval allocator, with its
birth checker and the real stable order of clipped cable and port words. -/
noncomputable def orderedLayer (s : Lineage (Inherited.incoming p.layout v)) :
    Lineage (Inherited.incoming net (.inl v)) :=
  ⟨s.birth,s.program.retain (Inherited.incoming net (.inl v)) cuts,
    orderedRetention e p bin perm name positive first q v oldID nextID ports s.retention s.size,rfl⟩

set_option maxHeartbeats 1500000 in
/-- Retaining a site preserves the exact birth work and occurrence counts
on every locally supplied successor cable and port word. The reference-field
layout is used also when the newly inserted factors are specialized to a
different characteristic. -/
theorem TagModel.orderedLayer (s : Lineage (Inherited.incoming p.layout v))
    (compatible : (Fin s.birth.work → Bool) → Prop) (tags : p.layout.Tables (Entry Param Gadget))
    (pos : e.Entry → Gadget) (number : Gadget ↪ ℕ)
    (old : TagModel p.layout oldID ports v s compatible tags number) :
    TagModel net nextID ports (.inl v) (orderedLayer e p bin perm name positive first q v oldID nextID ports s)
      compatible (roundTags ⟨p.layout,tags⟩ bin perm (e.specialize y hy) pos positive first q).table number := by
  intro z x
  let v' : (net).Site := .inl v
  let wires := extendWires net v' z
  let exterior := extendPorts net v' x
  have hz : (fun u : Incident net v' => wires u.val) = z := by
    funext u j
    exact dite_eq_left u.property
  have hx : (fun u : Attached net v' => exterior u.val) = x := by
    funext u j
    exact dite_eq_left u.property
  let source := oldWireWords e p bin perm positive first q wires v
  let outside := oldPortWords p exterior v
  have inputs := layerRead_inputs e p bin perm positive first q v oldID nextID ports wires exterior
  have tag := old_tagged_read e p bin perm positive first q tags pos wires exterior v
  change (roundTags ⟨p.layout,tags⟩ bin perm (e.specialize y hy) pos positive first q).table v'
    (fun u => wires u.val) (fun u => exterior u.val) = tags v source outside at tag
  change inputWords net nextID ports v' (fun u => wires u.val) (fun u => exterior u.val) ∘
    layerRead e p bin perm positive first q v oldID nextID ports = inputWords p.layout oldID ports v source outside at inputs
  rw [hz,hx] at inputs
  have localTag := (congrArg₂ (fun (a : ∀ u : Incident net v', Fin ((net).width u.val) → Bool)
    (b : ∀ u : Attached net v', Fin (bits u.val) → Bool) =>
      (roundTags ⟨p.layout,tags⟩ bin perm (e.specialize y hy) pos positive first q).table v' a b) hz hx).symm.trans tag
  have full := congrArg (fun word => s.retention.readInput (word ∘ Fin.cast s.size)) inputs
  exact (congrArg₂ (fun w t => Nonempty (TagRead s.birth w compatible t number)) full localTag).mpr (old source outside)

end Packing.Inherited.Site.Lineage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTaggedProgramModels
section
/-! # Original work predicates along the actual embeddings of retained sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Programs

open Crossing Diagonal.CellEntries

/-- A birth work vector in common numerical coordinates, zero after
its physical end. This permits the same original predicate to follow
an old site through changes of its incident-word type. -/
def extendWork {n : ℕ} (bits : Fin n → Bool) (j : ℕ) : Bool := if h : j<n then bits ⟨j,h⟩ else false

/-- A retained site checks the predicate of its own original source.
Sites freshly inserted outside the injection have no original private
choice to compare. -/
def carryPred {A B : Type*} (host : A ↪ B) (p : A → (ℕ → Bool) → Prop) (v : B) (bits : ℕ → Bool) : Prop :=
  ∀ u, host u = v → p u bits

theorem carryPred_old {A B : Type*} (host : A ↪ B) (p : A → (ℕ → Bool) → Prop) (v : A) (bits : ℕ → Bool) :
    carryPred host p (host v) bits ↔ p v bits :=
  ⟨fun h => h v rfl,fun h _ eq => host.injective eq ▸ h⟩

theorem carryPred_new {A B : Type*} (host : A ↪ B) (p : A → (ℕ → Bool) → Prop) {v : B}
    (fresh : ∀ u, host u ≠ v) (bits : ℕ → Bool) : carryPred host p v bits := fun u hu => (fresh u hu).elim

/-- Composing two real site injections carries exactly the same
independent birth choices as the two stages in sequence. -/
theorem carryPred_trans {A B C : Type*} (f : A ↪ B) (g : B ↪ C) (p : A → (ℕ → Bool) → Prop) :
    carryPred g (carryPred f p) = carryPred (f.trans g) p := by
  funext c b
  apply propext
  exact ⟨fun h u e => h (f u) e u rfl,fun h v eq u e => h u ((congrArg g e).trans eq)⟩

variable {D M np : ℕ} {P : Type} [Fintype P] {width : P → ℕ} {Param Gadget : Type*}

/-- The program installed at every site models the full tagged fiber at
all local inputs. The supplied predicates fix precisely the original
bottom-grid private bits. -/
def TagModels (N : Network D P width) (rows : N.Edge ↪ Fin M) (ports : P ↪ Fin np)
    (progs : Site.Programs N) (tags : N.Tables (Entry Param Gadget)) (number : Gadget ↪ ℕ)
    (pred : N.Site → (ℕ → Bool) → Prop) : Prop :=
  ∀ v, Site.Lineage.TagModel N rows ports v (progs v) (fun g => pred v (extendWork g)) tags number

end Packing.Inherited.Site.Programs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalStageBirthTags
section
/-! # Pointwise tags of the actual newly installed private programs at a dense stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseReplay

open Cover Crossing Shortening Adaptive CombiningStep StaticRows Packing Packing.Inherited PackedHistoryCircuit.Normalized
open Packing.InheritedProfile Packing.BankSite
open scoped Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

variable {D m k d next exp : ℕ} [NeZero D] {P I K B E : Type} [Fintype P] [Fintype I] [Fintype B]
    [Field K] [Field E] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    {Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    (s : Stage m B next child) (input : ∀ j, Tracked Team Param Gadget exp (child j).pack.layout)
    (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : (Fin k × P) ↪ Fin np)
    (seedName : ((I → Deck (next+1)) × B) → ℕ)

local notation3 "G₀" => (s.result e q).pack.layout
local notation3 "tags₀" => (stageOutput s input e y hy pos q).tags
local notation3 (prettyPrint := false) "programs₀" => s.privatePrograms e q old siteID edgeID portID seedName (num ∘ pos)

/-- All three kinds of fresh sites have their true sparse observation fiber on the
same sorted stage and histogram as the specialized tagged history. -/
theorem stage_birth_tagModel (a : (I → Deck (next+1)) × B) (v : TemplateSite e) :
    Site.Lineage.TagModel G₀ edgeID portID (.inr ⟨a,v⟩) (programs₀ (.inr ⟨a,v⟩))
      (fun _ => True) tags₀ num := by
  rcases v with ⟨⟩ | t | ⟨i,v⟩
  · intro z x
    let aux := workAt e s.input s.label s.perm s.orient (0,false) q
    let site := originSite e s.input s.label s.perm s.orient (0,false) q a siteID edgeID portID
    apply guard_tag_read G₀ (.inr ⟨a,.inl ()⟩) aux edgeID portID site rfl rfl
      (profile_noLoop e s.input s.label s.perm s.orient (0,false) q a (.inl ()))
      (s.result e q).pack.table (originWork e s.input s.label s.perm s.orient (0,false) q a siteID edgeID portID)
      (origin_observe e s.input s.label s.perm s.orient (0,false) q a siteID edgeID portID) z x _ num
    exact guard_agrees _
  · intro z x
    let aux := workAt e s.input s.label s.perm s.orient (0,false) q
    let site := terminalSite e s.input s.label s.perm s.orient (0,false) q a siteID edgeID portID seedName t
    apply guard_tag_read G₀ (.inr ⟨a,.inr (.inl t)⟩) aux edgeID portID site rfl rfl
      (profile_noLoop e s.input s.label s.perm s.orient (0,false) q a (.inr t))
      (s.result e q).pack.table (terminalWork e s.input s.label s.perm s.orient (0,false) q a siteID edgeID portID seedName t)
      (fun ext bank => terminal_observe e s.input s.label s.perm s.orient (0,false) q a siteID edgeID portID ext bank seedName t)
      z x _ num
    exact guard_agrees _
  · intro z x
    let src : Pack D (Fin k × P) (fun p => bits p.2) (Entry Param Gadget) :=
      ⟨s.input.layout,(ordered s input).tags⟩
    exact PaidSite.tag_read e src s.input.table s.label s.perm s.orient (0,false) q pos num a i v edgeID portID z x

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalStageTagModels
section
/-! # Complete pointwise tagged models of a physically normalized crossing stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Diagonal.CellEntries

/-- Equal numerical sparse edge names give exactly the same physical input
and tagged work predicate, even when the capacity is presented differently. -/
theorem TagModel.numbered {D m n np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Param Gadget : Type*}
    (N : Network D P bits) (old : N.Edge ↪ Fin m) (new : N.Edge ↪ Fin n) (ports : P ↪ Fin np) (v : N.Site)
    (p : Lineage (Inherited.incoming N v)) (compatible : (Fin p.birth.work → Bool) → Prop)
    (t : N.Tables (Entry Param Gadget)) (number : Gadget ↪ ℕ) (cap : n=m) (rows : ∀ z, (new z).val=(old z).val)
    (model : TagModel N old ports v p compatible t number) : TagModel N new ports v p compatible t number := by
  subst n
  obtain rfl : new=old := DFunLike.ext _ _ fun z => Fin.ext (rows z)
  exact model

/-- Pointwise equivalent predicates select identical original private work. -/
theorem TagModel.congrPred {D m np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Param Gadget : Type*}
    {N : Network D P bits} {rows : N.Edge ↪ Fin m} {ports : P ↪ Fin np} {v : N.Site}
    {p : Lineage (Inherited.incoming N v)} {pred next : (Fin p.birth.work → Bool) → Prop}
    {tags : N.Tables (Entry Param Gadget)} {number : Gadget ↪ ℕ}
    (old : TagModel N rows ports v p pred tags number) (eq : ∀ g, pred g ↔ next g) :
    TagModel N rows ports v p next tags number :=
  (funext fun g => propext (eq g)) ▸ old

end Packing.Inherited.Site.Lineage

namespace Diagonal.CellEntries.DenseReplay

open Cover Crossing Shortening Adaptive PublicParallel Packing Packing.Inherited PackedHistoryCircuit.Normalized
open Diagonal.ExternalSew Site.Programs
open scoped Classical

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable {D m k d next exp : ℕ} [NeZero D] {P I K B E : Type} [Fintype P] [Fintype I] [Fintype B]
    [Field K] [Field E] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    {Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    (s : Stage m B next child) (input : ∀ j, Tracked Team Param Gadget exp (child j).pack.layout)
    (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np cap : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (seed : ((I → Deck (next+1)) × B) → ℕ) (rows : ∀ j, (child j).pack.layout.Edge ↪ Fin cap)
    (hcap : s.rowCount=k*cap) (hslot : ∀ z, (s.slot z).val = (parallelName rows z).val)
    (pred : ∀ j, (child j).pack.layout.Site → (ℕ → Bool) → Prop)
    (models : ∀ j, TagModels (child j).pack.layout (rows j) port (old j) (input j).tags num (pred j))

local notation3 "ports" => Parallel.portRows k port
local notation3 "tagged" => (fun j : Fin k => (⟨(child j).pack.layout,(input j).tags⟩ : Pack D P bits (Entry Param Gadget)))
local notation3 "before" => CutCircuit.denseRows (raw child).layout s.slot

omit [Field K] in
include hcap hslot models in
/-- The physically ordered input carries the old birth program at each
child vertex, with the same prescribed independent choices. -/
theorem ordered_tagModel (i : Fin k) (v : (child i).pack.layout.Site) :
    Site.Lineage.TagModel s.input.layout before ports ⟨i,v⟩ ((old i v).castWidth (s.input_incoming i v).symm)
      (fun g => pred i v (extendWork g)) (ordered s input).tags num := by
  let p := old i v
  let parallel := parallelPacks tagged
  let t := p.castWidth (Parallel.incoming_eq (fun j => (child j).pack.layout) i v).symm
  let test := fun (g : Fin p.birth.work → Bool) => pred i v (extendWork g)
  have h := Site.Lineage.TagModel.parallel tagged rows port i v p test num (models i v)
  have atRows := Site.Lineage.TagModel.numbered parallel.layout (parallelName rows) s.slot ports ⟨i,v⟩ t test parallel.table
    num hcap hslot h
  exact Site.Lineage.TagModel.dense parallel s.slot ports ⟨i,v⟩ t test num atRows

include hcap hslot models in
/-- The entire actual stage, before the second dense save, preserves the
pointwise signed observation fiber on the specialized tags. Only retained
old sites carry independent bottom-work predicates. -/
theorem stage_tagModels :
    TagModels (s.result e q).pack.layout edgeID ports
      (s.privatePrograms e q old siteID edgeID ports seed (num ∘ pos)) (stageOutput s input e y hy pos q).tags num
      (carryPred (normalizedStage e s q).site (fun v => pred v.1 v.2)) := by
  intro v
  rcases v with v | ⟨a,v⟩
  · let prior := (old v.1 v.2).castWidth (s.input_incoming v.1 v.2).symm
    have hm := ordered_tagModel s input num old port rows hcap hslot pred models v.1 v.2
    have src := Site.Lineage.TagModel.orderedLayer e y hy s.input s.label s.perm seed s.orient (0,false) q v before
      edgeID ports prior (fun g => pred v.1 v.2 (extendWork g)) (ordered s input).tags pos num hm
    exact Site.Lineage.TagModel.congrPred src (fun g =>
      (carryPred_old (normalizedStage e s q).site (fun u => pred u.1 u.2) v (extendWork g)).symm)
  · have src := stage_birth_tagModel s input e y hy pos num q old siteID edgeID ports seed a v
    exact Site.Lineage.TagModel.congrPred src (fun g => ⟨fun _ =>
      carryPred_new (normalizedStage e s q).site _ (fun _ eq => Sum.inl_ne_inr eq) (extendWork g),fun _ => True.intro⟩)

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Compact.P114
section


-- ORIGINAL MODULE OAI.Fused.W0054
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepOwned
section
/-! # The owned-group fiber on its actual common row words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment
open TeamContraction TeamRows Padding.Banks


variable {w R : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (decl : LengthDeclaration ar.n ar.header.d) (raw : Symbols ar.header.d → List Bool)
    (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
    (bank : Fin (R+1) → Bank w) (mem : Fin (R+1) → Memory w)

set_option quotPrecheck false in
local notation "Layout" => fun u : Fin (R+1) => ar.scanner (readings (pub u) 0) u.val decl.1.val ar.rowSelectorBits

/-- Actual owned-group histories starting after the cube constants have been installed. -/
abbrev OwnedRuns := ∀ u : Fin (R+1), Evaluator.Returns (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s)
  (pub u) (mac u) (bank u) (mem u)

/-- The joint scan, its physical bank outputs, and each team's original chronological trace. -/
def ownedHistory (z : OwnedRuns ar pub mac bank mem) : TeamRows.Returns (Fin (R+1)) ar w :=
  ⟨pub,mac,bank,mem,fun u => (z u).val.1,fun u => (z u).val.2.1,fun u => (z u).val.2.2,fun u => (z u).property⟩

/-- The two public parts of the encoding of an owned routed cube assignment. -/
abbrev Matching := {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners //
  (Routed.encode owners q).declaration=decl ∧ (Routed.encode owners q).shared=raw}

/-- True operand and arena conditions at the local scan entry, evaluated on
the specific complete assignment whose owned execution is being replayed. -/
def ownedFit (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) : Prop :=
  ∀ u : Fin (R+1), PhysicalSetup (l := Layout u)
    (bankData q.2 ar.header.packetBase ar.singleBank) (Fin.valEmbedding ∘ owners q.1) ar.powerBase ar.vertexBase
    ar.publicBase (ar.header.header+13) (ar.header.header+13+ar.header.entries) decl.2 (pub u) (mem u)

/-- On real physical input words, replay an assignment by its exact dispatcher tape.
The verified native computation constructs all the per-cell and vertex views. -/
theorem replay_owned (q : Matching ar owners decl raw) (ready : ownedFit ar owners decl pub mem q.val) :
    ∃ z : OwnedRuns ar pub mac bank mem, (ownedHistory ar pub mac bank mem z).observed ar decl raw = Routed.encode owners q.val := by
  have run (u : Fin (R+1)) := ownedGroups_physical_run (ready u) (mac u) (bank u)
  choose ev st m path tr _cost _image using run
  let z : OwnedRuns ar pub mac bank mem := fun u => ⟨(ev u,st u,m u),path u⟩
  refine ⟨z,Routed.Words.ext q.property.1.symm q.property.2.symm ?_⟩
  rw [Routed.encode_tapes owners Fin.valEmbedding Layout (fun _ => ar.header.packetBase)
    (fun _ => ar.singleBank) (fun _ => rfl) (fun _ => rfl)]
  funext u
  exact (tr u).2.1

/-- Every genuine owned-family return reads the private callback tapes of its
unique routed assignment. Conversely the installed physical operands run the
actual scanner once for every compatible assignment. -/
noncomputable def ownedEquiv
    (recover : ∀ z : OwnedRuns ar pub mac bank mem, ∃ q, ObservedOwned ar decl (owners q.1)
      (ownedHistory ar pub mac bank mem z) owners raw q)
    (ready : ∀ q : Matching ar owners decl raw, ownedFit ar owners decl pub mem q.val) :
    OwnedRuns ar pub mac bank mem ≃ Matching ar owners decl raw := by
  let F := ownedHistory ar pub mac bank mem
  let chosen (z : OwnedRuns ar pub mac bank mem) := (recover z).choose
  have encoded (z : OwnedRuns ar pub mac bank mem) : Routed.encode owners (chosen z) = (F z).observed ar decl raw :=
    (Routed.realizes_iff owners Fin.valEmbedding ((F z).layout ar Fin.valEmbedding decl)
      (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) (fun _ => rfl) (fun _ => rfl) _ _).mp
      (recover z).choose_spec.observed
  let assign (z : OwnedRuns ar pub mac bank mem) : Matching ar owners decl raw :=
    ⟨chosen z,congrArg Routed.Words.declaration (encoded z),congrArg Routed.Words.shared (encoded z)⟩
  refine Equiv.ofBijective assign ⟨?_,?_⟩
  · intro x y eq
    have e : chosen x = chosen y := congrArg Subtype.val eq
    have obs := (encoded x).symm.trans ((congrArg (Routed.encode owners) e).trans (encoded y))
    funext u
    have tape := congrArg (fun z => z.tapes u) obs
    obtain ⟨he,hr,hm⟩ := DiagonalResidueRAM.unique_returns ((TeamRows.ownedGroups ..).program_tag_native (owned_native ..))
      (x u).property (y u).property (tail := []) (tail' := []) (congrArg (· ++ []) tape)
    exact Subtype.ext (Prod.ext he (Prod.ext hr hm))
  · intro q
    obtain ⟨z,obs⟩ := replay_owned ar owners decl raw pub mac bank mem q (ready q)
    have eq := (encoded z).trans obs
    have inj : Function.Injective (Routed.encode (b := ar.b) (s := ar.s) owners) := by
      intro x y he
      exact (Routed.wordsEquiv owners ar.b ar.s).injective (Subtype.ext he)
    exact ⟨z,Subtype.ext (inj eq)⟩

/-- The native tape, routed row words, physical end banks, real word-level
completion and cost bounds of the assignment selected by the bijection. -/
theorem ownedEquiv_receipt
    (recover : ∀ z : OwnedRuns ar pub mac bank mem, ∃ q, ObservedOwned ar decl (owners q.1)
      (ownedHistory ar pub mac bank mem z) owners raw q)
    (ready : ∀ q : Matching ar owners decl raw, ownedFit ar owners decl pub mem q.val)
    (z : OwnedRuns ar pub mac bank mem) :
    let q := (ownedEquiv ar owners decl raw pub mac bank mem recover ready z).val
    ObservedOwned ar decl (owners q.1) (ownedHistory ar pub mac bank mem z) owners raw q :=
  (recover z).choose_spec

/-- The decoded assignment reproduces the original common rows and each team's
actual private callback tape, including the declared axis and all row totals. -/
theorem ownedEquiv_observed
    (recover : ∀ z : OwnedRuns ar pub mac bank mem, ∃ q, ObservedOwned ar decl (owners q.1)
      (ownedHistory ar pub mac bank mem z) owners raw q)
    (ready : ∀ q : Matching ar owners decl raw, ownedFit ar owners decl pub mem q.val)
    (z : OwnedRuns ar pub mac bank mem) :
    Routed.encode owners (ownedEquiv ar owners decl raw pub mac bank mem recover ready z).val =
      (ownedHistory ar pub mac bank mem z).observed ar decl raw := by
  let F := ownedHistory ar pub mac bank mem z
  change Routed.encode owners (recover z).choose=F.observed ar decl raw
  exact (Routed.realizes_iff owners Fin.valEmbedding (F.layout ar Fin.valEmbedding decl)
    (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) (fun _ => rfl) (fun _ => rfl) _ _).mp
      (recover z).choose_spec.observed

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepOwnedPhysical
section
/-! # Genuine all-team ownership at the output of transmission and the constant installer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment
open DiagonalTallyPacketEmit


variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : Routing.WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

variable (ar : CubeArena.Layout) (decl : LengthDeclaration ar.n ar.header.d)
    {Cell Data : Type*} [Fintype Data]
    (label : Cell → Label (ar.n+1) ar.header.d) (recv : Data → Cell) (dataWidth : Data → ℕ)
    (group : Fin ar.header.d → Fin (R+1)) (template : Frame)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)

local notation "owners" => greedyOwner R ar.b ar.s label recv dataWidth
set_option quotPrecheck false in
local notation "pub" => fun u : Fin (R+1) => (H u).pub
set_option quotPrecheck false in
local notation "mac" => fun u : Fin (R+1) => (H u).macros
local notation "pack" => CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
local notation "idBase" => CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s

/-- These premises consist of the true routed buffers, the installed constant operands,
and the decoded declaration and least-coordinate checks. The program itself constructs
every assignment's native history and recovers the original assignment on every return. -/
noncomputable def SharedWriters.physicalOwnedEquiv (writer : SharedWriters f g src)
    (scheduled : group = declaredTeam ar decl label recv dataWidth R)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (banks : g.banks=ar.pairBase) (spacing : g.stride=ar.pairStride)
    (room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0)) (table : ∀ u, f.table=ar.table (readings (H u).pub 0) count)
    (fp : ∀ u, g.frame=readings (H u).pub 0)
    (source : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
      (readings (H u).pub) (src u) decl.2)
    (fit : ∀ u, CubeConstants.Fits pack w (readings (H u).pub 0) idBase id)
    (fields : ∀ u, CubeConstants.Fields pack (readings (H u).pub 0) idBase (readings (H u).history.val.2.2))
    (installed : ∀ u, Evaluator.Returns (CubeConstants.install id) (H u).pub (H u).macros
      (H u).history.val.2.1 (H u).history.val.2.2)
    (copies : 1 ≤ ar.K) (labels : ar.header.d^(ar.n+1) ≤ 2^w)
    (packets : Physical.Owned.packetTrials ar.n ar.header.d ar.header.blocks*(ar.h*ar.s) < 2^w)
    (dyn : HeaderDecode.Layout) {p : Arg → Word w} {mc : TeamOpcode.Macros w 8}
    {reg : Bank w} {m : Memory w} {es u mu fs out final}
    (decode : Runs p mc HeaderDecode.program reg m es u mu)
    (minimum : Runs p mc CubeLengths.minimum u mu fs out final)
    (fits : HeaderDecode.Fits dyn w) (atFrame : HeaderDecode.AtFrame dyn (readings p) (readings m))
    (primary : readings p 0+63 < 2^w) (header : dyn.header+12 < 2^w) (totalsRoom : dyn.totals+dyn.a ≤ 2^w)
    (separate : dyn.dense+dyn.entries ≤ dyn.totals ∨ dyn.totals+dyn.a ≤ dyn.dense)
    (sumRoom : dyn.d*dyn.d*dyn.cap < 2^w) (radix : dyn.d = ar.header.d) (axes : dyn.a = ar.n+1)
    (bounds : CubeLengths.Fits w (readings p) (readings mu))
    (claimed : (CubeLengths.layout (readings p) (readings mu)).claimed=dyn.dense)
    (totals : (CubeLengths.layout (readings p) (readings mu)).totals=dyn.totals)
    (coords : (CubeLengths.layout (readings p) (readings mu)).coordinates=dyn.a)
    (chosen : (CubeLengths.layout (readings p) (readings mu)).chosen=decl.1.val)
    (stored : CubeLengths.StoredRows (readings mu) dyn.dense decl.2) :
    OwnedRuns ar pub mac (fun u => (installed u).val.2.1) (fun u => (installed u).val.2.2) ≃
      Matching ar owners decl (f.receivedRows g group) := by
  let regs u := (installed u).val.2.1
  let mem u := (installed u).val.2.2
  apply ownedEquiv ar owners decl (f.receivedRows g group) pub mac regs mem
  · intro z
    let F := ownedHistory ar pub mac regs mem z
    have handoff : OwnedHandoff f g src ar decl group template id count F :=
      ⟨fun _ => rfl,fun _ => rfl,banks,spacing,room,table,fp,source,fit,fields,
        fun u => ⟨_,(installed u).property⟩⟩
    obtain ⟨⟨q,obs,_⟩,_⟩ := writer.recover_owned_family ar decl label recv dataWidth group F
      scheduled symbols handoff copies labels packets dyn decode minimum fits atFrame primary header
      totalsRoom separate sumRoom radix axes bounds claimed totals coords chosen (claimed.symm ▸ stored)
    exact ⟨q,obs.allocation.symm ▸ obs⟩
  · intro q u
    have shape : Routed.trueDeclaration ar.b ar.s q.val.1=decl := q.property.1
    have equal := declaredTeam_eq (R := R) ar (Routed.trueDeclaration ar.b ar.s q.val.1) label recv dataWidth
      (Routed.physicalShared owners q.val)
    have assigned : group=owners q.val.1 := scheduled.trans
      ((congrArg (fun x => declaredTeam ar x label recv dataWidth R) shape).symm.trans equal)
    have emits := (Routed.encode_shared owners q.val).symm.trans q.property.2
    obtain ⟨words,views⟩ := writer.replayInputs_after_install ar decl group symbols u template id count
      banks spacing (room u) (table u) (fp u) (source u) (fit u) (fields u) (installed u).property
    exact ar.replaySetup owners Fin.valEmbedding q.val u (H u).pub (mem u) decl (f.receivedRows g group)
      shape emits (room u) (by simpa only [assigned,Function.comp_def,Fin.valEmbedding,Function.Embedding.coeFn_mk] using words)
      (by simpa only [assigned,Function.comp_def,Fin.valEmbedding,Function.Embedding.coeFn_mk] using views)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepInputCut
section
/-! # The ownership and report cuts inside the genuine signed cell-input builder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube DiagonalTallyCellReports


variable {n b h K symbols w : ℕ} (id : TableEntry n b h K symbols → ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) {s : Bank w} {m : Memory w}

/-- The constant installer takes no choices. Its fitted real return fixes the
owned scanner's initial state for all possible subsequent local continuations. -/
noncomputable def inputCut (c : Returns (CubeConstants.install id) pub mac s m) :
    Returns (signedInputs id (TeamRows.ownedGroups n b h K symbols)) pub mac s m ≃
      (Σ o : Returns (TeamRows.ownedGroups n b h K symbols) pub mac c.val.2.1 c.val.2.2,
        LocalTail pub mac o.val.2.1 o.val.2.2) := by
  let next (x : Returns (CubeConstants.install id) pub mac s m) :=
    Σ o : Returns (TeamRows.ownedGroups n b h K symbols) pub mac x.val.2.1 x.val.2.2,
      LocalTail pub mac o.val.2.1 o.val.2.2
  have empty : c.val.1.flatMap TeamRAM.Event.choices=[] := List.flatMap_eq_nil_iff.mpr fun e he =>
    (c.property.unsigned_events (CubeConstants.install_unsigned id).1 e he).1
  have once : next c ≃ (Σ x, next x) := Equiv.ofBijective (Sigma.mk c) ⟨
    fun _ _ eq => eq_of_heq (Sigma.mk.inj eq).2,
    fun ⟨x,y⟩ => by
      obtain rfl := return_eq_of_empty pub mac ((CubeConstants.install id).nativeOnly_of_unsigned
        (CubeConstants.install_unsigned id).1) c x empty
      exact ⟨y,rfl⟩⟩
  exact (inputVisitsEquiv id pub mac _ s m).symm.trans once.symm

variable {U : Type*} (pubs : U → Arg → Word w) (macs : U → TeamOpcode.Macros w 8)
    (regs : U → Bank w) (memory : U → Memory w)

/-- The joint cell-input builder is indexed by its true all-team owned-group
histories. The local tails start at each original resulting memory. -/
noncomputable def jointInputCut
    (c : ∀ u, Returns (CubeConstants.install id) (pubs u) (macs u) (regs u) (memory u)) :
    ((u : U) → Returns (signedInputs id (TeamRows.ownedGroups n b h K symbols)) (pubs u) (macs u) (regs u) (memory u)) ≃
      (Σ z : (u : U) → Returns (TeamRows.ownedGroups n b h K symbols) (pubs u) (macs u) (c u).val.2.1 (c u).val.2.2,
        (u : U) → LocalTail (pubs u) (macs u) (z u).val.2.1 (z u).val.2.2) :=
  (Equiv.piCongrRight fun u => inputCut id (pubs u) (macs u) (c u)).trans simultaneous

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepOwnedReports
section
/-! # Admitted owned cube assignments and physical report rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Physical.NativeAssignments DiagonalTallyCellReports
open BorderVNP.FiniteEvaluator

variable {w : ℕ}

/-- Owned cell headers and their physical report and task allocations on the
particular state returned by the ownership scan. -/
structure LocalReportData (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) where
  /-- Addresses and word widths of the report traversal. -/
  layout : ReportLayout
  /-- Actual cells, in the returned ownership order. -/
  cells : List (ReportCell layout)
  /-- Initial report descriptor and counter cursors. -/
  cursor : ReportCursor
  /-- Width of a delivered private site record. -/
  description : ℕ
  seed : ∀ d : Returns controls pub mac s m, PreparedReportInput pub d.val.2.2 cells cursor description
  /-- Fitted argument writers on each particular report assignment. -/
  argumentsFit : ∀ (d : Returns controls pub mac s m) (rows : ReportAssignments cells),
    let r := assignedReportReturnEquiv (seed d) mac d.val.2.1 rows
    ArgumentInput pub mac r.val.2.1 r.val.2.2

def restrictBase {A : Type*} {T : A → Type*} {P : A → Prop} (valid : ∀ a, T a → P a) :
    (Σ a, T a) ≃ Σ p : Subtype P, T p.val where
  toFun q := ⟨⟨q.1,valid q.1 q.2⟩,q.2⟩
  invFun p := ⟨p.1.val,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {R : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (decl : LengthDeclaration ar.n ar.header.d) (raw : Symbols ar.header.d → List Bool)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : Fin (R+1) → Bank w) (mem : Fin (R+1) → Memory w)
    (constants : ∀ u, Returns (CubeConstants.install id) (pub u) (mac u) (reg u) (mem u))

local notation "Q" => Matching ar owners decl raw
set_option quotPrecheck false in
local notation "End" => OwnedRuns ar pub mac (fun u => (constants u).val.2.1) (fun u => (constants u).val.2.2)

/-- For the observed public declaration and raw shared rows, the true signed
builders are indexed by a compatible routed cube assignment satisfying all
physical zero pins, followed by an independent assignment of the report digits
at each team's actual received cells. The ownership equivalence is supplied
by `SharedWriters.physicalOwnedEquiv` and the control relation by
`SharedWriters.controls_iff_pins`. -/
noncomputable def nativeOwnedReportEquiv (owned : End ≃ Q) (pins : Q → Prop)
    (controlsAt : Q → Fin (R+1) → OpenSuffix.Inputs)
    (controlPaths : ∀ a : Q, let z := owned.symm a
      OpenSuffix.ControlFamily (controlsAt a) pub mac (fun u => (z u).val.2.1) (fun u => (z u).val.2.2) (pins a))
    (data : ∀ a : Subtype pins, ∀ u, let z := owned.symm a.val u
      LocalReportData (pub u) (mac u) z.val.2.1 z.val.2.2) :
    ((u : Fin (R+1)) → Returns (signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s))
      (pub u) (mac u) (reg u) (mem u)) ≃
      Σ a : Subtype pins, (u : Fin (R+1)) → ReportAssignments (data a u).cells := by
  let tail (q : Q) := (u : Fin (R+1)) → LocalTail (pub u) (mac u) (owned.symm q u).val.2.1 (owned.symm q u).val.2.2
  have pin (q : Q) (x : tail q) : pins q := (controlPaths q).returns.mp ⟨fun u => (x u).1⟩
  let positive (q : Subtype pins) := ((controlPaths q.val).returns.mpr q.property).some
  let rows (q : Subtype pins) (u : Fin (R+1)) :=
    fittedReportTailEquiv (pub := pub u) (mac := mac u) (positive q u) ((data q u).seed (positive q u))
      ((data q u).argumentsFit (positive q u))
  exact (jointInputCut id pub mac reg mem constants).trans ((Equiv.sigmaCongrLeft' owned).trans
    ((restrictBase (T := tail) pin).trans (Equiv.sigmaCongrRight fun q => Equiv.piCongrRight (rows q))))

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepRows
section
/-! # Elimination of the extra shared-row index -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment DiagonalTallyCellReports

variable {R : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (decl : LengthDeclaration ar.n ar.header.d)

/-- All shared row words at the declared physical widths. -/
abbrev SharedWords := {raw : Symbols ar.header.d → List Bool //
  ∀ p, (raw p).length=SharedRows.reserved ar.header.blocks ar.K ar.h decl p}

/-- All routed assignments selecting the declared axis and attaining each claimed row subtotal. -/
abbrev Declared := {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners //
  (Routed.encode owners q).declaration=decl}

/-- The physical shared word of a declared assignment fits its transmitted row. -/
noncomputable def declaredWords (q : Declared ar owners decl) : SharedWords ar decl :=
  ⟨(Routed.encode owners q.val).shared,fun p => by
    have width := (Routed.encode_accepts owners q.val).common.lengths p
    rw [q.property] at width
    exact width⟩

/-- Every routed cube assignment determines its shared traffic exactly once. -/
noncomputable def sharedMatchingEquiv :
    (Σ raw : SharedWords ar decl, Matching ar owners decl raw.val) ≃ Declared ar owners decl where
  toFun x := ⟨x.2.val,x.2.property.1⟩
  invFun q := ⟨declaredWords ar owners decl q,⟨q.val,q.property,rfl⟩⟩
  left_inv := fun ⟨⟨raw,width⟩,⟨q,shape,shared⟩⟩ => by
    change (Routed.encode owners q).shared=raw at shared
    subst raw
    rfl
  right_inv _ := rfl

variable (pins : ∀ raw : SharedWords ar decl, Matching ar owners decl raw.val → Prop)

/-- Pinned assignments expressed without a second copy of their physical traffic. -/
abbrev PinnedDeclared := {q : Declared ar owners decl //
  let x := (sharedMatchingEquiv ar owners decl).symm q
  pins x.1 x.2}

/-- Drop the unique shared word while preserving the physical host guard. -/
noncomputable def pinnedMatchingEquiv :
    (Σ raw : SharedWords ar decl, Subtype (pins raw)) ≃ PinnedDeclared ar owners decl pins := by
  let C := sharedMatchingEquiv ar owners decl
  let joined : (Σ raw, Subtype (pins raw)) ≃ {x : Σ raw : SharedWords ar decl, Matching ar owners decl raw.val // pins x.1 x.2} :=
    { toFun x := ⟨⟨x.1,x.2.val⟩,x.2.property⟩
      invFun x := ⟨x.val.1,⟨x.val.2,x.property⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact joined.trans (Equiv.subtypeEquivOfSubtype' C)

/-- At fixed parsed claims the physically free reports at all teams are indexed
only by the compatible pinned cube assignment and the true received cell rows. -/
noncomputable def jointRowReportsEquiv
    (layout : ∀ (raw : SharedWords ar decl), Subtype (pins raw) → Fin (R+1) → ReportLayout)
    (cells : ∀ (raw : SharedWords ar decl) (q : Subtype (pins raw)) (u : Fin (R+1)), List (ReportCell (layout raw q u))) :
    (Σ raw : SharedWords ar decl, Σ q : Subtype (pins raw), (u : Fin (R+1)) → ReportAssignments (cells raw q u)) ≃
      Σ q : PinnedDeclared ar owners decl pins, let x := (pinnedMatchingEquiv ar owners decl pins).symm q
        (u : Fin (R+1)) → ReportAssignments (cells x.1 x.2 u) :=
  (Equiv.sigmaAssoc _).symm.trans (Equiv.sigmaCongrLeft' (pinnedMatchingEquiv ar owners decl pins))

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepBroadcast
section
/-! # The unique raw public declaration of every passing routed assignment

All bits of the grouping coordinate and the direction-by-direction row lengths
come from the broadcast. The native range check excludes unused codes. At an
in-range code, the selector and row checks determine every decoded integer, hence
the raw broadcast itself. Reports and zero-padding pins remain dependent on the
actual routed assignment throughout this reindexing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment


variable {R : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))

/-- The exact field width used by the secondary geometry header. -/
abbrev RawBroadcast := Broadcast ar.n ar.header.d (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s)

/-- Raw bit strings surviving the native axis and row-field range comparisons. -/
abbrev CheckedBroadcast := {raw : RawBroadcast ar // LocalRow.declarationInRange raw}

/-- The actual machine's grouped axis and integer row array after binary decoding. -/
def decodedBroadcast (raw : RawBroadcast ar) : LengthDeclaration ar.n ar.header.d :=
  (Fin.ofNat (ar.n+1) (readCode _ raw.1),fun p j => readCode _ (raw.2 p j))

/-- Public words selected by the physical packet summands of a routed assignment. -/
noncomputable def routeBroadcast (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) :
    CheckedBroadcast ar :=
  ⟨broadcast ar.b ar.s q.1,(LocalRow.broadcast_passes_minimum ar.b ar.s q.1).1⟩

/-- The advertised values recovered by the actual decoder are exactly the selector's
chosen axis and all of its measured subtotals. -/
theorem decoded_routeBroadcast (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) :
    decodedBroadcast ar (routeBroadcast ar owners q).val = (Routed.encode owners q).declaration := by
  apply Prod.ext
  · apply Fin.ext
    simp only [decodedBroadcast,routeBroadcast,broadcast,read_write,Fin.ofNat,Fin.val_mk,
      Nat.mod_eq_of_lt (chosen ar.b ar.s q.1).isLt]
    rfl
  · funext p j
    simp only [decodedBroadcast,routeBroadcast,broadcast,read_write]
    rfl

/-- At any surviving raw bit string, actual declaration agreement forces
word-for-word equality with the routed assignment's encoding. -/
theorem declared_iff_routeBroadcast (x : CheckedBroadcast ar)
    (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) :
    (Routed.encode owners q).declaration = decodedBroadcast ar x.val ↔ x = routeBroadcast ar owners q := by
  constructor
  · intro same
    apply Subtype.ext
    apply (passesBroadcast_iff ar.b ar.s q.1 x.val).mp
    refine ⟨(decodedBroadcast ar x.val).1,?_,(passesLengths_iff ..).mpr same.symm⟩
    exact (Nat.mod_eq_of_lt x.property.1).symm
  · rintro rfl
    exact (decoded_routeBroadcast ar owners q).symm

/-- Summing over the in-range public declaration and every compatible physical
assignment visits each actual route exactly once. -/
noncomputable def declaredBroadcastEquiv :
    (Σ x : CheckedBroadcast ar, Declared ar owners (decodedBroadcast ar x.val)) ≃
      NativeAssignments.Routed (b := ar.b) (s := ar.s) owners where
  toFun x := x.2.val
  invFun q := ⟨routeBroadcast ar owners q,⟨q,(decoded_routeBroadcast ar owners q).symm⟩⟩
  left_inv := by
    rintro ⟨x,⟨q,same⟩⟩
    obtain rfl := (declared_iff_routeBroadcast ar owners x q).mp same
    rfl
  right_inv _ := rfl

variable (pins : ∀ (x : CheckedBroadcast ar) (raw : SharedWords ar (decodedBroadcast ar x.val)),
  Matching ar owners (decodedBroadcast ar x.val) raw.val → Prop)

/-- The host pins on the true routed assignment, evaluated with its unique
public declaration and its unique physical shared row. -/
abbrev BroadcastPinnedRoute := {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners //
  let x := (declaredBroadcastEquiv ar owners).symm q
  let y := (sharedMatchingEquiv ar owners (decodedBroadcast ar x.1.val)).symm x.2
  pins x.1 y.1 y.2}

/-- Eliminate the raw declaration without dropping any of the real host pin checks. -/
noncomputable def pinnedBroadcastEquiv :
    (Σ x : CheckedBroadcast ar, PinnedDeclared ar owners (decodedBroadcast ar x.val) (pins x)) ≃
      BroadcastPinnedRoute ar owners pins := by
  let joined : (Σ x : CheckedBroadcast ar, PinnedDeclared ar owners (decodedBroadcast ar x.val) (pins x)) ≃
      {z : Σ x : CheckedBroadcast ar, Declared ar owners (decodedBroadcast ar x.val) //
        let y := (sharedMatchingEquiv ar owners (decodedBroadcast ar z.1.val)).symm z.2
        pins z.1 y.1 y.2} :=
    { toFun x := ⟨⟨x.1,x.2.val⟩,x.2.property⟩
      invFun z := ⟨z.val.1,⟨z.val.2,z.property⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact joined.trans (Equiv.subtypeEquivOfSubtype' (declaredBroadcastEquiv ar owners))

/-- Reindex the actual team-local report fibers while eliminating the broadcast
axis. The inverse uses the very same declaration and pinned route for the reports. -/
noncomputable def pinnedBroadcastReportsEquiv
    (Report : ∀ x : CheckedBroadcast ar, PinnedDeclared ar owners (decodedBroadcast ar x.val) (pins x) → Type*) :
    (Σ x : CheckedBroadcast ar, Σ q : PinnedDeclared ar owners (decodedBroadcast ar x.val) (pins x), Report x q) ≃
      Σ q : BroadcastPinnedRoute ar owners pins, let z := (pinnedBroadcastEquiv ar owners pins).symm q
        Report z.1 z.2 :=
  (Equiv.sigmaAssoc _).symm.trans (Equiv.sigmaCongrLeft' (pinnedBroadcastEquiv ar owners pins))

/-- Erase precisely the out-of-range raw header fibers when every actual return
of the native stage has passed its range check. -/
def returningBroadcastEquiv (Ret : RawBroadcast ar → Type*) (range : ∀ x, Ret x → LocalRow.declarationInRange x) :
    (Σ x : RawBroadcast ar, Ret x) ≃ (Σ x : CheckedBroadcast ar, Ret x.val) where
  toFun z := ⟨⟨z.1,range z.1 z.2⟩,z.2⟩
  invFun z := ⟨z.1.val,z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepEnd
section
/-! # Joint signed preparations at a fixed public profile and substituted column -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Physical.NativeAssignments DiagonalTallyCellReports
open BorderVNP.FiniteEvaluator

variable {R w : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (decl : LengthDeclaration ar.n ar.header.d) (raw : Symbols ar.header.d → List Bool)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : Fin (R+1) → Bank w) (mem : Fin (R+1) → Memory w)

/-- Data of the three physically validated local stages after a fixed delivery.
The owned cube path bijection is `SharedWriters.physicalOwnedEquiv`, the padding
guards are `SharedWriters.controls_iff_pins`, and `LocalReportData` gives the
actual directory operands for the native report and typed sparse writers. -/
structure DeliveredBuilder where
  /-- Real returning instructions installing the cube lookup tables. -/
  constants : ∀ u, Returns (CubeConstants.install id) (pub u) (mac u) (reg u) (mem u)
  /-- The physical ownership fiber on the installed states. -/
  owned : OwnedRuns ar pub mac (fun u => (constants u).val.2.1) (fun u => (constants u).val.2.2) ≃
    Matching ar owners decl raw
  /-- Each decoded assignment spells its true private choices and received rows. -/
  observes : ∀ z, Cube.Scatter.Assignment.Routed.encode owners (owned z).val =
    (ownedHistory ar pub mac (fun u => (constants u).val.2.1) (fun u => (constants u).val.2.2) z).observed ar decl raw
  /-- Both ends of each unused physical host slot pass the zero tests. -/
  pins : Matching ar owners decl raw → Prop
  /-- Actual host, bundle and control directories for the received cube assignment. -/
  controlsAt : Matching ar owners decl raw → Fin (R+1) → OpenSuffix.Inputs
  paths : ∀ a : Matching ar owners decl raw, let z := owned.symm a
    OpenSuffix.ControlFamily (controlsAt a) pub mac (fun u => (z u).val.2.1) (fun u => (z u).val.2.2) (pins a)
  /-- Physical report and typed operands on the native owned scan output. -/
  localRows : ∀ a : Subtype pins, ∀ u, let z := owned.symm a.val u
    LocalReportData (pub u) (mac u) z.val.2.1 z.val.2.2

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge) (L : WireLayout (R+1) r link)
variable (tab : TableLayout) (row : ℕ → TableRow) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
variable (guess : Fin (R+1) → ℕ → Bool) (g : SharedRows.Layout) (ar : CubeArena.Layout)
variable (decl : LengthDeclaration ar.n ar.header.d) (fixed : Block (R+1)) (header : List Bool) (len : header.length=L.header)
variable (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
variable (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))

local notation "Domain" => HeaderExterior L header
local notation "Input" => signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s)
local notation "Prepared" => prepareExpansion epochPlacement (scheduleGroups ar.n (selectorWidth ar.n ar.K ar.h)) Input

/-- Every family of genuine pre-call preparations, including its actual exterior,
is indexed at the fixed public header by one pinned routed assignment and the
independently sampled physical report digits at its true receiving cells. -/
noncomputable def nativePreparedReportEquiv {pin : Fin d → Bool} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {dst ib hb sb : Fin (R+1) → ℕ} {src : HeaderExterior L header → Fin (R+1) → ℕ → ℕ}
    {group : Fin ar.header.d → Fin (R+1)} {anchor : Fin (R+1)}
    (pub : Domain → Fin (R+1) → Arg → Word w) (mac : Domain → Fin (R+1) → TeamOpcode.Macros w 8)
    (bank : Domain → Fin (R+1) → Bank w) (mem : Domain → Fin (R+1) → Memory w)
    (schedule : ∀ x u, Returns (SignedPrep.schedule ar.n ar.K ar.h) (pub x u) (mac x u) (bank x u) (mem x u))
    (empty : ∀ x u, (schedule x u).val.1.flatMap TeamRAM.Event.choices=[])
    (initialized : ∀ x : Domain, SharedRoutePrepared G pin x.val L D pp lp owner origin stride tab row (pub x)
      (fun u => (schedule x u).val.2.2) dst ib hb sb guess)
    (copies : ∀ x : Domain, ReturnedHeaders G pin x.val L w)
    (emitted : ∀ x u, g.Emitted (src x u) (readings (schedule x u).val.2.2)) (fitted : ∀ x u, g.Fits w (src x u))
    (records : tab.records=g.records) (count : tab.count=g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length=g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : ∀ x, SymbolFrame g (src x anchor) ar.header.blocks ar.K ar.h decl group) :
    let E := exteriorNativeRoutesEquiv G L tab row D pp lp guess g decl fixed header len pub mac
      (fun x u => (schedule x u).val.2.1) (fun x u => (schedule x u).val.2.2) initialized copies
      emitted fitted records count dataCount room frame
    ∀ (B : ∀ raw : SharedWords ar decl, let z := E.symm raw
      DeliveredBuilder ar owners decl raw.val id (pub z.1) (mac z.1) (fun u => (z.2 u).val.2.1) (fun u => (z.2 u).val.2.2)),
    let pins := fun raw => (B raw).pins
    (Σ x : Domain, (u : Fin (R+1)) → Returns Prepared (pub x u) (mac x u) (bank x u) (mem x u)) ≃
      Σ q : PinnedDeclared ar owners decl pins, let x := (pinnedMatchingEquiv ar owners decl pins).symm q
        (u : Fin (R+1)) → ReportAssignments ((B x.1).localRows x.2 u).cells := by
  intro E B pins
  let source := exteriorPreparedEquiv G L tab row D pp lp guess g decl fixed header len id pub mac bank mem schedule
    empty initialized copies emitted fitted records count dataCount room frame
  let cut (raw : SharedWords ar decl) := nativeOwnedReportEquiv ar owners decl raw.val id _ _ _ _
    (B raw).constants (B raw).owned (B raw).pins (B raw).controlsAt (B raw).paths (B raw).localRows
  exact source.trans ((Equiv.sigmaCongrRight cut).trans (jointRowReportsEquiv ar owners decl pins
    (fun raw q u => ((B raw).localRows q u).layout) (fun raw q u => ((B raw).localRows q u).cells)))

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepBuilder
section
/-! # Constructing the signed local builder from the true routed writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment
open DiagonalTallyPacketEmit DiagonalTallyCellReports BorderVNP.FiniteEvaluator


variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : Routing.WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

variable (ar : CubeArena.Layout) (decl : LengthDeclaration ar.n ar.header.d)
    {Cell Data : Type*} [Fintype Data]
    (label : Cell → Label (ar.n+1) ar.header.d) (recv : Data → Cell) (dataWidth : Data → ℕ)
    (group : Fin ar.header.d → Fin (R+1)) (template : Frame)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)

local notation "owners" => greedyOwner R ar.b ar.s label recv dataWidth
set_option quotPrecheck false in
local notation "pub" => fun u : Fin (R+1) => (H u).pub
set_option quotPrecheck false in
local notation "mac" => fun u : Fin (R+1) => (H u).macros
local notation "pack" => CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
local notation "idBase" => CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s

variable (writer : SharedWriters f g src)
    (scheduled : group = declaredTeam ar decl label recv dataWidth R)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (banks : g.banks=ar.pairBase) (spacing : g.stride=ar.pairStride)
    (room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0)) (table : ∀ u, f.table=ar.table (readings (H u).pub 0) count)
    (fp : ∀ u, g.frame=readings (H u).pub 0)
    (source : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
      (readings (H u).pub) (src u) decl.2)
    (installed : ∀ u, Evaluator.Returns (CubeConstants.install id) (H u).pub (H u).macros
      (H u).history.val.2.1 (H u).history.val.2.2)
    (copies : 1 ≤ ar.K) (labels : ar.header.d^(ar.n+1) ≤ 2^w)
    (packets : Physical.Owned.packetTrials ar.n ar.header.d ar.header.blocks*(ar.h*ar.s) < 2^w)
    (dyn : HeaderDecode.Layout) {p : Arg → Word w} {mc : TeamOpcode.Macros w 8}
    {reg : Bank w} {m : Memory w} {es u mu fs out final}
    (decode : Runs p mc HeaderDecode.program reg m es u mu)
    (minimum : Runs p mc CubeLengths.minimum u mu fs out final)
    (fits : HeaderDecode.Fits dyn w) (atFrame : HeaderDecode.AtFrame dyn (readings p) (readings m))
    (primary : readings p 0+63 < 2^w) (header : dyn.header+12 < 2^w) (totalsRoom : dyn.totals+dyn.a ≤ 2^w)
    (separate : dyn.dense+dyn.entries ≤ dyn.totals ∨ dyn.totals+dyn.a ≤ dyn.dense)
    (sumRoom : dyn.d*dyn.d*dyn.cap < 2^w) (radix : dyn.d = ar.header.d) (axes : dyn.a = ar.n+1)
    (bounds : CubeLengths.Fits w (readings p) (readings mu))
    (claimed : (CubeLengths.layout (readings p) (readings mu)).claimed=dyn.dense)
    (totals : (CubeLengths.layout (readings p) (readings mu)).totals=dyn.totals)
    (coords : (CubeLengths.layout (readings p) (readings mu)).coordinates=dyn.a)
    (chosen : (CubeLengths.layout (readings p) (readings mu)).chosen=decl.1.val)
    (stored : CubeLengths.StoredRows (readings mu) dyn.dense decl.2)
local notation "Raw" => f.receivedRows g group
set_option quotPrecheck false in
local notation "startRegs" => fun v : Fin (R+1) => (H v).history.val.2.1
set_option quotPrecheck false in
local notation "memory" => fun v : Fin (R+1) => (H v).history.val.2.2
set_option quotPrecheck false in
local notation:max "ownedWith" fit:arg fields:arg => writer.physicalOwnedEquiv ar decl label recv dataWidth group template id count scheduled
  symbols banks spacing room table fp source fit fields installed copies labels packets dyn decode minimum fits
  atFrame primary header totalsRoom separate sumRoom radix axes bounds claimed totals coords chosen stored

/-- Package the native ownership bijection with the true control and report operands.
The complete owned run, its recovered physical bank views, and its original tape
are produced by the word-level scheduler and scanner. -/
noncomputable def SharedWriters.deliveredBuilder
    (fit : ∀ u, CubeConstants.Fits pack w (readings (H u).pub 0) idBase id)
    (fields : ∀ u, CubeConstants.Fields pack (readings (H u).pub 0) idBase (readings (H u).history.val.2.2))
    (pinsOk : Matching ar owners decl Raw → Prop)
    (program : Matching ar owners decl Raw → Fin (R+1) → OpenSuffix.Inputs)
    (tested : ∀ a, let z := (ownedWith fit fields).symm a
      OpenSuffix.ControlFamily (program a) pub mac (fun v => (z v).val.2.1) (fun v => (z v).val.2.2) (pinsOk a))
    (data : ∀ a : Subtype pinsOk, ∀ v, let z := (ownedWith fit fields).symm a.val v
      LocalReportData ((H v).pub) ((H v).macros) z.val.2.1 z.val.2.2) :
    DeliveredBuilder ar owners decl Raw id pub mac startRegs memory := by
  refine ⟨installed,ownedWith fit fields,?_,pinsOk,program,tested,data⟩
  intro z
  unfold SharedWriters.physicalOwnedEquiv
  apply ownedEquiv_observed

/-- On this actual writer the assignment selected by the builder carries the
full original scanner receipts, including its physical cube and singleton banks. -/
theorem SharedWriters.deliveredReceipt
    (fit : ∀ u, CubeConstants.Fits pack w (readings (H u).pub 0) idBase id)
    (fields : ∀ u, CubeConstants.Fields pack (readings (H u).pub 0) idBase (readings (H u).history.val.2.2))
    (z : OwnedRuns ar pub mac
    (fun v => (installed v).val.2.1) (fun v => (installed v).val.2.2)) :
    let q := ((ownedWith fit fields) z).val
    let F := ownedHistory ar pub mac (fun v => (installed v).val.2.1) (fun v => (installed v).val.2.2) z
    ObservedOwned ar decl group F owners Raw q := by
  intro q F
  have obs : ObservedOwned ar decl (owners q.1) F owners Raw q := by
    dsimp only [q]
    unfold SharedWriters.physicalOwnedEquiv
    apply ownedEquiv_receipt
  have shape : Routed.trueDeclaration ar.b ar.s q.1=decl := ((ownedWith fit fields) z).property.1
  have equal := declaredTeam_eq (R := R) ar (Routed.trueDeclaration ar.b ar.s q.1) label recv dataWidth
    (Routed.physicalShared owners q)
  have assignment : group=owners q.1 :=
    scheduled.trans ((congrArg (fun x => declaredTeam ar x label recv dataWidth R) shape).symm.trans equal)
  exact assignment.symm ▸ obs

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepFrame
section
/-! # The physical schedule and its admissible signed builders at one broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (L : WireLayout (R+1) r link) (ar : CubeArena.Layout) (decl : LengthDeclaration ar.n ar.header.d)
    (fixed : Block (R+1)) (header : List Bool) (pin : Fin d → Bool)
    (pub : HeaderExterior L header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior L header → Fin (R+1) → Bank w) (mem : HeaderExterior L header → Fin (R+1) → Memory w)

local notation "Domain" => HeaderExterior L header

/-- The actual profile and decoded public scheduling directory on exteriors sharing
one fixed bit header, before any owned-cell choices. -/
structure PreparationFrame where
  length : header.length=L.header
  /-- Memory layout of the native routing table. -/
  tab : TableLayout
  /-- Route record written at each table index. -/
  row : ℕ → TableRow
  /-- Directory of the original private and live deliveries. -/
  dataDir : Packing.Directory.Layout
  /-- Receiving cell and bit offset for each original private entry. -/
  privatePlacement : ℕ → ℕ × ℕ
  /-- Receiving cell and bit offset for each live input slice. -/
  livePlacement : ℕ → ℕ × ℕ
  /-- Team to which the public schedule assigns a cell. -/
  cellOwner : ℕ → Fin (R+1)
  /-- Starting address of the receiving cell banks. -/
  origin : ℕ
  /-- Distance between consecutive receiving cell banks. -/
  stride : ℕ
  /-- Destination address of the copied common broadcast on each team. -/
  destination : Fin (R+1) → ℕ
  /-- Starting address of the substituted column on each team. -/
  inputBase : Fin (R+1) → ℕ
  /-- Starting address of the live column on each team. -/
  columnBase : Fin (R+1) → ℕ
  /-- Starting address of the reference column in each team’s gathered advice. -/
  referenceBase : Fin (R+1) → ℕ
  /-- Substitution bits installed at each team’s selected pin. -/
  guess : Fin (R+1) → ℕ → Bool
  /-- Layout of the shared rows written from the native source memories. -/
  rows : SharedRows.Layout
  /-- The shared-row writer reads each team’s memory on this same exterior. -/
  source : Domain → Fin (R+1) → ℕ → ℕ
  /-- Team assigned to each group in the public declaration. -/
  group : Fin ar.header.d → Fin (R+1)
  /-- Team whose source memory certifies the declaration and the group owners. -/
  anchor : Fin (R+1)
  /-- Native scheduling return on every exterior with this header and every team. -/
  schedule : ∀ x u, Returns (SignedPrep.schedule ar.n ar.K ar.h) (pub x u) (mac x u) (reg x u) (mem x u)
  empty : ∀ x u, (schedule x u).val.1.flatMap TeamRAM.Event.choices=[]
  initialized : ∀ x : Domain, SharedRoutePrepared G pin x.val L dataDir privatePlacement livePlacement cellOwner
    origin stride tab row (pub x) (fun u => (schedule x u).val.2.2) destination inputBase columnBase referenceBase guess
  /-- Native common-header copy and its returned memory on each exterior. -/
  copies : ∀ x : Domain, ReturnedHeaders G pin x.val L w
  emitted : ∀ x u, rows.Emitted (source x u) (readings (schedule x u).val.2.2)
  fitted : ∀ x u, rows.Fits w (source x u)
  records : tab.records=rows.records
  count : tab.count=rows.dataCount+rows.groups.choose 2
  dataCount : (dataDir.directory privatePlacement livePlacement).length=rows.dataCount
  room : rows.banks+rows.stride*rows.groups^2≤2^w
  frame : ∀ x, SymbolFrame rows (source x anchor) ar.header.blocks ar.K ar.h decl group

variable {G L ar decl header pin pub mac reg mem}
    (F : PreparationFrame G L ar decl header pin pub mac reg mem)

/-- The returned native exterior and each team's physical route state for these row words. -/
noncomputable def PreparationFrame.replay (raw : SharedWords ar decl) :=
  (exteriorNativeRoutesEquiv G L F.tab F.row F.dataDir F.privatePlacement F.livePlacement F.guess F.rows decl fixed
    header F.length pub mac (fun x u => (F.schedule x u).val.2.1) (fun x u => (F.schedule x u).val.2.2)
    F.initialized F.copies F.emitted F.fitted F.records F.count F.dataCount F.room F.frame).symm raw

variable (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))

/-- Concrete word-level builder operands at every replayed shared-row array. -/
abbrev PreparationFrame.Builders :=
  ∀ raw : SharedWords ar decl, let z := F.replay fixed raw
    DeliveredBuilder ar owners decl raw.val id (pub z.1) (mac z.1) (fun u => (z.2 u).val.2.1) (fun u => (z.2 u).val.2.2)

local notation "Input" => signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s)
local notation "Prepared" => prepareExpansion epochPlacement (scheduleGroups ar.n (selectorWidth ar.n ar.K ar.h)) Input

/-- The joint pre-call paths on the physical states of this schedule, with the
shared words eliminated and the complete local report assignments retained. -/
noncomputable def PreparationFrame.returnEquiv (B : F.Builders fixed id owners) :
    let pins := fun raw => (B raw).pins
    (Σ x : Domain, (u : Fin (R+1)) → Returns Prepared (pub x u) (mac x u) (reg x u) (mem x u)) ≃
      Σ q : PinnedDeclared ar owners decl pins, let x := (pinnedMatchingEquiv ar owners decl pins).symm q
        (u : Fin (R+1)) → ReportAssignments ((B x.1).localRows x.2 u).cells :=
  nativePreparedReportEquiv G L F.tab F.row F.dataDir F.privatePlacement F.livePlacement F.guess F.rows ar decl fixed
    header F.length id owners pub mac reg mem F.schedule F.empty F.initialized F.copies F.emitted F.fitted
    F.records F.count F.dataCount F.room F.frame B

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepSourceRows
section
/-! # Report rows on a fixed routed source assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open DiagonalTallyCellReports BorderVNP.Cube Physical Physical.NativeAssignments

/-- The physical layout and all immutable fields of the ordered received cells
match the source cells. Sampled gadget digits and marked use flags are erased. -/
structure SameReportCells {l k : ReportLayout} (cs : List (ReportCell l)) (ds : List (ReportCell k)) : Prop where
  /-- Absolute operands and digit dimensions agree for this team. -/
  layout : l=k
  /-- Clearing the guess fields leaves the same original ordered cell list. -/
  rows : (layout ▸ eraseReportBits cs)=eraseReportBits ds

/-- Reindex physically sampled reports on identical immutable inputs. -/
def SameReportCells.equiv {l k : ReportLayout} {cs : List (ReportCell l)} {ds : List (ReportCell k)}
    (same : SameReportCells cs ds) : ReportAssignments cs ≃ ReportAssignments ds := by
  obtain ⟨eq,rows⟩ := same
  subst k
  change eraseReportBits cs=eraseReportBits ds at rows
  exact Equiv.subtypeEquivRight fun _ => by rw [rows]

/-- No chronological count or marked-use bit changes in the reindexing. -/
theorem SameReportCells.equiv_bits {l k : ReportLayout} {cs : List (ReportCell l)} {ds : List (ReportCell k)}
    (same : SameReportCells cs ds) (a : ReportAssignments cs) :
    reportBits ((same.equiv a).val)=reportBits a.val := by
  cases same with
  | mk eq _ => subst k; rfl

variable {R : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))

/-- The physical zero pins and report cells belonging to one source path, fixed
before any subtotal claim or observed native history is chosen. -/
structure SourceReports where
  /-- Zero pins at the unfilled host ports of the selected cube. -/
  pins : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners → Prop
  /-- The reporting team's field widths and its physical input addresses. -/
  layout : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners → Fin (R+1) → ReportLayout
  /-- The received cells in the source's ordinal order. -/
  cells : ∀ q u, List (ReportCell (layout q u))

variable {ar owners} (S : SourceReports ar owners)

/-- All independently sampled reports at the physical source assignment. -/
abbrev SourceReports.actual (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) :=
  (u : Fin (R+1)) → ReportAssignments (S.cells q u)

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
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

set_option quotPrecheck false in
local notation "guard" => fun raw => (B raw).pins

/-- Identify the physical host checks and actual immutable per-team reporting rows
with the same source path even when the claimed subtotal fields vary. -/
structure PreparationFrame.SourceAgreement : Prop where
  /-- The true native free-port guard agrees with the source zero pins. -/
  pins : ∀ raw : SharedWords ar decl, ∀ q : Matching ar owners decl raw.val, (B raw).pins q ↔ S.pins q.val
  /-- The physical cells and their source counterparts differ only in their seed guesses. -/
  cells : ∀ (raw : SharedWords ar decl) (q : Subtype ((B raw).pins)) u,
    SameReportCells ((B raw).localRows q u).cells (S.cells q.val.val u)

/-- At this genuine header the full signed preparations are indexed by the
source's compatible pinned cube paths and their original per-team report rows. -/
noncomputable def PreparationFrame.sourceEquiv (agree : F.SourceAgreement fixed S B) :
    (Σ x : HeaderExterior L header, (u : Fin (R+1)) → Returns
      (prepareExpansion epochPlacement (scheduleGroups ar.n (selectorWidth ar.n ar.K ar.h))
        (signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s))) (pub x u) (mac x u) (reg x u) (mem x u)) ≃
      Σ q : {v : Declared ar owners decl // S.pins v.val}, S.actual q.val.val := by
  let convert : PinnedDeclared ar owners decl guard ≃ {v : Declared ar owners decl // S.pins v.val} :=
    Equiv.subtypeEquivRight fun v => by
      let x := (sharedMatchingEquiv ar owners decl).symm v
      exact agree.pins x.1 x.2
  refine (F.returnEquiv fixed id owners B).trans (Equiv.sigmaCongr convert ?_)
  intro q
  let x := (pinnedMatchingEquiv ar owners decl guard).symm q
  exact Equiv.piCongrRight fun u => (agree.cells x.1 x.2 u).equiv

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepAllBroadcasts
section
/-! # Elimination of every raw cube broadcast in the actual joint pre-call program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge) (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (S : SourceReports ar owners)
    (L : RawBroadcast ar → WireLayout (R+1) r link) (fixed : Block (R+1)) (header : RawBroadcast ar → List Bool)
    (pin : Fin d → Bool)

variable (pub : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Arg → Word w)
    (mac : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Bank w) (mem : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Memory w)


/-- The joint physical preparations at the particular bit string for this
candidate's cube rows, including every possible exterior with that prefix. -/
abbrev BroadcastPreparations (c : RawBroadcast ar) :=
  Σ x : HeaderExterior (L c) (header c), (u : Fin (R+1)) →
    Returns (prepareExpansion epochPlacement (scheduleGroups ar.n (selectorWidth ar.n ar.K ar.h))
      (signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s))) (pub c x u) (mac c x u) (reg c x u) (mem c x u)

local notation "Ret" => BroadcastPreparations ar id L header pub mac reg mem

/-- At fixed row pins, profile and subtotal claim, eliminate the entire raw
broadcast, exterior and native preparation. The only resulting indices are a
true pinned routed assignment and its own immutable, per-team source report
slots. Out-of-range, nonminimal and overloaded native candidates contribute no
histories. Every genuine routed assignment uses its unique truthful broadcast. -/
noncomputable def allBroadcastPreparedEquiv
    (allowed : RawBroadcast ar → Prop)
    (checked : ∀ c, Ret c → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners,
      allowed (routeBroadcast ar owners q).val)
    (frames : ∀ c : CheckedBroadcast ar, allowed c.val → PreparationFrame G (L c.val) ar (decodedBroadcast ar c.val)
      (header c.val) pin (pub c.val) (mac c.val) (reg c.val) (mem c.val))
    (builders : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).Builders fixed id owners)
    (source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a)) :
    (Σ c : RawBroadcast ar, Ret c) ≃ Σ q : {v : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners // S.pins v},
      S.actual q.val := by
  let Good := {c : CheckedBroadcast ar // allowed c.val}
  let check : (Σ c : RawBroadcast ar, Ret c) ≃ (Σ c : Good, Ret c.val.val) :=
    { toFun := fun z => ⟨⟨⟨z.1,(checked z.1 z.2).1⟩,(checked z.1 z.2).2⟩,z.2⟩
      invFun := fun z => ⟨z.1.val.val,z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let cuts (c : Good) := (frames c.val c.property).sourceEquiv fixed S
    (builders c.val c.property) (source c.val c.property)
  let collapse :
      (Σ c : Good, Σ v : {q : Declared ar owners (decodedBroadcast ar c.val.val) // S.pins q.val},
        S.actual v.val.val) ≃ Σ q : {v : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners // S.pins v}, S.actual q.val :=
    { toFun := fun z => ⟨⟨z.2.1.val.val,z.2.1.property⟩,z.2.2⟩
      invFun := fun z => ⟨⟨routeBroadcast ar owners z.1.val,honest z.1.val⟩,
        ⟨⟨z.1.val,(decoded_routeBroadcast ar owners z.1.val).symm⟩,z.1.property⟩,z.2⟩
      left_inv := by
        rintro ⟨⟨c,hc⟩,⟨⟨q,shape⟩,pins⟩,reports⟩
        obtain rfl := (declared_iff_routeBroadcast ar owners c q).mp shape
        rfl
      right_inv := fun _ => rfl }
  exact check.trans ((Equiv.sigmaCongrRight cuts).trans collapse)

end TeamContraction

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0047
section


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenBoot
section
/-! # The signed profile and the native private placement supply the open-suffix frame

The primary team and cell counts are ordinary packet operands. The actual
reference extension supplies the live, bundle, control and cell-bank fields.
The native demand publication preserves these words and the two physical sort
banks while populating its own seven-word directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA Evaluator Packing RoutingOutputs GeometryAdvice DiagonalResidueRAM
open TeamContraction ProcessorSlots

variable {w d : ℕ}

/-- Recover every frame operand of the two directory writers from a genuine
selected-profile boot return with the pinned scalar bank and signed reference. -/
theorem BootResidence.open_fields (t : SignedTaskArena.Layout) (a : StartupArena) (team : Fin a.teams)
    (slot : ℕ) (p : ReferencePacket w d) (D : Directory.Layout) (other : Arg → Word w) (old : Fin 81 → Word w)
    (origin raw subtotal fresh profile gates outputs width off ell : ℕ)
    (teams : D.teams=a.teams)
    (selected : p.extension = signedProfileExtension t old D origin t.cube.cables t.cube.cells raw team.val
      subtotal fresh profile gates outputs width off ell) {f : BroadcastFrame} {A : AdviceLayout}
    {mac : TeamOpcode.Macros w 8} {bits : List Bool} {bank : Bank w} {initial after : Memory w}
    {k b : ℕ} {g : Fin k → Bool} :
    let B := a.operands team slot p
    let args := core (withDemandBase (t.routeBank a.frame other) a.next) origin t.cube.cables t.cube.cells
    let pub := B.bank args
    let table := bases origin t.cube.cables t.cube.cells D.entries
    let control := controlsBase origin t.cube.cables t.cube.cells D.entries (D.teams*D.sites)
    B.Fits w → ∀ {F : Pins.ProcessorFields B.layout},
      BootResidence (F:=F) a team slot p f A pub mac bits initial bank g after →
      t.OpenRoom a.frame table.ends control table.livePairs (D.teams*D.sites) D.entries (2^b) w →
      t.OpenFields team.val a.frame table.ends control table.livePairs (D.teams*D.sites) D.entries (readings after) := by
  intro B args pub table control fits F path room
  obtain ⟨_,_,_,_,boot,resident⟩ := path
  have fp : (pub 0).val=a.frame := B.frameBase_word args fits
  obtain ⟨ordinary,extended⟩ := resident_frames a team slot p (Pins.extendGuess g) fp boot resident
  rw [fp] at ordinary extended
  have val (i : Fin 31) : readings after (a.frame+i.val)=(pub (Fin.ofNat 32 (i.val+1))).val :=
    congrArg Fin.val (ordinary i)
  have ext (i : Fin 81) : readings after (a.frame+(31+i.val)) =
      (signedProfileExtension t old D origin t.cube.cables t.cube.cells raw team.val subtotal fresh profile
        gates outputs width off ell i).val := by
    rw [←Nat.add_assoc,readings,extended,selected]
  have teamFit : a.teams < 2^w := fits B.layout.teams (by simp [PacketOperands.values])
  have teamBound := team.isLt.trans teamFit
  have ⟨_,host,pre⟩ := t.open_table_order
  have controlFit := room.bundle_fit.controlEnd
  change control+21 < 2^w at controlFit
  have top := room.top
  have post : t.before.start ≤ t.before.limit := by rw [DiagonalTallyAllocation.BeforeTasks.footprint]; omega
  have hdir : t.cube.hostDirectory < 2^w := by omega
  have cells : t.cube.cells < 2^w := by omega
  have sizes := room.markers
  have endSort := room.bundle_fit.rankEnd
  have entries : D.entries < 2^w := by omega
  have offBound : table.ends < 2^w := by dsimp [table,control,controlsBase,bases] at controlFit ⊢; omega
  have liveBound : table.livePairs < 2^w := by dsimp [table,control,controlsBase,bases] at controlFit ⊢; omega
  have liveFit : D.teams*D.sites ≤ control := by dsimp [control,controlsBase,bases]; omega
  have positive : 1 ≤ D.teams := by rw [teams]; have := team.isLt; omega
  have sites : D.sites < 2^w := by
    have h := Nat.mul_le_mul_right D.sites positive
    rw [Nat.one_mul] at h; omega
  have cables : t.cube.cables < 2^w := by dsimp [control,controlsBase,bases] at controlFit; omega
  have proc : readings after a.frame=team.val := by
    have e := val 0
    exact e.trans (Nat.mod_eq_of_lt teamBound)
  have nr : readings after (a.frame+1)=D.teams :=
    (val 1).trans ((Nat.mod_eq_of_lt teamFit).trans teams.symm)
  have c72 := ext 41
  rw [signedProfileExtension_taskWord t old D origin t.cube.cables t.cube.cells raw team.val subtotal fresh profile gates outputs width off ell 41 (by decide)] at c72
  refine ⟨proc,(val 15).trans (Nat.mod_eq_of_lt cells),(ext 35).trans (Nat.mod_eq_of_lt entries),
    c72.trans (signed_hostWord t old raw team.val subtotal hdir),
    (ext 56).trans (Nat.mod_eq_of_lt offBound),(val 7).trans (Nat.mod_eq_of_lt cables),
    (ext 34).trans (Nat.mod_eq_of_lt liveBound),?_,(ext 61).trans (Nat.mod_eq_of_lt (by omega : control < 2^w))⟩
  rw [nr,show readings after (a.frame+67)=D.sites from (ext 36).trans (Nat.mod_eq_of_lt sites)]

/-- Both parts of the emitted literal control vector are read from the same
geometry return, before the private placement and directory stores. -/
theorem profile_open_controlWords {S Z : Type*} [Fintype S] [Fintype Z]
    {s edges n cells e k b J ports o origin : ℕ} (t : SignedTaskArena.Layout)
    (fits : ∀ i : Fin 37, t.controls i.val < 2^b)
    (F : CellAddressCircuit.Fields s edges n cells e k b (S ⊕ Bool)) (hk : k ≤ b)
    (old : Fin J → Fin s) (live : Fin ports → Fin n)
    (rest : VerifierNetwork.Frame (S ⊕ Bool) (GeometryFrameEncoding.Outputs o b))
    (source : VerifierNetwork.Frame Z S) (input : Z → Bool) (width : b ≤ w) (profile : Memory w) :
    let vector := allTaskControls t b fits
    let head := fun i : Fin 28 => vector (i.castAdd 9)
    let tail := fun i : Fin 9 => vector (Fin.natAdd 28 i)
    (∀ i, readings profile (origin+i.val)=ParseBatchSort.value (fun j =>
      (controlEmitter F hk old live (withControls tail rest) source head).eval input (i,j))) →
    ∀ i : Fin 37, readings profile (controlsBase origin edges cells J ports+i.val)=t.controls i.val := by
  intro vector head tail output
  obtain ⟨primary,extra,_⟩ := sparse_argument_controls F hk old live rest source head tail input origin profile width output
  refine Fin.addCases (m:=28) (n:=9) (fun i => primary i) (fun j => ?_)
  have h : readings profile (controlsBase origin edges cells J ports+28+j.val)=t.controls (28+j.val) := extra j
  simpa only [Fin.val_natAdd,Nat.add_assoc] using h

/-- The stable marker certificate and signed directory fields survive the real
private-prefix stores and publication of the demand records before the geometry. -/
theorem open_directory_published {t : SignedTaskArena.Layout} {D : Directory.Layout} {frame origin next gap team b : ℕ}
    {m placed : Memory w} (pp lp : ℕ → ℕ × ℕ)
    (owner : Fin D.entries → Fin t.cube.cells) (header : Fin D.entries → BottomReports.BundleHeader)
    (rect : t.cube.cells+6*D.entries+t.cube.cells ≤ 2^b)
    (place : (privateLayout frame origin t.cube.cables t.cube.cells D.entries D.description gap).Image
      (readings m) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin) :
    let control := controlsBase origin t.cube.cables t.cube.cells D.entries (D.teams*D.sites)
    let table := bases origin t.cube.cables t.cube.cells D.entries
    let fields := t.OpenFields team frame table.ends control table.livePairs (D.teams*D.sites) D.entries
    let published := readings (Directory.ISA.publish placed frame next (D.directory pp lp))
    fields (readings m) → (∀ i : Fin 37, readings m (control+i.val)=t.controls i.val) →
      BottomReports.BundleSort.SectionSpec rect owner header (readings m) t.p.bundlePayload → control ≤ t.p.bundlePayload →
      fields published ∧ (∀ i : Fin 37, published (control+i.val)=t.controls i.val) ∧
      BottomReports.BundleSort.SectionSpec rect owner header published t.p.bundlePayload := by
  intro control table fields published frameOk controls sort payload
  have row := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
  have geometry (addr : ℕ) (hi : control ≤ addr) : published addr=readings m addr := by
    have eq : addr=control+(addr-control) := by omega
    rw [eq]
    exact congrArg Fin.val (directoryPublished_control (live:=D.teams*D.sites) (D.directory pp lp)
      place low (by omega) (addr-control))
  refine ⟨frameOk.transfer t (fun i hi => ?_),fun i => (geometry _ (Nat.le_add_right ..)).trans (controls i),
    sort.transfer (fun addr lo _ => geometry _ (payload.trans lo))⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  exact congrArg Fin.val (directoryPublished_low (D.directory pp lp) place (by omega) _ (by omega) (by omega))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenPlacement
section
/-! # Original bundle slots at the actual pre-writer native directory return

The grouped allocator's scheduled input and physical cell directory recover
the same six bundle words as the real RAM returned after both native directory
programs. Private placement pairs live below the secondary header and survive
the positive-width demand publication.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM Packing BottomReports RoutingOutputs DiagonalTallyAllocation

variable {ar : CubeArena.Layout} {W frame origin next gap R : ℕ} {D : Directory.Layout}
variable (axis : Fin (ar.n+1)) (pp lp : ℕ → ℕ × ℕ)
variable {profile placed : Memory W} {entry input : ℕ → ℕ}

local notation "ctrl" => controlsBase origin ar.cables ar.cells D.entries (D.teams*D.sites)
local notation "l" => privateLayout frame origin ar.cables ar.cells D.entries D.description gap
local notation "banks" => ar.cellWriter frame ctrl axis
local notation "pubMem" => readings (Directory.ISA.publish placed frame next (D.directory pp lp))

/-- The actual checked schedule supplies the two private words consulted by
each source header and the installed bank pointer of its true owner. The
result identifies every six-word header with the final physical memory. -/
theorem NativeEntry.open_placement {bits : ℕ} (native : NativeEntry ar frame ctrl axis R input pubMem entry)
    (place : (l).Image (readings profile) D.entries (readings placed))
    (fit : (l).Fits bits (readings profile)) (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (controlEnd : ctrl+37 ≤ ar.header.header) :
    (l).raw+2*D.entries ≤ (banks).dest ∧
    ∃ scheduled, (∀ i : Fin D.entries, scheduled ((l).raw+2*i.val)=readings placed ((l).raw+2*i.val) ∧
      scheduled ((l).raw+2*i.val+1)=readings placed ((l).raw+2*i.val+1)) ∧
      ∀ i : Fin D.entries, ∀ copies base fine incoming cap,
        rawHeader ((banks).written scheduled ar.cells) (l).raw ar.hostDirectory i.val copies base fine incoming cap =
          rawHeader entry (l).raw ar.hostDirectory i.val copies base fine incoming cap := by
  obtain ⟨scheduled,_,img⟩ := native.image
  have head := ar.writer_order
  have group := ar.group_order
  have before : (l).raw+2*D.entries ≤ ctrl := by dsimp only [privateLayout,controlsBase,bases]; omega
  have start : origin ≤ (l).raw := by dsimp only [privateLayout,bases]; omega
  have hdr : ar.header.header ≤ (banks).dest := by
    change ar.header.header ≤ ar.hostDirectory
    omega
  have cap := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
  have atPlaced (a : ℕ) (lo : origin ≤ a) (hi : a<ar.header.header) : entry a=readings placed a :=
    (native.low a hi).trans (congrArg Fin.val (CableTriples.published_outside placed frame next (D.directory pp lp) a
      (by omega) (.inr (by omega))))
  have clear (i : Fin D.entries) (j : ℕ) (hj : j<2) :
      scheduled ((l).raw+2*i.val+j) = readings placed ((l).raw+2*i.val+j) := by
    have h := i.isLt
    have bounds : (l).raw+2*i.val+j < ar.header.header := by omega
    exact (img.beforeHeader _ bounds).symm.trans (atPlaced _ (by omega) bounds)
  refine ⟨before.trans ((by omega : ctrl ≤ ar.header.header).trans hdr),scheduled,
    fun i => ⟨clear i 0 (by decide),clear i 1 (by decide)⟩,?_⟩
  intro i copies base fine incoming capWords
  let c := (l).owner (readings profile) i.val
  have owner := place.owner_eq fit i.isLt
  have count : c<ar.cells := fit.owners i.val i.isLt
  let actual := (banks).written scheduled ar.cells
  have same (j : ℕ) (hj : j<2) : actual ((l).raw+2*i.val+j)=entry ((l).raw+2*i.val+j) := by
    have h := i.isLt
    have e : (l).raw+2*i.val+j<ar.header.header := by omega
    exact ((banks).written_outside scheduled ar.cells _ (.inl (e.trans_le hdr))).trans (img.beforeHeader _ e).symm
  have raw : entry ((l).raw+2*i.val) = c :=
    (atPlaced _ (by omega) (by have := i.isLt; omega)).trans owner
  have ptr : actual (ar.hostDirectory+2*c+1)=entry (ar.hostDirectory+2*c+1) := by
    have cell := ((banks).written_at scheduled count).2
    apply cell.trans
    rw [Nat.mul_comm 2 c]
    exact (img.hostRows c count).2.symm
  change rawHeader actual _ _ _ _ _ _ _ _ = _
  have first : actual ((l).raw+2*i.val)=entry ((l).raw+2*i.val) := same 0 (by decide)
  simp only [rawHeader,first,same 1 (by decide),raw,ptr]

/-- Signed geometry words encode the absolute receiving base and bundle site.
The fit of control 11 alone bounds the complete cube reservation, including
the bank end, in the geometry output width. -/
theorem signed_cellWriter_fit (t : SignedTaskArena.Layout) (axis : Fin (t.cube.n+1)) {bits frame control : ℕ}
    (positive : 0 < t.cube.header.d) (low : frame+112 ≤ t.cube.header.header)
    (ctl : control+37 ≤ t.cube.header.header) (fit : t.controls 11 < 2^bits) :
    (t.cube.cellWriter frame control axis).Fits bits := by
  have deck : t.cube.stop ≤ CubeConstants.arenaEnd t.cube.stop t.id := by
    unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  have after := t.constants_le_before
  have four : t.before.start ≤ t.before.four := by
    dsimp only [BeforeTasks.four,BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]
    omega
  change t.before.four < 2^bits at fit
  exact t.cube.cellWriter_fits frame control axis positive low (by omega) (deck.trans (after.trans four) |>.trans_lt fit)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenProfile
section
/-! # Original signed bundle headers and controls at the native data-writer entry

The signed geometry output gives both marked sort banks. The physical placement
of the private originals and the native receiving-bank writer give the actual
six fields of each header at data-writer entry. The emitter's controls, sort
and required frame fields all survive into that same memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM VerifierNetwork GeometryFrameEncoding ParseBatchSort Packing PackedHistoryCircuit
open BottomReports BundleSort RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport

variable {S Z : Type*} [Fintype S] [Fintype Z] {W r s n d k bits b q o frame origin next gap team R : ℕ}
variable {P : Type} [Fintype P] {len : P → ℕ} {N M : Network r P len}
variable (t : SignedTaskArena.Layout) (D : Directory.Layout) (axis : Fin (t.cube.n+1))
variable (pp lp : ℕ → ℕ × ℕ) (retain : Retains N M) (cell : M.Site → Fin t.cube.cells)
variable (aux : M.Site → ℕ) (siteID : M.Site ↪ Fin s) (edgeID : M.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin n)
variable (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
variable (F : Fields s t.cube.cables n t.cube.cells d k bits (S ⊕ Bool)) (hk : k ≤ bits)
variable (shape : Fin D.entries → Shape) (valid : Frame (S ⊕ Bool) Unit)
variable (first : Frame (S ⊕ Bool) (Fin q × Fin bits)) (rest : Frame (S ⊕ Bool) (Outputs o bits))
variable (sewn : Frame Z S) (input : Z → Bool) (profile placed : Memory W) (entry : ℕ → ℕ)

local notation "ctrl" => controlsBase origin t.cube.cables t.cube.cells D.entries (D.teams*D.sites)
local notation "tables" => bases origin t.cube.cables t.cube.cells D.entries
local notation "l" => privateLayout frame origin t.cube.cables t.cube.cells D.entries D.description gap
local notation "banks" => t.cube.cellWriter frame ctrl axis
local notation "pubMem" => readings (Directory.ISA.publish placed frame next (D.directory pp lp))

/-- All three pre-writer sources on the genuine checked-group return, with
the absolute bundle fields read from the returned physical RAM. The global
signed frame can be supplied by the chosen-profile boot and the output bounds
by the signed arena's length ceiling. -/
theorem NativeEntry.open_sources_of_profile {inputMem : ℕ → ℕ}
    (native : NativeEntry t.cube frame ctrl axis R inputMem pubMem entry)
    (room : t.OpenRoom frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (2^b) W)
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (payload : t.p.bundlePayload=ctrl+37+q) (rank : t.p.bundleInverse=t.p.bundlePayload+2^b)
    (fitControls : ∀ i : Fin 37, t.controls i.val < 2^bits)
    (frameWords : t.OpenFields team frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (readings profile))
    (place : (l).Image (readings profile) D.entries (readings placed))
    (positive : 0<t.cube.header.d) (word : bits ≤ W) (keysFit : t.cube.cells < 2^k)
    (descFit : D.description < 2^bits) (scanFit : 2^Nat.clog 2 D.entries*D.description < 2^bits)
    (copies : ∀ i, (shape i).copies < 2^bits)
    (stride : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^bits)
    (codes : ∀ c, (F.cells c).val=c.val)
    (cellFit : ∀ c, guessedSize M cell c+siteSize M cell c aux+suppliedSize M cell c < 2^bits)
    (capacity : ∀ c, suppliedSize M cell c+gap+Directory.DataSlabs.size (cell ∘ retain.site ∘ original)
      (fun _ => D.description) c ≤ t.cube.cellStride) :
    let x := (withSewnFields sewn).eval input
    let host := fun i => retain.site (original i)
    let old := siteID ∘ host
    let header := fun i => geometryHeader retain siteID F (x:=x) (l) entry t.cube.hostDirectory original i
      (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
    let vector := allTaskControls t bits fitControls
    let head := fun i : Fin 28 => vector (i.castAdd 9)
    let tail := fun i : Fin 9 => vector (Fin.natAdd 28 i)
    let headers := withHeaderBanks (banks) F b old D.description gap shape valid rest
    let suffix := GeometryOutput.prepend first headers
    let emit := controlEmitter F hk old (portID ∘ live) (withControls tail suffix) sewn head
    CellAddressPhysical.Represents M cell aux siteID edgeID portID F x →
    (∀ i, readings profile (origin+i.val)=value (fun j => emit.eval input (i,j))) →
      t.OpenFields team frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries entry ∧ (∀ i : Fin 37, entry (ctrl+i.val)=t.controls i.val) ∧
        SectionSpec room.markers (cell ∘ host) header entry t.p.bundlePayload := by
  intro x host old header vector head tail headers suffix emit net words
  have bound := room.controlEnd
  have start : origin ≤ ctrl := by dsimp only [controlsBase,bases]; omega
  have firstWord : frame+112 ≤ t.cube.header.header := by omega
  have fitBanks := signed_cellWriter_fit t axis positive firstWord bound (fitControls 11)
  have fitWord : t.before.four < 2^bits := fitControls 11
  have before : t.before.start ≤ t.before.four := by
    dsimp only [DiagonalTallyAllocation.BeforeTasks.four,DiagonalTallyAllocation.BeforeTasks.merged,
      DiagonalTallyAllocation.BeforeTasks.counters,DiagonalTallyAllocation.BeforeTasks.supplement,
      DiagonalTallyAllocation.BeforeTasks.tailWidths]; omega
  have headerFit := (t.open_table_order.1.trans (t.open_table_order.2.2.trans before)).trans_lt fitWord
  have liveEnd : (tables).livePairs ≤ ctrl := by dsimp only [controlsBase,bases]; omega
  have geo := (profile_headerBanks (banks) F hk old (portID ∘ live) D.description gap shape valid first rest sewn
    head tail input origin profile word words).1
  have loc := frameWords.controlWord
  have layoutFit := geo.privateFit_of_census M cell aux siteID edgeID portID F net codes cellFit host live
    frame origin D.description gap (by omega) (by rw [loc]; omega) (by omega) (fitControls 10) capacity
  obtain ⟨separate,scheduled,keep,same⟩ := native.open_placement axis pp lp place layoutFit low reserve bound
  have positioned : 2^b ≤ 2^bits := by have := room.payloadEnd; omega
  have fitsCell c := (geo.private_census M cell aux siteID edgeID portID F net codes cellFit host live
    frame origin D.description gap c).trans_le (capacity c)
  have h := profile_header_sections (banks) F hk D.description gap shape valid first rest sewn head tail input
    origin profile word retain cell aux siteID edgeID portID original live frame (readings placed) scheduled
    room.markers keysFit positioned fitBanks descFit scanFit copies stride codes cellFit net place layoutFit
    keep (.inl separate) fitsCell words
  have originalSort : SectionSpec room.markers (cell ∘ host) header (readings profile) t.p.bundlePayload := by
    rw [payload]
    apply Eq.mp _ h
    congr 1
    funext i
    exact same i _ _ _ _ _
  have ctl := profile_open_controlWords t fitControls F hk old (portID ∘ live) suffix sewn input word profile words
  obtain ⟨f,actual,sort⟩ := open_directory_published pp lp (cell ∘ host) header room.markers place low reserve
    frameWords ctl originalSort (by omega)
  refine ⟨f.transfer t (fun i hi => native.low _ (by simp at hi; omega)),fun i => ?_,
    sort.transfer (fun a _ hi => native.low a (by have := room.rankEnd; omega))⟩
  · exact (native.low _ (by have := i.isLt; omega)).trans (actual i)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorReportPublishedWidths
section
/-! # Physical canonical widths after private placement and demand publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP.BurstRAM RoutingISA Crossing CellAddresses CellAddressCircuit CellAddressPhysical

variable {dim sites cables ports cells cellBits lenBits bits w frame origin next gap : ℕ}
variable {P σ : Type*} [Fintype P] [Fintype σ] {sizes : P → ℕ} (N : Network dim P sizes)
variable (cell : N.Site → Fin cells) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin cables) (portID : P ↪ Fin ports)
variable (F : Fields sites cables ports cells cellBits lenBits bits σ) {x : σ → Bool}
variable (D : Directory.Layout) (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
variable (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory w}
local notation "tables" => bases origin cables cells D.entries
local notation "plan" => privateLayout frame origin cables cells D.entries D.description gap

/-- Private placement and demand publication preserve the entire cable
geometry and canonical-width prefix, including every occupied and unused row. -/
theorem published_geometry {D : Directory.Layout} {frame origin cables cells next gap : ℕ}
    (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory w}
    (place : (privateLayout frame origin cables cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (a : ℕ) (start : origin ≤ a) (stop : a < (bases origin cables cells D.entries).counters) :
    readings (Directory.ISA.publish placed frame next (D.directory pp lp)) a=readings profile a := by
  have packed := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
  dsimp only [bases] at stop
  have old := place.outside a (fun j _ => by dsimp only [privateLayout,bases]; omega)
    (Or.inl (by dsimp only [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]; omega))
  exact (congrArg Fin.val (CableTriples.published_outside placed frame next (D.directory pp lp) a
    (by omega) (.inr (by omega)))).trans old

/-- Publishing the sparse demand directory preserves the native canonical
supplied widths. Each width is the original network's true sum of supplied
bits at this cell, also for a cell with no incoming data. -/
theorem Image.published_supplied
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings profile))
    (net : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fits : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (place : (plan).Image (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin) (c : Fin cells) :
    readings (Directory.ISA.publish placed frame next (D.directory pp lp))
      ((tables).ends+2*cables+c.val)=suppliedSize N cell c := by
  have orig := (image.placed N cell aux siteID edgeID portID F net codes fits original live origin (readings profile)).2.1 c
  let a := (tables).ends+2*cables+c.val
  have hi := c.isLt
  have addr : a=(tables).supplied+c.val := by dsimp only [a,bases]; rw [Nat.mul_comm cables 2]
  exact (published_geometry pp lp place low reserve a (by dsimp only [a,bases]; omega)
    (by dsimp only [a,bases]; omega)).trans (addr ▸ orig)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenControlSources
section
/-! # Reading the physical control and sort operands appended to the frozen terminal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM VerifierNetwork GeometryFrameEncoding ParseBatchSort Packing PackedHistoryCircuit
open CellPacketGeometry BottomReports BundleSort RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport

variable {Z : Type*} [Fintype Z] {W r s n d k bits b frame origin next gap team R : ℕ}
variable {P : Type} [Fintype P] {len : P → ℕ} {N M : Network r P len}
variable (t : SignedTaskArena.Layout) (D : Directory.Layout) (axis : Fin (t.cube.n+1))
variable (pp lp : ℕ → ℕ × ℕ) (retain : Retains N M) (cell : M.Site → Fin t.cube.cells)
variable (aux : M.Site → ℕ) (siteID : M.Site ↪ Fin s) (edgeID : M.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin n)
variable (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
variable (F : Fields s t.cube.cables n t.cube.cells d k bits Z) (x : Z → Bool)
variable (shape : Fin D.entries → Shape) (valid : Frame Z Unit)
variable (profile placed : Memory W) (entry : ℕ → ℕ)

local notation "ctrl" => controlsBase origin t.cube.cables t.cube.cells D.entries (D.teams*D.sites)
local notation "tables" => bases origin t.cube.cables t.cube.cells D.entries
local notation "l" => privateLayout frame origin t.cube.cables t.cube.cells D.entries D.description gap
local notation "banks" => t.cube.cellWriter frame ctrl axis
local notation "pubMem" => readings (Directory.ISA.publish placed frame next (D.directory pp lp))

/-- The signed geometry producer may append its two pre-sorted bundle banks
after the complete cell packet. Their actual emitted words, together with the
routing image and the 37 controls on that same profile run, determine all
original absolute slot and incidence fields in the post-directory RAM. -/
theorem NativeEntry.open_sources_of_frozen_words {inputMem : ℕ → ℕ}
    (native : NativeEntry t.cube frame ctrl axis R inputMem pubMem entry)
    (room : t.OpenRoom frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (2^b) W)
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (payload : ctrl ≤ t.p.bundlePayload) (rank : t.p.bundleInverse=t.p.bundlePayload+2^b)
    (fitControls : ∀ i : Fin 37, t.controls i.val < 2^bits)
    (frameWords : t.OpenFields team frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (readings profile))
    (place : (l).Image (readings profile) D.entries (readings placed))
    (positive : 0<t.cube.header.d) (keysFit : t.cube.cells < 2^k)
    (descFit : D.description < 2^bits) (scanFit : 2^Nat.clog 2 D.entries*D.description < 2^bits)
    (copies : ∀ i, (shape i).copies < 2^bits)
    (stride : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^bits)
    (codes : ∀ c, (F.cells c).val=c.val)
    (cellFit : ∀ c, guessedSize M cell c+siteSize M cell c aux+suppliedSize M cell c < 2^bits)
    (capacity : ∀ c, suppliedSize M cell c+gap+Directory.DataSlabs.size (cell ∘ retain.site ∘ original)
      (fun _ => D.description) c ≤ t.cube.cellStride) :
    let host := fun i => retain.site (original i)
    let old := siteID ∘ host
    let header := fun i => geometryHeader retain siteID F (x:=x) (l) entry t.cube.hostDirectory original i
      (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
    let up := geometryHeaders F old D.description (bankConfig (banks) gap valid) shape
    CellAddressPhysical.Represents M cell aux siteID edgeID portID F x →
    Image F old (portID ∘ live) x origin (readings profile) →
    (∀ j : Fin 37, readings profile (ctrl+j.val)=t.controls j.val) →
    (∀ j : Fin (2^b+2^b), readings profile (t.p.bundlePayload+j.val) =
      value (fun h => (geometry (source t.cube.cells b up)).eval x (.inl (j,h)))) →
      t.OpenFields team frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries entry ∧ (∀ i : Fin 37, entry (ctrl+i.val)=t.controls i.val) ∧
        SectionSpec room.markers (cell ∘ host) header entry t.p.bundlePayload := by
  intro host old header up net geo ctl sorted
  have bound := room.controlEnd
  have start : origin ≤ ctrl := by dsimp only [controlsBase,bases]; omega
  have firstWord : frame+112 ≤ t.cube.header.header := by omega
  have fitBanks := signed_cellWriter_fit t axis positive firstWord bound (fitControls 11)
  have fitWord : t.before.four < 2^bits := fitControls 11
  have before : t.before.start ≤ t.before.four := by
    dsimp only [DiagonalTallyAllocation.BeforeTasks.four,DiagonalTallyAllocation.BeforeTasks.merged,
      DiagonalTallyAllocation.BeforeTasks.counters,DiagonalTallyAllocation.BeforeTasks.supplement,
      DiagonalTallyAllocation.BeforeTasks.tailWidths]; omega
  have headerFit := (t.open_table_order.1.trans (t.open_table_order.2.2.trans before)).trans_lt fitWord
  have liveEnd : (tables).livePairs ≤ ctrl := by dsimp only [controlsBase,bases]; omega
  have loc := frameWords.controlWord
  have layoutFit := geo.privateFit_of_census M cell aux siteID edgeID portID F net codes cellFit host live
    frame origin D.description gap (by omega) (by rw [loc]; omega) (by omega) (fitControls 10) capacity
  obtain ⟨separate,scheduled,keep,same⟩ := native.open_placement axis pp lp place layoutFit low reserve bound
  have positioned : 2^b ≤ 2^bits := by have := room.payloadEnd; omega
  have fitsCell c := (geo.private_census M cell aux siteID edgeID portID F net codes cellFit host live
    frame origin D.description gap c).trans_le (capacity c)
  let after := (banks).written scheduled t.cube.cells
  let publishedHeader := fun i => geometryHeader retain siteID F (x:=x) (l) after (banks).dest original i
    (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
  have placedSort : SectionSpec room.markers (cell ∘ host) publishedHeader (readings profile) t.p.bundlePayload := by
    refine SectionSpec.of_cellBanks retain (banks) cell aux siteID edgeID portID F net codes cellFit frame origin
      D.description gap original live valid shape (readings profile) (readings placed) scheduled (readings profile)
      t.p.bundlePayload room.markers keysFit positioned
      (fun c => bankConfig_fits (banks) fitBanks gap (by change gap ≤ t.cube.cellStride; have h := capacity c; omega) c)
      descFit scanFit copies stride geo place layoutFit keep (.inl separate) ?_ sorted
    intro i
    exact bankHeader_fits (banks) (l) fitBanks (readings profile) (readings placed) scheduled layoutFit rfl place
      keep (.inl separate) fitsCell i _ _ _ _ _
  have originalSort : SectionSpec room.markers (cell ∘ host) header (readings profile) t.p.bundlePayload := by
    apply Eq.mp _ placedSort
    congr 1
    funext i
    exact same i _ _ _ _ _
  obtain ⟨f,actual,sort⟩ := open_directory_published pp lp (cell ∘ host) header room.markers place low reserve
    frameWords ctl originalSort (by omega)
  refine ⟨f.transfer t (fun i hi => native.low _ (by simp at hi; omega)),fun i => ?_,
    sort.transfer (fun a _ hi => native.low a (by have := room.rankEnd; omega))⟩
  · exact (native.low _ (by have := i.isLt; omega)).trans (actual i)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReportPublishedExtent
section
/-! # The two report widths after private placement and demand publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP.BurstRAM VPVNP.VerifierNetwork RoutingISA Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open GeometryFrameEncoding ParseBatchSort DiagonalResidueRAM

/-- The complete tail after the private placement pairs survives the two
native writers. This includes every live pair, every private cell extent and
the word that points to the original site inside that cell. -/
theorem published_after_private_pairs {D : Directory.Layout} {frame origin cables cells next gap w : ℕ}
    (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory w}
    (place : (privateLayout frame origin cables cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (a : ℕ) (above : (bases origin cables cells D.entries).livePairs ≤ a) :
    readings (Directory.ISA.publish placed frame next (D.directory pp lp)) a=readings profile a := by
  dsimp only [bases] at above
  have packed := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
  have h := place.outside a (fun j hj => by dsimp only [privateLayout,bases]; omega)
    (.inr (by dsimp only [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]; omega))
  exact (congrArg Fin.val (CableTriples.published_outside placed frame next (D.directory pp lp) a
    (by omega) (.inr (by omega)))).trans h

/-- The first appended column at a cell retains its entire private extent. -/
theorem published_private_extent {D : Directory.Layout} {frame origin cables cells next gap w ports : ℕ}
    (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory w}
    (place : (privateLayout frame origin cables cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin) (c : Fin cells) :
    let a := (bases origin cables cells D.entries).livePairs+2*ports+c.val
    readings (Directory.ISA.publish placed frame next (D.directory pp lp)) a=readings profile a := by
  intro a
  exact published_after_private_pairs pp lp place low reserve a (by dsimp only [a]; omega)

variable {dim sites cables ports cells cb lb bits w frame origin next gap o : ℕ}
    {P σ : Type*} [Fintype P] [Fintype σ] {sizes : P → ℕ} (N : Network dim P sizes)
    (cell : N.Site → Fin cells) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin sites)
    (edgeID : N.Edge ↪ Fin cables) (portID : P ↪ Fin ports) (F : Fields sites cables ports cells cb lb bits σ)
    {x : σ → Bool} (D : Directory.Layout) (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory w}
local notation "table" => bases origin cables cells D.entries
local notation3 (prettyPrint := false) "published" => readings (Directory.ISA.publish placed frame next (D.directory pp lp))

/-- The columns used by the report preparation are the supplied size and
the sum of the guessed wires and the private program sizes on this exact
network, including empty cells. -/
theorem Image.published_reportWidths
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings profile))
    (net : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (place : (privateLayout frame origin cables cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (rest : Frame σ (Outputs o bits)) (width : bits ≤ w)
    (words : ∀ i : Fin ((cells+(D.entries+cells))+o),
      profile (origin+cables*3+count cables cells D.entries (D.teams*D.sites)+i.val)=
        word w (value fun j => (withPrivateViews F (siteID ∘ original) rest).eval x (.inl (i,j))))
    (c : Fin cells) :
    published ((table).ends+2*cables+c.val)=suppliedSize N cell c ∧
      published ((table).livePairs+2*(D.teams*D.sites)+c.val)=guessedSize N cell c+siteSize N cell c aux := by
  refine ⟨image.published_supplied N cell aux siteID edgeID portID F D original live pp lp net codes fit place low reserve c,
    (published_private_extent pp lp place low reserve c).trans ?_⟩
  exact (owned_words N cell aux siteID edgeID portID F net fit original rest origin profile width words).1 c

/-- At each originally present site ordinal, the published pointer is the
actual start of that site's private program bank in its receiving cell. -/
theorem published_original_siteBase
    (net : Represents N cell aux siteID edgeID portID F x)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (place : (privateLayout frame origin cables cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (rest : Frame σ (Outputs o bits)) (width : bits ≤ w)
    (words : ∀ i : Fin ((cells+(D.entries+cells))+o),
      profile (origin+cables*3+count cables cells D.entries (D.teams*D.sites)+i.val)=
        word w (value fun j => (withPrivateViews F (siteID ∘ original) rest).eval x (.inl (i,j))))
    (i : Fin D.entries) :
    published ((table).livePairs+2*(D.teams*D.sites)+cells+i.val)=
      siteBase N cell (cell (original i)) siteID aux ⟨original i,rfl⟩ := by
  exact (published_after_private_pairs pp lp place low reserve _ (by omega)).trans
    ((owned_words N cell aux siteID edgeID portID F net fit original rest origin profile width words).2.1 i)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostFits
section
/-! # Address space of the actual host cable scatter

Every cable-table read, including a padded sparse row, lies below the
receiving-cell banks. The native physical-source readback places live bit
sources below the vertex directory. The external bit intervals lie wholly
inside receiving cells, so no copy can change any read of a later row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open VPVNP.BurstRAM BorderVNP.Cube RoutingISA Packing
open RoutingOutputs

variable (a : CubeArena.Layout) (frame : ℕ) (mem : ℕ → ℕ)

local notation "H" => HostScatter.Layout.fromFrame frame mem

/-- Static public words and table pointers for the physical host copy. -/
structure HostWords : Prop where
  labels : (H).labels = a.publicBase
  alphabet : (H).alphabet = a.alphabet
  ordinals : (H).ordinals = a.ordinalBase
  cells : (H).cells = a.hostDirectory
  pairs : (H).pairs = a.pairDirectory
  blocks : (H).blocks = a.header.blocks
  width : (H).bc = a.h*a.b
  packetWidth : (H).bankWidth = Tally.bankWidth a.n a.b a.h a.K a.s

theorem host_order :
    a.header.header ≤ a.cellBank ∧ a.publicBase+a.cells ≤ a.cellBank ∧
      a.ordinalBase+a.cables ≤ a.cellBank ∧ a.hostDirectory+2*a.cells ≤ a.cellBank ∧
      a.pairDirectory+3*a.alphabet^2 ≤ a.cellBank ∧ a.vertexBase ≤ a.cellBank := by
  obtain ⟨_,cells,owners,pair,host,records,pairBase,_⟩ := a.writer_order
  have group := a.group_order
  have power : a.ordinalBase+a.cables=a.powerBase := rfl
  have later : a.pairBase ≤ a.cellBank := Nat.le_add_right ..
  have vertex : a.vertexBase ≤ a.publicBase := Nat.le_add_right ..
  omega

private theorem metadata_low {origin J : ℕ} (header : Header frame origin a.cables a.cells J mem)
    (before : origin+5*a.cables ≤ a.header.header) (words : HostWords a frame mem)
    (names : ∀ i < (H).count, ∀ side, (H).cell mem i side < a.cells → mem ((H).labels+(H).cell mem i side)<a.alphabet) {i x : ℕ} (hi : i<(H).count) (side : Bool)
    (cells : ∀ s, (H).cell mem i s < a.cells) (read : x ∈ (H).rowReads mem i side) : x < a.cellBank := by
  obtain ⟨hs,labelsEnd,ord,host,pair,_⟩ := host_order a
  have src := cells false
  have dst := cells true
  have own := cells side
  have cable : (H).cables=origin := header.cables
  have count : (H).count=a.cables := header.edges
  have relative : (H).relative=origin+a.cables*3 := header.ends
  have bound : (H).key mem i < a.alphabet^2 := by
    rw [HostScatter.Layout.key,words.alphabet,pow_two]
    have le := Nat.mul_le_mul_right a.alphabet (Nat.succ_le_of_lt (names i hi false src))
    rw [Nat.succ_mul] at le
    exact (Nat.add_lt_add_left (names i hi true dst) _).trans_le le
  have bit : side.toNat ≤ 1 := by cases side <;> decide
  simp only [HostScatter.Layout.rowReads, List.mem_cons,List.not_mem_nil,or_false,
    words.cells,words.labels,words.pairs,words.ordinals,cable,relative] at read
  omega

/-- Every numerical side condition and the full immutable-read separation
of the host scatter follow from the physical layout, bounded real sources
and assigned endpoint intervals. Zero-width sparse rows are included. -/
theorem host_fits_of_arena {origin J w : ℕ} (header : Header frame origin a.cables a.cells J mem)
    (before : origin+5*a.cables ≤ a.header.header) (words : HostWords a frame mem)
    (radix : 0 < a.header.d) (width : 0 < a.h*a.b) (room : a.stop < 2^w)
    (names : ∀ i < (H).count, ∀ side, (H).cell mem i side < a.cells → mem ((H).labels+(H).cell mem i side)<a.alphabet)
    (allCells : 0<a.cells → ∀ i < (H).count, ∀ side, (H).cell mem i side<a.cells)
    (positiveCells : ∀ i < (H).count, ∀ side, (H).width mem i ≠ 0 → (H).cell mem i side<a.cells)
    (bank : ∀ c < a.cells, mem (a.hostDirectory+2*c+1)=a.cellBank+c*a.cellStride)
    (slots : ∀ i < (H).count, ∀ side, (H).Owned mem i side →
      mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ a.cellStride)
    (ordinals : ∀ i < (H).count, ∀ side, (H).Owned mem i side →
      mem ((H).ordinals+i)+(H).width mem i ≤ a.header.blocks*(a.h*a.b))
    (bits : ∀ i < (H).count, ∀ side, (H).Owned mem i side → ∀ j < (H).width mem i, (H).source mem i side j < a.vertexBase) :
    (H).Fits w mem := by
  obtain ⟨secondary,_,_,host,_,vertex⟩ := host_order a
  have bankTop : a.cellBank ≤ a.stop := Nat.le_add_right ..
  have cnt : (H).count = a.cables := header.edges
  have cable : (H).cables = origin := header.cables
  have posBank : 0<Tally.bankWidth a.n a.b a.h a.K a.s := by
    have digit := (Tally.demandOffset_range (K:=a.K) ((0 : Vertex a.n),false) (⟨0,width⟩ : Fin (a.h*a.b))).2
    unfold Tally.bankWidth
    omega
  have stride := (Padding.physicalRoom_of_arena a frame 0 0 radix room).stride
  have dest := host_dest a frame mem words.cells bank
    (fun i hi side owned => ⟨positiveCells i hi side owned.1,slots i hi side owned⟩)
  refine ⟨⟨words.width ▸ width,words.packetWidth ▸ posBank⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · omega
  · omega
  · intro i hi side nz _
    have bound := positiveCells i hi side nz
    rw [words.cells]; omega
  · intro i hi side owns x read
    exact ((metadata_low a frame mem header before words names hi side
      (fun s => positiveCells i hi s owns.1) read).trans_le bankTop).trans room
  · intro i hi side owns j hj
    exact ((bits i hi side owns j hj).trans_le (vertex.trans bankTop)).trans room
  · simpa only [words.blocks,words.width] using stride
  · simpa only [words.blocks,words.width] using ordinals
  · intro i hi side own
    exact (dest i hi side own).2.trans room.le
  · intro i hi side owns x input
    have positive := Nat.zero_lt_of_lt (positiveCells i hi side owns.1)
    obtain ⟨k,hk,s,metadata | ⟨live,j,hj,rfl⟩⟩ := input
    · exact .inl ((metadata_low a frame mem header before words names hk s (allCells positive k hk) metadata).trans_le (dest i hi side owns).1)
    · exact .inl ((bits k hk s live j hj).trans_le (vertex.trans (dest i hi side owns).1))

end FiniteEvaluator.CubeAllocation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostReady
section
/-! # Executable host-copy bounds from the authenticated physical tables

The original sparse circuit headers, genuine directed-interval image and
published cell directory together justify the host pass. This proves the
word width and nonaliasing properties used by the native instruction
sequence on the post-ownership word memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open BorderVNP.Cube BorderVNP.Crossing Physical NativeIntervals HostAddress
open RoutingISA Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs VPVNP.MotifBase

variable (a : CubeArena.Layout) (frame : ℕ) (mem : ℕ → ℕ)
local notation "H" => HostScatter.Layout.fromFrame frame mem

variable {D v n d k w geometryBits J A origin m : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin a.cells) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin v) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin n)
variable (F : Fields v a.cables n a.cells d k geometryBits σ) {x : σ → Bool} {old : Fin J → Fin v} {ports : Fin A → Fin n}
variable {il : NativeIntervals.Layout} {previous dir : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin m ↪o Fin il.count} {label : Fin a.cells → Label (a.n+1) a.header.d} {hz : a.header.d^(a.n+1)=il.alphabet}
variable (data : HostScatter.ResidentRows (HostScatter.Layout.fromFrame frame mem) il previous dir mem a.n a.header.d a.header.blocks a.b a.h a.K a.s)
variable (rows : PhysicalRows N cell il previous ord row Fin.valEmbedding label (productCode a.n a.header.d il.alphabet hz))
variable (interval : il.Image previous il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ a.header.blocks*(a.h*a.b))

include data rows in
omit [Fintype P] in
private theorem label_fit (i : ℕ) (hi : i < (H).count) (side : Bool) (hc : (H).cell mem i side < a.cells) :
    mem ((H).labels+(H).cell mem i side) < a.alphabet := by
  let j : Fin il.count := ⟨i,data.count ▸ hi⟩
  let c : Fin a.cells := ⟨(H).cell mem i side,hc⟩
  have lookup : previous (il.labels+(H).cell mem i side)=(productCode a.n a.header.d il.alphabet hz (label c)).val :=
    rows.labels c
  exact ((data.labels j side).trans lookup).trans_lt ((productCode a.n a.header.d il.alphabet hz (label c)).isLt.trans_eq hz.symm)

omit [Fintype P] in
/-- The canonical padding or internal row of the geometry producer has both
cell words zero. Thus even the unexecuted metadata read addresses in the
host's immutable input predicate stay in the directory when there is a cell. -/
theorem host_zero_cells {geometry : ℕ → ℕ}
    (header : Header frame origin a.cables a.cells J mem) (image : Image F old ports x origin geometry)
    (readGeo : ∀ z, origin ≤ z → z < origin+5*a.cables → mem z=geometry z)
    (i : ℕ) (hi : i < (H).count) (zero : (H).width mem i=0) : ∀ side, (H).cell mem i side=0 := by
  let j : Fin a.cables := ⟨i,header.edges ▸ hi⟩
  have col (u : Fin 3) : mem ((H).cables+3*i+u.val) = CableTriples.get (CableTriples.row F x j) u := by
    have base : (H).cables=origin := header.cables
    have hi := j.isLt
    have hu := u.isLt
    change i < a.cables at hi
    rw [base,Nat.mul_comm 3 i,readGeo _ (by omega) (by omega)]
    exact image.cable j u
  have width : (CableTriples.row F x j).width=0 := (col 2).symm.trans zero
  have blank : CableTriples.row F x j=⟨0,0,0⟩ := by
    simp only [CableTriples.row] at width ⊢
    split
    · rfl
    · rename_i h
      rw [ite_eq_right h] at width
      exact (h (.inr width)).elim
  intro side
  cases side with
  | false => exact (col 0).trans (congrArg (fun c => CableTriples.get c 0) blank)
  | true => exact (col 1).trans (congrArg (fun c => CableTriples.get c 1) blank)

include data rows interval cap in
/-- The actual copied cable slots supply both divisor and source bounds.
The retained scalar cable columns justify all receiving intervals, and the
native cell directory gives the start address of every one of them. -/
theorem host_fits_of_publication (rep : Represents N cell aux siteID edgeID portID F x)
    (codes : ∀ c, (F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^geometryBits)
    (supplyRoom : ∀ c, suppliedSize N cell c ≤ a.cellStride) {geometry : ℕ → ℕ}
    (header : Header frame origin a.cables a.cells J mem) (image : Image F old ports x origin geometry)
    (readGeo : ∀ z, origin ≤ z → z < origin+5*a.cables → mem z=geometry z)
    (before : origin+5*a.cables ≤ a.header.header) (words : HostWords a frame mem)
    (packet : (H).packets=a.header.packetBase) (single : (H).singles=a.singleBank)
    (radix : 0<a.header.d) (width : 0<a.h*a.b) (room : a.stop < 2^w)
    {controls teams : ℕ} (axis : Fin (a.n+1)) {initial scheduled written : ℕ → ℕ}
    (directory : CubeArena.DirectoryImage a frame controls axis teams initial scheduled written)
    (keepBank : ∀ c<a.cells, mem (a.hostDirectory+c*2+1) = written (a.hostDirectory+c*2+1)) :
    (H).Fits w mem := by
  have ends := host_ends_positive a frame mem N cell aux siteID edgeID portID F rep codes fieldRoom supplyRoom header image readGeo
  have allCells (pos : 0<a.cells) (i : ℕ) (hi : i < (H).count) (side : Bool) : (H).cell mem i side<a.cells := by
    by_cases nz : (H).width mem i=0
    · rw [host_zero_cells a frame mem F header image readGeo i hi nz side]; exact pos
    · exact (ends i hi side nz).1
  have bank (c : ℕ) (hc : c < a.cells) : mem (a.hostDirectory+2*c+1)=a.cellBank+c*a.cellStride := by
    rw [Nat.mul_comm 2 c,keepBank c hc]
    exact (directory.hostRows c hc).2
  exact host_fits_of_arena a frame mem header before words radix width room (label_fit a frame mem N cell data rows)
    allCells (fun i hi side nz => (ends i hi side nz).1) bank (fun i hi side own => (ends i hi side own.1).2)
    (fun i hi side own => by simpa only [words.blocks,words.width] using host_ordinal a data rows interval cap i hi side own)
    (host_source a data rows interval cap packet single)

end FiniteEvaluator.CubeAllocation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPaddingField
section
/-! # The native padding guard and the actual finite-field term

The completed group scans expose both physical end words of every unused
slot. The native padding caches use the same occupied intervals as the
selected sparse geometry. Their joint validity is therefore the exact pin
test in the field contraction term.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally Padding.Banks
open NativeIntervals RoutingISA VPVNP.BurstRAM
open scoped Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)
variable {interval : NativeIntervals.Layout} {before dir : ℕ → ℕ}
variable {row : Fin L.count ↪o Fin interval.count} {cells : L.Cell ↪ ℕ}
variable {hz : L.alphabet^(L.dimension+1)=interval.alphabet}
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "owner" => V.owners R (Sigma.fst (Prod.fst raw))

/-- On the actual routed assignment, all native padding passes return exactly
when both ends of every unused packed slot have the required zero bit. -/
theorem padding_valid_iff
    (physical : PhysicalRows N L.cell interval before L.order row cells L.label
      (productCode L.dimension L.alphabet interval.alphabet hz))
    (widths : interval.Image before interval.count dir) (pub : Fin (R+1) → Arg → Word w)
    (out : Fin (R+1) → Memory w) (hw : 0<w)
    (views : ∀ t (x : View L.dimension L.alphabet L.blocks (L.copies*L.bitWidth)),
      owner (x.row axis).1=t →
        let l := Padding.Layout.fromFrame (pub t 0).val (readings (out t))
        (V.bankData R raw l.packets l.singles).Holds (out t) x)
    (headers : ∀ t, Padding.TailHeader axis owner Fin.valEmbedding t
      (Padding.Layout.fromFrame (pub t 0).val (readings (out t))) (readings (out t))
      (fun j => dir (interval.widths+j)) L.blocks L.bitWidth L.copies L.alternatives L.supply) :
    (∀ t, (Padding.Layout.fromFrame (pub t 0).val (readings (out t))).Valid (readings (out t))) ↔
      FieldSiteDirectory.pinsPass L (V.owners R) raw.1 := by
  let l (t : Fin (R+1)) := Padding.Layout.fromFrame (pub t 0).val (readings (out t))
  let A := V.bankData R raw 0 0
  have endWords := A.endBanks_of_views hw owner (fun t => (l t).packets) (fun t => (l t).singles) out views
  have result := Padding.valid_iff_pins physical widths L.capacity endWords headers
  let z := FieldSiteDirectory.cubeInputs L (V.owners R) raw.1
  have singles : (fun q => A.value q.1.val q.2)=z.1 := funext (V.bank_single R raw 0 0)
  rw [singles] at result
  exact result

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSparseTaskReturns
section
/-! # Native returns from the five public sparse task producers

The fragment emitter and stable sort determine every word of the task
builder's input. The builder publishes the compact task rows, the
supplemental pass patches their descriptors, and the sparse pass writes the
compressed exterior. All five runs use their predecessors' actual words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.SparseTasks

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM
open CellPacket.Supplement

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {s : Bank w} {m : Memory w}

/-- After the finite scalar guesser, the sparse finite evaluator uses the same
five native producers as the signed preparation before typed serialization. -/
theorem prepare_split : prepareSparseTasks = .seq prepareReports SignedPrep.beforeTyped := rfl

/-- Lengths, tables and occupied fragment rows used by the physical task
preparation on the scalar report's returned memory. -/
structure Inputs (pub : Arg → Word w) (m : Memory w) where
  /-- The fragment directory decoded from the public arguments and the returning scalar report memory. -/
  fragments : ScheduleClock.FragmentDirectoryInput pub m
  /-- Layout in which the typed builder publishes the compact task rows. -/
  tasks : TypedTaskBuilder.Layout
  /-- Number of seven-word tasks visited by the supplemental patch pass. -/
  count : ℕ
  /-- Base address of the four-word control records for supplemental descriptor patching. -/
  controls : ℕ
  /-- Supplemental cell descriptor indexed by task ordinal. -/
  merge : ℕ → Batch.Cell
  /-- Layout for the compressed exterior words written after task patching. -/
  exterior : SparseExterior.Layout
  /-- Owned exterior row used to write each task’s sparse input. -/
  owned : ℕ → SparseExterior.Owned

variable (X : Inputs pub m)

/-- Complete output of the fragment producer and its stable per-cell bucket. -/
noncomputable def Inputs.bucketImage : ℕ → ℕ :=
  let f := X.fragments
  let tags := f.layout.bucketTag f.fit f.bucket f.rows f.cells
  let fields := fun i => FragmentRows.fieldValue (f.layout.bucketRow (readings m) f.bucket f.rows i)
  f.bucket.wordImage tags fields (f.layout.image (readings m))

/-- Word RAM of the typed task builder, computed from the preceding bucket output. -/
noncomputable def Inputs.built : Memory w :=
  fun a => word w (X.tasks.published X.bucketImage a)

/-- Physical patched task descriptors immediately before sparse encoding. -/
noncomputable def Inputs.patched : Memory w := Batch.written X.built X.merge X.count

/-- Final word values, including the compressed exterior bits and their two
replacement operands in each seven-word task record. -/
noncomputable def Inputs.image : ℕ → ℕ :=
  SparseExterior.written X.exterior X.owned (readings X.patched) X.exterior.count

/-- Sum of the actual component allowances at the public loop bounds of the
fragment, task, supplemental and exterior writers. -/
noncomputable def Inputs.cost : ℕ :=
  ScheduleClock.fragmentDirectoryTicks X.fragments.layout (readings m) +
    (TypedTaskBuilder.setup.slots+X.tasks.cells*(TypedTaskBuilder.body.slots+1)+2) +
    (17+62*X.count) + (SparseExterior.setup.slots+
      (∑ i ∈ Finset.range X.exterior.count, (X.owned i).charge w)+1)

/-- Physical operands at the three successive computed memories. -/
structure Inputs.Ready : Prop where
  taskFrame : (pub 0).val=X.tasks.frame
  taskFields : X.tasks.Fields X.bucketImage
  taskRoom : X.tasks.Room X.bucketImage w
  supplement : TaskReadback.Launch pub X.tasks X.merge X.count X.controls X.built
  sparseFrame : (pub 0).val=X.exterior.frame
  sparseHeader : X.exterior.control+36<2^w
  sparseLoaded : X.exterior.Loaded (readings X.patched)
  sparseRows : ∀ i < X.exterior.count, (X.owned i).Initial X.exterior i X.patched
  independent : ∀ i < X.exterior.count, ∀ j < i, ∀ a,
    (X.owned i).Source X.exterior i a → (X.owned j).Outside X.exterior j a

/-- One normal execution at each boundary in the actual fixed native suffix. -/
structure Visits (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) where
  /-- Return of the fragment emitter from the original register bank and memory. -/
  rows : Returns FragmentRows.program pub mac s m
  /-- Return of the stable bucket pass on the emitted fragment rows. -/
  bucket : Returns FragmentBucket.program pub mac rows.val.2.1 rows.val.2.2
  /-- Return of the typed task builder on the bucketed fragment directory. -/
  typed : Returns TypedTaskBuilder.program pub mac bucket.val.2.1 bucket.val.2.2
  /-- Return of the supplemental pass that patches the descriptors referenced by the typed tasks. -/
  supplement : Returns Batch.entry pub mac typed.val.2.1 typed.val.2.2
  /-- Return of the exterior writer after supplemental descriptor patching. -/
  exterior : Returns SparseExterior.prepare pub mac supplement.val.2.1 supplement.val.2.2

/-- Chronological concatenation, carrying the actual last registers and RAM. -/
def Visits.join (v : Visits pub mac s m) : Returns SignedPrep.beforeTyped pub mac s m :=
  ⟨(v.rows.val.1++(v.bucket.val.1++(v.typed.val.1++(v.supplement.val.1++v.exterior.val.1))),v.exterior.val.2),
    v.rows.property.seq (v.bucket.property.seq (v.typed.property.seq (v.supplement.property.seq v.exterior.property)))⟩

/-- Exact chronological cost on the five returned event streams. -/
theorem Visits.cost (v : Visits pub mac s m) : traceCost v.join.val.1 =
    traceCost v.rows.val.1+traceCost v.bucket.val.1+traceCost v.typed.val.1+
      traceCost v.supplement.val.1+traceCost v.exterior.val.1 := by
  simp only [Visits.join,Transmission.cost_append]
  omega

/-- The genuine output, chronological cost and empty positive private tape. -/
def Inputs.ReturnImage (r : Returns SignedPrep.beforeTyped pub mac s m) : Prop :=
  TraceOK r.val.1 [] r.val.1.length ∧ traceCost r.val.1 ≤ X.cost ∧ readings r.val.2.2 = X.image

/-- All five actual executions, including the exact stable-bucket memory,
seven-word compact task publication and the physically patched descriptors. -/
theorem run_visits (ready : X.Ready) (mac : TeamOpcode.Macros w 8) (s : Bank w) :
    ∃ v : Visits pub mac s m, readings v.rows.val.2.2=X.fragments.layout.image (readings m) ∧
      readings v.bucket.val.2.2=X.bucketImage ∧ v.typed.val.2.2=X.built ∧
      v.supplement.val.2.2=X.patched ∧ X.ReturnImage v.join := by
  let f := X.fragments
  let tag := f.layout.bucketTag f.fit f.bucket f.rows f.cells
  let field := fun i => FragmentRows.fieldValue (f.layout.bucketRow (readings m) f.bucket f.rows i)
  obtain ⟨e₁,s₁,m₁,run₁,time₁,out₁⟩ := FragmentRows.program_run pub mac s m f.layout f.loaded f.fit
  change readings m₁=f.layout.image (readings m) at out₁
  obtain ⟨e₂,s₂,m₂,run₂,time₂,result⟩ := FragmentBucket.program_runs pub mac s₁ m₁ f.bucket tag field
    (readings pub 0) f.control f.room (out₁ ▸ f.layout.bucket_input f.fit f.bucket f.base f.rows f.cells)
    rfl (out₁ ▸ f.header) f.frame f.controlRoom
  have out₂ : readings m₂=X.bucketImage := (result.memory f.bucket tag field).trans
    (congrArg (f.bucket.wordImage tag field) out₁)
  obtain ⟨e₃,s₃,m₃,run₃,time₃,out₃⟩ := TypedTaskBuilder.program_run pub mac s₂ m₂ X.tasks ready.taskFrame
    (out₂ ▸ ready.taskFields) (out₂ ▸ ready.taskRoom)
  have built : m₃=X.built := by
    funext a
    apply Fin.ext
    have actual := congrFun (out₃.trans (congrArg X.tasks.published out₂)) a
    change (m₃ a).val = _ at actual
    change (m₃ a).val = (word w (X.tasks.published X.bucketImage a)).val
    rw [←actual,word_val _ _ (m₃ a).isLt]
  subst m₃
  have launch := ready.supplement
  obtain ⟨e₄,s₄,run₄,time₄,_,_⟩ := Batch.entry_run (pub:=pub) (mac:=mac) s₃ X.built X.merge f.frame
    launch.pointer launch.len launch.base launch.control launch.taskRoom launch.controlRoom launch.stored launch.apart
  obtain ⟨e₅,s₅,m₅,run₅,time₅,out₅,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) s₄ X.patched
    X.exterior X.owned ready.sparseFrame ready.sparseLoaded (ready.sparseFrame ▸ f.frame)
    ready.sparseHeader ready.sparseRows ready.independent
  let v : Visits pub mac s m := ⟨⟨(_,_,_),run₁⟩,⟨(_,_,_),run₂⟩,⟨(_,_,_),run₃⟩,⟨(_,_,_),run₄⟩,⟨(_,_,_),run₅⟩⟩
  have clean := v.join.property.unsigned_events (by decide)
  refine ⟨v,out₁,out₂,rfl,rfl,⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (clean e he).1,
    fun e he => (clean e he).2⟩,?_,out₅⟩
  rw [v.cost]
  change traceCost e₁+traceCost e₂+traceCost e₃+traceCost e₄+traceCost e₅ ≤ _
  change traceCost e₁ ≤ 256*(2*f.layout.host.count+f.layout.count+1) at time₁
  rw [f.cells,f.rows] at time₂
  unfold Inputs.cost ScheduleClock.fragmentDirectoryTicks
  change _ ≤ 256*(2*f.layout.host.count+f.layout.count+1)+(31+19*f.layout.cells+38*(f.layout.stream (readings m)).length)+_+_+_
  omega

/-- Determinism identifies the chronological trace, registers, and entire RAM
of any two normal returns of these five native stages. -/
theorem return_eq (a b : Returns SignedPrep.beforeTyped pub mac s m) : a=b := by
  obtain ⟨ev,reg,mem⟩ := a.property.unique_of_deterministic (by decide) b.property
  exact Subtype.ext (Prod.ext ev (Prod.ext reg mem))

/-- Exactly one physical suffix return from the genuine prepared report memory. -/
theorem return_unique (ready : X.Ready) (mac : TeamOpcode.Macros w 8) (s : Bank w) :
    ∃! r : Returns SignedPrep.beforeTyped pub mac s m, X.ReturnImage r := by
  obtain ⟨v,_,_,_,_,good⟩ := run_visits X ready mac s
  exact ⟨v.join,good,fun q _ => return_eq q v.join⟩

/-- Every returning sparse finite preparation has the actual computed word
memory and cost at this cut, independently of later private call choices. -/
theorem return_facts (ready : X.Ready) (r : Returns SignedPrep.beforeTyped pub mac s m) : X.ReturnImage r := by
  obtain ⟨q,hq,_⟩ := return_unique X ready mac s
  exact return_eq q r ▸ hq

end FiniteEvaluator.SparseTasks

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSparseTaskMatrices
section
/-! # The genuine report choices of the complete sparse preparation

The scalar-report producer is followed by the actual fragment writer, stable
bucket, typed table, supplemental splice and sparse exterior emitter. Every
fixed legal report matrix determines one full native return. Every native
return recovers its matrix and the final compressed memory of those stages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.SparseTasks

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM
open scoped Classical

variable {w : ℕ} {pub : Arg → Word w} {m : Memory w}
  {l : Reports.Layout} {rows : List Reports.Row}
  (start : Reports.Start pub m l rows) (mac : TeamOpcode.Macros w 8) (s : Bank w)
  (F : Type*) [Fintype F] (fields : l.scalars=Fintype.card F)

local notation "Values" => TaskReadback.Matrices F l.digits rows
local notation "first" => Reports.Start.matrixEquiv start mac s F fields
local notation "before" => SignedPrep.beforeTyped
local notation "join" => seqReturnEquiv prepareReports before pub mac s m

variable (X : ∀ c : TaskReadback.Matrices F l.digits rows,
  Inputs pub ((Reports.Start.matrixEquiv start mac s F fields) c).val.2.2)
  (ready : ∀ c, (X c).Ready)

include X ready in
/-- The actual unique five-stage suffix from the report producer's physical
bank and memory. -/
noncomputable def suffixReturn (c : Values) :
    Returns before pub mac ((first) c).val.2.1 ((first) c).val.2.2 :=
  (return_unique (X c) (ready c) mac ((first) c).val.2.1).exists.choose

include X ready in
/-- Genuine choice matrices are in bijection with all native histories of
the real six-stage field task preparation. -/
noncomputable def matrixReturns : Values ≃ Returns prepareSparseTasks pub mac s m := by
  let forward := fun c : Values => (join) ⟨(first) c,suffixReturn start mac s F fields X ready c⟩
  refine Equiv.ofBijective forward ⟨?_,?_⟩
  · intro c d same
    exact (first).injective (congrArg Sigma.fst ((join).injective same))
  · intro full
    obtain ⟨⟨head,tail⟩,back⟩ := (join).surjective full
    obtain ⟨c,rfl⟩ := (first).surjective head
    exact ⟨c,(congrArg (fun v => (join) ⟨(first) c,v⟩) (return_eq _ tail)).trans back⟩

/-- The entire chronology, exact compressed final image, real middle report
image, signed output, and native charge all belong to this same run. -/
theorem matrixReturns_spec (c : Values) :
    let out := matrixReturns start mac s F fields X ready c
    let head := (first) c
    let tail := suffixReturn start mac s F fields X ready c
    let bs := (TaskReadback.matrixEquiv F l.digits rows (start.bit_length F fields) c).val
    out.val.1=head.val.1++tail.val.1 ∧ out.val.2=tail.val.2 ∧
    TraceOK out.val.1 bs out.val.1.length ∧
    traceCost out.val.1 ≤ Reports.setup.slots+Reports.ticks rows+(X c).cost ∧
    readings head.val.2.2=Reports.image l (Reports.rebit rows bs) (readings m) ∧
    readings out.val.2.2=(X c).image := by
  let head := (first) c
  let tail := suffixReturn start mac s F fields X ready c
  obtain ⟨earlier,upper,report⟩ := start.matrixEquiv_spec mac s F fields c
  obtain ⟨suffix,lower,done⟩ := return_facts (X c) (ready c) tail
  refine ⟨rfl,rfl,?_,?_,report,done⟩
  · change TraceOK (head.val.1++tail.val.1) _ (head.val.1++tail.val.1).length
    simpa only [List.append_nil,List.length_append] using earlier.append suffix
  · change traceCost (head.val.1++tail.val.1) ≤ _
    rw [Transmission.cost_append]
    exact Nat.add_le_add upper lower

/-- At every actual six-stage endpoint the recovered matrix has exactly the
bit-major report written by the guesser at each real owned row. -/
theorem matrixReturns_bits (c : Values) (i : Fin rows.length) :
    let out := matrixReturns start mac s F fields X ready c
    ((Reports.rebit rows (out.val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits=FiniteScalarRounds.stream F (c i) := by
  intro out
  let get (bs : List Bool) := ((Reports.rebit rows bs)[i.val]'(by simp)).bits
  refine (congrArg get (matrixReturns_spec start mac s F fields X ready c).2.2.1.2.1).trans ?_
  exact TaskReadback.matrixEquiv_read F l.digits rows (start.bit_length F fields) c i

end FiniteEvaluator.SparseTasks

end BorderVNP
end Computability
end OAI
end
end
end
