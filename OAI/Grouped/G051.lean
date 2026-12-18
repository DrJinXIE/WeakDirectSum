module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G037
public import OAI.Grouped.G039
public import OAI.Fused.B0376x0
public import OAI.Grouped.G043
public import OAI.Grouped.G048
public import OAI.Grouped.G038
public import OAI.Grouped.G027
public import OAI.Fused.B0358
public import OAI.Grouped.G001
public import OAI.Grouped.G045
public import OAI.Grouped.G035
public import OAI.Grouped.G032
public import OAI.Grouped.G044
public import OAI.Grouped.G030
public import OAI.Grouped.G025
public import OAI.Grouped.G040
public import OAI.Grouped.G033
public import OAI.Grouped.G046
public import OAI.Grouped.G031
public import OAI.Compact.P103
public import OAI.Grouped.G021
public import OAI.Grouped.G047
public import OAI.Fused.B0325
public import OAI.Grouped.G012
public import OAI.Grouped.G042
public import OAI.Fused.W0032
public import OAI.Fused.B0357
public import OAI.Fused.W0057
public import OAI.Grouped.G049
public import OAI.Grouped.G026

@[expose] public section

-- CLEAN MODULE OAI.Compact.P112
section


-- ORIGINAL MODULE OAI.Fused.W0012
section


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSparseInput
section
/-! # The prepared finite field evaluator on actual compressed cell arguments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.CompactMachine RoutingISA.TypedTaskBuilder
open RoutingISA.CellPacket RoutingISA.CellPacket.Supplement
open scoped Classical

variable {Site : Type} {F : Type*} [Fintype F]

/-- The local scalar packer reads the raw report suffix of the physical sparse
field. The signed validator restores the dense mathematical input by its true
global cell ordinal. -/
noncomputable def sparseInputs (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (owned : ℕ → Supplement.Batch.Owned Site)
    (fields : ℕ → SparseExterior.Field) (digits : ℕ → ℕ)
    (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool) : Cells.Inputs F :=
  { inputs l raw owned (fun i => (fields (globalCell l raw i)).prefix) digits claims with
    cells := fun c => { TypedBatch.cellInput (owned (l.before raw c)).placed with external := (fields c).values } }

/-- The metadata retained across the sparse pass, including the actual tail
width at the original dense-bank header and the true call owner. -/
def SparseMetaOutside (l : TypedTaskBuilder.Layout) (sl : SparseExterior.Layout) (rows : ℕ → SparseExterior.Owned) : Prop :=
  ∀ j < sl.count,
    (∀ k < 112, (rows j).Outside sl j (l.frame+k)) ∧
    (∀ k < 8, (rows j).Outside sl j (l.control+k)) ∧
    (∀ k < l.cells, (rows j).Outside sl j (l.tails+k) ∧ (rows j).Outside sl j (l.call k))

/-- The real sparse pass publishes the typed row's encoded pointer and length.
The original scalar metadata and the protected patched descriptors suffice,
including when the logical supplied bank contains unoccupied positions. -/
theorem sparsePrepared {w n : ℕ} (pub : Arg → Word w) (m mt : Memory w)
    (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (src : ℕ → Supplement.Batch.Owned Site)
    (sl : SparseExterior.Layout) (os : ℕ → SparseExterior.Owned) (fields : ℕ → SparseExterior.Field)
    (digits : ℕ → ℕ) (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool)
    (ptr : (pub 0).val=l.frame) (frame : l.Fields (readings m)) (width : (m (l.frame+30)).val=w)
    (num : (m (l.frame+90)).val=l.before raw l.cells) (count : sl.count=l.before raw l.cells)
    (tasks : sl.tasks=l.tasks) (post : readings mt=SparseExterior.written sl os (readings m) sl.count)
    (safe : SparseExterior.Protected sl os (fun i => (src i).typed)) (apart : SparseMetaOutside l sl os)
    (room : l.Room raw w) (arena : l.Arenas raw w (fun i => (os i).typed sl (src i).typed))
    (control : l.SourceRange l.control 8) (tails : l.SourceRange l.tails l.cells)
    (header : ∀ i < sl.count, (src i).typed.Stored m sl.tasks i)
    (desc : ∀ i < sl.count, WordsAt (readings m) (src i).typed.cell.descriptorBase (descriptors (src i).typed.cell.chunks))
    (chunks : ∀ i < sl.count, ∀ c ∈ (src i).typed.cell.chunks, c.Stored (readings m))
    (owner : ∀ c < l.cells, (m (l.call c)).val=l.owner raw c)
    (call : ∀ i < sl.count, (src i).callRow=l.call (globalCell l raw i))
    (zero : ∀ i < sl.count, (src i).extra=[])
    (field : ∀ i < sl.count, (os i).field=fields (globalCell l raw i))
    (data : ∀ i < sl.count, (fields (globalCell l raw i)).tail=FiniteScalarRounds.stream F (claims i))
    (tail : ∀ i < sl.count, (m (l.tails+globalCell l raw i)).val=(FiniteScalarRounds.stream F (claims i)).length)
    (scalar : ∀ i < sl.count, 2*digits i*Fintype.card F < nativeClock n)
    (cap : ∀ i < sl.count, (((os i).typed sl (src i).typed).cell.burst w).length ≤ TeamScales.width n (1/2))
    (legal : ∀ i < sl.count, (src i).placed.directory.ProfileWidths ∧
      SparseExterior.clock w (src i).placed.directory (src i).placed.privateWires (os i).field ≤ n^25) :
    let rows := fun i => (os i).supplemental sl (src i)
    Cells.Prepared (sparseInputs l raw rows fields digits claims) pub mt n (.sparse fields) := by
  intro rows
  have keep (a : ℕ) (h : ∀ j < sl.count, (os j).Outside sl j a) : readings mt a=readings m a := by
    rw [post]; exact SparseExterior.written_preserve sl os (readings m) (i:=0) (Nat.zero_le _) _ (fun j _ hj => h j hj)
  have outer (j : ℕ) (hj : j<112) := keep (l.frame+j) (fun i hi => (apart i hi).1 j hj)
  have inner (j : ℕ) (hj : j<8) := keep (l.control+j) (fun i hi => (apart i hi).2.1 j hj)
  have live : l.Fields (readings mt) := by
    constructor
    · obtain ⟨a,b,c,d,e,f,g,h⟩ := frame.outer
      exact ⟨(outer 0 (by decide)).trans a,(outer 7 (by decide)).trans b,(outer 14 (by decide)).trans c,
        (outer 15 (by decide)).trans d,(outer 72 (by decide)).trans e,(outer 87 (by decide)).trans f,
        (outer 89 (by decide)).trans g,(outer 92 (by decide)).trans h⟩
    · obtain ⟨a,b,c,d,e,f,g,h⟩ := frame.header
      exact ⟨(inner 0 (by decide)).trans a,(inner 1 (by decide)).trans b,(inner 2 (by decide)).trans c,
        (inner 3 (by decide)).trans d,(inner 4 (by decide)).trans e,(inner 5 (by decide)).trans f,
        (inner 6 (by decide)).trans g,(inner 7 (by decide)).trans h⟩
  have dispatch : CellDispatch.Frame.ofMemory pub mt=⟨l.team,l.calls,l.cells⟩ := by
    unfold CellDispatch.Frame.ofMemory; rw [ptr]
    congr 1
    · exact live.outer.1
    · exact live.outer.2.2.1
    · exact live.outer.2.2.2.1
  have address (i : ℕ) : (CellDispatch.Frame.ofMemory pub mt).address i=l.call i := by
    rw [dispatch]; simp [CellDispatch.Frame.address,TypedTaskBuilder.Layout.call,Nat.mul_comm,Nat.add_comm]
  have rank (c : ℕ) (hc : c < (CellDispatch.Frame.ofMemory pub mt).count)
      (hm : (mt ((CellDispatch.Frame.ofMemory pub mt).address c)).val=(CellDispatch.Frame.ofMemory pub mt).team) :
      l.before raw c<sl.count ∧ globalCell l raw (l.before raw c)=c := by
    rw [address,dispatch] at hm
    rw [dispatch] at hc
    have chosen : l.owner raw c=l.team :=
      (owner c hc).symm.trans ((keep _ (fun j hj => ((apart j hj).2.2 c hc).2)).symm.trans hm)
    exact ⟨count ▸ l.before_strict raw hc chosen,global_at l raw hc chosen⟩
  have stored (i : ℕ) (hi : i<sl.count) := SparseExterior.stored_after sl os (fun j => (src j).typed) m mt post safe
    i hi (header i hi) (desc i hi) (chunks i hi)
  have owned (i : ℕ) (hi : i<l.before raw l.cells) : i<sl.count := count ▸ hi
  refine ⟨ptr,live,(outer 30 (by decide)).trans width,(outer 90 (by decide)).trans num,
    room,arena,control,tails,fun _ _ => rfl,?_,?_,?_,?_,fun _ _ => rfl,?_,?_,?_⟩
  · intro i hi
    exact tasks ▸ (stored i (owned i hi)).1
  · intro i hi
    exact (stored i (owned i hi)).2
  · intro i hi
    change (os i).field.bytes=(fields (globalCell l raw i)).prefix++FiniteScalarRounds.stream F (claims i)
    rw [field i (owned i hi),SparseExterior.Field.bytes_eq,data i (owned i hi)]
  · intro i hi
    have bound := (global_spec l raw hi).1
    exact (keep _ (fun j hj => ((apart j hj).2.2 _ bound).1)).trans (tail i (owned i hi))
  · intro i hi; exact scalar i (owned i hi)
  · refine ⟨?_,fun i hi => cap i (owned i hi)⟩
    intro c hc hm
    obtain ⟨hi,e⟩ := rank c hc hm
    let i := l.before raw c
    have index : i < l.before raw l.cells := count ▸ hi
    refine ⟨i,index,(call i hi).trans ((congrArg l.call e).trans (address c).symm),?_⟩
    change (Supplement.task (src i).layout ((os i).placed sl (src i).placed) (src i).geometry (src i).extra).payload =
      CellSparse.Packet.input (src i).placed.directory (src i).placed.privateWires (fields c).bytes
    rw [Supplement.payload_eq,zero i hi,List.append_nil]
    change CellSparse.Packet.input _ _ (os i).field.bytes=_
    rw [field i hi,e]
    rfl
  · intro c hc hm
    obtain ⟨hi,e⟩ := rank c hc hm
    let i := l.before raw c
    have valid := legal i hi
    rw [field i hi,e] at valid
    exact ⟨valid.1,valid.2,rfl⟩

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedNativeDemandDestination
section
/-! # Both placement words at each original opaque descriptor or live field -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Directory Directory.PrivateBank
open scoped Classical

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)

/-- Each real prefix computes the same opaque or live destination as the signed
history, including a key with no occupied transmitted bits. -/
theorem placed_destination {s d k w word : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (F : Fields s ne np C d k w σ) (x : σ → Bool) (head origin : ℕ) (before after : ℕ → ℕ)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (width : ∀ p, bits (live p) = dir.block)
    (img : Image F (siteID ∘ old) (portID ∘ live ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout head origin ne C dir.entries dir.description gap).Image before dir.entries after)
    (room : (privateLayout head origin ne C dir.entries dir.description gap).Fits word before) (z : dir.DestinationKey) :
    let t := destination N cell edgeID portID dir old live gap z
    dir.keyPlacement (ISA.placement after (bases origin ne C dir.entries).privatePairs)
      (ISA.placement after (bases origin ne C dir.entries).livePairs) z = (t.1.val,t.2) := by
  let run₀ := img.networkPlacement N cell aux siteID edgeID portID F net code fit dir old live width
    head origin gap before after run room
  cases z with
  | inl j => exact run₀.entry (.inl j)
  | inr j => exact run₀.entry (.inr j)

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedNativeDemandBundleHeader
section
/-! # Header addresses at an original's attained native private placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Diagonal.ExternalSew CellAddresses CellAddressPhysical CellAddressCircuit BottomReports RoutingISA
open VPVNP.VerifierNetwork
open scoped Classical

variable {D C m n s d k w J : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (sid : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : P ↪ Fin n) (dir : Directory.Layout)
    (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
    {σ : Type} [Fintype σ] (F : Fields s m n C d k w σ) (x : σ → Bool)
    (net : Represents N cell aux sid edge port F x) (code : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)

include net code fit in
/-- The public geometry header uses the very receiving-bank and local work
offset of the original that occurs in the native demand directory. -/
theorem placed_bundle_header (head origin recv bank stride logicalWord : ℕ)
    (before placed after : ℕ → ℕ) (shape : Fin dir.entries → BundleSort.Shape)
    (width : ∀ p, bits (live p) = dir.block)
    (image : Image F (sid ∘ old) (port ∘ live ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout head origin m C dir.entries dir.description gap).Image before dir.entries placed)
    (room : (privateLayout head origin m C dir.entries dir.description gap).Fits logicalWord before)
    (keep : ∀ i : Fin dir.entries, let raw := (bases origin m C dir.entries).privatePairs
      after (raw+2*i.val)=placed (raw+2*i.val) ∧ after (raw+2*i.val+1)=placed (raw+2*i.val+1))
    (banks : ∀ c : Fin C, after (recv+2*c.val+1)=bank+c.val*stride) (j : Fin dir.entries) :
    let l := privateLayout head origin m C dir.entries dir.description gap
    let sh := shape j
    let slot := bank+(cell (old j)).val*stride+(destination N cell edge port dir old live gap (.inl j)).2
    let base := siteBase N cell (cell (old j)) sid aux ⟨old j,rfl⟩
    geometryHeader (Retains.id N) sid F (x:=x) l after recv old j sh.copies sh.fine sh.incoming sh.cap =
      sh.header slot base := by
  intro l sh slot base
  have placement := placed_destination N cell edge port dir old live gap aux sid F x head origin before placed
    net code fit width image run room (.inl j)
  let raw := (bases origin m C dir.entries).privatePairs
  have coords : (placed (raw+j.val*2),placed (raw+j.val*2+1))=
      ((cell (old j)).val,(destination N cell edge port dir old live gap (.inl j)).2) := placement
  rw [Nat.mul_comm j.val 2] at coords
  have hi : after (raw+2*j.val)=(cell (old j)).val := (keep j).1.trans (congrArg Prod.fst coords)
  have lo : after (raw+2*j.val+1)=(destination N cell edge port dir old live gap (.inl j)).2 :=
    (keep j).2.trans (congrArg Prod.snd coords)
  have address : (geometryHeader (Retains.id N) sid F (x:=x) l after recv old j sh.copies sh.fine sh.incoming sh.cap).siteSlot=slot := by
    change after (recv+2*after (raw+2*j.val)+1)+after (raw+2*j.val+1)=_
    rw [hi,lo,banks]
  have offset := geometry_base (Retains.id N) cell aux sid edge port F net fit l after recv old j
    sh.copies sh.fine sh.incoming sh.cap
  exact congrArg₂ sh.header address offset

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputsPlacement
section
/-! # The true one-copy private placement supplies each allocated scanner site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA Packing.BottomReports Packing.BundleDirectory

/-- The site intervals follow from the actual slot writes of the private placement pass.
The original supplied count and fixed report gap precede the cumulative private string
volume of this cell, including descriptions with identical six-word headers. -/
theorem siteIntervals_of_placement {w : ℕ} {l : ReportLayout} (cs : List (ReportCell l))
    (place : PrivatePlacement.Layout) (before placed : ℕ → ℕ) (img : place.Image before place.entries placed)
    (fit : place.Fits w before) (receive stride : ℕ) {C : ℕ}
    (owner : Fin place.entries → Fin C) (src : Fin place.entries → ReportBundle)
    (owns : ∀ j, place.owner before j.val=(owner j).val)
    (grouped : ∀ c∈cs, c.bundles=(sourceRows owner c.number).map src)
    (physical : ∀ j, (src j).header.siteSlot =
      placed (receive+2*placed (place.raw+2*j.val)+1)+placed (place.raw+2*j.val+1))
    (banks : ∀ c∈cs, c.external=placed (receive+2*c.number+1) ∧ c.supplied=before (place.supplied+c.number))
    (tailGap : ∀ c∈cs, c.tailWidth ≤ place.gap)
    (volume : ∀ c∈cs, c.supplied+place.gap+placed (place.scratch+c.number) ≤ stride) :
    SiteIntervals cs place.desc stride := by
  intro c hc b hb
  rw [grouped c hc,List.mem_map] at hb
  obtain ⟨j,hj,rfl⟩ := hb
  have realOwner := (owns j).trans (mem_sourceRows.mp hj)
  have hn : c.number < place.cells := realOwner ▸ fit.owners j.val j.isLt
  have addr := physical j
  rw [img.owner_eq fit j.isLt,img.slots _ j.isLt,realOwner] at addr
  obtain ⟨bank,supplied⟩ := banks c hc
  rw [←bank,←supplied] at addr
  let cnt := fun i => PrivatePlacement.prefixCounts (place.owner before) place.desc i c.number
  have mono : Monotone cnt := monotone_nat_of_le_succ fun i => by
    simp [cnt,PrivatePlacement.prefixCounts,Finset.sum_range_succ]
  have succ : cnt (j.val+1)=cnt j.val+place.desc := by simp [cnt,PrivatePlacement.prefixCounts,Finset.sum_range_succ,realOwner]
  have bound := mono j.isLt
  rw [succ] at bound
  have total := img.counters c.number hn
  change placed (place.scratch+c.number)=cnt place.entries at total
  change (src j).header.siteSlot=c.external+(c.supplied+place.gap+cnt j.val) at addr
  have gap := tailGap c hc
  have endAddr := volume c hc
  omega

/-- A physical bottom bundle, including the padded grid's reportBundle, has the
native private-row arithmetic bounds from its actual original marked sources and
reserved one-copy lane capacity. -/
theorem physicalBundle_siteRoom (h : BundleHeader) (body original : List CellSparse.Factor) (bank : ℕ → Bool)
    (l : ReportLayout) (w description : ℕ)
    (bodyRoom : (CellSparse.Packet.Source.boxBody body).length ≤ l.bodyCap)
    (descriptionRoom : l.fieldWidth+l.bodyCap+(TallySidecar.bits l.fieldWidth (positions h.orig original)).length ≤ description)
    (values : TallySidecar.Fits l.fieldWidth (positions h.orig original))
    (capacity : count original ≤ h.cap) (endAddr : h.boxBase+(h.orig+h.cap)<2^w) :
    (physicalBundle h body original bank).SiteRoom l w description := by
  refine ⟨bodyRoom,descriptionRoom,values,?_,?_,?_⟩
  · simpa only [physicalBundle,positions_length] using capacity
  · simp only [physicalBundle,positions_length]
    omega
  · intro i hi
    change i < (positions h.orig original).length at hi
    have hcount : i<count original := (positions_length h.orig original) ▸ hi
    have entry := congrArg (fun xs : List ℕ => xs[i]?) (positions_ranks h.orig original)
    have hg : i < (List.range' h.orig (count original)).length := by simpa using hcount
    simp only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hg,Option.map_some,
      Option.some.injEq,List.getElem_range'] at entry
    simp only [ReportBundle.relative,physicalBundle,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,entry]
    omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCableOrderCast
section
/-! # Reindexing the padded sparse cable directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical

variable {D C ne ne' : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (he : ne=ne')

/-- Transporting the length of the ambient sparse cable table preserves
the order of the occupied crossing edges. -/
theorem cableOrder_cast :
    cableOrder N cell (edge.trans (finCongr he).toEmbedding) = cableOrder N cell edge := by
  subst ne'
  rfl

/-- On the transported table each live bit occupies its original directed
packet slot, including its ordinal within the cable. -/
theorem packedSlotEmbedding_cast_cables {n d : ℕ} (labels : Fin C → Label (n+1) d) (blocks bc : ℕ)
    (pack : ∀ u, load (cablePair (cableOrder N cell edge) (crossSrc N cell) (crossDst N cell) labels)
      (crossWidth N cell ∘ (cableOrder N cell edge).symm) u ≤ blocks*bc)
    (pack' : ∀ u, load (cablePair (cableOrder N cell (edge.trans (finCongr he).toEmbedding))
      (crossSrc N cell) (crossDst N cell) labels)
      (crossWidth N cell ∘ (cableOrder N cell (edge.trans (finCongr he).toEmbedding)).symm) u ≤ blocks*bc) :
    packedSlotEmbedding N cell (cableOrder N cell (edge.trans (finCongr he).toEmbedding)) labels blocks bc pack' =
      packedSlotEmbedding N cell (cableOrder N cell edge) labels blocks bc pack := by
  subst ne'
  rfl

variable [Fintype P] {np : ℕ} (port : P ↪ Fin np) (dir : Directory.Layout)
    (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
    (bounds : dir.DestinationBounds)

/-- Every native destination key retains both its receiving cell and its
slab address under a transport of the padded cable count. -/
theorem destination_cast_cables :
    destination N cell (edge.trans (finCongr he).toEmbedding) port dir old live gap =
      destination N cell edge port dir old live gap := by
  subst ne'
  rfl

local notation3 (prettyPrint := false) "demand[" e "]" => rows N cell e port dir old live gap
local notation3 (prettyPrint := false) "labels[" e "," n "," d "," hd "]" =>
  meanPackedLabel N cell (receiver N cell e port dir old live gap bounds)
    (fun i : Fin (demand[e]).length => (demand[e])[i.val].width) (List.finRange C) n d hd

/-- The selected product labels use the genuine occupied demand widths and
receiver cells. Reindexing the padded cable interval fixes that entire choice. -/
theorem meanPackedLabel_cast_cables (n d : ℕ) (hd : 0<d) :
    labels[edge.trans (finCongr he).toEmbedding,n,d,hd] = labels[edge,n,d,hd] := by
  subst ne'
  rfl

local notation3 (prettyPrint := false) "ordered[" e "]" => cableOrder N cell e
local notation3 (prettyPrint := false) "bins[" e "," n "," d "," hd "]" =>
  cablePair (ordered[e]) (crossSrc N cell) (crossDst N cell) labels[e,n,d,hd]
local notation3 (prettyPrint := false) "castEdge" => edge.trans (finCongr he).toEmbedding

/-- The true demand labels on the transported table have the original
capacity and send every occupied bit to the prescribed target slot. -/
theorem existsOpenedSlot_cast_cables (n d : ℕ) (hd : 0 < d) (blocks bc : ℕ)
    (target : LiveBit N cell ↪ Slot n d blocks bc)
    (pack : ∀ j, load bins[edge,n,d,hd] (crossWidth N cell ∘ (ordered[edge]).symm) j ≤ blocks*bc)
    (same : packedSlotEmbedding N cell (ordered[edge]) labels[edge,n,d,hd] blocks bc pack = target) :
    ∃ pack' : ∀ j, load bins[castEdge,n,d,hd] (crossWidth N cell ∘ (ordered[castEdge]).symm) j ≤ blocks*bc,
      packedSlotEmbedding N cell (ordered[castEdge]) labels[castEdge,n,d,hd] blocks bc pack' = target := by
  subst ne'
  exact ⟨pack,same⟩

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFundedWriterCableIndex
section
/-! # Cable indices in the funded writer's native table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical

/-- Casting the entire cable-name table agrees with reindexing each named edge. -/
theorem fundedCableCast_eq {m m' : ℕ} {E : Type*} (same : m = m') (edges : E ↪ Fin m) :
    cast (congrArg (fun count => E ↪ Fin count) same) edges =
      edges.trans (finCongr same).toEmbedding := by
  subst m'
  rfl

/-- The edge in a reindexed cable rectangle has its original numerical name. -/
theorem fundedCableName_val {m m' : ℕ} {E : Type*} (same : m = m')
    (edges : E ↪ Fin m) (e : E) :
    ((edges.trans (finCongr same).toEmbedding) e).val = (edges e).val := rfl

/-- The native geometry, cell numbers, wire bound and routing image use the
same cells and ports when the planner reindexes the cable rows. -/
theorem fundedWriterCableIndex {D s m m' n C d k b J A : ℕ}
    {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ} {N : Network D P bits}
    {cell : N.Site → Fin C} {aux : N.Site → ℕ} {sites : N.Site ↪ Fin s}
    {edges : N.Edge ↪ Fin m} {ports : P ↪ Fin n} {F : Fields s m n C d k b σ}
    {x : σ → Bool} {old : Fin J → Fin s} {live : Fin A → Fin n} {origin : ℕ} {ram : ℕ → ℕ}
    (same : m = m') (net : Represents N cell aux sites edges ports F x)
    (ids : ∀ c, (F.cells c).val = c.val)
    (width : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^b)
    (image : Image F old live x origin ram) :
    let fields := cast (congrArg (fun count => Fields s count n C d k b σ) same) F
    Represents N cell aux sites (edges.trans (finCongr same).toEmbedding) ports fields x ∧
      (∀ c, (fields.cells c).val = c.val) ∧
      (∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^b) ∧
      Image fields old live x origin ram := by
  subst m'
  exact ⟨net, ids, width, image⟩

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedNativeDemandCableCast
section
/-! # Reindexing the private and live placement tables of native demands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing

variable {D C ne ne' np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (he : ne = ne') (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ)

/-- The entire native table of original descriptor placements, including its default
outside the declared entries, is invariant under reindexing the cable rectangle. -/
theorem privatePair_cast_cables :
    privatePair N cell (edge.trans (finCongr he).toEmbedding) port dir old live gap =
      privatePair N cell edge port dir old live gap := by
  subst ne'
  rfl

/-- The team-major live placement table has the same addresses at every index. -/
theorem livePair_cast_cables :
    livePair N cell (edge.trans (finCongr he).toEmbedding) port dir old live gap =
      livePair N cell edge port dir old live gap := by
  subst ne'
  rfl

/-- The original ordered list of seven-word demand rows, including the widths
that index later claims, survives the cable rectangle cast. -/
theorem rows_cast_cables :
    rows N cell (edge.trans (finCongr he).toEmbedding) port dir old live gap =
      rows N cell edge port dir old live gap := by
  subst ne'
  rfl

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBundleHeaderCableTransport
section
/-! # Transport of the sorted report headers to the allocated cable rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open CellAddressCircuit VPVNP.VerifierNetwork

variable {σ : Type*} [Fintype σ] {s m m' n C d k w J : ℕ}
    {F : Fields s m n C d k w σ}

/-- Reindexing the sparse cable rows preserves the full frame of original
report headers, including every operand supplied to the stable sorter. -/
theorem geometryHeaders_castCables (he : m = m') (old : Fin J → Fin s) (desc : ℕ)
    (cfg : Frame σ (Config C w)) (shape : Fin J → Shape) :
    geometryHeaders (F.castRect rfl he) old desc cfg shape = geometryHeaders F old desc cfg shape := by
  subst m'
  rfl

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0046
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalFundedOwnerReindex
section
/-! # Original ownership on the native report's reindexed cable directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

variable {D C ne ne' np n d blocks K h : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (he : ne=ne')
    (port : P ↪ Fin np) (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ) (bounds : dir.DestinationBounds)

local notation3 (prettyPrint := false) "castEdge" => edge.trans (finCongr he).toEmbedding
local notation3 (prettyPrint := false) "recv[" e "]" => receiver N cell e port dir old live gap bounds
local notation3 (prettyPrint := false) "width[" e "]" => fun i : Fin (rows N cell e port dir old live gap).length =>
  (rows N cell e port dir old live gap)[i.val].width

/-- Reindexing the padded cable rectangle preserves the whole greedy
allocation. Both the incoming volumes and their receiver indices change
together with the dependent row list. -/
theorem greedyOwner_cast_cables (R b s : ℕ) (label : Fin C → Label (n+1) d) :
    greedyOwner (blocks:=blocks) (K:=K) (h:=h) R b s label recv[castEdge] width[castEdge] =
      greedyOwner R b s label recv[edge] width[edge] := by
  subst ne'
  rfl

end Packing.RoutingOutputs.NativeDemands

namespace TeamContraction

open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical _root_.OAI.Computability.BorderVNP.Cube.Scatter _root_.OAI.Computability.BorderVNP.Cube.Scatter.Assignment RoutingISA

/-- Transport the actual recorded route and its host-table read together.
The new assignment has precisely the selectors of the original assignment. -/
theorem reindexIssuedOwner {R w : ℕ} {ar : CubeArena.Layout}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
    {family : TeamRows.Returns (Fin (R+1)) ar w} {raw : Symbols ar.header.d → List Bool}
    {registered native : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) →
      Fin ar.header.d → Fin (R+1)}
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) registered}
    {Cell : Type*} {oldLabel label : Cell → Label (ar.n+1) ar.header.d} {word : Cell → ℕ}
    (owners : registered=native) (labels : oldLabel=label)
    (original : ObservedOwned ar decl group family registered raw q)
    (read : ∀ c, word c=(registered q.1 (oldLabel c (chosen ar.b ar.s q.1))).val) :
    ∃ assigned : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) native,
      assigned.1=q.1 ∧ ObservedOwned ar decl group family native raw assigned ∧
      ∀ c, word c=(native assigned.1 (label c (chosen ar.b ar.s assigned.1))).val := by
  subst native label
  exact ⟨q,rfl,original,read⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReportedFundedOwnership
section
/-! # The original and funded ownership reads on a single routed assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical _root_.OAI.Computability.BorderVNP.Cube.Scatter
open _root_.OAI.Computability.BorderVNP.Cube.Scatter.Assignment RoutingISA

/-- The registered packet's owner and the native owner use the same host
word on the actual selectors. The transported observation retains its
original team family, raw words, and assignment selectors. -/
theorem reportedFundedOwnership {R w : ℕ} {ar : CubeArena.Layout}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
    {family : TeamRows.Returns (Fin (R+1)) ar w} {raw : Symbols ar.header.d → List Bool}
    {semantic original funded : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) →
      Fin ar.header.d → Fin (R+1)}
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) original}
    {selectors : Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h}
    {Cell : Type*} {packetLabel originalLabel : Cell → Label (ar.n+1) ar.header.d}
    (registered : semantic=original) (placed : semantic=funded) (names : packetLabel=originalLabel)
    (observed : ObservedOwned ar decl group family original raw q) (same : q.1=selectors)
    (word : Cell → ℕ) (read : ∀ c, word c=(original q.1 (originalLabel c (chosen ar.b ar.s q.1))).val) :
    (∀ c, word c=(semantic selectors (packetLabel c (chosen ar.b ar.s selectors))).val) ∧
    ∃ issued : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) funded,
      issued.1=selectors ∧ ObservedOwned ar decl group family funded raw issued ∧
      ∀ c, word c=(funded issued.1 (packetLabel c (chosen ar.b ar.s issued.1))).val := by
  subst selectors semantic originalLabel
  exact ⟨read,reindexIssuedOwner placed rfl observed read⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedOuterReplay
section
/-! # Tagged local replay on a full assigned outer geometry state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedOuterReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open scoped BigOperators Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m exp start T t : ℕ} [NeZero D] {K E Team Param Gadget P : Type}
  [Field K] [Field E] [Fintype Team] [Fintype Param] [Fintype P] {bits : P → ℕ}
  {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e}
  {shape : ℕ → Shape} {W V : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (V j)]
  {w : ℕ → ℕ} {good : ∀ j, EnrichedOuter.State S start P bits shape W j → Prop}
  {deep : S.floor+1+S.drop*T ≤ start} {ht : t < T}
  (M : EnrichedOuter.Epoch.{u} deep ht good V w)

/-- Enumerate the nested row-major team labels in this public epoch. -/
noncomputable local instance {n : ℕ} : Fintype (Port (fan S) Team n) := Replay.batchFinite (fan S) Team n

variable (y : e.Entry → E)
  (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
    MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
  (pos : e.Entry → Gadget)

/-- Attach specialized factors to the very branch whose pin array, record directory
and histogram the installed public circuit returns. -/
noncomputable def emit (c : Fin (fan S) → Admissible good t)
    (tags : ∀ i, Tracked (Port (fan S) Team t) Param Gadget exp (c i).val.pack.layout)
    (q : (M.choice c).Index) :
    Tracked (Port (fan S) Team (t+1)) Param Gadget exp ((M.choice c).term q).val.pack.layout := by
  letI : Fintype (Port (fan S) P t) := portFintype
  exact EnrichedSiteReplay.term (M.run c) M.saveNames y hy pos tags q

/-- The product identity for this genuine compiled epoch, on its complete input states
and the exact local output indices of the outer public system. -/
theorem correct (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (c : Fin (fan S) → Admissible good t)
    (tags : ∀ i, Tracked (Port (fan S) Team t) Param Gadget exp (c i).val.pack.layout)
    (x : Ports (width bits (fan S) (t+1))) :
    (∏ i, ((tags i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((emit M y hy pos c tags q).valued values).tensor x := by
  let : Fintype (Port (fan S) P t) := portFintype
  exact EnrichedSiteReplay.sum_terms (M.run c) M.saveNames y hy pos tags values lookup x

end Diagonal.CellEntries.EnrichedOuterReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedTerminal
section
/-! # The complete cross-field tagged sum on the actual enriched geometry machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedOuterReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open scoped BigOperators Classical BorderVNP.Epoch.Cube

attribute [local instance] portFintype

universe u

variable {D m exp start T : ℕ} [NeZero D] {K E Team Param Gadget Hidden P : Type}
  [Field K] [Field E] [Fintype Team] [Fintype Param] [Fintype P] {bits : P → ℕ}
  {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e}
  {shape : ℕ → Shape} {W : ℕ → Type} [∀ j, Fintype (W j)] {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)]
  {w : ℕ → ℕ → ℕ} {good : ∀ j, EnrichedOuter.State S start P bits shape W j → Prop}
  {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{0,u} deep good V w)

/-- Enumerate the nested row-major team labels in this public epoch. -/
noncomputable local instance {n : ℕ} : Fintype (Port (fan S) Team n) := Replay.batchFinite (fan S) Team n

variable (y : e.Entry → E)
  (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
    MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
  (pos : e.Entry → Gadget)

/-- Tag exactly the active full-state machine branches. The dormant levels use
the same empty choice type as the genuine physical geometry program. -/
noncomputable def advance (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget) :
    Outer.Advance (Team := Team) (Param := Param) (Gadget := Gadget) (b := exp)
      (fun _ (a : Admissible good _) => a.val.pack.layout) M.epoch := by
  intro n c tagged
  let f := fun a : Admissible good (n+1) => Tracked (Port (fan S) Team (n+1)) Param Gadget exp a.val.pack.layout
  by_cases hn : n < T
  · exact OAI.Computability.BorderVNP.Diagonal.CellEntries.FactoryReplay.move (V := f) (dite_eq_left hn : M.epoch n c = _).symm (emit (M n hn) y hy pos c tagged)
  · exact OAI.Computability.BorderVNP.Diagonal.CellEntries.FactoryReplay.move (V := f) (dite_eq_right hn : M.epoch n c = _).symm (fun j : Empty => j.elim)

/-- Every active outer step expands the conditioned product on precisely its
actual attained inner program histograms and complete routed successor states. -/
theorem advance_sum (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i) (n : ℕ) (hn : n < T)
    (c : Fin (fan S) → Admissible good n)
    (tagged : ∀ i, Tracked (Port (fan S) Team n) Param Gadget exp (c i).val.pack.layout)
    (x : Ports (width bits (fan S) (n+1))) :
    (∏ i, ((tagged i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((advance M y hy pos n c tagged q).valued values).tensor x := by
  let f := fun a : Admissible good (n+1) => Tracked (Port (fan S) Team (n+1)) Param Gadget exp a.val.pack.layout
  let v := fun a (z : f a) => (z.valued values).tensor x
  refine (correct (M n hn) y hy pos values lookup c tagged x).trans ?_
  unfold advance
  rw [dite_eq_left hn]
  exact (OAI.Computability.BorderVNP.Diagonal.CellEntries.FactoryReplay.sum_move (V := f) (dite_eq_left hn : M.epoch n c = _).symm (emit (M n hn) y hy pos c tagged) v).symm

variable [Fintype Hidden] (bottom : Admissible good 0)
    (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

/-- The tagged terminal for an actual accepted sequence of public histograms
and independent private inputs in the row-major physical bundle order. -/
noncomputable def terminal (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden) :
    Tracked (Port (fan S) Team T) Param Gadget exp ((packHistory bottom M.epoch T).term q).val.pack.layout :=
  Outer.term (fun _ (a : Admissible good _) => a.val.pack.layout) bottom M.epoch base (advance M y hy pos) T z q

/-- Sum of the actual returned conditioned tensors over the enriched geometry
histories and the hidden bundle assignments. The reference field and enriched
machine can be fixed before choosing the specialized field of this evaluation. -/
theorem terminal_sum (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports (fun q : Fin ((fan S)^T) × P => bits q.2)) :
    (∏ i, ∑ z : Hidden, ((base z).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ∑ z, ((terminal M y hy pos bottom base q z).flat.valued values).tensor x :=
  Outer.sum_private_and_public (fun _ (a : Admissible good _) => a.val.pack.layout) bottom M.epoch base
    (advance M y hy pos) values T (advance_sum M y hy pos values lookup) T le_rfl x

end Diagonal.CellEntries.EnrichedOuterReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTrackedPowerHosts
section
/-! # Exact original host of a tracked power slot throughout normalized shortening -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseReplay

open Crossing Shortening Shortening.Adaptive Packing PackedHistoryCircuit.Normalized Diagonal.ExternalSew
open scoped Classical
set_option maxHeartbeats 1200000

variable {k steps exp D m : ℕ} [NeZero D] {I P Team Param Gadget K E : Type}
    [Fintype I] [Fintype Team] [Fintype Param] [Field K] [Field E]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin steps → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : PackedHistoryCircuit.Normalized.Program (B := B) e view) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget) (save : Saved F)

/-- The finite team digits of the normalized power-slot owner. -/
local instance hostPowerTeams {n : ℕ} : Fintype (Port k Team n) := Replay.batchFinite k Team n

/-- Original unary owner as a vertex of the nested disjoint union of the exact leaf packs. -/
noncomputable def originalPowerSite (leaf : A 0 → Pack D P bits K) :
    (n : ℕ) → (a : Leaves k (A 0) n) → Replay.Inputs (fun z => (leaf z).layout) Team Param Gadget exp n a →
      PowerSlot (Port k Team n) Param exp → (parallelLeaves leaf n a).layout.Site
  | 0, _, t, w => t.words.site w
  | n+1, a, t, w => ⟨w.1.1,originalPowerSite (leaf := leaf) n (a w.1.1) (t w.1.1) (w.1.2,w.2)⟩

noncomputable abbrev leaf := fun z => (view 0 z).pack
noncomputable abbrev net := fun n (z : A n) => (view n z).pack.layout

/-- The selected private tables, arbitrary specialization of the scalar IDs, dense input
order and dense output save all preserve the true original power-slot owner. -/
theorem replay_power_site (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (input : Replay.Inputs (net (view := view) 0) Team Param Gadget exp n a)
    (q : (F.system.histories n hn a).Index) (w : PowerSlot (Port k Team n) Param exp) :
    (Replay.publicReplay F.system (net (view := view)) (move F y hy pos save) n hn a input q).words.site w =
      (normalizedAncestry F save n hn a q).site (originalPowerSite (leaf (view := view)) n a input w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let h := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,h⟩
    let c := fun j : Fin k => (F.system.layer n).state ((F.system.histories n h.le (a j)).term (q.1 j))
    let host := (normalizedStage e (F.stage i c) q.2).trans (Retains.store (save i c q.2))
    exact congrArg (fun v => host.site ⟨w.1.1,v⟩) (ih h.le (a w.1.1) (input w.1.1) (q.1 w.1.1) (w.1.2,w.2))

omit [NeZero D] [Field K] in
/-- The nested original owner resolves to the correct flat leaf and its own private
power position, using the same row-major child digits as the physical outer ports. -/
theorem originalPowerSite_flat (leaf : A 0 → Pack D P bits K) (n : ℕ) (flat : Fin (k^n) → A 0)
    (input : ∀ j, Tracked Team Param Gadget exp (leaf (flat j)).layout)
    (w : PowerSlot (Port k Team n) Param exp) :
    let z := portEquiv k Team n w.1
    originalNames leaf n flat (originalPowerSite leaf n (leavesEquiv k _ n flat)
      (Replay.flatInputs (fun a => (leaf a).layout) n flat input) w) =
      ⟨z.1,(input z.1).words.site (z.2,w.2)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let sub := fun j => flat (copyIndex k n (w.1.1,j))
    have h := ih sub (fun j => input (copyIndex k n (w.1.1,j))) (w.1.2,w.2)
    exact congrArg (fun z : (j : Fin (k^n)) × (leaf (sub j)).layout.Site =>
      (⟨copyIndex k n (w.1.1,z.1),z.2⟩ : (parallelPacks fun j => leaf (flat j)).layout.Site)) h

/-- Actual owner site of a power bit on a flattened, saved, publicly selected epoch. -/
theorem flat_power_site (flat : Fin (k^steps) → A 0)
    (input : ∀ j, Tracked Team Param Gadget exp (view 0 (flat j)).pack.layout)
    (q : F.Hist flat) (w : PowerSlot (Fin (k^steps) × Team) Param exp) :
    (Replay.publicFlat F.system (net (view := view)) (move F y hy pos save) steps le_rfl flat input q).words.site w =
      (normalizedHosts F save flat q).site ⟨w.1.1,(input w.1.1).words.site (w.1.2,w.2)⟩ := by
  let src := leaf (view := view)
  let wn : PowerSlot (Port k Team steps) Param exp := ((portEquiv k Team steps).symm w.1,w.2)
  let nested := Replay.flatInputs (fun z => (src z).layout) steps flat input
  have hn := replay_power_site F y hy pos save steps le_rfl (leavesEquiv k _ steps flat) nested q wn
  refine hn.trans (congrArg (normalizedAncestry F save steps le_rfl (leavesEquiv k _ steps flat) q).site ?_)
  apply (originalNames src steps flat).eq_symm_apply.mpr
  have hh := originalPowerSite_flat src steps flat input wn
  exact hh.trans (congrArg (fun z : Fin (k^steps) × Team =>
    (⟨z.1,(input z.1).words.site (z.2,w.2)⟩ : (parallelPacks fun j => src (flat j)).layout.Site))
    ((portEquiv k Team steps).apply_symm_apply w.1))

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTrackedPowerRead
section
/-! # Reading an original unary bit through one actual sorted crossing step

The tagged output reads its old bands at their selected cut or hook, inverts the
source's dense cable order and selects the correct child. The input may come from
one particular endpoint of a routed packet. Only incidence words of the chosen
owner site enter the result.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Shortening.Adaptive Packing Packing.Inherited
open PackedHistoryCircuit.Normalized Diagonal.ExternalSew

open scoped Classical
set_option maxHeartbeats 1800000

variable {D : ℕ} {P : Type} {bits : P → ℕ}

/-- Complete edge and port words used to read one specified physical owner. -/
structure PowerInput (N : Network D P bits) where
  /-- The assigned cable lanes, used at the selected endpoint. -/
  edges : N.Assignment
  /-- The grouped exterior word at each attached port. -/
  ports : Ports bits

/-- Extend the supplied local words at a single host, including one word for each incident
loop. The extension is used solely to evaluate tables at this same host. -/
noncomputable def PowerInput.atHost (N : Network D P bits) (v : N.Site)
    (z : ∀ u : Incident N v, Fin (N.width u.val) → Bool)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) : PowerInput N :=
  ⟨extendWires N v z,extendPorts N v x⟩

variable {Team Param Gadget : Type} [Fintype Team] [Fintype Param] {exp : ℕ}

/-- Evaluate one original binary power slot at its current physical owner. -/
noncomputable def Tracked.powerRead {N : Network D P bits} (t : Tracked Team Param Gadget exp N)
    (w : PowerSlot Team Param exp) (x : PowerInput N) : Bool :=
  N.read t.words.selected x.edges x.ports (t.words.site w) w

/-- The genuine path tally's endpoint-specific selected bit is exactly this local table read. -/
theorem Tracked.localUse_atHost {N : Network D P bits} (t : Tracked Team Param Gadget exp N)
    (w : PowerSlot Team Param exp) (z : PowerSites.LocalEdges N) (x : PowerSites.LocalPorts N) :
    t.words.localUse z x w.1 w.2.1 w.2.2 =
      t.powerRead w (PowerInput.atHost N (t.words.site w) (z _) (x _)) := by
  rcases w with ⟨team,p,j⟩
  let v := t.words.site (team,p,j)
  have hz : (fun u : Incident N v => (PowerInput.atHost N v (z v) (x v)).edges u.val) = z v := by
    funext u k
    simp only [PowerInput.atHost,extendWires,dite_eq_left u.property]
  have hx : (fun u : Attached N v => (PowerInput.atHost N v (z v) (x v)).ports u.val) = x v := by
    funext u k
    simp only [PowerInput.atHost,extendPorts,dite_eq_left u.property]
  exact (congrFun (congrArg₂ (t.words.selected v) hz hx) (team,p,j)).symm

/-- Pull complete words back along the actual storage cable and port maps. -/
def Storage.powerInput {N M : Network D P bits} (store : Storage N M) (x : PowerInput M) : PowerInput N :=
  ⟨store.assignment x.edges,x.ports⟩

theorem Storage.powerRead {N M : Network D P bits} (store : Storage N M) (t : Tracked Team Param Gadget exp N)
    (w : PowerSlot Team Param exp) (x : PowerInput M) :
    (store.tracked t).powerRead w x = t.powerRead w (store.powerInput x) := by
  have h := store.read t.words.selected x.edges x.ports (store.site (t.words.site w))
  rw [store.site.symm_apply_apply] at h
  exact congrFun h w

namespace DenseReplay

variable {m k d d' : ℕ} [NeZero D] {I B K E : Type} [Fintype I] [Fintype B] [Field K] [Field E]
    {child : Fin k → PlacedPack D P bits K I d} (s : Stage m B d' child)
    (input : ∀ j, Tracked Team Param Gadget exp (child j).pack.layout)
    (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)
    (q : s.Index e)

/-- Original sorted input cable words at this chosen inherited site, reconstructed
from the actual cut, hook and residual positions of the selected histogram. -/
noncomputable def cutPowerInput (v : s.input.layout.Site) (x : PowerInput (s.result e q).pack.layout) :
    PowerInput s.input.layout :=
  ⟨extendWires s.input.layout v (oldWireWords e s.input s.label s.perm s.orient (0,false) q x.edges v),x.ports⟩

/-- Undo the first dense save and take exactly the old cables and exterior ports of
the indicated child. -/
noncomputable def childPowerInput (v : (raw child).layout.Site) (x : PowerInput (s.result e q).pack.layout) :
    PowerInput (child v.1).pack.layout :=
  let old := (Storage.dense (raw child).layout s.slot).powerInput (cutPowerInput s e q v x)
  ⟨fun z => old.edges ⟨v.1,z⟩,fun p => old.ports (v.1,p)⟩

/-- The bit read from the selected tagged stage equals the original child's bit on
its physically reassembled old endpoint, for either truth value. -/
theorem stage_power_read (w : PowerSlot (Fin k × Team) Param exp)
    (x : PowerInput (s.result e q).pack.layout) :
    (stageOutput s input e y hy pos q).powerRead w x =
      (input w.1.1).powerRead (w.1.2,w.2) (childPowerInput s e q ⟨w.1.1,(input w.1.1).words.site (w.1.2,w.2)⟩ x) := by
  let v := (ordered s input).words.site w
  let t := (ordered s input).words.selected
  let z := oldWireWords e s.input s.label s.perm s.orient (0,false) q x.edges v
  have hz : (fun u : Incident s.input.layout v => (cutPowerInput s e q v x).edges u.val) = z := by
    funext u j
    simp only [cutPowerInput,extendWires,dite_eq_left u.property,z]
  have h := sewn_table_read e s.input s.label s.perm s.orient (0,false) q t (fun _ _ _ _ => false) x.edges x.ports v
  refine (congrFun h w).trans ?_
  have orderedRead : (ordered s input).powerRead w (cutPowerInput s e q v x) =
      t v z (oldPortWords s.input x.ports v) w := congrArg (fun z' => t v z' (oldPortWords s.input x.ports v) w) hz
  refine orderedRead.symm.trans (((Storage.dense (raw child).layout s.slot).powerRead
    (merged input) w (cutPowerInput s e q v x)).trans ?_)
  simp only [merged,Tracked.powerRead,PowerWords.parallel,Network.read]
  rfl

end DenseReplay
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOuterPowerHosts
section
/-! # Tracked unary owner addresses on the genuine enriched outer machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedOuterReplay

open Crossing Shortening Adaptive Packing Cover Epoch Epoch.Round PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity Diagonal.ExternalSew


open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
universe u

theorem sameHost {D : ℕ} {P : Type} {bits : P → ℕ} {N M : Network D P bits}
    (h : N = M) (v : N.Site) : (sameStorage h).site v = (Retains.ofEq h).site v := by subst M; rfl

variable {D m start T exp : ℕ} [NeZero D] {K E P Team Param Gadget : Type} [Field K] [Field E]
    [Fintype P] [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

/-- The nested team digits naming the retained owner at an outer level. -/
noncomputable local instance outerHostPowerTeams {n : ℕ} : Fintype (Port (fan S) Team n) := Replay.batchFinite (fan S) Team n

section Step
variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (M : EnrichedOuter.Epoch.{u} deep ht good V w) (c : Fin (fan S) → Admissible good t)
    (tags : ∀ i, Tracked (Port (fan S) Team t) Param Gadget exp (c i).val.pack.layout)

/-- Subdivision preserves each actual slot at the left-summand endpoint of its old host. -/
theorem installed_power_site (i : Fin (fan S)) (w : PowerSlot (Port (fan S) Team t) Param exp) :
    let : Fintype (Port (fan S) P t) := portFintype
    (EnrichedSiteReplay.installed (M.run c) i (tags i)).words.site w =
      (enrichedInstalledHosts (M.run c).flat (M.run c).initialSites (M.run c).originalPack i).site ((tags i).words.site w) := by
  let : Fintype (Port (fan S) P t) := portFintype
  let run := M.run c
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) (run.initialSites i).realizes.symm
  exact (sameHost saved _).trans (congrArg (fun v => (Retains.ofEq saved).site (.inl v)) (sameHost orig _))

/-- The genuine flattened normalized epoch retains the correct original child and unary host. -/
theorem emit_power_site (q : (M.choice c).Index) (w : PowerSlot (Port (fan S) Team (t+1)) Param exp) :
    let : Fintype (Port (fan S) P t) := portFintype
    (emit M y hy pos c tags q).words.site w =
      (enrichedEpochHosts (M.run c) M.saveNames q).site ⟨w.1.1,(tags w.1.1).words.site (w.1.2,w.2)⟩ := by
  let : Fintype (Port (fan S) P t) := portFintype
  let run := M.run c
  have h := DenseReplay.flat_power_site M.F y hy pos (EnrichedSiteReplay.storage M.saveNames) run.flat
    (fun i => EnrichedSiteReplay.installed run i (tags i)) q w
  exact h.trans (congrArg (fun v => (normalizedHosts M.F (namesStorage M.F M.saveNames) run.flat q).site ⟨w.1.1,v⟩)
    (installed_power_site M c tags w.1.1 (w.1.2,w.2)))

end Step

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {width : ℕ → ℕ → ℕ}
    (M : EnrichedOuter.Machine.{0,u} deep good V width)

/-- Owner address of the actual outer transition, transported across its native branch index. -/
theorem advance_power_site (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (tag : ∀ i, Tracked (Port (fan S) Team n) Param Gadget exp (c i).val.pack.layout)
    (q : (M.epoch n c).Index) (w : PowerSlot (Port (fan S) Team (n+1)) Param exp) :
    (advance M y hy pos n c tag q).words.site w =
      (enrichedStepHosts M hn c q).site ⟨w.1.1,(tag w.1.1).words.site (w.1.2,w.2)⟩ := by
  let : Fintype (Port (fan S) P n) := portFintype
  let state := fun a : Admissible good (n+1) => Tracked (Port (fan S) Team (n+1)) Param Gadget exp a.val.pack.layout
  let hosts (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) →
    Retains (parallelPacks fun i => (c i).val.pack).layout (z.term j).val.pack.layout
  have carry {z z' : ProfileSum (Admissible good (n+1))} (he : z=z') (f : ∀ j, state (z'.term j)) (g : hosts z')
      (hf : ∀ j, (f j).words.site w = (g j).site ⟨w.1.1,(tag w.1.1).words.site (w.1.2,w.2)⟩) :
      ∀ j : z.Index, (OAI.Computability.BorderVNP.Diagonal.CellEntries.FactoryReplay.move (V := state) he.symm f j).words.site w =
        ((Eq.mpr (congrArg hosts he) g) j).site ⟨w.1.1,(tag w.1.1).words.site (w.1.2,w.2)⟩ := by
    subst z'
    exact hf
  have he : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  unfold advance
  rw [dite_eq_left hn]
  exact carry he (emit (M n hn) y hy pos c tag) (enrichedEpochHosts ((M n hn).run c) (M n hn).saveNames)
    (fun q => emit_power_site y hy pos (M n hn) c tag q w) q

variable {Hidden : Type} (bottom : Admissible good 0)
    (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

/-- The host of a power slot after every chosen outer epoch is the genuine retained
leaf host of the same hidden assignment and original parameter/bit. -/
theorem terminal_power_site (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden)
    (w : PowerSlot (Port (fan S) Team T) Param exp) :
    let idx := portEquiv (fan S) Team T w.1
    (terminal M y hy pos bottom base q z).words.site w =
      (enrichedOuterHosts M bottom q).site ⟨idx.1,(base (z idx.1)).words.site (idx.2,w.2)⟩ := by
  let layout := fun (n : ℕ) (c : Admissible good n) => c.val.pack.layout
  let leaf := fun _ : Unit => bottom.val.pack
  have nested (n : ℕ) (hn : n≤T) (q' : (packHistory bottom M.epoch n).Index) (z' : Fin ((fan S)^n) → Hidden)
      (w' : PowerSlot (Port (fan S) Team n) Param exp) :
      let idx := portEquiv (fan S) Team n w'.1
      (Outer.term layout bottom M.epoch base (advance M y hy pos) n z' q').words.site w' =
        (enrichedNestedHosts M bottom n hn q').site ((originalNames leaf n (fun _ => ())).symm
          ⟨idx.1,(base (z' idx.1)).words.site (idx.2,w'.2)⟩) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let h := Nat.lt_of_succ_le hn
      let H := packHistory bottom M.epoch n
      let c := fun j : Fin (fan S) => H.term (q'.1 j)
      let sub := fun j : Fin (fan S) => fun i => z' (copyIndex (fan S) n (j,i))
      let tag := fun j => Outer.term layout bottom M.epoch base (advance M y hy pos) n (sub j) (q'.1 j)
      have hb := advance_power_site y hy pos M n h c tag q'.2 w'
      have hc := ih h.le (q'.1 w'.1.1) (sub w'.1.1) (w'.1.2,w'.2)
      refine hb.trans ((congrArg (fun v => (enrichedStepHosts M h c q'.2).site ⟨w'.1.1,v⟩) hc).trans ?_)
      let orig := originalNames (k := fan S) leaf n (fun _ => ())
      let big := originalNames (k := fan S) leaf (n+1) (fun _ => ())
      let idx := portEquiv (fan S) Team n w'.1.2
      let v : (parallelPacks fun _ : Fin ((fan S)^n) => bottom.val.pack).layout.Site :=
        ⟨idx.1,(base (sub w'.1.1 idx.1)).words.site (idx.2,w'.2)⟩
      let includeSite (z : (parallelPacks fun _ : Fin ((fan S)^n) => bottom.val.pack).layout.Site) :
          (parallelPacks fun _ : Fin ((fan S)^(n+1)) => bottom.val.pack).layout.Site :=
        ⟨copyIndex (fan S) n (w'.1.1,z.1),z.2⟩
      have he : big ⟨w'.1.1,orig.symm v⟩ = includeSite v := congrArg includeSite (orig.apply_symm_apply v)
      exact congrArg (enrichedNestedHosts M bottom (n+1) hn q').site (big.eq_symm_apply.mpr he)
  exact nested T le_rfl q z w

end Diagonal.CellEntries.EnrichedOuterReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTrackedReplayRead
section
/-! # Reading a power slot of the original leaf through a complete normalized epoch

An arbitrary terminal assignment is pulled back along the selected history, using
the cable words at the chosen slot's actual owner. The same row-major leaf number
selects the input tag and the original team at every depth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseReplay

open Crossing Shortening Shortening.Adaptive Packing PackedHistoryCircuit.Normalized Diagonal.ExternalSew
open scoped Classical
set_option maxHeartbeats 1800000

variable {k steps exp D m : ℕ} [NeZero D] {I P Team Param Gadget K E : Type}
    [Fintype I] [Fintype Team] [Fintype Param] [Field K] [Field E]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin steps → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : PackedHistoryCircuit.Normalized.Program (B := B) e view) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget) (save : Saved F)

/-- The nested team positions are the row-major batch digits. -/
local instance replayPowerTeams {n : ℕ} : Fintype (Port k Team n) := Replay.batchFinite k Team n

noncomputable abbrev replayNet := fun n (z : A n) => (view n z).pack.layout

/-- Read the original leaf's incident words using the actual selected histograms,
stable cable renumberings and chosen branch at each depth. -/
noncomputable def replayPowerInput :
    (n : ℕ) → (hn : n ≤ steps) → (a : Fin (k^n) → A 0) →
    (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout) →
    (q : (F.system.histories n hn (leavesEquiv k _ n a)).Index) →
    (w : PowerSlot (Port k Team n) Param exp) →
    PowerInput (replayNet (view := view) n ((F.system.layer n).state
      ((F.system.histories n hn (leavesEquiv k _ n a)).term q))) →
      PowerInput (view 0 (a (portEquiv k Team n w.1).1)).pack.layout
  | 0, _, _, _, _, _, x => x
  | n+1, hn, a, t, q, w, x => by
    let h := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,h⟩
    let sub := fun (j : Fin k) (z : Fin (k^n)) => a (copyIndex k n (j,z))
    let lower := fun (j : Fin k) (z : Fin (k^n)) => t (copyIndex k n (j,z))
    let H := fun j : Fin k => F.system.histories n h.le (leavesEquiv k _ n (sub j))
    let c := fun j : Fin k => (F.system.layer n).state ((H j).term (q.1 j))
    let tag := fun j : Fin k => Replay.publicReplay F.system (replayNet (view := view)) (move F y hy pos save)
      n h.le (leavesEquiv k _ n (sub j)) (Replay.flatInputs (replayNet (view := view) 0) n (sub j) (lower j)) (q.1 j)
    let child := w.1.1
    let v := (tag child).words.site (w.1.2,w.2)
    let restored := (save i c q.2).powerInput x
    exact replayPowerInput n h.le (sub child) (lower child) (q.1 child) (w.1.2,w.2)
      (childPowerInput (F.stage i c) e q.2 ⟨child,v⟩ restored)

/-- Each publicly selected stored summand reads the same bit as its original
leaf on its reconstructed input, including when the bit is zero. -/
theorem replay_power_read (n : ℕ) (hn : n ≤ steps) (a : Fin (k^n) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout)
    (q : (F.system.histories n hn (leavesEquiv k _ n a)).Index) (w : PowerSlot (Port k Team n) Param exp)
    (x : PowerInput (replayNet (view := view) n ((F.system.layer n).state
      ((F.system.histories n hn (leavesEquiv k _ n a)).term q)))) :
    let leaf := portEquiv k Team n w.1
    (Replay.publicReplay F.system (replayNet (view := view)) (move F y hy pos save) n hn (leavesEquiv k _ n a)
      (Replay.flatInputs (replayNet (view := view) 0) n a t) q).powerRead w x =
      (t leaf.1).powerRead (leaf.2,w.2) (replayPowerInput F y hy pos save n hn a t q w x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let h := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,h⟩
    let sub := fun (j : Fin k) (z : Fin (k^n)) => a (copyIndex k n (j,z))
    let lower := fun (j : Fin k) (z : Fin (k^n)) => t (copyIndex k n (j,z))
    let H := fun j : Fin k => F.system.histories n h.le (leavesEquiv k _ n (sub j))
    let c := fun j : Fin k => (F.system.layer n).state ((H j).term (q.1 j))
    let tag := fun j : Fin k => Replay.publicReplay F.system (replayNet (view := view)) (move F y hy pos save)
      n h.le (leavesEquiv k _ n (sub j)) (Replay.flatInputs (replayNet (view := view) 0) n (sub j) (lower j)) (q.1 j)
    let child := w.1.1
    let v := (tag child).words.site (w.1.2,w.2)
    let restored := (save i c q.2).powerInput x
    let old := childPowerInput (F.stage i c) e q.2 ⟨child,v⟩ restored
    exact ((save i c q.2).powerRead (stageOutput (F.stage i c) tag e y hy pos q.2) w x).trans
      ((stage_power_read (F.stage i c) tag e y hy pos q.2 w restored).trans
        (ih h.le (sub child) (lower child) (q.1 child) (w.1.2,w.2) old))

/-- Reassemble the source words of a particular flattened batch/parameter/bit.
Only the external ports change when passing back to the nested terminal. -/
noncomputable def flatPowerInput (a : Fin (k^steps) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout)
    (q : F.Hist a) (w : PowerSlot (Fin (k^steps) × Team) Param exp)
    (x : PowerInput (Replay.flatLayout steps (replayNet (view := view) steps ((F.system.layer steps).state
      ((F.system.histories steps le_rfl (leavesEquiv k _ steps a)).term q))))) : PowerInput (view 0 (a w.1.1)).pack.layout :=
  let index := portEquiv k Team steps
  let z := replayPowerInput F y hy pos save steps le_rfl a t q (index.symm w.1,w.2)
    ⟨x.edges,nestedPorts bits k steps x.ports⟩
  Eq.mp (congrArg (fun j : Fin (k^steps) × Team => PowerInput (view 0 (a j.1)).pack.layout) (index.apply_symm_apply w.1)) z

/-- The public flattened epoch reads precisely the original input bit on the
actual words pulled back from its incident cables and exterior ports. -/
theorem flat_power_read (a : Fin (k^steps) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout)
    (q : F.Hist a) (w : PowerSlot (Fin (k^steps) × Team) Param exp)
    (x : PowerInput (Replay.flatLayout steps (replayNet (view := view) steps ((F.system.layer steps).state
      ((F.system.histories steps le_rfl (leavesEquiv k _ steps a)).term q))))) :
    (Replay.publicFlat F.system (replayNet (view := view)) (move F y hy pos save) steps le_rfl a t q).powerRead w x =
      (t w.1.1).powerRead (w.1.2,w.2) (flatPowerInput F y hy pos save a t q w x) := by
  let idx := portEquiv k Team steps
  let old := (idx.symm w.1,w.2)
  let input : PowerInput (replayNet (view := view) steps ((F.system.layer steps).state
      ((F.system.histories steps le_rfl (leavesEquiv k _ steps a)).term q))) := ⟨x.edges,nestedPorts bits k steps x.ports⟩
  have castRead (j j' : Fin (k^steps) × Team) (h : j = j') (z : PowerInput (view 0 (a j.1)).pack.layout) :
      (t j.1).powerRead (j.2,w.2) z =
      (t j'.1).powerRead (j'.2,w.2) (Eq.mp (congrArg (fun l : Fin (k^steps) × Team => PowerInput (view 0 (a l.1)).pack.layout) h) z) := by
    subst j'
    rfl
  exact (replay_power_read F y hy pos save steps le_rfl a t q old input).trans
    (castRead _ w.1 (idx.apply_symm_apply w.1) _)

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTrackedSubdivisionRead
section
/-! # Reading the retained power bit at its actual subdivision endpoint -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing Packing.Inherited PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

attribute [local instance] portFintype
set_option maxHeartbeats 1300000

variable {D exp : ℕ} {P Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    {bits : P → ℕ} {N : Network D P bits}

/-- Read the first hop at the retained source, including loops, and the final hop
at the retained destination. Other edges do not enter the specified local table. -/
noncomputable def PowerInput.beforeSubdivision (route : Network.WireRoutes N) (v : N.Site)
    (x : PowerInput (N.subdivide route)) : PowerInput N :=
  ⟨fun e => if N.src e = v then x.edges ⟨e,0⟩ else x.edges ⟨e,Fin.last _⟩,x.ports⟩

/-- Subdivision reads the actual endpoint bit on either outcome of the chosen power slot. -/
theorem Tracked.subdivide_power_read (t : Tracked Team Param Gadget exp N) (route : Network.WireRoutes N)
    (w : PowerSlot Team Param exp) (x : PowerInput (N.subdivide route)) :
    (t.subdivide route).powerRead w x = t.powerRead w (x.beforeSubdivision route (t.words.site w)) := by
  let v := t.words.site w
  let edge := fun u : Incident N v => (x.beforeSubdivision route v).edges u.val
  let chosen := t.words.selected v edge (fun p => x.ports p.val) w
  have yes (b : Bool) : decide ((if b then (1 : ℕ) else 0) ≠ 0) = b := by cases b <;> rfl
  change decide ((if t.words.selected v _ (fun p => x.ports p.val) w then (1 : ℕ) else 0) ≠ 0) = chosen
  rw [yes]
  apply congrArg (fun a => t.words.selected v a (fun p => x.ports p.val) w)
  funext u
  by_cases h : N.src u.val = t.words.site w <;> simp [edge,PowerInput.beforeSubdivision,v,h] <;> rfl

namespace EnrichedSiteReplay

universe u

variable {m d : ℕ} [NeZero D] {K : Type} [Field K] [Fintype P] {e : PaidIdentity K D m}
  {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {A : ℕ → Type u} {view : S.GeometricView d P bits A}
  {F : S.EnrichedProgram d view} {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution F input route)

/-- Undo the equality transports surrounding the actual installed subdivision
and read at the corresponding original input site. -/
noncomputable def installedPowerInput (i : Fin (S.fanIn^S.rounds)) (v : (input i).layout.Site)
    (x : PowerInput (view 0 (run.flat i)).pack.layout) : PowerInput (input i).layout :=
  let data := run.initialSites i
  let orig := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let out := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  orig.powerInput ((out.powerInput x).beforeSubdivision (data.routes.routes S.radius) (orig.site v))

theorem installed_power_read (i : Fin (S.fanIn^S.rounds)) (t : Tracked Team Param Gadget exp (input i).layout)
    (w : PowerSlot Team Param exp) (x : PowerInput (view 0 (run.flat i)).pack.layout) :
    (installed run i t).powerRead w x = t.powerRead w (installedPowerInput run i (t.words.site w) x) := by
  let data := run.initialSites i
  let orig := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let out := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  let r := data.routes.routes S.radius
  exact (out.powerRead ((orig.tracked t).subdivide r) w x).trans
    (((orig.tracked t).subdivide_power_read r w (out.powerInput x)).trans (orig.powerRead t w _))

end EnrichedSiteReplay
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOuterPowerRead
section
/-! # Pointwise original power bits on the complete enriched outer history

The pullback follows the actual retained site in every selected histogram and
subdivision. Starting with arbitrary final endpoint words, the result specifies
the original leaf, private assignment, parameter and exponent bit read there.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedOuterReplay

open Crossing Shortening Adaptive Packing Cover Epoch Epoch.Round PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity Diagonal.ExternalSew

open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
universe u

variable {D m start T exp : ℕ} [NeZero D] {K E P Team Param Gadget : Type} [Field K] [Field E]
    [Fintype P] [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

/-- The nested team digits selecting the child cable words at an outer level. -/
noncomputable local instance outerReadPowerTeams {n : ℕ} : Fintype (Port (fan S) Team n) := Replay.batchFinite (fan S) Team n

section Step
variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (M : EnrichedOuter.Epoch.{u} deep ht good V w) (c : Fin (fan S) → Admissible good t)
    (tags : ∀ i, Tracked (Port (fan S) Team t) Param Gadget exp (c i).val.pack.layout)

/-- Pull the words supplied to a final epoch owner back to its chosen child site. -/
noncomputable def emitPowerInput (q : (M.choice c).Index) (w : PowerSlot (Port (fan S) Team (t+1)) Param exp)
    (x : PowerInput ((M.choice c).term q).val.pack.layout) : PowerInput (c w.1.1).val.pack.layout := by
  let : Fintype (Port (fan S) P t) := portFintype
  let run := M.run c
  let ts := fun i => EnrichedSiteReplay.installed run i (tags i)
  let old := DenseReplay.flatPowerInput M.F y hy pos (EnrichedSiteReplay.storage M.saveNames) run.flat ts q w x
  exact EnrichedSiteReplay.installedPowerInput run w.1.1 ((tags w.1.1).words.site (w.1.2,w.2)) old

theorem emit_power_read (q : (M.choice c).Index) (w : PowerSlot (Port (fan S) Team (t+1)) Param exp)
    (x : PowerInput ((M.choice c).term q).val.pack.layout) :
    (emit M y hy pos c tags q).powerRead w x =
      (tags w.1.1).powerRead (w.1.2,w.2) (emitPowerInput y hy pos M c tags q w x) := by
  let : Fintype (Port (fan S) P t) := portFintype
  let run := M.run c
  let ts := fun i => EnrichedSiteReplay.installed run i (tags i)
  exact (DenseReplay.flat_power_read M.F y hy pos (EnrichedSiteReplay.storage M.saveNames) run.flat ts q w x).trans
    (EnrichedSiteReplay.installed_power_read run w.1.1 (tags w.1.1) (w.1.2,w.2) _)

end Step

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {width : ℕ → ℕ → ℕ}
    (M : EnrichedOuter.Machine.{0,u} deep good V width)

/-- The same owner-word pullback on the branch index of the actual outer program. -/
noncomputable def advancePowerInput (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (tags : ∀ i, Tracked (Port (fan S) Team n) Param Gadget exp (c i).val.pack.layout)
    (w : PowerSlot (Port (fan S) Team (n+1)) Param exp) :
    (q : (M.epoch n c).Index) → PowerInput ((M.epoch n c).term q).val.pack.layout → PowerInput (c w.1.1).val.pack.layout :=
  OAI.Computability.BorderVNP.Diagonal.CellEntries.FactoryReplay.move (V := fun a : Admissible good (n+1) => PowerInput a.val.pack.layout → PowerInput (c w.1.1).val.pack.layout)
    (dite_eq_left hn : M.epoch n c = _).symm (fun j => emitPowerInput y hy pos (M n hn) c tags j w)

theorem advance_power_read (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (tags : ∀ i, Tracked (Port (fan S) Team n) Param Gadget exp (c i).val.pack.layout)
    (w : PowerSlot (Port (fan S) Team (n+1)) Param exp) (q : (M.epoch n c).Index)
    (x : PowerInput ((M.epoch n c).term q).val.pack.layout) :
    (advance M y hy pos n c tags q).powerRead w x =
      (tags w.1.1).powerRead (w.1.2,w.2) (advancePowerInput y hy pos M n hn c tags w q x) := by
  let state := fun a : Admissible good (n+1) => Tracked (Port (fan S) Team (n+1)) Param Gadget exp a.val.pack.layout
  let env := fun a : Admissible good (n+1) => PowerInput a.val.pack.layout → PowerInput (c w.1.1).val.pack.layout
  have carry {z z' : ProfileSum (Admissible good (n+1))} (he : z=z') (f : ∀ j, state (z'.term j))
      (g : ∀ j, env (z'.term j)) (hf : ∀ j x', (f j).powerRead w x' = (tags w.1.1).powerRead (w.1.2,w.2) (g j x')) :
      ∀ j x', (OAI.Computability.BorderVNP.Diagonal.CellEntries.FactoryReplay.move (V := state) he.symm f j).powerRead w x' =
        (tags w.1.1).powerRead (w.1.2,w.2) (OAI.Computability.BorderVNP.Diagonal.CellEntries.FactoryReplay.move (V := env) he.symm g j x') := by
    subst z'
    exact hf
  unfold advance
  rw [dite_eq_left hn]
  exact carry (dite_eq_left hn) (emit (M n hn) y hy pos c tags) (fun j => emitPowerInput y hy pos (M n hn) c tags j w)
    (fun j => emit_power_read y hy pos (M n hn) c tags j w) q x

variable {Hidden : Type} (bottom : Admissible good 0) (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

abbrev layout (n : ℕ) (c : Admissible good n) := c.val.pack.layout

/-- Reassemble the original input words for the chosen site through all the actual
outer histograms, taking exactly its child at every branch. -/
noncomputable def historyPowerInput : (n : ℕ) → n ≤ T → (z : Fin ((fan S)^n) → Hidden) →
    (q : (packHistory bottom M.epoch n).Index) → PowerSlot (Port (fan S) Team n) Param exp →
      PowerInput ((packHistory bottom M.epoch n).term q).val.pack.layout → PowerInput bottom.val.pack.layout
  | 0, _, _, _, _, x => x
  | n+1, hn, z, q, w, x =>
    let h := Nat.lt_of_succ_le hn
    let H := packHistory bottom M.epoch n
    let c := fun j : Fin (fan S) => H.term (q.1 j)
    let sub := fun j : Fin (fan S) => fun i => z (copyIndex (fan S) n (j,i))
    let tag := fun j => Outer.term (layout (good := good)) bottom M.epoch base (advance M y hy pos) n (sub j) (q.1 j)
    historyPowerInput n h.le (sub w.1.1) (q.1 w.1.1) (w.1.2,w.2) (advancePowerInput y hy pos M n h c tag w q.2 x)

/-- The terminal tracked read is the true original bit at the designated leaf and
inside batch, on the explicitly reassembled physical words for that retained site. -/
theorem terminal_power_read (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden)
    (w : PowerSlot (Port (fan S) Team T) Param exp) (x : PowerInput ((packHistory bottom M.epoch T).term q).val.pack.layout) :
    let idx := portEquiv (fan S) Team T w.1
    (terminal M y hy pos bottom base q z).powerRead w x =
      (base (z idx.1)).powerRead (idx.2,w.2) (historyPowerInput y hy pos M bottom base T le_rfl z q w x) := by
  have nested (n : ℕ) (hn : n≤T) (q' : (packHistory bottom M.epoch n).Index) (z' : Fin ((fan S)^n) → Hidden)
      (w' : PowerSlot (Port (fan S) Team n) Param exp) (x' : PowerInput ((packHistory bottom M.epoch n).term q').val.pack.layout) :
      let idx := portEquiv (fan S) Team n w'.1
      (Outer.term (layout (good := good)) bottom M.epoch base (advance M y hy pos) n z' q').powerRead w' x' =
        (base (z' idx.1)).powerRead (idx.2,w'.2) (historyPowerInput y hy pos M bottom base n hn z' q' w' x') := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let h := Nat.lt_of_succ_le hn
      let H := packHistory bottom M.epoch n
      let c := fun j : Fin (fan S) => H.term (q'.1 j)
      let sub := fun j : Fin (fan S) => fun i => z' (copyIndex (fan S) n (j,i))
      let tag := fun j => Outer.term (layout (good := good)) bottom M.epoch base (advance M y hy pos) n (sub j) (q'.1 j)
      exact (advance_power_read y hy pos M n h c tag w' q'.2 x').trans
        (ih h.le (q'.1 w'.1.1) (sub w'.1.1) (w'.1.2,w'.2) _)
  exact nested T le_rfl q z w x

end Diagonal.CellEntries.EnrichedOuterReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBottomBundlePowerRead
section
/-! # The individual power flag in a surviving bottom bundle

Each retained tile can have its own reconstructed endpoint words. The selected
copy reads its own cable slice and its numbered grouped exterior lane. A
passing product has all its constituent copies present.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Packing
open scoped Classical

variable {D exp copies : ℕ} {Team Param Gadget P A H : Type}
  [Fintype Team] [Fintype Param]
  {N : Network D P (fun _ => 1)} (width : A → ℕ) (lane : P ↪ Σ a, Fin (width a)) (owner : A → N.Site)

/-- The actual local copy slice, including the grouped port bit at its concrete address. -/
def PowerInput.groupedCopy (i : Fin copies) (x : PowerInput (N.groupedRepeat width owner copies)) : PowerInput N :=
  ⟨fun e => Profile.blocks (x.edges e) i,fun p _ => let a := Network.repeatLane width lane copies (i,p); x.ports a.1 a.2⟩

variable (aligned : ∀ p, owner (lane p).1 = N.attach p) (t : H → Tracked Team Param Gadget exp N)
  (z : Fin copies → H) (w : PowerSlot (Fin copies × Team) Param exp)
  (x : PowerInput (N.groupedRepeat width owner copies))

/-- The grouped product uses the chosen copy's power word exactly when every copy
in this retained site passes. -/
theorem Tracked.groupedCopies_power_read (live : ∀ i, N.read (t (z i)).tags (x.groupedCopy width lane owner i).edges
    (x.groupedCopy width lane owner i).ports ((t (z w.1.1)).words.site (w.1.2,w.2)) ≠ 0) :
    (Tracked.groupedCopies width lane owner aligned t z).powerRead w x =
    (t (z w.1.1)).powerRead (w.1.2,w.2) (x.groupedCopy width lane owner w.1.1) := by
  let v := (t (z w.1.1)).words.site (w.1.2,w.2)
  let parts := fun i : Fin copies => N.read (t (z i)).tags (x.groupedCopy width lane owner i).edges
    (x.groupedCopy width lane owner i).ports v
  have pass : (∏ i, parts i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => live i
  change (if (∏ i, parts i) = 0 then false else _) = _
  rw [ite_eq_right pass]
  rfl

/-- Read the original hidden table through the equality identifying its routed
fine network with the fixed public bottom directory. -/
theorem Tracked.castLayout_power_read {bits : P → ℕ} {L M : Network D P bits} (h : L = M)
    (s : Tracked Team Param Gadget exp L) (slot : PowerSlot Team Param exp) (a : PowerInput M) :
    (s.castLayout h).powerRead slot a = s.powerRead slot (Eq.mpr (congrArg PowerInput h) a) := by
  subst M
  rfl

/-- Arbitrary other copies read their tag at the chosen copy's site across
the same genuine layout equality. -/
theorem Tracked.castLayout_copy_tag {bits : P → ℕ} {L M : Network D P bits} (h : L = M)
    (s other : Tracked Team Param Gadget exp L) (slot : PowerSlot Team Param exp) (a : PowerInput M) :
    M.read (other.castLayout h).tags a.edges a.ports ((s.castLayout h).words.site slot) =
      L.read other.tags (Eq.mpr (congrArg PowerInput h) a).edges (Eq.mpr (congrArg PowerInput h) a).ports (s.words.site slot) := by
  subst M
  rfl

end Diagonal.CellEntries

namespace Packing.DeckGrid.WiredWitness

set_option maxHeartbeats 1600000

open Crossing Diagonal.CellEntries Cover TeamContraction ParseBatch ParseBatchVerifier
open Prewire Diagonal.ExternalSew.GridHosts VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g D q depth : ℕ} {Edge Gadget : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {state : Fin g}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {copies : ℕ} (z : Fin copies → W.Hidden position)

abbrev width (g : ℕ) := fun _ : Fin g => blockWidth (r*n) g
noncomputable abbrev top :=
  (wiredGrid G q depth order position).groupedRepeat (width (r := r) (n := n) (Fintype.card (Fin q → Deck (depth+2)))) order copies

/-- Slice one retained public tile and transport its true wires/ports back
onto the routed fine network of this witness. -/
noncomputable def seedCopyInput (a : PowerInput (top (G := G) position (copies := copies) (order := order))) (i : Fin copies) :
    PowerInput (W.seedGrid position) :=
  Eq.mpr (congrArg PowerInput (W.seedGrid_eq position)) (a.groupedCopy _ (wiredLane G _ Fintype.card_pos) order i)

/-- At a passing original tile, its actual grouped copy's power slot is exactly
the fine verifier's selected bit on the reconstructed cable and exterior lanes. -/
theorem bundle_power_read (w : PowerSlot (Fin copies × Unit) (GrammarLabel (Fin n × Bool) (Fin g) n)
      (Nat.clog 2 (r*(2*d.val+1)+1))) (a : PowerInput (top (G := G) position (copies := copies) (order := order)))
    (live : ∀ i, (W.seedGrid position).read (W.seedTags (Gadget := Gadget) position (z i))
      (W.seedCopyInput position a i).edges (W.seedCopyInput position a i).ports
      ((W.seedWords (Gadget := Gadget) position (z w.1.1)).site (w.1.2,w.2)) ≠ 0) :
    (W.bundle (Gadget := Gadget) position copies z).powerRead w a =
      (W.seedGrid position).read (W.seedWords (Gadget := Gadget) position (z w.1.1)).selected
        (W.seedCopyInput position a w.1.1).edges (W.seedCopyInput position a w.1.1).ports
        ((W.seedWords (Gadget := Gadget) position (z w.1.1)).site (w.1.2,w.2)) (w.1.2,w.2) := by
  let base (i : Fin copies) := (⟨W.seedTags (Gadget := Gadget) position (z i),W.seedWords position (z i)⟩ :
    Tracked Unit _ Gadget _ (W.seedGrid position))
  let read (i : Fin copies) : PowerInput (wiredGrid G q depth order position) :=
    PowerInput.groupedCopy (N := wiredGrid G q depth order position) _ (wiredLane G (Fintype.card (Fin q → Deck (depth+2))) Fintype.card_pos) order i a
  let original := W.seedGrid_eq position
  have alive (i : Fin copies) : (wiredGrid G q depth order position).read (W.seed (Gadget := Gadget) position (z i)).tags
      (read i).edges (read i).ports ((W.seed (Gadget := Gadget) position (z w.1.1)).words.site (w.1.2,w.2)) ≠ 0 := by
    intro fail
    exact live i ((Tracked.castLayout_copy_tag original (base w.1.1) (base i) (w.1.2,w.2) (read i)).symm.trans fail)
  let l := wiredLane G (Fintype.card (Fin q → Deck (depth+2))) Fintype.card_pos
  have h := Tracked.groupedCopies_power_read (N := wiredGrid G q depth order position)
    (width (r := r) (n := n) (Fintype.card (Fin q → Deck (depth+2)))) l order (wired_aligned G q depth order position)
    (W.seed (Gadget := Gadget) position) z w a alive
  exact h.trans (Tracked.castLayout_power_read original (base w.1.1) (w.1.2,w.2) (read w.1.1))


end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0044
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPublishedInputs
section
/-! # All scheduler input banks on a physically published signed profile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs LocalRow

variable {w d : ℕ} (task : SignedTaskArena.Layout) (a : StartupArena) (u : Fin a.teams)
    (slot : ℕ) (p : ReferencePacket w d)

/-- Updating ordinary operand nine to the seven-word demand stream commutes
with installing the cube's allocator controls. -/
theorem withDemandBase_routeBank (other : Arg → Word w) (next : ℕ) :
    withDemandBase (task.routeBank a.frame other) next = task.routeBank a.frame (withDemandBase other next) := by
  funext j
  by_cases h : j=9
  · subst j
    simp [withDemandBase,SignedTaskArena.Layout.routeBank,SignedTaskArena.Layout.bootOperand,CubeArena.Layout.bootOperand]
  · simp only [withDemandBase,Function.update_of_ne h,SignedTaskArena.Layout.routeBank]

variable {k : ℕ} {f : BroadcastFrame} {advice : AdviceLayout} {mac : TeamOpcode.Macros w 8}
    {bits : List Bool} {bank : Bank w} {initial prof placed : Memory w} {g : Fin k → Bool}

set_option maxHeartbeats 1200000 in
/-- The actual writer's demand-base update and directory publication preserve
the copied pin source, reference packet, raw header and all five table pointers.
The pointer count can be chosen later from the real published descriptors. -/
theorem BootResidence.signedPublishedInputs (other : Arg → Word w) (origin edges cells gap : ℕ)
    (dir : Directory.Layout) (dst : f.dst=a.broadcastBase) (len : bits.length=a.header)
    (room : task.cube.stop<2^w) (reserve : a.next+7*dir.candidates≤origin) :
    let B := a.operands u slot p
    let pub := B.bank (core (withDemandBase (task.routeBank a.frame other) a.next) origin edges cells)
    let pl := privateLayout a.frame origin edges cells dir.entries dir.description gap
    let tabs := bases origin edges cells dir.entries
    let rows := dir.directory (Directory.ISA.placement (readings placed) tabs.privatePairs)
      (Directory.ISA.placement (readings placed) tabs.livePairs)
    let out := Directory.ISA.publish placed a.frame a.next rows
    B.Fits w → ∀ (F : Pins.ProcessorFields B.layout),
    BootResidence (F:=F) a u slot p f advice pub mac bits initial bank g prof →
    pl.Image (readings prof) dir.entries (readings placed) →
    ProfileRouteInputs F f pub (Pins.extendGuess g) out ∧ BootPins pub f p.extension bits out ∧
      F.header.length=(pub 0).val ∧ ∀ count, TablePointers (task.cube.table a.frame count) (readings out) := by
  intro B pub pl tabs rows out fits F path img
  have base : (pub 0).val=a.frame := B.frameBase_word _ fits
  refine ⟨path.demandInputs a u slot p base dir img reserve,
    path.publishedPins a u slot p base dst len dir img ((Nat.le_add_right ..).trans reserve),
    (routeInput_room a u slot p F).1.trans base.symm,?_⟩
  have same : pub = B.bank (core (task.routeBank a.frame (withDemandBase other a.next)) origin edges cells) :=
    congrArg (fun reg => B.bank (core reg origin edges cells)) (withDemandBase_routeBank task a other a.next)
  rw [same] at path
  intro count
  exact path.demandPointers task a u slot p count (withDemandBase other a.next) origin edges cells room fits img
    ((Nat.le_add_right ..).trans reserve) rows

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeTimedModes
section
/-! # The two physical broadcast modes in the timed signed diagonal contraction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator TeamScales Filter Diagonal.Layout
open scoped Classical BigOperators

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- True native value of the installed startup and evaluator, on the original
header determined by the processor input and the external wire assignment. -/
noncomputable def packetNative (G : Wiring R r t d link inner n Edge) (eval : Code) (mac : TeamOpcode.Macros w 8)
    (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ticks burst clock : ℕ) (ext : Exterior R r link → Bool) (u : Fin (R+1)) : ℤ :=
  let a := args u
  let F := G.processorFields u pin ext a.ibase a.hbase a.starbase
  nativeValue (processorMachine (withStartup eval) (pub u) mac (reg u) F) ticks burst clock

/-- Only the positive branch tag contributes to the evaluator term. Its signed
integer counts the same native program with the same original charged cutoff. -/
noncomputable def positiveMaskedNativeValue (G : Wiring R r t d link inner n Edge) (eval : Code) (mac : TeamOpcode.Macros w 8)
    (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ticks burst clock : ℕ) (ext : Exterior R r link → Bool) (u : Fin (R+1)) : ℤ :=
  if modeTag (w:=w) G args pin ext u=0 then 0 else packetNative G eval mac pub reg args pin ticks burst clock ext u

/-- On each true physical packet, every nonzero signed native value forces the common
broadcast guard. The proof covers both tags and uses no assumption about success. -/
theorem packetNative_guarded (physical : UniversalMachine.Program) {a e : ℕ} (eval : Code)
    (mac : TeamOpcode.Macros w 8) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n e) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1))
    (he : eval.withoutAccept = true) :
    let P := (withStartup eval).program
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let a := args u
    let f := G.transferFrame u a.header a.dst
    let L := G.pinLayout u a.ibase a.hbase a.starbase
    a.Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n) →
    packetUnitBudget a.advice.count w f L ≤ S.limit.val →
    packetNative G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u ≠ 0 →
      f.Agrees (readings (modeMemory (w:=w) G args pin ext u)) := by
  intro P G a f L ready time nonzero
  let p := pack u
  by_cases zero : modeTag (w:=w) G args pin ext u = 0
  · obtain ⟨stride,count,cap,identity⟩ := ready.pinRoom
    have unit := jointPacket_unit_valueWith physical P S pack link n e fit u pin ext a.header a.dst a.ibase a.hbase a.starbase
      (S.publicWords u) mac (S.registers u) a.advice eval he S.limit.val S.burst.val (n^25)
      ready.operands ready.physical ready.gather ready.extended ready.literalOffset ready.packet ready.reference zero
      stride count cap ready.apart (fun _ => identity) time
    apply mode_agrees_of_unit G args pin ext p.reference ready.physical
    by_contra failed
    exact nonzero (unit.trans (ite_eq_right failed))
  · have small : jointBudget a.advice.count w+f.readTicks+2 ≤ S.limit.val := by
      unfold packetUnitBudget at time
      omega
    have checked := jointPacket_eval_valueWith physical P S pack link n e fit u pin ext a.header a.dst a.ibase a.hbase a.starbase
      (S.publicWords u) mac (S.registers u) a.advice eval he S.limit.val S.burst.val (n^25)
      ready.operands ready.physical ready.gather ready.extended ready.literalOffset ready.packet ready.reference zero small
    by_contra failed
    exact nonzero (checked.1 failed)

/-- A nonzero positive masked coefficient actually ran the selected evaluator
after the common packet copy. Its remaining tick allowance subtracts the physical
prefix already consumed, and the copied header and reference are available in RAM. -/
theorem positiveMasked_residual (physical : UniversalMachine.Program) {a e : ℕ} (eval : Code)
    (mac : TeamOpcode.Macros w 8) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n e) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1)) (he : eval.withoutAccept = true) :
    let P := (withStartup eval).program
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let a := args u
    let f := G.transferFrame u a.header a.dst
    let L := G.pinLayout u a.ibase a.hbase a.starbase
    let F := G.processorFields u pin ext a.ibase a.hbase a.starbase
    let scalar := positiveMaskedNativeValue G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u
    a.Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n) →
    packetUnitBudget a.advice.count w f L ≤ S.limit.val → scalar ≠ 0 →
    modeTag (w:=w) G args pin ext u ≠ 0 ∧ f.Agrees (readings (modeMemory (w:=w) G args pin ext u)) ∧
    ∃ used b mb, used ≤ jointBudget a.advice.count w+f.readTicks+2 ∧ F.ContainsInput mb ∧
      Frame L (readings (S.publicWords u)) (readings mb) ∧
      (∀ j < a.header, readings mb (a.dst+j) = readings (modeMemory (w:=w) G args pin ext u) (f.addr f.partner j)) ∧
      scalar = boundedValue eval (S.publicWords u) mac b mb (S.limit.val-used) S.burst.val (n^25) := by
  intro P G a f L F scalar ready time nonzero
  have tag : modeTag (w:=w) G args pin ext u ≠ 0 := fun zero => nonzero (ite_eq_left zero)
  have live : scalar = packetNative G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u :=
    ite_eq_right tag
  have guard := packetNative_guarded physical eval mac S pack fit args pin ext u he ready time (live ▸ nonzero)
  have small : jointBudget a.advice.count w+f.readTicks+2 ≤ S.limit.val := by unfold packetUnitBudget at time; omega
  have replay := jointPacket_eval_valueWith physical P S pack link n e fit u pin ext a.header a.dst a.ibase a.hbase a.starbase
    (S.publicWords u) mac (S.registers u) a.advice eval he S.limit.val S.burst.val (n^25) ready.operands ready.physical
    ready.gather ready.extended ready.literalOffset ready.packet ready.reference tag small
  obtain ⟨used,b,mb,ticks,input,frame,copied,_,eq⟩ := replay.2 guard
  exact ⟨tag,guard,used,b,mb,ticks,input,frame,copied,live.trans eq⟩

/-- The native sum has one reference column and an independent positive-evaluator
contribution. All physical zero-tag and positive-tag products come from actual
finite RAM executions on real installed wires, and mixed successful tags are impossible. -/
theorem eventually_packet_modes {ξ η : ℝ} (hξ : 0 < ξ) (small : ξ ≤ 1) (eta : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (physical : UniversalMachine.Program) (R r w a d e : ℕ) (eval : Code)
      (mac : TeamOpcode.Macros w 8) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
      (fit : fitsWith physical 64 32 r w a R (TeamScales.link ξ (R+1) n) n e)
      (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool), eval.withoutAccept = true →
      R+1 ≤ width n η → ticks ξ r n ≤ S.limit.val →
      let G := wiringWith physical (withStartup eval).program (S.withPacket pack) d (TeamScales.link ξ (R+1) n) n e fit
      (∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
      (∑ ext, ∏ u, packetNative G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u) =
        (if pin = (pack 0).reference then 1 else 0) +
        ∑ ext, ∏ u, positiveMaskedNativeValue G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u := by
  filter_upwards [eventually_wired_unit_columnWith hξ small eta,eventually_packetUnitBudget_le_ticks hξ small eta] with n unit budget
  intro physical R r w a d e eval mac S pack fit args pin he bound cutoff G fitted
  let V := packetNative G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25)
  have agreed (ext : Exterior R r (TeamScales.link ξ (R+1) n) → Bool) (u : Fin (R+1)) (hz : V ext u ≠ 0) :
      (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w:=w) G args pin ext u)) := by
    let a := args u
    let f := G.transferFrame u a.header a.dst
    let L := G.pinLayout u a.ibase a.hbase a.starbase
    have team : (f.teams:ℝ) ≤ (n:ℝ)^η :=
      (Nat.cast_le.mpr bound).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have h := fitted u
    have time := budget w d ((S.publicWords u) 0).val (pack u) a.advice f L h.physical rfl team h.packet h.gather.count rfl
    exact packetNative_guarded physical eval mac S pack fit args pin ext u he h (time.trans cutoff) hz
  have split := sum_mode_products G pin args (fun u => ((S.publicWords u) 0).val) (fun u => (fitted u).physical) V agreed
  apply split.trans
  apply congrArg₂ (· + ·)
  · exact unit physical R r w a d e eval mac S pack fit args pin he bound cutoff fitted
  · rfl

/-- Apply the mode decomposition to the sewn signed contraction of the genuine
trusted-clock packet program. The unit-tag part is the Kronecker reference column;
the positive part retains exactly the original finite RAM path clocks and weights. -/
theorem eventually_sewn_packet_modes {Q Γ : Type} [Fintype Q] {m g : ℕ} {ξ η : ℝ}
    (hξ : 0 < ξ) (small : ξ ≤ 1) (eta : η ≤ 1-ξ) (eval : Code) (he : eval.withoutAccept = true)
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (mark : Fin 8 → Γ) (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    let P := (withStartup eval).program
    let physical := TeamSite.TimedProcessor.machine P lib mark
    ∀ᶠ t : ℕ in atTop, ∀ (R r w a d e : ℕ) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
      (fit : fitsWith physical 64 32 r w a R (TeamScales.link ξ (R+1) (t+1)) (t+1) e) (_hr : 0 < r)
      (_geo : TeamSiteConsistency.Geometry r (t+1) ((withStartup eval).slots+1) w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ t+1 → 2+e+Nat.clog 2 r ≤ t+1 →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ t+1 → S.block.val ≤ t+1 →
      R+1 ≤ width (t+1) η → ticks ξ r (t+1) ≤ S.limit.val →
      ∀ (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool),
        let G := wiringWith physical P (S.withPacket pack) d (TeamScales.link ξ (R+1) (t+1)) (t+1) e fit
        (∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w (t+1))) →
        (∀ ext u j, ((G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase).row j).length ≤ 3*S.block.val) →
        Diagonal.signedContraction G.slot pin =
          (if pin=(pack 0).reference then 1 else 0) +
          ∑ ext, ∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib ((t+1)^25+1))
            S.publicWords S.registers args pin S.limit.val S.burst.val ((t+1)^25) ext u := by
  intro P physical
  filter_upwards [TeamSite.TimedProcessor.eventually_sewn_contraction P lib mark distinct,
    (tendsto_add_atTop_nat 1).eventually (eventually_packet_modes hξ small eta)] with t sewn modes
  intro R r w a d e S pack fit hr geo hw hd hL hblock hteams hlimit args pin G fitted own
  let mac : TeamOpcode.Macros w 8 := TeamSiteEvents.macros lib ((t+1)^25+1)
  have machineValue := sewn R r w a d (TeamScales.link ξ (R+1) (t+1)) e (S.withPacket pack) fit hr geo hw hd hL hblock pin
    (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) own
  have split := modes physical R r w a d e eval mac S pack fit args pin he hteams hlimit fitted
  exact machineValue.trans split

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveHeaderRead
section
/-! # All common-header coordinates of a nonzero physical evaluation product -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Pins RoutingISA.Evaluator ProcessorSlots Routing
open scoped BigOperators Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
  (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)

/-- Original RAM word at a given position in the team's physical reference block. -/
noncomputable def headerReading (u : Fin (R+1)) (i : ℕ) : ℕ :=
  let f := G.transferFrame u (args u).header (args u).dst
  readings (modeMemory (w:=w) G args pin ext u) (f.addr f.partner i)

/-- Two accepted broadcasts agree at each physically reserved coordinate, through
the actual words shared by the two team input images. -/
theorem headerReading_eq {u v : Fin (R+1)} {base : ℕ} (i : ℕ)
    (fu : (G.transferFrame u (args u).header (args u).dst).Fits w base)
    (iu : i < (args u).header) (iv : i < (args v).header)
    (hu : (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w:=w) G args pin ext u)))
    (hv : (G.transferFrame v (args v).header (args v).dst).Agrees (readings (modeMemory (w:=w) G args pin ext v))) :
    headerReading (w:=w) G args pin ext u i = headerReading (w:=w) G args pin ext v i := by
  by_cases same : u=v
  · rw [same]
  let p : Fin (r*link) := ⟨i,by simpa only [BroadcastFrame.capacity,Wiring.transferFrame,Nat.mul_comm] using iu.trans_le fu.cap⟩
  let A := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
  let B := G.processorFields v pin ext (args v).ibase (args v).hbase (args v).starbase
  have shared := G.read_exterior_swap u v same pin ext _ _ _ _ _ _ (processorMemory A w) (processorMemory B w)
    (A.containsInput_initial w) (B.containsInput_initial w) p
  exact (hu v v.isLt (fun eq => same (Fin.ext eq.symm)) i iu).symm.trans
    ((congrArg Fin.val shared).trans (hv u u.isLt (fun eq => same (Fin.ext eq)) i iv))

/-- Every reference word is the bit of any chosen physical block, on the genuine
initial RAM image of the team. Hence there is one common entire bit list. -/
theorem headerReading_observed (L : WireLayout (R+1) r link) (hw : 0 < w)
    (width : ∀ u, (args u).header = L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (guard : ∀ u, (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w:=w) G args pin ext u)))
    (fixed : Block (R+1)) (u : Fin (R+1)) (i : Fin L.header) :
    headerReading (w:=w) G args pin ext u i = ((L.exteriorEquiv ext).broadcast fixed i).toNat := by
  let lo := fixed.val.1
  let hi := fixed.val.2
  have lohi : lo < hi := fixed.property
  have near := headerReading_eq G args pin ext i.val (fit u) (i.isLt.trans_eq (width u).symm)
    (i.isLt.trans_eq (width lo).symm) (guard u) (guard lo)
  let A := G.processorFields lo pin ext (args lo).ibase (args lo).hbase (args lo).starbase
  have read := G.read_message_header L lo hi lohi.ne pin ext _ _ _ (processorMemory A w) (A.containsInput_initial w) hw i
  have edge : blockOf lo hi lohi.ne = fixed := by apply Subtype.ext; simp [blockOf,lohi,lo,hi]
  rw [edge] at read
  have same := guard lo hi hi.isLt (fun eq => lohi.ne (Fin.ext eq.symm)) i.val (i.isLt.trans_eq (width lo).symm)
  exact near.trans (same.symm.trans read)

/-- All positive agreeing teams read the same observed list, beginning with the
positive tag. Every equality refers to the original physical processor RAM. -/
theorem observed_positive (L : WireLayout (R+1) r link) (hw : 0<w)
    (sizes : ∀ i, (args i).header = L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
    (guards : ∀ i, (G.transferFrame i (args i).header (args i).dst).Agrees (readings (modeMemory (w:=w) G args pin ext i)))
    (tag : modeTag (w:=w) G args pin ext 0 ≠ 0) (fixed : Block (R+1)) :
    (∀ b, (L.exteriorEquiv ext).broadcast b = (L.exteriorEquiv ext).broadcast fixed) ∧
      (JointHeader.observed L ext fixed).head? = some true ∧
      ∀ u (j : Fin L.header), headerReading (w:=w) G args pin ext u j = ((L.exteriorEquiv ext).broadcast fixed j).toNat := by
  have read := headerReading_observed G args pin ext L hw sizes base fit guards
  have room := (fit 0).branch.trans_eq (sizes 0)
  have first := read fixed 0 ⟨0,room⟩
  change modeTag (w:=w) G args pin ext 0 = _ at first
  have on : (L.exteriorEquiv ext).broadcast fixed ⟨0,room⟩ = true := by
    cases z : (L.exteriorEquiv ext).broadcast fixed ⟨0,room⟩ with
    | false => exact (tag (first.trans (congrArg Bool.toNat z))).elim
    | true => rfl
  refine ⟨?_,?_,read fixed⟩
  · intro b
    funext j
    exact (show Function.Injective Bool.toNat by decide) ((read b 0 j).symm.trans (read fixed 0 j))
  · change (List.ofFn ((L.exteriorEquiv ext).broadcast fixed)).head? = some true
    rw [List.head?_eq_some_head (by simp [room.ne']),List.head_ofFn]
    exact congrArg some on

namespace ProcessorSlots

/-- A nonzero product of the actual positive evaluators determines the full common
header on every unordered block. Every true residual native machine received exactly
that copied list, with the tick charge subtracted from its original window. -/
theorem positive_product_header (physical : UniversalMachine.Program) {a e : ℕ} (eval : Code)
    (mac : TeamOpcode.Macros w 8) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n e) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (L : WireLayout (R+1) r link)
    (fixed : Block (R+1)) (hw : 0 < w) (width : ∀ u, (args u).header = L.header) (he : eval.withoutAccept = true) :
    let P := (withStartup eval).program
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let val := positiveMaskedNativeValue G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext
    let bits := JointHeader.observed L ext fixed
    (∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
    (∀ u, packetUnitBudget (args u).advice.count w (G.transferFrame u (args u).header (args u).dst)
      (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase) ≤ S.limit.val) →
    (∏ u, val u) ≠ 0 →
    (∀ b, (L.exteriorEquiv ext).broadcast b = JointHeader.headerBits bits (JointHeader.observed_length ..)) ∧
      bits.head? = some true ∧ ∀ u, let f := G.transferFrame u (args u).header (args u).dst
        ∃ used bank mem, used ≤ jointBudget (args u).advice.count w+f.readTicks+2 ∧
          (G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase).ContainsInput mem ∧
          Frame (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase) (readings (S.publicWords u)) (readings mem) ∧
          JointHeader.FlatAt mem (args u).dst bits ∧
          val u = boundedValue eval (S.publicWords u) mac bank mem (S.limit.val-used) S.burst.val (n^25) := by
  intro P G val bits fitted time nz
  have live (u : Fin (R+1)) : val u ≠ 0 := fun hz => nz (Finset.prod_eq_zero (Finset.mem_univ u) hz)
  have residual := fun u => positiveMasked_residual physical eval mac S pack fit args pin ext u he (fitted u) (time u) (live u)
  obtain ⟨common,active,read⟩ := observed_positive G args pin ext L hw width (fun u => ((S.publicWords u) 0).val)
    (fun u => (fitted u).physical) (fun u => (residual u).2.1) (residual 0).1 fixed
  refine ⟨fun b => (common b).trans (JointHeader.observed_bits ..).symm,active,?_⟩
  · intro u f
    obtain ⟨used,bank,mem,ticks,physical',frame,copied,eq⟩ := (residual u).2.2
    refine ⟨used,bank,mem,ticks,physical',frame,JointHeader.flatAt_of_values hw mem (args u).dst bits ?_,eq⟩
    intro i
    have j : i.val < L.header := i.isLt.trans_eq (JointHeader.observed_length ..)
    exact (copied i.val (j.trans_eq (width u).symm)).trans ((read u ⟨i.val,j⟩).trans (by simp [bits,JointHeader.observed]))

end ProcessorSlots
end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveHeaderSyntax
section
/-! # Parsing the full physical positive header at its exact reserved width -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP.BurstRAM Cube.Physical Cube.DeclarationBits

/-- The three fields after the positive tag. The cube declaration uses only its
actual upper-triangle spelling. The final bank has one word per team and tally coordinate. -/
@[ext] structure PositiveFields (reserve axes groups cap teams dim tally : ℕ) where
  /-- Padded profile bank read by the geometry guard. -/
  profile : Fin reserve → Bool
  /-- Raw coordinate and all compact row declarations, before semantic checks. -/
  cube : Broadcast axes groups cap
  /-- All transmitted little-endian subtotal bits in row-major order. -/
  subtotals : Fin (teams*dim*tally) → Bool

namespace PositiveFields

variable {reserve axes groups cap teams dim tally : ℕ}
local notation "Fields" => PositiveFields reserve axes groups cap teams dim tally

/-- Full positive-header length including its single branch bit. -/
def width (reserve axes groups cap teams dim tally : ℕ) :=
  1+reserve+Cube.DeclarationBits.length axes groups cap+teams*dim*tally

/-- Raw input bits of this header, before evaluating any guessed field. -/
def bits (p : Fields) : List Bool :=
  true :: (List.ofFn p.profile ++ (Cube.DeclarationBits.spelling p.cube ++ List.ofFn p.subtotals))

theorem bits_length (p : Fields) : p.bits.length = width reserve axes groups cap teams dim tally := by
  simp only [bits,List.length_cons,List.length_append,List.length_ofFn,Cube.DeclarationBits.spelling_length,width]
  omega

private def listWord {width : ℕ} (xs : List Bool) (h : xs.length = width) (j : Fin width) : Bool :=
  xs[j.val]'(j.isLt.trans_eq h.symm)

private theorem ofFn_listWord {width : ℕ} (xs : List Bool) (h : xs.length = width) : List.ofFn (listWord xs h) = xs := by
  subst width
  exact List.ofFn_get xs

private theorem ofFn_wordEquiv (c : Broadcast axes groups cap) :
    List.ofFn (Cube.DeclarationBits.wordEquiv axes groups cap c) = Cube.DeclarationBits.spelling c :=
  ofFn_listWord _ (Cube.DeclarationBits.spelling_length c)

/-- Equal complete physical headers have equal raw profile, cube fields and subtotal bits. -/
theorem bits_injective : Function.Injective (bits (reserve:=reserve) (axes:=axes) (groups:=groups) (cap:=cap)
    (teams:=teams) (dim:=dim) (tally:=tally)) := by
  intro p q h
  have eq := (List.cons.inj h).2
  have cut := List.append_inj eq (by simp)
  have rest := List.append_inj cut.2 (by simp [Cube.DeclarationBits.spelling_length])
  exact PositiveFields.ext (List.ofFn_inj.mp cut.1) (Cube.DeclarationBits.spelling_injective rest.1)
    (List.ofFn_inj.mp rest.2)

/-- Every positive physical header of exactly the specified length has precisely
one raw parse, even when its cube codes or tally numbers are invalid. -/
theorem unique_parse (raw : List Bool) (size : raw.length = width reserve axes groups cap teams dim tally)
    (tag : raw.head? = some true) : ∃! p : Fields, p.bits = raw := by
  cases raw with
  | nil => simp at tag
  | cons first rest =>
    obtain rfl : first = true := by simpa using tag
    let D := Cube.DeclarationBits.length axes groups cap
    let x := rest.take reserve
    let y := (rest.drop reserve).take D
    let z := (rest.drop reserve).drop D
    have len : rest.length = reserve + D + teams*dim*tally := by simp only [List.length_cons,width] at size; dsimp [D]; omega
    have hx : x.length = reserve := by simp [x,len]; omega
    have hy : y.length = D := by simp [y,len]; omega
    have hz : z.length = teams*dim*tally := by simp [z,len]
    let cube := (Cube.DeclarationBits.wordEquiv axes groups cap).symm (listWord y hy)
    let p : Fields := ⟨listWord x hx,cube,listWord z hz⟩
    have hc : Cube.DeclarationBits.spelling cube = y := by
      rw [← ofFn_wordEquiv cube]
      exact (congrArg List.ofFn ((Cube.DeclarationBits.wordEquiv axes groups cap).apply_symm_apply _)).trans
        (ofFn_listWord y hy)
    have whole : p.bits = true :: rest := by
      change true :: (List.ofFn (listWord x hx) ++ (Cube.DeclarationBits.spelling cube ++ List.ofFn (listWord z hz))) = _
      rw [ofFn_listWord,hc,ofFn_listWord]
      simp [x,y,z]
    exact ⟨p,whole,fun q h => bits_injective (h.trans whole.symm)⟩

/-- The actual row-major fields fed to the tally bit decoder. -/
def tallyWords (p : Fields) := splitFields tally (teams*dim) (List.ofFn p.subtotals)

theorem tallyWords_flatten (p : Fields) : p.tallyWords.flatten = List.ofFn p.subtotals :=
  splitFields_flatten tally (teams*dim) _ List.length_ofFn

theorem tallyWords_length (p : Fields) : p.tallyWords.length = teams*dim := by simp [tallyWords,splitFields]

theorem tallyWords_width (p : Fields) : ∀ xs ∈ p.tallyWords, xs.length = tally :=
  splitFields_width tally (teams*dim) _ List.length_ofFn

/-- Read all three fields at the real addresses written by the physical startup copy. -/
theorem copied {w : ℕ} (hw : 0<w) (p : Fields) {mem : Memory w} {dst : ℕ} (h : FlatAt mem dst p.bits) :
    PackedHistoryCircuit.profileRAM mem dst = p.profile ∧
      FlatAt mem (dst+1+reserve) (Cube.DeclarationBits.spelling p.cube) ∧
      DiagonalTallyBits.WordsAt mem (dst+1+reserve+Cube.DeclarationBits.length axes groups cap) p.tallyWords := by
  have tail := FlatAt.right (xs:=[true]) (ys:=List.ofFn p.profile ++ (Cube.DeclarationBits.spelling p.cube ++ List.ofFn p.subtotals)) h
  have dcl : FlatAt mem (dst+1+reserve) (Cube.DeclarationBits.spelling p.cube ++ List.ofFn p.subtotals) := by
    simpa only [List.length_ofFn,List.length_cons,List.length_nil] using tail.right
  refine ⟨?_,dcl.left,?_⟩
  · funext i
    have hi := tail.left ⟨i.val,by simp⟩
    change mem (dst+1+i.val) = DiagonalResidueRAM.word w (List.ofFn p.profile)[i.val].toNat at hi
    simp only [List.getElem_ofFn] at hi
    change decide ((mem (dst+1+i.val)).val=1) = p.profile i
    rw [hi,DiagonalResidueRAM.word_val _ _ ((Bool.toNat_lt _).trans_le (Nat.one_lt_two_pow hw.ne'))]
    cases p.profile i <;> rfl
  · apply fieldsFromFlat hw
    rw [tallyWords_flatten]
    simpa only [Cube.DeclarationBits.spelling_length] using dcl.right

end PositiveFields
end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallySignedHeaderSeed
section
/-! # The real signed reference packet and copied subtotal header at startup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM DiagonalTallyRAM DiagonalResidueRAM PackedHistoryCircuit
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader Packing

variable {w reserve axes groups cap width : ℕ} (l : Layout)
variable (p : PositiveFields reserve axes groups cap l.cube.teams l.dim width)
variable (pub : Arg → Word w) (raw team : ℕ)

/-- All post-cell reads supplied by the parsed boot image, apart from the packet
lookup tables and count published by subsequent native stages. -/
structure HeaderSeed (mem : Memory w) : Prop where
  /-- Length-only allocator words, including the machine's real word width. -/
  seed : SelectedSeed l.after pub mem raw l.dim l.cube.teams team width
  /-- The true dimension preceding the scalar positions in the cube suffix. -/
  parameters : (mem ((pub 0).val+95)).val=l.p.parameters
  /-- The entire transmitted claim in its native packed-word input format. -/
  subtotal : DiagonalTallyBits.WordsAt mem raw p.tallyWords

/-- Physical addresses read from the original signed header before the tally
evaluation. The second interval contains one RAM word per transmitted bit. -/
def headerSeedRead (frame raw length x : ℕ) : Prop :=
  (∃ i ∈ [33,34,36,38,39,40,44,95,101], x=frame+i) ∨ (raw ≤ x ∧ x<raw+length)

theorem headerSeedRead_below {frame raw length x floor : ℕ} (read : headerSeedRead frame raw length x)
    (frameFit : frame+112 ≤ floor) (rawFit : raw+length ≤ floor) : x<floor := by
  rcases read with ⟨i,hi,rfl⟩ | bounds
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  · omega

theorem headerSeedRead_other {frame raw length x j : ℕ} (read : headerSeedRead frame raw length x)
    (lower : frame+112 ≤ raw) (small : j<112) (away : j ∉ [33,34,36,38,39,40,44,95,101]) : x≠frame+j := by
  rcases read with ⟨i,hi,rfl⟩ | bounds
  · exact fun eq => away (Nat.add_left_cancel eq ▸ hi)
  · omega

/-- The retained original words suffice even on a history with an arbitrary
common claim. The last column has exactly the width in the parsed header. -/
theorem HeaderSeed.transfer {m mt : Memory w} (s : HeaderSeed l p pub raw team m)
    (kept : ∀ x,headerSeedRead (pub 0).val raw (l.cube.teams*l.dim*width) x → mt x=m x) :
    HeaderSeed l p pub raw team mt := by
  have field (i : ℕ) (hi : i ∈ [33,34,36,38,39,40,44,95,101]) :
      mt ((pub 0).val+i)=m ((pub 0).val+i) := kept _ (Or.inl ⟨i,hi,rfl⟩)
  obtain ⟨⟨dim,localAddr⟩,⟨rawAddr,teams,teamID,wid⟩,⟨descriptors,machineWidth⟩⟩ := s.seed
  refine ⟨⟨⟨field 33 (by decide) ▸ dim,field 34 (by decide) ▸ localAddr⟩,
    ⟨field 36 (by decide) ▸ rawAddr,field 38 (by decide) ▸ teams,field 39 (by decide) ▸ teamID,field 40 (by decide) ▸ wid⟩,
    ⟨field 44 (by decide) ▸ descriptors,field 101 (by decide) ▸ machineWidth⟩⟩,field 95 (by decide) ▸ s.parameters,?_⟩
  apply DiagonalTallyBits.words_congr _ _ raw width _ s.subtotal p.tallyWords_width
  intro x lo hi
  exact kept x (Or.inr ⟨lo,p.tallyWords_length ▸ hi⟩)

/-- The actual return of the positive-header boot installs all tally fields
and copies the arbitrary parsed bits from the physical reference blocks. -/
theorem headerSeed_boot {d : ℕ} {L : Pins.Layout} {F : Pins.ProcessorFields L} {f : BroadcastFrame}
    {A : AdviceLayout} {ref : ReferencePacket w d} {state : Bank w} {mem : Memory w}
    (old : Fin 81 → Word w) (D : Directory.Layout) (origin edges cells fresh profile gates outputs geomWidth off ell : ℕ)
    (rawAt : raw=f.dst+1+reserve+Cube.DeclarationBits.length axes groups cap)
    (literal : ref.extension = signedProfileExtension l old D origin edges cells raw team width fresh profile gates outputs geomWidth off ell)
    (boot : BootHeaderState F f A ref pub p.bits state mem)
    (dimFit : l.dim<2^w) (localFit : l.after.localBase<2^w) (rawFit : raw<2^w)
    (teamsFit : l.cube.teams<2^w) (member : team<l.cube.teams) (widthFit : width ≤ w) (wpos : 0<w) :
    HeaderSeed l p pub raw team mem := by
  let previous := fun k => (l.cube.extension old ⟨min (k-31) 80,by omega⟩).val
  have atField (i : Fin 81) (h : i.val+31 ∈ [33,34,35,36,38,39,40,44,45,46,71,80,89,90,95])
      (fit : l.reportFields raw team width previous (31+i.val)<2^w) :
      (mem ((pub 0).val+(31+i.val))).val=l.reportFields raw team width previous (31+i.val) := by
    rw [←Nat.add_assoc,boot.extension,literal]
    exact signedProfileExtension_report l old D origin edges cells raw team width fresh profile gates outputs geomWidth off ell i h fit
  have machine : (mem ((pub 0).val+101)).val=w := by
    change (mem ((pub 0).val+31+(70 : Fin 81).val)).val=w
    rw [boot.extension,literal,signedProfileExtension_geometry]
    exact Nat.mod_eq_of_lt Nat.lt_two_pow_self
  have addr : l.after.descriptors < 2^w := by
    apply lt_of_le_of_lt _ localFit
    unfold DiagonalTallyAllocation.AfterTasks.localBase DiagonalTallyAllocation.AfterTasks.fresh
    omega
  refine ⟨⟨⟨atField 2 (by decide) dimFit,atField 3 (by decide) localFit⟩,
    ⟨atField 5 (by decide) rawFit,atField 7 (by decide) teamsFit,atField 8 (by decide) (member.trans teamsFit),
      atField 9 (by decide) (widthFit.trans_lt Nat.lt_two_pow_self)⟩,⟨atField 13 (by decide) addr,machine⟩⟩,?_,?_⟩
  · exact atField 64 (by decide) ((Nat.le_add_right l.p.parameters l.p.report.gadgets).trans_lt dimFit)
  · exact rawAt ▸ (p.copied wpos boot.header).2.2

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveHeaderClaims
section
/-! # Header fields forced by actual distributed declaration and subtotal scans -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Physical.Owned Cube.TeamRows DiagonalResidueRAM
open DiagonalTallyMaterialize (Operand)

variable {reserve axes groups cap teams dim tally w : ℕ}
local notation "Fields" => PositiveFields reserve axes groups cap teams dim tally

/-- Numerical contents of the proposed physical subtotal words, including guesses
that a subsequent tally check will reject. -/
def rawCounts (p : Fields) (u : Fin teams) (c : Fin dim) : ℕ :=
  (DiagonalTallyRAM.fieldWord tally p.tallyWords u c).val

/-- Every exact-width raw subtotal suffix is already the little-endian encoding
of its unverified numerical values. This allows geometry reconstruction to run
on an arbitrary parsed header before any claimed subtotal has been checked. -/
theorem tallyWords_rawCounts (p : Fields) : p.tallyWords = DiagonalTallyRAM.broadcast tally p.rawCounts := by
  have bound (u : Fin teams) (c : Fin dim) : p.rawCounts u c < 2^tally :=
    (DiagonalTallyRAM.fieldWord tally p.tallyWords u c).isLt
  have eq (u : Fin teams) (c : Fin dim) : DiagonalTallyRAM.fieldWord tally p.tallyWords u c = word tally (p.rawCounts u c) :=
    Fin.ext (word_val _ _ (bound u c)).symm
  apply (DiagonalTallyRAM.unique_broadcast p.rawCounts le_rfl bound).unique
  · exact ⟨p.tallyWords_length,p.tallyWords_width,eq⟩
  · exact ⟨field_count p.rawCounts tally,field_width p.rawCounts tally,DiagonalTallyRAM.fieldWord_broadcast _ bound⟩

/-- No extra bit follows the last subtotal digit in the parsed positive branch. -/
theorem bits_eq_emitted (p : Fields) :
    p.bits = Cube.RouteRecords.emittedHeader p.profile p.cube tally p.rawCounts 0 := by
  simp only [bits,Cube.RouteRecords.emittedHeader,padded,evaluation,JointHeader.spelling,
    List.replicate_zero,List.append_nil,List.append_assoc,← tallyWords_rawCounts,tallyWords_flatten]

/-- Native signed allocator and subtotal returns at every team force all of the
original received words, including every transmitted digit of every local count. -/
theorem tally_of_returns (p : Fields) (rows : Fin teams → Fin dim → ℕ)
    (fit : tally ≤ w) (bounded : ∀ i c, rows i c < 2^tally) (arenas : Fin teams → DiagonalTallyRAM.Arena)
    (pub : Fin teams → Arg → Word w) (mac : Fin teams → TeamOpcode.Macros w 8) (state : Fin teams → Bank w)
    (mem : Fin teams → Memory w) (os : Fin teams → List Operand) (ptr : Fin teams → ℕ)
    (dimensions : ∀ i, (arenas i).dim = dim) (team : ∀ i, (arenas i).team = i.val)
    (source : ∀ i, DiagonalTallyRAM.AlignedAllocationInput (arenas i) (pub i) (mem i) (os i) p.tallyWords (ptr i))
    (actual : ∀ i (c : Fin dim), (arenas i).localRow (os i) c.val = rows i c)
    (returns : ∀ i, ∃ es t mt, Runs (pub i) (mac i) DiagonalTallyRAM.alignedAllocateAndEvaluate (state i) (mem i) es t mt) :
    List.ofFn p.subtotals = (DiagonalTallyRAM.broadcast tally rows).flatten := by
  rw [← tallyWords_flatten]
  exact congrArg List.flatten (DiagonalTallyRAM.broadcast_of_aligned_runs rows p.tallyWords p.tallyWords_length
    p.tallyWords_width fit bounded arenas pub mac state mem os ptr dimensions team source actual returns)

variable {blocks b h K s : ℕ}
local notation "cubeCap" => declarationCap axes groups blocks b h s

/-- The native row checks and the returned public least-coordinate scan force
every raw cube declaration bit, including when a code word has surplus range. -/
theorem cube_of_returns (p : PositiveFields reserve axes groups cubeCap teams dim tally)
    (select : Packet axes groups blocks → Selector axes K h) (axis : Fin (axes+1))
    (coord : readCode (axes+1) p.cube.1 = axis.val) (owner : Fin groups → Fin teams)
    (pub : Fin teams → Arg → Word w) (mac : Fin teams → TeamOpcode.Macros w 8)
    (checks : CheckedScans owner pub mac (axis,fun row j => readCode _ (p.cube.2 row j)) select b s)
    (labels : groups^(axes+1) ≤ 2^w) (packets : packetTrials axes groups blocks*(h*s) < 2^w)
    (capacity : cubeCap < 2^w) {arg : Arg → Word w} {routines : TeamOpcode.Macros w 8}
    {r : Bank w} {m : Memory w} {es t mt}
    (minimum : Runs arg routines CubeLengths.publicMinimum r m es t mt) (fit : CubeLengths.Fits w (readings arg) (readings m))
    (shape : (CubeLengths.layout (readings arg) (readings m)).entries = groups*groups*(axes+1))
    (directions : (CubeLengths.layout (readings arg) (readings m)).coordinates = axes+1)
    (index : (CubeLengths.layout (readings arg) (readings m)).chosen = axis.val)
    (table : CubeLengths.StoredRows (readings m) (CubeLengths.layout (readings arg) (readings m)).claimed
      (fun row j => readCode _ (p.cube.2 row j))) : p.cube = Cube.Physical.broadcast b s select :=
  (passesBroadcast_iff b s select p.cube).mp ⟨axis,coord,
    (checks.passes labels packets capacity minimum fit shape directions index table).1⟩

/-- Fixed reconstructed source history, selector tuple and actual subtotal rows
determine the entire physical header. -/
theorem emitted_of_checked {I : Type*} {valid : (Fin reserve → Bool) → Prop} (encode : I ≃ {x // valid x})
    (p : PositiveFields reserve axes groups cubeCap teams dim tally) (history : I) (accept : valid p.profile)
    (source : encode.symm ⟨p.profile,accept⟩ = history) (select : Packet axes groups blocks → Selector axes K h)
    (rows : Fin teams → Fin dim → ℕ) (cube : p.cube = Cube.Physical.broadcast b s select)
    (bank : List.ofFn p.subtotals = (DiagonalTallyRAM.broadcast tally rows).flatten) :
    p.bits = Cube.RouteRecords.emittedHeader (encode history).val (Cube.Physical.broadcast b s select) tally rows 0 := by
  have profile := congrArg Subtype.val ((encode.symm_apply_eq).mp source).symm
  simp only [bits,Cube.RouteRecords.emittedHeader,padded,evaluation,JointHeader.spelling,
    List.replicate_zero,List.append_nil,List.append_assoc,profile,cube,bank]

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveHeaderProfile
section
/-! # Recovery of the source profile from a genuine positive geometry return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP BurstRAM RoutingISA VerifierNetwork PackedHistoryCircuit TeamContraction ProcessorSlots
open GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM

variable {σ S V I : Type*} [Fintype σ] [Fintype S] [Fintype V]
variable {reserve active axes groups cap teams dim tally w o b d : ℕ} {L : Pins.Layout}
local notation "Fields" => PositiveFields reserve axes groups cap teams dim tally

/-- Every actual successful geometry reconstruction on the parsed physical packet
determines a unique original history for its checked profile encoding. The output
bank, choice tape and signed contribution belong to the same native return. -/
theorem profile_of_return (p : Fields) (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fits : active ≤ reserve) (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)
    (encode : I ≃ {v : Fin reserve → Bool // validProfile order fits (fun g => history.eval (Sum.elim x g) (.inr ()) = true) v})
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (mem : Memory w)
    (post : ProfileOperands P f A rp pub p.bits mem) (D : Packing.Directory.Layout) (head free team : ℕ)
    (boot : Stripe) (bootBits : List Bool) (strings : Fin D.entries → Fin D.description → Bool)
    (fresh off ell : ℕ) (old : Fin 81 → Word w) (froom : f.Fits w (pub 0).val) :
    let t := geometryTable history order fits emit x
    let st := Allocation.stripe fresh reserve t.size o b off ell
    let packed := Allocation.packed fresh reserve t.size o b w
    let bits := serialized (packet (w:=w) fresh packed t (profileSources f))
    let fs := Allocation.fields old fresh reserve t.size o b off ell
    JointImage D head free boot st bootBits bits strings team P → rp.extension = fs →
    (pub 0).val+112 ≤ f.dst → f.dst+1+reserve ≤ fresh → b ≤ w → 0 < ell →
    off+ell ≤ f.literal → GeometryOutput.packetCount reserve t.size o b*w ≤ f.processors*ell →
    Allocation.stop fresh reserve t.size o b w < 2^w → ∀ {es after result},
      Runs pub mac reconstruct bank mem es after result →
      (∃! q : I, (encode q).val = p.profile) ∧
        GeometryReturn pub mac bank mem fresh (Allocation.dest fresh reserve t.size o b)
          (GeometryAdviceRate.ticks t.size reserve o b w) (emittedWords history order fits emit x p.profile) es after result := by
  intro t st packed bits fs image extension past before width positive literal budget room es after result run
  have copied : ProfileOperands P f A rp pub (Cube.RouteRecords.emittedHeader p.profile p.cube tally p.rawCounts 0) mem :=
    p.bits_eq_emitted ▸ post
  obtain ⟨check,complete⟩ := checked_geometry_runs history order fits emit x P f A rp pub mac bank mem p.profile
    (Cube.DeclarationBits.spelling p.cube) tally 0 p.rawCounts copied D head free team boot bootBits strings
    fresh off ell old froom image extension past before width positive literal budget room
  have valid := check.mp ⟨es,_,run.execute⟩
  let q := encode.symm ⟨p.profile,valid⟩
  have correct : (encode q).val = p.profile := congrArg Subtype.val (encode.apply_symm_apply _)
  obtain ⟨trace,z,mz,success⟩ := complete valid
  have same := (success.unique _ es).mp run.execute
  obtain rfl := same.1
  obtain ⟨_,rfl,rfl⟩ := run.eq_of_shared_events success.run (tail:=[]) (tail':=[]) rfl
  exact ⟨⟨q,correct,fun z hz => encode.injective (Subtype.ext (hz.trans correct.symm))⟩,success⟩

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveHeaderInstalled
section
/-! # Positive header fields in every actual residual native evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Pins RoutingISA.Evaluator Routing JointHeader
open scoped BigOperators Classical

variable {R r d link n w reserve axes groups cap dim tally : ℕ}
local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally

/-- A nonzero native positive product has exactly one raw field tuple. Each team's
charged residual evaluator has these actual profile, cube and tally fields in RAM.
The allocation ends at the last subtotal bit. -/
theorem positive_product_parsed (physical : UniversalMachine.Program) {a e : ℕ} (eval : Code)
    (mac : TeamOpcode.Macros w 8) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n e) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (L : WireLayout (R+1) r link)
    (fixed : Block (R+1)) (hw : 0 < w) (width : ∀ u, (args u).header = L.header)
    (exactWidth : L.header = PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (he : eval.withoutAccept = true) :
    let P := (withStartup eval).program
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let val := positiveMaskedNativeValue G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext
    (∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
    (∀ u, packetUnitBudget (args u).advice.count w (G.transferFrame u (args u).header (args u).dst)
      (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase) ≤ S.limit.val) →
    (∏ u, val u) ≠ 0 → ∃! p : Fields,
      (∀ block : Block (R+1), JointHeader.observed L ext block = p.bits) ∧
      ∀ u, let a := args u
        ∃ used bank mem, used ≤ jointBudget a.advice.count w+(G.transferFrame u a.header a.dst).readTicks+2 ∧
          (G.processorFields u pin ext a.ibase a.hbase a.starbase).ContainsInput mem ∧
          Frame (G.pinLayout u a.ibase a.hbase a.starbase) (readings (S.publicWords u)) (readings mem) ∧
          FlatAt mem a.dst p.bits ∧ PackedHistoryCircuit.profileRAM mem a.dst = p.profile ∧
          FlatAt mem (a.dst+1+reserve) (Cube.DeclarationBits.spelling p.cube) ∧
          DiagonalTallyBits.WordsAt mem (a.dst+1+reserve+Cube.DeclarationBits.length axes groups cap) p.tallyWords ∧
          val u = boundedValue eval (S.publicWords u) mac bank mem (S.limit.val-used) S.burst.val (n^25) := by
  intro P G val fitted time nonzero
  obtain ⟨common,tag,residual⟩ := positive_product_header physical eval mac S pack fit args pin ext L fixed hw width he
    fitted time nonzero
  let raw := JointHeader.observed L ext fixed
  obtain ⟨p,parse,unique⟩ := PositiveFields.unique_parse raw ((JointHeader.observed_length ..).trans exactWidth) tag
  refine ⟨p,⟨?_,?_⟩,?_⟩
  · intro block
    exact (congrArg List.ofFn ((common block).trans (JointHeader.observed_bits ..))).trans parse.symm
  · intro u a
    obtain ⟨used,bank,mem,cost,input,frame,copy,value⟩ := residual u
    have whole : FlatAt mem a.dst p.bits := parse.symm ▸ copy
    obtain ⟨profile,cube,tallies⟩ := p.copied hw whole
    exact ⟨used,bank,mem,cost,input,frame,whole,profile,cube,tallies,value⟩
  · intro q h
    exact unique q (h.1 fixed).symm

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveHeaderReturns
section
/-! # Per-execution physical header inversion, including zero-valued continuations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator ProcessorSlots Routing JointHeader

variable {R r t d link inner n w reserve axes groups cap dim tally : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool} {ext : Exterior R r link → Bool}
variable {L : WireLayout (R+1) r link}
local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally

/-- The actual initial reference word of a team is the bit in that very team's
reference-partner block. This read precedes all local path weights. -/
theorem modeTag_observed (args : Fin (R+1) → UnitAddresses) (u : Fin (R+1)) (hw : 0<w)
    {base : ℕ} (fit : (G.transferFrame u (args u).header (args u).dst).Fits w base)
    (size : (args u).header = L.header) :
    ∃ (block : Block (R+1)) (positive : 0<L.header),
      modeTag (w:=w) G args pin ext u = ((L.exteriorEquiv ext).broadcast block ⟨0,positive⟩).toNat := by
  let f := G.transferFrame u (args u).header (args u).dst
  obtain ⟨ne,lt⟩ := f.partner_spec L.three
  let v : Fin (R+1) := ⟨f.partner,lt⟩
  have diff : u ≠ v := fun eq => ne (congrArg Fin.val eq.symm)
  let a := args u
  let F := G.processorFields u pin ext a.ibase a.hbase a.starbase
  have bound := fit.branch.trans_eq size
  exact ⟨blockOf u v diff,bound,G.read_message_header L u v diff pin ext a.ibase a.hbase a.starbase
    (processorMemory F w) (F.containsInput_initial w) hw ⟨0,bound⟩⟩

/-- Every collection of actual returning header copies on the positive branch has
one parse. The conclusion is per execution and also applies to a zero-valued
residue continuation or to opposing signs elsewhere in the same coefficient. -/
theorem positive_prefix_parsed (header : ReturnedHeaders G pin ext L w) (args : Fin (R+1) → UnitAddresses)
    (u : Fin (R+1)) (base : ℕ) (hw : 0 < w) (fit : (G.transferFrame u (args u).header (args u).dst).Fits w base)
    (size : (args u).header = L.header) (positive : modeTag (w:=w) G args pin ext u ≠ 0)
    (exactWidth : L.header = PositiveFields.width reserve axes groups cap (R+1) dim tally) :
    ∃! p : Fields, (∀ block, JointHeader.observed L ext block = p.bits) ∧
      ∀ i, let m := (header.returned i).val.2.2
        FlatAt m (header.dest i) p.bits ∧ PackedHistoryCircuit.profileRAM m (header.dest i) = p.profile ∧
        FlatAt m (header.dest i+1+reserve) (Cube.DeclarationBits.spelling p.cube) ∧
        DiagonalTallyBits.WordsAt m (header.dest i+1+reserve+Cube.DeclarationBits.length axes groups cap) p.tallyWords := by
  obtain ⟨fixed,room,bit⟩ := modeTag_observed (G:=G) (pin:=pin) (ext:=ext) args u hw fit size
  have on : (L.exteriorEquiv ext).broadcast fixed ⟨0,room⟩ = true := by
    cases z : (L.exteriorEquiv ext).broadcast fixed ⟨0,room⟩ with
    | false => exact (positive (bit.trans (congrArg Bool.toNat z))).elim
    | true => rfl
  have tag : (JointHeader.observed L ext fixed).head? = some true := by
    change (List.ofFn ((L.exteriorEquiv ext).broadcast fixed)).head? = some true
    rw [List.head?_eq_some_head (by simp [room.ne']),List.head_ofFn]
    exact congrArg some on
  obtain ⟨common,copied⟩ := JointHeader.observed_of_returns fixed header.ibase header.hbase header.starbase header.dest
    header.args header.macros header.regs header.input hw header.physical header.resident header.room header.returned
  obtain ⟨p,parse,unique⟩ := PositiveFields.unique_parse (JointHeader.observed L ext fixed)
    ((JointHeader.observed_length ..).trans exactWidth) tag
  refine ⟨p,⟨fun b => (congrArg List.ofFn (broadcast_eq common b fixed)).trans parse.symm,?_⟩,?_⟩
  · intro i m
    have read : FlatAt m (header.dest i) p.bits := parse.symm ▸ copied i
    exact ⟨read,p.copied hw read⟩
  · intro q h
    exact unique q (h.1 fixed).symm

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointExterior
section
/-! # Joint signed preparations on the full physical shared exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped Classical BigOperators

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- Every processor selected the positive branch and passed its true
prefix comparison on this shared exterior assignment. -/
def PositiveExterior (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (w : ℕ) (ext : Exterior R r link → Bool) : Prop :=
  ∀ u, modeTag (w:=w) G args pin ext u ≠ 0 ∧
    (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w:=w) G args pin ext u))

/-- A shared assignment that fails even one real startup comparison has
zero contribution to the positive mode. -/
theorem positive_mask_reject (physical : Program) {a e : ℕ} (eval : Code) (mac : TeamOpcode.Macros w 8)
    (data : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n e) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (he : eval.withoutAccept = true) :
    let G := wiringWith physical (withStartup eval).program (data.withPacket pack) d link n e fit
    (∀ u, (args u).Fitted G u (pack u) (data.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
    (∀ u, packetUnitBudget (args u).advice.count w (G.transferFrame u (args u).header (args u).dst)
      (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase) ≤ data.limit.val) →
    ∀ ext, ¬ PositiveExterior G args pin w ext → (∏ u, positiveMaskedNativeValue G eval mac data.publicWords
      data.registers args pin data.limit.val data.burst.val (n^25) ext u) = 0 := by
  intro G ready time ext bad
  by_contra h
  apply bad
  intro u
  have nz : positiveMaskedNativeValue G eval mac data.publicWords data.registers args pin data.limit.val
      data.burst.val (n^25) ext u ≠ 0 := fun hz => h (Finset.prod_eq_zero (Finset.mem_univ u) hz)
  have tag : modeTag (w:=w) G args pin ext u ≠ 0 := fun z => nz (ite_eq_left z)
  refine ⟨tag,packetNative_guarded physical eval mac data pack fit args pin ext u he (ready u) (time u) ?_⟩
  simpa only [positiveMaskedNativeValue,ite_eq_right tag] using nz

variable {dim box lanes selectors symbols : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ} {gen : Fragment IO}

/-- An accepting positive path across the entire wired instance. Its exterior
is shared, its team prefixes include the genuine local pin guesses, and its
private cell guesses occur once for each physically owned cell. -/
abbrev AcceptedExterior {X : Type*} (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (joint : ∀ x (a : (u : Fin (R+1)) → (S x u).Prefix), JoinedCells (fun u => (S x u).pub)
      (fun u => (S x u).postMemory) (fun u => (S x u).generated) a) :=
  (x : X) × {a : PositiveAssignment (S x) (joint x) // positivePass (S x) (joint x) a}

/-- Sum over all actual shared wires, followed by all successful private
preparations and passing cells. A mathematically zero residue entry stays
in the accepted domain. The local post-boot state and its cutoff are supplied
by the physical startup execution. -/
theorem sum_accepted_exteriors (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (eval : Code) (mac : TeamOpcode.Macros w 8) (pub : Fin (R+1) → Arg → Word w)
    (reg : Fin (R+1) → Bank w) (limit burst : ℕ) (hn : 1 ≤ n)
    {supported : (Exterior R r link → Bool) → Prop}
    (S : {ext : Exterior R r link → Bool // supported ext} →
      Fin (R+1) → PositiveTeam id gen n w)
    (joint : ∀ x (a : (u : Fin (R+1)) → (S x u).Prefix), JoinedCells (fun u => (S x u).pub)
      (fun u => (S x u).postMemory) (fun u => (S x u).generated) a)
    (reject : ∀ ext, ¬ supported ext →
      (∏ u, positiveMaskedNativeValue G eval mac pub reg args pin limit burst (n^25) ext u) = 0)
    (boot : ∀ x u, positiveMaskedNativeValue G eval mac pub reg args pin limit burst (n^25) x.val u =
      boundedValue (signedBody id) (S x u).pub (install gen n (S x u).routines) (S x u).bank (S x u).memory
        ((S x u).limit-(S x u).used) (S x u).burst (n^25)) :
    (∑ ext, ∏ u, positiveMaskedNativeValue G eval mac pub reg args pin limit burst (n^25) ext u) =
      ∑ a : AcceptedExterior S joint, positiveAssignmentWeight (S a.1) (joint a.1) a.2.val := by
  let f := fun ext => ∏ u, positiveMaskedNativeValue G eval mac pub reg args pin limit burst (n^25) ext u
  have split := Fintype.sum_subtype_add_sum_subtype (supported) f
  have zero (a : {ext : Exterior R r link → Bool // ¬ supported ext}) : f a.val = 0 :=
    reject a.val a.property
  simp only [zero, Finset.sum_const_zero,add_zero] at split
  refine split.symm.trans ?_
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  refine (Finset.prod_congr rfl fun u _ => boot x u).trans ?_
  exact joint_accepted_sum (S x) (joint x) hn

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveExteriorHeader
section
/-! # Reindexing all positive physical exteriors by their exact received fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator Routing ProcessorSlots JointHeader

variable {R r t d link inner n w reserve axes groups cap dim tally : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
variable (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
variable (hw : 0<w) (size : ∀ i, (args i).header = L.header) (base : Fin (R+1) → ℕ)
variable (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
variable (width : L.header = PositiveFields.width reserve axes groups cap (R+1) dim tally)
local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally

include fixed hw size base fit width

/-- The positive physical predicate tests exactly one common positive bit string
of the complete specified width. It has no dependency on subsequent run weights. -/
theorem positiveExterior_iff_fields (ext : Exterior R r link → Bool) :
    ProcessorSlots.PositiveExterior G args pin w ext ↔ ∃! p : Fields, ∀ b, observed L ext b = p.bits := by
  constructor
  · intro good
    obtain ⟨common,tag,_⟩ := observed_positive G args pin ext L hw size base fit (fun u => (good u).2) (good 0).1 fixed
    obtain ⟨p,parse,unique⟩ := PositiveFields.unique_parse (observed L ext fixed) ((observed_length ..).trans width) tag
    exact ⟨p,fun b => (congrArg List.ofFn (common b)).trans parse.symm,fun q h => unique q (h fixed).symm⟩
  · rintro ⟨p,common,_⟩ u
    let f := G.transferFrame u (args u).header (args u).dst
    let F := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
    obtain ⟨ne,lt⟩ := f.partner_spec L.three
    let partner : Fin (R+1) := ⟨f.partner,lt⟩
    have diff : u ≠ partner := fun eq => ne (congrArg Fin.val eq.symm)
    have read (v : Fin (R+1)) (different : u ≠ v) (i : Fin L.header) :
        readings (modeMemory (w:=w) G args pin ext u) (f.addr v i) =
          ((L.exteriorEquiv ext).broadcast (blockOf u v different) i).toNat :=
      G.read_message_header L u v different pin ext _ _ _ (processorMemory F w) (F.containsInput_initial w) hw i
    have room := (fit u).branch.trans_eq (size u)
    let block := blockOf u partner diff
    have start := congrArg List.head? (common block)
    change (List.ofFn ((L.exteriorEquiv ext).broadcast block)).head? = some true at start
    rw [List.head?_eq_some_head (by simp [room.ne']),List.head_ofFn,Option.some.injEq] at start
    refine ⟨?_,?_⟩
    · have tag := read partner diff ⟨0,room⟩
      change modeTag (w:=w) G args pin ext u = ((L.exteriorEquiv ext).broadcast block ⟨0,room⟩).toNat at tag
      rw [start] at tag
      exact tag.trans_ne (by decide)
    · intro v hv different j hj
      let v' : Fin (R+1) := ⟨v,hv⟩
      have vu : u ≠ v' := fun eq => different (congrArg Fin.val eq.symm)
      let i : Fin L.header := ⟨j,hj.trans_eq (size u)⟩
      have all : (L.exteriorEquiv ext).broadcast (blockOf u v' vu) = (L.exteriorEquiv ext).broadcast block :=
        List.ofFn_inj.mp ((common _).trans (common block).symm)
      exact (read v' vu i).trans ((congrArg Bool.toNat (congrFun all i)).trans (read partner diff i).symm)

/-- Every genuine positive exterior occurs once, indexed by its parsed fields
and its assignment to the remaining physical positions. -/
noncomputable def positiveExteriorFieldsEquiv :
    {ext : Exterior R r link → Bool // ProcessorSlots.PositiveExterior G args pin w ext} ≃
      (Σ p : Fields, HeaderExterior L p.bits) := by
  let domain := {ext : Exterior R r link → Bool // ProcessorSlots.PositiveExterior G args pin w ext}
  let back (z : Σ p : Fields, HeaderExterior L p.bits) : domain :=
    ⟨z.2.val,(positiveExterior_iff_fields G args pin L fixed hw size base fit width z.2.val).mpr
      ⟨z.1,z.2.property,fun q h => PositiveFields.bits_injective ((h fixed).symm.trans (z.2.property fixed))⟩⟩
  refine (Equiv.ofBijective back ⟨?_,?_⟩).symm
  · rintro ⟨a,x⟩ ⟨b,y⟩ same
    have actual : x.val = y.val := congrArg Subtype.val same
    have equal : a=b := PositiveFields.bits_injective ((x.property fixed).symm.trans
      ((congrArg (fun ext => observed L ext fixed) actual).trans (y.property fixed)))
    subst b
    exact congrArg (Sigma.mk a) (Subtype.ext actual)
  · intro x
    obtain ⟨p,common,_⟩ := (positiveExterior_iff_fields G args pin L fixed hw size base fit width x.val).mp x.property
    exact ⟨⟨p,⟨x.val,common⟩⟩,rfl⟩

/-- Forgetting the parsed fields preserves the original value of every physical wire. -/
theorem positiveExteriorFieldsEquiv_symm_val (z : Σ p : Fields, HeaderExterior L p.bits) :
    ((positiveExteriorFieldsEquiv G args pin L fixed hw size base fit width).symm z).val = z.2.val := rfl

/-- Reindex the actual accepted exterior and all its original dependent team
and private-cell witnesses by their parsed fields. Zero-valued continuations
stay in precisely the same acceptance fiber. -/
noncomputable def acceptedExteriorFieldsEquiv {box lanes selectors symbols : ℕ}
    {id : Cube.TableEntry axes box lanes selectors symbols → ℕ} {gen : CellMacro.Generator.Fragment CellMacro.Generator.IO}
    (S : {ext : Exterior R r link → Bool // ProcessorSlots.PositiveExterior G args pin w ext} →
      Fin (R+1) → PositiveTeam id gen n w)
    (joined : ∀ x (a : (u : Fin (R+1)) → (S x u).Prefix), JoinedCells (fun u => (S x u).pub)
      (fun u => (S x u).postMemory) (fun u => (S x u).generated) a) :
    let E := positiveExteriorFieldsEquiv G args pin L fixed hw size base fit width
    AcceptedExterior S joined ≃ Σ p : Fields, (x : HeaderExterior L p.bits) ×
      {a : PositiveAssignment (S (E.symm ⟨p,x⟩)) (joined (E.symm ⟨p,x⟩)) //
        positivePass (S (E.symm ⟨p,x⟩)) (joined (E.symm ⟨p,x⟩)) a} := by
  intro E
  let path (u : Σ p : Fields, HeaderExterior L p.bits) :=
    {a : PositiveAssignment (S (E.symm u)) (joined (E.symm u)) // positivePass (S (E.symm u)) (joined (E.symm u)) a}
  exact (Equiv.sigmaCongrLeft' E).trans (Equiv.sigmaAssoc fun p x => path ⟨p,x⟩)

end TeamContraction

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0066
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalFlattenTagModels
section
/-! # Physical birth-tag predicates on the terminal flattened copy and port order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Programs

open Crossing Shortening Shortening.Adaptive Diagonal.CellEntries Diagonal.ExternalSew
open PackedHistoryCircuit.Normalized
open scoped Classical

variable {k D M np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Param Gadget : Type}
    (b : ℕ) [Fintype (Port k P b)] (p : Pack D (Port k P b) (width bits k b) (Entry Param Gadget))
    (rows : p.layout.Edge ↪ Fin M) (port : Port k P b ↪ Fin np) (progs : Site.Programs p.layout)
    (number : Gadget ↪ ℕ) (pred : p.layout.Site → (ℕ → Bool) → Prop)

/-- Flattening the labels of a tagged pack preserves every original
private-work predicate and tagged observation, on the exact final
copy-major physical port rows. -/
theorem TagModels.flatten (old : TagModels p.layout rows port progs p.table number pred) :
    let L := flattenPack b p
    TagModels L.layout rows (Flat.portRows b port)
      (fun v => (progs v).castWidth (Flat.incoming_eq b p v).symm) L.table number pred := by
  intro L v z x
  let prog := progs v
  have each (i : Fin prog.program.incoming) := flat_inputWords b p rows port v z x (Fin.cast prog.size i)
  exact (congrArg (fun w => Nonempty (Site.TagRead prog.birth (prog.retention.readInput w)
    (fun g => pred v (extendWork g)) (L.table v z x) number)) (funext each)).mpr (old v _ _)

/-- Reindexing the original predicate by an equivalence is ordinary
function composition with its inverse on the original site. -/
theorem carryPred_equiv {A B : Type*} (e : A ≃ B) (p : B → (ℕ → Bool) → Prop) :
    carryPred e.symm.toEmbedding p = p ∘ e := by
  funext a w
  have h := carryPred_old e.symm.toEmbedding p (e a) w
  exact propext (by simpa only [Equiv.toEmbedding_apply,Equiv.symm_apply_apply,Function.comp_apply] using h)

variable {m steps : ℕ} [NeZero D] {I K : Type} [Fintype I] [Field K]
    {A : ℕ → Type*} {B : Fin steps → Type} [∀ j, Fintype (B j)] {depth : ℕ → ℕ} {e : PaidIdentity K D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : PackedHistoryCircuit.Normalized.Program (B := B) e view) (save : DenseReplay.Saved F)
    (flat : Fin (k^steps) → A 0) (q : (F.system.histories steps le_rfl (leavesEquiv k _ steps flat)).Index)

omit [Fintype P] in
/-- The nested carried predicate on a terminal histogram is exactly the
one carried by the genuine retained-site injection from the flat leaf
array. This equality also covers nonoriginal sites. -/
theorem carryPred_normalizedHosts
    (pred : (parallelPacks fun i => (view 0 (flat i)).pack).layout.Site → (ℕ → Bool) → Prop) :
    carryPred (normalizedAncestry F save steps le_rfl (leavesEquiv k _ steps flat) q).site
      (pred ∘ originalNames (fun z => (view 0 z).pack) steps flat) =
    carryPred (normalizedHosts F save flat q).site pred := by
  let orig := originalNames (fun z => (view 0 z).pack) steps flat
  let kept := (normalizedAncestry F save steps le_rfl (leavesEquiv k _ steps flat) q).site
  change carryPred kept (pred ∘ orig) = carryPred (orig.symm.toEmbedding.trans kept) pred
  rw [←carryPred_equiv orig pred,carryPred_trans]

end Packing.Inherited.Site.Programs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTagSubdivision
section
/-! # Tagged observations through the true endpoint subdivision and relay programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing Diagonal.CellEntries Diagonal.ExternalSew Site.Programs
open scoped Classical

variable {D ne nn np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Param Gadget : Type*}
  (N : Network D P bits) (route : N.WireRoutes) (oldID : N.Edge ↪ Fin ne)
  (newID : (N.subdivide route).Edge ↪ Fin nn) (portID : P ↪ Fin np) (prior : Site.Programs N)
  (tags : N.Tables (Entry Param Gadget)) (num : Gadget ↪ ℕ) (pred : N.Site → (ℕ → Bool) → Prop)

local notation "G" => N.subdivide route
local notation "next" => subdividePrivatePrograms N route oldID newID portID prior
local notation "carry" => carryPred (Retains.site (Retains.subdivide N route)) pred

/-- Retained sites read exactly their original source-first incidence inputs.
Every new relay has one possible work word and reports no scalar. Its unique
passing condition compares both physical adjacent hops, including width zero. -/
theorem subdivide_tagModels (h : TagModels N oldID portID prior tags num pred) :
    TagModels G newID portID next (N.subdivideTables route tags) num carry := by
  rintro (v | j) z x
  · have original := h v (oldWires N route v z) (oldPorts N route v x)
    have words := read_inputs N route v oldID newID portID z x
    let p := prior v
    have wordEq := congrArg (fun a => p.retention.readInput (a ∘ Fin.cast p.size)) words
    have condition : (fun g : Fin p.birth.work → Bool => carry (.inl v) (extendWork g)) =
        fun g => pred v (extendWork g) := funext fun g =>
      propext (carryPred_old (Retains.subdivide N route).site pred v (extendWork g))
    rw [original_table N route v z x tags]
    change Nonempty (Site.TagRead p.birth
      (p.retention.readInput ((inputWords G newID portID (.inl v) z x ∘ read N route v oldID newID portID) ∘ Fin.cast p.size))
      (fun g => carry (.inl v) (extendWork g)) _ num)
    rw [wordEq,condition]
    exact original
  · let site := relaySite N route newID portID j
    let input := inputWords G newID portID (.inr j) z x
    let test := z (leftHop N route j) = z (rightHop N route j)
    let tag : Entry Param Gadget := if test then 1 else 0
    change Nonempty (Site.TagRead site input (fun g => carry (.inr j) (extendWork g)) tag num)
    refine ⟨⟨Fin.elim0,[],carryPred_new _ _ (fun u e => by change Sum.inl u = Sum.inr j at e; cases e) _,?_,?_⟩⟩
    · intro g os _
      have uniq : g = (Fin.elim0 : Fin 0 → Bool) := funext fun i => Fin.elim0 i
      rw [relay_observe N route newID portID j]
      change (if (relayRecord N route newID portID j).Valid [] (Inherited.bits g
        (inputWords G newID portID (.inr j) z x)) then some [] else none) = some os ↔ _
      have valid := relay_valid_inputs N route newID portID j z x g
      split
      · rename_i ok
        have pass : test := valid.mp ok
        simp [tag,pass,uniq,eq_comm]
        exact fun _ => rfl
      · rename_i bad
        have fail : ¬test := fun h => bad (valid.mpr h)
        simp [tag,fail]
    · intro _ label
      by_cases pass : test <;> simp only [tag,pass,ite_true,ite_false,List.filterMap_nil,List.count_nil] <;> rfl

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveExteriorPin
section
/-! # Moving the single native substituted-index guess outside the exterior route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator CompactMachine
open CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (ib hb sb : Fin (R+1) → ℕ)
variable {axes b h K sym : ℕ} {id : TableEntry axes b h K sym → ℕ} {gen : Fragment IO}

/-- Interpret the same bits on a real positive team whose startup measured the
specified physical pin bank. The cast changes only the dependent index proof. -/
def teamGuessEquiv (u : Fin (R+1)) (T : PositiveTeam id gen n w)
    (width : T.guessWidth = (G.pinLayout u (ib u) (hb u) (sb u)).guessWidth) :
    TeamGuess G ib hb sb u ≃ (Fin T.guessWidth → Bool) :=
  Equiv.arrowCongr (finCongr width.symm) (Equiv.refl Bool)

/-- Native positive team preparations on all real pin guesses. The only free
guess among the teams is the one true raw substituted-index word at team zero. -/
noncomputable def positiveJointPrefixes (T : Fin (R+1) → PositiveTeam id gen n w)
    (width : ∀ u, (T u).guessWidth = (G.pinLayout u (ib u) (hb u) (sb u)).guessWidth) :
    let pin := fun (bits : Fin d → Bool) u => teamGuessEquiv G ib hb sb u (T u) (width u) ((G.jointGuess ib hb sb).symm bits u)
    (∀ u : Fin (R+1), (T u).Prefix) ≃
      Σ bits : Fin d → Bool, ∀ u, SignedPreps id (T u).pub (T u).routines gen n (T u).bank (T u).memory (T u).pins (pin bits u) := by
  intro pin
  let prep (u : Fin (R+1)) := SignedPreps id (T u).pub (T u).routines gen n (T u).bank (T u).memory (T u).pins
  let cast (u : Fin (R+1)) := teamGuessEquiv G ib hb sb u (T u) (width u)
  let adapted := Equiv.piCongrRight fun u => (Equiv.sigmaCongrLeft (β:=prep u) (cast u)).symm
  exact adapted.trans (G.jointPrefixes ib hb sb (fun u bits => prep u (cast u bits)))

variable {X : Type} (T : X → Fin (R+1) → PositiveTeam id gen n w)
    (width : ∀ x u, (T x u).guessWidth = (G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)

/-- An exterior may alter every team's actual boot bank, pin return and
prepared memory. Its physical index width is fixed, so the independent raw pin
can nevertheless be chosen before that exterior, with no loss of paths. -/
noncomputable def exteriorPinPrefixes :
    let pin := fun (x : X) (bits : Fin d → Bool) u => teamGuessEquiv G ib hb sb u (T x u) (width x u)
      ((G.jointGuess ib hb sb).symm bits u)
    (Σ x : X, ∀ u, (T x u).Prefix) ≃
      Σ bits : Fin d → Bool, (x : X) × ∀ u, SignedPreps id (T x u).pub (T x u).routines gen n
        (T x u).bank (T x u).memory (T x u).pins (pin x bits u) := by
  intro pin
  let prepare x bits := ∀ u, SignedPreps id (T x u).pub (T x u).routines gen n
    (T x u).bank (T x u).memory (T x u).pins (pin x bits u)
  let swap : (Σ x : X, Σ bits : Fin d → Bool, prepare x bits) ≃ (Σ bits : Fin d → Bool, Σ x : X, prepare x bits) :=
    { toFun := fun ⟨x,bits,q⟩ => ⟨bits,x,q⟩
      invFun := fun ⟨bits,x,q⟩ => ⟨x,bits,q⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.sigmaCongrRight fun x => positiveJointPrefixes G ib hb sb (T x) (width x)).trans swap

/-- The original accepting cell, tally and private-bit fibers may be carried
unchanged through the pin/exterior reindexing by evaluating them on the recovered
original preparations. -/
noncomputable def exteriorPinAssignments (fiber : (x : X) → ((u : Fin (R+1)) → (T x u).Prefix) → Type*) :
    let E := exteriorPinPrefixes G ib hb sb T width
    (Σ x : X, (p : (u : Fin (R+1)) → (T x u).Prefix) × fiber x p) ≃
      Σ z, fiber (E.symm z).1 (E.symm z).2 := by
  intro E
  exact (Equiv.sigmaAssoc fiber).symm.trans (Equiv.sigmaCongrLeft' E)

/-- The literal passing private-cell and subtotal witnesses are retained under
the actual pin/exterior permutation. The codomain's first coordinate is the one
raw substituted pin and its exterior is the original complete shared assignment. -/
noncomputable def acceptedExteriorPinEquiv (joined : ∀ x (p : (u : Fin (R+1)) → (T x u).Prefix),
    JoinedCells (fun u => (T x u).pub) (fun u => (T x u).postMemory) (fun u => (T x u).generated) p) :
    let E := exteriorPinPrefixes G ib hb sb T width
    ProcessorSlots.AcceptedExterior T joined ≃ Σ z, let original := E.symm z
      {a : (joined original.1 original.2).Private // positivePass (T original.1) (joined original.1) ⟨original.2,a⟩} := by
  intro E
  let fiber (x : X) (p : (u : Fin (R+1)) → (T x u).Prefix) :=
    {a : (joined x p).Private // positivePass (T x) (joined x) ⟨p,a⟩}
  let grouped : ProcessorSlots.AcceptedExterior T joined ≃ Σ x : X, (p : (u : Fin (R+1)) → (T x u).Prefix) × fiber x p :=
    { toFun := fun z => ⟨z.1,z.2.val.1,⟨z.2.val.2,z.2.property⟩⟩
      invFun := fun z => ⟨z.1,⟨⟨z.2.1,z.2.2.val⟩,z.2.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact grouped.trans (exteriorPinAssignments G ib hb sb T width fiber)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExteriorPrefixBanks
section
/-! # Reordering the actual exterior, joint preparations, cell banks and subtotal guesses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open TeamContraction TeamContraction.ProcessorSlots CellMacro.Generator BorderVNP.Cube
open scoped Classical

variable {R n w axes b h K s : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    {X Raw Hist Claim : Type} {Route : Hist → Type} {Bank : Hist → Type}
    {Report : (i : Raw) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (J : ∀ x (p : (u : Fin (R+1)) → (S x u).Prefix),
      JoinedCells (fun u => (S x u).pub) (fun u => (S x u).postMemory) (fun u => (S x u).generated) p)

/-- A prefix ends before any local cell validator or subtotal check.
It includes the real exterior and all teams' pin, geometry and route returns. -/
abbrev JointBeforeCells := (x : X) × ((u : Fin (R+1)) → (S x u).Prefix)

/-- The substituted raw pin, public history, routed cube payload, subtotal
header and arbitrarily proposed local report digits of the prefix. -/
abbrev PreparedFields (Raw Hist Claim : Type) (Route : Hist → Type)
    (Report : (i : Raw) → (q : Hist) → Route q → Type) :=
  (i : Raw) × (q : Hist) × (v : Route q) × Claim × Report i q v

variable (prep : JointBeforeCells S ≃ PreparedFields Raw Hist Claim Route Report)
    (banks : ∀ f : PreparedFields Raw Hist Claim Route Report,
      (J (prep.symm f).1 (prep.symm f).2).Private ≃ Bank f.2.1)

/-- The original unfiltered native assignment on the physical wire and RAM
states corresponding to these transmitted fields and this guessed private bank. -/
noncomputable def sourceCandidate (i : Raw) (q : Hist) (v : Route q × Bank q) (r : Report i q v.1) (c : Claim) :
    let p := prep.symm ⟨i,q,v.1,c,r⟩
    PositiveAssignment (S p.1) (J p.1) :=
  ⟨(prep.symm ⟨i,q,v.1,c,r⟩).2,(banks ⟨i,q,v.1,c,r⟩).symm v.2⟩

/-- The return predicate on that same unaltered native assignment. -/
def sourcePass (i : Raw) (q : Hist) (v : Route q × Bank q) (r : Report i q v.1) (c : Claim) : Prop :=
  let p := prep.symm ⟨i,q,v.1,c,r⟩
  positivePass (S p.1) (J p.1) (sourceCandidate S J prep banks i q v r c)

/-- First decode the prefix alone, then move the local private vectors next
to their payloads. The report and claim fields stay free until the actual
positive predicate on their original native prefix has been applied. -/
noncomputable def acceptedPrefixBankEquiv :
    AcceptedExterior S J ≃
      ((i : Raw) × (q : Hist) × (v : Route q × Bank q) × (r : Report i q v.1) ×
        {c : Claim // sourcePass S J prep banks i q v r c}) := by
  let B := fun z : JointBeforeCells S => (J z.1 z.2).Private
  let whole : (Σ z : JointBeforeCells S, B z) ≃ Σ f : PreparedFields Raw Hist Claim Route Report, Bank f.2.1 :=
    (Equiv.sigmaCongrLeft' (β:=B) prep).trans (Equiv.sigmaCongrRight banks)
  let test (f : Σ f : PreparedFields Raw Hist Claim Route Report, Bank f.2.1) :=
    sourcePass S J prep banks f.1.1 f.1.2.1 (f.1.2.2.1,f.2) f.1.2.2.2.2 f.1.2.2.2.1
  let collect : AcceptedExterior S J ≃ {z : Σ z : JointBeforeCells S, B z // test (whole z)} :=
    { toFun a := by
        let z : Σ z : JointBeforeCells S, B z := ⟨⟨a.1,a.2.val.1⟩,a.2.val.2⟩
        refine ⟨z,?_⟩
        have eq := whole.symm_apply_apply z
        have same : positivePass (S (whole.symm (whole z)).1.1) (J (whole.symm (whole z)).1.1)
            ⟨(whole.symm (whole z)).1.2,(whole.symm (whole z)).2⟩ := by rw [eq]; exact a.2.property
        exact same
      invFun z := by
        refine ⟨z.val.1.1,⟨⟨z.val.1.2,z.val.2⟩,?_⟩⟩
        have same : positivePass (S (whole.symm (whole z.val)).1.1) (J (whole.symm (whole z.val)).1.1)
            ⟨(whole.symm (whole z.val)).1.2,(whole.symm (whole z.val)).2⟩ := z.property
        exact whole.symm_apply_apply z.val ▸ same
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let spell : {f // test f} ≃ ((i : Raw) × (q : Hist) × (v : Route q × Bank q) ×
      (r : Report i q v.1) × {c : Claim // sourcePass S J prep banks i q v r c}) :=
    { toFun a := ⟨a.val.1.1,a.val.1.2.1,(a.val.1.2.2.1,a.val.2),a.val.1.2.2.2.2,a.val.1.2.2.2.1,a.property⟩
      invFun a := ⟨⟨⟨a.1,a.2.1,a.2.2.1.1,a.2.2.2.2.val,a.2.2.2.1⟩,a.2.2.1.2⟩,a.2.2.2.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (collect.trans (Equiv.subtypeEquivOfSubtype (p:=test) whole)).trans spell

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPhysicalPinStart
section
/-! # Physical post-boot pin states on every positive exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CompactMachine CellMacro.Generator BorderVNP.Cube

/-- The booted hardware and its actual pin substitution. These data precede
authentication of other teams' messages and therefore exist even on shared
exteriors that cannot complete their joint route. -/
structure PinStart (gen : Fragment IO) (n w : ℕ) where
  /-- Public argument words from the team’s processor header. -/
  pub : Arg → Word w
  /-- The routine table in which `install` places the cell generator. -/
  routines : TeamOpcode.Macros w 8
  /-- Post-boot register bank at entry to pin preparation. -/
  bank : Bank w
  /-- Post-boot memory at entry to pin preparation. -/
  memory : Memory w
  /-- Number of independent bits substituted at the team’s pins. -/
  guessWidth : ℕ
  /-- Bijection between pin bit vectors and native pin-preparation returns from this state. -/
  pins : (Fin guessWidth → Bool) ≃ Pins.Return pub (install gen n routines) bank memory

variable {R n w axes b h K s : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}

/-- Forget the post-route certificates while retaining the genuine pin
banks and every preparation opcode. -/
def PositiveTeam.start (T : PositiveTeam id gen n w) : PinStart gen n w :=
  ⟨T.pub,T.routines,T.bank,T.memory,T.guessWidth,T.pins⟩

/-- An initially unchecked returning pre-call path. -/
abbrev PinStart.Prefix (T : PinStart gen n w) (id : TableEntry axes b h K s → ℕ) :=
  Σ x : Fin T.guessWidth → Bool, SignedPreps id T.pub T.routines gen n T.bank T.memory T.pins x

/-- Every team can reach its private call boundary on the same exterior.
This asks nothing about its eventual private checks or its residue value. -/
def PinStart.jointSupport (id : TableEntry axes b h K s → ℕ) (T : Fin (R+1) → PinStart gen n w) : Prop :=
  ∀ u, Nonempty ((T u).Prefix id)

/-- The full tuple of returning preparations already certifies joint support.
Thus restricting the stronger local post-route certificates to supported exteriors
retains every genuine pre-call path. -/
noncomputable def PinStart.supportedPrefixes {X : Type} (U : X → Fin (R+1) → PinStart gen n w)
    (S : {x : X // jointSupport id (U x)} → Fin (R+1) → PositiveTeam id gen n w)
    (same : ∀ x u, (S x u).start=U x.val u) :
    JointBeforeCells S ≃ ((x : X) × ((u : Fin (R+1)) → (U x u).Prefix id)) := by
  let transfer (x : {x : X // jointSupport id (U x)}) :=
    Equiv.piCongrRight (fun u => Equiv.cast (congrArg (fun z : PinStart gen n w => z.Prefix id) (same x u)))
  let forget : ((x : {x : X // jointSupport id (U x)}) × ((u : Fin (R+1)) → (U x.val u).Prefix id)) ≃
      ((x : X) × ((u : Fin (R+1)) → (U x u).Prefix id)) :=
    ⟨fun a => ⟨a.1.val,a.2⟩,fun a => ⟨⟨a.1,fun u => ⟨a.2 u⟩⟩,a.2⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Equiv.sigmaCongrRight transfer).trans forget

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedPrefixDomain
section
/-! # The public domain of jointly returning native preparations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped BigOperators Classical

variable {R n w axes b h K s : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    {X : Type} {positive : X → Prop} (U : {x // positive x} → Fin (R+1) → PinStart gen n w)

/-- A shared exterior has pre-call support if it agrees at startup and every
team can finish its preparation on the physical banks supplied by that startup. -/
def preCallSupport (id : TableEntry axes b h K s → ℕ) (x : X) : Prop :=
  ∃ hx : positive x, jointSupport id (U ⟨x,hx⟩)

/-- Extract the local returning prefixes on the supported part of the
ordinary exterior type used to index the evaluated column. -/
theorem preCallSupport_iff (x : X) (hx : positive x) :
    preCallSupport U id x ↔ jointSupport id (U ⟨x,hx⟩) :=
  ⟨fun ⟨_,r⟩ => r,fun r => ⟨hx,r⟩⟩

/-- On a shared exterior that passes startup and lacks joint support, the
native product vanishes as soon as each missing prefix excludes an accepting
run on its team. This criterion includes all prefixes with zero reader value. -/
theorem product_zero_off_support (x : X) (hx : positive x) (bad : ¬ preCallSupport U id x)
    (value : Fin (R+1) → ℤ)
    (missing : ∀ u, ¬ Nonempty ((U ⟨x,hx⟩ u).Prefix id) → value u = 0) : ∏ u, value u = 0 := by
  classical
  have empty : ¬ ∀ u, Nonempty ((U ⟨x,hx⟩ u).Prefix id) :=
    fun all => bad ((preCallSupport_iff U x hx).2 all)
  obtain ⟨u,none⟩ := not_forall.mp empty
  exact Finset.prod_eq_zero (Finset.mem_univ u) (missing u none)

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeTimedScaleModes
section
/-! # Broadcast-mode decomposition at the diagonal's actual resource scales -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamScales TeamSite Filter
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

/-- At one true physical geometry, all installed packet and literal assignments
have the reference contribution and the charged evaluator contribution. The initial
RAM ticks, burst bound and private cutoff are the manuscript's actual rounded values. -/
def PacketModesAtScale {Q Γ : Type} [Fintype Q] {m g r n R w e : ℕ} {α ξ : ℝ}
    (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
    (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark)
      ((withStartup eval).slots+1) 64 32 α ξ r n R w e) : Prop :=
  let P := (withStartup eval).program
  let physical := TimedProcessor.machine P lib mark
  ∀ (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (advice : Fin (R+1) → Fin r → Bool)
    (free : Fin (R+1) → Fin r → Fin (freeWidth physical α 32 64 r w n) → Bool)
    {d : ℕ} (pack : Fin (R+1) → ReferencePacket w d) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool),
    let S := TimedProcessor.scaleData P lib mark geo pub reg advice free
    let G := wiringWith physical P (S.withPacket pack) d (link ξ (R+1) n) n e geo.fits
    (∀ u, (args u).Fitted G u (pack u) (pub u) (adviceOffsetWith physical r 32 64 w n)) →
    Diagonal.signedContraction G.slot pin =
      (if pin=(pack 0).reference then 1 else 0) +
      ∑ ext, ∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib (n^25+1))
        pub reg args pin (ticks ξ r n) (width n (1/2)) (n^25) ext u

/-- Any calibrated geometry for this timed executable gives the packet identity,
using a threshold independent of its team counts, word width and sorter depth. -/
theorem eventually_modes_of_geometry {Q Γ : Type} [Fintype Q] {m g : ℕ} {ξ η : ℝ}
    (hξ : 0 < ξ) (small : ξ ≤ 1) (eta : η ≤ 1-ξ) (eval : Code) (he : eval.withoutAccept = true)
    (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ) (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    ∀ᶠ t : ℕ in atTop, ∀ (α : ℝ) (R r w e : ℕ), 0 < r → R+1 ≤ width (t+1) η →
    ∀ geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark)
      ((withStartup eval).slots+1) 64 32 α ξ r (t+1) R w e, PacketModesAtScale eval lib mark geo := by
  filter_upwards [eventually_sewn_packet_modes hξ small eta eval he lib mark distinct] with t modes
  intro α R r w e hr exterior geo pub reg advice free d pack args pin S G fitted
  have hH : block ξ (t+1) ≤ t+1 := by
    have localCap := geo.baseline.rowCapacity
    have fit := geo.baseline.localSort
    omega
  exact modes R r w _ d e S pack geo.fits hr geo.baseline geo.widened geo.dimensions
    geo.comparators hH exterior le_rfl args pin fitted (fun ext u j =>
      TimedProcessor.scaleInput (withStartup eval).program lib mark geo (S.withPacket pack) u j pin ext
        (args u).ibase (args u).hbase (args u).starbase)

/-- The common admissible exponent is chosen before the evaluator and the native
library. Every sufficiently large dimension simultaneously supports the actual timed
program, sorter and signed mode decomposition for all admitted team geometries. -/
theorem eventually_packetModesAtScale (D : ℕ) {α ξ η : ℝ}
    (hα : α < 3) (hξ : 0 < ξ) (small : ξ ≤ 1) (order : ξ ≤ α) (eta : η ≤ 1-ξ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ {Q Γ : Type} [Fintype Q] {m g : ℕ} (eval : Code),
      eval.withoutAccept = true → ∀ (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ),
      (∀ j, (lib j).alphabet.blank ≠ mark j) → ∀ᶠ t : ℕ in atTop, ∀ r : ℕ,
      0 < r → (r : ℝ) ≤ (2 : ℝ)^(((t+1 : ℕ) : ℝ)^ω) → ∀ R : ℕ, R+1 ≤ width (t+1) η →
      let P := (withStartup eval).program
      let w := logWidth r (t+1)^(D+1)
      let e := Wires.sortExponent (block ξ (t+1))
      ∃ geo : Scale (TimedProcessor.machine P lib mark) ((withStartup eval).slots+1) 64 32 α ξ r (t+1) R w e,
        PacketModesAtScale eval lib mark geo := by
  obtain ⟨ω,positive,scale⟩ := FieldProcessor.eventually_programGeometry D hα hξ (by linarith) order
  refine ⟨ω,positive,?_⟩
  intro Q Γ inst m g eval he lib mark distinct
  let P := (withStartup eval).program
  let physical := TimedProcessor.machine P lib mark
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (scale P lib physical),
    eventually_modes_of_geometry hξ small eta eval he lib mark distinct] with t geometry modes
  intro r hr admissible R exterior _ w e
  have geo := geometry r hr admissible R
  exact ⟨geo,modes α R r w e hr exterior geo⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeTimedArena
section
/-! # Installed broadcast operands from the physical timed startup arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator TeamSite TeamScales
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

/-- The addresses consumed by the unit branch and the common header reader in a
contiguous physical arena. The live and substituted index each have a full pin region. -/
def StartupArena.unitAddresses {w d : ℕ} (A : StartupArena) (off : ℕ) (p : ReferencePacket w d) : UnitAddresses :=
  ⟨A.header,A.broadcastBase,A.ibase,A.hbase,A.dense+p.offset,⟨off,A.copied,A.dense⟩⟩

/-- The physical input precedes all scratch regions. The literal length includes
the executable prefix of the actual timed machine and its whole free suffix. -/
noncomputable def programArena (physical : UniversalMachine.Program)
    (R r w n free link header copied : ℕ) : StartupArena :=
  ⟨R+1,r,entryLiteral physical (w+1) n (prefixCapacity r 32 64 w n+1+free),link,header,copied⟩

/-- The true allocated public word bank satisfies all eight readout conditions on
the actual wiring. This includes the advised reference offset and disjoint copies. -/
theorem fitted_programArena {pc routines R r w a d link n e : ℕ}
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
    (S : SiteData R r 64 32 w a) (fit : fitsWith physical 64 32 r w a R link n e)
    (header copied : ℕ) (u : Fin (R+1)) (p : ReferencePacket w d) (extra : Arg → Word w)
    (three : 2 < R+1) (hdr : 0 < header) (cap : header ≤ r*link)
    (length : p.bits.length ≤ copied) (copies : copied ≤ r) :
    let A := programArena physical R r w n a link header copied
    let off := adviceOffsetWith physical r 32 64 w n
    let B := A.operands u off p
    let G := wiringWith physical P S d link n e fit
    A.next < 2^w → (A.unitAddresses off p).Fitted G u p (B.bank extra) off := by
  intro A off B G ceiling
  have pos := hdr.trans_le cap
  have slot : off < A.literal := by
    dsimp [A,off,programArena,adviceOffsetWith,entryLiteral]
    omega
  have all := A.fits u off p three (Nat.pos_of_mul_pos_right pos) ((Nat.zero_le _).trans_lt slot)
    (Nat.pos_of_mul_pos_left pos) hdr (Nat.mul_comm r link ▸ cap) slot length copies ceiling
  have frame : ((B.bank extra) 0).val = A.frame := B.frameBase_word extra all.1
  constructor
  · exact B.packetFrame extra all.1
  · rw [frame]; exact all.2.1
  · rw [frame]; exact all.2.2.1
  · rw [frame]; exact all.2.2.2.1
  · rfl
  · exact length
  · rfl
  · left
    change A.dense+p.offset+d ≤ A.dense+copied
    rw [p.bits_length] at length
    omega

variable {Q Γ : Type} [Fintype Q] {m g r n R w e d : ℕ} {α ξ : ℝ}
variable (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
variable (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark)
  ((withStartup eval).slots+1) 64 32 α ξ r n R w e)

/-- The exact wired native decomposition on allocated scalar operands, for
arbitrary evaluator fields, private data literals, initial registers and live pins. -/
def AllocatedPacketModes (header copied : ℕ) (pack : Fin (R+1) → ReferencePacket w d) : Prop :=
  let P := (withStartup eval).program
  let physical := TimedProcessor.machine P lib mark
  let free := freeWidth physical α 32 64 r w n
  let A := programArena physical R r w n free (link ξ (R+1) n) header copied
  let off := adviceOffsetWith physical r 32 64 w n
  let args := fun u => A.unitAddresses off (pack u)
  ∀ (extra : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (fields : Fin (R+1) → Fin r → Fin free → Bool) (pin : Fin d → Bool),
    let pub := fun u => (A.operands u off (pack u)).bank (extra u)
    let S := TimedProcessor.scaleData P lib mark geo pub reg (fun _ _ => false) fields
    let G := wiringWith physical P (S.withPacket pack) d (link ξ (R+1) n) n e geo.fits
    Diagonal.signedContraction G.slot pin =
      (if pin=(pack 0).reference then 1 else 0) +
      ∑ ext, ∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib (n^25+1))
        pub reg args pin (ticks ξ r n) (width n (1/2)) (n^25) ext u

/-- Instantiate the true bank and disjoint addressed ranges on the timed scale. -/
theorem PacketModesAtScale.allocated (modes : PacketModesAtScale eval lib mark geo)
    (header copied : ℕ) (pack : Fin (R+1) → ReferencePacket w d)
    (three : 2 < R+1) (hdr : 0 < header) (cap : header ≤ r*link ξ (R+1) n)
    (length : ∀ u, (pack u).bits.length ≤ copied) (copies : copied ≤ r) :
    let physical := TimedProcessor.machine (withStartup eval).program lib mark
    let free := freeWidth physical α 32 64 r w n
    let A := programArena physical R r w n free (link ξ (R+1) n) header copied
    A.next < 2^w → AllocatedPacketModes eval lib mark geo header copied pack := by
  intro physical free A ceiling extra reg fields pin pub S G
  let off := adviceOffsetWith physical r 32 64 w n
  let args := fun u => A.unitAddresses off (pack u)
  apply modes pub reg (fun _ _ => false) fields pack args pin
  intro u
  exact fitted_programArena physical (withStartup eval).program (S.withPacket pack) geo.fits
    header copied u (pack u) (extra u) three hdr cap (length u) copies ceiling

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeTimedArenaReject
section
/-! # Rejection and local readiness on the allocated timed packet arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamScales TeamSite Filter
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

set_option maxRecDepth 4000

variable {Q Γ : Type} [Fintype Q] {m g r n R w e d : ℕ} {α ξ : ℝ}
variable (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
local notation "P" => Code.program (withStartup eval)
local notation "physical" => TimedProcessor.machine P lib mark
local notation "a" => freeWidth physical α 32 64 r w n
local notation "l" => link ξ (R+1) n
local notation "off" => adviceOffsetWith physical r 32 64 w n
variable (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark) ((withStartup eval).slots+1) 64 32 α ξ r n R w e)
variable (header copied : ℕ) (pack : Fin (R+1) → ReferencePacket w d)
local notation "arena" => programArena physical R r w n a l header copied
local notation "args" => fun u : Fin (R+1) => StartupArena.unitAddresses arena off (pack u)
local notation "encoded" => fun (extra : Fin (R+1) → Arg → Word w) u =>
  PacketOperands.bank (StartupArena.operands arena u off (pack u)) (extra u)

/-- The actual encoded operands and runtime allowance for every site on the same
chosen geometry. Both assertions apply before choosing a live pin or exterior. -/
def AllocatedPacketReady : Prop :=
  ∀ (S : SiteData R r 64 32 w a) (extra : Fin (R+1) → Arg → Word w) (u : Fin (R+1)),
    let G := wiringWith physical P (S.withPacket pack) d l n e geo.fits
    let addr := args u
    addr.Fitted G u (pack u) (encoded extra u) off ∧
      packetUnitBudget addr.advice.count w (G.transferFrame u addr.header addr.dst)
        (G.pinLayout u addr.ibase addr.hbase addr.starbase) ≤ ticks ξ r n

/-- A malformed assignment to the actual shared exterior contributes zero for
every external pin and every installed private literal, at the original tick cutoff. -/
def AllocatedPacketRejects : Prop :=
  ∀ (S : SiteData R r 64 32 w a) (extra : Fin (R+1) → Arg → Word w),
    S.publicWords = encoded extra → S.limit.val = ticks ξ r n → ∀ (pin : Fin d → Bool),
    let G := wiringWith physical P (S.withPacket pack) d l n e geo.fits
    ∀ ext, ¬ PositiveExterior G args pin w ext →
      (∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib (n^25+1))
        S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u) = 0

theorem AllocatedPacketReady.rejects (he : eval.withoutAccept = true)
    (ready : AllocatedPacketReady eval lib mark geo header copied pack) :
    AllocatedPacketRejects eval lib mark geo header copied pack := by
  intro S extra words ticksEq pin G
  apply positive_mask_reject physical eval (TeamSiteEvents.macros lib (n^25+1)) S pack geo.fits args pin he
  · intro u
    rw [words]
    exact (ready S extra u).1
  · intro u
    rw [ticksEq]
    exact (ready S extra u).2

/-- A single length threshold gives local readiness of every fitted packet arena.
The time estimate uses the full measured startup, broadcast and unit path. -/
theorem eventually_allocatedPacketReady {ξ η : ℝ} (hξ : 0 < ξ) (small : ξ ≤ 1) (eta : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ {α : ℝ} {R r w e d : ℕ} (geo : Scale physical ((withStartup eval).slots+1)
      64 32 α ξ r n R w e) (header copied : ℕ) (pack : Fin (R+1) → ReferencePacket w d),
      2 < R+1 → (R+1:ℕ) ≤ (n:ℝ)^η → 0 < header → header ≤ r*link ξ (R+1) n →
      (∀ u, (pack u).bits.length ≤ copied) → copied ≤ r →
      let free := freeWidth physical α 32 64 r w n
      let A := programArena physical R r w n free (link ξ (R+1) n) header copied
      A.next < 2^w → AllocatedPacketReady eval lib mark geo header copied pack := by
  filter_upwards [eventually_packetUnitBudget_le_ticks hξ small eta] with n budget
  intro α R r w e d geo header copied pack three teams hdr cap length copies free A ceiling S extra u G addr
  have h := fitted_programArena physical P (S.withPacket pack) geo.fits header copied u (pack u) (extra u)
    three hdr cap (length u) copies ceiling
  exact ⟨h,budget w d _ (pack u) addr.advice (G.transferFrame u addr.header addr.dst)
    (G.pinLayout u addr.ibase addr.hbase addr.starbase) h.physical rfl teams h.packet h.gather.count rfl⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPhysicalUnitClock
section
/-! # Site-independent length of the transmitted packet unit check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator TeamScales TeamSite Filter
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

set_option maxRecDepth 4000

variable {Q Γ : Type} [Fintype Q] {m g r n R w e d : ℕ} {α ξ : ℝ}
variable (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
local notation "P" => Code.program (withStartup eval)
local notation "physical" => TimedProcessor.machine P lib mark
local notation "a" => freeWidth physical α 32 64 r w n
local notation "l" => link ξ (R+1) n
local notation "off" => adviceOffsetWith physical r 32 64 w n
variable (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark) ((withStartup eval).slots+1) 64 32 α ξ r n R w e)
variable (header copied : ℕ) (pack : Fin (R+1) → ReferencePacket w d)
local notation "arena" => programArena physical R r w n a l header copied
local notation "args" => fun u : Fin (R+1) => StartupArena.unitAddresses arena off (pack u)
local notation "encoded" => fun (extra : Fin (R+1) → Arg → Word w) u =>
  PacketOperands.bank (StartupArena.operands arena u off (pack u)) (extra u)


/-- The physical unit check inspects all partner blocks, the common header
and every pin. Its cost is independent of any literal, numeric pin value,
or address of the stored reader program. -/
def lengthUnitBudget (teams processors ell hdr pins bits copied : ℕ) :=
  packetUnitBudget copied bits (⟨0,teams,processors,0,ell,hdr,0⟩ : BroadcastFrame)
    (⟨0,teams,processors,0,ell,pins,0,0,0⟩ : Layout)

/-- Extract the numerical budget from the actual readiness certificate on
the chosen geometry, reserving the same tick for every team and exterior. -/
theorem AllocatedPacketReady.lengthClock (ready : AllocatedPacketReady eval lib mark geo header copied pack) :
    lengthUnitBudget (R+1) r l header d w copied ≤ ticks ξ r n := by
  let S := TimedProcessor.scaleData P lib mark geo (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ => false) (fun _ _ _ => false)
  exact (ready S (fun _ _ => 0) 0).2

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewEnrichedSum
section
/-! # Exterior sewing on the histories returned by the enriched site machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)
    {Team Param Gadget Hidden : Type} [Fintype Team] [Fintype Param] [Fintype Hidden] {exp : ℕ}
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

/-- Enumerate the nested original team owners of the tagged terminal. -/
noncomputable local instance {j : ℕ} : Fintype (Port (fan S) Team j) := Replay.batchFinite (fan S) Team j

/-- The actual tagged terminal after pairing the partner-field intervals at
their retained hosts and grouping the free literal and pin fields. -/
noncomputable def enrichedSewnTerm (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden) :=
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
  let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos ((fan S)^T) copies count
  h.grouped hg (GridHosts.gridRoom G Fintype.card_pos)
    (FineView.tracked L lane (EnrichedOuterReplay.terminal M y hy pos bottom base q z).flat)

omit [Fintype Hidden] in
/-- The partner-wire intervals and grouped free words feed the original
local table at the same retained vertex. Its scalar occurrences therefore
use the payload already charged to that vertex before sewing. -/
theorem enrichedSewn_payloadBound (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden)
    (payload : ((packHistory bottom M.epoch T).term q).val.pack.layout.Site → ℕ)
    (bound : PayloadBound (EnrichedOuterReplay.terminal M y hy pos bottom base q z).flat.tags payload) :
    PayloadBound (enrichedSewnTerm G axes gridDepth order position count M bottom installed
      y hy pos base hg q z).tags payload := by
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
  let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos ((fan S)^T) copies count
  have preserve (tag : Tracked (Port (fan S) Team T) Param Gadget exp L)
      (ht : PayloadBound tag.tags payload) :
      PayloadBound (h.grouped hg (GridHosts.gridRoom G Fintype.card_pos) (FineView.tracked L lane tag)).tags payload :=
    fun v _ _ g => ht v _ _ g
  exact preserve _ bound

/-- Literal, pin and shared wire bits at the actual original grid lanes. -/
noncomputable def enrichedGridInputs (pin : Fin pins → Bool) (ext : Exterior R r link → Bool) :=
  FineView.extend (GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos
    ((fan S)^T) copies count) (fun p _ => Prewire.publicBits G p.1 pin ext p.2)

/-- An original processor sees its own ordered public bits at its copy's
actual lane in the bottom grouped word. -/
theorem enrichedGridInputs_read (pin : Fin pins → Bool) (ext : Exterior R r link → Bool)
    (i : Fin ((fan S)^T)) (c : Fin copies) (v : Fin r × Fin (Prewire.publicWidth G)) :
    let N := GridHosts.tileCount axes gridDepth
    let g := GridHosts.inputBlockWidth r n axes gridDepth
    let lane := Network.repeatLane (fun _ : Fin N => g) (GridHosts.wiredLane G N Fintype.card_pos) copies (c,v)
    enrichedGridInputs G axes gridDepth count pin ext (i,lane.1) lane.2 =
      Prewire.publicBits G ((GridHosts.teamBlocks ((fan S)^T) copies count).symm (i,c)) pin ext v :=
  GridHosts.grouped_publicBits G Fintype.card_pos ((fan S)^T) copies count pin ext i c v

set_option maxHeartbeats 2000000 in
/-- Summing the post-sew terms of the complete enriched program computes
the common exterior-wire sum, retaining its actual public branch enumeration
and independent private choices on all original copies. -/
theorem sum_enriched_sewn (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth) (pin : Fin pins → Bool)
    (bank : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
      GridHosts.inputBlockWidth r n axes gridDepth))
    (delivered : ∀ p, let a := freeLane hg (GridHosts.gridRoom G Fintype.card_pos) p
      bank a.1 a.2 = freeBits G pin p) :
    (∑ ext : Exterior R r link → Bool, ∏ i : Fin ((fan S)^T), ∑ z : Hidden,
      ((base z).valued values).tensor (fun p => enrichedGridInputs G axes gridDepth count pin ext (i,p))) =
      ∑ q : (packHistory bottom M.epoch T).Index, ∑ z : Fin ((fan S)^T) → Hidden,
        ((enrichedSewnTerm G axes gridDepth order position count M bottom installed y hy pos base hg q z).valued values).tensor bank := by
  let H := packHistory bottom M.epoch T
  let input := enrichedGridInputs G axes gridDepth count pin
  let tag := EnrichedOuterReplay.terminal M y hy pos bottom base
  let term (q : H.Index) (z : Fin ((fan S)^T) → Hidden) (ext : Exterior R r link → Bool) :=
    ((tag q z).flat.valued values).tensor (input ext)
  calc
    _ = ∑ ext, ∑ q : H.Index, ∑ z, term q z ext :=
      Finset.sum_congr rfl fun ext _ => EnrichedOuterReplay.terminal_sum M y hy pos bottom base values lookup (input ext)
    _ = ∑ q : H.Index, ∑ z, ∑ ext, term q z ext := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro z _
      let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
      let L := (flattenPack T (H.term q).val.pack).layout
      exact (physical_grouped G h hg (GridHosts.gridRoom G Fintype.card_pos)
        (FineView.tracked L _ (tag q z).flat) values pin bank delivered).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P115
section


-- ORIGINAL MODULE OAI.Fused.W0042
section


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSignedLookupPointers
section
/-! # Lookup pointers decoded from the signed task extension

The ordinary boot installs the allocated lookup arrays and the fixed cube deck
operands at their addressed frame positions. The end of the allocation bounds
the addresses and both dimensions of the fixed recipe.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open DiagonalTallyPacketEmit

/-- A pass preserving the five lookup words preserves the allocated lookup pointers. -/
theorem LookupPointers.transfer {f : Frame} {dst base : ℕ} {m m' : ℕ → ℕ}
    (ptr : LookupPointers f dst base m)
    (keep : ∀ j ∈ [45, 71, 80, 83, 84], m' (base + j) = m (base + j)) :
    LookupPointers f dst base m' :=
  ⟨(keep 45 (by decide)).trans ptr.descriptors, (keep 71 (by decide)).trans ptr.destination,
    (keep 80 (by decide)).trans ptr.references, (keep 83 (by decide)).trans ptr.width,
    (keep 84 (by decide)).trans ptr.vertices⟩

end TeamContraction

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit
open DiagonalTallyAllocation TeamContraction


variable {w : ℕ} (l : Layout)

local notation "digits" => argumentWidth l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s
local notation "idBase" => CubeConstants.idBase l.cube.stop l.cube.n l.cube.b l.cube.h l.cube.K
  l.cube.s

theorem deck_room (room : l.after.packed ≤ 2 ^ w) :
    idBase + 2 ^ digits < 2 ^ w := by
  obtain ⟨_, _, _, _, _, before, after⟩ := lookup_order l
  have h : l.after.lookupRows < l.after.packed := by
    dsimp only [AfterTasks.packed, AfterTasks.ids, AfterTasks.lookupRefs]
    omega
  have deck := (before.trans after).trans_lt (h.trans_le room)
  simpa only [CubeConstants.arenaEnd, CubeConstants.ids, List.length_ofFn] using deck

private theorem read_field (frame raw team subtotal : ℕ) (mem : Memory w)
    (old : Fin 81 → Word w) (i : Fin 81) {value : ℕ}
    (encoded : (l.extension raw team subtotal old i).val = value % (2 ^ w))
    (fit : value < 2 ^ w) :
    readings (ExtendedFrame.installed mem frame (l.extension raw team subtotal old))
      (frame + (31 + i.val)) = value := by
  rw [← Nat.add_assoc, readings, ExtendedFrame.installed_at, encoded, Nat.mod_eq_of_lt fit]

/-- The ordinary extension supplies the actual descriptor, destination and reference
bases and the two finite lookup dimensions, for every choice of untouched frame words. -/
theorem Layout.lookupPointers_at_boot (count frame raw team subtotal : ℕ) (mem : Memory w)
    (old : Fin 81 → Word w) (room : l.after.packed ≤ 2 ^ w) :
    LookupPointers (l.lookupFrame count) l.after.ids frame
      (readings (ExtendedFrame.installed mem frame (l.extension raw team subtotal old))) := by
  have ids : l.after.ids < 2 ^ w := by
    dsimp only [AfterTasks.packed] at room
    omega
  have refs : l.after.lookupRefs < 2 ^ w := (Nat.le_add_right ..).trans_lt ids
  have rows : l.after.lookupRows < 2 ^ w := (Nat.le_add_right ..).trans_lt refs
  have bound : 2 ^ digits < 2 ^ w := (Nat.le_add_left ..).trans_lt (deck_room l room)
  have width : digits < 2 ^ w := Nat.lt_two_pow_self.trans bound
  have vertex : Fintype.card (Vertex (l.cube.n + 1)) < 2 ^ w :=
    (Nat.le_pow_clog (by decide) _).trans_lt ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (show Nat.clog 2 (Fintype.card (Vertex (l.cube.n + 1))) ≤ digits by
        unfold argumentWidth
        omega)).trans_lt bound)
  exact ⟨read_field l frame raw team subtotal mem old 14 rfl rows,
    read_field l frame raw team subtotal mem old 40 rfl ids,
    read_field l frame raw team subtotal mem old 49 rfl refs,
    read_field l frame raw team subtotal mem old 52 (Nat.mod_mod ..) width,
    read_field l frame raw team subtotal mem old 53 (Nat.mod_mod ..) vertex⟩

/-- The same extension supplies the four input pointers used by the native
constant installer for the fixed field deck. -/
theorem Layout.constantFields_at_boot (template : Frame) (frame raw team subtotal : ℕ)
    (mem : Memory w) (old : Fin 81 → Word w) (room : l.after.packed ≤ 2 ^ w) :
    CubeConstants.Fields
      (CubeConstants.inArena template l.cube.stop l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s)
      frame idBase
      (readings (ExtendedFrame.installed mem frame (l.extension raw team subtotal old))) := by
  have deck := deck_room l room
  have base : idBase < 2 ^ w := (Nat.le_add_right ..).trans_lt deck
  have lo : l.cube.stop + 2 ≤ idBase := Nat.le_add_right ..
  dsimp only [CubeConstants.Fields, CubeConstants.inArena]
  exact ⟨read_field l frame raw team subtotal mem old 50 (Nat.mod_mod ..) (by omega),
    read_field l frame raw team subtotal mem old 51 (Nat.mod_mod ..) (by omega),
    read_field l frame raw team subtotal mem old 48 (Nat.mod_mod ..) (by omega),
    read_field l frame raw team subtotal mem old 16 (Nat.mod_mod ..) base⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorMergedValue
section
/-! # Complete staged field packets and their original owned-cell sums -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.CellAddresses Packing.Inherited CellSparse
open FiniteDiagonal FiniteDiagonal.FieldSiteDirectory
open Cube.Physical Cube.Physical.NativeAssignments Cube.Scatter.Assignment
open scoped BigOperators Classical


set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {D M np ns : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
  (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)
  (hs : ∀ v, (state v).incoming = incoming N v) (loc : ∀ v, (state v).Local)
  (schema : ∀ v, (state v).Schema) (relative : ∀ v, (state v).RelativeBoxes)
  {F : Type*} [Field F] (values : ℕ → F)

private theorem bits_lookup {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) :
    Inherited.bits u v = lookup (List.ofFn u ++ List.ofFn v) := by
  rw [← List.ofFn_fin_append]
  funext i
  by_cases hi : i < a+b
  · simp only [Inherited.bits,dite_eq_left hi]
    exact (by simpa only [List.append_nil] using lookup_prefix (Fin.append u v) [] ⟨i,hi⟩ :
      lookup (List.ofFn (Fin.append u v)) i = Fin.append u v ⟨i,hi⟩).symm
  · simp [Inherited.bits,hi,CellSparse.lookup]

private theorem observation_guarded (s : Site) (w : ℕ → Bool) :
    (s.observe w).elim 0 (fieldWeight values) = MergeField.guarded values s.directory w := by
  change (if ∀ r ∈ s.rows, r.Valid s.boxes w then s.directory.observations w else none).elim 0 (fieldWeight values) =
    (if ∀ r ∈ s.rows, r.Valid s.boxes w then (s.directory.observations w).elim 0 (fieldWeight values) else 0)
  by_cases pass : ∀ r ∈ s.rows, r.Valid s.boxes w
  · rw [ite_eq_left pass,ite_eq_left pass]
  · rw [ite_eq_right pass,ite_eq_right pass]
    rfl

include hs loc schema relative in
private theorem guarded_product (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c (fun v => (state v).size)) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) :
    let s := site N cell c siteID edgeID portID state
    (s.observe (Inherited.bits (Fin.append g a) x)).elim 0 (fieldWeight values) =
    ∏ v : {v : N.Site // cell v = c}, Placement.siteFactor N cell c siteID edgeID portID state
      (fun _ => fieldWeight values) (Placement.cellBoxes N cell c siteID state) (Placement.boxBase N cell c siteID state) g x v a := by
  intro s
  rw [observation_guarded,show s.directory = _ from directory_eq N cell c siteID edgeID portID state,bits_lookup,List.ofFn_fin_append,List.append_assoc]
  let sites := Placement.orderedSites N cell c siteID
  let merged := Placement.cellBoxes N cell c siteID state
  let base := Placement.boxBase N cell c siteID state
  let fac := fun v => Placement.siteFactor N cell c siteID edgeID portID state (fun _ => fieldWeight values) merged base g x v a
  unfold Placement.packet
  rw [MergeField.guarded_merge]
  have eq : (sites.map (fun v => MergeField.guarded values ⟨merged,
      Placement.siteRows N cell c siteID edgeID portID state base v,[]⟩
      (lookup (bank N cell c (fun u => (state u).size) g a x)))).prod = (sites.map fac).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro v _
    simpa only [List.append_nil] using Placement.guarded_siteRows N cell c siteID edgeID portID state hs g a x values merged base loc
      (fun u r hr => (schema u r hr).1) (Placement.boxBase_fits N cell c siteID state) (Placement.boxBase_read N cell c siteID state)
      (fun u => (relative u.val).reachable _) v []
  have nodup : sites.Nodup := by apply Finset.sort_nodup
  have whole : sites.toFinset = Finset.univ := by apply Finset.sort_toFinset
  exact eq.trans ((List.prod_toFinset fac nodup).symm.trans (congrArg (Finset.prod · fac) whole))

include hs loc schema relative in
/-- The physical private vector includes all incoming copies and bindings.
Eliminating those forced staging lanes gives the product of the original
site tables, at the real incoming words and the guessed inside cables. -/
theorem value_factors (T : N.Tables F)
    (models : ∀ v, (state v).Models N edgeID portID v (hs v) (fieldWeight values) T)
    (x : Fin (suppliedSize N cell c) → Bool) :
    (site N cell c siteID edgeID portID state).value (fieldWeight values) x =
    ∑ g, CellAddresses.factor N cell c edgeID portID T g x := by
  let s := site N cell c siteID edgeID portID state
  let score := fun (b : Fin s.work → Bool) => (s.observe (Inherited.bits b x)).elim 0 (fieldWeight values)
  change (∑ b : Fin s.work → Bool, score b) = _
  refine ((Fin.appendEquiv (α := Bool) (guessedSize N cell c) (siteSize N cell c (fun v => (state v).size))).sum_comp score).symm.trans ?_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  refine (Finset.sum_congr rfl (fun a _ => guarded_product N cell c siteID edgeID portID state hs loc schema relative values g a x)).trans ?_
  exact Placement.sum_siteFactor N cell c siteID edgeID portID state (fun _ => fieldWeight values)
    (Placement.cellBoxes N cell c siteID state) (Placement.boxBase N cell c siteID state) g x hs loc
    (fun v r hr => (schema v r hr).1) (Placement.boxBase_fits N cell c siteID state) (Placement.boxBase_read N cell c siteID state)
    (fun v => (relative v.val).reachable _) T models

end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorMergedRaw
section
/-! # Field reports restore the original host tensor at its two routed endpoints -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.CellAddresses Packing.Inherited CellSparse
open FiniteDiagonal FiniteDiagonal.FieldSiteDirectory BorderVNP.Cube Cube.Physical Cube.Physical.NativeAssignments Cube.Scatter.Assignment

open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {D ns teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F} (S : FieldSiteDirectory N T) (L : FieldPacketPlan N F)
  (siteID : N.Site ↪ Fin ns)
  (owners : (Packet L.dimension L.alphabet L.blocks → Selector L.dimension L.alternatives L.copies) →
    Fin L.alphabet → Fin teams)
  (bank : Ports bits) (q : Routed (b := L.bitWidth) (s := L.supply) owners) (c : L.Cell)

noncomputable abbrev incomingBits := Placement.endSupply N L.cell c S.edgeID S.portID bank (routedEnds L owners q)

/-- Original work assignments at each site vary independently after fixing
the genuine internal wires. They realize exactly the cell's true field table. -/
theorem raw_factors :
    (∑ g : Fin (externalBase N L.cell c S.workWidth) → Bool,
      S.rawCell L siteID owners bank q c g) =
    ∑ g, CellAddresses.factor N L.cell c S.edgeID S.portID T g (incomingBits S L owners bank q c) := by
  let score := S.rawCell L siteID owners bank q c
  let incoming := incomingBits S L owners bank q c
  refine ((Fin.appendEquiv (α := Bool) (guessedSize N L.cell c) (siteSize N L.cell c S.workWidth)).sum_comp score).symm.trans ?_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  let value := fun (v : {v : N.Site // L.cell v = c}) (z : Fin (S.site v.val).work → Bool) =>
    ((S.site v.val).observe (Inherited.bits z
      (Placement.canonical N L.cell c S.edgeID S.portID v g incoming ∘ Fin.cast (S.incoming v.val)))).elim 0
        (fieldWeight S.values)
  let total := fun (z : ∀ v : {v : N.Site // L.cell v = c}, Fin (S.site v.val).work → Bool) =>
    ∏ v, value v (z v)
  calc
    _ = ∑ a, total (siteWords N L.cell c siteID S.workWidth a) := by
      apply Finset.sum_congr rfl
      intro a _
      change S.rawCell L siteID owners bank q c (Fin.append g a) = _
      simp only [rawCell,privateWires_append,privateStaging_append]
      rfl
    _ = ∑ z, total z := (siteWords N L.cell c siteID S.workWidth).sum_comp total
    _ = ∏ v, ∑ z, value v z := (Fintype.prod_sum value).symm
    _ = _ := by
      unfold CellAddresses.factor
      apply Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
      intro v _
      exact S.models v.val (fun e j => (wire N L.cell c S.edgeID S.portID v e j).elim g incoming)
        (fun p j => incoming (port N L.cell c S.edgeID S.portID v p j))

/-- Eliminating the forced incidence slots of the true merged packet yields
precisely the original private-work sum at the actual independent cable ends. -/
theorem value_raw (loc : ∀ v, (S.site v).Local) (schema : ∀ v, (S.site v).Schema)
    (relative : ∀ v, (S.site v).RelativeBoxes) :
    (site N L.cell c siteID S.edgeID S.portID S.site).value (fieldWeight S.values) (incomingBits S L owners bank q c) =
      ∑ g : Fin (externalBase N L.cell c S.workWidth) → Bool, S.rawCell L siteID owners bank q c g :=
  (value_factors N L.cell c siteID S.edgeID S.portID S.site S.incoming loc schema relative S.values T S.models _).trans
    (raw_factors S L siteID owners bank q c).symm

section
variable [Fintype F] (digits : ℕ)

/-- Summing exactly the native signed compact-validator output times its
actual bit-major field return over reports recovers the owned-cell
summand on this history, including true zero scalar entries. -/
theorem validator_raw (loc : ∀ v, (S.site v).Local) (schema : ∀ v, (S.site v).Schema)
    (relative : ∀ v, (S.site v).RelativeBoxes)
    (codes : S.values = FieldPowers.entry (Fintype.equivFin F).symm)
    (locality : (site N L.cell c siteID S.edgeID S.portID S.site).Local)
    (range : let s := site N L.cell c siteID S.edgeID S.portID S.site
      ∀ (g : Fin s.work → Bool) obs, s.observe (Inherited.bits g (incomingBits S L owners bank q c))=some obs →
        ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F)
    (fit : let s := site N L.cell c siteID S.edgeID S.portID S.site
      ∀ (g : Fin s.work → Bool) obs, s.observe (Inherited.bits g (incomingBits S L owners bank q c))=some obs →
        (obs.filterMap Prod.snd).length < 2^digits) :
    let s := site N L.cell c siteID S.edgeID S.portID S.site
    (∑ report : Fin (Fintype.card F) → Fin digits → Bool,
      ((validator s digits (incomingBits S L owners bank q c) report).weight : F) * reportScalar digits report) =
    ∑ g : Fin (externalBase N L.cell c S.workWidth) → Bool, S.rawCell L siteID owners bank q c g := by
  intro s
  rw [sum_validator s digits locality _ range fit,←codes]
  exact value_raw S L siteID owners bank q c loc schema relative

end
end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorMergedOwned
section
/-! # Independent scalar-report matrices for the real owned host rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.Inherited Packing.CellAddresses FiniteDiagonal
open BorderVNP.Cube Cube.Physical Cube.Scatter.Assignment FieldSiteDirectory
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (bank : Ports bits) (z : V.Public R)
  (u : Fin (R+1)) (digits : ℕ) (rows : List Reports.Row)
  (order : Fin rows.length ≃ {c : L.Cell // V.cellOwner R z c = u})

/-- The exact fully staged sparse site and its delivered field word at an
owned row ordinal. -/
noncomputable abbrev rowSite (i : Fin rows.length) :=
  site N L.cell (order i).val V.siteID S.edgeID S.portID S.site

/-- Ordered delivered data at the physical source and destination ends,
followed by the genuine external arguments of this host cell. -/
noncomputable abbrev rowInput (i : Fin rows.length) :=
  Placement.endSupply N L.cell (order i).val S.edgeID S.portID bank
    (routedEnds L (V.owners R) (V.readPublic R z))

/-- The true integer signed-validator weight times the true field scalar
return from this particular native row. -/
noncomputable def rowScore (i : Fin rows.length) (claim : Fin (Fintype.card F) → Fin digits → Bool) : F :=
  ((validator (rowSite V R z u rows order i) digits (rowInput V R bank z u rows order i) claim).weight : F) *
    reportScalar digits claim

/-- Summing the genuine bit-major reports independently for all owned
rows produces the exact host factor of the checked global public term. -/
theorem owned_validators (loc : ∀ v, (S.site v).Local) (schema : ∀ v, (S.site v).Schema)
    (relative : ∀ v, (S.site v).RelativeBoxes)
    (codes : S.values = FieldPowers.entry (Fintype.equivFin F).symm)
    (locality : ∀ i, (rowSite V R z u rows order i).Local)
    (range : ∀ i, let s := rowSite V R z u rows order i
      ∀ (g : Fin s.work → Bool) obs, s.observe (Inherited.bits g (rowInput V R bank z u rows order i))=some obs →
        ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F)
    (fit : ∀ i, let s := rowSite V R z u rows order i
      ∀ (g : Fin s.work → Bool) obs, s.observe (Inherited.bits g (rowInput V R bank z u rows order i))=some obs →
        (obs.filterMap Prod.snd).length < 2^digits) :
    (∑ claims : TaskReadback.Matrices F digits rows, ∏ i,
      rowScore V R bank z u digits rows order i (claims i)) =
    ∏ c : {c : L.Cell // V.cellOwner R z c = u},
      ∑ g, S.rawCell L V.siteID (V.owners R) bank (V.readPublic R z) c.val g := by
  rw [← Fintype.prod_sum]
  refine (Finset.prod_congr rfl (fun i _ => validator_raw S L V.siteID (V.owners R) bank (V.readPublic R z) (order i).val
    digits loc schema relative codes (locality i) (range i) (fit i))).trans ?_
  exact order.prod_comp (fun c => ∑ g, S.rawCell L V.siteID (V.owners R) bank (V.readPublic R z) c.val g)

end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorMergedHostRows
section
/-! # Field host factors from the actual owned-row RAM

The signed dispatch scans global call rows. The field scanner traverses compact
local rows. Both products use the same physical cell, by the rank computed from
the stored owner column. The local matrix comes from the bit-major report bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket.Supplement TeamRAM
open scoped Classical BigOperators

variable {F : Type*} [Field F] [Fintype F] {Orig : Type} {w : ℕ}

/-- The product of native signed validators on the physical global owner scan,
expressed in the compact local rank of each true seven-word task row. -/
theorem owned_product (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (m : Memory w)
    (value : ℕ → ℤ) (owners : ∀ c < l.cells, (m (l.call c)).val=l.owner raw c) :
    let f := (⟨l.team,l.calls,l.cells⟩ : CellDispatch.Frame)
    ((f.ownedRows m 0 f.count).map (fun c => value (l.before raw c))).prod =
      ∏ i : Fin (l.before raw l.cells), value i.val := by
  intro f
  have addr (i : Fin f.count) : f.address i.val=l.call i.val := by
    simp [f,CellDispatch.Frame.address,TypedTaskBuilder.Layout.call,Nat.add_comm,Nat.mul_comm]
  have eq := f.ownedRows_product m (Equiv.refl (Fin l.cells)) (fun c => value (l.before raw c))
    (fun c => l.owner raw c.val) (fun c => value (l.before raw c.val))
    (fun i => (addr i) ▸ owners i.val i.isLt) (fun _ _ => rfl)
  refine eq.trans ?_
  change (∏ c : Fin l.cells, if l.owner raw c.val=l.team then value (l.before raw c.val) else 1)=_
  rw [← Finset.prod_filter,Finset.prod_subtype (p:=fun c : Fin l.cells => l.owner raw c.val=l.team) _ (by simp)]
  exact (TypedTaskBuilder.ownedOrder l raw).prod_comp (fun i => value i.val)

/-- The signed validator and scalar products on the true RAM have one joint
factor for each local ownership ordinal. -/
theorem hostFactor_rows (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (owned : ℕ → Batch.Owned Orig)
    (supplied : ℕ → List Bool) (digits : ℕ → ℕ) (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool)
    (pub : Arg → Word w) (m : Memory w) (frame : CellDispatch.Frame.ofMemory pub m=⟨l.team,l.calls,l.cells⟩)
    (owners : ∀ c < l.cells, (m (l.call c)).val=l.owner raw c) :
    (inputs l raw owned supplied digits claims).hostFactor pub m =
      ∏ i : Fin (l.before raw l.cells), ((TypedBatch.cellInput (owned i.val).placed).weight : F) *
        Merged.reportScalar (digits i.val) (claims i.val) := by
  rw [Cells.Inputs.hostFactor,frame]
  let count := l.before raw l.cells
  let validator := fun i => (TypedBatch.cellInput (owned i).placed).weight
  change (((((⟨l.team,l.calls,l.cells⟩ : CellDispatch.Frame).ownedRows m 0 l.cells).map
      (fun c => validator (l.before raw c))).prod : ℤ) : F) *
      ((List.range count).map (fun i => Merged.reportScalar (digits i) (claims i))).prod=_
  rw [owned_product l raw m validator owners,Int.cast_prod]
  have rng : List.range count=List.ofFn (fun i : Fin count => i.val) := by
    apply List.ext_getElem <;> simp
  rw [rng,List.map_ofFn,List.prod_ofFn,← Finset.prod_mul_distrib]
  rfl

/-- Exact host factors at the true memory returned by the supplemental splice.
The global owner words used here were written by the task producer and
survive the actual splice. -/
theorem hostFactor_after_splice (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (owned : ℕ → Batch.Owned Orig)
    (supplied : ℕ → List Bool) (digits : ℕ → ℕ) (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool)
    (pub : Arg → Word w) (m : Memory w) (published : readings m=l.published raw)
    (apart : MetaOutside l (l.before raw l.cells) owned) {n : ℕ}
    (ready : Cells.Prepared (inputs l raw owned supplied digits claims) pub
      (Batch.written m (fun j => (owned j).cell) (l.before raw l.cells)) n) :
    let after := Batch.written m (fun j => (owned j).cell) (l.before raw l.cells)
    (inputs l raw owned supplied digits claims).hostFactor pub after =
      ∏ i : Fin (l.before raw l.cells), ((TypedBatch.cellInput (owned i.val).placed).weight : F) *
        Merged.reportScalar (digits i.val) (claims i.val) := by
  intro after
  apply hostFactor_rows
  · unfold CellDispatch.Frame.ofMemory
    rw [show (pub 0).val=l.frame from ready.pointer]
    congr 1
    · exact ready.fields.outer.1
    · exact ready.fields.outer.2.2.1
    · exact ready.fields.outer.2.2.2.1
  · intro c hc
    have kept := Batch.preserve m (fun j => (owned j).cell) (i:=0) (Nat.zero_le (l.before raw l.cells))
      (l.call c) (fun j _ hj => ((apart j hj).2.2 c hc).2)
    change readings after (l.call c)=_
    rw [show readings after (l.call c)=readings m (l.call c) from congrArg Fin.val kept,published]
    exact l.published_owner raw ready.room hc

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorOwnedContinuation
section
/-! # The true padding branch of the finite-field continuation

After the owned groups have returned, the four physical tests and writers
continue to the report choices and private calls exactly when the padded
ends have their required values. A failed test contributes the empty sum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open VPVNP.BurstRAM RoutingISA TeamContraction BorderVNP.Cube
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F] {w dim b h K s : ℕ}
variable (pub : Arg → Word w) (N : ℕ) (bank : Bank w) (mem : Memory w)

/-- The actual instructions following the cube's owned-group table in the assembled branch. -/
def codeFor (tasks : Code) : Code := .seq OpenSuffix.code (.seq tasks privateReturns)

section
variable (codec : Cells.Codec) (tasks : Code)
local notation "clib" => Cells.library F codec
local notation "cret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) clib fuel

/-- Reassociate the actual assembled code at its two native boundaries,
preserving the charged physical histories and all fetched scalar factors. -/
theorem at_owned_stage (table : TableEntry dim b h K s → F) (ticks burst clock : ℕ) :
    boundedWeight pub clib cret fuel (.seq (openCells table) (.seq tasks privateReturns)) bank mem ticks burst clock =
    boundedWeight pub clib cret fuel (.seq (CubeDeck.install table) (.seq (TeamRows.ownedGroups dim b h K s) (codeFor tasks))) bank mem ticks burst clock :=
  (reassociate_boundedWeight pub clib cret fuel [CubeDeck.install table,TeamRows.ownedGroups dim b h K s]
    OpenSuffix.code (.seq tasks privateReturns) bank mem ticks burst clock).symm

variable (H : OpenSuffix.Inputs) (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
variable (ticks burst clock : ℕ)
local notation "valid" => Padding.Layout.Valid (Padding.Layout.fromFrame (Fin.val (pub 0)) (readings mem)) (readings mem)
local notation "testCost" => OpenSuffix.Inputs.cost H (Fin.val (pub 0)) (readings mem)
local notation "Prefix" => Evaluator.BoundedReturns OpenSuffix.code pub mac bank mem ticks burst clock

include ready in
/-- A rejected padding assignment has exactly zero field contribution at every
native resource allowance. -/
theorem rejected_stage (fail : ¬valid) :
    boundedWeight pub clib cret fuel (codeFor tasks) bank mem ticks burst clock=0 := by
  have no (x : Prefix) : False := fail (((OpenSuffix.run H ready).sound x.val.property).1)
  exact (boundedWeight_seq pub clib OpenSuffix.code (.seq tasks privateReturns) bank mem ticks burst clock cret fuel).trans
    (Finset.sum_eq_zero fun x _ => (no x).elim)

include ready in
/-- On valid padded ends the native public suffix has exactly one returning
history, and the report program starts from its true bank and final RAM with
the exact residual clock. -/
theorem passing_stage (pass : valid) (fits : testCost ≤ ticks) :
    ∃ z : Evaluator.Returns OpenSuffix.code pub mac bank mem,
      readings z.val.2.2=H.image (pub 0).val (readings mem) ∧ traceCost z.val.1 ≤ testCost ∧
      boundedWeight pub clib cret fuel (codeFor tasks) bank mem ticks burst clock =
        boundedWeight pub clib cret fuel (.seq tasks privateReturns) z.val.2.1 z.val.2.2
          (ticks-traceCost z.val.1) burst clock := by
  have test : TestRun pub mac OpenSuffix.code bank mem testCost valid (fun z => z.mem=H.image (pub 0).val (readings mem)) := OpenSuffix.run H ready
  obtain ⟨es,t,mt,run,cost,result⟩ := test.complete pass
  let z : Evaluator.Returns OpenSuffix.code pub mac bank mem := ⟨⟨es,t,mt⟩,run⟩
  have unsigned : OpenSuffix.code.unsigned=true := by decide
  have det : OpenSuffix.code.deterministic=true := by decide
  have cap : Within ticks burst clock es := ⟨cost.trans fits,fun e he => (run.deterministic_extra det e he).le.trans (Nat.zero_le _),
    fun e he => by rw [(run.unsigned_events unsigned e he).1]; exact Nat.zero_le _⟩
  let p : Prefix := ⟨z,cap⟩
  have only (x : Prefix) : x=p := by
    obtain ⟨as,regs,ram⟩ := x.val.property.unique_of_deterministic det run
    exact Subtype.ext (Subtype.ext (Prod.ext as (Prod.ext regs ram)))
  refine ⟨z,result,cost,?_⟩
  let := Fintype.ofFinite Prefix
  rw [codeFor,boundedWeight_seq,Finset.sum_eq_single p]
  · change weight pub clib cret fuel OpenSuffix.code bank es * _ = _
    rw [weight_native pub clib cret fuel run (OpenSuffix.code.nativeOnly_of_unsigned unsigned),one_mul]
  · intro x _ ne
    exact (ne (only x)).elim
  · intro out; exact (out (Finset.mem_univ _)).elim

end

/-- The actual instructions following the cube's owned-group table in the assembled branch. -/
def code : Code := .seq OpenSuffix.code (.seq prepareTasks privateReturns)

section
variable (codec : Cells.Codec)
local notation "clib" => Cells.library F codec
local notation "cret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) clib fuel

/-- Reassociate the actual assembled code at its two native boundaries,
preserving the charged physical histories and all fetched scalar factors. -/
theorem at_owned_for (table : TableEntry dim b h K s → F) (ticks burst clock : ℕ) :
    boundedWeight pub clib cret fuel (.seq (openCells table) (.seq prepareTasks privateReturns)) bank mem ticks burst clock =
    boundedWeight pub clib cret fuel (.seq (CubeDeck.install table) (.seq (TeamRows.ownedGroups dim b h K s) code)) bank mem ticks burst clock :=
  at_owned_stage pub N bank mem codec prepareTasks table ticks burst clock

variable (H : OpenSuffix.Inputs) (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
variable (ticks burst clock : ℕ)
local notation "valid" => Padding.Layout.Valid (Padding.Layout.fromFrame (Fin.val (pub 0)) (readings mem)) (readings mem)
local notation "testCost" => OpenSuffix.Inputs.cost H (Fin.val (pub 0)) (readings mem)
local notation "Prefix" => Evaluator.BoundedReturns OpenSuffix.code pub mac bank mem ticks burst clock

include ready in
/-- A rejected padding assignment has exactly zero field contribution at every
native resource allowance. -/
theorem rejected_for (fail : ¬valid) :
    boundedWeight pub clib cret fuel code bank mem ticks burst clock=0 :=
  rejected_stage (F:=F) pub N bank mem codec prepareTasks H ready ticks burst clock fail

include ready in
/-- On valid padded ends the native public suffix has exactly one returning
history, and the report program starts from its true bank and final RAM with
the exact residual clock. -/
theorem passing_for (pass : valid) (fits : testCost ≤ ticks) :
    ∃ z : Evaluator.Returns OpenSuffix.code pub mac bank mem,
      readings z.val.2.2=H.image (pub 0).val (readings mem) ∧ traceCost z.val.1 ≤ testCost ∧
      boundedWeight pub clib cret fuel code bank mem ticks burst clock =
        boundedWeight pub clib cret fuel (.seq prepareTasks privateReturns) z.val.2.1 z.val.2.2
          (ticks-traceCost z.val.1) burst clock :=
  passing_stage (F:=F) pub N bank mem codec prepareTasks H ready ticks burst clock pass fits
end

local notation "clib" => Cells.library F
local notation "cret" => Cells.terminals F
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) clib fuel

/-- Reassociate the actual assembled code at its two native boundaries,
preserving the charged physical histories and all fetched scalar factors. -/
theorem at_owned (table : TableEntry dim b h K s → F) (ticks burst clock : ℕ) :
    boundedWeight pub clib cret fuel (.seq (openCells table) (.seq prepareTasks privateReturns)) bank mem ticks burst clock =
    boundedWeight pub clib cret fuel (.seq (CubeDeck.install table) (.seq (TeamRows.ownedGroups dim b h K s) code)) bank mem ticks burst clock :=
  at_owned_for pub N bank mem .dense table ticks burst clock

variable (H : OpenSuffix.Inputs) (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
variable (ticks burst clock : ℕ)
local notation "valid" => Padding.Layout.Valid (Padding.Layout.fromFrame (Fin.val (pub 0)) (readings mem)) (readings mem)
local notation "testCost" => OpenSuffix.Inputs.cost H (Fin.val (pub 0)) (readings mem)
local notation "Prefix" => Evaluator.BoundedReturns OpenSuffix.code pub mac bank mem ticks burst clock

include ready in
/-- A rejected padding assignment has exactly zero field contribution at every
native resource allowance. -/
theorem rejected (fail : ¬valid) :
    boundedWeight pub clib cret fuel code bank mem ticks burst clock=0 :=
  rejected_for (F:=F) pub N bank mem .dense H ready ticks burst clock fail

include ready in
/-- On valid padded ends the native public suffix has exactly one returning
history, and the report program starts from its true bank and final RAM with
the exact residual clock. -/
theorem passing (pass : valid) (fits : testCost ≤ ticks) :
    ∃ z : Evaluator.Returns OpenSuffix.code pub mac bank mem,
      readings z.val.2.2=H.image (pub 0).val (readings mem) ∧ traceCost z.val.1 ≤ testCost ∧
      boundedWeight pub clib cret fuel code bank mem ticks burst clock =
        boundedWeight pub clib cret fuel (.seq prepareTasks privateReturns) z.val.2.1 z.val.2.2
          (ticks-traceCost z.val.1) burst clock :=
  passing_for (F:=F) pub N bank mem .dense H ready ticks burst clock pass fits

end FiniteEvaluator.OwnedContinuation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorOwnedFactors
section
/-! # The local evaluation of a genuinely returned owned-group assignment

At a passing physical padding assignment, the four public opening stages
have one exact RAM endpoint. The remaining native paths are indexed by the
field-label reports of its owned cells. At that endpoint the source cube
entries are those of the original assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube CellPacket.Supplement
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F] {w n b h K s : ℕ}
variable (pub : Arg → Word w) (N : ℕ) (bank : Bank w) (mem : Memory w)
variable (H : OpenSuffix.Inputs) (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
variable (a : CubeArena.Layout) (reserved : DiagonalTallyAllocation.BeforeTasks) (deckEnd : ℕ)
variable (Y : CubePacket.Inputs n b h K s F) (original : CubePacket.Prepared Y pub mem)
variable (report : Reports.Layout) (rows : List Reports.Row) (tasks : TypedTaskBuilder.Layout)
variable (supp : ℕ → Batch.Cell) (count controls : ℕ)
variable (openPlace : OpenSuffix.Placement H a reserved (pub 0).val (readings mem))
variable (writePlace : TaskReadback.Placement pub Y report rows tasks supp count a.header.packetBase a.cellBank a.stop deckEnd)
variable (gap : deckEnd ≤ reserved.start)
variable (source : ∀ out : Memory w, readings out=H.image (pub 0).val (readings mem) →
  TaskReadback.Setup pub out report rows tasks supp count controls)
variable (fieldCount : report.scalars=Fintype.card F)

section
variable (codec : Cells.Codec)
local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "Values" => TaskReadback.Matrices F (Reports.Layout.digits report) rows

include ready original openPlace writePlace gap source fieldCount in
/-- Full finite-field multiplier after the owned row program, on its real
passing memory, with the two true charges subtracted from the overall clock. -/
theorem passing_factors_for (ticks burst clock : ℕ)
    (padding : (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem))
    (time : H.cost (pub 0).val (readings mem) ≤ ticks)
    (wide : 2*Fintype.card F<w) (privateRoom : 2*Fintype.card F<fuel)
    (oneWord : 1 ≤ TeamScales.width N (1/2)) (wordCap : TeamScales.width N (1/2) ≤ burst)
    (choiceCap : N^25 ≤ clock) :
    ∃ z : Evaluator.Returns OpenSuffix.code pub mac bank mem,
      ∃ E : Values ≃ Evaluator.Returns prepareTasks pub mac z.val.2.1 z.val.2.2,
      readings z.val.2.2=H.image (pub 0).val (readings mem) ∧
      (∀ c : Values, ∀ i : Fin rows.length,
        ((Reports.rebit rows ((E c).val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits=
          FiniteScalarRounds.stream F (c i)) ∧
      ∀ X : Values → Cells.Inputs F, (∀ c : Values, let out := E c
        Cells.Prepared (X c) pub out.val.2.2 N codec ∧ CubePacket.Sources Y (X c).layout ∧
        traceCost z.val.1+traceCost out.val.1+(X c).validatorCost pub out.val.2.2+(X c).scalarCost+Y.cost ≤ ticks) →
      boundedWeight pub lib ret fuel code bank mem ticks burst clock =
        (∑ c : Values, (X c).hostFactor pub (E c).val.2.2) * ∏ i, Y.scalar i := by
  obtain ⟨z,image,_,suffix⟩ := passing_for (F:=F) pub N bank mem codec H ready ticks burst clock padding time
  have held := original.transfer Y (OpenSuffix.placed_words H a reserved deckEnd Y ready openPlace z.property
    writePlace.ordered.1 writePlace.ordered.2.2.2 gap writePlace.operands)
  obtain ⟨E,bits,factors⟩ := TaskReadback.report_factors_for pub z.val.2.1 z.val.2.2 N Y report rows tasks supp count controls
    (source _ image) writePlace held fieldCount codec (ticks-traceCost z.val.1) burst clock wide privateRoom oneWord wordCap choiceCap
  refine ⟨z,E,image,bits,fun X checked => suffix.trans (factors X ?_)⟩
  intro c
  obtain ⟨cell,locations,clockRoom⟩ := checked c
  exact ⟨cell,locations,by omega⟩

end

local notation "lib" => Cells.library F
local notation "ret" => Cells.terminals F
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "Values" => TaskReadback.Matrices F (Reports.Layout.digits report) rows

include ready original openPlace writePlace gap source fieldCount in
/-- Full finite-field multiplier after the owned row program, on its real
passing memory, with the two true charges subtracted from the overall clock. -/
theorem passing_factors (ticks burst clock : ℕ)
    (padding : (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem))
    (time : H.cost (pub 0).val (readings mem) ≤ ticks)
    (wide : 2*Fintype.card F<w) (privateRoom : 2*Fintype.card F<fuel)
    (oneWord : 1 ≤ TeamScales.width N (1/2)) (wordCap : TeamScales.width N (1/2) ≤ burst)
    (choiceCap : N^25 ≤ clock) :
    ∃ z : Evaluator.Returns OpenSuffix.code pub mac bank mem,
      ∃ E : Values ≃ Evaluator.Returns prepareTasks pub mac z.val.2.1 z.val.2.2,
      readings z.val.2.2=H.image (pub 0).val (readings mem) ∧
      (∀ c : Values, ∀ i : Fin rows.length,
        ((Reports.rebit rows ((E c).val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits=
          FiniteScalarRounds.stream F (c i)) ∧
      ∀ X : Values → Cells.Inputs F, (∀ c : Values, let out := E c
        Cells.Prepared (X c) pub out.val.2.2 N ∧ CubePacket.Sources Y (X c).layout ∧
        traceCost z.val.1+traceCost out.val.1+(X c).validatorCost pub out.val.2.2+(X c).scalarCost+Y.cost ≤ ticks) →
      boundedWeight pub lib ret fuel code bank mem ticks burst clock =
        (∑ c : Values, (X c).hostFactor pub (E c).val.2.2) * ∏ i, Y.scalar i :=
  passing_factors_for pub N bank mem H ready a reserved deckEnd Y original report rows tasks supp count controls
    openPlace writePlace gap source fieldCount .dense ticks burst clock padding time wide privateRoom oneWord wordCap choiceCap

end FiniteEvaluator.OwnedContinuation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorOwnedProduct
section
/-! # All-team field value at the received routing words

The complete native installer and owned-group histories have weight one.
Reindexing their bounded chronological tuples by the distributed assignment
dictionary leaves the product of the actual continuations. Each continuation
starts at its own reached memory and spends its own remaining ticks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open VPVNP.BurstRAM RoutingISA TeamContraction BorderVNP.Cube
open scoped BigOperators Classical


variable {n b h K s w : ℕ} {F : Type*} [Field F] [Fintype F]
variable (table : TableEntry n b h K s → F) (N : ℕ)

local notation "lib" => Cells.library F
local notation "ret" => Cells.terminals F
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "head" => CubeTriple.installGroups table
local notation "whole" => Code.seq (openCells table) (Code.seq prepareTasks privateReturns)

omit [Field F] in
/-- The constant deck installation and the actual owned-group scan contain
only ordinary native instructions, including the true local assignment guesses. -/
theorem installGroups_nativeOnly : (head).nativeOnly=true := by
  have fixed := (CubeDeck.install table).nativeOnly_of_unsigned (CubeConstants.install_unsigned (CubeDeck.entry table)).1
  exact Bool.and_eq_true_iff.mpr ⟨fixed,OAI.Computability.BorderVNP.RoutingISA.Evaluator.owned_native n b h K s⟩

section Codec

variable (codec : Cells.Codec)
local notation "clib" => Cells.library F codec
local notation "cret" => Cells.terminals F codec
local notation "cmac" => TeamSiteEvents.macros (w:=w) clib fuel

section Preparation

variable (prep : Code)
local notation "assembled" => Code.seq (openCells table) (Code.seq prep privateReturns)
local notation "continuation" => codeFor prep

/-- The local bounded word-program sum over genuine installer and group returns
with the residual native budget. -/
theorem group_sum_stage (pub : Arg → Word w) (bank : Bank w) (mem : Memory w) (ticks burst clock : ℕ) :
    letI := Fintype.ofFinite (Evaluator.BoundedReturns head pub cmac bank mem ticks burst clock)
    boundedWeight pub clib cret fuel assembled bank mem ticks burst clock =
      ∑ p : Evaluator.BoundedReturns head pub cmac bank mem ticks burst clock,
        boundedWeight pub clib cret fuel continuation p.val.val.2.1 p.val.val.2.2 (ticks-traceCost p.val.val.1) burst clock := by
  apply (at_owned_stage pub N bank mem codec prep table ticks burst clock).trans
  apply (reassociate_boundedWeight pub clib cret fuel [CubeDeck.install table] (TeamRows.ownedGroups n b h K s)
    continuation bank mem ticks burst clock).trans
  apply (boundedWeight_seq pub clib head continuation bank mem ticks burst clock cret fuel).trans
  apply Finset.sum_congr rfl
  intro x _
  rw [weight_native pub clib cret fuel x.val.property (installGroups_nativeOnly table),one_mul]

variable {Team I : Type*} [Fintype Team] [Fintype I]
variable (pub : Team → Arg → Word w) (bank : Team → Bank w) (mem : Team → Memory w)
variable (ticks : Team → ℕ) (burst clock : ℕ)

local notation "CodecHist" => (fun t => Evaluator.Returns head (pub t) cmac (bank t) (mem t))
local notation "CodecBounded" => (fun t => Evaluator.BoundedReturns head (pub t) cmac (bank t) (mem t) (ticks t) burst clock)

/-- The distributed private assignment dictionary exhausts the product of
native team histories at the actual received routing words. The cutoffs are
checked on every distributed assignment and retained on every continuation. -/
theorem routed_product_stage (dictionary : I ≃ ((t : Team) → CodecHist t))
    (time : ∀ i t, traceCost (dictionary i t).val.1 ≤ ticks t) (choose : 1 ≤ clock) :
    (∏ t, boundedWeight (pub t) clib cret fuel assembled (bank t) (mem t) (ticks t) burst clock) =
      ∑ i : I, ∏ t, let p := dictionary i t
        boundedWeight (pub t) clib cret fuel continuation p.val.2.1 p.val.2.2 (ticks t-traceCost p.val.1) burst clock := by
  let (t : Team) := Fintype.ofFinite (CodecBounded t)
  let checked (i : I) (t : Team) : CodecBounded t := ⟨dictionary i t,
    ((dictionary i t).property.nativeOnly_limits (installGroups_nativeOnly table)).mono (time i t) (Nat.zero_le _) choose⟩
  let E : I ≃ ((t : Team) → CodecBounded t) := Equiv.ofBijective checked (by
    constructor
    · intro i j h
      exact dictionary.injective (funext fun t => congrArg Subtype.val (congrFun h t))
    · intro x
      obtain ⟨i,hi⟩ := dictionary.surjective (fun t => (x t).val)
      exact ⟨i,funext fun t => Subtype.ext (congrFun hi t)⟩)
  let value (t : Team) (p : CodecBounded t) := boundedWeight (pub t) clib cret fuel continuation p.val.val.2.1 p.val.val.2.2
    (ticks t-traceCost p.val.val.1) burst clock
  calc
    _ = ∏ t, ∑ p : CodecBounded t, value t p := Finset.prod_congr rfl (fun t _ => group_sum_stage table N codec prep (pub t) (bank t) (mem t) (ticks t) burst clock)
    _ = ∑ z : (t : Team) → CodecBounded t, ∏ t, value t (z t) := Fintype.prod_sum value
    _ = _ := (E.sum_comp (fun z => ∏ t, value t (z t))).symm

end Preparation

/-- The local bounded word-program sum over genuine installer and group returns
with the residual native budget. -/
theorem group_sum_for (pub : Arg → Word w) (bank : Bank w) (mem : Memory w) (ticks burst clock : ℕ) :
    letI := Fintype.ofFinite (Evaluator.BoundedReturns head pub cmac bank mem ticks burst clock)
    boundedWeight pub clib cret fuel whole bank mem ticks burst clock =
      ∑ p : Evaluator.BoundedReturns head pub cmac bank mem ticks burst clock,
        boundedWeight pub clib cret fuel code p.val.val.2.1 p.val.val.2.2 (ticks-traceCost p.val.val.1) burst clock :=
  group_sum_stage table N codec prepareTasks pub bank mem ticks burst clock

variable {Team I : Type*} [Fintype Team] [Fintype I]
variable (pub : Team → Arg → Word w) (bank : Team → Bank w) (mem : Team → Memory w)
variable (ticks : Team → ℕ) (burst clock : ℕ)

local notation "CodecHist" => (fun t => Evaluator.Returns head (pub t) cmac (bank t) (mem t))
local notation "CodecBounded" => (fun t => Evaluator.BoundedReturns head (pub t) cmac (bank t) (mem t) (ticks t) burst clock)

/-- The distributed private assignment dictionary exhausts the product of
native team histories at the actual received routing words. The cutoffs are
checked on every distributed assignment and retained on every continuation. -/
theorem routed_product_for (dictionary : I ≃ ((t : Team) → CodecHist t))
    (time : ∀ i t, traceCost (dictionary i t).val.1 ≤ ticks t) (choose : 1 ≤ clock) :
    (∏ t, boundedWeight (pub t) clib cret fuel whole (bank t) (mem t) (ticks t) burst clock) =
      ∑ i : I, ∏ t, let p := dictionary i t
        boundedWeight (pub t) clib cret fuel code p.val.2.1 p.val.2.2 (ticks t-traceCost p.val.1) burst clock :=
  routed_product_stage table N codec prepareTasks pub bank mem ticks burst clock dictionary time choose

end Codec

/-- The local bounded word-program sum over genuine installer and group returns
with the residual native budget. -/
theorem group_sum (pub : Arg → Word w) (bank : Bank w) (mem : Memory w) (ticks burst clock : ℕ) :
    letI := Fintype.ofFinite (Evaluator.BoundedReturns head pub mac bank mem ticks burst clock)
    boundedWeight pub lib ret fuel whole bank mem ticks burst clock =
      ∑ p : Evaluator.BoundedReturns head pub mac bank mem ticks burst clock,
        boundedWeight pub lib ret fuel code p.val.val.2.1 p.val.val.2.2 (ticks-traceCost p.val.val.1) burst clock :=
  group_sum_for table N .dense pub bank mem ticks burst clock

variable {Team I : Type*} [Fintype Team] [Fintype I]
variable (pub : Team → Arg → Word w) (bank : Team → Bank w) (mem : Team → Memory w)
variable (ticks : Team → ℕ) (burst clock : ℕ)

local notation "Hist" => (fun t => Evaluator.Returns head (pub t) mac (bank t) (mem t))
local notation "Bounded" => (fun t => Evaluator.BoundedReturns head (pub t) mac (bank t) (mem t) (ticks t) burst clock)

/-- The distributed private assignment dictionary exhausts the product of
native team histories at the actual received routing words. The cutoffs are
checked on every distributed assignment and retained on every continuation. -/
theorem routed_product (dictionary : I ≃ ((t : Team) → Hist t))
    (time : ∀ i t, traceCost (dictionary i t).val.1 ≤ ticks t) (choose : 1 ≤ clock) :
    (∏ t, boundedWeight (pub t) lib ret fuel whole (bank t) (mem t) (ticks t) burst clock) =
      ∑ i : I, ∏ t, let p := dictionary i t
        boundedWeight (pub t) lib ret fuel code p.val.2.1 p.val.2.2 (ticks t-traceCost p.val.1) burst clock :=
  routed_product_for table N .dense pub bank mem ticks burst clock dictionary time choose

end FiniteEvaluator.OwnedContinuation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPublicFiber
section
/-! # Accepted transmissions over a fixed common broadcast

Fixing the declaration and the complete selector-bearing shared rows leaves
exactly the native private packet choices. The words in this fiber record
each team's private bits in physical chronological order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube Cube.Physical Cube.Scatter Cube.Scatter.Assignment
open Physical.NativeAssignments FiniteEvaluator
open scoped Classical BigOperators

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)

local notation "owners" => V.owners R
local notation "obs" => Assignment.Routed.encode owners (Prod.fst raw)
local notation "sel" => Sigma.fst (Prod.fst raw)
local notation "axis" => chosen L.bitWidth L.supply sel
local notation "enc" => nativeWordsEquiv L.bitWidth L.supply sel axis (owners sel)

/-- Checked public words whose declaration and shared lists are precisely
the observed transmission. Their private lists are unconstrained except
for the real decoder's length checks. -/
abbrev PublicFiber := {z : V.Public R // z.val.declaration=(obs).declaration ∧ z.val.shared=(obs).shared}

theorem shared_eq (f : CubeTriple.Fiber raw.1.2) :
    (Assignment.Routed.encode owners (V.withPrivate R raw f).1).shared=(obs).shared := by
  funext p
  change commonSelectors sel axis p ++ ((enc f.val).1 p).val =
    commonSelectors sel axis p ++ ((enc raw.1.2).1 p).val
  rw [f.property]

/-- The observed packet fiber emits a checked triple of declaration, shared
lists and team-private lists. -/
noncomputable def publicOnFiber (f : CubeTriple.Fiber raw.1.2) : V.PublicFiber R raw :=
  ⟨(Assignment.Routed.wordsEquiv owners L.bitWidth L.supply) (V.withPrivate R raw f).1,
    rfl,V.shared_eq R raw f⟩

/-- Every checked choice of chronological team words over the observed
declaration and common lists decodes to exactly one actual private assignment. -/
noncomputable def publicFiberEquiv : CubeTriple.Fiber raw.1.2 ≃ V.PublicFiber R raw := by
  apply Equiv.ofBijective (V.publicOnFiber R raw)
  constructor
  · intro f g h
    have eq : (V.withPrivate R raw f).1 = (V.withPrivate R raw g).1 :=
      (Assignment.Routed.wordsEquiv owners L.bitWidth L.supply).injective (congrArg Subtype.val h)
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj eq).2)
  · rintro ⟨⟨⟨decl,common,tapes⟩,accepted⟩,hd,hc⟩
    change decl=(obs).declaration at hd
    change common=(obs).shared at hc
    subst decl
    subst common
    let a := Assignment.Routed.physicalShared owners raw.1
    let privateWords : TeamPrivateWords L.bitWidth L.supply sel axis (owners sel) :=
      fun t => ⟨tapes t,accepted.sizes a (Assignment.Routed.encode_shared owners raw.1).symm t⟩
    let f := (enc).symm ((enc raw.1.2).1,privateWords)
    have hf : enc f=((enc raw.1.2).1,privateWords) := (enc).apply_symm_apply _
    let choice : CubeTriple.Fiber raw.1.2 := ⟨f,by simpa only using (congrArg Prod.fst hf)⟩
    refine ⟨choice,Subtype.ext (Subtype.ext (Assignment.Routed.Words.ext rfl (V.shared_eq R raw choice) ?_))⟩
    funext t
    change ((enc f).2 t).val=tapes t
    rw [hf]

/-- Decoding each accepted word fiber returns the same selectors and
the actual underlying distributed choices of its inverse. -/
theorem readPublic_fiber (f : CubeTriple.Fiber raw.1.2) :
    V.readPublic R (V.publicFiberEquiv R raw f).val=(V.withPrivate R raw f).1 :=
  (Assignment.Routed.wordsEquiv owners L.bitWidth L.supply).symm_apply_apply _

/-- An exact finite reindexing for the private work of one fixed routed
broadcast, including when a private list has length zero. -/
theorem sum_publicFiber [Fintype (CubeTriple.Fiber raw.1.2)] [Fintype (V.PublicFiber R raw)]
    (work : CubeTriple.Fiber raw.1.2 → F) :
    ∑ f, work f=∑ z, work ((V.publicFiberEquiv R raw).symm z) :=
  Fintype.sum_equiv (V.publicFiberEquiv R raw) _ _ fun _ => by rw [Equiv.symm_apply_apply]

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSignedPublicEntries
section
/-! # The scalar deck read by each team of a checked public word

On the true fragment-inclusive arena the local cube lookup returns one field
entry for each vertex that the reconstructed selectors assign to this team.
These are the same factors as the checked public word uses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube Cube.Physical Cube.Scatter Cube.Scatter.Assignment
open FiniteEvaluator CubeVisits RoutingISA VPVNP.BurstRAM
open scoped Classical BigOperators

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (u : Fin (R+1))
  (header profile cells cables maxRows stride : ℕ)
  (entry : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F) (params : SignedTaskArena.Parameters)
local notation "ar" => planArena L R header profile cells cables maxRows stride
local notation "sa" => signedPlanArena L R header profile cells cables maxRows stride entry params
local notation "base" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header ar)
local notation "Y" => V.signedInputs R raw u header profile cells cables maxRows stride entry params

/-- The published scalar-return slots agree term by term with the cube table
of the recovered packet word, including for zero entries. -/
theorem signed_public_entries (fixed : ∀ p, L.table p=entry) :
    (∏ i, (Y).scalar i) = ∏ j : Fin (V.teamPairs R raw u).length,
      selected entry (FieldSiteDirectory.cubeInputs L (V.owners R) raw.1) ((V.teamPairs R raw u).get j) := by
  let frame := (sa).lookupFrame (V.teamPairs R raw u).length
  refine (V.cubeInputs_product R raw u base frame rfl entry (ar).stop (sa).after.ids fixed).trans ?_
  apply Finset.prod_congr rfl
  intro j _
  unfold teamEntry
  rw [fixed]
  rfl

/-- On a passing branch, the physically indexed cube scalar factor and
the owned host-cell factors are precisely the checked public team value. -/
theorem ownedPublicValue_signed (fixed : ∀ p, L.table p=entry) (bank : Ports bits)
    (z : V.Public R) (decoded : V.readPublic R z=raw.1) :
    V.ownedPublicValue R entry bank z u =
      (∏ c : {c : L.Cell // V.cellOwner R z c=u},
        ∑ g, S.rawCell L V.siteID (V.owners R) bank raw.1 c.val g) * ∏ i, (Y).scalar i := by
  let host (q : Physical.NativeAssignments.Routed (b:=L.bitWidth) (s:=L.supply) (V.owners R)) :=
    ∏ c : {c : L.Cell // V.cellOwner R z c=u}, ∑ g, S.rawCell L V.siteID (V.owners R) bank q c.val g
  let vertex (q : Physical.NativeAssignments.Routed (b:=L.bitWidth) (s:=L.supply) (V.owners R)) :=
    let visits := teamList (chosen L.bitWidth L.supply q.1) L.blocks (V.owners R q.1) u
    ∏ j : Fin visits.length, selected entry (FieldSiteDirectory.cubeInputs L (V.owners R) q) (visits.get j)
  refine (congrArg (fun q => host q*vertex q) decoded).trans ?_
  exact congrArg (host raw.1 * ·) (V.signed_public_entries R raw u header profile cells cables maxRows stride entry params fixed).symm

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalReceivedTerms
section
/-! # Group the finite-field routed terms by their actual received shared lists -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube Cube.Physical Cube.Scatter.Assignment
open scoped BigOperators Classical
set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ)

/-- The two real transmission outputs visible to every successful joint
run before the independent private team choices are made. -/
def receivedWords (z : V.Public R) :
    LengthDeclaration L.dimension L.alphabet × (Symbols L.alphabet → List Bool) :=
  (z.val.declaration,z.val.shared)

/-- Exactly the declarations and full shared word arrays produced by
the genuine routed assignments of this selected terminal network. -/
abbrev Received := Set.range (V.receivedWords R)

/-- The received public class of one full checked native word. -/
def receive (z : V.Public R) : V.Received R := ⟨V.receivedWords R z,z,rfl⟩

theorem receive_surjective : Function.Surjective (V.receive R) := fun z =>
  ⟨z.property.choose,Subtype.ext z.property.choose_spec⟩

/-- Choose one routed assignment merely to name this fiber. Its original
private work bank and private team words do not affect the fiber. -/
noncomputable def receivedRaw (a : V.Received R) : V.Raw R :=
  (V.readPublic R a.property.choose,fun _ _ => false)

/-- Full accepted words yielding a specified received class are precisely
the private fiber used by the actual owned-group traversal. -/
noncomputable def receivedFiberEquiv (a : V.Received R) :
    {z : V.Public R // V.receive R z = a} ≃ V.PublicFiber R (V.receivedRaw R a) := by
  let z := a.property.choose
  have encoded : Routed.encode (V.owners R) (V.readPublic R z) = z.val :=
    congrArg Subtype.val ((Routed.wordsEquiv (V.owners R) L.bitWidth L.supply).apply_symm_apply z)
  have seen : V.receivedWords R z=a.val := a.property.choose_spec
  refine Equiv.subtypeEquivRight fun b => ?_
  change V.receive R b=a ↔ b.val.declaration=(Routed.encode (V.owners R) (V.readPublic R z)).declaration ∧
    b.val.shared=(Routed.encode (V.owners R) (V.readPublic R z)).shared
  rw [encoded,Subtype.ext_iff,←seen,Prod.ext_iff]
  rfl

/-- Genuine private words over a shared transmission are counted once
each. This fiber may contain many positive, negative, or zero contributions. -/
theorem value_by_received (bank : Ports bits) :
    letI : Fintype (V.Public R) := Fintype.ofEquiv _ (Routed.wordsEquiv (V.owners R) L.bitWidth L.supply)
    letI : Finite (V.Received R) := Finite.of_surjective _ (V.receive_surjective R)
    letI : Fintype (V.Received R) := Fintype.ofFinite _
    (∑ z : V.Public R, V.publicValue R bank z) =
      ∑ a : V.Received R, ∑ z : V.PublicFiber R (V.receivedRaw R a), V.publicValue R bank z.val := by
  let : Fintype (V.Public R) := Fintype.ofEquiv _ (Routed.wordsEquiv (V.owners R) L.bitWidth L.supply)
  let : Finite (V.Received R) := Finite.of_surjective _ (V.receive_surjective R)
  let : Fintype (V.Received R) := Fintype.ofFinite _
  refine (Fintype.sum_fiberwise (V.receive R) (V.publicValue R bank)).symm.trans ?_
  apply Finset.sum_congr rfl
  intro a _
  exact Fintype.sum_equiv (V.receivedFiberEquiv R a) _ _ (fun _ => rfl)

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0063
section


-- SOURCE OAI.Computability.BorderVNP.FiniteProfileSlottedFrame
section
/-! # Slotted writer operands on the true finite-field processor's prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open PackedHistoryCircuit Packing RoutingOutputs

private theorem pin_frame_of_core {w : ℕ} (B : PacketOperands) (other : Arg → Word w)
    (m : Memory w) (fitted : B.Fits w)
    (read : ∀ j : Fin 31, m (((B.bank other) 0).val+j.val)=(B.bank other) (Fin.ofNat 32 (j.val+1))) :
    Pins.Frame B.layout (readings (B.bank other)) (readings m) := by
  let pub := B.bank other
  have atWord (j : ℕ) (hj : j<31) : frameField (readings pub) (readings m) j = frameField
      (fun _ => 0) (operand pub) j := by
    simpa only [frameField,readings,operand,Nat.zero_add,pub] using congrArg Fin.val (read ⟨j,hj⟩)
  have p := (B.packetFrame other fitted).pins
  exact ⟨(atWord 0 (by decide)).trans p.team,(atWord 1 (by decide)).trans p.teams,
    (atWord 2 (by decide)).trans p.processors,(atWord 3 (by decide)).trans p.literal,
    (atWord 4 (by decide)).trans p.link,(atWord 21 (by decide)).trans p.ibase,
    (atWord 22 (by decide)).trans p.hbase,(atWord 23 (by decide)).trans p.width,
    (atWord 24 (by decide)).trans p.starbase⟩

variable {R r lit link inner n w o nt ng : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (L : Routing.WireLayout (R+1) r link) (u : Fin (R+1))
variable (ext : Exterior R r link → Bool) (bank : Bank w)
variable (lib : Fin 8 → TeamSite.Macro Q Γ nt ng) (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)

set_option maxRecDepth 5000 in
/-- Read the actual pin frame, five native schedule pointers and three writer
pointers on the intermediate private-placement memory of any finite exterior.
Only the immutable scalar choices are common between different exteriors. -/
theorem FrontReceipt.slotted_frame (task : SignedTaskArena.Layout) (D : Directory.Layout)
    (other : Arg → Word w) (extra : Fin 81 → Word w) (start pinClock fresh origin gap : ℕ)
    (headerBits : List Bool) (words : Fin o → ℕ) :
    let A := ProfileArena.arena G L ([] : List (Word w))
    let B := ProfileArena.operands G L ([] : List (Word w)) extra Fin.elim0 start u
    let params := core (withDemandBase (task.routeBank A.frame other) A.next) origin task.cube.cables task.cube.cells
    let pub := B.bank params
    let fields := G.processorFields u Fin.elim0 ext A.ibase A.hbase A.dense
    let pl := privateLayout A.frame origin task.cube.cables task.cube.cells D.entries D.description gap
    B.Fits w → A.next ≤ fresh → A.next ≤ origin → A.next < 2^w → task.cube.stop < 2^w →
    (extra 41).val=task.cube.hostDirectory →
    ∀ (z : Returns profileFront pub (TeamSiteEvents.macros lib fuel) bank (processorMemory fields w)),
      FrontReceipt G u ext A.ibase A.hbase A.dense L.header A.broadcastBase pub bank lib ret fuel z A.copied extra
        headerBits pinClock fresh origin words →
      ∀ placed : Memory w, pl.Image (readings z.val.2.2) D.entries (readings placed) →
      Pins.Frame B.layout (readings pub) (readings placed) ∧
      (∀ count, TablePointers (task.cube.table A.frame count) (readings placed)) ∧
      readings placed ((pub 0).val+8)=A.next ∧ readings placed ((pub 0).val+12)=task.cube.records ∧
      readings placed ((pub 0).val+72)=task.cube.hostDirectory := by
  intro A B params pub fields pl fitted freshLo originLo nextFit cubeFit host z receipt placed place
  have frame : (pub 0).val=A.frame := B.frameBase_word _ fitted
  have broadcast : A.frame+112 ≤ A.broadcastBase := by change A.frame+112 ≤ A.frame+112+A.copied; omega
  have lo : A.broadcastBase+L.header=A.ibase := rfl
  have endLo : A.ibase+A.count ≤ A.next := by change A.ibase+A.count ≤ A.ibase+A.count+A.count; omega
  have high : A.ibase ≤ A.hbase := Nat.le_add_right ..
  obtain ⟨_,hw,he⟩ := receipt.route_sources G u ext A.ibase A.hbase A.dense L.header A.broadcastBase pub bank
    lib ret fuel (frame ▸ broadcast) (by omega) (by omega) (endLo.trans freshLo)
  have low (j : ℕ) (hj : j<112) : placed ((pub 0).val+j) = z.val.2.2 ((pub 0).val+j) := by
    apply Fin.ext
    apply private_before_ends place
    dsimp only [bases]; omega
  have ordinary (j : Fin 31) := (low j.val (by have := j.isLt; omega)).trans (hw j)
  have pointers (c : ℕ) : TablePointers (task.cube.table A.frame c) (readings placed) := by
    apply pinnedTablePointers task B A.frame c other origin task.cube.cables task.cube.cells placed cubeFit
    intro i hi
    have lt : i<31 := by simp at hi; omega
    have raw := ordinary ⟨i,lt⟩
    rw [frame] at raw
    convert raw using 1
    simp at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
  have raw : (pub 9).val=A.next := Nat.mod_eq_of_lt nextFit
  have rawAt := congrArg Fin.val (ordinary (8 : Fin 31))
  have hostAt := congrArg Fin.val (he (41 : Fin 81))
  change (z.val.2.2 ((pub 0).val+31+41)).val=(extra 41).val at hostAt
  refine ⟨pin_frame_of_core B params placed fitted ordinary,pointers,rawAt.trans raw,?_,?_⟩
  · rw [frame]; exact (pointers 0).records
  · exact (congrArg Fin.val (low 72 (by decide))).trans (by rw [←host]; exact hostAt)

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteProfileSlottedNetwork
section
/-! # Genuine seven-word receiving slots on a finite candidate's selected network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open PackedHistoryCircuit Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank
open scoped Classical

theorem private_size_le {C E : ℕ} {A : Type*} [Fintype A] (sc : A → Fin C) (sw : A → ℕ)
    (old : Fin E → Fin C) (gap desc : ℕ) (c : Fin C) :
    DataSlabs.size (Sum.elim (Sum.elim sc id) old)
      (Sum.elim (Sum.elim sw (fun _ : Fin C => gap)) (fun _ : Fin E => desc)) c ≤
        DataSlabs.size sc sw c+gap+E*desc := by
  let cell := Sum.elim sc (id : Fin C → Fin C)
  let width := Sum.elim sw (fun _ : Fin C => gap)
  change DataSlabs.size (Sum.elim cell old) (Sum.elim width (fun _ => desc)) c ≤ _
  rw [←reservedSize sc sw gap c]
  change (∑ i : (A ⊕ Fin C) ⊕ Fin E, if Sum.elim cell old i = c then Sum.elim width (fun _ => desc) i else 0) ≤ _
  rw [Fintype.sum_sum_type]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : Fin E, desc := Finset.sum_le_sum fun i _ => by
      simp only [Sum.elim_inr]
      by_cases h : old i = c <;> simp [h]
    _ = E*desc := by simp

variable {R r lit link inner n w o nt ng : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (L : Routing.WireLayout (R+1) r link) (u : Fin (R+1))
variable (ext : Exterior R r link → Bool) (bank : Bank w)
variable (lib : Fin 8 → TeamSite.Macro Q Γ nt ng) (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
/-- At a reached finite profile, derive all writer operands from actual network
representation, geometry output and native private placement. The slot model includes
the report gap and every retained original private description. -/
noncomputable def FrontReceipt.slottedNetwork {D s p depth k b : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {σ : Type*} [Fintype σ] (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (N : Network D P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c, (F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ t, bits (live t)=dir.block)
    (other : Arg → Word w) (extra : Fin 81 → Word w) (start pinClock fresh origin gap : ℕ)
    (headerBits : List Bool) (words : Fin o → ℕ) :
    let A := ProfileArena.arena G L ([] : List (Word w))
    let B := ProfileArena.operands G L ([] : List (Word w)) extra Fin.elim0 start u
    let pub := B.bank (core (withDemandBase (task.routeBank A.frame other) A.next) origin task.cube.cables task.cube.cells)
    let fields := G.processorFields u Fin.elim0 ext A.ibase A.hbase A.dense
    let pl := privateLayout A.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
    let lo := (bases origin task.cube.cables task.cube.cells dir.entries).livePairs
    let sc := Sum.elim (fun x : SuppliedWord N cell => x.1) (id : Fin task.cube.cells → Fin task.cube.cells)
    let sw := Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
    let si := reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)
    B.Fits w → A.next ≤ fresh → A.next ≤ origin → A.next < 2^w → task.cube.stop < 2^w →
    (extra 41).val=task.cube.hostDirectory → A.next+7*dir.candidates ≤ task.cube.header.header →
    dir.teams=R+1 → dir.processors=r → dir.literal=G.program.length+lit → 0<dir.fields →
    dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) → dir.DestinationBounds →
    (∀ c, suppliedSize N cell c+gap+dir.entries*dir.description ≤ task.cube.cellStride) →
    ∀ (z : Returns profileFront pub (TeamSiteEvents.macros lib fuel) bank (processorMemory fields w)),
      FrontReceipt G u ext A.ibase A.hbase A.dense L.header A.broadcastBase pub bank lib ret fuel z A.copied extra
        headerBits pinClock fresh origin words →
      Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings z.val.2.2) →
      pl.Fits w (readings z.val.2.2) →
      ∀ mid : Memory w, pl.Image (readings z.val.2.2) dir.entries (readings mid) →
      SlottedWriter task.cube dir (ISA.placement (readings mid) pl.raw) (ISA.placement (readings mid) lo)
        B.layout pub mid A.next (Sum.elim sc (cell ∘ original)) (numbered si)
        (Sum.elim sw (fun _ => dir.description)) := by
  intro A B pub fields pl lo sc sw si fits freshLo originLo nextFit cubeFit host rawRoom dt dp dl active
    tail bound cap z receipt img fit mid place
  have pointers := receipt.slotted_frame G L u ext bank lib ret fuel task dir other extra start pinClock
    fresh origin gap headerBits words fits freshLo originLo nextFit cubeFit host z mid place
  have placed := img.networkPlacement N cell aux siteID edgeID portID F net ids wireFit dir original live liveWidth
    A.frame origin gap (readings z.val.2.2) (readings mid) place fit
  have sep := task.cube.separated
  have headLow : task.cube.header.header ≤ task.cube.packetEnd := by
    unfold CubeArena.Layout.packetEnd CubeHeaderInstall.bankStop CubeHeaderInstall.Inputs.packetBase; omega
  have upto : A.next ≤ task.cube.pairBase := by omega
  have ht : B.layout.stride=A.stride := by
    dsimp only [B,ProfileArena.operands,operandsAtSite,Wiring.pinLayout,A,ProfileArena.arena,Pins.Layout.stride,
      Pins.Layout.offset,StartupArena.stride]
    omega
  have lower : A.frame+112 ≤ A.next := by
    dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]; omega
  refine ⟨pointers.1,pointers.2.2,?_,?_,dt,active,tail,Nat.zero_lt_succ _,dp,dl,?_,?_,placed,bound,?_⟩
  · have base : (pub 0).val=A.frame := B.frameBase_word _ fits
    rw [base]; exact lower
  · have len := dir.directory_length_le (ISA.placement (readings mid) pl.raw) (ISA.placement (readings mid) lo)
    omega
  · rw [ht]; exact (show r*A.stride ≤ A.next by change A.frame ≤ A.next; omega).trans upto
  · change A.ibase+A.count ≤ task.cube.pairBase
    exact (show A.ibase+A.count ≤ A.next by unfold StartupArena.next StartupArena.hbase; omega).trans upto
  · intro c
    apply (private_size_le _ _ _ gap dir.description c).trans
    simpa only [dataSlabs_size] using cap c

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteProfilePublishedLabels
section
/-! # The actual label chooser on a published finite-field directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open PackedHistoryCircuit Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

variable {w : ℕ}

/-- Every occupied natural descriptor from the slotted writer is encoded
without wrapping, by its own real key and the size of that key's cell. -/
theorem slotted_row_words {a : CubeArena.Layout} {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {pub : Arg → Word w} {mid : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (write : SlottedWriter a D pp lp pins pub mid base cell id width)
    (teams : D.teams ≤ 2^w) (procs : D.processors ≤ 2^w) (fields : D.fields ≤ 2^w)
    (literal : D.literal<2^w) (cells : a.cells ≤ 2^w) (stride : a.cellStride ≤ 2^w) :
    ∀ i : Fin (D.directory pp lp).length,∀ j ∈ (D.directory pp lp)[i.val].words,j<2^w := by
  apply D.populated_words_fit_of_slabs pp lp write.destinations write.fields write.tailRoom teams procs fields literal
  · intro key
    rw [write.placement.entry]
    exact (cell (write.placement.key key)).isLt.trans_le cells
  · intro key
    rw [write.placement.entry,←write.placement.width_eq]
    exact (DataSlabs.base_end_le cell id width (write.placement.key key)).trans ((write.slabs _).trans stride)

/-- The public cells, cable endpoints and receiving rows read by the
actual chooser after publication. The equivalence of cell IDs is the
canonical cast by the computed count, so separate exterior runs can use it. -/
theorem slotted_label_placement {D s t d k b : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (a : CubeArena.Layout) (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin a.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin t)
    (F : Fields s a.cables t a.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (widthFit : b ≤ w) (positive : 0<a.cells)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block)
    (pub : Arg → Word w) (base origin gap : ℕ) (before mid : Memory w) :
    let head := (pub 0).val
    let h := privateLayout head origin a.cables a.cells dir.entries dir.description gap
    let tables := bases origin a.cables a.cells dir.entries
    let pp := ISA.placement (readings mid) h.raw
    let lp := ISA.placement (readings mid) tables.livePairs
    let rows := dir.directory pp lp
    let m := readings (ISA.publish mid head base rows)
    let l := LabelIndex.layout head m
    ∀ {I : Type*} [Fintype I] {sc : I → Fin a.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {pins},
    SlottedWriter a dir pp lp pins pub mid base sc sid sw →
    Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before) →
    h.Image (readings before) dir.entries (readings mid) → h.Fits w (readings before) →
    Header head origin a.cables a.cells dir.entries (readings before) →
    base+7*dir.candidates ≤ origin → origin < 2^w →
    dir.teams ≤ 2^w → dir.processors ≤ 2^w → dir.fields ≤ 2^w → dir.literal<2^w →
    a.cells ≤ 2^w → a.cellStride ≤ 2^w →
    ∃ (count : l.cells=a.cells) (ep : Endpoints l m) (edges : N.CrossingEdge cell ↪ Fin l.cableCount)
      (del : Fin rows.length ≃ Fin l.deliveryCount) (recv : Fin rows.length → Fin a.cells),
      (∀ i, (recv i).val=rows[i.val].cell) ∧
      RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables l m ep)
        (finCongr count.symm) (edges.sumMap del.toEmbedding) := by
  intro head h tables pp lp rows m l I _ sc sid sw pins write img placed fit headWords span hi
    teams procs fields literal cells stride
  have num : rows.length ≤ dir.candidates := dir.directory_length_le pp lp
  have low := write.rawStart
  change head+112 ≤ base at low
  have early : head+11 < origin := by omega
  have src : readings before (head+8)=base :=
    (private_before_ends placed _ (by dsimp [bases]; omega)).symm.trans write.pointers.1
  obtain ⟨ca,cc,de,rc,cn⟩ := chooser_header (readings before) mid rows headWords src early (by omega) placed (by omega)
  change l.cables=origin at ca
  change l.cableCount=a.cables at cc
  change l.deliveries=base at de
  change l.deliveryCount=rows.length at rc
  change l.cells=a.cells at cn
  let named : LabelIndex.Layout := {l with cables:=origin,cableCount:=a.cables,deliveries:=base,deliveryCount:=rows.length,cells:=a.cells}
  have same : named=l := by dsimp only [named]; rw [←ca,←cc,←de,←rc,←cn]
  obtain ⟨recv,atCell,ep,del,matchRows⟩ := after_private_placement named N cell aux siteID edgeID portID F x net ids
    wireFit hk widthFit positive dir original live liveWidth write.destinations head gap (readings before) mid
    img placed fit rfl (by change head+9<origin; omega) (by change head+9<base; omega)
    (Or.inr (by change base+7*rows.length ≤ origin; omega)) (slotted_row_words write teams procs fields literal cells stride)
  let witness (v : LabelIndex.Layout) := ∃ (count : v.cells=a.cells) (ep : Endpoints v m)
    (edges : N.CrossingEdge cell ↪ Fin v.cableCount) (del : Fin rows.length ≃ Fin v.deliveryCount)
    (recv : Fin rows.length → Fin a.cells), (∀ i, (recv i).val=rows[i.val].cell) ∧
      RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables v m ep)
        (finCongr count.symm) (edges.sumMap del.toEmbedding)
  exact (congrArg witness same).mp ⟨rfl,ep,CableTriples.wireOrd N cell edgeID,del,recv,atCell,matchRows⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteProfilePinnedHeaders
section
/-! # The finite candidate's common routing, geometry and cube frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open PackedHistoryCircuit Packing RoutingOutputs GeometryAdvice DiagonalResidueRAM CubeHeaderInstall

variable {R r lit link inner n w o nt ng : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (L : Routing.WireLayout (R+1) r link) (u : Fin (R+1))
variable (ext : Exterior R r link → Bool) (bank : Bank w)
variable (lib : Fin 8 → TeamSite.Macro Q Γ nt ng) (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)

set_option maxRecDepth 4500 in
/-- One concrete wide extension supplies both the geometry output schema and
the true native cube-table pointers, including the host bank at word 72. -/
theorem FrontReceipt.routing_headers (task : SignedTaskArena.Layout) (D : Directory.Layout)
    (other : Arg → Word w) (old : Fin 81 → Word w)
    (raw subt start clock fresh origin profile gates outputs width off ell : ℕ)
    (hdr : List Bool) (words : Fin o → ℕ) :
    let A := ProfileArena.arena G L ([] : List (Word w))
    let extra := signedProfileExtension task old D origin task.cube.cables task.cube.cells raw u.val subt
      fresh profile gates outputs width off ell
    let B := ProfileArena.operands G L ([] : List (Word w)) extra Fin.elim0 start u
    let other' := withDemandBase (task.routeBank A.frame other) A.next
    let pub := B.bank (core other' origin task.cube.cables task.cube.cells)
    let F := G.processorFields u Fin.elim0 ext A.ibase A.hbase A.dense
    B.Fits w → A.next ≤ fresh → A.next < 2^w → task.cube.stop < 2^w →
    controlsBase origin task.cube.cables task.cube.cells D.entries (D.teams*D.sites)+8 < 2^w →
    ∀ z : Returns profileFront pub (TeamSiteEvents.macros lib fuel) bank (processorMemory F w),
    FrontReceipt G u ext A.ibase A.hbase A.dense L.header A.broadcastBase pub bank lib ret fuel z A.copied extra
      hdr clock fresh origin words →
      (pub 0).val=A.frame ∧ (extra 41).val=task.cube.hostDirectory ∧
      Header A.frame origin task.cube.cables task.cube.cells D.entries (readings z.val.2.2) ∧
      readings z.val.2.2 (A.frame+92)=controlsBase origin task.cube.cables task.cube.cells D.entries (D.teams*D.sites) ∧
      readings z.val.2.2 (A.frame+8)=A.next := by
  intro A extra B other' pub F fitted reserve small room control z receipt
  have frame : (pub 0).val=A.frame := B.frameBase_word _ fitted
  have fr : A.frame+112 ≤ A.broadcastBase := by change A.frame+112 ≤ A.frame+112+A.copied; omega
  have ib : A.broadcastBase+L.header=A.ibase := rfl
  have hb : A.ibase+A.count=A.hbase := rfl
  have nx : A.hbase+A.count=A.next := rfl
  obtain ⟨_,ordinary,extended⟩ := receipt.route_sources G u ext A.ibase A.hbase A.dense L.header
    A.broadcastBase pub bank lib ret fuel (frame ▸ fr) (by omega) (by omega) (by change A.ibase+A.count ≤ fresh; omega)
  let prev := pinFields (task.extension raw u.val subt old) (Allocation.stop fresh profile gates outputs width w)
    task.cube.header.d (task.cube.n+1) (task.cube.h*task.cube.b) task.cube.header.blocks profile
    (Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
  have before := routing_frame_of_words B other' (directoryFields prev D) origin task.cube.cables task.cube.cells D.entries
    (D.teams*D.sites) fresh profile gates outputs width off ell z.val.2.2 (by omega) ordinary (fun i => by
      rw [extended i]; exact congrFun (signedProfileExtension_geometry ..) i)
  have hostFit : task.cube.hostDirectory<2^w := by
    have ord := task.cube.writer_order
    omega
  have get : (extra 41).val=task.cube.hostDirectory := by
    rw [show extra 41=task.extension raw u.val subt old 41 from signedProfileExtension_taskWord task old D origin task.cube.cables task.cube.cells raw u.val subt fresh profile gates outputs width off ell 41 (by decide)]
    rw [task.extension_cube raw u.val subt old 41 (by decide)]
    exact Nat.mod_eq_of_lt hostFit
  have rawAt := congrArg Fin.val (ordinary (8 : Fin 31))
  have arg : (pub 9).val=A.next := Nat.mod_eq_of_lt small
  exact ⟨frame,get,frame ▸ before.header,frame ▸ before.control,frame ▸ rawAt.trans arg⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteProfilePublishedWriter
section
/-! # Slotted writer and chooser returned by the actual finite publication program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open PackedHistoryCircuit Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank GeometryAdvice DiagonalResidueRAM CubeHeaderInstall
open BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

variable {R r lit link inner n w nt ng : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (L : Routing.WireLayout (R+1) r link) (u : Fin (R+1))
variable (ext : Exterior R r link → Bool) (bank : Bank w)
variable (lib : Fin 8 → TeamSite.Macro Q Γ nt ng) (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2500000 in
/-- For every actual accepted field profile, execute the two publication passes
on its own native memory, yielding the complete writer input and the corresponding
physical chooser placement, on exactly the same private placement return. -/
theorem FrontReceipt.published_writer {D s p depth k b v : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin task.cube.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^b)
    (hk : k ≤ b) (widthFit : b ≤ w) (positive : 0<task.cube.cells)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ t,bits (live t)=dir.block)
    (other : Arg → Word w) (old : Fin 81 → Word w) (gapIndex : 8<v) (controls : Fin v → Fin (2^b))
    (raw subt o start clock profile gates off ell : ℕ) (hdr : List Bool) (len : hdr.length=L.header) :
    let a := task.cube
    let A := ProfileArena.arena G L ([] : List (Word w))
    let outputs := a.cables*3+(RoutingOutputs.count a.cables a.cells dir.entries (dir.teams*dir.sites)+
      ((a.cells+(dir.entries+a.cells))+(v+o)))
    let fresh := A.next+7*dir.candidates
    let origin := Allocation.dest fresh profile gates outputs b
    let extra := signedProfileExtension task old dir origin a.cables a.cells raw u.val subt fresh profile gates outputs b off ell
    let B := ProfileArena.operands G L ([] : List (Word w)) extra Fin.elim0 start u
    let params := core (withDemandBase (task.routeBank A.frame other) A.next) origin a.cables a.cells
    let pub := B.bank params
    let fields := G.processorFields u Fin.elim0 ext A.ibase A.hbase A.dense
    let mac := TeamSiteEvents.macros lib fuel
    let f := G.transferFrame u L.header A.broadcastBase
    let h := privateLayout A.frame origin a.cables a.cells dir.entries dir.description (controls ⟨8,gapIndex⟩).val
    let tables := bases origin a.cables a.cells dir.entries
    let sc := Sum.elim (fun j : SuppliedWord N cell => j.1) (id : Fin a.cells → Fin a.cells)
    let sw := Sum.elim (supplyWidth N cell) (fun _ : Fin a.cells => (controls ⟨8,gapIndex⟩).val)
    let si := reserveID (C:=a.cells) (suppliedID N cell edgeID portID)
    B.Fits w → A.next < 2^w → a.stop < 2^w → fresh ≤ a.header.header →
    controlsBase origin a.cables a.cells dir.entries (dir.teams*dir.sites)+8<2^w →
    dir.teams=R+1 → dir.processors=r → dir.literal=G.program.length+lit → dir.link=link →
    dir.DestinationBounds → 0<dir.fields → dir.processors≤dir.sites → dir.entries≤dir.teams*dir.sites →
    dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) →
    (∀ c, suppliedSize N cell c+(controls ⟨8,gapIndex⟩).val+dir.entries*dir.description ≤ a.cellStride) →
    ISA.wordBound (ISA.placementBound dir tables.privatePairs tables.livePairs a.cellStride)<2^w →
    a.cells ≤ 2^w → ∀ words : Fin outputs → ℕ, ∀ z : Returns profileFront pub mac bank (processorMemory fields w),
    FrontReceipt G u ext A.ibase A.hbase A.dense L.header A.broadcastBase pub bank lib ret fuel z A.copied extra
      hdr clock fresh origin words →
    Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings z.val.2.2) →
    readings z.val.2.2 (controlsBase origin a.cables a.cells dir.entries (dir.teams*dir.sites)+8)=(controls ⟨8,gapIndex⟩).val →
    ∃ (es fs : List (TeamRAM.Event w)) (mr fr : Bank w) (mid : Memory w),
      let pp := ISA.placement (readings mid) h.raw
      let lp := ISA.placement (readings mid) tables.livePairs
      let rows := dir.directory pp lp
      let out := ISA.publish mid A.frame A.next rows
      let lab := LabelIndex.layout A.frame (readings out)
      Runs pub mac PrivatePlacement.program z.val.2.1 z.val.2.2 es mr mid ∧
      h.Image (readings z.val.2.2) dir.entries (readings mid) ∧ h.Fits w (readings z.val.2.2) ∧
      Runs pub mac ISA.program mr mid fs fr out ∧
      Runs pub mac (.seq PrivatePlacement.program ISA.program) z.val.2.1 z.val.2.2 (es++fs) fr out ∧
      traceCost (es++fs) ≤ deliveryScanTicks dir.entries dir.teams dir.sites ∧
      (∀ e∈es++fs,e.choices=[] ∧ e.sign=.plus) ∧
      ProfileRouteInputs fields f pub (Pins.extendGuess (noPin G u A.ibase A.hbase A.dense)) out ∧
      LocalRow.BootPins pub f extra hdr out ∧
      (∃ writer : SlottedWriter a dir pp lp B.layout pub mid A.next (Sum.elim sc (cell ∘ original))
        (numbered si) (Sum.elim sw (fun _ => dir.description)), ∀ key,
        writer.placement.key key = key.elim Sum.inr (fun j => Sum.inl (Sum.inl (suppliedPort N cell (live j))))) ∧
      ∃ (count : lab.cells=a.cells) (ep : Endpoints lab (readings out))
        (edges : N.CrossingEdge cell ↪ Fin lab.cableCount) (del : Fin rows.length ≃ Fin lab.deliveryCount)
        (recv : Fin rows.length → Fin a.cells), (∀ i,(recv i).val=rows[i.val].cell) ∧
        RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables lab (readings out) ep)
          (finCongr count.symm) (edges.sumMap del.toEmbedding) := by
  intro a A outputs fresh origin extra B params pub fields mac f h tables sc sw si fitted nextFit cubeFit
    headerFloor control dt dp dl dlink bounds fieldsPos procs entries tail cellRoom wordRoom cells words z receipt img gap
  let prev := pinFields (task.extension raw u.val subt old) (Allocation.stop fresh profile gates outputs b w)
    a.header.d (a.n+1) (a.h*a.b) a.header.blocks profile (declarationCap a.n a.header.d a.header.blocks a.b a.h a.s)
  have geom : extra=Allocation.fields (controlsExtension (directoryFields prev dir) origin a.cables a.cells dir.entries
      (dir.teams*dir.sites)) fresh profile gates outputs b off ell := signedProfileExtension_geometry ..
  have fd : fresh ≤ origin := by dsimp only [origin,Allocation.dest,Allocation.temp]; omega
  have nf : A.next ≤ fresh := Nat.le_add_right ..
  have ht : dir.teams ≤ 2^w := by rw [dt]; exact (fitted B.layout.teams (by simp [PacketOperands.values])).le
  have hp : dir.processors ≤ 2^w := by rw [dp]; exact (fitted B.layout.processors (by simp [PacketOperands.values])).le
  have hl : dir.literal < 2^w := by rw [dl]; exact fitted B.layout.literal (by simp [PacketOperands.values])
  have small : ISA.placementBound dir tables.privatePairs tables.livePairs a.cellStride < 2^w := by
    let v := ISA.placementBound dir tables.privatePairs tables.livePairs a.cellStride
    change 32*(v+1)^4 < 2^w at wordRoom
    nlinarith only [wordRoom,Nat.zero_le (v^4),Nat.zero_le (v^3),Nat.zero_le (v^2)]
  have wide : tables.livePairs<2^w ∧ a.cellStride<2^w := by dsimp only [ISA.placementBound] at small; omega
  have hf : dir.fields ≤ 2^w := by
    have count := bounds.fields
    have two : 2 ≤ 2^w := by
      dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense] at nextFit
      omega
    omega
  obtain ⟨base,host,head,controlAt,_⟩ := receipt.routing_headers G L u ext bank lib ret fuel task dir other old raw subt
    start clock fresh origin profile gates outputs b off ell hdr words fitted nf nextFit cubeFit control z
  have primary : A.frame+92<2^w := by
    dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense] at nextFit
    omega
  have ready := img.privateFit N cell aux siteID edgeID portID F net ids wireFit original (live ∘ finProdFinEquiv.symm)
    A.frame origin dir.description (controls ⟨8,gapIndex⟩).val (readings z.val.2.2) primary (by rw [controlAt]; exact control)
    wide.1 (fun c => (cellRoom c).trans_lt wide.2)
  have receipt' := receipt
  rw [geom] at receipt'
  obtain ⟨es,fs,mr,fr,mid,first,placed,second,joined,paid,ordinary,source,boot⟩ :=
    FrontReceipt.publish_image G L u ext bank lib ret fuel o v gapIndex dir N cell aux siteID edgeID portID F x net ids wireFit
      original (live ∘ finProdFinEquiv.symm) controls (task.routeBank A.frame other) prev start profile gates off ell
      a.cellStride clock hdr len fitted ⟨dt,dp,dl,dlink⟩ bounds (dt ▸ Nat.zero_lt_succ R) fieldsPos procs entries
      (by omega) control cellRoom wordRoom words z receipt' img gap
  rw [←geom] at boot
  let W := receipt.slottedNetwork G L u ext bank lib ret fuel task dir N cell aux siteID edgeID portID F x net
    ids wireFit original live liveWidth other extra start clock fresh origin (controls ⟨8,gapIndex⟩).val hdr words fitted nf
    (nf.trans fd) nextFit cubeFit host headerFloor dt dp dl fieldsPos tail bounds cellRoom z img ready mid placed
  refine ⟨es,fs,mr,fr,mid,first,placed,ready,second,joined,paid,ordinary,source,boot,⟨W,fun key => by cases key <;> rfl⟩,?_⟩
  have labels := slotted_label_placement a dir N cell aux siteID edgeID portID F x net ids wireFit hk widthFit positive
    original live liveWidth pub A.next origin (controls ⟨8,gapIndex⟩).val z.val.2.2 mid W img
    (base ▸ placed) (base ▸ ready) (base ▸ head) fd (by dsimp only [controlsBase,bases] at control; omega)
    ht hp hf hl cells wide.2.le
  rw [←base]
  exact labels

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorMergedHostScore
section
/-! # The post-splice native host product at the routed physical cell inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.Inherited FiniteDiagonal FiniteDiagonal.CellTrace BorderVNP.Cube BorderVNP.Cube.Physical
open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket.Supplement TeamRAM
open scoped Classical BigOperators

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (bank : Ports bits) (z : V.Public R)
  (u : Fin (R+1)) (digits : ℕ) (rows : List Reports.Row)
  (order : Fin rows.length ≃ {c : L.Cell // V.cellOwner R z c = u})
  {Orig : Type} {w : ℕ} (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (owned : ℕ → Batch.Owned Orig)
  (supplied : ℕ → List Bool) (claim : ℕ → Fin (Fintype.card F) → Fin digits → Bool)

noncomputable abbrev X := Reports.inputs l raw owned supplied (fun _ => digits) claim
local notation "site₀" i => rowSite V R z u rows order i
local notation "input₀" i => rowInput V R bank z u rows order i

/-- The true placed typed input and the merged validator coincide, from the
original sparse geometry fields, the delivered boundary order and the
same scalar report stream that the checker and scalar macro share. -/
theorem placed_validator {i : Fin rows.length}
    (geometry : (owned i.val).placed.directory = Placement.packet N L.cell (order i).val
      V.siteID S.edgeID S.portID S.site (Reports.fields (site₀ i).size (Fintype.card F) digits))
    (work : (owned i.val).placed.privateWires=(site₀ i).work)
    (external : (owned i.val).placed.external=supplied i.val++FiniteScalarRounds.stream F (claim i.val))
    (delivered : supplied i.val=List.ofFn (input₀ i)) :
    TypedBatch.cellInput (owned i.val).placed = validator (site₀ i) digits (input₀ i) (claim i.val) := by
  rw [← report_directory N L.cell (order i).val V.siteID S.edgeID S.portID S.site] at geometry
  unfold TypedBatch.cellInput validator
  rw [geometry,work,external,delivered]
  rfl

/-- Each actual native owned-row contribution is the physical merged row
score on its true public endpoints and chronological field-report matrix. -/
theorem hostFactor_rowScore (pub : Arg → Word w) (m : Memory w) (published : readings m=l.published raw)
    (apart : Reports.MetaOutside l (l.before raw l.cells) owned) {n : ℕ}
    (ready : Cells.Prepared (X digits l raw owned supplied claim) pub
      (Batch.written m (fun j => (owned j).cell) (l.before raw l.cells)) n)
    (count : l.before raw l.cells=rows.length)
    (geometry : ∀ i : Fin rows.length, (owned i.val).placed.directory = Placement.packet N L.cell (order i).val
      V.siteID S.edgeID S.portID S.site (Reports.fields (site₀ i).size (Fintype.card F) digits))
    (work : ∀ i : Fin rows.length, (owned i.val).placed.privateWires=(site₀ i).work)
    (delivered : ∀ i : Fin rows.length, supplied i.val=List.ofFn (input₀ i)) :
    (X digits l raw owned supplied claim).hostFactor pub
      (Batch.written m (fun j => (owned j).cell) (l.before raw l.cells)) =
      ∏ i : Fin rows.length, rowScore V R bank z u digits rows order i (claim i.val) := by
  rw [Reports.hostFactor_after_splice _ _ _ _ _ _ _ _ published apart ready]
  have cast : (∏ i : Fin (l.before raw l.cells), ((TypedBatch.cellInput (owned i.val).placed).weight : F) *
      reportScalar digits (claim i.val)) = ∏ i : Fin rows.length, ((TypedBatch.cellInput (owned i.val).placed).weight : F) *
      reportScalar digits (claim i.val) :=
    (finCongr count).prod_comp (fun i => ((TypedBatch.cellInput (owned i.val).placed).weight : F) * reportScalar digits (claim i.val))
  rw [cast]
  apply Finset.prod_congr rfl
  intro i _
  have data := ready.bank i.val (i.isLt.trans_eq count.symm)
  have hv := placed_validator V R bank z u digits rows order owned supplied claim (geometry i) (work i) data (delivered i)
  rw [hv]
  rfl

end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorMergedLogicalRows
section
/-! # Host factors on decoded logical cells for both real argument formats -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket.Supplement
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F] {Orig : Type} {w : ℕ}

/-- The true global owner scan and compact scalar scan on any physical
memory with the current frame and owner-column readback. -/
theorem hostFactor_rows_for (X : Cells.Inputs F) (pub : Arg → Word w) (after : Memory w)
    (frame : CellDispatch.Frame.ofMemory pub after=⟨X.layout.team,X.layout.calls,X.layout.cells⟩)
    (owners : ∀ c < X.layout.cells, (after (X.layout.call c)).val=X.layout.owner X.publicMem c) :
    X.hostFactor pub after = ∏ i : Fin X.count,
      ((X.cells (TypedTaskBuilder.globalCell X.layout X.publicMem i.val)).weight : F) *
        Merged.reportScalar (X.digits i.val) (X.claim i.val) := by
  let l := X.layout
  let raw := X.publicMem
  let f := (⟨l.team,l.calls,l.cells⟩ : CellDispatch.Frame)
  let val := fun j => (X.cells (TypedTaskBuilder.globalCell l raw j)).weight
  have owned : ((f.ownedRows after 0 f.count).map (fun c => (X.cells c).weight)).prod =
      ∏ i : Fin X.count, val i.val := by
    refine (congrArg List.prod (List.map_congr_left ?_)).trans (owned_product l raw after val owners)
    intro c hc
    obtain ⟨pos,test⟩ := List.mem_filter.mp hc
    obtain ⟨j,hj,eq⟩ := List.mem_range'.mp pos
    have cn : c < l.cells := by simpa [eq,f] using hj
    have addr : f.address c=l.call c := by simp [f,CellDispatch.Frame.address,TypedTaskBuilder.Layout.call,Nat.mul_comm,Nat.add_comm]
    have ownedHere := of_decide_eq_true test
    change (after (f.address c)).val=l.team at ownedHere
    rw [addr,owners c cn] at ownedHere
    simp only [val,TypedTaskBuilder.global_at l raw cn ownedHere]
  change X.hostFactor pub after=_
  rw [Cells.Inputs.hostFactor,frame,owned,Int.cast_prod]
  have rng : List.range X.count=List.ofFn (fun i : Fin X.count => i.val) := by
    apply List.ext_getElem <;> simp
  rw [Cells.Inputs.outputs,rng,List.map_ofFn,List.prod_ofFn,← Finset.prod_mul_distrib]
  rfl

/-- The native signed and scalar scans use the same globally numbered logical
cell for every compact owned task. This result applies to the actual sparse
decoder and to dense packets. -/
theorem hostFactor_after_splice_for (X : Cells.Inputs F) (codec : Cells.Codec) (pub : Arg → Word w) (m : Memory w)
    (owned : ℕ → Batch.Owned Orig) (published : readings m=X.layout.published X.publicMem)
    (apart : MetaOutside X.layout X.count owned) {n : ℕ}
    (ready : Cells.Prepared X pub (Batch.written m (fun j => (owned j).cell) X.count) n codec) :
    X.hostFactor pub (Batch.written m (fun j => (owned j).cell) X.count) =
      ∏ i : Fin X.count, ((X.cells (TypedTaskBuilder.globalCell X.layout X.publicMem i.val)).weight : F) *
        Merged.reportScalar (X.digits i.val) (X.claim i.val) := by
  let l := X.layout
  let raw := X.publicMem
  let after := Batch.written m (fun j => (owned j).cell) X.count
  let f := (⟨l.team,l.calls,l.cells⟩ : CellDispatch.Frame)
  have frame : CellDispatch.Frame.ofMemory pub after=f := by
    unfold CellDispatch.Frame.ofMemory
    rw [ready.pointer]
    congr 1
    · exact ready.fields.outer.1
    · exact ready.fields.outer.2.2.1
    · exact ready.fields.outer.2.2.2.1
  have owners (c : ℕ) (hc : c < l.cells) : (after (l.call c)).val=l.owner raw c := by
    have kept := Batch.preserve m (fun j => (owned j).cell) (i:=0) (Nat.zero_le X.count)
      (l.call c) (fun j _ hj => ((apart j hj).2.2 c hc).2)
    change readings after (l.call c)=_
    rw [show readings after (l.call c)=readings m (l.call c) from congrArg Fin.val kept,published]
    exact l.published_owner raw ready.room hc
  exact hostFactor_rows_for X pub after frame owners

end FiniteEvaluator.Reports

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.Inherited FiniteDiagonal FiniteDiagonal.CellTrace BorderVNP.Cube Cube.Physical
open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket.Supplement TeamRAM
open scoped Classical BigOperators

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (bank : Ports bits) (z : V.Public R)
  (u : Fin (R+1)) (digits : ℕ) (rows : List Reports.Row)
  (order : Fin rows.length ≃ {c : L.Cell // V.cellOwner R z c = u})
  (X : Cells.Inputs F) (claim : ∀ _ : Fin rows.length, Fin (Fintype.card F) → Fin digits → Bool)
local notation "site₀" i => rowSite V R z u rows order i
local notation "input₀" i => rowInput V R bank z u rows order i
local notation "cell₀" i => X.cells (TypedTaskBuilder.globalCell X.layout X.publicMem (Fin.val i))

/-- Logical field inputs at their real compact task ordinals. Sparse packet bytes
are decoded before taking the logical supplied bank below. -/
structure RowInputs : Prop where
  /-- Number of true owned cells, published in frame word 90. -/
  count : X.count=rows.length
  /-- Genuine boxes, rebased bindings and field count addresses of each merged cell. -/
  directory : ∀ i : Fin rows.length, (cell₀ i).directory=Placement.packet N L.cell (order i).val
    V.siteID S.edgeID S.portID S.site (Reports.fields (site₀ i).size (Fintype.card F) digits)
  /-- Exact count of internal and staged private bits. -/
  wires : ∀ i : Fin rows.length, (cell₀ i).privateWires=(site₀ i).work
  /-- The physical endpoint values and true chronological report suffix after decoding. -/
  external : ∀ i : Fin rows.length, (cell₀ i).external=List.ofFn (input₀ i)++FiniteScalarRounds.stream F (claim i)
  /-- The scalar scanner uses the fixed number of binary places of these reports. -/
  digitsAt : ∀ i : Fin rows.length, X.digits i.val=digits
  /-- Every physical report digit is the corresponding bit of the indexed matrix. -/
  claimsAt : ∀ (i : Fin rows.length) v j, X.claim i.val v j=claim i v (Fin.cast (digitsAt i) j)

private theorem cast_scalar {a b : ℕ} (h : a=b) (p : Fin (Fintype.card F) → Fin a → Bool)
    (q : Fin (Fintype.card F) → Fin b → Bool) (same : ∀ v j, p v j=q v (Fin.cast h j)) :
    reportScalar a p=reportScalar b q := by
  subst b
  exact congrArg _ (funext fun v => funext fun j => same v j)

private theorem rowProduct (h : RowInputs V R bank z u digits rows order X claim) :
    (∏ i : Fin X.count, ((X.cells (TypedTaskBuilder.globalCell X.layout X.publicMem i.val)).weight : F) *
      reportScalar (X.digits i.val) (X.claim i.val)) =
    ∏ i : Fin rows.length, rowScore V R bank z u digits rows order i (claim i) := by
  let term := fun j => ((X.cells (TypedTaskBuilder.globalCell X.layout X.publicMem j)).weight : F) *
    reportScalar (X.digits j) (X.claim j)
  change (∏ i : Fin X.count, term i.val)=_
  refine ((finCongr h.count).prod_comp (fun i => term i.val)).trans (Finset.prod_congr rfl ?_)
  intro i _
  have dir := h.directory i
  rw [← report_directory N L.cell (order i).val V.siteID S.edgeID S.portID S.site] at dir
  have hv : (cell₀ i)=validator (site₀ i) digits (input₀ i) (claim i) := by
    cases eq : (cell₀ i) with
    | mk d k bs =>
      have work := h.wires i
      have ext := h.external i
      rw [eq] at dir work ext
      unfold validator
      change d=_ at dir
      change k=_ at work
      change bs=_ at ext
      rw [dir,work,ext]
      rfl
  change ((cell₀ i).weight : F)*reportScalar (X.digits i.val) (X.claim i.val)=_
  rw [hv,cast_scalar (h.digitsAt i) _ (claim i) (h.claimsAt i)]
  rfl

/-- Host field weight on an arbitrary genuine runtime memory, including
the rewritten external task pointers produced by the sparse prepass. -/
theorem hostFactor_rowScore_memory (h : RowInputs V R bank z u digits rows order X claim)
    {w : ℕ} (pub : Arg → Word w) (after : Memory w)
    (frame : CellDispatch.Frame.ofMemory pub after=⟨X.layout.team,X.layout.calls,X.layout.cells⟩)
    (owners : ∀ c < X.layout.cells, (after (X.layout.call c)).val=X.layout.owner X.publicMem c) :
    X.hostFactor pub after=∏ i : Fin rows.length, rowScore V R bank z u digits rows order i (claim i) := by
  rw [Reports.hostFactor_rows_for X pub after frame owners]
  exact rowProduct V R bank z u digits rows order X claim h

/-- Full owned host weight on the real post-splice memory for either decoder,
using decoded endpoint and field-matrix data at their true physical rows. -/
theorem hostFactor_rowScore_for (h : RowInputs V R bank z u digits rows order X claim) (codec : Cells.Codec)
    {w n : ℕ} {Orig : Type} (pub : Arg → Word w) (m : Memory w) (owned : ℕ → Batch.Owned Orig)
    (published : readings m=X.layout.published X.publicMem) (apart : Reports.MetaOutside X.layout X.count owned)
    (ready : Cells.Prepared X pub (Batch.written m (fun j => (owned j).cell) X.count) n codec) :
    X.hostFactor pub (Batch.written m (fun j => (owned j).cell) X.count) =
      ∏ i : Fin rows.length, rowScore V R bank z u digits rows order i (claim i) := by
  rw [Reports.hostFactor_after_splice_for X codec pub m owned published apart ready]
  exact rowProduct V R bank z u digits rows order X claim h

end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorOwnedSources
section
/-! # Source words for the returned owned-cell evaluator

The opening uses the actual task, report, and supplemental regions. The
native row sources below identify the cell packet, the supplied end bits,
and the scalar stream that is shared by the validator and scalar routines.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open Crossing Packing Packing.Inherited FiniteDiagonal BorderVNP.Cube Cube.Physical
open VPVNP.BurstRAM RoutingISA CellPacket.Supplement
open scoped Classical BigOperators

variable {w n b h K s : ℕ} {F : Type*} [Field F] [Fintype F]

/-- The authenticated opening, report, and task tables of one physical team. -/
structure Opening (pub : Arg → Word w) (mem : Memory w) (Y : CubePacket.Inputs n b h K s F) where
  /-- The physical pin tests, cell copies and bundle-control writer. -/
  stage : OpenSuffix.Inputs
  /-- Addresses of the received packet, cell and selector banks. -/
  arena : CubeArena.Layout
  /-- The task allocation following the fragment and fixed-field storage. -/
  reserved : DiagonalTallyAllocation.BeforeTasks
  /-- Exclusive end of the constant field table. -/
  deckEnd : ℕ
  /-- Pointers to the report rows and subtotal counters. -/
  report : Reports.Layout
  /-- Owned report rows in native visit order. -/
  rows : List Reports.Row
  /-- Shared call table and local task source pointers. -/
  tasks : TypedTaskBuilder.Layout
  /-- The supplemental row metadata for each owned ordinal. -/
  supp : ℕ → Batch.Cell
  /-- Number of supplemental cells physically visited. -/
  count : ℕ
  /-- Base of the four-word supplemental controls. -/
  controls : ℕ
  ready : OpenSuffix.Ready stage (pub 0).val (readings mem) w
  openPlace : OpenSuffix.Placement stage arena reserved (pub 0).val (readings mem)
  writePlace : TaskReadback.Placement pub Y report rows tasks supp count arena.header.packetBase arena.cellBank arena.stop deckEnd
  gap : deckEnd ≤ reserved.start
  source : ∀ out : Memory w, readings out=stage.image (pub 0).val (readings mem) →
    TaskReadback.Setup pub out report rows tasks supp count controls
  scalarCount : report.scalars=Fintype.card F

private theorem written_congr (middle : Memory w) (a b : ℕ → Batch.Cell) {count : ℕ}
    (same : ∀ i < count, a i=b i) : Batch.written middle a count=Batch.written middle b count := by
  induction count with
  | zero => rfl
  | succ i ih => rw [Batch.written,Batch.written,same i i.lt_succ_self,ih (fun j hj => same j (hj.trans i.lt_succ_self))]

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (bank : Ports bits) (z : V.Public R) (u : Fin (R+1))
  {pub : Arg → Word w} {mem : Memory w} {Y : CubePacket.Inputs n b h K s F} (A : Opening pub mem Y)
  (order : Fin A.rows.length ≃ {c : L.Cell // V.cellOwner R z c=u})
  {Orig : Type} (codec : Cells.Codec) (raw : ℕ → ℕ) (c : TaskReadback.Matrices F A.report.digits A.rows)
  (X : Cells.Inputs F) (owned : ℕ → Batch.Owned Orig)

/-- The genuine geometry and delivered logical bits at the image before the
supplemental splice. The field scanner's physical reports are read from the
same real task bank. -/
structure PacketSources (out : Memory w) (length : ℕ) : Prop where
  prepared : Cells.Prepared X pub out length codec
  cube : CubePacket.Sources Y X.layout
  /-- Owned report rows in native visit order. -/
  rows : Merged.RowInputs V R bank z u A.report.digits A.rows order X c
  layout : X.layout=A.tasks
  publicMem : X.publicMem=raw
  /-- Number of supplemental cells physically visited. -/
  count : A.count=X.count
  same : ∀ i < A.count, A.supp i=(owned i).cell
  apart : Reports.MetaOutside X.layout X.count owned

/-- Numerical field weight of these physically delivered rows, from their
actual decoded directories, their endpoint bits, and their scalar stream. -/
theorem PacketSources.host_rows {out middle : Memory w} {length : ℕ}
    (H : PacketSources V R bank z u A order codec raw c X owned out length)
    (published : readings middle=A.tasks.published raw) (splice : out=Batch.written middle A.supp A.count) :
    X.hostFactor pub out=∏ i, Merged.rowScore V R bank z u A.report.digits A.rows order i (c i) := by
  have post := splice.trans (written_congr middle _ _ H.same)
  rw [H.count] at post
  refine (congrArg (X.hostFactor pub) post).trans ?_
  exact Merged.hostFactor_rowScore_for V R bank z u A.report.digits A.rows order X c H.rows codec pub middle owned
    (by rw [H.layout,H.publicMem]; exact published) H.apart (post ▸ H.prepared)

end FiniteEvaluator.OwnedContinuation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorOwnedPublic
section
/-! # The actual field value returned by one owned public assignment

On a passing endpoint pin check, each returned physical report history
recovers its preceding typed RAM. Its logical packet data determine the
corresponding field summand. Summing over all matrices gives the checked
public team value, including reports and cube entries with value zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open Crossing Packing Packing.Inherited FiniteDiagonal BorderVNP.Cube Cube.Physical
open VPVNP.BurstRAM RoutingISA CellPacket.Supplement
open scoped BigOperators Classical

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (routed : V.Raw R) (bank : Ports bits) (z : V.Public R) (u : Fin (R+1))
  (header profile cells cables maxRows stride : ℕ)
  (entry : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F) (params : SignedTaskArena.Parameters)
  (codec : Cells.Codec) (pub : Arg → Word w) (regs : Bank w) (mem : Memory w)
  (length ticks burst clock : ℕ)

local notation "Y" => V.signedInputs R routed u header profile cells cables maxRows stride entry params
local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock length
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel

/-- Actual source rows, native readback and measured private and team clocks
at the returned signed allocator. The packet hypotheses are on the concrete
middle memory and the physical report tape consumed at this endpoint. -/
structure Physical where
  /-- The authenticated opening and task tables before the report choices. -/
  opening : Opening pub mem Y
  /-- Physical ordinal of each host cell assigned to this team. -/
  order : Fin opening.rows.length ≃ {c : L.Cell // V.cellOwner R z c=u}
  /-- Type of the source site identifiers in the placed packets. -/
  Orig : Type
  localSites : ∀ v, (S.site v).Local
  schemas : ∀ v, (S.site v).Schema
  relative : ∀ v, (S.site v).RelativeBoxes
  fieldCodes : S.values=FieldPowers.entry (Fintype.equivFin F).symm
  locality : ∀ i, (Merged.rowSite V R z u opening.rows order i).Local
  range : ∀ i, let site := Merged.rowSite V R z u opening.rows order i
    ∀ (g : Fin site.work → Bool) obs, site.observe (Inherited.bits g (Merged.rowInput V R bank z u opening.rows order i))=some obs →
      ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F
  fit : ∀ i, let site := Merged.rowSite V R z u opening.rows order i
    ∀ (g : Fin site.work → Bool) obs, site.observe (Inherited.bits g (Merged.rowInput V R bank z u opening.rows order i))=some obs →
      (obs.filterMap Prod.snd).length < 2^opening.report.digits
  openingTime : opening.stage.cost (pub 0).val (readings mem) ≤ ticks
  wide : 2*Fintype.card F<w
  privateRoom : 2*Fintype.card F<fuel
  oneWord : 1 ≤ TeamScales.width length (1/2)
  wordCap : TeamScales.width length (1/2) ≤ burst
  choiceCap : length^25 ≤ clock
  sources : ∀ opened : Evaluator.Returns OpenSuffix.code pub mac regs mem,
    readings opened.val.2.2=opening.stage.image (pub 0).val (readings mem) →
    ∀ (c : TaskReadback.Matrices F opening.report.digits opening.rows)
      (out : Evaluator.Returns prepareTasks pub mac opened.val.2.1 opened.val.2.2),
    let observed := Reports.rebit opening.rows (out.val.1.flatMap TeamRAM.Event.choices)
    let raw := Reports.image opening.report observed (readings opened.val.2.2)
    (∀ i : Fin opening.rows.length, (observed[i.val]'(by simp [observed])).bits=FiniteScalarRounds.stream F (c i)) →
    ∀ middle : Memory w, readings middle=opening.tasks.published raw → out.val.2.2=Batch.written middle opening.supp opening.count →
    ∃ (X : Cells.Inputs F) (owned : ℕ → Batch.Owned Orig),
      PacketSources V R bank z u opening order codec raw c X owned out.val.2.2 length ∧
      traceCost opened.val.1+traceCost out.val.1+X.validatorCost pub out.val.2.2+X.scalarCost+(Y).cost ≤ ticks

variable {V R routed bank z u header profile cells cables maxRows stride entry params codec pub regs mem length ticks burst clock}

/-- Exact bounded field contribution of this passing team. The proof uses
only the native return history, the actual report sources and measured clocks. -/
theorem Physical.passing_public
    (H : Physical V R routed bank z u header profile cells cables maxRows stride entry params codec pub regs mem length ticks burst clock)
    (fixed : ∀ p, L.table p=entry) (decoded : V.readPublic R z=routed.1) (original : CubePacket.Prepared Y pub mem)
    (pad : (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem)) :
    boundedWeight pub lib ret fuel code regs mem ticks burst clock=V.ownedPublicValue R entry bank z u := by
  let A := H.opening
  obtain ⟨opened,E,image,bits,calcValue⟩ := passing_factors_for pub length regs mem A.stage A.ready A.arena A.reserved A.deckEnd Y
    original A.report A.rows A.tasks A.supp A.count A.controls A.openPlace A.writePlace A.gap A.source A.scalarCount codec
    ticks burst clock pad H.openingTime H.wide H.privateRoom H.oneWord H.wordCap H.choiceCap
  have held := original.transfer Y (OpenSuffix.placed_words A.stage A.arena A.reserved A.deckEnd Y A.ready A.openPlace opened.property
    A.writePlace.ordered.1 A.writePlace.ordered.2.2.2 A.gap A.writePlace.operands)
  let raw (c) := Reports.image A.report (Reports.rebit A.rows ((E c).val.1.flatMap TeamRAM.Event.choices)) (readings opened.val.2.2)
  have middle (c) := TaskReadback.return_image pub mac Y A.report A.rows A.tasks A.supp A.count A.controls
    opened.val.2.1 opened.val.2.2 (A.source _ image) A.writePlace held (E c)
  choose mid published splice using middle
  have receipt (c) := H.sources opened image c (E c) (bits c) (mid c) (published c) (splice c)
  choose X owned hX time using receipt
  have native := calcValue X fun c => ⟨(hX c).prepared,(hX c).cube,time c⟩
  have scores (c) := (hX c).host_rows V R bank z u A H.order codec (raw c) c (X c) (owned c) (published c) (splice c)
  have host := Merged.owned_validators V R bank z u A.report.digits A.rows H.order H.localSites H.schemas H.relative H.fieldCodes
    H.locality H.range H.fit
  refine native.trans ?_
  rw [V.ownedPublicValue_signed R routed u header profile cells cables maxRows stride entry params fixed bank z decoded]
  apply congrArg (· * ∏ i,(Y).scalar i)
  exact (Finset.sum_congr rfl fun c _ => scores c).trans (by simpa only [← decoded] using host)

end FiniteEvaluator.OwnedContinuation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPreparedTeam
section
/-! # Checked public values after an actual physical task preparation

The supplied preparation can include stable fragment bucketing and sparse
exterior emission. The numerical proof uses the frame, call owners, logical
cell inputs and field reports of the RAM actually returned by that program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open Crossing Packing Packing.Inherited FiniteDiagonal BorderVNP.Cube Cube.Physical
open VPVNP.BurstRAM RoutingISA TeamContraction
open scoped BigOperators Classical

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (routed : V.Raw R) (bank : Ports bits) (z : V.Public R) (u : Fin (R+1))
  (header profile cells cables maxRows stride : ℕ)
  (entry : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F) (params : SignedTaskArena.Parameters)
  (codec : Cells.Codec) (prep : Code) (pub : Arg → Word w) (regs : Bank w) (mem : Memory w)
  (length ticks burst clock : ℕ)

local notation "Y" => V.signedInputs R routed u header profile cells cables maxRows stride entry params
local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock length
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel

/-- Physical report chronology and the decoded operands at a team's actual
returned preparation, including its separate private, burst and outer clocks. -/
structure PreparedTeam where
  /-- The physical pin tests, cell copies and bundle-control writer. -/
  stage : OpenSuffix.Inputs
  ready : OpenSuffix.Ready stage (pub 0).val (readings mem) w
  /-- Owned report rows in native visit order. -/
  rows : List Reports.Row
  /-- Number of binary digits in each reported field-element count. -/
  digits : ℕ
  /-- Physical ordinal of each host cell assigned to this team. -/
  order : Fin rows.length ≃ {c : L.Cell // V.cellOwner R z c=u}
  localSites : ∀ v, (S.site v).Local
  schemas : ∀ v, (S.site v).Schema
  relative : ∀ v, (S.site v).RelativeBoxes
  fieldCodes : S.values=FieldPowers.entry (Fintype.equivFin F).symm
  locality : ∀ i, (Merged.rowSite V R z u rows order i).Local
  range : ∀ i, let site := Merged.rowSite V R z u rows order i
    ∀ (g : Fin site.work → Bool) obs, site.observe (Inherited.bits g (Merged.rowInput V R bank z u rows order i))=some obs →
      ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F
  fit : ∀ i, let site := Merged.rowSite V R z u rows order i
    ∀ (g : Fin site.work → Bool) obs, site.observe (Inherited.bits g (Merged.rowInput V R bank z u rows order i))=some obs →
      (obs.filterMap Prod.snd).length < 2^digits
  openingTime : stage.cost (pub 0).val (readings mem) ≤ ticks
  native : prep.nativeOnly=true
  wide : 2*Fintype.card F<w
  privateRoom : 2*Fintype.card F<fuel
  oneWord : 1 ≤ TeamScales.width length (1/2)
  wordCap : TeamScales.width length (1/2) ≤ burst
  choiceCap : length^25 ≤ clock
  reports : ∀ opened : Evaluator.Returns OpenSuffix.code pub mac regs mem,
    readings opened.val.2.2=stage.image (pub 0).val (readings mem) → CubePacket.Prepared Y pub mem →
    ∃ E : TaskReadback.Matrices F digits rows ≃ Evaluator.Returns prep pub mac opened.val.2.1 opened.val.2.2,
    ∀ c, let out := E c
      (∀ i : Fin rows.length, ((Reports.rebit rows (out.val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits =
        FiniteScalarRounds.stream F (c i)) ∧
      ∃ (X : Cells.Inputs F) (fields : ℕ → SparseExterior.Field), Cells.Prepared X pub out.val.2.2 length (codec.withFields fields) ∧ CubePacket.Prepared Y pub out.val.2.2 ∧
        CubePacket.Sources Y X.layout ∧ Merged.RowInputs V R bank z u digits rows order X c ∧
        CellDispatch.Frame.ofMemory pub out.val.2.2=⟨X.layout.team,X.layout.calls,X.layout.cells⟩ ∧
        (∀ i < X.layout.cells, (out.val.2.2 (X.layout.call i)).val=X.layout.owner X.publicMem i) ∧
        traceCost opened.val.1+traceCost out.val.1+X.validatorCost pub out.val.2.2+X.scalarCost+(Y).cost ≤ ticks

variable {V R routed bank z u header profile cells cables maxRows stride entry params codec prep pub regs mem length ticks burst clock}

/-- The field contribution of the actual preparation and both native private
routines at a passing routed team equals its checked public factor. -/
theorem PreparedTeam.passing_public
    (H : PreparedTeam V R routed bank z u header profile cells cables maxRows stride entry params codec prep pub regs mem length ticks burst clock)
    (fixed : ∀ p, L.table p=entry) (decoded : V.readPublic R z=routed.1) (original : CubePacket.Prepared Y pub mem)
    (pad : (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem)) :
    boundedWeight pub lib ret fuel (codeFor prep) regs mem ticks burst clock=V.ownedPublicValue R entry bank z u := by
  obtain ⟨opened,image,_,after⟩ := passing_stage (F:=F) pub length regs mem codec prep H.stage H.ready ticks burst clock pad H.openingTime
  obtain ⟨E,receipt⟩ := H.reports opened image original
  choose X fields prepared held loc rowInputs frame owner costs using fun c => (receipt c).2
  let Bnd := Evaluator.BoundedReturns prep pub mac opened.val.2.1 opened.val.2.2 (ticks-traceCost opened.val.1) burst clock
  let := Fintype.ofFinite Bnd
  have clockOne : 1 ≤ clock := by
    have nonzero : length≠0 := by
      intro h
      have one := H.oneWord
      rw [h] at one
      norm_num [TeamScales.width,Real.zero_rpow] at one
    exact (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero nonzero)).trans H.choiceCap
  have within c : Within (ticks-traceCost opened.val.1) burst clock (E c).val.1 :=
    ((E c).property.nativeOnly_limits H.native).mono (by have := costs c; omega) (Nat.zero_le _) clockOne
  let real : TaskReadback.Matrices F H.digits H.rows ≃ Bnd := E.trans
    ⟨fun out => ⟨out,by simpa only [Equiv.apply_symm_apply] using within (E.symm out)⟩,
      Subtype.val,fun _ => rfl,fun _ => rfl⟩
  have scored (c) := Merged.hostFactor_rowScore_memory V R bank z u H.digits H.rows H.order (X c) c (rowInputs c)
    pub (E c).val.2.2 (frame c) (owner c)
  have native c : weight pub lib ret fuel prep opened.val.2.1 (E c).val.1 *
      boundedWeight pub lib ret fuel privateReturns (E c).val.2.1 (E c).val.2.2
        (ticks-traceCost opened.val.1-traceCost (E c).val.1) burst clock =
        (∏ i, Merged.rowScore V R bank z u H.digits H.rows H.order i (c i)) * ∏ i,(Y).scalar i := by
    rw [weight_native pub lib ret fuel (E c).property H.native,one_mul,← scored c]
    refine (codec.bounded_withFields (F:=F) (fields c) pub fuel privateReturns (E c).val.2.1 (E c).val.2.2
      (ticks-traceCost opened.val.1-traceCost (E c).val.1) burst clock).symm.trans ?_
    exact CellsCube.bounded_prepared_for (X c) Y pub (codec.withFields (fields c)) (E c).val.2.1 (E c).val.2.2 length _ _ _ (prepared c)
      (CubePacket.Prepared.post (X c) (prepared c) Y (held c) (loc c)) H.wide H.privateRoom H.oneWord
      (by have := costs c; omega) H.wordCap H.choiceCap
  have host := Merged.owned_validators V R bank z u H.digits H.rows H.order H.localSites H.schemas H.relative H.fieldCodes
    H.locality H.range H.fit
  let hostValue (q : Cube.Physical.NativeAssignments.Routed (b:=L.bitWidth) (s:=L.supply) (V.owners R)) :=
    ∏ c : {c : L.Cell // V.cellOwner R z c=u}, ∑ g, S.rawCell L V.siteID (V.owners R) bank q c.val g
  have counted : (∑ c : TaskReadback.Matrices F H.digits H.rows,
    ∏ i, Merged.rowScore V R bank z u H.digits H.rows H.order i (c i))=hostValue routed.1 :=
    host.trans (congrArg hostValue decoded)
  refine Eq.trans ?_ (V.ownedPublicValue_signed R routed u header profile cells cables maxRows stride entry params fixed bank z decoded).symm
  refine Eq.trans ?_ (congrArg (· * ∏ i,(Y).scalar i) counted)
  rw [after,boundedWeight_seq,← real.sum_comp,Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => native c

end FiniteEvaluator.OwnedContinuation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorMergedSparseScore
section
/-! # Logical merged cell scores on the real compressed argument memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.Inherited FiniteDiagonal FiniteDiagonal.CellTrace BorderVNP.Cube Cube.Physical
open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket.Supplement
open scoped Classical BigOperators

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (bank : Ports bits) (z : V.Public R)
  (u : Fin (R+1)) (digits : ℕ) (rows : List Reports.Row)
  (order : Fin rows.length ≃ {c : L.Cell // V.cellOwner R z c=u})
  {Orig : Type} (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (src : ℕ → Batch.Owned Orig)
  (sl : SparseExterior.Layout) (os : ℕ → SparseExterior.Owned) (fields : ℕ → SparseExterior.Field)
  (claim : ℕ → Fin (Fintype.card F) → Fin digits → Bool)
local notation "site₀" i => rowSite V R z u rows order i
local notation "input₀" i => rowInput V R bank z u rows order i
local notation3 "X₀" => Reports.sparseInputs l raw (fun i => (os i).supplemental sl (src i)) fields (fun _ => digits) claim
local notation "global" i => TypedTaskBuilder.globalCell l raw (Fin.val i)

/-- The sparse argument writer changes the two external operand fields only.
The original geometry and private extent remain the validator's, while the
new compressed field gives the logical delivered endpoints and raw suffix. -/
theorem sparse_rowInputs (count : l.before raw l.cells=rows.length)
    (geometry : ∀ i : Fin rows.length, (src i.val).placed.directory=Placement.packet N L.cell (order i).val
      V.siteID S.edgeID S.portID S.site (Reports.fields (site₀ i).size (Fintype.card F) digits))
    (work : ∀ i : Fin rows.length, (src i.val).placed.privateWires=(site₀ i).work)
    (delivered : ∀ i : Fin rows.length, let e := fields (global i)
      SparseExterior.expand e.width [] 0 e.spans=List.ofFn (input₀ i))
    (tail : ∀ i : Fin rows.length, (fields (global i)).tail=FiniteScalarRounds.stream F (claim i.val)) :
    RowInputs V R bank z u digits rows order X₀ (fun i => claim i.val) := by
  have rank (i : Fin rows.length) : l.before raw (global i)=i.val :=
    (TypedTaskBuilder.global_spec l raw (i.isLt.trans_eq count.symm)).2.2
  refine ⟨count,?_,?_,?_,fun _ => rfl,fun _ _ _ => rfl⟩
  · intro i
    change (src (l.before raw (global i))).placed.directory=_
    rw [rank]
    exact geometry i
  · intro i
    change (src (l.before raw (global i))).placed.privateWires=_
    rw [rank]
    exact work i
  · intro i
    let e := fields (global i)
    change SparseExterior.expand e.width e.tail 0 e.spans=_
    rw [SparseExterior.expand_append_tail,delivered i,tail i]

/-- The native signed and scalar host factors on the actual rewritten sparse
memory. The stored owner bytes survive both the descriptor splice and the
subsequent compression pass. -/
theorem sparse_hostFactor {w n : ℕ} (pub : Arg → Word w) (m mt : Memory w)
    (published : readings m=l.published raw) (splice : Reports.MetaOutside l (l.before raw l.cells) src)
    (post : readings mt=SparseExterior.written sl os
      (readings (Batch.written m (fun j => (src j).cell) (l.before raw l.cells))) sl.count)
    (safe : Reports.SparseMetaOutside l sl os)
    (ready : Cells.Prepared X₀ pub mt n (.sparse fields))
    (facts : RowInputs V R bank z u digits rows order X₀ (fun i => claim i.val)) :
    (X₀).hostFactor pub mt=∏ i : Fin rows.length, rowScore V R bank z u digits rows order i (claim i.val) := by
  apply hostFactor_rowScore_memory V R bank z u digits rows order X₀ (fun i => claim i.val) facts pub mt
  · unfold CellDispatch.Frame.ofMemory
    rw [ready.pointer]
    congr 1
    · exact ready.fields.outer.1
    · exact ready.fields.outer.2.2.1
    · exact ready.fields.outer.2.2.2.1
  · intro c hc
    let patched := Batch.written m (fun j => (src j).cell) (l.before raw l.cells)
    let a := l.call c
    have preserved := SparseExterior.written_preserve sl os (readings patched) (i:=0) (Nat.zero_le sl.count)
      a (fun j _ hj => ((safe j hj).2.2 c hc).2)
    have spliceKept := Batch.preserve m (fun j => (src j).cell) (i:=0) (Nat.zero_le (l.before raw l.cells))
      a (fun j _ hj => ((splice j hj).2.2 c hc).2)
    change readings mt a=l.owner raw c
    exact (congrFun post a).trans (preserved.trans ((congrArg Fin.val spliceKept).trans
      ((congrFun published a).trans (l.published_owner raw ready.room hc))))

end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0065
section


-- SOURCE OAI.Computability.BorderVNP.FiniteBottomPaidDictionary
section
/-! # One field dictionary for original and paid factors in a physical history

Fine rows and paid factors use their true field-element codes. Equal
scalars share one tally position. The one dictionary used by the finite
field processor realizes the initial programs and all later paid births.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing Shortening Inherited BottomGridBank
open scoped Classical

variable (F : Type*) [Field F] [Fintype F] {E : Type*}

/-- The real finite tally slot for a paid identity entry. Equal field values
use the same position throughout the history. -/
noncomputable def scalarPaidCode (paid : E → F) (t : E) : ℕ := (Fintype.equivFin F (paid t)).val

/-- The finite scanner's dictionary returns the true paid value. -/
theorem scalarPaidCode_value (paid : E → F) (t : E) : scalarValue F (scalarPaidCode F paid t) = paid t :=
  scalarValue_code (paid t)

omit [Field F] in
/-- Every paid table row lies inside the actual field processor's report vector. -/
theorem scalarPaidCode_lt (paid : E → F) (t : E) : scalarPaidCode F paid t < Fintype.card F :=
  (Fintype.equivFin F (paid t)).isLt

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa)
variable (T : N.Tables F) (copies capFine : ℕ) (fit : ∀ v, GridBoxes.stride N cell v ≤ capFine)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "birth" => finiteBorn N cell position pack width owner lane aligned siteID edgeID portID channelID groupID

/-- The genuine bottom pack at the input of a normalized history. -/
noncomputable abbrev bottomPack : Pack D A (fun a => copies*width a) F :=
  ⟨BottomRepeat.wide G copies,repeatedTable N cell position pack width owner lane aligned T copies⟩

/-- The private lineages begin at the actual sparse field directories and
carry their concrete incidence sizes. -/
noncomputable def bottomPrograms : Site.Programs (BottomRepeat.wide G copies) :=
  fun v => Site.Lineage.start (birth v T copies capFine (fit v)) rfl

/-- Every bottom lineage satisfies the joint field invariant used by the
stage installation theorem, with all original and paid codes realized. -/
theorem bottomPrograms_models :
    Site.Programs.FieldModels (bottomPack F N cell position pack width owner lane aligned T copies)
      channelID groupID (bottomPrograms F N cell position pack width owner lane aligned siteID edgeID portID
        channelID groupID T copies capFine fit) (scalarValue F) := fun v =>
  ⟨finiteBorn_local N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
      v T copies capFine (fit v),
    finiteBorn_models N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
      v T copies capFine (fit v)⟩

end Packing.FiniteBottom

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSignedLookupWriter
section
/-! # Signed field lookup operands at the actual routing writer

The chosen joint reference spells the signed task arena's five field lookup
words and four fixed table pointers. The verified nine-stage public prefix
retains these low frame cells. The data compiler then writes the descriptor
rows and publishes their count, giving the pointer words on the actual input
of the shared writer and at the returned transmission.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally PackedHistoryCircuit
open LocalRow TeamContraction DiagonalTallyPacketEmit Transmission

variable {w width : ℕ} (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
variable (D : Packing.Directory.Layout) (origin edges cells raw team subtotal fresh profile gates outputs bits off ell : ℕ)
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {f : BroadcastFrame} {copy : List Bool}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}
local notation "ext" => signedProfileExtension task old D origin edges cells raw team subtotal fresh profile gates outputs bits off ell
local notation "boot" => ExtendedFrame.installed m (Fin.val (pub 0)) (task.extension raw team subtotal old)
local notation "idBase" => CubeConstants.idBase task.cube.stop task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s

theorem joint_operand (pins : BootPins pub f ext copy m)
    (j : ℕ) (field : j ∈ [45,71,80,83,84,47,79,81,82]) :
    readings m ((pub 0).val+j) = readings boot ((pub 0).val+j) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at field
  have fit : j-31 < 81 := by omega
  let i : Fin 81 := ⟨j-31,fit⟩
  have place : (pub 0).val+31+i.val=(pub 0).val+j := by dsimp [i]; omega
  have actual := (pins.extension i).trans (signedProfileExtension_lookupWord task old D origin edges cells raw team subtotal
    fresh profile gates outputs bits off ell i (by dsimp only [i]; simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
  exact congrArg Fin.val (place ▸ actual.trans (ExtendedFrame.installed_at m (pub 0).val _ i).symm)

variable (H : WriterHistory task.cube.n width pub mac r m es t mt)

/-- The primary frame words at the true shared writer entry equal those in the
original signed packet. The prefix certificate is checked on this history's
actual prefix, followed by its real data descriptor writer. -/
theorem WriterHistory.signed_lookup_fields (template : Frame) (visits : ℕ)
    (pins : BootPins pub f ext copy m) (room : task.after.packed ≤ 2^w)
    (primary : (pub 0).val+112 ≤ task.cube.header.header)
    (controls R : ℕ) (axis : Fin (task.cube.n+1)) (input : ℕ → ℕ) (P : (ℕ → ℕ) → Prop)
    {ticks : ℕ} {ok : Prop} (cert : TestRun pub mac (.block (beforeWriters task.cube.n width)) r m ticks ok
      (fun z => NativeEntry task.cube (pub 0).val controls axis R input (readings m) z.mem ∧ P z.mem))
    (ready : DataReady pub H.dataInput)
    (records : (DataWriter.layout (readings pub) (readings H.dataInput)).output=task.cube.records) :
    LookupPointers (task.lookupFrame visits) task.after.ids (pub 0).val (readings H.sharedInput) ∧
      CubeConstants.Fields (CubeConstants.inArena template task.cube.stop task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s)
        (pub 0).val idBase (readings H.sharedInput) := by
  have native := (cert.sound H.prefixRun).2.1
  have before (j : ℕ) (field : j ∈ [45,71,80,83,84,47,79,81,82]) :
      readings H.sharedInput ((pub 0).val+j)=readings boot ((pub 0).val+j) := by
    have bounds : j<112 ∧ j≠13 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at field
      omega
    have low := (Nat.add_lt_add_left bounds.1 (pub 0).val).trans_le primary
    have keep : H.sharedInput ((pub 0).val+j)=H.dataInput ((pub 0).val+j) := by
      rw [H.dataImage ready,DataWriter.publish,Function.update_of_ne (Nat.add_left_cancel.mt bounds.2),
        Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl (records ▸ low.trans_le (secondary_le_records task.cube)))]
    exact (congrArg Fin.val keep).trans ((native.low _ low).trans
      (joint_operand task old D origin edges cells raw team subtotal fresh profile gates outputs bits off ell pins j field))
  have lookup := task.lookupPointers_at_boot visits (pub 0).val raw team subtotal m old room
  obtain ⟨zero,one,rec,ids⟩ := task.constantFields_at_boot template (pub 0).val raw team subtotal m old room
  refine ⟨lookup.transfer (fun j hj => before j ?_), (before 81 (by decide)).trans zero,(before 82 (by decide)).trans one,
    (before 79 (by decide)).trans rec,(before 47 (by decide)).trans ids⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj ⊢
  tauto

end RoutingISA.Evaluator

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext wire D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ}

/-- The shared writer and returned transmission retain the actual four signed
table pointers in the memory where the native installer starts. -/
theorem SharedWriters.returned_constant_fields (writer : SharedWriters f g src) (a : CubeArena.Layout)
    (frame count : ℕ) (tab : f.table = a.table frame count) (primary : frame+112 ≤ a.header.header)
    (fr : g.frame = frame) (template : Frame) (idBase : ℕ) (u : Fin (R+1))
    (fields : CubeConstants.Fields template frame idBase (src u)) :
    CubeConstants.Fields template frame idBase (readings (H u).history.val.2.2) := by
  have keep (j : ℕ) (lo : j<112) (diff : j≠13) := writer.returned_static a frame count tab u (frame+j)
    (((Nat.add_lt_add_left lo frame).trans_le primary).trans_le (Evaluator.secondary_le_records a))
    (by rw [fr]; exact Nat.add_left_cancel.mt diff)
  exact ⟨(keep 81 (by decide) (by decide)).trans fields.1,(keep 82 (by decide) (by decide)).trans fields.2.1,
    (keep 79 (by decide) (by decide)).trans fields.2.2.1,(keep 47 (by decide) (by decide)).trans fields.2.2.2⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSignedCubeDictionary
section
/-! # Complete signed field cube histories from the actual returned transmission

Fix the exterior transmission and its decoded common rows. The signed
initializer and native team traversal run from the actual routing endpoint.
Their full return tuples are in bijection with the remaining private choices.
The task and lookup addresses include the genuine sparse fragment allocation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRows FiniteEvaluator RoutingISA RoutingISA.Transmission TeamContraction Routing
open VPVNP VPVNP.BurstRAM Diagonal.Layout DiagonalTallyPacketEmit
open scoped BigOperators Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (params : SignedTaskArena.Parameters)
local notation "ar" => planArena L R header profile cells cables maxRows stride
local notation "sa" => signedPlanArena L R header profile cells cables maxRows stride table params
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "group" => V.owners R (Sigma.fst (Prod.fst raw))
local notation "number" => Fin.val ∘ group
local notation "decl" => Assignment.Routed.trueDeclaration L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis group
local notation "fresh" => CubeArena.Layout.stop ar
local notation "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "packet" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header ar)
local notation "single" => CubeArena.Layout.singleBank ar

variable {r t d link inner n : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin sendStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {delivery : ReturnedDelivery G pin ext wire dir pp lp owner origin sendStride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
local notation "pub" => fun u : Fin (R+1) => TeamHistory.pub (H u)
local notation "mac" => fun u : Fin (R+1) => TeamHistory.macros (H u)
local notation "regs" => fun u : Fin (R+1) => Prod.fst (Prod.snd (Subtype.val (TeamHistory.history (H u))))
local notation "original" => fun u : Fin (R+1) => Prod.snd (Prod.snd (Subtype.val (TeamHistory.history (H u))))

set_option maxHeartbeats 1600000 in
/-- All physical installer and owned-group paths on the observed exterior
and true signed allocation are represented exactly once. Their final lookup
operands and entire field product correspond to their recovered raw term. -/
theorem signed_route_dictionary
    (writer : SharedWriters delivery g src)
    (symbols : SymbolFrame g (src anchor) L.blocks L.alternatives L.copies decl group)
    (emits : sharedWords decl (Assignment.Routed.physicalShared (V.owners R) raw.1) = delivery.receivedRows g group)
    (count : ℕ) (offsets control : Fin (R+1) → ℕ)
    (banks : g.banks=(ar).pairBase) (spacing : g.stride=(ar).pairStride)
    (tab : ∀ u, delivery.table=(ar).table (readings ((pub) u) 0) count) (frame : ∀ u, g.frame=readings ((pub) u) 0)
    (room : ∀ u, (ar).ReplayRoom w (readings ((pub) u) 0))
    (scanner : ∀ u, (ar).ScannerWords (readings ((pub) u) 0) u.val (axis).val number (readings ((pub) u)) (src u) (decl).2)
    (pointers : ∀ u, LookupPointers ((sa).lookupFrame (V.teamPairs R raw u).length) (sa).after.ids
      (readings ((pub) u) 0) (src u))
    (fields : ∀ u, let f := (sa).lookupFrame (V.teamPairs R raw u).length
      CubeConstants.Fields (CubeConstants.inArena f fresh L.dimension L.bitWidth L.copies L.alternatives L.supply)
        (readings ((pub) u) 0) ptr (src u))
    (wide : CubeDeck.minimumWidth F L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ w)
    (word : (sa).after.packed ≤ 2^w) (reportCap : ∀ u, (V.teamPairs R raw u).length ≤ params.report.vertices)
    (digits : argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ params.report.cubeWidth)
    (fixed : ∀ p, L.table p=table) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ ((u : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups table)
        ((pub) u) ((mac) u) ((regs) u) ((original) u)),
      ∀ f, let next := V.withPrivate R raw f
        let Y := fun u => V.signedInputs R next u header profile cells cables maxRows stride table params
        (∀ u, let out := E f u
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 u).val) out.val.1.length ∧
            traceCost out.val.1 ≤ (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ∧
            CubePacket.Prepared (Y u) ((pub) u) out.val.2.2 ∧
            CubePacket.Sources (Y u) ((sa).tasks u.val (readings ((pub) u) 0) (offsets u) (control u)) ∧
            (∀ x : View L.dimension L.alphabet L.blocks (L.copies*L.bitWidth), group (x.row axis).1=u →
              (V.bankData R next packet single).Holds out.val.2.2 x) ∧
            (∃ mid : Memory w, CubeTriple.Readback
              (l:=(ar).scanner (readings ((pub) u) 0) u.val (axis).val (ar).rowSelectorBits)
              (V.bankData R next packet single) number (ar).powerBase (ar).vertexBase (ar).publicBase mid out.val.2.2 ∧
              ∀ a < fresh, mid a=(original) u a)) ∧
          (∏ u, ∏ i, (Y u).scalar i) = cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2 := by
  let fr (u : Fin (R+1)) := (sa).lookupFrame (V.teamPairs R raw u).length
  let A := V.bankData R raw packet single
  have space (u : Fin (R+1)) : readings ((pub) u) 0+112 ≤ fresh ∧ CubeConstants.arenaEnd fresh (CubeDeck.entry table)<2^w := by
    have cap := (congrArg List.length (V.numbered_pairs R raw u)).symm ▸ CubeAllocation.team_count ar axis number u.val
    obtain ⟨lo,ds,_,_,rf,ids,top⟩ := (sa).lookup_rooms A rfl cap (reportCap u) digits (room u).primary word
    exact ⟨lo,ds.trans_lt (by omega)⟩
  have loadedFields u := writer.returned_constant_fields ar (readings ((pub) u) 0) count (tab u) (room u).primary
    (frame u) _ ptr u (fields u)
  have one (u : Fin (R+1)) : ∃ x : Evaluator.Returns (CubeDeck.install table) ((pub) u) ((mac) u) ((regs) u) ((original) u),
      DiagonalResidueRAM.TraceOK x.val.1 [] x.val.1.length ∧ traceCost x.val.1 ≤ (CubeDeck.install table).slots ∧
        CubeDeck.At table (fr u) fresh (readings x.val.2.2) ∧ ∀ a < fresh, x.val.2.2 a=(original) u a := by
    obtain ⟨es,z,mz,run,cost,deck,keep,clean⟩ := CubeDeck.install_run table (fr u) fresh ((pub) u) ((mac) u) ((regs) u)
      ((original) u) (space u).1 (space u).2 wide (loadedFields u)
    exact ⟨⟨(es,z,mz),run⟩,⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (clean e he).1,fun e he => (clean e he).2⟩,cost,deck,keep⟩
  choose init ok cost deck kept using one
  let loaded (u : Fin (R+1)) := (init u).val.2.2
  let scan (u : Fin (R+1)) := (ar).scanner (readings ((pub) u) 0) u.val (axis).val (ar).rowSelectorBits
  let actual := (ar).header.header+13
  let claim := (ar).header.header+13+(ar).header.entries
  have setup (u : Fin (R+1)) : PhysicalSetup (l:=scan u) A number (ar).powerBase (ar).vertexBase (ar).publicBase actual claim
      (decl).2 ((pub) u) (loaded u) := by
    have fit := CubeDeck.fits table (fr u) fresh (readings ((pub) u) 0) (space u).1 (space u).2 wide
    obtain ⟨metadata,received⟩ := writer.replayInputs_after_install ar decl group symbols u (fr u) (CubeDeck.entry table) count
      banks spacing (room u) (tab u) (frame u) (scanner u) fit (loadedFields u) (init u).property
    exact (ar).replaySetup (V.owners R) Fin.valEmbedding raw.1 u ((pub) u) (loaded u) decl (delivery.receivedRows g group)
      rfl emits (room u) metadata received
  have primary (u : Fin (R+1)) (j : ℕ) (low : j<112) (other : j≠13) :
      readings (loaded u) (readings ((pub) u) 0+j)=src u (readings ((pub) u) 0+j) := by
    have a := (Nat.add_lt_add_left low (readings ((pub) u) 0)).trans_le (room u).primary
    have keep := congrArg Fin.val (kept u _ ((Nat.add_lt_add_left low (readings ((pub) u) 0)).trans_le (space u).1))
    exact keep.trans (writer.returned_static ar (readings ((pub) u) 0) count (tab u) u _
      (a.trans_le (Evaluator.secondary_le_records ar)) (by rw [frame u]; exact Nat.add_left_cancel.mt other))
  have originalFrame (u : Fin (R+1)) : Frame.resident {(fr u) with count:=readings (loaded u) (readings ((pub) u) 0+46)}
      (readings ((pub) u)) (readings (loaded u)) := by
    obtain ⟨ds,_,rf,wd,vt⟩ := pointers u
    obtain ⟨z,o,rec,_⟩ := fields u
    exact ⟨rfl,(primary u 78 (by decide) (by decide)).trans (scanner u).triples,(primary u 79 (by decide) (by decide)).trans rec,
      (primary u 80 (by decide) (by decide)).trans rf,(primary u 45 (by decide) (by decide)).trans ds,
      (primary u 81 (by decide) (by decide)).trans z,(primary u 82 (by decide) (by decide)).trans o,
      (primary u 83 (by decide) (by decide)).trans wd,(primary u 84 (by decide) (by decide)).trans vt⟩
  obtain ⟨E,cert⟩ := V.native_owned_dictionary R raw scan (fun _ => packet) (fun _ => single) (fun _ => (ar).powerBase)
    (fun _ => (ar).vertexBase) (fun _ => (ar).publicBase) (fun _ => actual) (fun _ => claim) (decl).2 pub mac
    (fun u => (init u).val.2.1) loaded setup
  let c := ownedGroups L.dimension L.bitWidth L.copies L.alternatives L.supply
  let J := Equiv.piCongrRight (fun u => CubeDeck.prepend table c (init u))
  refine ⟨E.trans J,fun f => ?_⟩
  let next := V.withPrivate R raw f
  obtain ⟨teams,product⟩ := cert f
  constructor
  · intro u
    obtain ⟨bits,charge,read,_⟩ := teams u
    have ready := V.signed_cube_of_readback R next u header profile cells cables maxRows stride table params ((pub) u)
      (loaded u) (E f u).val.2.2 (offsets u) (control u) read (deck u) (originalFrame u)
      ((primary u 47 (by decide) (by decide)).trans (fields u).2.2.2)
      ((primary u 71 (by decide) (by decide)).trans (pointers u).destination) (room u).primary word (reportCap u) digits
    change DiagonalResidueRAM.TraceOK ((init u).val.1++(E f u).val.1) _ ((init u).val.1++(E f u).val.1).length ∧
      traceCost ((init u).val.1++(E f u).val.1) ≤ _ ∧ _
    exact ⟨by simpa only [List.nil_append,List.length_append] using (ok u).append bits,
      (RAMBuckets.cost_append ..).trans_le (Nat.add_le_add (cost u) charge),ready.1,ready.2,
      fun x own => read.views x (congrArg Fin.val own),loaded u,read,kept u⟩
  · refine (Finset.prod_congr rfl fun u _ => ?_).trans product
    exact V.cubeInputs_product R next u packet _ rfl table fresh _ fixed

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSignedRouteProduct
section
/-! # Native field contraction at a returned physical routing assignment

All teams read the actual common transmission words. Their constant installers
and owned-group scans identify the distributed private payload fiber. Each
remaining field continuation starts in its own verified memory, on the
fragment-inclusive task allocation and the true residual clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open BorderVNP.Cube.TeamRows FiniteEvaluator RoutingISA RoutingISA.Transmission TeamContraction Routing
open VPVNP VPVNP.BurstRAM Diagonal.Layout DiagonalTallyPacketEmit
open scoped BigOperators Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (params : SignedTaskArena.Parameters)
local notation "ar" => planArena L R header profile cells cables maxRows stride
local notation "sa" => signedPlanArena L R header profile cells cables maxRows stride table params
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "group" => V.owners R (Sigma.fst (Prod.fst raw))
local notation "number" => Fin.val ∘ group
local notation "decl" => Assignment.Routed.trueDeclaration L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis group
local notation "fresh" => CubeArena.Layout.stop ar
local notation "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "packet" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header ar)
local notation "single" => CubeArena.Layout.singleBank ar

variable {r t d link inner n : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin sendStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {delivery : ReturnedDelivery G pin ext wire dir pp lp owner origin sendStride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
local notation "pub" => fun u : Fin (R+1) => TeamHistory.pub (H u)
local notation "mac" => fun u : Fin (R+1) => TeamHistory.macros (H u)
local notation "regs" => fun u : Fin (R+1) => Prod.fst (Prod.snd (Subtype.val (TeamHistory.history (H u))))
local notation "original" => fun u : Fin (R+1) => Prod.snd (Prod.snd (Subtype.val (TeamHistory.history (H u))))

variable (length : ℕ) (ticks : Fin (R+1) → ℕ) (burst clock : ℕ)
local notation "lib" => Cells.library F
local notation "ret" => Cells.terminals F
local notation "fuel" => CompactMachine.nativeClock length
local notation "actual" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "whole" => Code.seq (openCells table) (Code.seq prepareTasks privateReturns)

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000

section Codec

variable (codec : Cells.Codec)
local notation "clib" => Cells.library F codec
local notation "cret" => Cells.terminals F codec
local notation "cactual" => TeamSiteEvents.macros (w:=w) clib fuel

section Preparation

variable (prep : Code)
local notation "assembled" => Code.seq (openCells table) (Code.seq prep privateReturns)

set_option maxHeartbeats 1800000 in
/-- Codec-specific physical product of bounded field-program values after the returned routing
prefix. The attained private assignment index determines every continuation
and all actual signed-arena lookup operands at the same time. -/
theorem signed_route_product_stage
    (writer : SharedWriters delivery g src)
    (symbols : SymbolFrame g (src anchor) L.blocks L.alternatives L.copies decl group)
    (emits : sharedWords decl (Assignment.Routed.physicalShared (V.owners R) raw.1) = delivery.receivedRows g group)
    (count : ℕ) (offsets control : Fin (R+1) → ℕ)
    (banks : g.banks=(ar).pairBase) (spacing : g.stride=(ar).pairStride)
    (tab : ∀ u, delivery.table=(ar).table (readings ((pub) u) 0) count) (frame : ∀ u, g.frame=readings ((pub) u) 0)
    (room : ∀ u, (ar).ReplayRoom w (readings ((pub) u) 0))
    (scanner : ∀ u, (ar).ScannerWords (readings ((pub) u) 0) u.val (axis).val number (readings ((pub) u)) (src u) (decl).2)
    (pointers : ∀ u, LookupPointers ((sa).lookupFrame (V.teamPairs R raw u).length) (sa).after.ids
      (readings ((pub) u) 0) (src u))
    (fields : ∀ u, let f := (sa).lookupFrame (V.teamPairs R raw u).length
      CubeConstants.Fields (CubeConstants.inArena f fresh L.dimension L.bitWidth L.copies L.alternatives L.supply)
        (readings ((pub) u) 0) ptr (src u))
    (wide : CubeDeck.minimumWidth F L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ w)
    (word : (sa).after.packed ≤ 2^w) (reportCap : ∀ u, (V.teamPairs R raw u).length ≤ params.report.vertices)
    (digits : argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ params.report.cubeWidth)
    (fixed : ∀ p, L.table p=table)
    (model : ∀ u, (H u).macros=cactual)
    (roomTicks : ∀ u, (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ≤ ticks u)
    (choice : 1 ≤ clock) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ ((u : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups table)
        ((pub) u) cactual ((regs) u) ((original) u)),
      ((∀ f, let next := V.withPrivate R raw f
        let Y := fun u => V.signedInputs R next u header profile cells cables maxRows stride table params
        (∀ u, let out := E f u
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 u).val) out.val.1.length ∧
            traceCost out.val.1 ≤ (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ∧
            CubePacket.Prepared (Y u) ((pub) u) out.val.2.2 ∧
            CubePacket.Sources (Y u) ((sa).tasks u.val (readings ((pub) u) 0) (offsets u) (control u)) ∧
            ∀ x, group (x.row axis).1=u → (V.bankData R next packet single).Holds out.val.2.2 x) ∧
          (∏ u, ∏ i, (Y u).scalar i)=cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2) ∧
      (∏ u, boundedWeight ((pub) u) clib cret fuel assembled ((regs) u) ((original) u) (ticks u) burst clock) =
        ∑ f : CubeTriple.Fiber raw.1.2, ∏ u, let z := E f u
          boundedWeight ((pub) u) clib cret fuel (OwnedContinuation.codeFor prep) z.val.2.1 z.val.2.2 (ticks u-traceCost z.val.1) burst clock) := by
  obtain ⟨E,hE⟩ := V.signed_route_dictionary R raw header profile cells cables maxRows stride table params
    writer symbols emits count offsets control banks spacing tab frame room scanner pointers fields wide word reportCap digits fixed
  let cast (u : Fin (R+1)) : Evaluator.Returns (CubeTriple.installGroups table) ((pub) u) ((mac) u) ((regs) u) ((original) u) ≃
      Evaluator.Returns (CubeTriple.installGroups table) ((pub) u) cactual ((regs) u) ((original) u) :=
    Equiv.subtypeEquivRight fun _ => by change Runs _ (H u).macros _ _ _ _ _ _ ↔ Runs _ cactual _ _ _ _ _ _; rw [model u]
  let live := E.trans (Equiv.piCongrRight cast)
  refine ⟨live,?_,?_⟩
  · intro f
    obtain ⟨hs,prod⟩ := hE f
    exact ⟨fun u => ⟨(hs u).1,(hs u).2.1,(hs u).2.2.1,(hs u).2.2.2.1,(hs u).2.2.2.2.1⟩,prod⟩
  · exact OwnedContinuation.routed_product_stage table length codec prep pub regs original ticks burst clock live
      (fun f u => ((hE f).1 u).2.1.trans (roomTicks u)) choice

end Preparation

set_option maxHeartbeats 1800000 in
/-- Codec-specific physical product of bounded field-program values after the returned routing
prefix. The attained private assignment index determines every continuation
and all actual signed-arena lookup operands at the same time. -/
theorem signed_route_product_for
    (writer : SharedWriters delivery g src)
    (symbols : SymbolFrame g (src anchor) L.blocks L.alternatives L.copies decl group)
    (emits : sharedWords decl (Assignment.Routed.physicalShared (V.owners R) raw.1) = delivery.receivedRows g group)
    (count : ℕ) (offsets control : Fin (R+1) → ℕ)
    (banks : g.banks=(ar).pairBase) (spacing : g.stride=(ar).pairStride)
    (tab : ∀ u, delivery.table=(ar).table (readings ((pub) u) 0) count) (frame : ∀ u, g.frame=readings ((pub) u) 0)
    (room : ∀ u, (ar).ReplayRoom w (readings ((pub) u) 0))
    (scanner : ∀ u, (ar).ScannerWords (readings ((pub) u) 0) u.val (axis).val number (readings ((pub) u)) (src u) (decl).2)
    (pointers : ∀ u, LookupPointers ((sa).lookupFrame (V.teamPairs R raw u).length) (sa).after.ids
      (readings ((pub) u) 0) (src u))
    (fields : ∀ u, let f := (sa).lookupFrame (V.teamPairs R raw u).length
      CubeConstants.Fields (CubeConstants.inArena f fresh L.dimension L.bitWidth L.copies L.alternatives L.supply)
        (readings ((pub) u) 0) ptr (src u))
    (wide : CubeDeck.minimumWidth F L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ w)
    (word : (sa).after.packed ≤ 2^w) (reportCap : ∀ u, (V.teamPairs R raw u).length ≤ params.report.vertices)
    (digits : argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ params.report.cubeWidth)
    (fixed : ∀ p, L.table p=table)
    (model : ∀ u, (H u).macros=cactual)
    (roomTicks : ∀ u, (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ≤ ticks u)
    (choice : 1 ≤ clock) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ ((u : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups table)
        ((pub) u) cactual ((regs) u) ((original) u)),
      ((∀ f, let next := V.withPrivate R raw f
        let Y := fun u => V.signedInputs R next u header profile cells cables maxRows stride table params
        (∀ u, let out := E f u
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 u).val) out.val.1.length ∧
            traceCost out.val.1 ≤ (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ∧
            CubePacket.Prepared (Y u) ((pub) u) out.val.2.2 ∧
            CubePacket.Sources (Y u) ((sa).tasks u.val (readings ((pub) u) 0) (offsets u) (control u)) ∧
            ∀ x, group (x.row axis).1=u → (V.bankData R next packet single).Holds out.val.2.2 x) ∧
          (∏ u, ∏ i, (Y u).scalar i)=cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2) ∧
      (∏ u, boundedWeight ((pub) u) clib cret fuel whole ((regs) u) ((original) u) (ticks u) burst clock) =
        ∑ f : CubeTriple.Fiber raw.1.2, ∏ u, let z := E f u
          boundedWeight ((pub) u) clib cret fuel OwnedContinuation.code z.val.2.1 z.val.2.2 (ticks u-traceCost z.val.1) burst clock) :=
  V.signed_route_product_stage (codec:=codec) (prep:=prepareTasks) R raw header profile cells cables maxRows stride table params
    length ticks burst clock writer symbols emits count offsets control banks spacing tab frame room scanner pointers fields
    wide word reportCap digits fixed model roomTicks choice

end Codec

set_option maxHeartbeats 1800000 in
/-- Physical product of bounded field-program values after the returned routing
prefix. The attained private assignment index determines every continuation
and all actual signed-arena lookup operands at the same time. -/
theorem signed_route_product
    (writer : SharedWriters delivery g src)
    (symbols : SymbolFrame g (src anchor) L.blocks L.alternatives L.copies decl group)
    (emits : sharedWords decl (Assignment.Routed.physicalShared (V.owners R) raw.1) = delivery.receivedRows g group)
    (count : ℕ) (offsets control : Fin (R+1) → ℕ)
    (banks : g.banks=(ar).pairBase) (spacing : g.stride=(ar).pairStride)
    (tab : ∀ u, delivery.table=(ar).table (readings ((pub) u) 0) count) (frame : ∀ u, g.frame=readings ((pub) u) 0)
    (room : ∀ u, (ar).ReplayRoom w (readings ((pub) u) 0))
    (scanner : ∀ u, (ar).ScannerWords (readings ((pub) u) 0) u.val (axis).val number (readings ((pub) u)) (src u) (decl).2)
    (pointers : ∀ u, LookupPointers ((sa).lookupFrame (V.teamPairs R raw u).length) (sa).after.ids
      (readings ((pub) u) 0) (src u))
    (fields : ∀ u, let f := (sa).lookupFrame (V.teamPairs R raw u).length
      CubeConstants.Fields (CubeConstants.inArena f fresh L.dimension L.bitWidth L.copies L.alternatives L.supply)
        (readings ((pub) u) 0) ptr (src u))
    (wide : CubeDeck.minimumWidth F L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ w)
    (word : (sa).after.packed ≤ 2^w) (reportCap : ∀ u, (V.teamPairs R raw u).length ≤ params.report.vertices)
    (digits : argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ params.report.cubeWidth)
    (fixed : ∀ p, L.table p=table)
    (model : ∀ u, (H u).macros=actual)
    (roomTicks : ∀ u, (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ≤ ticks u)
    (choice : 1 ≤ clock) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ ((u : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups table)
        ((pub) u) actual ((regs) u) ((original) u)),
      ((∀ f, let next := V.withPrivate R raw f
        let Y := fun u => V.signedInputs R next u header profile cells cables maxRows stride table params
        (∀ u, let out := E f u
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 u).val) out.val.1.length ∧
            traceCost out.val.1 ≤ (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ∧
            CubePacket.Prepared (Y u) ((pub) u) out.val.2.2 ∧
            CubePacket.Sources (Y u) ((sa).tasks u.val (readings ((pub) u) 0) (offsets u) (control u)) ∧
            ∀ x, group (x.row axis).1=u → (V.bankData R next packet single).Holds out.val.2.2 x) ∧
          (∏ u, ∏ i, (Y u).scalar i)=cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2) ∧
      (∏ u, boundedWeight ((pub) u) lib ret fuel whole ((regs) u) ((original) u) (ticks u) burst clock) =
        ∑ f : CubeTriple.Fiber raw.1.2, ∏ u, let z := E f u
          boundedWeight ((pub) u) lib ret fuel OwnedContinuation.code z.val.2.1 z.val.2.2 (ticks u-traceCost z.val.1) burst clock) :=
  V.signed_route_product_for (codec:=.dense) R raw header profile cells cables maxRows stride table params length ticks burst clock
    writer symbols emits count offsets control banks spacing tab frame room scanner pointers fields wide word reportCap digits
    fixed model roomTicks choice

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSignedRouteReceipt
section
/-! # Physical input to a signed finite-field route and its exact path sum

The common returned delivery, all per-team pointers and program bounds are
recorded at the same decoded raw assignment. The conclusion derives the
distributed private fiber and the residual program weight from that evidence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open BorderVNP.Cube.TeamRows FiniteEvaluator RoutingISA RoutingISA.Transmission TeamContraction Routing
open VPVNP VPVNP.BurstRAM Diagonal.Layout DiagonalTallyPacketEmit
open scoped BigOperators Classical

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F}
variable {S : FieldSiteDirectory N T}

/-- A single reached routing branch and the shared, checked operands for its
native cube and private finite-field continuation. -/
structure SignedRouteReceipt (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (codec : Cells.Codec := .dense) where
  /-- Word width of this actual machine. -/
  w : ℕ
  /-- Address of the secondary cube header. -/
  header : ℕ
  /-- Length of the geometry profile before the cube declaration. -/
  profile : ℕ
  /-- Number of receiving cells in the common arena. -/
  cells : ℕ
  /-- Number of public cable slots. -/
  cables : ℕ
  /-- Reserved capacity of the transmission row arrays. -/
  maxRows : ℕ
  /-- Word capacity of each physical receiving-cell bank. -/
  stride : ℕ
  /-- The field deck installed by all participating teams. -/
  table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F
  /-- Report, fragment, geometry and scratch dimensions in the signed task allocation. -/
  params : SignedTaskArena.Parameters
  /-- Number of processors in each team. -/
  r : ℕ
  /-- Number of literal bits following the common validator program at each site. -/
  t : ℕ
  /-- Number of pinned Boolean inputs. -/
  d : ℕ
  /-- Number of exterior bits per processor and partner block. -/
  link : ℕ
  /-- Number of processor slots for interior wires. -/
  inner : ℕ
  /-- Common processor tape length, including padding. -/
  n : ℕ
  /-- Index type of the internal wires on a team. -/
  Edge : Type
  /-- Placement of program, literal, exterior and internal wire slots. -/
  G : Wiring R r t d link inner n Edge
  /-- Values of the pinned input bits. -/
  pin : Fin d → Bool
  /-- Common exterior Boolean wire assignment. -/
  ext : Exterior R r link → Bool
  /-- Layout of the two transmission legs and the shared prefix. -/
  wire : WireLayout (R+1) r link
  /-- The private and live rows decoded by the native demand producer. -/
  dir : Packing.Directory.Layout
  /-- Private-row placement as a cell number and relative word offset. -/
  pp : ℕ → ℕ × ℕ
  /-- Live-row placement as a cell number and relative word offset. -/
  lp : ℕ → ℕ × ℕ
  /-- The team assigned to a receiving cell. -/
  owner : ℕ → Fin (R+1)
  /-- Start of the destination banks of the completed delivery. -/
  origin : ℕ
  /-- Width between consecutive banks of that delivery. -/
  sendStride : ℕ
  /-- The complete native histories and pin layouts at the routing return. -/
  H : Fin (R+1) → TeamHistory w
  /-- Each team's prepared pin layout. -/
  pins : Fin (R+1) → Pins.Layout
  /-- Actual returned histories for the physical routing table. -/
  delivery : ReturnedDelivery G pin ext wire dir pp lp owner origin sendStride H pins
  /-- Layout used by the common-row writer. -/
  g : SharedRows.Layout
  /-- Word memories from which the teams wrote their common rows. -/
  src : Fin (R+1) → ℕ → ℕ
  /-- Team whose reference words identify the transmitted symbols. -/
  anchor : Fin (R+1)
  /-- Number of populated transmission records. -/
  count : ℕ
  /-- Each team's pointer to the geometry offset table. -/
  offsets : Fin (R+1) → ℕ
  /-- Each team's pointer to its signed task controls. -/
  control : Fin (R+1) → ℕ
  /-- Input length determining the installed macro interpreter clock. -/
  length : ℕ
  /-- Native instruction budget of each team. -/
  ticks : Fin (R+1) → ℕ
  /-- Maximum number of addressed words in one native call burst. -/
  burst : ℕ
  /-- Maximum number of private Boolean choices at any instruction in a bounded trace. -/
  clock : ℕ
  /-- Source evidence of the two actual native writers and the common transmitted symbols. -/
  writer : SharedWriters delivery g src
  symbols : SymbolFrame g (src anchor) L.blocks L.alternatives L.copies
    (Assignment.Routed.trueDeclaration L.bitWidth L.supply raw.1.1) (V.owners R raw.1.1)
  emits : sharedWords (Assignment.Routed.trueDeclaration L.bitWidth L.supply raw.1.1)
    (Assignment.Routed.physicalShared (V.owners R) raw.1) = delivery.receivedRows g (V.owners R raw.1.1)
  /-- Group streams, public directory and scanner words in the actual signed arena. -/
  banks : g.banks=(planArena L R header profile cells cables maxRows stride).pairBase
  spacing : g.stride=(planArena L R header profile cells cables maxRows stride).pairStride
  tab : ∀ u, delivery.table=(planArena L R header profile cells cables maxRows stride).table (readings (H u).pub 0) count
  frame : ∀ u, g.frame=readings (H u).pub 0
  room : ∀ u, (planArena L R header profile cells cables maxRows stride).ReplayRoom w (readings (H u).pub 0)
  scanner : ∀ u, (planArena L R header profile cells cables maxRows stride).ScannerWords (readings (H u).pub 0) u.val
    (chosen L.bitWidth L.supply raw.1.1).val (Fin.val ∘ V.owners R raw.1.1) (readings (H u).pub) (src u)
    (Assignment.Routed.trueDeclaration L.bitWidth L.supply raw.1.1).2
  /-- Published lookup pointers and four field-deck words in each reached memory. -/
  pointers : let sa := signedPlanArena L R header profile cells cables maxRows stride table params
    ∀ u, LookupPointers (sa.lookupFrame (V.teamPairs R raw u).length) sa.after.ids (readings (H u).pub 0) (src u)
  fields : let sa := signedPlanArena L R header profile cells cables maxRows stride table params
    let fresh := (planArena L R header profile cells cables maxRows stride).stop
    ∀ u, let f := sa.lookupFrame (V.teamPairs R raw u).length
      CubeConstants.Fields (CubeConstants.inArena f fresh L.dimension L.bitWidth L.copies L.alternatives L.supply)
        (readings (H u).pub 0) (CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply) (src u)
  /-- Physical address, actual count and bit-width limits of the lookup. -/
  wide : CubeDeck.minimumWidth F L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ w
  word : (signedPlanArena L R header profile cells cables maxRows stride table params).after.packed ≤ 2^w
  reportCap : ∀ u, (V.teamPairs R raw u).length ≤ params.report.vertices
  digits : argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ params.report.cubeWidth
  /-- Every path uses the public packet's fixed field table. -/
  fixed : ∀ p, L.table p=table
  /-- The chosen codec and native clock install the executed team macros. -/
  model : ∀ u, (H u).macros=TeamSiteEvents.macros (w:=w) (Cells.library F codec) (CompactMachine.nativeClock length)
  /-- The whole installation and owned-group prefix fits its team's clock. -/
  roomTicks : ∀ u, (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride
    (fun j => (H j).pub) u ≤ ticks u
  choice : 1 ≤ clock

namespace SignedRouteReceipt

variable {V : FieldRawLayout L S} {R : ℕ} {raw : V.Raw R} {codec : Cells.Codec}
variable (a : SignedRouteReceipt V R raw codec)

/-- Cube header and receiving bank layout of the actual routing history. -/
noncomputable abbrev arena := planArena L R a.header a.profile a.cells a.cables a.maxRows a.stride

/-- Complete signed allocation, including the fragment and report regions. -/
noncomputable abbrev signedArena := signedPlanArena L R a.header a.profile a.cells a.cables a.maxRows a.stride a.table a.params

/-- Public argument words, by team. -/
abbrev pub (u : Fin (R+1)) := (a.H u).pub

/-- Registers reached on the actual native route, by team. -/
abbrev regs (u : Fin (R+1)) := (a.H u).history.val.2.1

/-- Memory reached on the actual native route, by team. -/
abbrev original (u : Fin (R+1)) := (a.H u).history.val.2.2

/-- The installed macros for this route's true cell decoder and length. -/
noncomputable abbrev macros := TeamSiteEvents.macros (w:=a.w) (Cells.library F codec) (CompactMachine.nativeClock a.length)

/-- Lookup operands indexed by the actual distributed private choice. -/
noncomputable abbrev inputs (f : CubeTriple.Fiber raw.1.2) (u : Fin (R+1)) :=
  V.signedInputs R (V.withPrivate R raw f) u a.header a.profile a.cells a.cables a.maxRows a.stride a.table a.params

local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "group" => V.owners R (Sigma.fst (Prod.fst raw))
local notation "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis group
local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock a.length

set_option maxHeartbeats 1800000 in
/-- The real installer and owned-group returns form exactly the private fiber.
The product of bounded machine sums uses those same histories, with each
prefix's actual cost subtracted before the private continuation. -/
noncomputable abbrev Product (prep : Code) : Prop :=
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ ((u : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups a.table)
        (a.pub u) a.macros (a.regs u) (a.original u)),
      ((∀ f, let next := V.withPrivate R raw f
        (∀ u, let out := E f u
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 u).val) out.val.1.length ∧
            traceCost out.val.1 ≤ (CubeDeck.install a.table).slots+
              V.ownedTicks R raw a.header a.profile a.cells a.cables a.maxRows a.stride a.pub u ∧
            CubePacket.Prepared (a.inputs f u) (a.pub u) out.val.2.2 ∧
            CubePacket.Sources (a.inputs f u) (a.signedArena.tasks u.val (readings (a.pub u) 0) (a.offsets u) (a.control u)) ∧
            ∀ x, group (x.row axis).1=u →
              (V.bankData R next a.arena.header.packetBase a.arena.singleBank).Holds out.val.2.2 x) ∧
          (∏ u, ∏ i, (a.inputs f u).scalar i)=cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2) ∧
      (∏ u, boundedWeight (a.pub u) lib ret fuel (.seq (openCells a.table) (.seq prep privateReturns)) (a.regs u) (a.original u) (a.ticks u) a.burst a.clock) =
        ∑ f : CubeTriple.Fiber raw.1.2, ∏ u, let z := E f u
          boundedWeight (a.pub u) lib ret fuel (OwnedContinuation.codeFor prep) z.val.2.1 z.val.2.2
            (a.ticks u-traceCost z.val.1) a.burst a.clock)

set_option maxHeartbeats 1800000 in
/-- Split the native installation and group program from an arbitrary actual
private task stage, retaining the precise residual budgets. -/
theorem product_stage (prep : Code) : a.Product prep :=
  V.signed_route_product_stage (prep:=prep) (codec:=codec) R raw a.header a.profile a.cells a.cables a.maxRows a.stride a.table a.params
    a.length a.ticks a.burst a.clock a.writer a.symbols a.emits a.count a.offsets a.control
    a.banks a.spacing a.tab a.frame a.room a.scanner a.pointers a.fields a.wide a.word a.reportCap a.digits
    a.fixed a.model a.roomTicks a.choice

/-- The signed product for the finite evaluator's standard task preparation. -/
theorem product : a.Product prepareTasks := a.product_stage prepareTasks

end SignedRouteReceipt

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedConstantInstall
section
/-! # Installing the signed cube dictionary on the actual returned shared routes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube Physical DiagonalTallyPacketEmit


variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} (writer : SharedWriters f g src)
    (ar : CubeArena.Layout) (template : Frame) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)

local notation "pack" => CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
local notation "ids" => CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s

include writer in
/-- The physical route copies all constant pointers through to the real
installer. Each actual installation is unique and preserves the published
four-array image with its own clock charge. The decoded values may be zero. -/
theorem SharedWriters.signedInstallOnRoute
    (physical : ∀ u, f.table=ar.table (readings (H u).pub 0) count)
    (initial : ∀ u, CubeConstants.Fields pack (readings (H u).pub 0) ids (src u))
    (low : ∀ u, readings (H u).pub 0+112 ≤ ar.header.header)
    (privateRegion : ∀ u, readings (H u).pub 0+112 ≤ ar.stop)
    (frame : ∀ u, g.frame=readings (H u).pub 0)
    (total : CubeConstants.arenaEnd ar.stop id < 2^w) (values : CubeConstants.valueBound id < 2^w) :
    ∀ u, let base := readings (H u).pub 0
      let before := (H u).history.val.2.2
      CubeConstants.Fits pack w base ids id ∧ CubeConstants.Fields pack base ids (readings before) ∧
      ∃! z : Returns (CubeConstants.install id) (H u).pub (H u).macros (H u).history.val.2.1 before,
        traceCost z.val.1 ≤ (CubeConstants.install id).slots ∧
          readings z.val.2.2 = CubeConstants.image pack ids id (readings before) := by
  intro u base before
  have fit := CubeConstants.inArena_fits template ar.stop base id (privateRegion u) total values
  have fields := writer.returned_constant_fields ar base count (physical u) (low u) (frame u) pack ids u (initial u)
  obtain ⟨es,s,m,h,cost,image⟩ := CubeConstants.install_run (H u).pub (H u).macros
    (H u).history.val.2.1 before pack ids id fit fields
  refine ⟨fit,fields,⟨(es,s,m),h⟩,⟨cost,image⟩,?_⟩
  intro z _
  obtain ⟨trace,reg,ram⟩ := z.property.unique_of_deterministic
    (OAI.Computability.BorderVNP.RoutingISA.LocalRow.detOfUnsigned _ (CubeConstants.install_unsigned id).1) h
  exact Subtype.ext (Prod.ext trace (Prod.ext reg ram))

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnFieldScalarBounds
section
/-! # Relative scalar bounds after restoring the old field site's supplied intervals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew CellSparse FiniteDiagonal

/-- A staged zero or equality row contains only unit tags, its width, and
the actual starting positions of the selected old and new intervals. -/
theorem Interval.marked_le (p : Interval) (s : Site) {n : ℕ} (old : p.oldStart+p.width ≤ s.incoming)
    (new : ∀ j, p.source=some j → j+p.width ≤ n) :
    ∀ a ∈ marked (p.record s), a.2 ≤ max 1 (s.size+n) := by
  intro a ha
  cases h : p.source with
  | none =>
    rw [Interval.record,h] at ha
    change a ∈ [(Kind.plain,0),(.plain,1),(.plain,p.width),(.bitAddress,s.work+p.oldStart),(.plain,0),(.plain,1)] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [Site.size] <;> omega
  | some j =>
    rw [Interval.record,h] at ha
    exact Slice.marked_le ⟨p.oldStart,j,p.width⟩ s old (new j h) a ha

/-- The maximum of the previous scalar bound and the actual successor site
extent controls all retained and newly appended row operands. -/
theorem stage_scalarBound (s : Site) {n U : ℕ} (before : s.ScalarBound U) (runs : List Interval)
    (read : Fin s.incoming → Option (Fin n)) (cover : Covers runs read) :
    (stage s n runs).ScalarBound (max U (max 1 (s.size+n))) := by
  intro a ha
  rw [Site.markedWords,stage_rows,List.flatMap_append,List.mem_append] at ha
  rcases ha with old | extra
  · exact (before a old).trans (le_max_left ..)
  · obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp extra
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact (p.marked_le s (cover.oldFit p hp) (cover.newFit p hp) a h).trans (le_max_right ..)

variable {D : ℕ} {A P Free Cable U : Type} [Fintype A] [Fintype P] [Fintype Cable] [Fintype U]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    {be bp : ℕ} (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp)
    {F : Type*} [Field F] {T : N.Tables F} (S : FieldSiteDirectory N T)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "site₀" => sewnSite N lane B gw freeLane owner aligned edge port S

/-- Apply the scalar bound to the actual private sewn site. The published
incoming widths and the genuine `programRead` provide every interval bound. -/
theorem sewnSite_scalarBound (v : N.Site) {bound : ℕ} (old : (S.site v).ScalarBound bound) :
    (site₀ v).ScalarBound (max bound (max 1 (site₀ v).size)) :=
  let f := programRead N lane B gw freeLane owner aligned edge port S v
  stage_scalarBound (S.site v) old (intervals f) f (intervals_cover f)

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSignedRouteReject
section
/-! # Zero field contribution when the shared routing words cannot be decoded

A shared route may return before any team runs the private owned-group
instructions. Every complete family of subsequent returns must reproduce
a genuine checked declaration and the exact received shared rows. If this
pair is absent, at least one team's sum over owned-group returns is empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open VPVNP.BurstRAM RoutingISA TeamContraction BorderVNP.Cube
open scoped BigOperators Classical

variable {Team : Type*} [Fintype Team] {n b h K s w : ℕ} {F : Type*} [Field F] [Fintype F]
variable (table : TableEntry n b h K s → F) (length : ℕ) (codec : Cells.Codec) (prep : Code)
variable (pub : Team → Arg → Word w) (regs : Team → Bank w) (mem : Team → Memory w)
variable (ticks : Team → ℕ) (burst clock : ℕ)

local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock length
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "head" => CubeTriple.installGroups table
local notation "whole" => Code.seq (openCells table) (Code.seq prep privateReturns)

/-- If the actual private prefixes cannot all return, one of the local
bounded sums has no terms. This applies for every choice of residual clocks. -/
theorem zero_of_no_tuple (empty : ((u : Team) → Evaluator.Returns head (pub u) mac (regs u) (mem u)) → False) :
    (∏ u, boundedWeight (pub u) lib ret fuel whole (regs u) (mem u) (ticks u) burst clock) = 0 := by
  have miss : ¬ ∀ u, Nonempty (Evaluator.Returns head (pub u) mac (regs u) (mem u)) :=
    fun complete => empty (fun u => Classical.choice (complete u))
  obtain ⟨u,none⟩ := not_forall.mp miss
  apply Finset.prod_eq_zero (Finset.mem_univ u)
  rw [group_sum_stage table length codec prep (pub u) (regs u) (mem u) (ticks u) burst clock]
  exact Finset.sum_eq_zero (fun p _ => (none ⟨p.val⟩).elim)

end FiniteEvaluator.OwnedContinuation

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter
open TeamRows FiniteEvaluator RoutingISA TeamContraction VPVNP.BurstRAM
open scoped BigOperators Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (header profile cells cables maxRows stride : ℕ)
local notation "ar" => planArena L R header profile cells cables maxRows stride
variable (decl : LengthDeclaration L.dimension L.alphabet) (group : Fin L.alphabet → Fin (R+1))
variable (shared : Symbols L.alphabet → List Bool)

omit [Fintype F] in
/-- The declaration and shared words read by a genuine complete joint family
belong to the exact finite received class of the selected field network. -/
theorem observed_received (family : TeamRows.Returns (Fin (R+1)) ar w)
    {q : NativeAssignments.Routed (b:=L.bitWidth) (s:=L.supply) (V.owners R)}
    (actual : ObservedOwned ar decl group family (V.owners R) shared q) :
    (decl,shared) ∈ Set.range (V.receivedWords R) := by
  let z := Assignment.Routed.wordsEquiv (V.owners R) L.bitWidth L.supply q
  have all := (Assignment.Routed.realizes_iff (V.owners R) Fin.valEmbedding (family.layout ar Fin.valEmbedding decl)
    (fun _ => (ar).header.packetBase) (fun _ => (ar).singleBank) (fun _ => rfl) (fun _ => rfl) q (family.observed ar decl shared)).mp actual.observed
  exact ⟨z,congrArg (fun z => (z.declaration,z.shared)) all⟩

variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (length : ℕ) (codec : Cells.Codec) (prep : Code)
variable (pub : Fin (R+1) → Arg → Word w) (regs : Fin (R+1) → Bank w) (mem : Fin (R+1) → Memory w)
variable (ticks : Fin (R+1) → ℕ) (burst clock : ℕ)
local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock length
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "head" => CubeTriple.installGroups table
local notation "whole" => Code.seq (openCells table) (Code.seq prep privateReturns)

/-- A fixed physical broadcast absent from the received public fibers has
zero weight. The reconstructed histories supply both their observed words
and their actual decoded assignments. -/
theorem invalid_received_zero
    (recover : ((u : Fin (R+1)) → Evaluator.Returns head (pub u) mac (regs u) (mem u)) →
      ∃ family : TeamRows.Returns (Fin (R+1)) ar w, ∃ q, ObservedOwned ar decl group family (V.owners R) shared q)
    (invalid : (decl,shared) ∉ Set.range (V.receivedWords R)) :
    (∏ u, boundedWeight (pub u) lib ret fuel whole (regs u) (mem u) (ticks u) burst clock)=0 := by
  apply OwnedContinuation.zero_of_no_tuple table length codec prep pub regs mem ticks burst clock
  intro paths
  obtain ⟨family,q,observed⟩ := recover paths
  exact invalid (V.observed_received R header profile cells cables maxRows stride decl group shared family observed)

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSparseTaskReadback
section
/-! # The actual physical words across sparse finite task preparation

The emitter and bucket operands are constructed from the real arena and its
37 published control words. The following readbacks identify both encoded
task operands, the compressed bit bank, and the retained cube input words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM

/-- The earlier signed arena publication determines all stable-bucket bases,
the true number of occupied rows, and their word-address bounds. -/
noncomputable def FragmentDirectoryInput.ofPublishedSignedArena {w : ℕ} (pub : Arg → Word w) (m : Memory w)
    (a : SignedTaskArena.Layout) (ctl u v k : ℕ)
    (fit : (FragmentRows.Layout.fromFrame (readings pub 0) (readings m)).Fits w (readings m))
    (ptr : readings m (readings pub 0+92)=ctl) (words : ∀ j : Fin 37, readings m (ctl+j.val)=a.controls j.val)
    (low : readings pub 0+112≤ctl) (below : ctl+37≤a.fragments.quads)
    (cables : (FragmentRows.Layout.fromFrame (readings pub 0) (readings m)).host.count=a.cube.cables)
    (raw : readings m (readings pub 0+9)≤a.cube.maxRows) (cells : readings m (readings pub 0+11)=a.cube.cells)
    (high : a.endAddress w u v k<2^w) : FragmentDirectoryInput pub m := by
  let f := FragmentRows.Layout.fromFrame (readings pub 0) (readings m)
  let b := a.fragments.bucket (f.stream (readings m)).length
  obtain ⟨room,header,frame,control⟩ := FragmentArena.bucket_after_emitter a (readings m) ptr words low below cables raw high
  refine ⟨f,b,ctl,rfl,fit,?_,rfl,cells.symm,room,header,frame,control⟩
  change a.fragments.quads=readings m (readings m (readings pub 0+92)+28)
  rw [ptr]
  exact (words (28 : Fin 37)).symm

end RoutingISA.Evaluator.ScheduleClock

namespace FiniteEvaluator.SparseTasks

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM CellPacket.Supplement

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
variable (X : Inputs pub m)

/-- The three true task-builder operands suffice for the computed compact word
publication, prior to establishing the supplemental and sparse entry conditions. -/
theorem Inputs.built_of_bucket (mac : TeamOpcode.Macros w 8) (bank : Bank w) (sorted : Memory w)
    (output : readings sorted=X.bucketImage) (frame : (pub 0).val=X.tasks.frame)
    (fields : X.tasks.Fields X.bucketImage) (room : X.tasks.Room X.bucketImage w) :
    readings X.built=X.tasks.published X.bucketImage := by
  obtain ⟨_,_,built,_,_,words⟩ := TypedTaskBuilder.program_run pub mac bank sorted X.tasks frame
    (output ▸ fields) (output ▸ room)
  have actual : readings built=X.tasks.published X.bucketImage := words.trans (congrArg X.tasks.published output)
  funext a
  change (word w (X.tasks.published X.bucketImage a)).val=X.tasks.published X.bucketImage a
  exact word_val _ _ ((congrFun actual a) ▸ (built a).isLt)

/-- The actual typed word memory has exactly the seven-word task publication
computed on the stable bucket, including the global call owners and compact count. -/
theorem Inputs.built_words (ready : X.Ready) (mac : TeamOpcode.Macros w 8) (s : Bank w) :
    readings X.built=X.tasks.published X.bucketImage := by
  obtain ⟨v,_,sorted,_,_,_⟩ := run_visits X ready mac s
  exact X.built_of_bucket mac v.bucket.val.2.1 v.bucket.val.2.2 sorted ready.taskFrame ready.taskFields ready.taskRoom

/-- All words below the fragment reservations except the one published count
are retained from the actual post-report RAM. -/
theorem Inputs.bucket_below (a : ℕ) (low : a<X.fragments.layout.quads)
    (clear : a≠X.fragments.layout.control+29)
    (pairs : a<X.fragments.bucket.pairs) (triples : a<X.fragments.bucket.triples)
    (cursors : a<X.fragments.bucket.cursors) : X.bucketImage a=readings m a := by
  unfold Inputs.bucketImage FragmentBucket.Layout.wordImage
  simp only [not_le_of_gt pairs,not_le_of_gt triples,not_le_of_gt cursors,false_and,dite_eq_right,not_false_eq_true]
  exact FragmentArena.image_below X.fragments.layout (readings m) a low clear

/-- Words below the fragment arena, outside the task, supplemental and sparse
output rows, survive all five stages in the true returned word RAM. -/
theorem Inputs.word_below (ready : X.Ready) (ret : Returns SignedPrep.beforeTyped pub mac s m)
    (a : ℕ) (low : a<X.fragments.layout.quads) (clear : a≠X.fragments.layout.control+29)
    (pairs : a<X.fragments.bucket.pairs) (triples : a<X.fragments.bucket.triples)
    (cursors : a<X.fragments.bucket.cursors) (tasks : ¬X.tasks.outputAt a)
    (supp : ∀ i < X.count, (X.merge i).Outside a)
    (sparse : ∀ i < X.exterior.count, (X.owned i).Outside X.exterior i a) : ret.val.2.2 a=m a := by
  apply Fin.ext
  change readings ret.val.2.2 a=readings m a
  rw [(return_facts X ready ret).2.2,Inputs.image,SparseExterior.written_preserve X.exterior X.owned
    (readings X.patched) (i:=0) (Nat.zero_le _) a (fun j _ hj => sparse j hj)]
  change readings (Batch.written X.built X.merge X.count) a=readings m a
  have kept := congrArg Fin.val (Batch.preserve X.built X.merge (i:=0) (Nat.zero_le X.count) a (fun i _ hi => supp i hi))
  exact kept.trans ((congrFun (X.built_words ready mac s) a).trans
    ((Batch.task_published_outside X.tasks X.bucketImage a tasks).trans (X.bucket_below a low clear pairs triples cursors)))

/-- Read both published exterior operands and every actual compressed bit from
any five-stage return, at the exact task record and destination stride. -/
theorem Inputs.exterior_words (ready : X.Ready) (ret : Returns SignedPrep.beforeTyped pub mac s m)
    {original : ℕ → TypedBatch.Task} (safe : SparseExterior.Protected X.exterior X.owned original)
    (i : ℕ) (hi : i<X.exterior.count) :
    let l := X.exterior
    let o := X.owned i
    readings ret.val.2.2 (l.tasks+7*i+2)=o.dest l ∧
      readings ret.val.2.2 (l.tasks+7*i+3)=o.field.bytes.length ∧
      ∀ j : Fin o.field.bytes.length, readings ret.val.2.2 (o.dest l+j.val)=o.field.bytes[j].toNat := by
  intro l o
  have post := (return_facts X ready ret).2.2
  have later (a : ℕ) (apart : ∀ j, i < j → j < l.count → (X.owned j).Outside l j a) :
      readings ret.val.2.2 a=o.image l i (SparseExterior.written l X.owned (readings X.patched) i) a := by
    rw [post]
    exact SparseExterior.written_preserve l X.owned (readings X.patched) (i:=i+1) hi a (fun j h h' => apart j h h')
  have task (k : ℕ) (hk : k ∈ [2,3]) := later (l.tasks+7*i+k) (fun j hj h => safe.row i hi j h hj.ne' k hk)
  have counter : l.counts+o.global ≠ l.tasks+7*i+2 ∧ l.counts+o.global ≠ l.tasks+7*i+3 := safe.counter i hi
  have distinct : l.tasks+7*i+2 ≠ l.tasks+7*i+3 := by omega
  constructor
  · rw [task 2 (by decide),SparseExterior.Owned.image,Function.update_of_ne counter.1.symm,
      Function.update_of_ne distinct,Function.update_self]
  constructor
  · rw [task 3 (by decide),SparseExterior.Owned.image,Function.update_of_ne counter.2.symm,Function.update_self]
  · intro j
    have separate := safe.self i hi j.val j.isLt
    rw [later _ (fun k h h' => safe.bytes i hi j.val j.isLt k h' h.ne'),SparseExterior.Owned.image,
      Function.update_of_ne separate.2.2,Function.update_of_ne separate.2.1,Function.update_of_ne separate.1]
    exact CellPacketEncode.putDigits_read _ _ _ j

end FiniteEvaluator.SparseTasks

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomWeightedTagRead
section
/-! # The pointwise tagged read of an original weighted sparse box

Fixing the original guesses leaves exactly one compatible passing work vector
when the corresponding term is live. Every reported scalar observation in this
box has positive sign and carries no gadget identifier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Inherited.Site.Programs

/-- Equality of the extracted original guess tuple is exactly agreement at
the numerical copy-stride offsets of the offset-zero birth region. -/
theorem Slab.decodeWork_eq_iff (s : Slab) (copies : ℕ) (work : Fin (copies*s.stride) → Bool)
    (guess : Fin copies → Fin s.guessed → Bool) :
    s.decodeWork copies work = guess ↔
      ∀ (i : Fin copies) (k : Fin s.guessed), extendWork work (i.val*s.stride+k.val) = guess i k := by
  have atGuess (i : Fin copies) (k : Fin s.guessed) :
      s.decodeWork copies work i k = extendWork work (i.val*s.stride+k.val) := by
    have kfit : k.val < s.stride := by
      have h := s.fineFits
      have h' := k.isLt
      simp only [Slab.stride, Slab.orig, bottomStride]
      omega
    let p := finProdFinEquiv (i,(⟨k.val,kfit⟩ : Fin s.stride))
    have ix : p.val = i.val*s.stride+k.val := by dsimp [p, finProdFinEquiv]; ac_rfl
    rw [←ix, extendWork, dite_eq_left p.isLt]
    rfl
  constructor
  · intro h i k
    exact (atGuess i k).symm.trans (congrFun (congrFun h i) k)
  · intro h
    exact funext fun i => funext fun k => (atGuess i k).trans (h i k)

end Packing.BottomReports

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited Diagonal.CellEntries
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ w : {u : N.Site // cell u = v}, Rule N w.val)
variable (copies capFine capReport : ℕ) (hf : GridBoxes.stride N cell v ≤ capFine)
    (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "s" => slab (H := H) (src := src) (dst := dst) N cell position width owner siteID edgeID portID v rules capFine capReport hf hc
local notation "state" => born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules copies capFine capReport
local notation "box" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport
local notation "slice₀" => scalarSlice (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v copies
local notation "fine₀" => scalarFine N cell position pack width owner lane aligned edgeID portID channelID groupID v copies
local notation "select₀" => selectedUses N cell siteID edgeID portID v rules
local notation "pass₀" => finePass N cell edgeID portID v rules
local notation "pad" => publicPad N cell position pack width owner channelID groupID v

variable (input : Fin (incoming (BottomRepeat.wide
  (grouped (src := src) (dst := dst) (H := H) N cell position width owner) copies) v) → Bool)

/-- All compatible physical observations of the weighted box, including a
canonical work vector when the designated term fails. The compatibility
predicate refers only to the original independent digits. -/
noncomputable def weightedTagRead {Param Gadget : Type*} (tag : Entry Param Gadget) (number : Gadget ↪ ℕ)
    (guess : Fin copies → Fin (guessedSize N cell v) → Bool)
    (live : tag ≠ 0 ↔ (∀ i, pad (slice₀ input i)) ∧ ∀ i, pass₀ (guess i) (fine₀ input i))
    (empty : (counters tag).2 = 0) :
    Site.TagRead state input (fun work => ∀ (i : Fin copies) (k : Fin (s).guessed),
      Site.Programs.extendWork work (i.val*(s).stride+k.val) = guess i k) tag number := by
  let uses := fun (g : Fin copies → Fin (s).guessed → Bool) i => select₀ (g i) (fine₀ input i)
  let E := (s).dynamicGuessEquiv copies (fine₀ input) (slice₀ input) uses
  have decode : (s).decodeWork copies (E guess).val = guess := E.symm_apply_apply guess
  let obs := List.replicate (copies*(box).length) ((false,none) : Bool × Option ℕ)
  refine ⟨(E guess).val, obs, ((s).decodeWork_eq_iff copies _ _).mp decode, ?_, ?_⟩
  · intro work os agree
    have gEq := ((s).decodeWork_eq_iff copies _ _).mpr agree
    have accepted := weighted_acceptance N cell position pack width owner lane aligned siteID edgeID portID
      channelID groupID v rules copies capFine capReport hf hc input work
    constructor
    · intro seen
      have pass := congrArg Option.isSome seen
      obtain ⟨checked,padding,guards⟩ := accepted.mp pass
      let w : {w // (s).DynamicChecks copies (fine₀ input) (slice₀ input) uses w} := ⟨work, checked⟩
      have orig : E.symm w = guess := gEq
      have eqWork : work = (E guess).val :=
        congrArg Subtype.val ((E.apply_symm_apply w).symm.trans (congrArg E orig))
      rw [gEq] at guards
      have value := weighted_observations N cell position pack width owner lane aligned siteID edgeID portID
        channelID groupID v rules copies capFine capReport (bits work input) pass
      exact ⟨live.mpr ⟨padding,guards⟩, eqWork, Option.some.inj (seen.symm.trans value)⟩
    · rintro ⟨alive,rfl,rfl⟩
      obtain ⟨padding,guards⟩ := live.mp alive
      apply weighted_observations N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      apply accepted.mpr
      rw [decode]
      exact ⟨(E guess).property,padding,guards⟩
  · intro _ g
    simp only [obs, List.filterMap_replicate_of_none (show Prod.snd ((false,none) : Bool × Option ℕ) = none from rfl),
      List.count_nil, empty, Finsupp.zero_apply]

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end
end
end
