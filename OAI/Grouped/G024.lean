module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G020
public import OAI.Grouped.G021
public import OAI.Grouped.G006
public import OAI.Grouped.G009
public import OAI.Grouped.G013
public import OAI.Compact.P051
public import OAI.Grouped.G019
public import OAI.Grouped.G018
public import OAI.Compact.P015
public import OAI.Grouped.G016
public import OAI.Fused.B0234
public import OAI.Grouped.G015
public import OAI.Grouped.G014
public import OAI.Grouped.G010
public import OAI.Fused.B0104
public import OAI.Fused.B0292x1
public import OAI.Fused.B0293x0
public import OAI.Compact.P027
public import OAI.Compact.P032
public import OAI.Compact.P064
public import OAI.Compact.P044

@[expose] public section

-- CLEAN MODULE OAI.Fused.B0301x2
section


-- SOURCE OAI.Computability.BorderVNP.CellPacketTypedInitializer
section
/-! # The placed cell's physical packet and original site tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellSparse CellSparse.Packet.Source

/-- Numerical source addresses and typed placed records of one private macro call. -/
structure Placed (Site : Type) where
  /-- Number of local private wires. -/
  privateWires : ℕ
  /-- Original and public box descriptions in ordinal order. -/
  boxes : List (Box Site)
  /-- Compact repetition and wiring records. -/
  rows : List Record
  /-- Address vectors for reported multiplicities. -/
  reports : List (List ℕ)
  /-- Physical address of the received one-copy description for each original site. -/
  slot : Site → ℕ
  /-- Public width of the private length header. -/
  headerWidth : ℕ
  /-- Original private factors and relative wire positions at a site. -/
  factors : Site → List Factor
  /-- First public geometry word consumed by this cell. -/
  publicBase : ℕ
  /-- First three-word source descriptor for this cell. -/
  descriptorBase : ℕ
  /-- First external input word. -/
  externalBase : ℕ
  /-- First unpacked scratch word. -/
  scratchBase : ℕ
  /-- First output burst word. -/
  burstBase : ℕ
  /-- External input bits in private stack order. -/
  external : List Bool

/-- The typed private directory determined by the one-copy descriptions and public schedule. -/
def Placed.directory {Site : Type} (p : Placed Site) : CellSparse.Directory :=
  ⟨p.boxes.map (CellSparse.Packet.Source.factors p.factors),p.rows,p.reports⟩

/-- Compact parts of the placed cell in generator order. -/
def Placed.parts {Site : Type} (p : Placed Site) : List (CellSparse.Packet.Source.Part Site) :=
  plan p.privateWires p.boxes p.rows p.reports

/-- The physical initializer reads public words contiguously and original boxes at
their delivery slot, independently of the copy counts in the private directory. -/
def Placed.task {Site : Type} (p : Placed Site) : Task where
  descriptorBase := p.descriptorBase
  externalBase := p.externalBase
  scratchBase := p.scratchBase
  burstBase := p.burstBase
  chunks := chunks p.slot p.headerWidth p.factors p.publicBase p.parts
  external := p.external

/-- The payload emitted for this placed cell is its actual sparse private generator input. -/
theorem Placed.payload {Site : Type} (p : Placed Site) :
    p.task.payload = CellSparse.Packet.input p.directory p.privateWires p.external := by
  have eq := packet_bits p.slot p.headerWidth p.factors p.privateWires p.boxes p.rows p.reports p.publicBase
  change RationalHitting.StackLanguage.codeWord _ ++ p.external = RationalHitting.StackLanguage.codeWord _ ++ _
  exact congrArg (fun xs => RationalHitting.StackLanguage.codeWord xs ++ p.external) eq

/-- Instantiate the actual initializer from its public memory image, private source
deliveries and local external assignment. The private generator data is produced by
the RAM program and is not part of the input memory conditions. -/
theorem Placed.initialize {Site : Type} {w : ℕ} (p : Placed Site)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (regs : p.task.Registers s) (room : p.task.Room w) (description : ℕ)
    (rows : WordsAt (readings m) p.descriptorBase (descriptors p.task.chunks))
    (words : WordsAt (readings m) p.publicBase (p.parts.flatMap Part.publicBuffer))
    (sent : ∀ j, Part.original j ∈ p.parts → Delivered (description := description) (readings m)
      (p.slot j) p.headerWidth (p.factors j))
    (bodyRoom : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description)
    (bodyFits : ∀ j, (boxBody (p.factors j)).length < 2^p.headerWidth)
    (external : CompactWrite.Source m p.externalBase p.external) :
    BoundedRun pub macros initializer s m (p.task.cost w) (fun z =>
      z.reg 5 = p.burstBase ∧
      z.reg 15 = (CompactFrame.pack w (CellSparse.Packet.input p.directory p.privateWires p.external)).length ∧
      z.mem = readings (p.task.image m)) := by
  have input : p.task.Stored m :=
    ⟨rows,chunks_stored (readings m) p.slot p.headerWidth p.factors p.parts p.publicBase sent bodyRoom bodyFits words,
      external⟩
  apply (initializer_run pub macros p.task s m regs input room).mono le_rfl
  rintro z ⟨base,count,mem⟩
  exact ⟨base,by simpa only [Task.burst,p.payload] using count,mem⟩

/-- At the returned address and count, the original opaque tables occur in the exact
private-program packet read by the finite-width native call instruction. -/
theorem Placed.previous {Site : Type} {w : ℕ} (p : Placed Site) {s : Bank w} {m m' : Memory w}
    (base : readings s 5 = p.burstBase)
    (count : readings s 15 = (CompactFrame.pack w (CellSparse.Packet.input p.directory p.privateWires p.external)).length)
    (mem : readings m' = readings (p.task.image m)) :
    TeamRAM.previous m' (.burst (s 5).val (s 15).val) =
      CompactFrame.pack w (CellSparse.Packet.input p.directory p.privateWires p.external) := by
  have eq : p.task.burst w = _ := congrArg (CompactFrame.pack w) p.payload
  rw [←eq]
  exact initializer_burst p.task base (count.trans (congrArg List.length eq.symm)) mem

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketSupplementalTyped
section
/-! # Combining public geometry records with original-site supplemental checks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement

open VPVNP.BurstRAM CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketEncode (packet)


variable {Site : Type}

/-- The compact typed counts used by the fixed prepass. -/
def measured (geomBase : ℕ) (geom extra : List Record) : Data :=
  ⟨geomBase,geom.length,(geom.flatMap record).length,extra.length,(extra.flatMap record).length⟩

/-- Geometry-supplied header words and one-copy boxes, ending before the record count. -/
def prefixParts (p : Placed Site) : List (CellSparse.Packet.Source.Part Site) :=
  .publicWords [p.privateWires,p.boxes.length] :: p.boxes.map boxPart

/-- The fixed prefix keeps the same raw descriptor addresses when the number of
private supplemental rows varies. -/
def prefixChunks (p : Placed Site) : List Chunk :=
  chunks p.slot p.headerWidth p.factors p.publicBase (prefixParts p)

/-- The four native source intervals for the combined record count, ordinary rows,
supplemental rows and public report words, in private generator order. -/
def tailChunks (l : Layout) (p : Placed Site) (geomBase : ℕ) (extra : List Record) : List Chunk :=
  [.words l.merged [p.rows.length+extra.length],
   .words (geomBase+1) (p.rows.flatMap record),.words l.supplement (extra.flatMap record),
   .words (geomBase+1+(p.rows.flatMap record).length) (fieldList vector p.reports)]

/-- The initializer ABI stays fixed. Only the four reserved final source intervals
change after the true sidecar measurements become available. -/
def task (l : Layout) (p : Placed Site) (geomBase : ℕ) (extra : List Record) : Task :=
  {p.task with chunks := prefixChunks p ++ tailChunks l p geomBase extra}

/-- The actual four descriptors emitted by the native arithmetic routine select
the required typed data intervals. -/
theorem tail_descriptors (l : Layout) (p : Placed Site) (geomBase : ℕ) (extra : List Record)
    (reports : l.reportWords = (fieldList vector p.reports).length) :
    CellPacket.descriptors (tailChunks l p geomBase extra) = descriptors l (measured geomBase p.rows extra) := by
  simp [CellPacket.descriptors,tailChunks,Chunk.descriptor,descriptors,measured,reports]

/-- The complete spliced argument is the exact typed private program with all
site-dependent checks after the geometry records. In particular the true merged
record count is encoded even when the sidecar has variable length. -/
theorem payload_eq (l : Layout) (p : Placed Site) (geomBase : ℕ) (extra : List Record) :
    (task l p geomBase extra).payload =
      CellSparse.Packet.input {p.directory with records := p.rows++extra} p.privateWires p.external := by
  apply congrArg (fun xs => RationalHitting.StackLanguage.codeWord xs ++ p.external)
  change ((prefixChunks p ++ tailChunks l p geomBase extra).flatMap Chunk.bits) = _
  rw [List.flatMap_append,prefixChunks,chunks_bits]
  simp only [prefixParts,List.flatMap_cons,Part.denote,box_parts,tailChunks,List.flatMap_nil,List.append_nil,Chunk.bits]
  simp only [←frame_append,CellSparse.Packet.bits,CellSparse.Packet.words,fieldList,Placed.directory,
    List.length_append,List.flatMap_append,List.length_map,List.cons_append,List.nil_append,List.append_assoc]
  rfl

end RoutingISA.CellPacket.Supplement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketInitializerCost
section
/-! # Sparse resource bounds for the physical private-cell initializer

The geometry contributes one machine word per public field. Each original site
contributes its length header and a single bounded description, independently of
the number of times the private macro refers to it. The external assignment
contributes one bit per wire. These quantities bound the native ticks, scratch
addresses, and physical words passed to the private call.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellSparse CellSparse.Packet.Source RationalHitting.StackLanguage

variable {Site : Type} {w : ℕ}

/-- Public word scans, descriptor visits, original descriptions (including their header),
and the actual number of external inputs, in the schedule of a placed cell. -/
def Placed.units (p : Placed Site) (w description : ℕ) : ℕ :=
  (w+1)*((p.parts.flatMap Part.publicBuffer).length+p.parts.length+1) +
    (description+1)*(privateKeys p.parts).length + p.external.length

/-- In the concrete plan there are two fixed public blocks and one part per box ordinal.
Only original-site box ordinals contribute private descriptions. -/
theorem Placed.units_plan (p : Placed Site) (w description : ℕ) :
    p.units w description =
      (w+1)*((p.parts.flatMap Part.publicBuffer).length+p.boxes.length+3) +
        (description+1)*(p.boxes.filterMap Sum.getRight?).length + p.external.length := by
  have h : p.parts.length = p.boxes.length+2 := by simp [Placed.parts,plan]
  have k := privateKeys_plan p.privateWires p.boxes p.rows p.reports
  change privateKeys p.parts = p.boxes.filterMap Sum.getRight? at k
  rw [Placed.units,h,k]
  ring

/-- The encoded sparse packet itself, before the external bank and enclosing field markers.
All public scalar magnitudes are bounded by their actual physical word values. -/
theorem Placed.packet_length_le (p : Placed Site) (m : Memory w) (description : ℕ)
    (room : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description)
    (words : WordsAt (readings m) p.publicBase (p.parts.flatMap Part.publicBuffer)) :
    p.task.packet.length ≤
      (2*w+2)*(p.parts.flatMap Part.publicBuffer).length + description*(privateKeys p.parts).length :=
  chunks_bits_length_le m p.slot p.headerWidth description p.factors p.parts p.publicBase room words

/-- The same estimate on the generator's actual typed input packet. -/
theorem Placed.typed_packet_length_le (p : Placed Site) (m : Memory w) (description : ℕ)
    (room : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description)
    (words : WordsAt (readings m) p.publicBase (p.parts.flatMap Part.publicBuffer)) :
    (CellSparse.Packet.bits p.directory p.privateWires).length ≤
      (2*w+2)*(p.parts.flatMap Part.publicBuffer).length + description*(privateKeys p.parts).length := by
  have eq : p.task.packet = CellSparse.Packet.bits p.directory p.privateWires :=
    packet_bits p.slot p.headerWidth p.factors p.privateWires p.boxes p.rows p.reports p.publicBase
  rw [←eq]
  exact p.packet_length_le m description room words

/-- The actual native initializer fits 300 ticks per sparse resource unit. -/
theorem Placed.cost_le (p : Placed Site) (m : Memory w) (description : ℕ)
    (room : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description)
    (words : WordsAt (readings m) p.publicBase (p.parts.flatMap Part.publicBuffer)) :
    p.task.cost w ≤ 300*p.units w description := by
  have packetBound := p.packet_length_le m description room words
  have work := chunks_work_total_le p.slot p.headerWidth description w p.factors p.parts p.publicBase room
  have n : p.task.chunks.length = p.parts.length := chunks_length p.slot p.headerWidth p.factors p.parts p.publicBase
  change (p.task.chunks.map (Chunk.work w)).sum ≤ _ at work
  have f := finishCost_le p.task.packet p.external
  change chunksCost w p.task.chunks + finishCost p.task.packet p.external ≤ _
  rw [chunksCost_eq,n]
  unfold Placed.units
  nlinarith only [work, f, packetBound, Nat.zero_le (w*(p.parts.flatMap Part.publicBuffer).length),
    Nat.zero_le (w*p.parts.length), Nat.zero_le (description*(privateKeys p.parts).length)]

/-- One scratch word holds one enclosing-field or external bit. -/
theorem Placed.scratch_length_le (p : Placed Site) (m : Memory w) (description : ℕ)
    (room : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description)
    (words : WordsAt (readings m) p.publicBase (p.parts.flatMap Part.publicBuffer)) :
    p.task.payload.length ≤ 4*p.units w description := by
  have packetBound := p.packet_length_le m description room words
  change (codeWord p.task.packet ++ p.external).length ≤ _
  rw [List.length_append,codeWord_length]
  unfold Placed.units
  nlinarith only [packetBound, Nat.zero_le (w*p.parts.length), Nat.zero_le (description*(privateKeys p.parts).length)]

/-- The burst occupies the quotient of the framed payload size by machine width, plus
one final word containing its terminator and padding. -/
theorem Placed.burst_length_le (p : Placed Site) (m : Memory w) (description : ℕ) (hw : 0 < w)
    (room : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description)
    (words : WordsAt (readings m) p.publicBase (p.parts.flatMap Part.publicBuffer)) :
    (p.task.burst w).length ≤ (8*p.units w description)/w+1 := by
  have size := p.scratch_length_le m description room words
  rw [Task.burst, CompactFrame.length_pack, ← CompactFrame.wordCount, CompactFrame.wordCount_terminator hw]
  exact Nat.succ_le_succ (Nat.div_le_div_right (by omega))

/-- Publicly reserved scratch and burst intervals imply the exact room assumptions of the
physical initializer, uniformly over all private descriptions of the stated size. -/
theorem Placed.room_of_reservation (p : Placed Site) (m : Memory w) (description : ℕ) (hw : 0 < w)
    (body : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description)
    (words : WordsAt (readings m) p.publicBase (p.parts.flatMap Part.publicBuffer))
    (chunkEnd : ∀ c ∈ p.task.chunks, c.endSource ≤ p.scratchBase)
    (tableEnd : p.descriptorBase+3*p.parts.length ≤ p.scratchBase)
    (externalApart : CompactWrite.Disjoint p.externalBase p.external.length p.scratchBase (4*p.units w description))
    (burstApart : CompactWrite.Disjoint p.scratchBase (4*p.units w description) p.burstBase ((8*p.units w description)/w+1))
    (sourceFit : p.externalBase+p.external.length < 2^w)
    (scratchFit : p.scratchBase+4*p.units w description < 2^w)
    (burstFit : p.burstBase+((8*p.units w description)/w+1) ≤ 2^w)
    (countFit : (8*p.units w description)/w+1 < 2^w) : p.task.Room w := by
  have scratch := p.scratch_length_le m description body words
  have burst := p.burst_length_le m description hw body words
  have n : p.task.chunks.length = p.parts.length := chunks_length p.slot p.headerWidth p.factors p.parts p.publicBase
  refine ⟨hw,chunkEnd,?_,?_,?_,sourceFit,?_,?_,burst.trans_lt countFit⟩
  · rw [n]; exact tableEnd
  · change p.externalBase+p.external.length ≤ p.scratchBase ∨ p.scratchBase+p.task.payload.length ≤ p.externalBase
    rcases externalApart with h | h <;> omega
  · change p.scratchBase+p.task.payload.length ≤ p.burstBase ∨ p.burstBase+(p.task.burst w).length ≤ p.scratchBase
    rcases burstApart with h | h <;> omega
  · change p.scratchBase+p.task.payload.length < 2^w; omega
  · change p.burstBase+(p.task.burst w).length ≤ 2^w; omega

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketSupplementalMemory
section
/-! # The patched descriptor image and the true spliced cell input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement

open VPVNP.BurstRAM DiagonalResidueRAM Packing.Directory.ISA CellSparse CellSparse.Packet

variable {w : ℕ} {Site : Type}

/-- Addresses outside both the merged count and the four reserved triples. -/
def Outside (l : Layout) (a : ℕ) : Prop := a ≠ l.merged ∧ (a < l.tail ∨ l.tail+12 ≤ a)

/-- The native count and descriptor prepass has no other memory effects. -/
theorem image_outside (l : Layout) (d : Data) (m : Memory w) {a : ℕ} (outside : Outside l a) :
    image l d m a = m a := by
  rw [image,putWords_outside,Function.update_of_ne outside.1]
  simpa [descriptors] using outside.2

/-- The actual native descriptor stores read back as natural values when all
declared addresses and counts fit the physical words. -/
theorem descriptor_read (l : Layout) (d : Data) (m : Memory w)
    (fit : ∀ x ∈ descriptors l d, x < 2^w) :
    WordsAt (readings (image l d m)) l.tail (descriptors l d) := by
  intro i
  change (putWords _ l.tail ((descriptors l d).map (DiagonalResidueRAM.word w)) (l.tail+i.val)).val = _
  have k : i.val < ((descriptors l d).map (DiagonalResidueRAM.word w)).length := by simpa only [List.length_map] using i.isLt
  have read := congrArg Fin.val (putWords_read (Function.update m l.merged (DiagonalResidueRAM.word w (d.geomCount+d.suppCount)))
    l.tail ((descriptors l d).map (DiagonalResidueRAM.word w)) ⟨i.val,k⟩)
  change (putWords _ _ _ (l.tail+i.val)).val = (((descriptors l d).map (DiagonalResidueRAM.word w))[i.val]).val at read
  simpa only [List.getElem_map,word_val _ _ (fit _ (List.getElem_mem i.isLt))] using read

/-- Scalar and address registers loaded by the prepass suffice for the descriptor
representability proof, even though the supplemental word count depends on the sidecars. -/
theorem descriptors_fit (l : Layout) (d : Data) (s : Bank w) (m : Memory w) (input : Input l d s m)
    (baseFit : d.geomBase+1+d.geomWords < 2^w) (hw : 0 < w) :
    ∀ x ∈ descriptors l d, x < 2^w := by
  have merged := input.merged.symm.trans_lt (s 5).isLt
  have extra := input.source.symm.trans_lt (s 3).isLt
  have words := input.suppWords.symm.trans_lt (m (l.counters+1)).isLt
  have report := input.report.symm.trans_lt (s 6).isLt
  have one : 1 < 2^w := Nat.one_lt_pow hw.ne' (by decide)
  intro x hx
  simp only [descriptors,List.mem_cons,List.not_mem_nil,or_false] at hx
  omega

theorem append_words {mem : ℕ → ℕ} {a : ℕ} {xs ys : List ℕ}
    (hx : WordsAt mem a xs) (hy : WordsAt mem (a+xs.length) ys) : WordsAt mem a (xs++ys) := by
  intro i
  by_cases left : i.val < xs.length
  · simpa only [List.getElem_append_left left] using hx ⟨i.val,left⟩
  · have bound : i.val-xs.length < ys.length := by have h := i.isLt; simp only [List.length_append] at h; omega
    have h := hy ⟨i.val-xs.length,bound⟩
    simp only [List.getElem_append_right (by omega : xs.length ≤ i.val)]
    simpa only [show a+xs.length+(i.val-xs.length)=a+i.val by omega] using h

private theorem keepWords (l : Layout) (d : Data) (m : Memory w) (a : ℕ) (xs : List ℕ)
    (src : WordsAt (readings m) a xs) (away : ∀ i < xs.length, Outside l (a+i)) :
    WordsAt (readings (image l d m)) a xs := by
  intro i
  change (image l d m (a+i.val)).val = _
  rw [image_outside l d m (away _ i.isLt)]
  exact src i

private theorem keepChunk (l : Layout) (d : Data) (m : Memory w) (c : Chunk)
    (h : c.Stored (readings m)) (away : ∀ a, c.base ≤ a → a < c.endSource → Outside l a) :
    c.Stored (readings (image l d m)) := by
  cases c with
  | words a xs =>
    exact keepWords l d m a xs h (fun i hi => away (a+i) (Nat.le_add_right ..) (Nat.add_lt_add_left hi _))
  | box a H bs =>
    change ∀ j, a ≤ j → j < a+H+bs.length → Outside l j at away
    refine ⟨h.1,fun i => ?_, fun i => ?_⟩
    · change (image l d m (a+i.val)).val = _
      rw [image_outside l d m (away (a+i.val) (Nat.le_add_right ..) (by have := i.isLt; omega))]
      exact h.2.1 i
    · change (image l d m (a+H+i.val)).val = _
      rw [image_outside l d m (away (a+H+i.val) (by omega) (Nat.add_lt_add_left i.isLt _))]
      exact h.2.2 i

/-- The physical post-prepass memory satisfies the initializer input for the
merged typed directory. Public geometry and the true supplemental producer supply
separate word banks, and the count and four triples come from actual prepass stores. -/
theorem stored (p : Placed Site) (l : Layout) (base : ℕ) (extra : List Record) (m : Memory w)
    (report : l.reportWords = (fieldList vector p.reports).length)
    (endPrefix : p.descriptorBase+(CellPacket.descriptors (prefixChunks p)).length = l.tail)
    (prefixRows : WordsAt (readings m) p.descriptorBase (CellPacket.descriptors (prefixChunks p)))
    (boxes : ∀ c ∈ prefixChunks p, c.Stored (readings m))
    (geom : WordsAt (readings m) base (fieldList record p.rows++fieldList vector p.reports))
    (supp : WordsAt (readings m) l.supplement (extra.flatMap record))
    (external : CompactWrite.Source m p.externalBase p.external)
    (prefixAway : ∀ i < (CellPacket.descriptors (prefixChunks p)).length, Outside l (p.descriptorBase+i))
    (boxAway : ∀ c ∈ prefixChunks p, ∀ a, c.base ≤ a → a < c.endSource → Outside l a)
    (geomAway : ∀ i < (fieldList record p.rows++fieldList vector p.reports).length, Outside l (base+i))
    (suppAway : ∀ i < (extra.flatMap record).length, Outside l (l.supplement+i))
    (extAway : ∀ i < p.external.length, Outside l (p.externalBase+i))
    (countApart : l.merged < l.tail ∨ l.tail+12 ≤ l.merged)
    (countFit : p.rows.length+extra.length < 2^w)
    (descFit : ∀ x ∈ descriptors l (measured base p.rows extra), x < 2^w) :
    (task l p base extra).Stored (image l (measured base p.rows extra) m) := by
  let d := measured base p.rows extra
  let mt := image l d m
  have gs := keepWords l d m base _ geom geomAway
  have gs' : WordsAt (readings mt) base ([p.rows.length] ++
      ((p.rows.flatMap record)++fieldList vector p.reports)) := gs
  have ts : WordsAt (readings mt) (base+1) ((p.rows.flatMap record)++fieldList vector p.reports) := gs'.right
  have use := keepWords l d m _ _ supp suppAway
  have merge : (image l d m l.merged).val = p.rows.length+extra.length := by
    rw [image,putWords_outside,Function.update_self,word_val]
    · rfl
    · exact countFit
    · simpa [descriptors] using countApart
  constructor
  · change WordsAt (readings mt) p.descriptorBase
      ((prefixChunks p ++ tailChunks l p base extra).flatMap Chunk.descriptor)
    rw [List.flatMap_append]
    apply append_words (keepWords l d m _ _ prefixRows prefixAway)
    change WordsAt (readings mt) (p.descriptorBase+(CellPacket.descriptors (prefixChunks p)).length) (CellPacket.descriptors (tailChunks l p base extra))
    rw [endPrefix,tail_descriptors l p base extra report]
    exact descriptor_read l d m descFit
  · intro c hc
    change c ∈ prefixChunks p ++ tailChunks l p base extra at hc
    rcases List.mem_append.mp hc with hp | ht
    · exact keepChunk l d m c (boxes c hp) (boxAway c hp)
    · simp only [tailChunks,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · change WordsAt (readings mt) l.merged [p.rows.length+extra.length]
        intro i
        change (image l d m (l.merged+i.val)).val = [p.rows.length+extra.length][i.val]
        simp [merge]
      · exact ts.left
      · exact use
      · exact ts.right
  · intro i hi
    change (image l d m (p.externalBase+i)).val = _
    rw [image_outside l d m (extAway i hi)]
    exact external i hi

end RoutingISA.CellPacket.Supplement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketSupplementalBatchMemory
section
/-! # Memory used by the supplemental record prepass over owned cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement.Batch

open VPVNP.BurstRAM Packing.Directory.ISA DiagonalResidueRAM

/-- A single owned cell's geometry and two private sidecar counters. -/
structure Cell where
  /-- Four control words and the tail address derived from the task directory. -/
  layout : Layout
  /-- Measurements of the real private and public record streams. -/
  data : Data

/-- Addresses read before changing the four descriptors and the merged count. -/
def Cell.sources (c : Cell) (tasks controls i : ℕ) : List ℕ :=
  [tasks+7*i+1,controls+4*i,controls+4*i+1,controls+4*i+2,controls+4*i+3,
    c.layout.tail+1,c.layout.tail+2,c.data.geomBase,c.layout.counters,c.layout.counters+1]

/-- The existing seven-word task row gives the exclusive descriptor endpoint. The four
local controls and the original geometry and sidecar counters supply the remaining words. -/
structure Stored {w : ℕ} (c : Cell) (tasks controls i : ℕ) (m : Memory w) : Prop where
  tailEnd : readings m (tasks+7*i+1) = c.layout.tail+12
  source : readings m (controls+4*i) = c.layout.supplement
  counters : readings m (controls+4*i+1) = c.layout.counters
  merged : readings m (controls+4*i+2) = c.layout.merged
  report : readings m (controls+4*i+3) = c.layout.reportWords
  base : readings m (c.layout.tail+1) = c.data.geomBase
  tailLen : readings m (c.layout.tail+2) = 1+c.data.geomWords+c.layout.reportWords
  geomCount : readings m c.data.geomBase = c.data.geomCount
  suppCount : readings m c.layout.counters = c.data.suppCount
  suppWords : readings m (c.layout.counters+1) = c.data.suppWords

/-- Bounds of the arithmetic operations in the fixed per-cell code. -/
structure Room (c : Cell) (w : ℕ) : Prop where
  tail : c.layout.tail+12 < 2^w
  counters : c.layout.counters+1 < 2^w
  base : c.data.geomBase+1+c.data.geomWords < 2^w
  count : c.data.geomCount+c.data.suppCount < 2^w

/-- The address belongs to neither of this cell's two output regions. -/
def Cell.Outside (c : Cell) (addr : ℕ) : Prop :=
  Supplement.Outside c.layout addr

/-- Chronological effects of the owned-cell prepass, including every descriptor store. -/
def written {w : ℕ} (m : Memory w) (cells : ℕ → Cell) : ℕ → Memory w
  | 0 => m
  | i+1 => Supplement.image (cells i).layout (cells i).data (written m cells i)

/-- The scan leaves a physical word intact throughout every interval of cells whose
descriptor and count writes avoid it. -/
theorem preserve {w i j : ℕ} (m : Memory w) (cells : ℕ → Cell) (ij : i ≤ j) (addr : ℕ)
    (outside : ∀ k, i ≤ k → k < j → (cells k).Outside addr) :
    written m cells j addr = written m cells i addr := by
  induction j with
  | zero => have := Nat.eq_zero_of_le_zero ij; subst i; rfl
  | succ j ih =>
    by_cases done : i = j+1
    · rw [done]
    · rw [written,Supplement.image_outside _ _ _ (outside j (by omega) (by omega))]
      exact ih (by omega) fun k hk hj => outside k hk (by omega)

/-- A later owned cell reads the original producers when every earlier descriptor and
merged-count write avoids its ten source addresses. -/
theorem stored_prefix {w tasks controls i : ℕ} (m : Memory w) (cells : ℕ → Cell)
    (init : Stored (cells i) tasks controls i m)
    (separated : ∀ k < i, ∀ addr ∈ (cells i).sources tasks controls i, (cells k).Outside addr) :
    Stored (cells i) tasks controls i (written m cells i) := by
  have keep (addr : ℕ) (h : addr ∈ (cells i).sources tasks controls i) :
      readings (written m cells i) addr = readings m addr :=
    congrArg Fin.val (preserve m cells (i := 0) (Nat.zero_le _) addr (fun k _ hk => separated k hk addr h))
  constructor <;> rw [keep _ (by simp [Cell.sources])] <;> first
    | exact init.tailEnd | exact init.source | exact init.counters | exact init.merged | exact init.report
    | exact init.base | exact init.tailLen | exact init.geomCount | exact init.suppCount | exact init.suppWords

/-- The four actual triples of any owned cell survive the rest of the prepass when
later descriptor and count writes are disjoint from this cell's descriptor interval. -/
theorem descriptor_at {w i count : ℕ} (m : Memory w) (cells : ℕ → Cell) (hi : i < count)
    (j : Fin (Supplement.descriptors (cells i).layout (cells i).data).length)
    (apart : ∀ k, i < k → k < count → (cells k).Outside ((cells i).layout.tail+j.val)) :
    written m cells count ((cells i).layout.tail+j.val) =
      word w (Supplement.descriptors (cells i).layout (cells i).data)[j] := by
  rw [preserve m cells (i := i+1) hi _ (fun k hk hc => apart k hk hc),written,Supplement.image,
    putWords_read _ _ _ ⟨j.val,by simpa only [List.length_map] using j.isLt⟩]
  simp

/-- Read the actual merged public and private count at the end of the batch. -/
theorem merged_at {w i count : ℕ} (m : Memory w) (cells : ℕ → Cell) (hi : i < count)
    (self : (cells i).layout.merged < (cells i).layout.tail ∨
      (cells i).layout.tail+12 ≤ (cells i).layout.merged)
    (apart : ∀ k, i < k → k < count → (cells k).Outside (cells i).layout.merged) :
    written m cells count (cells i).layout.merged = word w ((cells i).data.geomCount+(cells i).data.suppCount) := by
  rw [preserve m cells (i := i+1) hi _ (fun k hk hc => apart k hk hc),written,Supplement.image,
    putWords_outside _ _ _ _ (by simpa only [List.length_map,Supplement.descriptors,
      List.length_cons,List.length_nil] using self),Function.update_self]

end RoutingISA.CellPacket.Supplement.Batch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketSupplementalCost
section
/-! # Sparse resource bounds with true sidecar-dependent use-check records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement

open VPVNP.BurstRAM CellSparse CellSparse.Packet CellSparse.Packet.Source RationalHitting.StackLanguage

variable {w : ℕ} {Site : Type}

/-- Each physical integer word contributes at most a word-width factor. Each
opaque body is scanned just once together with its one length header. -/
def chunkUnits (w : ℕ) : Chunk → ℕ
  | .words _ xs => (w+1)*(xs.length+1)
  | .box _ H bs => H+bs.length+1

private theorem chunk_work (w : ℕ) (c : Chunk) : c.work w = 60*chunkUnits w c := by
  cases c <;> simp [Chunk.work,chunkUnits]
  ring

private theorem source_length (m : Memory w) (c : Chunk) (src : c.Stored (readings m)) :
    c.bits.length ≤ 2*chunkUnits w c := by
  cases c with
  | box a H bs => simp only [Chunk.bits,chunkUnits]; omega
  | words a xs =>
    have bound (x : ℕ) (hx : x ∈ xs) : x < 2^w := by
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
      exact (src ⟨i,hi⟩).symm.trans_lt (m (a+i)).isLt
    have h := CellPacketEncode.packet_length_le xs bound
    change (CellPacketEncode.packet xs).length ≤ 2*((w+1)*(xs.length+1))
    nlinarith

private theorem totals (m : Memory w) (cs : List Chunk) (src : ∀ c ∈ cs, c.Stored (readings m)) :
    (cs.flatMap Chunk.bits).length ≤ 2*(cs.map (chunkUnits w)).sum ∧
      cs.length ≤ (cs.map (chunkUnits w)).sum ∧
      (cs.map (Chunk.work w)).sum = 60*(cs.map (chunkUnits w)).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨length,count,work⟩ := ih fun b h => src b (List.mem_cons_of_mem _ h)
    have head := source_length m c (src c List.mem_cons_self)
    have pos : 0 < chunkUnits w c := by cases c <;> simp [chunkUnits]
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,List.length_cons,chunk_work w c,work]
    omega

/-- Resource units of the revised packet, including four tail descriptors and the
supplemental words actually produced from the original descriptions. -/
def units (p : Placed Site) (extra : List Record) (w description : ℕ) :=
  p.units w description + (w+1)*(3+(extra.flatMap record).length)

private theorem parts_units (p : Placed Site) (ps : List (CellSparse.Packet.Source.Part Site))
    (base description : ℕ) (room : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description) :
    ((chunks p.slot p.headerWidth p.factors base ps).map (chunkUnits w)).sum ≤
      (w+1)*((ps.flatMap Part.publicBuffer).length+ps.length)+(description+1)*(privateKeys ps).length := by
  induction ps generalizing base with
  | nil => simp [chunks,privateKeys]
  | cons a ps ih =>
    cases a with
    | publicWords xs =>
      have h := ih (base+xs.length)
      simp only [chunks,List.map_cons,List.sum_cons,chunkUnits,List.flatMap_cons,Part.publicBuffer,
        List.length_append,List.length_cons,privateKeys,List.filterMap_cons_none] at h ⊢
      linarith
    | original j =>
      have h := ih base
      have key : (privateKeys (Part.original j::ps)).length = (privateKeys ps).length+1 := rfl
      rw [key]
      simp only [chunks,List.map_cons,List.sum_cons,chunkUnits,List.flatMap_cons,Part.publicBuffer,
        List.nil_append,List.length_cons] at h ⊢
      nlinarith only [h,room j,Nat.zero_le w]

private theorem revised_units (p : Placed Site) (l : Layout) (base : ℕ) (extra : List Record)
    (description : ℕ) (room : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description) :
    (((task l p base extra).chunks.map (chunkUnits w)).sum+1+(task l p base extra).external.length) ≤
      units p extra w description := by
  have h := parts_units (w := w) p (prefixParts p) p.publicBase description room
  have shape : p.parts = prefixParts p ++ [.publicWords (fieldList record p.rows++fieldList vector p.reports)] := by
    simp [Placed.parts,plan,prefixParts]
  simp only [task,List.map_append,List.sum_append,prefixChunks,tailChunks,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,chunkUnits,List.length_cons,List.length_nil,units,Placed.units,shape,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,Part.publicBuffer,List.append_nil,List.length_append,
    privateKeys,List.filterMap_append,List.filterMap_cons_none,List.filterMap_nil,fieldList] at h ⊢
  change _ + 1 + p.external.length ≤ _
  nlinarith only [h,Nat.zero_le w]

/-- The original bounds on true native initializer ticks, scratch words and
burst words still hold with the additional three descriptors and the dynamically
emitted use-check records. A separate 42-tick fixed arithmetic prepass suffices. -/
theorem limits (p : Placed Site) (l : Layout) (base : ℕ) (extra : List Record)
    (m : Memory w) (description : ℕ) (hw : 0 < w)
    (src : (task l p base extra).Stored m)
    (room : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description) :
    let t := task l p base extra
    let U := units p extra w description
    t.cost w ≤ 300*U ∧ t.payload.length ≤ 4*U ∧ (t.burst w).length ≤ (8*U)/w+1 := by
  intro t U
  have compact := revised_units (w := w) p l base extra description room
  change (t.chunks.map (chunkUnits w)).sum+1+t.external.length ≤ U at compact
  obtain ⟨packet,count,work⟩ := totals m t.chunks src.chunks
  change t.packet.length ≤ _ at packet
  have finish := finishCost_le t.packet t.external
  have length : t.payload.length = 2*t.packet.length+1+t.external.length := by
    simp [Task.payload,envelope,codeWord_length]
  have scratch : t.payload.length ≤ 4*U := by omega
  refine ⟨?_,scratch,?_⟩
  · rw [Task.cost,chunksCost_eq,work]
    omega
  · rw [Task.burst,CompactFrame.length_pack,←CompactFrame.wordCount,CompactFrame.wordCount_terminator hw]
    exact Nat.succ_le_succ (Nat.div_le_div_right (by omega))

end RoutingISA.CellPacket.Supplement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketSupplementalBatch
section
/-! # The native supplemental record prepass over the team's owned task rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement.Batch

open VPVNP.BurstRAM

/-- Read the exclusive descriptor endpoint from the seven-word task table and the
four control scalars from the local owned-cell table. -/
def readRow : Code := .block [
  .constant 44 7,.binary .mul 45 44 43,.binary .add 45 41 45,.constant 44 1,.binary .add 45 45 44,
  .load 46 45,.constant 47 12,.binary .sub 2 46 47,
  .constant 47 4,.binary .mul 45 47 43,.binary .add 45 42 45,
  .load 3 45,.binary .add 45 45 44,.load 4 45,.binary .add 45 45 44,.load 5 45,
  .binary .add 45 45 44,.load 6 45]

/-- Read, patch, then advance to the next owned row. -/
def body : Code := .seq readRow (.seq Supplement.code (.binary .add 43 43 44))

/-- The loop executes precisely once per owned cell, including teams with zero cells. -/
def scan : Code := .seq (.constant 43 0) (.whileLt 43 40 body)

/-- Initialize the count and two pointers from the genuine current geometry frame.
Control word 11 is read indirectly through the directory pointer in slot 92. -/
def loadDirectory : Code := .block [readFrame 40 62 63 90,readFrame 41 62 63 89,
  readFrame 42 62 63 92,.constant 63 11,.binary .add 62 42 63,.load 42 62]

/-- Public evaluator entry for the sparse supplemental prepass. -/
def entry : Code := .seq loadDirectory scan

/-- Register invariant shared by all loop iterations. -/
def Ready (tasks controls count i : ℕ) (s : Reg → ℕ) : Prop :=
  s 40 = count ∧ s 41 = tasks ∧ s 42 = controls ∧ s 43 = i

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {tasks controls count i : ℕ}

set_option maxRecDepth 3000 in
private theorem readRow_run (s : Bank w) (m : Memory w) (c : Cell) (hi : i < count)
    (h : Ready tasks controls count i (readings s)) (stored : Stored c tasks controls i m)
    (room : Room c w) (taskFit : tasks+7*count ≤ 2^w) (controlFit : controls+4*count ≤ 2^w) :
    ∃ es t, Runs pub mac readRow s m es t m ∧ traceCost es ≤ 18 ∧ Input c.layout c.data t m ∧
      Ready tasks controls count i (readings t) ∧ readings t 44 = 1 := by
  obtain ⟨hc,ht,hp,hi'⟩ := h
  have tail := room.tail
  have positive : w ≠ 0 := by rintro rfl; simp at tail
  have safe : readRow.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [readRow,Code.block,Code.safeReadOnly,Code.evalNat,
      addressOpFits,addressOp,ht,hp,hi']
    have endWord := stored.tailEnd
    omega
  obtain ⟨es,t,run,cost,eq⟩ := readRow.runReadOnly pub mac m s safe
  refine ⟨_,_,run,cost,⟨?_,?_,?_,?_,?_,stored.base,stored.tailLen,stored.geomCount,
    stored.suppCount,stored.suppWords⟩,?_,?_⟩
  all_goals
    simp (config := {decide := true}) [Ready,eq,readRow,Code.block,Code.evalNat,addressOp,
      hc,ht,hp,hi',stored.source]
  · rw [stored.tailEnd]; omega
  · exact stored.counters
  · simpa [Nat.add_assoc] using stored.merged
  · simpa [Nat.add_assoc] using stored.report

private theorem body_run (s : Bank w) (m : Memory w) (c : Cell) (hi : i < count)
    (h : Ready tasks controls count i (readings s)) (stored : Stored c tasks controls i m)
    (room : Room c w) (taskFit : tasks+7*count ≤ 2^w) (controlFit : controls+4*count ≤ 2^w) :
    ∃ es t, Runs pub mac body s m es t (Supplement.image c.layout c.data m) ∧
      traceCost es ≤ 61 ∧ Ready tasks controls count (i+1) (readings t) := by
  obtain ⟨xs,t,r₁,b₁,input,stable,one⟩ := readRow_run (pub := pub) (mac := mac) s m c hi h stored room taskFit controlFit
  obtain ⟨ys,v,mv,r₂,b₂,out⟩ := Supplement.run (pub := pub) (mac := mac) c.layout c.data t m
    input room.tail room.counters room.base room.count
  have same : mv = Supplement.image c.layout c.data m := funext fun j => Fin.ext (congrFun out j)
  subst mv
  have kept (j : Reg) (ok : Supplement.code.keeps j = true) : readings v j = readings t j :=
    congrArg Fin.val (r₂.keepsReg ok)
  have before : Ready tasks controls count i (readings v) :=
    ⟨(kept 40 (by decide)).trans stable.1,(kept 41 (by decide)).trans stable.2.1,
      (kept 42 (by decide)).trans stable.2.2.1,(kept 43 (by decide)).trans stable.2.2.2⟩
  have unit := (kept 44 (by decide)).trans one
  let inc : Code := .binary .add 43 43 44
  have safe : inc.safeReadOnly w (readings pub) (readings (Supplement.image c.layout c.data m)) (readings v) := by
    change readings v 43 + readings v 44 < 2^w
    rw [before.2.2.2,unit]
    have fits : count < 2^w := h.1.symm.trans_lt (s 40).isLt
    omega
  obtain ⟨zs,z,r₃,b₃,final⟩ := inc.runReadOnly pub mac _ v safe
  refine ⟨_,z,r₁.seq (r₂.seq r₃),?_,?_⟩
  · have last : traceCost zs ≤ 1 := b₃
    rw [show traceCost (xs++(ys++zs)) = traceCost xs+traceCost (ys++zs) from VPVNP.RAMBuckets.cost_append ..,
      show traceCost (ys++zs) = traceCost ys+traceCost zs from VPVNP.RAMBuckets.cost_append ..]
    omega
  · obtain ⟨hc,ht,hp,idx⟩ := before
    simp (config := {decide := true}) [Ready,final,inc,Code.evalNat,addressOp,hc,ht,hp,idx,unit]

/-- The native scan computes the chronological memory fold from the initially supplied
rows and numeric address separation. It uses at most 62 ticks per owned cell and two
additional ticks for initialization and the final guard. -/
theorem scan_run (s : Bank w) (m : Memory w) (cells : ℕ → Cell)
    (len : readings s 40 = count) (base : readings s 41 = tasks) (ctrl : readings s 42 = controls)
    (taskFit : tasks+7*count ≤ 2^w) (controlFit : controls+4*count ≤ 2^w)
    (init : ∀ i < count, Stored (cells i) tasks controls i m ∧ Room (cells i) w)
    (apart : ∀ j < count, ∀ k < j, ∀ addr ∈ (cells j).sources tasks controls j, (cells k).Outside addr) :
    ∃ es t, Runs pub mac scan s m es t (written m cells count) ∧ traceCost es ≤ 2+62*count ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧ Ready tasks controls count count (readings t) := by
  let P (i : ℕ) (z : NatState) := Ready tasks controls count i z.reg ∧ z.mem = readings (written m cells i)
  have step (i : ℕ) (hi : i < count) (u : Bank w) (mu : Memory w) (p : P i (.ofWords u mu)) :
      BoundedRun pub mac body u mu 61 (P (i+1)) := by
    have live : mu = written m cells i := funext fun j => Fin.ext (congrFun p.2 j)
    subst mu
    obtain ⟨source,room⟩ := init i hi
    obtain ⟨xs,t,run,cost,ready⟩ := body_run (pub := pub) (mac := mac) u _ (cells i) hi p.1
      (stored_prefix m cells source (apart i hi)) room taskFit controlFit
    exact ⟨_,t,_,run,cost,ready,rfl⟩
  obtain ⟨xs,u,setup,b₁,regs⟩ := (Code.constant 43 0).runReadOnly pub mac m s (Nat.two_pow_pos _)
  have zero : P 0 (.ofWords u m) := by
    refine ⟨?_,rfl⟩
    change Ready tasks controls count 0 (readings u)
    simp (config := {decide := true}) [Ready,regs,Code.evalNat,len,base,ctrl]
  obtain ⟨ys,t,mt,loop,b₂,done⟩ := run_counted_loop pub mac 43 40 body count 61 P
    (fun _ _ h => ⟨h.1.2.2.2,h.1.1⟩) step 0 (Nat.zero_le _) u m zero
  have exactMem : mt = written m cells count := funext fun j => Fin.ext (congrFun done.2 j)
  subst mt
  have full := setup.seq loop
  refine ⟨_,t,full,?_,full.unsigned_events (by decide),done.1⟩
  rw [show traceCost (xs++ys) = traceCost xs+traceCost ys from VPVNP.RAMBuckets.cost_append ..]
  change traceCost xs ≤ 1 at b₁
  omega

/-- The outer frame and its indirect four-word table pointer are fetched by unsigned
native instructions before the owned-cell scan begins. -/
theorem entry_run (s : Bank w) (m : Memory w) (cells : ℕ → Cell)
    (frame : (pub 0).val+92 < 2^w) (pointer : readings m ((pub 0).val+92)+11 < 2^w)
    (len : readings m ((pub 0).val+90) = count) (base : readings m ((pub 0).val+89) = tasks)
    (ctrl : readings m (readings m ((pub 0).val+92)+11) = controls)
    (taskFit : tasks+7*count ≤ 2^w) (controlFit : controls+4*count ≤ 2^w)
    (init : ∀ i < count, Stored (cells i) tasks controls i m ∧ Room (cells i) w)
    (apart : ∀ j < count, ∀ k < j, ∀ addr ∈ (cells j).sources tasks controls j, (cells k).Outside addr) :
    ∃ es t, Runs pub mac entry s m es t (written m cells count) ∧ traceCost es ≤ 17+62*count ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧ Ready tasks controls count count (readings t) := by
  have safe : loadDirectory.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [loadDirectory,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
      addressOpFits,addressOp,readings]
    change (m ((pub 0).val+92)).val+11 < 2^w at pointer
    omega
  obtain ⟨xs,u,first,b₁,eq⟩ := loadDirectory.runReadOnly pub mac m s safe
  have loaded : readings u 40 = count ∧ readings u 41 = tasks ∧ readings u 42 = controls := by
    simp (config := {decide := true}) [eq,loadDirectory,readFrame,Code.block,Code.evalNat,addressOp,
      show readings pub 0 = (pub 0).val from rfl,len,base,ctrl]
  obtain ⟨ys,t,rest,b₂,_,done⟩ := scan_run (pub := pub) (mac := mac) u m cells
    loaded.1 loaded.2.1 loaded.2.2 taskFit controlFit init apart
  have full := first.seq rest
  refine ⟨_,t,full,?_,full.unsigned_events (by decide),done⟩
  rw [show traceCost (xs++ys) = traceCost xs+traceCost ys from VPVNP.RAMBuckets.cost_append ..]
  change traceCost xs ≤ 15 at b₁
  omega

end RoutingISA.CellPacket.Supplement.Batch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketSupplementalBatchTyped
section
/-! # Reading each patched typed initializer from the completed supplemental batch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM

/-- A physical chunk stays readable when every address in its source interval is preserved. -/
theorem Chunk.Stored.congr {c : Chunk} {old new : ℕ → ℕ} (src : c.Stored old)
    (keep : ∀ a, c.base ≤ a → a < c.endSource → new a = old a) : c.Stored new := by
  cases c with
  | words a xs =>
    dsimp only [Chunk.base,Chunk.endSource] at keep
    intro j
    rw [keep _ (Nat.le_add_right ..) (Nat.add_lt_add_left j.isLt a)]
    exact src j
  | box a H xs =>
    dsimp only [Chunk.base,Chunk.endSource] at keep
    refine ⟨src.1,fun j => ?_,fun j => ?_⟩
    · rw [keep _ (Nat.le_add_right ..) (by have := j.isLt; omega)]
      exact src.2.1 j
    · rw [keep _ (by omega) (Nat.add_lt_add_left j.isLt _)]
      exact src.2.2 j

/-- Transfer a typed initializer through a physical memory update preserving the
same source addresses used by the genuine seven-word task scanner. -/
theorem Task.Stored.congr_sources {w table i : ℕ} {t : TypedBatch.Task} {m mt : Memory w}
    (src : t.cell.Stored m) (keep : ∀ a, t.SourceAt table i a → mt a = m a) : t.cell.Stored mt := by
  have value (a : ℕ) (h : t.SourceAt table i a) : readings mt a = readings m a := congrArg Fin.val (keep a h)
  constructor
  · intro j
    have len := j.isLt.trans_eq (descriptors_length t.cell.chunks)
    rw [value _ (.inr (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left len _⟩))]
    exact src.descriptors j
  · intro c hc
    exact (src.chunks c hc).congr (fun a lo hi => value a (.inr (.inr (.inr ⟨c,hc,lo,hi⟩))))
  · intro j hj
    rw [keep _ (.inr (.inr (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩)))]
    exact src.external j hj

namespace Supplement.Batch

open CellSparse CellSparse.Packet

variable {w i count tasks controls : ℕ} {Site : Type}

/-- The five original arrays consumed by the one-cell proof, before any supplemental
writes. Prefix chunks include actual length-delimited private boxes. -/
structure Original (p : Placed Site) (l : Layout) (base : ℕ) (extra : List Record) (m : Memory w) : Prop where
  prefixRows : WordsAt (readings m) p.descriptorBase (CellPacket.descriptors (prefixChunks p))
  boxes : ∀ c ∈ prefixChunks p, c.Stored (readings m)
  geom : WordsAt (readings m) base (fieldList record p.rows++fieldList vector p.reports)
  supp : WordsAt (readings m) l.supplement (extra.flatMap record)
  ext : CompactWrite.Source m p.externalBase p.external

/-- The true prepass needs these original typed source intervals only up to and
including this row's own descriptor patch. -/
def originalSource (p : Placed Site) (l : Layout) (base : ℕ) (extra : List Record) (a : ℕ) : Prop :=
  (p.descriptorBase ≤ a ∧ a < p.descriptorBase+(CellPacket.descriptors (prefixChunks p)).length) ∨
  (∃ c ∈ prefixChunks p, c.base ≤ a ∧ a < c.endSource) ∨
  (base ≤ a ∧ a < base+(fieldList record p.rows++fieldList vector p.reports).length) ∨
  (l.supplement ≤ a ∧ a < l.supplement+(extra.flatMap record).length) ∨
  (p.externalBase ≤ a ∧ a < p.externalBase+p.external.length)

private theorem Stored.desc_fit {c : Cell} {m : Memory w} (row : Stored c tasks controls i m) (room : Room c w) :
    ∀ x ∈ Supplement.descriptors c.layout c.data, x < 2^w := by
  have merged := row.merged.symm.trans_lt (m (controls+4*i+2)).isLt
  have source := row.source.symm.trans_lt (m (controls+4*i)).isLt
  have words := row.suppWords.symm.trans_lt (m (c.layout.counters+1)).isLt
  have reports := row.report.symm.trans_lt (m (controls+4*i+3)).isLt
  have tail := room.tail
  have base := room.base
  intro x hx
  simp only [Supplement.descriptors,List.mem_cons,List.not_mem_nil,or_false] at hx
  omega

/-- The task-table endpoint used by the actual batch loader is exactly twelve words
past the first tail descriptor, as there are four consecutive three-word chunks. -/
theorem tailEnd_of_taskRow (m : Memory w) (p : Placed Site) (l : Layout) (base callRow : ℕ) (extra : List Record)
    (prefixEnd : p.descriptorBase+(CellPacket.descriptors (prefixChunks p)).length = l.tail)
    (row : (⟨Supplement.task l p base extra,callRow⟩ : TypedBatch.Task).Stored m tasks i) :
    readings m (tasks+7*i+1) = l.tail+12 := by
  have value := row.2.1
  change readings m (tasks+7*i+1) = p.descriptorBase+3*(prefixChunks p++tailChunks l p base extra).length at value
  rw [CellPacket.descriptors_length] at prefixEnd
  rw [List.length_append,show (tailChunks l p base extra).length = 4 from rfl] at value
  omega

/-- All seven scalar fields of a typed task are still present after the supplemental
prepass, even though the descriptors to which they point have been rewritten. -/
theorem task_row (m : Memory w) (cells : ℕ → Cell) (t : TypedBatch.Task)
    (row : t.Stored m tasks i) (apart : ∀ k < count, ∀ j < 7, (cells k).Outside (tasks+7*i+j)) :
    t.Stored (written m cells count) tasks i := by
  have keep (j : ℕ) (hj : j < 7) : written m cells count (tasks+7*i+j) = m (tasks+7*i+j) :=
    preserve m cells (i := 0) (Nat.zero_le _) _ fun k _ hk => apart k hk j hj
  unfold TypedBatch.Task.Stored
  simp only [show written m cells count (tasks+7*i) = m (tasks+7*i) from keep 0 (by decide),
    keep 1 (by decide),keep 2 (by decide),keep 3 (by decide),keep 4 (by decide),keep 5 (by decide),keep 6 (by decide)]
  exact row

set_option maxRecDepth 2000 in
/-- The actual typed initializer for an owned cell can read its merged argument in the
completed batch. Before its patch all original inputs are protected. Afterward the
seven-word task's reads, including the new merged count and descriptors, are protected. -/
theorem typed_stored (m : Memory w) (cells : ℕ → Cell) (hi : i < count) (p : Placed Site)
    (base callRow : ℕ) (extra : List Record) (measures : (cells i).data = measured base p.rows extra)
    (report : (cells i).layout.reportWords = (fieldList vector p.reports).length)
    (endPrefix : p.descriptorBase+(CellPacket.descriptors (prefixChunks p)).length = (cells i).layout.tail)
    (row : Stored (cells i) tasks controls i m) (room : Room (cells i) w)
    (original : Original p (cells i).layout base extra m)
    (self : (cells i).layout.merged < (cells i).layout.tail ∨ (cells i).layout.tail+12 ≤ (cells i).layout.merged)
    (early : ∀ k ≤ i, ∀ a, originalSource p (cells i).layout base extra a → (cells k).Outside a)
    (later : ∀ k, i < k → k < count → ∀ a,
      (⟨Supplement.task (cells i).layout p base extra,callRow⟩ : TypedBatch.Task).SourceAt tasks i a →
        (cells k).Outside a) :
    (Supplement.task (cells i).layout p base extra).Stored (written m cells count) := by
  let l := (cells i).layout
  let t : TypedBatch.Task := ⟨Supplement.task l p base extra,callRow⟩
  have keep (a : ℕ) (h : originalSource p l base extra a) : written m cells i a = m a :=
    preserve m cells (i := 0) (Nat.zero_le _) a fun k _ hk => early k hk.le a h
  have take (a : ℕ) (xs : List ℕ) (before : WordsAt (readings m) a xs)
      (included : ∀ b, a ≤ b → b < a+xs.length → originalSource p l base extra b) :
      WordsAt (readings (written m cells i)) a xs := by
    intro j
    change (written m cells i (a+j.val)).val = _
    rw [keep _ (included _ (Nat.le_add_right ..) (Nat.add_lt_add_left j.isLt _))]
    exact before j
  have pref := take _ _ original.prefixRows fun _ lo up => Or.inl ⟨lo,up⟩
  have geo := take _ _ original.geom fun _ lo up => Or.inr (.inr (.inl ⟨lo,up⟩))
  have supp := take _ _ original.supp fun _ lo up => Or.inr (.inr (.inr (.inl ⟨lo,up⟩)))
  have boxes (c : Chunk) (hc : c ∈ prefixChunks p) : c.Stored (readings (written m cells i)) :=
    Chunk.Stored.congr (original.boxes c hc) fun a lo up => congrArg Fin.val (keep a (.inr (.inl ⟨c,hc,lo,up⟩)))
  have ext : CompactWrite.Source (written m cells i) p.externalBase p.external := by
    intro j hj
    rw [keep _ (.inr (.inr (.inr (.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩))))]
    exact original.ext j hj
  have countFit : p.rows.length+extra.length < 2^w := by
    have sumFit := room.count
    rw [measures] at sumFit
    exact sumFit
  have fits : ∀ x ∈ Supplement.descriptors l (measured base p.rows extra), x < 2^w := measures ▸ row.desc_fit room
  have now : t.cell.Stored (written m cells (i+1)) := by
    rw [written,measures]
    exact Supplement.stored p l base extra _ report endPrefix pref boxes geo supp ext
      (fun j hj => early i le_rfl _ (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩))
      (fun c hc a lo up => early i le_rfl a (.inr (.inl ⟨c,hc,lo,up⟩)))
      (fun j hj => early i le_rfl _ (.inr (.inr (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩))))
      (fun j hj => early i le_rfl _ (.inr (.inr (.inr (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩)))))
      (fun j hj => early i le_rfl _ (.inr (.inr (.inr (.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩)))))
      self countFit fits
  exact now.congr_sources (t := t) fun a ha => preserve m cells (i := i+1) hi a (fun k hk hc => later k hk hc a ha)

end Supplement.Batch
end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Fused.B0313
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMPhysical
section
/-!
# A fixed native reader for every padded residue matrix entry

The advised circuit takes exactly the received binary pins and the team's
unsigned multiplicities. It supplies its own validity tests, offset additions
and field arithmetic. Advice is chosen before any of these inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM RoutingISA ResiduePins ResidueBox ResidueIndex ResidueFourier
open ResidueEntryInput ResidueEntryBudget ResidueEntryField Diagonal ExactQuantumFactoring
open scoped BigOperators Classical

variable {h p idx D d w m pin tally : ℕ} {ι J E K : Type*} [Fintype ι] [Fintype J]
  [Field E] [Field K] [Fintype K] [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- Boolean gates for the padded-pin guards, exponent offset, bit wiring and
the shared field verifier together. All charged dimensions are word lengths
or field-basis ranks, never the cardinality of the matrix index set. -/
def boardBudget (h idx D m pin namedBits fieldGates : ℕ) : ℕ :=
  fieldGates + namedBits * (100*(idx+m+Nat.clog 2 D+1)) + 2*((h+3)*(100*pin+25)) + 2

set_option maxHeartbeats 2000000 in
/-- Count of the actual native accepting paths on two external pin strings and the
serialized natural-valued team subtotals. The right side vanishes for any rejected
pin. A single choice of the polynomial-size advised circuit covers all inputs,
initial scratch and admissible memory placements. -/
theorem exists_physical_entry (BE : Module.Basis (Fin D) (ZMod p) E)
    (BK : Module.Basis (Fin d) (ZMod p) K) (φ : E →ₐ[ZMod p] K)
    (hp : p < 2^w) (q H width s : ℕ) (hq : 0 < q) (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin)
    (hidx : 2*H*q+3*H+q+width+1 < 2^idx) (g : ι → MvPolynomial (Option (Fin h)) E)
    (hdeg : width = (q-1) * ∑ t, (g t).totalDegree) (hfield : width < Fintype.card Kˣ)
    (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    let b := Nat.clog 2 p
    let G := Guess (Fin h) d w b
    let P := Board.Physical h pin tally J
    let I := Input (Fin h) idx D J m d w b
    let h' := Fintype.card (Option (Fin h))
    let dag := gadgetBudget (Fintype.card ι) h' s (q-1).size (Fintype.card Kˣ-1).size idx (Fintype.card J) m
    let T := jointBudget h' idx D d w (Fintype.card J) m dag
    ∃ k ≤ boardBudget h idx D m pin (Fintype.card I) T,
      ∃ C : BooleanTranscript.Circuit (Fin (Fintype.card (P ⊕ G))) k,
        ∀ (W : ℕ) (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8)
          (base advice : ℕ) (state : Bank W) (mem : Memory W),
        gateBase base (Fintype.card P) (Fintype.card G) + k ≤ advice → advice+3*k < 2^W →
        ∀ (row col : Fin ((h+2)*pin) → Bool) (μ : Fin h →₀ ℕ) (δ : J → ℕ),
          Fits H (parameterShift μ) → (∀ i, μ i < 2^tally) →
          (∀ l, δ l < 2^m) → (∀ l, δ l < 2^tally) →
          let codec := boxPinCodec h hβ hH
          let raw := Board.physicalInput (tally := tally) row col μ δ
          (Nat.card (typedPaths (G := G) pub mac base advice C raw state mem) : ZMod p) =
            (codec.decode row).elim 0 fun i => (codec.decode col).elim 0 fun j =>
              weights BE H q hq g (.id E) (parameterShift μ) (∏ l, gadgets l ^ δ l) i j := by
  intro b G P I h' dag T
  obtain ⟨N,hn,hcount⟩ := ResidueEntryVerifier.exists_reader_network (idx := idx) (m := m) BE BK φ hp q H width s
    hq hidx g hdeg hfield hg gadgets
  let A : BooleanNetwork (Fintype.card (P ⊕ G)) 1 := Board.guarded H N
  let C := Transcript.circuit A 0
  refine ⟨A.net.count,?_,C,?_⟩
  · have hb : N.net.count ≤ T := hn
    exact (Board.guarded_count H N).trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right hb _) _) _)
  intro W pub mac base advice state mem hspace hlim row col μ δ hm hu hd ht codec raw
  have hc := typed_count (Q := P) (G := G) pub mac base advice C raw state mem ⟨hspace,hlim⟩
  have cc := congrArg (fun z : ℤ => (z : ZMod p)) hc
  push_cast at cc
  refine cc.trans ?_
  simp only [C, Transcript.circuit_eval]
  have valueAt (y : G → Bool) := Board.guarded_eval hβ hH N row col μ δ hu ht y
  have val' (y : G → Bool) :
      A.eval (Sum.elim raw y ∘ (Fintype.equivFin (P ⊕ G)).symm) 0 =
      (codec.decode row).elim false fun i => (codec.decode col).elim false fun j =>
        N.eval (number (Sum.elim (encodeQuery idx H m i.2.val (parameterShift μ) j.2.val i.1 j.1 δ) y)) 0 := valueAt y
  simp_rw [val']
  cases er : codec.decode row with
  | none => simp
  | some i =>
    cases ec : codec.decode col with
    | none => simp
    | some j =>
      simp only [Option.elim_some]
      refine Eq.trans ?_ (hcount i j (parameterShift μ) hm δ hd)
      exact Finset.sum_congr (Finset.ext (fun _ => by simp)) (fun _ _ => rfl)

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMSources
section
/-!
# Addressing actual literal and tally inputs of the native reader

The query operands may lie in three separated physical regions: the row
pin, the column pin, and the team's unsigned coordinate/gadget tallies.
Only polynomially many bit source addresses are stored. The literal advice
may be delivered strided, one bit per processor, before the native pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM RoutingISA ResidueEntryInput

variable {h pin tally w : ℕ} {J : Type*} [Fintype J]

/-- The actual shared source address of each query wire. The tally bank holds
parameter counts first and then numbered gadget counts. -/
noncomputable def sourceAddress (row col tallies : ℕ) : Board.Physical h pin tally J → ℕ
  | .inl (side,j) => (if side then col else row)+j.val
  | .inr (.inl i,j) => tallies+i.val*tally+j.val
  | .inr (.inr l,j) => tallies+(h+(Fintype.equivFin J l).val)*tally+j.val

/-- Every operand in the gather list reads its prescribed bit directly from
one of the two delivered pin fields or the contiguous native tally output. -/
theorem sourceAddress_value (m : Memory w) (row col tallies : ℕ)
    (r c : Fin ((h+2)*pin) → Bool) (μ : Fin h → ℕ) (δ : J → ℕ)
    (hr : ∀ j, m (row+j.val) = wordBit w (r j))
    (hc : ∀ j, m (col+j.val) = wordBit w (c j))
    (hm : ∀ (i : Fin h) (j : Fin tally), m (tallies+i.val*tally+j.val) = wordBit w ((μ i).testBit j.val))
    (hd : ∀ (l : J) (j : Fin tally),
      m (tallies+(h+(Fintype.equivFin J l).val)*tally+j.val) = wordBit w ((δ l).testBit j.val)) :
    ∀ i : Fin (Fintype.card (Board.Physical h pin tally J)),
      m (sourceAddress row col tallies ((Fintype.equivFin _).symm i)) =
        wordBit w (number (Board.physicalInput r c μ δ) i) := by
  intro i
  obtain ⟨a,rfl⟩ := (Fintype.equivFin (Board.Physical h pin tally J)).surjective i
  simp only [number,Function.comp_apply,Equiv.symm_apply_apply]
  rcases a with ⟨s,j⟩ | ⟨i | l,j⟩
  · cases s
    · exact hr j
    · exact hc j
  · exact hm i j
  · exact hd l j

private theorem bits_at (m : Memory w) (p : ℕ) (bs : List Bool)
    (h : ∀ i : Fin bs.length, (m (p+i.val)).val = (bs[i.val]).toNat) :
    DiagonalTallyBits.BitsAt m p bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    exact ⟨h ⟨0,by simp⟩,ih (p+1) (fun i => by
      have h' := h ⟨i.val+1,by simp⟩
      simpa [Nat.add_assoc,Nat.add_comm 1] using h')⟩

/-- The packing contract follows from the actual chronological binary words
in the dense array, including at a word boundary. -/
theorem wordsAt_of_flat (m : Memory w) (p : ℕ) (xs : List (List Bool))
    (h : ∀ i : Fin xs.flatten.length, (m (p+i.val)).val = (xs.flatten[i.val]).toNat) :
    DiagonalTallyBits.WordsAt m p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    refine ⟨bits_at m p b ?_,ih (p+b.length) ?_⟩
    · intro i
      have hb := h ⟨i.val,by simp; omega⟩
      simpa [List.getElem_append_left i.isLt] using hb
    · intro i
      have hb := h ⟨b.length+i.val,by simp only [List.flatten_cons,List.length_append]; omega⟩
      simpa [Nat.add_assoc,List.getElem_append_right] using hb

/-- The literal-copy kernel's exact memory image supplies the native pack's
entire advised prefix. Extra bits beyond that prefix can carry the pin test. -/
theorem wordsAt_of_delivered (f : BroadcastFrame) (a : AdviceLayout)
    (original after : Memory w) (xs : List (List Bool)) (hlen : xs.flatten.length ≤ a.count)
    (image : readings after = a.copied f (readings original) a.count)
    (physical : ∀ i : Fin xs.flatten.length,
      (original (a.src f i.val)).val = (xs.flatten[i.val]).toNat) :
    DiagonalTallyBits.WordsAt after a.dst xs := by
  apply wordsAt_of_flat
  intro i
  exact (congrFun image (a.dst+i.val)).trans
    ((a.copied_at f (readings original) (i.isLt.trans_le hlen)).trans (physical i))

/-- The exact bit length of the advised payload at physical word width. -/
theorem payloadBits_length {u v k : ℕ} (base start : ℕ)
    (c : BooleanTranscript.Circuit (Fin u ⊕ Fin v) k) (src : Fin u → ℕ) :
    ((payload w base start c src).map BurstRAM.wordBits).flatten.length = (6+3*k+u)*w := by
  let data := payload w base start c src
  have all (xs : List (Word w)) : (xs.map BurstRAM.wordBits).flatten.length = xs.length*w := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [BurstRAM.wordBits,ih,Nat.add_mul,Nat.add_comm]
  exact (all data).trans (congrArg (·*w) (payload_length base start c src))

/-- Polynomial overhead for both staging and evaluation in the complete fixed
instruction table. -/
theorem staged_ticks_le {u v k w B : ℕ} (hu : u ≤ B) (hv : v ≤ B) (hk : k ≤ B) (hw : w ≤ B) :
    prepareTicks u k w + ticks k v ≤ 128*(B+1)^2 := by
  have hp := DiagonalTallyBits.ticks_le (6+3*k+u) w
  have scale := Nat.mul_le_mul (show 8*(6+3*k+u) ≤ 8*(6+4*B) by omega) (Nat.add_le_add_right hw 1)
  unfold prepareTicks ticks
  nlinarith

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueReaderRates
section
/-!
# A uniform resource bound for the residue reader

The input dimensions and logarithmic widths may vary with the branch, the
characteristic and the field. Maximizing over the finite box of such
parameters turns the individual polynomial estimates into one global
polynomial that serves all readers. The public board takes two padded pins
and unsigned parameter and gadget tallies.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueRates

open VPVNP ResidueEntryBudget ResidueIndex DiagonalResidueRAM

/-- Numerical inputs to the board reader. The nine small inputs are the chart
dimension, chart gate count, gadget count, multiplicity width, padded pin width,
tally width, two finite-field ranks, and native word width. The five possibly
large inputs are the characteristic, extraction power, radius, interpolation
interval and interpolation field cardinality. -/
structure ReaderSizes where
  /-- Number of affine branch coordinates and chart equations. -/
  h : ℕ
  /-- Gate bound for each cleared equation. -/
  chartSize : ℕ
  /-- Number of entries in the multiplicative coefficient table. -/
  labels : ℕ
  /-- Binary exponent width for a coefficient-table entry. -/
  multiplicity : ℕ
  /-- Bits in one field of a padded row or column address. -/
  pin : ℕ
  /-- Binary width of a received unsigned team tally. -/
  tally : ℕ
  /-- Prime-field dimension of the branch constants. -/
  groundRank : ℕ
  /-- Prime-field dimension of the interpolation extension. -/
  gridRank : ℕ
  /-- Word width of the native advice loader. -/
  word : ℕ
  /-- Prime characteristic of the finite fields. -/
  p : ℕ
  /-- Selected Cartier extraction power. -/
  q : ℕ
  /-- Radius of the signed Laurent test box. -/
  H : ℕ
  /-- Degree interval of the powered chart product. -/
  width : ℕ
  /-- Cardinality of the interpolation field. -/
  gridCard : ℕ

/-- Named query wires of the shared residue matrix verifier. -/
def ReaderSizes.namedBits (x : ReaderSizes) :=
  queryWidth (x.h+1) (workWidth x.q x.H x.width) x.groundRank x.labels x.multiplicity

/-- Independent binary guesses of the finite grid and threshold counter. -/
def ReaderSizes.guessBits (x : ReaderSizes) :=
  guessWidth (x.h+1) x.gridRank (Nat.clog 2 x.p+1) (Nat.clog 2 x.p)

/-- Actual board addresses for the two pins and the serialized tally words. -/
def ReaderSizes.publicBits (x : ReaderSizes) :=
  2*((x.h+2)*x.pin)+(x.h+x.labels)*x.tally

/-- Gate bound for the native board, including its input decoder. -/
def ReaderSizes.boardGates (x : ReaderSizes) :=
  let h := x.h+1
  let idx := workWidth x.q x.H x.width
  let dag := gadgetBudget x.h h x.chartSize (x.q-1).size (x.gridCard-1-1).size idx x.labels x.multiplicity
  let gates := jointBudget h idx x.groundRank x.gridRank (Nat.clog 2 x.p+1) x.labels x.multiplicity dag
  boardBudget x.h idx x.groundRank x.multiplicity x.pin (x.namedBits+x.guessBits) gates

/-- Public board inputs, private guesses, actual gates, packed literal bits
and native time, charged together for a circuit with k gates. -/
def ReaderSizes.stagedCharge (x : ReaderSizes) (k : ℕ) :=
  let advice := (6+3*k+x.publicBits)*x.word
  let time := 128*(x.publicBits+x.guessBits+k+x.word+1)^2
  x.namedBits+x.guessBits+k+x.publicBits+advice+time

/-- Full worst-case cost for a single physical matrix-entry program. -/
def readerCharge (x : ReaderSizes) := x.stagedCharge x.boardGates

theorem stagedCharge_le {x : ReaderSizes} {k : ℕ} (hk : k ≤ x.boardGates) :
    x.stagedCharge k ≤ readerCharge x := by
  dsimp only [readerCharge, ReaderSizes.stagedCharge]
  gcongr

private abbrev InputBox (M : ℕ) := (Fin 9 → Fin (M+1)) × (Fin 5 → Fin (2^M+1))

private def sizesOfBox {M : ℕ} (x : InputBox M) : ReaderSizes :=
  ⟨x.1 0,x.1 1,x.1 2,x.1 3,x.1 4,x.1 5,x.1 6,x.1 7,x.1 8,x.2 0,x.2 1,x.2 2,x.2 3,x.2 4⟩

private theorem pred_bits_le {n M : ℕ} (h : n ≤ 2^M) : (n-1).size ≤ M := by
  apply Nat.size_le.mpr
  have := pow_pos (by decide : 0 < 2) M
  omega

private theorem boxCharge_polynomial (f : ∀ n, InputBox n) :
    PolynomiallyBounded (fun n => readerCharge (sizesOfBox (f n))) := by
  let small (j : Fin 9) (n : ℕ) := ((f n).1 j).val
  let large (j : Fin 5) (n : ℕ) := ((f n).2 j).val
  have sm (j) : PolynomiallyBounded (small j) := PolynomiallyBounded.id.of_le
    (fun n => Nat.le_of_lt_succ ((f n).1 j).isLt)
  have big (j) (n) : large j n ≤ 2^n := Nat.le_of_lt_succ ((f n).2 j).isLt
  have lg (j) : PolynomiallyBounded (fun n => Nat.clog 2 (large j n)) :=
    PolynomiallyBounded.id.of_le fun n => Nat.clog_le_of_le_pow (big j n)
  let c := PolynomiallyBounded.const
  have h := (sm 0).add (c 1)
  have idx := polynomiallyBounded_workWidth (lg 1) (lg 2) (lg 3)
  have b := lg 0
  have w := b.add (c 1)
  have named := polynomiallyBounded_queryWidth h idx (sm 6) (sm 2) (sm 3)
  have guess := polynomiallyBounded_guessWidth h (sm 7) w b
  have qbits := PolynomiallyBounded.id.of_le (fun n => pred_bits_le (big 1 n))
  have gridbits := PolynomiallyBounded.id.of_le (fun n =>
    (Nat.size_le_size (Nat.sub_le (large 4 n-1) 1)).trans (pred_bits_le (big 4 n)))
  have dag := polynomiallyBounded_gadgetBudget (sm 0) h (sm 1) qbits gridbits idx (sm 2) (sm 3)
  have gates := polynomiallyBounded_jointBudget h idx (sm 6) (sm 7) w (sm 2) (sm 3) dag
  have routing := (named.add guess).mul ((c 100).mul (((idx.add (sm 3)).add (sm 6).clog).add (c 1)))
  have guard := (c 2).mul (((sm 0).add (c 3)).mul (((c 100).mul (sm 4)).add (c 25)))
  have board := ((gates.add routing).add guard).add (c 2)
  have publicBits := ((c 2).mul (((sm 0).add (c 2)).mul (sm 4))).add (((sm 0).add (sm 2)).mul (sm 5))
  have advice := (((c 6).add ((c 3).mul board)).add publicBits).mul (sm 8)
  have time := (c 128).mul (((((publicBits.add guess).add board).add (sm 8)).add (c 1)).pow 2)
  exact ((((named.add guess).add board).add publicBits).add advice).add time

/-- One absolute polynomial bounds all resource terms of every actual board
reader whose dimensions and logarithmic inputs lie under the stated ceiling. -/
theorem uniform_reader_charge :
    ∃ A C : ℕ, ∀ (x : ReaderSizes) (M : ℕ),
      x.h ≤ M → x.chartSize ≤ M → x.labels ≤ M → x.multiplicity ≤ M →
      x.pin ≤ M → x.tally ≤ M → x.groundRank ≤ M → x.gridRank ≤ M → x.word ≤ M →
      x.p ≤ 2^M → x.q ≤ 2^M → x.H ≤ 2^M → x.width ≤ 2^M → x.gridCard ≤ 2^M →
      readerCharge x ≤ A*(M+1)^C := by
  classical
  have best (M : ℕ) : ∃ a : InputBox M, ∀ b : InputBox M, readerCharge (sizesOfBox b) ≤
      readerCharge (sizesOfBox a) := by
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (fun a : InputBox M => readerCharge (sizesOfBox a))
      Finset.univ_nonempty
    exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩
  choose f hf using best
  obtain ⟨A,C,h⟩ := (boxCharge_polynomial f).exists_global_bound
  refine ⟨A,C,?_⟩
  intro x M hh hs hl hm hpin ht hD hd hW hp hq hH hw hN
  let i (n) (h : n ≤ M) : Fin (M+1) := ⟨n,Nat.lt_succ_of_le h⟩
  let j (n) (h : n ≤ 2^M) : Fin (2^M+1) := ⟨n,Nat.lt_succ_of_le h⟩
  let a : InputBox M := (![i _ hh,i _ hs,i _ hl,i _ hm,i _ hpin,i _ ht,i _ hD,i _ hd,i _ hW],
    ![j _ hp,j _ hq,j _ hH,j _ hw,j _ hN])
  exact (hf M a).trans (h M)

end ResidueRates

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMRealization
section
/-!
# The staged native residue-entry routine over the ground field

Choose an interpolation extension and its one bounded circuit before the pin
pair and all monomial multiplicities. The physical input then consists of
delivered literal bits, the two independent pin intervals and the unsigned
tally interval. No polynomial evaluator or shared-memory circuit frame is
assumed as a primitive.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM RoutingISA ResidueEntryInput ResiduePins ResidueBox ResidueIndex ResidueFourier
open ResidueEntryBudget Diagonal
open scoped BigOperators Classical

variable {w h pin tally p m D k : ℕ} {J Q G : Type*} [Fintype J] [Fintype Q] [Fintype G]

/-- For the same named query, packing the delivered literals and gathering
each input wire produces precisely the native cardinal obtained with the
already-initialized operands. -/
theorem staged_typed_card (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (mem : Memory w) (base start dense : ℕ) (src : Fin (Fintype.card Q) → ℕ)
    (C : BooleanTranscript.Circuit (Fin (Fintype.card (Q ⊕ G))) k) (x : Q → Bool)
    (L : Layout base start dense src (Fintype.card G) k w) (hpub : (pub 0).val+30 < 2^w)
    (hframe : packFrame pub mem dense start (6+3*k+Fintype.card Q))
    (hbits : DiagonalTallyBits.WordsAt mem dense
      ((payload w base start (typedCircuit Q G C) src).map BurstRAM.wordBits))
    (hsrc : ∀ i, mem (src i) = wordBit w (number x i)) :
    Nat.card (StagedPaths pub mac s mem) = Nat.card (typedPaths pub mac base (start+6) C x s mem) := by
  let T := typedCircuit Q G C
  let x' := number x
  have hv := L.valuation
  have hp := L.packed
  have fit : (frame base (start+6) T).fits w := ⟨hv.trans (Nat.le_add_right _ _),by
    change start+6+3*k < _; omega⟩
  have hw := staged_count pub mac s mem base start dense src T x' L hpub hframe hbits hsrc
  have hc := native_count pub mac base (start+6) T x'
    (initialBank s (frame base (start+6) T)) (initialMemory mem base (start+6) T x') fit
    (initialBank_loaded ..) (initialMemory_query _ _ _ _ _ (by unfold gateBase at hv; omega))
    (initialMemory_advice mem base (start+6) T x')
  exact_mod_cast hw.trans hc.symm

variable {E ι : Type*} [Fintype ι] [Field E] [Fact p.Prime] [Algebra (ZMod p) E]

/-- The actual native code, executed on physical sources, realizes one
padded matrix entry for all monomial indices and all initial scratch. -/
def StagedEntries (G : Type*) [Fintype G] (BE : Module.Basis (Fin D) (ZMod p) E)
    (q H : ℕ) (hq : 0 < q) (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin)
    (g : ι → MvPolynomial (Option (Fin h)) E) (gadgets : J → E) (m tally : ℕ)
    (C : BooleanTranscript.Circuit (Fin (Fintype.card (Board.Physical h pin tally J ⊕ G))) k) : Prop :=
  let P := Board.Physical h pin tally J
  let codec := boxPinCodec h hβ hH
  ∀ (W : ℕ) (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (s : Bank W) (mem : Memory W)
    (base start dense row col tallies : ℕ),
    let src : Fin (Fintype.card P) → ℕ := sourceAddress row col tallies ∘ (Fintype.equivFin P).symm
    Layout base start dense src (Fintype.card G) k W → (pub 0).val+30 < 2^W →
    packFrame pub mem dense start (6+3*k+Fintype.card P) →
    DiagonalTallyBits.WordsAt mem dense ((payload W base start (typedCircuit P G C) src).map BurstRAM.wordBits) →
    ∀ (r c : Fin ((h+2)*pin) → Bool) (μ : Fin h →₀ ℕ) (δ : J → ℕ),
      (∀ j, mem (row+j.val) = wordBit W (r j)) → (∀ j, mem (col+j.val) = wordBit W (c j)) →
      (∀ (i : Fin h) (j : Fin tally), mem (tallies+i.val*tally+j.val) = wordBit W ((μ i).testBit j.val)) →
      (∀ (l : J) (j : Fin tally), mem (tallies+(h+(Fintype.equivFin J l).val)*tally+j.val) =
        wordBit W ((δ l).testBit j.val)) →
      Fits H (parameterShift μ) → (∀ i, μ i < 2^tally) → (∀ l, δ l < 2^m) → (∀ l, δ l < 2^tally) →
      (Nat.card (StagedPaths pub mac s mem) : ZMod p) =
        (codec.decode r).elim 0 fun i => (codec.decode c).elim 0 fun j =>
          weights BE H q hq g (.id E) (parameterShift μ) (∏ l, gadgets l ^ δ l) i j

set_option maxHeartbeats 2000000 in
/-- Full §10.2–11 matrix-entry realization from the ground-field equations.
The interpolation extension is constructed, the exponents and basis bits are
bounded, and the emitted native reader handles all fields of its query. -/
theorem exists_staged_over_base [Fintype E] [CharP E p]
    (BE : Module.Basis (Fin D) (ZMod p) E) (q H s m tally : ℕ) (hq : 0 < q)
    (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin) (g : ι → MvPolynomial (Option (Fin h)) E)
    (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    let width := (q-1) * ∑ t, (g t).totalDegree
    let idx := workWidth q H width
    let b := Nat.clog 2 p
    let w := b+1
    let h' := Fintype.card (Option (Fin h))
    ∃ N ≤ Fintype.card E * (width+1), width < N-1 ∧
      ∃ d, D ≤ Nat.clog 2 N ∧ d ≤ Nat.clog 2 N ∧ p ≤ N ∧
      ∃ k ≤ boardBudget h idx D m pin (Fintype.card (Input (Fin h) idx D J m d w b))
        (jointBudget h' idx D d w (Fintype.card J) m
          (gadgetBudget (Fintype.card ι) h' s (q-1).size (N-1-1).size idx (Fintype.card J) m)),
      ∃ C, StagedEntries (Guess (Fin h) d w b) BE q H hq hβ hH g gadgets m tally (k := k) C := by
  intro width idx b w h'
  obtain ⟨K,hK,hfin,hAlg,φ,d,BK,hfield,hcard,hD,hd,hpN⟩ := ResidueEntryVerifier.exists_bounded_grid_basis p BE width
  let N := Fintype.card K
  have hs : Fintype.card Kˣ = N-1 := Fintype.card_units K
  have hp : p < 2^w := (ResidueEntryField.dimensions_le BK (Nat.le_pow_clog Nat.one_lt_two N)).2.2
  obtain ⟨k,hk,C,native⟩ := exists_physical_entry (tally := tally) (m := m) (idx := idx) BE BK φ hp q H width s
    hq hβ hH (workWidth_fit q H width) g rfl hfield hg gadgets
  refine ⟨N,hcard,hs ▸ hfield,d,hD,hd,hpN,k,?_,C,?_⟩
  · rw [← hs]; exact hk
  intro W pub mac state mem base start dense row col tallies src L hpub hframe hbits r c μ δ hr hc hm hdg hμ hu hδ hδt
  let raw := Board.physicalInput (tally := tally) r c μ δ
  have hsrc := sourceAddress_value mem row col tallies r c μ δ hr hc hm hdg
  have cc := staged_typed_card pub mac state mem base start dense src C raw L hpub hframe hbits hsrc
  rw [cc]
  exact native W pub mac base (start+6) state mem (L.valuation.trans (Nat.le_add_right _ _))
    (by have := L.packed; omega) r c μ δ hμ hu hδ hδt

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAExtendedFrame
section
/-!
# Installing the second part of the evaluator's scratch frame

The distributed literal stream starts with the residue reader's payload.
The next 81 words, at the physical width, initialize frame positions 31
through 111. The reference column follows in the same stream. This routine
packs only the 81 words, and all other shared words retain their contents.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ExtendedFrame

open VPVNP VPVNP.BurstRAM
open DiagonalTallyBits

/-- Read the delivered bit-bank base, residue payload word count, and machine
width. Compute the suffix address and initialize the ordinary packing ABI. -/
def setup : Code := .block [
  readFrame 48 62 63 28, readFrame 49 62 63 29, readFrame 52 62 63 30,
  .binary .mul 49 49 52, .binary .add 50 48 49, .publicWord 53 0,
  .constant 51 31, .binary .add 53 53 51, .constant 51 81, .constant 63 1]

/-- The fixed instruction fragment installing frame slots 31 through 111. -/
def install : Code := .seq setup pack

/-- The three length-only parameters installed by the preceding ordinary boot. -/
def Loaded (pub : Arg → ℕ) (mem : ℕ → ℕ) (dense entryWords width : ℕ) : Prop :=
  frameField pub mem 28 = dense ∧ frameField pub mem 29 = entryWords ∧ frameField pub mem 30 = width

/-- The dense suffix is in RAM after the entire extended frame. -/
structure Fits (w frame dense entryWords : ℕ) : Prop where
  /-- One sentinel beyond the frame also fits. -/
  frameBound : frame+112 < 2^w
  /-- Actual source and destination do not overlap. -/
  separate : frame+112 ≤ dense
  /-- All 81 machine-word encodings and their end sentinel fit. -/
  inputBound : dense+entryWords*w+81*w < 2^w

private theorem readFrame_safe {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0+f.val < 2^w := by
  simp (config := {decide:=true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits]
  omega

private theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (dense entryWords : ℕ)
    (loaded : Loaded (readings pub) (readings m) dense entryWords w)
    (fit : Fits w (pub 0).val dense entryWords) :
    ∃ es t, Runs pub mac setup s m es t m ∧ traceCost es ≤ setup.slots ∧
      readings t 50 = dense+entryWords*w ∧ readings t 53 = (pub 0).val+31 ∧
      readings t 51 = 81 ∧ readings t 52 = w ∧ readings t 63 = 1 := by
  obtain ⟨h28,h29,h30⟩ := loaded
  have bound : readings pub 0+112 < 2^w := fit.frameBound
  have source := fit.inputBound
  have hw : w ≠ 0 := by rintro rfl; simp at bound
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide:=true}) [setup,Code.block,Code.safeReadOnly,Code.evalNat,readFrame_safe,
      readFrameFixed,addressOp,addressOpFits,h28,h29,h30]
    omega
  obtain ⟨es,t,run,cost,he⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨es,t,run,cost,?_⟩
  rw [he]
  simp (config := {decide:=true}) [setup,Code.block,Code.evalNat,readFrameFixed,addressOp,h28,h29,h30,readings]

/-- Exact scratch image after the fixed-width words have been decoded. -/
def installed {w : ℕ} (m : Memory w) (frame : ℕ) (fields : Fin 81 → Word w) : Memory w :=
  outputMemory m (frame+31) ((List.ofFn fields).map BurstRAM.wordBits)

/-- Every addressed frame word receives its own decoded field. -/
theorem installed_at {w : ℕ} (m : Memory w) (frame : ℕ) (fields : Fin 81 → Word w)
    (i : Fin 81) : installed m frame fields (frame+31+i.val) = fields i := by
  have all := DiagonalResidueRAM.words_after_pack m (frame+31) (List.ofFn fields)
  exact (all ⟨i.val,by simpa only [List.length_ofFn] using i.isLt⟩).trans (by simp only [List.getElem_ofFn])

/-- All addresses outside the new frame preserve their former contents. -/
theorem installed_outside {w : ℕ} (m : Memory w) (frame : ℕ) (fields : Fin 81 → Word w)
    (a : ℕ) (h : a < frame+31 ∨ frame+112 ≤ a) : installed m frame fields a = m a :=
  outputMemory_outside m _ a _ (by simpa [Nat.add_assoc] using h)

/-- Actual native instructions install all 81 scalar fields, preserve the
other words, spend O(w) ticks and take no private guesses or negative signs. -/
theorem install_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (dense entryWords : ℕ) (fields : Fin 81 → Word w)
    (loaded : Loaded (readings pub) (readings m) dense entryWords w)
    (fit : Fits w (pub 0).val dense entryWords)
    (input : WordsAt m (dense+entryWords*w) ((List.ofFn fields).map BurstRAM.wordBits)) :
    ∃ es t, Runs pub mac install s m es t (installed m (pub 0).val fields) ∧
      traceCost es ≤ setup.slots+8*81*(w+1)+8 ∧ ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus := by
  obtain ⟨fs,t,first,cost,h50,h53,h51,h52,h63⟩ := setup_run pub mac s m dense entryWords loaded fit
  let xs := (List.ofFn fields).map BurstRAM.wordBits
  have length : xs.length = 81 := by simp [xs]
  have wordLengths : ∀ b ∈ xs, b.length = w := by
    intro b hb
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
    simp [BurstRAM.wordBits]
  obtain ⟨gs,z,last,trace,_,_,_⟩ := pack_runs pub mac t m xs h50 h53 (h51.trans length.symm) h52
    h63 le_rfl wordLengths (by rw [length]; exact fit.inputBound)
    (by rw [length]; exact fit.frameBound) (Or.inr (by rw [length]; have := fit.separate; omega)) input
  let run : Runs pub mac install s m (fs++gs) z (installed m (pub 0).val fields) := first.seq last
  refine ⟨_,z,run,?_,run.unsigned_events (by decide)⟩
  have len := last.deterministic_cost (by decide)
  have bound := ticks_le 81 w
  have ct := trace.1
  rw [length] at ct
  change RAMBuckets.cost _ (fs++gs) ≤ _
  rw [RAMBuckets.cost_append]
  change traceCost fs + traceCost gs ≤ _
  omega

/-- If the 81-word suffix was placed in the specified processor literals, the
actual advice copy satisfies the input premise of the decoder. -/
theorem suffix_delivered {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout)
    (before after : Memory w) (entryWords : ℕ) (fields : Fin 81 → Word w)
    (image : readings after = a.copied f (readings before) a.count)
    (room : entryWords*w + (((List.ofFn fields).map BurstRAM.wordBits).flatten.length) ≤ a.count)
    (bits : ∀ i : Fin (((List.ofFn fields).map BurstRAM.wordBits).flatten.length),
      (before (a.src f (entryWords*w+i.val))).val =
        (((List.ofFn fields).map BurstRAM.wordBits).flatten[i.val]).toNat) :
    WordsAt after (a.dst+entryWords*w) ((List.ofFn fields).map BurstRAM.wordBits) := by
  apply DiagonalResidueRAM.wordsAt_of_flat
  intro i
  have hi := i.isLt
  change readings after (a.dst+entryWords*w+i.val) = _
  rw [Nat.add_assoc,image,a.copied_at f (readings before) (by omega)]
  exact bits i

end RoutingISA.ExtendedFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPacketWords
section
/-! # Actual packed word banks in the native gathered reference packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA

variable {w d : ℕ}

private theorem word_window {w : ℕ} (mem : Memory w) (base : ℕ)
    (before after : List Bool) (xs : List (List Bool))
    (bits : ∀ j < (before ++ xs.flatten ++ after).length, (mem (base+j)).val =
      ((before ++ xs.flatten ++ after)[j]?.getD false).toNat) :
    DiagonalTallyBits.WordsAt mem (base+before.length) xs := by
  apply DiagonalResidueRAM.wordsAt_of_flat
  intro j
  have hj := j.isLt
  have mid : before.length+j.val < (before ++ xs.flatten).length := by
    simp only [List.length_append]
    omega
  have lt : before.length+j.val < (before ++ xs.flatten ++ after).length := by
    simp only [List.length_append] at mid ⊢
    omega
  have h := bits _ lt
  rw [List.getElem?_append_left mid, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hj, Option.getD_some, ← Nat.add_assoc] at h
  exact h

/-- The contiguous literal packet supplies the exact two decoded word banks and
the trailing reference index, all at their native addresses. -/
theorem ReferencePacket.word_banks (packet : ReferencePacket w d) (mem : Memory w) (dense : ℕ)
    (bitAt : ∀ i < packet.bits.length, (mem (dense+i)).val = (packet.bits[i]?.getD false).toNat) :
    DiagonalTallyBits.WordsAt mem dense (packet.entry.map wordBits) ∧
      DiagonalTallyBits.WordsAt mem (dense+packet.entry.length*w) ((List.ofFn packet.extension).map wordBits) ∧
      ∀ i : Fin d, (mem (dense+packet.offset+i.val)).val = (packet.reference i).toNat := by
  let front := (packet.entry.map wordBits).flatten
  let extension := (List.ofFn packet.extension).map wordBits
  have hfront : front.length = packet.entry.length*w := by
    change (packet.entry.flatMap wordBits).length = _
    simp [List.length_flatMap]
  have split : packet.bits = front ++ extension.flatten ++ List.ofFn packet.reference := by
    simp [ReferencePacket.bits,front,extension,List.flatMap_def]
  constructor
  · have h := word_window mem dense [] (extension.flatten ++ List.ofFn packet.reference) (packet.entry.map wordBits)
    apply (Nat.add_zero dense) ▸ h
    change ∀ i < ([] ++ front ++ (extension.flatten ++ List.ofFn packet.reference)).length, _
    simpa only [List.nil_append,List.append_assoc,split] using bitAt
  constructor
  · rw [← hfront]
    apply word_window mem dense front (List.ofFn packet.reference) extension
    simpa only [split] using bitAt
  · intro i
    have hi : packet.offset+i.val < packet.bits.length := by rw [packet.bits_length]; omega
    have h := bitAt _ hi
    simpa only [packet.reference_at i,Option.getD_some,Nat.add_assoc] using h

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMPathSum
section
/-! # The finite signed sum of staged residue traces used by the enclosing evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BooleanTranscript VPVNP.BurstRAM RoutingISA

variable {w u v k : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
variable (s : Bank w) (mem : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
variable (c : Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
variable (L : Layout base start dense src v k w) (hpub : (pub 0).val+30 < 2^w)
variable (hframe : packFrame pub mem dense start (6+3*k+u))
variable (hbits : DiagonalTallyBits.WordsAt mem dense ((payload w base start c src).map BurstRAM.wordBits))
variable (hsrc : ∀ i, mem (src i) = wordBit w (x i))

/-- The witness equivalence on physical staged memory, preserving one path
for each accepting bit assignment. -/
noncomputable def stagedWitnessEquiv :
    {y : Fin v → Bool // c.eval (Sum.elim x y) = true} ≃ StagedPaths pub mac s mem := by
  classical
  let h := prepare_runs pub mac s mem base start dense src c x L hpub hframe hbits hsrc
  let z := h.choose
  let mz := h.choose_spec.choose
  have hr := h.choose_spec.choose_spec
  have prep : Runs pub mac prepare s mem hr.1.choose z mz := hr.1.choose_spec.1
  have hf : (frame base (start+6) c).fits w := ⟨L.valuation.trans (Nat.le_add_right _ _),by
    change start+6+3*k < _; have := L.packed; omega⟩
  exact (witnessEquiv pub mac base (start+6) c x z mz hf hr.2.1 hr.2.2.1 hr.2.2.2).trans (prefixEquiv prep)

include L hpub hframe hbits hsrc in
/-- All native event histories, including the prefix, form a finite type.
This statement applies even when the verifier has no accepting witnesses. -/
theorem staged_finite : Finite (StagedPaths pub mac s mem) := by
  exact Finite.of_equiv {y : Fin v → Bool // c.eval (Sum.elim x y) = true}
    (stagedWitnessEquiv pub mac s mem base start dense src c x L hpub hframe hbits hsrc)

/-- Signed contribution of a chronological trace. -/
def signedWeight (es : List (TeamRAM.Event w)) : ℤ :=
  (es.map fun e => e.sign.value).prod

/-- A checked positive trace contributes one, including for an empty sequence. -/
theorem TraceOK.signedWeight {es : List (TeamRAM.Event w)} {bs : List Bool} {n : ℕ}
    (h : TraceOK es bs n) : signedWeight es = 1 := by
  have he : ∀ e ∈ es, e.sign = .plus := h.2.2
  unfold DiagonalResidueRAM.signedWeight
  clear h
  induction es with
  | nil => rfl
  | cons a es ih =>
    rw [List.map_cons,List.prod_cons,he a (by simp)]
    exact (one_mul _).trans (ih (fun e he' => he e (by simp [he'])))

include L hpub hframe hbits hsrc in
/-- The signed sum over all actual staged native paths is their cardinality.
The enclosing team may choose its own equivalent finite enumeration. -/
theorem staged_signed_sum [Fintype (StagedPaths pub mac s mem)] :
    (∑ path : StagedPaths pub mac s mem, signedWeight path.val) = (Nat.card (StagedPaths pub mac s mem) : ℤ) := by
  have one (z : StagedPaths pub mac s mem) : signedWeight z.val = 1 := by
    obtain ⟨_,_,h⟩ := staged_trace pub mac s mem base start dense src c x L hpub hframe hbits hsrc z
    exact h.signedWeight
  simp [one,Nat.card_eq_fintype_card]

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueStagedRates
section
/-!
# One uniform bound on the actual staged residue-entry circuit

The binary power cutoff is the one proved on the nonsingular branch.
The advised circuit is chosen before either live pin, the monomial tally,
the coefficient tally and the guess path. Its cost includes physical input
bits, guess bits, Boolean gates, delivered binary literals and native ticks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueRates

open Branch ResidueBox ResidueEntryInput ResidueEntryBudget ResidueIndex
open DiagonalResidueRAM VPVNP

/-- The staged native reader of Lemma 10.1, with one absolute polynomial
resource bound simultaneously over all finite fields, charts and later inputs.
The same preselected Cartier power is used throughout. -/
theorem uniform_staged_reader :
    ∃ A C : ℕ, ∀ {E J : Type*} [Field E] [Fintype E] [Fintype J]
      (p : ℕ) [Fact p.Prime] [CharP E p] [Algebra (ZMod p) E] {D h : ℕ}
      (B : Module.Basis (Fin D) (ZMod p) E) (g : Fin h → MvPolynomial (Option (Fin h)) E)
      (gadgets : J → E) (q L size m tally word M : ℕ) (hq : 0 < q),
      let S := ∑ i, (g i).totalDegree
      let H := radius L S
      let width := (q-1)*S
      let pin := M+6
      h ≤ M → L ≤ 2^M → S ≤ 2^M → Fintype.card E ≤ 2^M →
      size ≤ M → Fintype.card J ≤ M → m ≤ M → tally ≤ M → word ≤ M →
      q ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 →
      (∀ i, circuitSize (g i) ≤ size) →
      ∃ (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin), ∃ N ≤ Fintype.card E*(width+1),
      ∃ d ≤ Nat.clog 2 N, ∃ k,
        let x : ReaderSizes := ⟨h,size,Fintype.card J,m,pin,tally,D,d,word,p,q,H,width,N⟩
        x.stagedCharge k ≤ A*(M+1)^C ∧ ∃ circuit,
          StagedEntries (Guess (Fin h) d (Nat.clog 2 p+1) (Nat.clog 2 p))
            B q H hq hβ hH g gadgets m tally (k := k) circuit := by
  obtain ⟨a,c,select⟩ := uniform_reader_charge
  have bound := (PolynomiallyBounded.const a).mul
    ((polynomiallyBounded_gridBits.add (PolynomiallyBounded.const 1)).pow c)
  obtain ⟨A,C,hAC⟩ := bound.exists_global_bound
  refine ⟨A,C,?_⟩
  intro E J _ _ _ p _ _ _ D h B g gadgets q L size m tally word M hq S H width pin
    hh hL hS hE hsize hlabels hm ht hw hpower hg
  have hD := (ResidueEntryField.dimensions_le B hE).1
  obtain ⟨hβ,hH,-⟩ := chart_bit_bounds (N := 0) hh hL hS hE hD hpower (Nat.zero_le _)
  obtain ⟨N,hN,_,d,_,hd,hp,k,hk,circuit,entry⟩ :=
    exists_staged_over_base B q H size m tally hq hβ hH g hg gadgets
  let x : ReaderSizes := ⟨h,size,Fintype.card J,m,pin,tally,D,d,word,p,q,H,width,N⟩
  have hgate : k ≤ x.boardGates := by
    simpa only [ReaderSizes.boardGates, ReaderSizes.namedBits, ReaderSizes.guessBits,
      queryWidth, guessWidth, x, input_card, Fintype.card_option, Fintype.card_fin] using hk
  obtain ⟨_,_,hqbits,hHbits,hwidth,hNbits,_⟩ := chart_bit_bounds hh hL hS hE hD hpower hN
  have hpin : pin ≤ gridBits M := by dsimp only [pin,gridBits]; omega
  have hM : M ≤ gridBits M := (Nat.le_add_right M 6).trans hpin
  have hn {a} (ha : Nat.clog 2 a ≤ gridBits M) : a ≤ 2^gridBits M :=
    (Nat.le_pow_clog (by decide) a).trans (Nat.pow_le_pow_right (by decide) ha)
  have hq' : Nat.clog 2 q ≤ gridBits M := hqbits.trans (by unfold gridBits; omega)
  have hcharge := select x (gridBits M) (hh.trans hM) (hsize.trans hM) (hlabels.trans hM)
    (hm.trans hM) hpin (ht.trans hM) (hD.trans hM) (hd.trans hNbits) (hw.trans hM)
    (hp.trans (hn hNbits)) (hn hq') (hn hHbits) (hn hwidth) (hn hNbits)
  exact ⟨hβ,hH,N,hN,d,hd,k,(stagedCharge_le hgate).trans (hcharge.trans (hAC M)),circuit,entry⟩

end ResidueRates

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMLead
section
/-! # Team zero executes the residue reader exactly once -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA RoutingISA.Evaluator

variable {w : ℕ}

/-- The word bank after reading team number and initializing the zero comparison operand. -/
def leadBank (pub : Arg → Word w) (s : Bank w) (m : Memory w) : Bank w :=
  Function.update (Function.update (Function.update (Function.update s 62 (pub 0)) 63 0) 59
    (m (pub 0).val)) 58 0

/-- Fixed team-ID reads and checks before either native branch. -/
def leadPrefix (pub : Arg → Word w) (m : Memory w) : List (TeamRAM.Event w) :=
  [tick w,tick w,tick w,Evaluator.branchRead (pub 0).val m,tick w,tick w]

private theorem leadRead {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (s : Bank w) (m : Memory w) :
    let t := Function.update (Function.update (Function.update s 62 (pub 0)) 63 0) 59 (m (pub 0).val)
    Runs pub mac (readFrame 59 62 63 0) s m
      [tick w,tick w,tick w,Evaluator.branchRead (pub 0).val m] t m := by
  intro t
  let b := Function.update s (62 : Reg) (pub 0)
  let c := Function.update b (63 : Reg) 0
  have hp : Runs pub mac (.publicWord 62 0) s m [tick w] b m := Runs.localStep _ rfl rfl
  have hc : Runs pub mac (.constant 63 0) b m [tick w] c m := Runs.localStep _ rfl rfl
  have hadd : Runs pub mac (.binary .add 62 62 63) c m [tick w] c m := by
    apply Runs.localStep _ rfl
    have restore : Function.update c (62 : Reg) (c 62) = c := Function.update_eq_self ..
    simp [Code.atom,BinaryOp.eval,c,b,Function.update] at restore ⊢
  have hget : Runs pub mac (.load 59 62) c m [Evaluator.branchRead (pub 0).val m] t m := by
    simpa [t,c,b,Function.update,Evaluator.branchRead] using Runs.load pub mac 59 62 c m
  exact hp.seq (hc.seq (hadd.seq hget))

/-- Every returning path through the linked lead fragment consists of six
deterministic read/compare ticks and precisely the selected branch. Both
directions preserve the final register bank and memory. -/
theorem lead_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (s : Bank w) (m : Memory w) {es z mz} :
    Runs pub mac leadEntry s m es z mz ↔
      ∃ tail, es = leadPrefix pub m ++ tail ∧
        Runs pub mac (if m (pub 0).val = 0 then stagedReader else .nop) (leadBank pub s m) m tail z mz := by
  let t := Function.update (Function.update (Function.update s (62 : Reg) (pub 0)) 63 0) 59 (m (pub 0).val)
  let z' := leadBank pub s m
  have first := leadRead (pub := pub) (mac := mac) s m
  have second : Runs pub mac (.constant 58 0) t m [tick w] z' m := Runs.localStep _ rfl rfl
  have cmp : z' 59 = z' 58 ↔ m (pub 0).val = 0 := by simp [z',leadBank,Function.update]
  change Runs pub mac (.seq (readFrame 59 62 63 0) (.seq (.constant 58 0) (.ifEq 59 58 stagedReader .nop)))
    s m es z mz ↔ _
  constructor
  · intro run
    obtain ⟨_,_,a,b,rfl,ra,rb⟩ := Runs.seq_iff.mp run
    obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic (by decide) ra
    obtain ⟨_,_,a,b,rfl,ra,rb⟩ := Runs.seq_iff.mp rb
    obtain ⟨rfl,rfl,rfl⟩ := second.unique_of_deterministic rfl ra
    obtain ⟨tail,rfl,rt⟩ := CellDispatch.eq_split rb
    exact ⟨tail,rfl,by simpa only [←cmp] using rt⟩
  · rintro ⟨tail,rfl,rt⟩
    have branch : Runs pub mac (.ifEq 59 58 stagedReader .nop) z' m (tick w::tail) z mz :=
      .ifEq (by simpa only [cmp] using rt)
    exact first.seq (second.seq branch)

/-- A nonzero team contributes one positive seven-tick path and performs
no writes at this stage. -/
theorem lead_other_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (s : Bank w) (m : Memory w) (team : m (pub 0).val ≠ 0) {es z mz} :
    Runs pub mac leadEntry s m es z mz ↔
      es = leadPrefix pub m ++ [tick w] ∧ z = leadBank pub s m ∧ mz = m := by
  rw [lead_iff s m,ite_eq_right team]
  have nop : Runs pub mac .nop (leadBank pub s m) m [tick w] (leadBank pub s m) m := Runs.localStep m rfl rfl
  constructor
  · rintro ⟨tail,rfl,r⟩
    obtain ⟨rfl,rfl,rfl⟩ := r.unique_of_deterministic rfl nop
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨_,rfl,nop⟩

/-- Event traces of a returning linked lead fragment. -/
def LeadReturns (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  {es : List (TeamRAM.Event w) // ∃ z mz, Runs pub mac leadEntry s m es z mz}

/-- Prefixing the six team-test instructions identifies all team-zero returns
with the actual native traces of the staged reader. -/
noncomputable def leadZeroEquiv {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (s : Bank w) (m : Memory w) (team : m (pub 0).val = 0) :
    StagedPaths pub mac (leadBank pub s m) m ≃ LeadReturns pub mac s m := by
  let f (p : StagedPaths pub mac (leadBank pub s m) m) : LeadReturns pub mac s m :=
    ⟨leadPrefix pub m++p.val,by
      obtain ⟨⟨z,mz,r⟩,_⟩ := (Code.execute_iff_runs (c := stagedReader) (by decide)).mp p.property
      exact ⟨z,mz,(lead_iff s m).mpr ⟨_,rfl,by simpa only [ite_eq_left team] using r⟩⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    exact Subtype.ext (List.append_cancel_left (congrArg Subtype.val h))
  · intro p
    obtain ⟨z,mz,r⟩ := p.property
    obtain ⟨tail,he,rt⟩ := (lead_iff s m).mp r
    rw [ite_eq_left team] at rt
    exact ⟨⟨tail,rt.execute⟩,Subtype.ext he.symm⟩

/-- The six fixed lead ticks contribute one and use no branch choices. -/
theorem leadPrefix_trace (pub : Arg → Word w) (m : Memory w) : TraceOK (leadPrefix pub m) [] 6 := by
  simp [TraceOK,leadPrefix,tick,Evaluator.branchRead]

/-- Every other team's unique return is the required unsigned unit. -/
theorem lead_other_card {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (s : Bank w) (m : Memory w) (team : m (pub 0).val ≠ 0) : Nat.card (LeadReturns pub mac s m) = 1 := by
  let val : LeadReturns pub mac s m := ⟨leadPrefix pub m++[tick w],_,_,(lead_other_iff s m team).mpr ⟨rfl,rfl,rfl⟩⟩
  let e : LeadReturns pub mac s m ≃ Unit := {
    toFun := fun _ => ()
    invFun := fun _ => val
    left_inv := fun p => by
      obtain ⟨_,_,r⟩ := p.property
      exact Subtype.ext ((lead_other_iff s m team).mp r).1.symm
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card]; rfl

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMLeadSum
section
/-! # The lead team's signed native sum and burst-accounted tick cost -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator
variable {w : ℕ} {S : Type*}

def unsigned : TeamRAM.Instr w S → Bool
  | .call .. => false
  | .localStep _ z => z == .plus
  | _ => true

private theorem plain_action (i : TeamRAM.Instr w S) (h : unsigned i = true)
    {a b vs t sign} (ha : i.action = some a) (ht : i.advance b vs = some (t,sign)) :
    a.extra = 0 ∧ sign = .plus := by
  cases i with
  | accept | reject | call => contradiction
  | localStep s z =>
    simp [TeamRAM.Instr.action] at ha
    subst a
    cases b <;> cases vs <;> try contradiction
    simp [TeamRAM.Instr.advance] at ht
    simp_all [unsigned, TeamTranscript.Action.extra]
  | choose f =>
    simp [TeamRAM.Instr.action] at ha; subst a
    cases b with
    | nil => contradiction
    | cons x xs =>
      cases xs <;> cases vs <;> try contradiction
      simp [TeamRAM.Instr.advance] at ht
      simp [ht.2.symm,TeamTranscript.Action.extra]
  | load | store =>
    simp [TeamRAM.Instr.action] at ha; subst a
    cases b <;> try contradiction
    cases vs with
    | nil => contradiction
    | cons x xs =>
      cases xs <;> try contradiction
      simp [TeamRAM.Instr.advance] at ht
      simp [ht.2.symm,TeamTranscript.Action.extra]

private theorem plain_prefix {P : S → TeamRAM.Instr w S} (hp : ∀ s, unsigned (P s) = true)
    {s m es z mz} (r : NativePrefix P s m es z mz) :
    traceCost es = es.length ∧ signedWeight es = 1 := by
  induction r with
  | nil => exact ⟨rfl,rfl⟩
  | @cons s m a bits t sign es z mz ha ht _ ih =>
    have hh := plain_action (P s) (hp s) ha ht
    simp [traceCost, VPVNP.RAMBuckets.cost,signedWeight,hh.1,hh.2,TeamRAM.Sign.value] at ih ⊢
    exact ⟨by rw [ih.1, Nat.add_comm],ih.2⟩

/-- Every ordinary signed-team program with only native opcodes uses one
ordinary tick per event and contributes sign plus on each returning path. -/
theorem plain_return {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} (c : Code)
    (hc : ∀ pc, c.program.tag pc = .native) {s m es z mz} (r : Runs pub mac c s m es z mz) :
    traceCost es = es.length ∧ signedWeight es = 1 := by
  apply plain_prefix _ (at_last r)
  intro q
  simp only [TeamOpcode.Program.fetch,hc]
  split
  · cases ((c.program.base.code q.pc).resize w).runLogged pub q.logged <;> try rfl
    rename_i a
    cases a <;> rfl
  · rfl

/-- Reduction of the lead team's count, with the deterministic other-team
branch represented by its one physical trace. -/
theorem lead_card (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :
    Nat.card (LeadReturns pub mac s m) =
      if m (pub 0).val = 0 then Nat.card (StagedPaths pub mac (leadBank pub s m) m) else 1 := by
  split
  next h => exact (Nat.card_congr (leadZeroEquiv s m h)).symm
  next h => exact lead_other_card s m h

/-- The lead fragment has finitely many returns. The finite reader proof is
needed only for team zero, since every other team follows its single unit path. -/
theorem lead_finite (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (h : m (pub 0).val = 0 → Finite (StagedPaths pub mac (leadBank pub s m) m)) :
    Finite (LeadReturns pub mac s m) := by
  by_cases zero : m (pub 0).val = 0
  · let _ := h zero
    exact Finite.of_equiv _ (leadZeroEquiv s m zero)
  · exact Nat.finite_of_card_ne_zero (by rw [lead_other_card s m zero]; decide)

/-- With any finite enumeration of actual returning event histories the
signed sum is the residue path count on team zero and the integer one on
every other team. -/
theorem lead_signed (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    [Fintype (LeadReturns pub mac s m)] :
    (∑ z : LeadReturns pub mac s m, signedWeight z.val) =
      if m (pub 0).val = 0 then (Nat.card (StagedPaths pub mac (leadBank pub s m) m) : ℤ) else 1 := by
  have one (p : LeadReturns pub mac s m) : signedWeight p.val = 1 := by
    obtain ⟨_,_,r⟩ := p.property
    exact (plain_return leadEntry (by decide) r).2
  simp only [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,mul_one,← Nat.card_eq_fintype_card,
    lead_card pub mac s m, Nat.cast_ite, Nat.cast_one]

/-- The nonzero team has exactly seven charged ticks. -/
theorem lead_other_ticks {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es z mz}
    (team : m (pub 0).val ≠ 0) (r : Runs pub mac leadEntry s m es z mz) :
    traceCost es = 7 ∧ signedWeight es = 1 := by
  have hr := (lead_other_iff s m team).mp r
  have eq := plain_return leadEntry (by decide) r
  exact ⟨eq.1.trans (hr.1 ▸ rfl),eq.2⟩

variable {u v k : ℕ}

/-- Exact charged clock and private choices of every accepting lead-team
path, including staging and the six actual team-ID checks. -/
theorem lead_zero_ticks (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (mem : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : VPVNP.BooleanTranscript.Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
    (L : Layout base start dense src v k w) (hpub : (pub 0).val+30 < 2^w)
    (hframe : packFrame pub mem dense start (6+3*k+u))
    (hbits : DiagonalTallyBits.WordsAt mem dense ((payload w base start c src).map wordBits))
    (hsrc : ∀ i, mem (src i) = wordBit w (x i)) (team : mem (pub 0).val = 0)
    {es z mz} (r : Runs pub mac leadEntry s mem es z mz) :
    ∃ y : Fin v → Bool, c.eval (Sum.elim x y) = true ∧ es.flatMap TeamRAM.Event.choices = List.ofFn y ∧
      traceCost es = 6 + (prepareTicks u k w + ticks k v) ∧ signedWeight es = 1 := by
  obtain ⟨tail,he,rt⟩ := (lead_iff s mem).mp r
  rw [ite_eq_left team] at rt
  obtain ⟨y,hy,ht⟩ := staged_trace pub mac (leadBank pub s mem) mem base start dense src c x L hpub hframe
    hbits hsrc ⟨tail,rt.execute⟩
  have tr := (leadPrefix_trace pub mem).append ht
  rw [← he] at tr
  have hc := plain_return leadEntry (by decide) r
  exact ⟨y,hy,tr.2.1,hc.1.trans tr.1,hc.2⟩

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeUnitStartup
section
/-! # Joining the actual startup, broadcast and unit selector

The finite table boots its public frame, gathers the processor advice, installs the
extended frame and checks the common header. On a zero tag every returning path
then runs the unit check. Even when the other branch calls private machines, each
return here has empty choice tapes, zero burst charges and positive sign.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction Pins

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The three fixed startup fragments preceding the first exterior broadcast. -/
def unitStartup : Code := .block [bootFrame,readLiteralAdvice,ExtendedFrame.install]

/-- The true startup and broadcast followed by the selected body. Instantiating
the evaluation body with the static evaluator gives its assembled program. -/
def withStartup (eval : Code) : Code :=
  .block [bootFrame,readLiteralAdvice,ExtendedFrame.install,readBroadcast,select eval]

/-- The generic evaluation body uses the exact assembler order. -/
theorem withStartup_evaluate (epochs groups arguments occurrences : Code) :
    withStartup (evaluate epochs groups arguments occurrences) =
      assemble ExtendedFrame.install epochs groups arguments occurrences := rfl

theorem linked_iff {eval : Code} {s m es t mt} :
    Runs pub mac (withStartup eval) s m es t mt ↔
      Runs pub mac (.seq unitStartup (.seq readBroadcast (select eval))) s m es t mt :=
  Runs.block_append_iff (a := [bootFrame,readLiteralAdvice,ExtendedFrame.install])
    (b := [readBroadcast,select eval]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

theorem withoutAccept {eval : Code} (he : eval.withoutAccept = true) :
    (withStartup eval).withoutAccept = true := by
  have h : (withStartup unit).withoutAccept = true := by decide
  simpa only [withStartup,select,Code.block,Code.withoutAccept,he,
    show unit.withoutAccept = true by decide] using h

/-- An actual completed startup followed by the physical broadcast and unit test has
the indicated bounded successful run exactly on that test. -/
theorem startup_unit_test (f : BroadcastFrame) (L : Layout) (eval : Code)
    {s m fs a ma} (startRun : Runs pub mac unitStartup s m fs a ma) {ct : ℕ} (cost : traceCost fs ≤ ct)
    (image : f.At (readings pub) (readings ma)) (fit : f.Fits w (pub 0).val)
    (bits : f.ReferenceBits (readings ma)) (zero : readings ma (f.addr f.partner 0) = 0)
    (frame : Frame L (readings pub) (readings ma)) (hs : L.stride < 2^w) (hc : L.count < 2^w)
    (room : L.width ≤ L.count) (apart : L.starbase+L.width ≤ f.dst ∨ f.dst+f.header ≤ L.starbase)
    (pins : L.team = 0 → IdentityFits L w) :
    TestRun pub mac (withStartup eval) s m (ct+(f.readTicks+(2+unitBudget f L)))
      (UnitTest f L ma) (fun z => z.mem = f.copied (readings ma) f.header) := by
  have tail := broadcast_unit f L eval pub mac a ma image fit bits zero frame hs hc room apart pins
  constructor
  · intro ok
    obtain ⟨gs,z,mz,body,bc,image'⟩ := tail.complete ok
    exact ⟨fs++gs,z,mz,linked_iff.mpr (startRun.seq body),
      (Transmission.cost_append fs gs).trans_le (Nat.add_le_add cost bc),image'⟩
  · intro es z mz r
    obtain ⟨t,mt,_,_,_,start,body⟩ := Runs.seq_iff.mp (linked_iff.mp r)
    obtain ⟨_,rfl,rfl⟩ := start.unique_of_deterministic (by decide) startRun
    exact tail.sound body

/-- For the zero reference tag the complete assembled table has exactly the same
returns as replacing its unused evaluation branch by the unit check. -/
theorem startup_zero_runs_iff (f : BroadcastFrame) (eval : Code)
    {s m fs a ma} (startRun : Runs pub mac unitStartup s m fs a ma)
    (image : f.At (readings pub) (readings ma)) (fit : f.Fits w (pub 0).val)
    (bits : f.ReferenceBits (readings ma)) (zero : readings ma (f.addr f.partner 0) = 0)
    {es z mz} :
    Runs pub mac (withStartup eval) s m es z mz ↔ Runs pub mac (withStartup unit) s m es z mz := by
  have pass (e e' : Code) (run : Runs pub mac (withStartup e) s m es z mz) :
      Runs pub mac (withStartup e') s m es z mz := by
    obtain ⟨t,mt,xs,ys,joined,first,tail⟩ := Runs.seq_iff.mp (linked_iff.mp run)
    obtain ⟨_,ht,hm⟩ := first.unique_of_deterministic (by decide) startRun
    subst t
    subst mt
    obtain ⟨u,mu,bs,qs,tails,bc,branch⟩ := Runs.seq_iff.mp tail
    obtain ⟨_,stable,copy⟩ := (readBroadcast_test f pub mac a ma image fit bits).sound bc
    have at0 : (mu f.dst).val = 0 := by
      change readings mu f.dst = _
      change readings mu = f.copied (readings ma) f.header at copy
      rw [copy,←Nat.add_zero f.dst,f.copied_at _ fit.branch,zero]
    obtain ⟨gs,eq,inside⟩ := (select_iff f e u mu stable).mp branch
    have same : Runs pub mac (select e') u mu qs z mz :=
      (select_iff f e' u mu stable).mpr ⟨gs,eq,by simpa only [at0,ite_true] using inside⟩
    exact linked_iff.mpr (Runs.seq_iff.mpr ⟨_,_,xs,ys,joined,first,
      Runs.seq_iff.mpr ⟨_,_,bs,qs,tails,bc,same⟩⟩)
  exact ⟨pass eval unit,pass unit eval⟩

theorem noBurst {es : List (TeamRAM.Event w)} (h : traceCost es = es.length) :
    ∀ e ∈ es, e.action.extra = 0 := by
  change RAMBuckets.cost _ es = es.length at h
  rw [RAMBuckets.cost_eq_length_add_probes] at h
  have zero : RAMBuckets.probeCount (fun e : TeamRAM.Event w => e.action.extra) es = 0 := by omega
  clear h
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [RAMBuckets.probeCount,Nat.add_eq_zero_iff] at zero
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact zero.1
    · exact ih zero.2 f hf

theorem positiveWeight {es : List (TeamRAM.Event w)} (h : ∀ e ∈ es, e.sign = .plus) :
    pathWeight es = 1 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change e.sign.value * pathWeight es = 1
    rw [h e (by simp),ih (fun e he => h e (by simp [he]))]
    rfl

/-- Every accepting trace of the zero-tag unit path obeys the genuine native cutoffs:
the proved tick bound, no external bursts, and zero private choice bits. Its integer
weight is one. -/
theorem startup_unit_effects (eval : Code) {s m ct} {ok : Prop} {P : NatState → Prop}
    (test : TestRun pub mac (withStartup eval) s m ct ok P)
    (zero : ∀ {es z mz}, Runs pub mac (withStartup eval) s m es z mz →
      Runs pub mac (withStartup unit) s m es z mz)
    (x : Returns (withStartup eval) pub mac s m) : Within ct 0 0 x.val.1 ∧ pathWeight x.val.1 = 1 := by
  have r := zero x.property
  obtain ⟨ys,t,mt,run,cap,_⟩ := test.complete (test.sound x.property).1
  have same := (r.unique_of_deterministic (by decide) (zero run)).1
  have unsigned := r.unsigned_events (by decide)
  refine ⟨⟨same ▸ cap,fun e he => ?_,fun e he => ?_⟩,positiveWeight (fun e he => (unsigned e he).2)⟩
  · exact (noBurst (r.deterministic_cost (by decide)) e he).le
  · rw [(unsigned e he).1]; rfl

/-- With a genuine zero-tag dispatch, the signed charged machine value on its actual
processor-header initialization is the zero-one indicator of its complete test. -/
theorem startup_unit_nativeValue {L : Layout} (fields : ProcessorFields L) (eval : Code)
    (hc : eval.withoutAccept = true) (s : Bank w) {ct ticks burst clock : ℕ} (tickFit : ct ≤ ticks) {ok : Prop} [Decidable ok]
    {P : NatState → Prop}
    (test : TestRun pub mac (withStartup eval) s (processorMemory fields w) ct ok P)
    (zero : ∀ {es z mz}, Runs pub mac (withStartup eval) s (processorMemory fields w) es z mz →
      Runs pub mac (withStartup unit) s (processorMemory fields w) es z mz) :
    nativeValue (processorMachine (withStartup eval) pub mac s fields) ticks burst clock =
      if ok then 1 else 0 := by
  let T := Returns (withStartup eval) pub mac s (processorMemory fields w)
  have lim (x : T) : Within ticks burst clock x.val.1 := by
    have h := (startup_unit_effects eval test zero x).1
    exact ⟨h.cost.trans tickFit,fun e he => (h.length e he).trans (Nat.zero_le _),
      fun e he => (h.choices e he).trans (Nat.zero_le _)⟩
  have sub : Subsingleton T := by
    constructor
    intro x y
    obtain ⟨he,ht,hm⟩ := (zero x.property).unique_of_deterministic (by decide) (zero y.property)
    exact Subtype.ext (Prod.ext he (Prod.ext ht hm))
  let := Fintype.ofFinite T
  rw [nativeValue_eq_return_sum (withStartup eval) pub mac s fields ticks burst clock (withoutAccept hc) lim]
  change (∑ x : T, pathWeight x.val.1) = _
  simp only [(fun x : T => (startup_unit_effects eval test zero x).2),
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  by_cases yes : ok
  · obtain ⟨es,t,mt,r,_,_⟩ := test.complete yes
    let : Unique T := ⟨⟨⟨(es,t,mt),r⟩⟩,fun _ => Subsingleton.elim _ _⟩
    simp [yes,Fintype.card_unique]
  · have : IsEmpty T := ⟨fun x => yes (test.sound x.property).1⟩
    simp [yes]

end RoutingISA.Evaluator

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

variable {w R r t d link inner n : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (u : Fin (R+1)) (pin advised : Fin d → Bool)
    (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)

/-- On a genuine wired processor input whose reference branch tag is zero, a returning
concrete startup that installed H* and retained the input and frame suffices to compute
the charged value of the complete table. The surviving path tests every incident wire and
the true secondary pin. All counts are at the indicated physical word and clock widths. -/
theorem Wiring.startup_unit_value (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (eval : Code) (fallsThrough : eval.withoutAccept = true) (ct ticks burst clock : ℕ) :
    let f := G.transferFrame u header dst
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let initial := processorMemory F w
    ∀ {es a ma}, Runs pub mac unitStartup s initial es a ma → traceCost es ≤ ct →
      F.ContainsInput ma → (∀ i : Fin d, ma (starbase+i.val) = TeamTapeInputEmit.word w (advised i).toNat) →
      f.At (readings pub) (readings ma) → Frame L (readings pub) (readings ma) → f.Fits w (pub 0).val →
      readings initial (f.addr f.partner 0) = 0 → L.stride < 2^w → L.count < 2^w → L.width ≤ L.count →
      (L.starbase+L.width ≤ f.dst ∨ f.dst+f.header ≤ L.starbase) → (L.team = 0 → IdentityFits L w) →
      ct+(f.readTicks+(2+unitBudget f L)) ≤ ticks →
      nativeValue (processorMachine (withStartup eval) pub mac s F) ticks burst clock =
        if LocalUnit u pin advised ext then 1 else 0 := by
  intro f L F initial es a ma startRun cost physical reference image frame fit initZero hs hc room apart pins tickFit
  have hw : 0 < w := by by_contra! hz; obtain rfl := Nat.eq_zero_of_le_zero hz; have := fit.frame; have := fit.out; simp at *; omega
  have partner := f.partner_spec fit.three
  let v : Fin (R+1) := ⟨f.partner,partner.2⟩
  have ne : u ≠ v := fun eq => partner.1 (congrArg Fin.val eq.symm)
  have bits : f.ReferenceBits (readings ma) := by
    intro j hj
    have cap := hj.trans_le fit.cap
    let pos : Fin (r*link) := ⟨j,by simpa [f,Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm] using cap⟩
    exact (G.read_exterior_val hw u v ne pin ext ibase hbase starbase ma physical pos).trans_lt (Bool.toNat_lt _)
  have zero : readings ma (f.addr f.partner 0) = 0 := by
    have hi := f.addr_lt_input fit partner.2 partner.1 (fit.branch.trans_le fit.cap)
    have lt : f.addr f.partner 0 < F.header.length := by
      rw [F.header_length]
      simpa [f,F,Wiring.transferFrame,Wiring.pinLayout,Layout.stride,Layout.offset,BroadcastFrame.stride,
        Nat.two_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hi
    exact (congrArg Fin.val ((physical _ lt).trans ((F.containsInput_initial w) _ lt).symm)).trans initZero
  have check := startup_unit_test f L eval startRun cost image fit bits zero frame hs hc room apart pins
  have logical := check.mono le_rfl (G.unitTest_iff u pin advised ext header dst ibase hbase starbase
    ma physical reference hw room) (fun _ h => h)
  exact startup_unit_nativeValue F eval fallsThrough s tickFit logical
    (fun run => (startup_zero_runs_iff f eval startRun image fit bits zero).mp run)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeEvaluate
section
/-! # Signed path decomposition of the complete native evaluation branch

The first stage guesses the substituted index exactly once. Each such choice starts
the expansion, routing, cell and tally code in the actual resulting memory. The
physical last stage supplies the residue reader's multiplicity on the lead team.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction Pins DiagonalResidueRAM
open scoped BigOperators Classical

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- Stages between the fresh index guess and the final residue reader, in execution order. -/
def expansionStages (epochs groups arguments occurrences : Code) : List Code :=
  [epochs, Packing.Directory.ISA.program, groups, route, arguments, callOwnedCells, occurrences,
    DiagonalTallyRAM.complete]

theorem expand_iff (epochs groups arguments occurrences : Code) {s m es t mt} :
    Runs pub mac (evaluate epochs groups arguments occurrences) s m es t mt ↔
      Runs pub mac (.seq preparePins (.seq (.block (expansionStages epochs groups arguments occurrences)) leadEntry))
        s m es t mt := by
  change Runs _ _ (.seq preparePins (.block (expansionStages epochs groups arguments occurrences ++ [leadEntry]))) _ _ _ _ _ ↔ _
  simp only [Runs.seq_iff, Runs.block_append_iff (a := expansionStages epochs groups arguments occurrences)
    (b := [leadEntry]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _),Code.block]

/-- A physical residue-reader history has a unique final state and memory. Keeping that
state in a return preserves its trace and integer weight. -/
noncomputable def leadReturnEquiv (s : Bank w) (m : Memory w) : Returns leadEntry pub mac s m ≃ LeadReturns pub mac s m := by
  let f (z : Returns leadEntry pub mac s m) : LeadReturns pub mac s m := ⟨z.val.1,z.val.2.1,z.val.2.2,z.property⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b he
    have h : a.val.1 = b.val.1 := congrArg Subtype.val he
    obtain ⟨_,hr,hm⟩ := a.property.eq_of_shared_events b.property (congrArg (· ++ []) h)
    exact Subtype.ext (Prod.ext h (Prod.ext hr hm))
  · rintro ⟨es,z,mz,r⟩
    exact ⟨⟨(es,z,mz),r⟩,rfl⟩

/-- The matrix-entry multiplicity in the current, post-tally state. -/
noncomputable def leadMultiplicity (s : Bank w) (m : Memory w) : ℤ :=
  if m (pub 0).val = 0 then (Nat.card (StagedPaths pub mac (leadBank pub s m) m) : ℤ) else 1

/-- Sum of signs of all possible matrix-entry continuations. -/
theorem leadReturn_sum (s : Bank w) (m : Memory w) [Fintype (Returns leadEntry pub mac s m)] :
    (∑ z : Returns leadEntry pub mac s m, pathWeight z.val.1) = leadMultiplicity pub mac s m := by
  let := Fintype.ofEquiv (Returns leadEntry pub mac s m) (leadReturnEquiv pub mac s m)
  calc
    _ = ∑ z : LeadReturns pub mac s m, signedWeight z.val :=
      (leadReturnEquiv pub mac s m).sum_comp (fun z => signedWeight z.val)
    _ = _ := lead_signed pub mac s m

variable (epochs groups arguments occurrences : Code) (s : Bank w) (m : Memory w)

/-- The contiguous native table handling all expansion, cell and tally stages. -/
abbrev expansionBody := Code.block (expansionStages epochs groups arguments occurrences)

/-- Joining a genuine initial pin guess, all middle-stage returns and a real residue
continuation is a bijection preserving the entire chronological history. -/
noncomputable def evaluateReturnEquiv {k : ℕ} (pins : (Fin k → Bool) ≃ Pins.Return pub mac s m) :
    (Σ b : Fin k → Bool,
      Σ x : Returns (expansionBody epochs groups arguments occurrences) pub mac (pins b).val.2.1 (pins b).val.2.2,
      Returns leadEntry pub mac x.val.2.1 x.val.2.2) ≃
    Returns (evaluate epochs groups arguments occurrences) pub mac s m := by
  let mid := expansionBody epochs groups arguments occurrences
  let eqv : Returns (.seq preparePins (.seq mid leadEntry)) pub mac s m ≃
      Returns (evaluate epochs groups arguments occurrences) pub mac s m :=
    Equiv.subtypeEquivRight (fun _ => (expand_iff pub mac epochs groups arguments occurrences).symm)
  exact (Equiv.sigmaCongrRight fun b => seqReturnEquiv mid leadEntry pub mac (pins b).val.2.1 (pins b).val.2.2).trans
    ((Equiv.sigmaCongrLeft (β := fun z : Returns preparePins pub mac s m =>
      Returns (.seq mid leadEntry) pub mac z.val.2.1 z.val.2.2) pins).trans
    ((seqReturnEquiv preparePins (.seq mid leadEntry) pub mac s m).trans eqv))

/-- The event history preserves the fresh guess and all expansion and residue traces. -/
theorem evaluateReturnEquiv_events {k : ℕ} (pins : (Fin k → Bool) ≃ Pins.Return pub mac s m)
    (b : Fin k → Bool)
    (x : Returns (expansionBody epochs groups arguments occurrences) pub mac (pins b).val.2.1 (pins b).val.2.2)
    (y : Returns leadEntry pub mac x.val.2.1 x.val.2.2) :
    ((evaluateReturnEquiv pub mac epochs groups arguments occurrences s m pins) ⟨b,x,y⟩).val.1 =
      (pins b).val.1 ++ (x.val.1 ++ y.val.1) := rfl

/-- The full evaluation path sum, including arbitrary private outcomes in the middle
of the program, factors into one term per fresh index and one per expansion return.
The lead-team factor uses the actual staged residue memory at the end of that return. -/
theorem evaluate_sum {k : ℕ} (pins : (Fin k → Bool) ≃ Pins.Return pub mac s m)
    [Fintype (Returns (evaluate epochs groups arguments occurrences) pub mac s m)]
    [∀ b : Fin k → Bool, Fintype (Returns (expansionBody epochs groups arguments occurrences)
      pub mac (pins b).val.2.1 (pins b).val.2.2)]
    [∀ (b : Fin k → Bool) (x : Returns (expansionBody epochs groups arguments occurrences)
      pub mac (pins b).val.2.1 (pins b).val.2.2), Fintype (Returns leadEntry pub mac x.val.2.1 x.val.2.2)] :
    (∑ z : Returns (evaluate epochs groups arguments occurrences) pub mac s m, pathWeight z.val.1) =
      ∑ b : Fin k → Bool, ∑ x : Returns (expansionBody epochs groups arguments occurrences)
        pub mac (pins b).val.2.1 (pins b).val.2.2, pathWeight x.val.1 * leadMultiplicity pub mac x.val.2.1 x.val.2.2 := by
  let e := evaluateReturnEquiv pub mac epochs groups arguments occurrences s m pins
  rw [← e.sum_comp (fun z => pathWeight z.val.1),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  rw [← leadReturn_sum pub mac,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have one : pathWeight (pins b).val.1 = 1 := by
    apply List.prod_eq_one
    intro n hn
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hn
    simp [(preparePins_positive (pins b).property) a ha,TeamRAM.Sign.value]
  change pathWeight ((evaluateReturnEquiv pub mac epochs groups arguments occurrences s m pins) ⟨b,x,y⟩).val.1 = _
  rw [evaluateReturnEquiv_events]
  simp only [pathWeight,List.map_append,List.prod_append] at one ⊢
  rw [one,one_mul]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPacketFrame
section
/-! # Public scalar fields of the three-stage literal packet startup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- The ordinary public parameter at the specified zero-based frame field. -/
def operand {w : ℕ} (pub : Arg → Word w) (i : ℕ) : ℕ := readings pub (Fin.ofNat 32 (i+1))

/-- The joint startup needs only broadcast geometry, pin geometry and the three scalar
fields of each gather/decoder. The same field can occur in two of the shared layouts. -/
structure PacketFrame (L : Layout) (f : BroadcastFrame) (A : AdviceLayout)
    (words w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Physical input and broadcast directory. -/
  broadcast : f.At pub mem
  /-- Physical pin and scratch arrays. -/
  pins : Frame L pub mem
  /-- One bit per processor, with its designated literal position. -/
  advice : A.At pub mem
  /-- Packet base, packed entry-prefix length and word width. -/
  extension : ExtendedFrame.Loaded pub mem A.dst words w

/-- The entire joint startup frame is preserved by agreement on its first 31 cells. -/
theorem PacketFrame.congr {L : Layout} {f : BroadcastFrame} {A : AdviceLayout} {words w : ℕ}
    {pub pub' : Arg → ℕ} {mem mem' : ℕ → ℕ}
    (h : PacketFrame L f A words w pub mem)
    (eq : ∀ i < 31, frameField pub' mem' i = frameField pub mem i) :
    PacketFrame L f A words w pub' mem' := by
  constructor
  · simpa only [BroadcastFrame.At, eq _ (by decide : 0 < 31), eq _ (by decide : 1 < 31),
      eq _ (by decide : 2 < 31), eq _ (by decide : 3 < 31), eq _ (by decide : 4 < 31),
      eq _ (by decide : 5 < 31), eq _ (by decide : 25 < 31)] using h.broadcast
  · obtain ⟨t,ts,p,l,k,ib,hb,width,star⟩ := h.pins
    constructor <;> rw [eq _ (by decide)] <;> assumption
  · simpa only [AdviceLayout.At,eq _ (by decide : 26 < 31),eq _ (by decide : 27 < 31),
      eq _ (by decide : 28 < 31)] using h.advice
  · simpa only [ExtendedFrame.Loaded,eq _ (by decide : 28 < 31),eq _ (by decide : 29 < 31),
      eq _ (by decide : 30 < 31)] using h.extension

/-- Each installed ordinary field is the actual next public scalar operand. -/
theorem boot_field {w : ℕ} (pub : Arg → Word w) (mem : Memory w) (i : ℕ) (hi : i < 31) :
    frameField (readings pub) (readings (bootMemory pub mem 31)) i =
      frameField (fun _ => 0) (operand pub) i := by
  have word : bootMemory pub mem 31 ((pub 0).val+i) = pub (Fin.ofNat 32 (i+1)) := by
    unfold bootMemory
    split
    · apply congrArg pub
      apply Fin.ext
      simp only [Fin.val_ofNat, Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (by omega : i+1 < 32)]
    · rename_i h
      exact False.elim (h (by omega))
  simpa only [frameField, Nat.zero_add, operand, readings] using congrArg Fin.val word

/-- The shared stride and number of input sites agree in the broadcast and pin layouts. -/
theorem PacketFrame.input_extent {L : Layout} {f : BroadcastFrame} {A : AdviceLayout}
    {words w : ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ} (h : PacketFrame L f A words w pub mem) :
    L.processors * L.stride = f.processors * f.stride := by
  obtain ⟨_,ts,p,l,k,_,_⟩ := h.broadcast
  rw [← h.pins.processors,p,Layout.stride,Layout.offset,← h.pins.literal,l,←h.pins.teams,ts,←h.pins.link,k,
    BroadcastFrame.stride]
  congr 1
  omega

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteWideBootRun
section
/-! # Native installation of the finite-field extended frame at all batch sizes

The boot loader copies the true processor literal bits and installs their decoded
81-word suffix in frame slots 31 through 111. Both phases are deterministic, use
the same addressed memory as the team program, and take linear time in the
number of delivered bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteBoot

open GeometryAdvice RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalTallyBits

/-- Execute the multi-bit loader on the actual initialized frame. -/
theorem read_run {w : ℕ} (a : AdviceLayout) (f : BroadcastFrame) (words : ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (frame : f.At (readings pub) (readings m)) (layout : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (hc : 0 < a.count) (count : a.count = words*w)
    (space : (bootStripe a f words).Fits f w (pub 0).val) :
    ∃ es z, Runs pub mac readWideLiteralAdvice s m es z ((bootStripe a f words).image f.stride m a.count) ∧
      traceCost es ≤ setup.slots+a.count*(copyStripeBit.slots+1)+1 := by
  obtain ⟨es,t,first,ct,hone,hoff,hb,hd,hs,hn,hz⟩ := setup_run a f pub mac s m frame layout fit hc
    (by simpa only [count,bootStripe] using space.denseFit)
  obtain ⟨fs,z,last,ft⟩ := copyStripeLoop_runs (bootStripe a f words) f pub mac t m fit space
    hone hoff hb hd hs (hn.trans count) hz
  refine ⟨es++fs,z,?_,?_⟩
  · rw [count]; exact first.seq last
  · rw [show traceCost (es++fs) = traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    change traceCost fs ≤ (words*w)*(copyStripeBit.slots+1)+1 at ft
    rw [count]
    omega

/-- One fixed program loads the wide literal advice and decodes the extended frame. -/
def installFrame : Code := .seq readWideLiteralAdvice ExtendedFrame.install

/-- Dense source slots lie in the occupied part of the serialized field list. -/
private theorem suffixBits {w : ℕ} (a : AdviceLayout) (f : BroadcastFrame)
    (m : Memory w) (preamble : List (Word w)) (fields : Fin 81 → Word w)
    (count : a.count = (preamble.length+81)*w)
    (physical : ∀ i : Fin (serialized (preamble++List.ofFn fields)).length,
      (m ((bootStripe a f (preamble.length+81)).src f.stride i.val)).val =
        (serialized (preamble++List.ofFn fields))[i.val].toNat) :
    WordsAt ((bootStripe a f (preamble.length+81)).image f.stride m a.count)
      (a.dst+preamble.length*w) ((List.ofFn fields).map wordBits) := by
  apply DiagonalResidueRAM.wordsAt_of_flat
  intro i
  have hl : (serialized (preamble++List.ofFn fields)).length = a.count := by
    simp only [serialized_length,List.length_append,List.length_ofFn,count]
  have hs : (((List.ofFn fields).map wordBits).flatten.length) = 81*w :=
    by simpa only [serialized,List.length_ofFn] using serialized_length (List.ofFn fields)
  have hi : preamble.length*w+i.val < a.count := by have h := i.isLt.trans_eq hs; rw [count,Nat.add_mul]; omega
  let j : Fin (serialized (preamble++List.ofFn fields)).length := ⟨preamble.length*w+i.val,hl ▸ hi⟩
  have src := physical j
  rw [Nat.add_assoc]
  change ((bootStripe a f (preamble.length+81)).image f.stride m a.count
    ((bootStripe a f (preamble.length+81)).dense+(preamble.length*w+i.val))).val = _
  rw [Stripe.image_at m hi,src]
  have he : serialized (preamble++List.ofFn fields) = serialized preamble ++ serialized (List.ofFn fields) := by
    simp [serialized]
  dsimp only [j]
  simp only [he]
  rw [List.getElem_append_right (by rw [serialized_length]; omega)]
  apply congrArg Bool.toNat
  apply getElem_congr rfl
  rw [serialized_length,Nat.add_sub_cancel_left]

/-- Physical deterministic execution from frame 0–30, including the case of a
single processor. The input is the real literal stripe installed on the team. -/
theorem initialize_run {w : ℕ} {L : Pins.Layout} (a : AdviceLayout) (f : BroadcastFrame)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (preamble : List (Word w)) (fields : Fin 81 → Word w) (P : Pins.ProcessorFields L)
    (frame : f.At (readings pub) (readings m)) (pin : Pins.Frame L (readings pub) (readings m))
    (layout : a.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (loaded : ExtendedFrame.Loaded (readings pub) (readings m) a.dst preamble.length w)
    (count : a.count = (preamble.length+81)*w)
    (room : a.offset+width a.count f.processors ≤ f.literal)
    (space : ExtendedFrame.Fits w (pub 0).val a.dst preamble.length)
    (literal : ((bootStripe a f (preamble.length+81)).install P (serialized (preamble++List.ofFn fields))).ContainsInput m) :
    let dest := (bootStripe a f (preamble.length+81)).image f.stride m a.count
    ∃ es z, Runs pub mac installFrame s m es z (ExtendedFrame.installed dest (pub 0).val fields) ∧
      traceCost es ≤ setup.slots+a.count*(copyStripeBit.slots+1)+1 +
        (ExtendedFrame.setup.slots+8*81*(w+1)+8) ∧ ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus := by
  intro dest
  let stripe := bootStripe a f (preamble.length+81)
  have hpos : 0 < w := by
    cases w with
    | zero => have h := space.frameBound; simp at h
    | succ k => exact Nat.zero_lt_succ k
  have hc : 0 < a.count := count ▸ Nat.mul_pos (by omega) hpos
  have hs : stripe.Fits f w (pub 0).val := ⟨Nat.zero_lt_succ _,room,count ▸ capacity a.count f.processors fit.procs,
    space.separate,by simpa only [stripe,bootStripe,Nat.add_mul,Nat.add_assoc] using space.inputBound⟩
  obtain ⟨es,t,first,ct⟩ := read_run a f (preamble.length+81) pub mac s m frame layout fit hc count hs
  obtain ⟨_,teams,proc,lit,link,_,_⟩ := frame
  have procs := proc.symm.trans pin.processors
  have lits := lit.symm.trans pin.literal
  have str : f.stride = L.stride := by
    rw [BroadcastFrame.stride,Pins.Layout.stride,Pins.Layout.offset,teams.symm.trans pin.teams,lits,link.symm.trans pin.link]
    omega
  have physical (i : Fin (serialized (preamble++List.ofFn fields)).length) :
      (m (stripe.src f.stride i.val)).val = (serialized (preamble++List.ofFn fields))[i.val].toNat := by
    have cap := capacity a.count f.processors fit.procs
    have hx := stripe.installed_bit P _ m literal hs.positive (lits ▸ room)
      (by simpa only [serialized_length,List.length_append,List.length_ofFn,←count,←procs,stripe,bootStripe] using cap) i
    rw [str,hx]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Bool.toNat_le _) (Nat.one_lt_two_pow hpos.ne'))
  have words := suffixBits a f m preamble fields count physical
  have unchanged (i : ℕ) (hi : i ≤ 30) :
      frameField (readings pub) (readings dest) i = frameField (readings pub) (readings m) i := by
    change (stripe.image f.stride m a.count ((pub 0).val+i)).val = _
    rw [Stripe.image_outside m (Or.inl (by change (pub 0).val+i < a.dst; have := space.separate; omega))]
    rfl
  have hl : ExtendedFrame.Loaded (readings pub) (readings dest) a.dst preamble.length w :=
    ⟨(unchanged 28 (by decide)).trans loaded.1,(unchanged 29 (by decide)).trans loaded.2.1,
      (unchanged 30 (by decide)).trans loaded.2.2⟩
  obtain ⟨fs,z,last,ft, _unsigned⟩ := ExtendedFrame.install_run pub mac t dest a.dst preamble.length fields hl space words
  let run : Runs pub mac installFrame s m (es++fs) z (ExtendedFrame.installed dest (pub 0).val fields) := first.seq last
  exact ⟨es++fs,z,run,(show traceCost (es++fs)=traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..).trans_le
    (Nat.add_le_add ct ft),run.unsigned_events (by decide)⟩

end FiniteBoot

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalUnitTraceProduct
section
/-! # The field product along the zero-tag unit trace of Lemma 8.3

A successful unit trace consists only of ordinary word instructions. In particular
it cannot visit even a private call of length zero. Thus arbitrary terminal values
of the private routines make no contribution to this branch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamRAM FieldProcessor
open scoped Classical

variable {w : ℕ}

/-- The architectural action of every event in a deterministic fragment is ordinary. -/
theorem ordinary_of_deterministic {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (r : Runs pub mac c s m es t mt) (hd : c.deterministic = true) :
    ∀ e ∈ es, ∃ probe, e.action = .ordinary probe := by
  induction r with
  | @atom c s m a t sg bits hc ha step =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    change ∃ probe, a = .ordinary probe
    cases c <;> cases hc <;> cases hd <;> try exact ⟨_,(Option.some.inj ha).symm⟩
    case atom.binary.refl.refl op dst x y =>
      by_cases hz : (op = .div ∨ op = .mod) ∧ s y = 0 <;> simp [Code.atom,hz,Instr.action] at ha
      exact ⟨_,ha.symm⟩
  | seq first second ih ih' =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hd
    intro e he
    exact (List.mem_append.mp he).elim (ih ha e) (ih' hb e)
  | ifEq h ih | ifLt h ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hd
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨none, rfl⟩
    · exact ih (by split <;> assumption) e he
  | choose => contradiction
  | whileDone h =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨none,rfl⟩
  | whileStep guard body tail ih ih' =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨none,rfl⟩
    · exact (List.mem_append.mp he).elim (ih hd e) (ih' hd e)

variable {Q Γ : Type} {F : Type*} [Field F] {p r k a m g : ℕ}

/-- On a positive ordinary chronological path, the adaptive path product over a
field is one, regardless of the library of terminal field returns. -/
theorem pathProduct_ordinary_positive (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m a) (fuel : ℕ)
    (s : TeamOpcode.State w p r) (es : List (TeamRAM.Event w))
    (steps : Local (P.fetch pub (TeamSiteEvents.macros lib fuel)) s es)
    (ordinary : ∀ e ∈ es, ∃ probe, e.action = .ordinary probe)
    (positive : ∀ e ∈ es, e.sign = .plus) :
    pathProduct P pub lib ret fuel s es = 1 := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨act, next, adv, rest⟩ := steps
    obtain ⟨pr,hpr⟩ := ordinary e List.mem_cons_self
    have hs := positive e List.mem_cons_self
    have tail := ih next rest (fun v hv => ordinary v (List.mem_cons_of_mem _ hv))
      (fun v hv => positive v (List.mem_cons_of_mem _ hv))
    change foldEvents P pub lib fuel (eventWeight lib ret fuel) next es = 1 at tail
    simp only [pathProduct,foldEvents,adv,tail,mul_one]
    cases tag : (TeamOpcode.prepare P pub s).1 with
    | native | sign => simp [eventWeight, hs, Sign.value]
    | call j address length pc =>
      rw [← TeamOpcode.prepare_action,tag,hpr] at act
      simp only [TeamOpcode.Exit.action, Instr.action] at act
      split at act <;> simp at act

/-- On a genuine zero reference tag, the native field weight of every accepting
trace of the assembled program is the unit of the field. -/
theorem startup_unit_pathProduct (eval : Code) {pub : Arg → Word w} {s mm es t mt}
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)
    (run : Runs pub (TeamSiteEvents.macros lib fuel) (withStartup eval) s mm es t mt)
    (unitRun : Runs pub (TeamSiteEvents.macros lib fuel) (withStartup unit) s mm es t mt) :
    pathProduct (withStartup eval).program pub lib ret fuel ⟨0,s⟩ es = 1 :=
  pathProduct_ordinary_positive _ _ _ _ _ _ _ (execute_spec run.execute).1
    (ordinary_of_deterministic unitRun (by decide)) (fun e he => (unitRun.unsigned_events (by decide) e he).2)

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Compact.P063
section


-- ORIGINAL MODULE OAI.Fused.B0281x0
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentStream
section
/-! # The public sparse incoming-fragment stream

The two geometry passes visit all source endpoints and then all destination
endpoints. The third pass visits the populated placement rows. Private
description slots lie beyond the supplied interval. Every emitted quadruple
uses the cell's actual absolute bank pointer and relative supplied offset.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open RoutingISA RoutingISA.SparseExterior Packing.Directory BorderVNP.Cube
open VPVNP.BurstRAM

/-- The four scalar operands passed to the stable per-cell bucketer. -/
structure Quad where
  /-- Destination cell in the sparse geometry. -/
  cell : ℕ
  /-- Logical lane offset in the supplied cell input. -/
  start : ℕ
  /-- First physical source address. -/
  source : ℕ
  /-- Number of consecutive source words. -/
  width : ℕ
  deriving DecidableEq

/-- Concrete RAM words in source-stream order. -/
def Quad.words (q : Quad) := [q.cell,q.start,q.source,q.width]

/-- The corresponding three-word per-cell descriptor and genuine supplied data. -/
def Quad.span (q : Quad) (data : ℕ → ℕ → Bool) : Span :=
  ⟨q.start,q.source,List.ofFn fun j : Fin q.width => data q.cell (q.start+j.val)⟩

@[simp] theorem Quad.span_words (q : Quad) (data : ℕ → ℕ → Bool) :
    (q.span data).words = [q.start,q.source,q.width] := by simp [Quad.span,Span.words]

/-- The remaining absolute address is the native cell-table base plus its
relative supplied offset. -/
def cable (l : HostScatter.Layout) (m : ℕ → ℕ) (side : Bool) (i : ℕ) : Option Quad :=
  if l.cell m i false = l.cell m i true ∨ l.width m i = 0 then none else
    some ⟨l.cell m i side,m (l.relative+2*i+side.toNat),l.dest m i side,l.width m i⟩

/-- A populated data row contributes exactly when its destination begins
inside the supplied interval. Private descriptions begin after it. -/
def live (supplied base : ℕ → ℕ) (r : Row) : Option Quad :=
  if r.slot < supplied r.cell ∧ 0 < r.width then some ⟨r.cell,r.slot,base r.cell+r.slot,r.width⟩ else none

/-- The finite sequence emitted by the two cable loops and the actual
compact seven-word raw delivery loop. -/
def stream (l : HostScatter.Layout) (m : ℕ → ℕ) (supplied : ℕ → ℕ) (rows : List Row) : List Quad :=
  (List.range l.count).filterMap (cable l m false) ++ (List.range l.count).filterMap (cable l m true) ++
    rows.filterMap (live supplied fun c => m (l.cells+2*c+1))

/-- At most two rows per sparse cable ID and one per populated delivery. -/
theorem stream_length (l : HostScatter.Layout) (m supplied : ℕ → ℕ) (rows : List Row) :
    (stream l m supplied rows).length ≤ 2*l.count+rows.length := by
  have a := List.length_filterMap_le (l := List.range l.count) (f := cable l m false)
  have b := List.length_filterMap_le (l := List.range l.count) (f := cable l m true)
  have c := List.length_filterMap_le (l := rows) (f := live supplied fun c => m (l.cells+2*c+1))
  simp only [stream,List.length_append,List.length_range] at *
  omega

/-- No source quadruple contains a blank interval or names an address in a
different consumer's physical bank. -/
theorem stream_located (l : HostScatter.Layout) (m supplied : ℕ → ℕ) (rows : List Row)
    (q : Quad) (hq : q ∈ stream l m supplied rows) :
    0 < q.width ∧ q.source = m (l.cells+2*q.cell+1)+q.start := by
  simp only [stream,List.mem_append,List.mem_filterMap] at hq
  rcases hq with (⟨i,_,hi⟩ | ⟨i,_,hi⟩) | ⟨r,_,hr⟩
  · unfold cable at hi
    split at hi <;> simp_all [HostScatter.Layout.dest]
    subst q
    exact ⟨by change 0 < l.width m i; omega,rfl⟩
  · unfold cable at hi
    split at hi <;> simp_all [HostScatter.Layout.dest]
    subst q
    exact ⟨by change 0 < l.width m i; omega,rfl⟩
  · unfold live at hr
    split at hr <;> simp_all
    subst q
    exact ⟨(show r.slot < supplied r.cell ∧ 0 < r.width by assumption).2,rfl⟩

/-- The stable subsequence for one cell, read as the compact writer's real
source descriptors. -/
def spans (qs : List Quad) (data : ℕ → ℕ → Bool) (c : ℕ) := (qs.filter (·.cell = c)).map (·.span data)

/-- Monotone true occupied intervals induce the exact encoder ordering after
stable bucketing. Unused slots and a trailing gap need no row. -/
theorem spans_ordered {qs : List Quad} {c cap : ℕ} (data : ℕ → ℕ → Bool)
    (order : qs.Pairwise fun a b => a.cell = c → b.cell = c → a.start+a.width ≤ b.start)
    (fits : ∀ q ∈ qs, q.cell = c → q.start+q.width ≤ cap) : Ordered cap 0 (spans qs data c) := by
  suffices aux : ∀ (pos : ℕ), pos ≤ cap → (∀ q ∈ qs, q.cell = c → pos ≤ q.start) →
      Ordered cap pos (spans qs data c) by exact aux 0 (Nat.zero_le _) (fun _ _ _ => Nat.zero_le _)
  induction qs with
  | nil => exact fun _ h _ => h
  | cons a as ih =>
    intro pos hp bound
    have tail := ih order.tail (fun b hb => fits b (List.mem_cons_of_mem _ hb))
    by_cases ha : a.cell = c
    · have hpos := bound a List.mem_cons_self ha
      have hcap := fits a List.mem_cons_self ha
      simp only [spans,List.filter_cons,ha,decide_true,ite_true,List.map_cons]
      refine ⟨hpos,?_⟩
      change Ordered cap (a.span data).stop (spans as data c)
      rw [show (a.span data).stop = a.start+a.width by simp [Quad.span,Span.stop]]
      exact tail _ hcap fun b hb hbc => (List.pairwise_cons.mp order).1 b hb ha hbc
    · simp only [spans,List.filter_cons,ha]
      exact tail pos hp fun b hb hbc => bound b (List.mem_cons_of_mem _ hb) hbc

/-- Each descriptor reads precisely its interval of received bits. -/
theorem Quad.span_reads {w : ℕ} (q : Quad) (data : ℕ → ℕ → Bool) (m : Memory w)
    (read : ∀ j : Fin q.width, (m (q.source+j.val)).val = (data q.cell (q.start+j.val)).toNat) :
    (q.span data).Reads m := by
  intro i hi
  have h : i < q.width := by simpa [Quad.span] using hi
  simpa [Quad.span] using read ⟨i,h⟩

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentCandidates
section
/-! # The exact private and live candidate positions in the sparse fragment stream -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Packing.Directory RoutingISA


/-- Exhaustive decoding of a raw public index in the compacting scan. The
field ranges can be empty, in which case there are no live candidates. -/
theorem candidate_cases (d : Layout) (pp lp : ℕ → ℕ × ℕ) (i : Fin d.candidates) :
    (∃ (j : Fin d.entries) (k : Fin 2), i.val = privateIndex j k ∧ d.row pp lp i = d.privateRow pp j k) ∨
      ∃ (t : Fin d.teams) (p : Fin d.processors) (f : Fin d.fields) (k : Fin (d.literal/d.block+2)),
        i.val = d.liveIndex t p f k ∧ d.row pp lp i = d.liveRow lp t p f k := by
  by_cases priv : i.val < 2*d.entries
  · let j : Fin d.entries := ⟨i.val/2,(Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by omega)⟩
    let k : Fin 2 := ⟨i.val%2,Nat.mod_lt _ (by decide)⟩
    have eq : privateIndex j k = i.val := Nat.div_add_mod i.val 2
    exact Or.inl ⟨j,k,eq.symm,(congrArg (d.row pp lp) eq.symm).trans (d.row_privateIndex pp lp j k).2⟩
  · let q := i.val-2*d.entries
    let count := d.literal/d.block+2
    let u := q/count
    let a := u/d.fields
    have hq : q < d.teams*d.processors*d.fields*count := by
      have hi := i.isLt
      change i.val < 2*d.entries+d.teams*d.processors*d.fields*count at hi
      dsimp [q]; omega
    have hc : 0 < count := Nat.zero_lt_succ _
    have hf : 0 < d.fields := by
      by_contra! h
      rw [Nat.le_zero.mp h,Nat.mul_zero,Nat.zero_mul] at hq
      omega
    have hp : 0 < d.processors := by
      by_contra! h
      rw [Nat.le_zero.mp h,Nat.mul_zero,Nat.zero_mul,Nat.zero_mul] at hq
      omega
    have hu : u < d.teams*d.processors*d.fields := (Nat.div_lt_iff_lt_mul hc).mpr hq
    have ha : a < d.teams*d.processors := (Nat.div_lt_iff_lt_mul hf).mpr hu
    let t : Fin d.teams := ⟨a/d.processors,(Nat.div_lt_iff_lt_mul hp).mpr ha⟩
    let p : Fin d.processors := ⟨a%d.processors,Nat.mod_lt _ hp⟩
    let f : Fin d.fields := ⟨u%d.fields,Nat.mod_lt _ hf⟩
    let k : Fin count := ⟨q%count,Nat.mod_lt _ hc⟩
    have eq : d.liveIndex t p f k = i.val := liveReencode d i.val (by omega)
    exact Or.inr ⟨t,p,f,k,eq.symm,(congrArg (d.row pp lp) eq.symm).trans (d.row_liveIndex pp lp t p f k).2⟩

/-- The native private prefix pass puts every description after the actual
supplied width, before adding the reserved report gap and earlier descriptions. -/
theorem private_after_of_image {w : ℕ} (l : PrivatePlacement.Layout) (before after supplied : ℕ → ℕ)
    (image : l.Image before l.entries after) (fit : l.Fits w before)
    (counts : ∀ j : Fin l.entries, before (l.supplied+l.owner before j.val) = supplied (l.owner before j.val))
    (j : Fin l.entries) :
    supplied (ISA.placement after l.raw j.val).1 ≤ (ISA.placement after l.raw j.val).2 := by
  have owner := image.owner_eq fit j.isLt
  have slot := image.slots j.val j.isLt
  change supplied (after (l.raw+j.val*2)) ≤ after (l.raw+j.val*2+1)
  rw [Nat.mul_comm j.val 2,owner,slot,counts]
  omega

/-- Every private-tail candidate is rejected by the supplied-bank boundary test. -/
theorem live_private_none (d : Layout) (pp : ℕ → ℕ × ℕ) (supplied base : ℕ → ℕ)
    (privateAfter : ∀ j : Fin d.entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (j : Fin d.entries) (k : ℕ) :
    live supplied base (d.privateRow pp j k) = none := by
  unfold live
  rw [ite_eq_right]
  rintro ⟨h,_⟩
  change (pp j.val).2 + _ < supplied (pp j.val).1 at h
  have := privateAfter j
  omega

/-- A retained data candidate has its true live source ordinals and within-field
step; the raw index can therefore be compared in its original traversal order. -/
theorem retained_live_candidate (d : Layout) (pp lp : ℕ → ℕ × ℕ) (supplied base : ℕ → ℕ)
    (privateAfter : ∀ j : Fin d.entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (i : Fin d.candidates) {q : Quad} (hq : live supplied base (d.row pp lp i) = some q) :
    ∃ (t : Fin d.teams) (p : Fin d.processors) (f : Fin d.fields) (k : Fin (d.literal/d.block+2)),
      i.val = d.liveIndex t p f k ∧ d.row pp lp i = d.liveRow lp t p f k := by
  rcases candidate_cases d pp lp i with ⟨j,k,_,hj⟩ | h
  · rw [hj,live_private_none d pp supplied base privateAfter] at hq
    cases hq
  · exact h

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CellEmitWordCost
section


/-! # Input-specific physical clock for the private word emitters -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord)

variable {α : Type} {ea : α → List Bool} {a b : α → List Bool}

/-- The framing table uses seven source steps per payload bit and fixed overhead. -/
theorem meter_codeWordP (xs : List Bool) : codeWordP.meter xs ≤ 10*xs.length+7 := by
  have h := codeWordP.cost_le_bound xs
  change _ ≤ (Polynomial.C 7*Polynomial.X+Polynomial.C 5).eval xs.length at h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] at h
  simp only [Procedure.meter,id_eq,RationalHitting.StackLanguage.codeWord_length]
  omega

/-- The physical concatenation program has linear overhead in both of its child
executions and the words copied through its registers. -/
theorem meter_wordAppend (p : Word ea a) (q : Word ea b) (x : α) :
    (wordAppend p q).meter x ≤ 10^12*(p.meter x+q.meter x) := by
  have h := Procedure.meter_comp Procedure.append (p.pair q) x
  have hp := Procedure.meter_pair p q x
  have ha := Procedure.meter_append (a x,b x)
  have hw := p.words_le_meter x
  have hz := q.words_le_meter x
  simp only [id_eq] at hw hz
  simp only [prodCode,pairBits_length,id_eq] at ha
  unfold wordAppend
  omega

/-- Prepending a fixed prefix charges its actual length in addition to the
child's clean execution. -/
theorem meter_wordPrepend (tag : List Bool) (p : Word ea a) (x : α) :
    (wordPrepend tag p).meter x ≤ 32*(p.meter x+tag.length+1) := by
  let q := Procedure.prepend id tag
  have h := Procedure.meter_comp q p x
  have hp := q.cost_le_bound (a x)
  change q.cost (a x) ≤ (Polynomial.C (tag.length+1)).eval _ at hp
  rw [Polynomial.eval_C] at hp
  have hw := p.words_le_meter x
  simp only [id_eq] at hw
  have hq : q.meter (a x) ≤ 2*((a x).length+tag.length+1) := by
    simp only [Procedure.meter,id_eq,List.length_append]
    omega
  simpa only [wordPrepend,Procedure.meter_result] using (h.trans (by omega))

/-- A constant emitter clears its actual input and prints the fixed result. -/
theorem meter_constWord (ea : α → List Bool) (w : List Bool) (x : α) :
    (constWord (ea:=ea) w).meter x ≤ 3*((ea x).length+w.length+1) :=
  Procedure.meter_constant ea id w x

/-- Framing a computed payload is linear in its own measured execution. -/
theorem meter_framed (p : Word ea a) (x : α) : (framed p).meter x ≤ 120*p.meter x := by
  have h := Procedure.meter_comp codeWordP p x
  have hq := meter_codeWordP (a x)
  have hw := p.words_le_meter x
  simp only [id_eq] at hw
  exact h.trans (by omega)

/-- One complete native instruction record uses a marker and one framed payload. -/
theorem meter_singleRecord (p : Word ea a) (x : α) : (singleRecord p).meter x ≤ 4000*p.meter x := by
  have h := meter_wordPrepend [true] (framed p) x
  have hf := meter_framed p x
  have hw := p.words_le_meter x
  simp only [List.length_singleton] at h
  simpa only [singleRecord,Procedure.meter_congrFun] using h.trans (by omega)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteDiagonalCellTraceCompact
section


/-! # Private choice tapes of the compact sparse cell evaluator

The genuine burst parser, generator and bytecode reversal are deterministic.
The tape compiler preserves every accepted binary choice tape of the emitted
interpreter, with its terminal sign. The inclusive native clock may be odd.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.Compact

open VPVNP RAMTape BurstRAM TeamPrivateTape TeamPrivateValue TeamPrivateFragment
open RoutingISA RoutingISA.CompactMachine CellMacro.Generator CellMacro.StackTape


private theorem leaves_lift {K L Q S : Type} {V : Type*} [DecidableEq K] [DecidableEq L]
    {c : StackCode K Q} {d : StackCode L S} (port : K → L) (hp : Function.Injective port) (label : Q → S)
    (base : Stacks L) (out : S → V) (w : Q → V)
    (hc : ∀ q, d (label q) = (c q).rename port label) (hw : ∀ q, out (label q) = w q)
    (fuel : ℕ) (q : Q) (s : Stacks K) :
    FieldReplay.leaves d out fuel (label q) (installStacks port base s) = FieldReplay.leaves c w fuel q s := by
  induction fuel generalizing q s with
  | zero => rfl
  | succ f ih =>
    rw [FieldReplay.leaves,hc,FieldReplay.leaves]
    cases c q <;> simp only [StackOp.rename,Function.comp_apply,installStacks_at hp,installStacks_update hp,ih,hw]

/-- Extending a stopping clock preserves every consumed tape and terminal output. -/
theorem stableLeaves {K Q : Type} {V : Type*} [DecidableEq K] (C : StackCode K Q)
    (w : Q → V) {small big : ℕ} {q : Q} {s : Stacks K} (halt : StopsWithin C small q s) (le : small ≤ big) :
    FieldReplay.leaves C w big q s = FieldReplay.leaves C w small q s := by
  induction small generalizing big q s with
  | zero => exact halt.elim
  | succ f ih =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : big ≠ 0)
    have fb : f ≤ b := by omega
    cases h : C q <;> simp only [StopsWithin,h] at halt <;> simp only [FieldReplay.leaves,h]
    case choose => simp only [ih halt.1 fb,ih halt.2 fb]
    all_goals exact ih halt fb

private theorem stableReturn {Q Γ : Type} {V : Type*} {m : ℕ} (P : TapeTable Q Γ m) (blank : Γ)
    (w : FieldSelect.Return Q Γ V m) {small big : ℕ} {q : Q} {s : Fin m → SymbolTape Γ}
    (halt : TapeStops P blank small q s) (le : small ≤ big) (bs : List Bool) :
    FieldSelect.nativeReturn P blank w big q s bs = FieldSelect.nativeReturn P blank w small q s bs := by
  induction small generalizing big q s bs with
  | zero => exact halt.elim
  | succ f ih =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : big ≠ 0)
    have fb : f ≤ b := by omega
    cases h : P q (fun i => (s i).head) <;> simp only [TapeStops,h] at halt <;> simp only [FieldSelect.nativeReturn,h]
    case one => exact ih halt fb bs
    case two =>
      cases bs with
      | nil => rfl
      | cons bit bs => cases bit <;> first | exact ih halt.1 fb bs | exact ih halt.2 fb bs

private theorem observedSign {Q : Type} {d : ℕ} (T : Table Q d) (f : ℕ) (q : Q) (t : Fin d → Track) (bs : List Bool) :
    (TeamPrivateCall.evaluate T f q t bs).bind Prod.fst =
      FieldProcessor.trackReturn T (fun _ _ neg => neg) f q t bs := by
  induction f generalizing q t bs with
  | zero => rfl
  | succ f ih =>
    cases h : T q (heads t) with
    | halt a sg => cases a <;> cases bs <;> simp [TeamPrivateCall.evaluate,FieldProcessor.trackReturn,h]
    | one => simpa only [TeamPrivateCall.evaluate,FieldProcessor.trackReturn,h] using ih _ _ _
    | two =>
      cases bs with
      | nil => simp only [TeamPrivateCall.evaluate,FieldProcessor.trackReturn,h]; rfl
      | cons b bs => simp only [TeamPrivateCall.evaluate,FieldProcessor.trackReturn,h]; exact ih _ _ _

private theorem returnSigns {K Q : Type} {m : ℕ} (e : K ≃ Fin m) (c : StackCode K Q)
    (neg : Q → Bool) (f : ℕ) (q : Control Q m) (t : Fin m → SymbolTape (Option Bool)) (bs : List Bool) :
    FieldSelect.nativeReturn (table e c neg) none (fun _ _ b => b) f q t bs =
      FieldSelect.nativeReturn (table e c neg) none (terminalOutput neg) f q t bs := by
  induction f generalizing q t bs with
  | zero => rfl
  | succ f ih =>
    cases h : table e c neg q (fun i => (t i).head) with
    | halt a b =>
      have eq : b = terminalOutput neg q (fun i => (t i).head) b := by
        cases q with
        | ready q => cases hc : c q <;> simp [table,hc,terminalOutput] at h ⊢; tauto
        | idle | write => simp [table] at h
      simp only [FieldSelect.nativeReturn,h,← eq]
    | one => simpa only [FieldSelect.nativeReturn,h] using ih _ _ _
    | two =>
      cases bs with
      | nil => simp [FieldSelect.nativeReturn,h]
      | cons => simp only [FieldSelect.nativeReturn,h]; exact ih _ _ _

private noncomputable def signedMacro (gen : Fragment IO) :
    TeamSite.Macro (Control (Label (frontend gen)) (tapeCount gen)) (Option Bool)
      (tapeCount gen) CellDispatch.PrivateCell.symbolWidth where
  alphabet := CellDispatch.PrivateCell.alphabet
  digit := some
  inputTape := tapePorts gen (.inl IO.env)
  table := tapeTable gen
  start := entry gen

private theorem choiceSign {w : ℕ} (gen : Fragment IO) (n : ℕ) (words : List (Word w))
    (bs : List Bool) (sg : Bool) :
    (bs,TeamPrivateCall.sign (some sg)) ∈ choices gen n words ↔
      FieldSelect.nativeReturn (tapeTable gen) none (terminalOutput (negative (frontend gen)))
        (nativeClock n) (entry gen) (input none some (tapePorts gen (.inl IO.env)) (TeamPrivateCall.inputBits words)) bs =
        some sg := by
  let M := signedMacro gen
  let t := input none some (tapePorts gen (.inl IO.env)) (TeamPrivateCall.inputBits words)
  rw [choices,TeamPrivateCall.mem_outcomes_iff]
  have he := FieldProcessor.trackReturn_eq M (fun _ _ b => b) (nativeClock n) (entry gen) t bs
  change FieldProcessor.trackReturn (trackTable CellDispatch.PrivateCell.alphabet (tapeTable gen))
    (fun _ _ b => b) _ _ (inputTracks gen words) bs = FieldSelect.nativeReturn (tapeTable gen) none
    (fun _ _ b => b) _ _ t bs at he
  have hs := returnSigns (tapePorts gen) (program (frontend gen)) (negative (frontend gen)) (nativeClock n) (entry gen) t bs
  change _ ↔ FieldSelect.nativeReturn (tapeTable gen) none (terminalOutput (negative (frontend gen))) _ _ t bs = _
  change FieldSelect.nativeReturn (tapeTable gen) none (fun _ _ b => b) _ _ t bs =
    FieldSelect.nativeReturn (tapeTable gen) none (terminalOutput (negative (frontend gen))) _ _ t bs at hs
  rw [← hs,← he,← observedSign]
  cases hx : TeamPrivateCall.evaluate _ _ _ _ _ with
  | none => simp
  | some p => rcases p with ⟨out,u⟩; cases out with
    | none => cases sg <;> simp [TeamPrivateCall.sign]
    | some b => cases b <;> cases sg <;> simp [TeamPrivateCall.sign]

/-- Membership in the real native outcome enumeration, on the compact argument
words, equals membership in the emitted interpreter's dictionary of individual
accepting tapes. No preparatory phase consumes a branch bit. -/
theorem packed_choices_iff {w : ℕ} (gen : Fragment IO) (n : ℕ) (hw : 0 < w)
    (payload : List Bool) (ops : List CellMacro.Op) {genCost : ℕ}
    (compiled : gen.Runs genCost (io payload [] []) (io [] [] (CellMacro.stream ops).reverse))
    (time : 2 * (3*((CompactFrame.pack w payload).length*w) + genCost +
      (2*(CellMacro.stream ops).length+1)+CellMacro.budget ops) ≤ n^25) (bs : List Bool) (sg : Bool) :
    (bs,TeamPrivateCall.sign (some sg)) ∈ choices gen n (CompactFrame.pack w payload) ↔
      (bs,sg) ∈ FieldReplay.leaves CellMacro.code CellMacro.negative (CellMacro.budget ops)
        byteStart (CellMacro.bank (CellMacro.stream ops) [] []) := by
  let words := CompactFrame.pack w payload
  let wire := TeamPrivateCall.inputBits words
  let prep := frontend gen
  obtain ⟨a,ha,parsed⟩ := CompactFrame.decode_packed (src := IO.env) (dst := IO.row) (by decide) hw payload
    (io [] wire []) rfl rfl
  have image : Function.update (Function.update (io [] wire []) IO.env []) IO.row payload = io payload [] [] := by
    funext i; cases i <;> simp [io]
  rw [image] at parsed
  have pre := prefix_run (CompactFrame.decode IO.env IO.row) gen parsed compiled
  have lim : a+(genCost+(2*(CellMacro.stream ops).length+1))+CellMacro.budget ops ≤ stackClock n := by
    unfold stackClock; omega
  let t := input none some (tapePorts gen (.inl IO.env)) wire
  have bank : values (tapePorts gen) t = prep.bank (io [] wire []) := by
    rw [show t = _ from rfl,values_input]
    funext p
    cases p with
    | inl i => cases i <;> simp [Fragment.bank,io]
    | inr j => simp [Fragment.bank]
  have halt := (stack_value prep wire ops pre lim).1
  have stops := (simulation (tapePorts gen) (program prep) (negative prep) (stackClock n)
    (.inl prep.body.body.entry) t).1.2 (bank ▸ halt)
  rw [choiceSign]
  change FieldSelect.nativeReturn (tapeTable gen) none (terminalOutput (negative prep)) (nativeClock n)
    (entry gen) t bs = _ ↔ _
  have clock : 2*stackClock n ≤ nativeClock n := (Nat.mul_div_le ..).trans (Nat.le_succ _)
  change FieldSelect.nativeReturn (table (tapePorts gen) (program prep) (negative prep)) none
    (terminalOutput (negative prep)) (nativeClock n) (.ready (.inl prep.body.body.entry)) t bs = _ ↔ _
  rw [stableReturn _ _ _ stops clock,nativeReturn_iff,bank]
  let cost := a+(genCost+(2*(CellMacro.stream ops).length+1))
  let available := stackClock n - cost
  have remain : CellMacro.budget ops ≤ available := by dsimp [available,cost]; omega
  have run := TeamLink.routine_id pre (program prep) Sum.inl (.inr byteStart) (fun _ => rfl)
  change (bs,sg) ∈ FieldReplay.leaves (program prep) (negative prep) (stackClock n)
    (.inl prep.body.body.entry) (prep.bank (io [] wire [])) ↔ _
  have front := FieldSelect.leaves_segment run (negative prep) available
  change FieldReplay.leaves (program prep) (negative prep) (available+cost) (.inl prep.body.body.entry)
    (prep.bank (io [] wire [])) = FieldReplay.leaves (program prep) (negative prep) available
    (.inr byteStart) (prep.bank (io (CellMacro.stream ops) [] [])) at front
  rw [show stackClock n = available + cost by dsimp [available,cost]; omega,front]
  let store := prep.bank (io (CellMacro.stream ops) [] [])
  have hl := leaves_lift (c := CellMacro.code) (d := program prep) (bytePort prep) (bytePort_injective prep)
    Sum.inr store (negative prep) CellMacro.negative (fun _ => rfl) (fun _ => rfl)
    available byteStart (CellMacro.bank (CellMacro.stream ops) [] [])
  rw [show installStacks (bytePort prep) store (CellMacro.bank (CellMacro.stream ops) [] []) = store
    from installed prep _] at hl
  rw [hl,byteStart,stableLeaves _ _ (CellMacro.execute ops ⟨true,false⟩ [] _ le_rfl).1 remain]

end FiniteDiagonal.CellTrace.Compact

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteScalarBurst
section


/-! # The scalar-power private call on a real word burst

The return is taken from an actual TeamOpcode event and its consumed choice
list. Its little-endian arguments are exactly the scalar subtotal bits used
by the cell's guard. Padding to the last addressed machine word does not
introduce a choice or alter a field output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldScalar

open VPVNP.BurstRAM TeamPrivateTape FieldDirectory.Copies
open RoutingISA.CompactFrame (blocks length_blocks unpack_blocks)
open scoped BigOperators Classical


variable (F : Type*) [Field F] [Fintype F]

/-- An unframed argument with an independently terminated field record for each
scalar. Only the final RAM word can contain unused padding. -/
def burst (w : ℕ) (counts : Index F → List Bool) : List (Word w) :=
  let raw := packet F counts (Fintype.card F) le_rfl
  let n := (raw.length+w-1)/w
  blocks w n (raw ++ List.replicate (n*w-raw.length) false)

private theorem room {w : ℕ} (hw : 0<w) (x : ℕ) :
    x ≤ (x+w-1)/w*w ∧ (x+w-1)/w*w < x+w := by
  have h := Nat.div_add_mod (x+w-1) w
  rw [Nat.mul_comm] at h
  have hm := Nat.mod_lt (x+w-1) hw
  omega

omit [Field F] in
/-- The exact packed RAM word count for the issued private instruction. -/
theorem length_burst (w : ℕ) (counts : Index F → List Bool) :
    (burst F w counts).length = ((packet F counts (Fintype.card F) le_rfl).length+w-1)/w :=
  length_blocks ..

omit [Field F] in
/-- Reading all old words from the burst gives the complete framed arguments
followed by fewer than a machine word of zero padding. -/
theorem input_burst {w : ℕ} (hw : 0<w) (counts : Index F → List Bool) :
    let raw := packet F counts (Fintype.card F) le_rfl
    ∃ p < w, TeamPrivateCall.inputBits (burst F w counts) = raw ++ List.replicate p false := by
  intro raw
  let n := (raw.length+w-1)/w
  obtain ⟨h₁,h₂⟩ := room hw raw.length
  change raw.length ≤ n*w at h₁
  change n*w < raw.length+w at h₂
  exact ⟨n*w-raw.length,by omega,unpack_blocks w n (raw++List.replicate (n*w-raw.length) false) (by rw [List.length_append,List.length_replicate];omega)⟩

/-- The genuine RAM private callback returns its field output if and only if
the event supplied its unique empty choice string. -/
theorem event_value {w : ℕ} (hw : 0<w) (counts : Index F → List Bool) (fuel : ℕ)
    (event : TeamRAM.Event w) (old : event.old = burst F w counts)
    (bound : (packet F counts (Fintype.card F) le_rfl).length + Fintype.card F < fuel) :
    FieldProcessor.returned (routine F) (output F) fuel event =
      if event.choices.isEmpty then some (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (counts i)) else none := by
  let raw := packet F counts (Fintype.card F) le_rfl
  obtain ⟨p,_,hx⟩ := input_burst F hw counts
  have hf : fuel = raw.length+Fintype.card F+1 + (fuel-(raw.length+Fintype.card F+1)) := by
    change raw.length+Fintype.card F<fuel at bound
    omega
  unfold FieldProcessor.returned
  rw [old,hx,hf]
  exact native_value F counts (List.replicate p false) _ event.choices

omit [Field F] in
/-- At the rectangular count width, total burst size, including all fixed
headers and word padding, is linear in the count width and the RAM word width. -/
theorem burst_bit_budget {w d : ℕ} (hw : 0<w) (c : Index F → Fin d → Bool) :
    (burst F w (fun i => List.ofFn (c i))).length*w < Fintype.card F*(2*d+1)+w := by
  rw [length_burst]
  have hl := packet_length F (fun i => List.ofFn (c i)) d (by simp) (Fintype.card F) le_rfl
  rw [hl]
  exact (room hw _).2

end FieldScalar

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0258x11
section


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCellTraceBurst
section
/-! # A one-tape private field multiplier for the bit-major report burst

Each subtotal bit row visits the finite scalar table in order. A set bit multiplies
the current accumulator by the corresponding base. Between bit rows every base
is squared. The complete scan is finite control, including the accumulator ID.
The input is the ordinary terminated, padded compact RAM burst.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.Burst

open VPVNP.RAMTape VPVNP.BurstRAM CellMacro.StackTape TeamPrivateTape RoutingISA

/-- Finite control of a framed, one-input-stack scanner. -/
inductive State (k f : ℕ) where
  | tag (next : Fin (k+1)) (powers : Fin k → Fin f) (acc : Fin f)
  | bit (next : Fin k) (powers : Fin k → Fin f) (acc : Fin f)
  | done (acc : Fin f)
  | reject
  deriving Fintype

variable {F : Type*} [Field F] [Fintype F] {k : ℕ}

/-- The finite field IDs used by the scanner. -/
noncomputable abbrev idOf := Fintype.equivFin F

/-- Code scanning one framed subtotal bit at a time. Arithmetic takes place in the
finite transition table; no field operand is stored in an unbounded register. -/
noncomputable def code (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    StackCode (Fin 1) (State k (Fintype.card F))
  | .tag j powers acc =>
    if h : j.val < k then .pop 0 fun b => match b with
      | some true => .bit ⟨j.val,h⟩ powers acc
      | some false => .done acc
      | none => .reject
    else .goto (.tag 0 (fun i => idOf ((idOf.symm (powers i))^2)) acc)
  | .bit j powers acc => .pop 0 fun b => match b with
    | some set => .tag j.succ powers (if set then idOf (idOf.symm acc * idOf.symm (powers j)) else acc)
    | none => .reject
  | .done _ => .halt true
  | .reject => .halt false

/-- Field output attached to the one real successful terminal. -/
noncomputable def result : State k (Fintype.card F) → F
  | .done acc => idOf.symm acc
  | _ => 0

private abbrev store (xs : List Bool) : Stacks (Fin 1) := fun _ => xs

private theorem updateStore (xs ys : List Bool) : Function.update (store xs) 0 ys = store ys := by
  funext i
  exact Subsingleton.elim i 0 ▸ Function.update_self ..

def framed (xs : List Bool) := xs.flatMap fun b => [true,b]

private theorem fieldFrame (xs tail : List Bool) :
    CompactFrame.frameBits xs ++ tail = framed xs ++ false :: tail := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simpa only [CompactFrame.frameBits,CellMacro.FieldDecoder.frame,List.cons_append,
      framed,List.flatMap_cons,List.cons_append,List.nil_append] using congrArg (true :: b :: ·) ih

private theorem readOne (j : Fin k) (v : Fin k → F) (acc : F) (b : Bool) (tail : List Bool) :
    StackRuns (code F k) 2 (.tag j.castSucc (fun i => idOf (v i)) (idOf acc)) (store (true :: b :: tail))
      (.tag j.succ (fun i => idOf (v i)) (idOf (acc * (if b then v j else 1)))) (store tail) := by
  refine .cons (.pop (by simp only [code,Fin.val_castSucc,dite_eq_left j.isLt]; rfl)) ?_
  simp only [store,List.head?_cons,List.tail_cons,updateStore]
  refine .cons (.pop rfl) ?_
  cases b <;> simp [List.head?_cons,List.tail_cons,Equiv.symm_apply_apply,updateStore,store]
  all_goals exact .nil ..

private theorem readPrefix (v : Fin k → F) (acc : F) (bits : Fin k → Bool) (j : ℕ) (hj : j ≤ k)
    (tail : List Bool) :
    StackRuns (code F k) (2*j) (.tag 0 (fun i => idOf (v i)) (idOf acc))
      (store (framed (List.ofFn fun i : Fin j => bits (i.castLE hj)) ++ tail))
      (.tag ⟨j,by omega⟩ (fun i => idOf (v i)) (idOf (acc * ∏ i : Fin j, if bits (i.castLE hj) then v (i.castLE hj) else 1)))
      (store tail) := by
  induction j generalizing tail with
  | zero => simp [framed]; exact .nil ..
  | succ j ih =>
    let p : Fin k := ⟨j,by omega⟩
    have h := ih (by omega : j ≤ k) (true :: bits p :: tail)
    have := h.trans (readOne p v _ (bits p) tail)
    have hsmall (i : Fin j) : i.castSucc.castLE hj = i.castLE (by omega : j ≤ k) := rfl
    have hlast : (Fin.last j).castLE hj = p := rfl
    have hs : p.succ = (⟨j+1,by omega⟩ : Fin (k+1)) := rfl
    simpa only [List.ofFn_succ_last,framed,hsmall,hlast,hs,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_assoc,List.cons_append,List.nil_append,Fin.prod_univ_castSucc,Nat.mul_succ,mul_assoc]
      using this

private theorem readRow (v : Fin k → F) (acc : F) (bits : Fin k → Bool) (tail : List Bool) :
    StackRuns (code F k) (2*k+1) (.tag 0 (fun i => idOf (v i)) (idOf acc))
      (store (framed (List.ofFn bits) ++ tail))
      (.tag 0 (fun i => idOf ((v i)^2)) (idOf (acc * ∏ i, if bits i then v i else 1))) (store tail) := by
  let p := acc * ∏ i, if bits i then v i else 1
  have r := readPrefix v acc bits k (le_refl k) tail
  have last : StackRuns (code F k) 1 (.tag (Fin.last k) (fun i => idOf (v i)) (idOf p)) (store tail)
      (.tag 0 (fun i => idOf ((v i)^2)) (idOf p)) (store tail) :=
    .cons (.goto (by simp [code])) (.nil ..)
  exact r.trans last

/-- Bit-major report payload: every bit column visits all scalar IDs before the next column. -/
def payload {width : ℕ} (c : Fin width → Fin k → Bool) : List Bool :=
  (List.ofFn fun a => List.ofFn (c a)).flatten

private theorem readRows (v : Fin k → F) (acc : F) {width : ℕ} (c : Fin width → Fin k → Bool)
    (tail : List Bool) :
    StackRuns (code F k) ((2*k+1)*width) (.tag 0 (fun i => idOf (v i)) (idOf acc))
      (store (framed (payload c) ++ tail))
      (.tag 0 (fun i => idOf ((v i)^(2^width))) (idOf (acc * ∏ i, (v i)^FieldPowers.digits (List.ofFn fun a => c a i))))
      (store tail) := by
  induction width generalizing v acc with
  | zero => simp [payload,framed,FieldPowers.digits]; exact .nil ..
  | succ width ih =>
    let cv := fun i => if c 0 i then v i else 1
    have r := readRow v acc (c 0) (framed (payload (c ∘ Fin.succ)) ++ tail)
    have s := ih (fun i => (v i)^2) (acc * ∏ i, cv i) (c ∘ Fin.succ)
    have exp (i : Fin k) : (v i)^FieldPowers.digits (List.ofFn fun a => c a i) =
        cv i * ((v i)^2)^FieldPowers.digits (List.ofFn fun a : Fin width => c a.succ i) := by
      rw [List.ofFn_succ, FieldPowers.digits, pow_add, pow_mul]
      cases h : c 0 i <;> simp [cv,h]
    simp only [exp,Finset.prod_mul_distrib,← mul_assoc]
    simpa only [payload,List.ofFn_succ,List.flatten_cons,framed,List.flatMap_append,List.append_assoc,
      Function.comp_apply,pow_succ',pow_mul,Nat.mul_succ,Nat.add_comm] using r.trans s

/-- The finite table, input tape, symbol alphabet and initial scalar for the physical macro. -/
noncomputable def macroFor (v : Fin k → F) : TeamSite.Macro (Control (State k (Fintype.card F)) 1)
    (Option Bool) 1 CellDispatch.PrivateCell.symbolWidth where
  alphabet := CellDispatch.PrivateCell.alphabet
  digit := some
  inputTape := 0
  table := table (Equiv.refl (Fin 1)) (code F k) (fun _ => false)
  start := .ready (.tag 0 (fun i => idOf (v i)) (idOf 1))

/-- On a canonically packed count burst, the actual private call returns precisely one
terminal outcome, on the empty private tape. Its value is the product of all reported
powers, including when that scalar is zero. -/
theorem native_burst_return (hk : 0 < k) {w width : ℕ} (hw : 0 < w) (v : Fin k → F)
    (c : Fin width → Fin k → Bool) (extra : ℕ) (choices : List Bool) (z : F) :
    let M := macroFor v
    let burst := CompactFrame.pack w (payload c)
    let ticks := extra + ((2*k+1)*width + 2)
    FieldSelect.nativeReturn M.table M.alphabet.blank (terminalOutput result) (2*ticks) M.start
      (input M.alphabet.blank M.digit M.inputTape (TeamPrivateCall.inputBits burst)) choices = some z ↔
      choices = [] ∧ z = ∏ i, (v i)^FieldPowers.digits (List.ofFn fun a => c a i) := by
  intro M burst ticks
  change FieldSelect.nativeReturn (table (Equiv.refl (Fin 1)) (code F k) _) none
    (terminalOutput result) _ (.ready _) (input none some _ _) _ = _ ↔ _
  rw [nativeReturn_iff]
  have hinput := CellMacro.StackTape.values_input (Equiv.refl (Fin 1)) (0 : Fin 1) (TeamPrivateCall.inputBits burst)
  change values (Equiv.refl (Fin 1)) (input none some M.inputTape (TeamPrivateCall.inputBits burst)) =
    Function.update (store []) 0 (TeamPrivateCall.inputBits burst) at hinput
  rw [hinput,updateStore,show burst = CompactFrame.pack w (payload c) from rfl,CompactFrame.inputBits_pack hw,fieldFrame]
  let prod := ∏ i, (v i)^FieldPowers.digits (List.ofFn fun a => c a i)
  let pad := List.replicate (CompactFrame.padding w (payload c)) false
  have r := readRows v 1 c (false :: pad)
  have hterm : StackRuns (code F k) 1 (.tag 0 (fun i => idOf ((v i)^(2^width))) (idOf prod))
      (store (false :: pad)) (.done (idOf prod)) (store pad) := by
    refine .cons (.pop (by rw [code, dite_eq_left (show (0 : Fin (k+1)).val < k from hk)])) ?_
    simp only [store,List.head?_cons,List.tail_cons,updateStore]
    exact .nil ..
  rw [one_mul] at r
  have finished := r.trans hterm
  rw [show ticks = (extra+1) + ((2*k+1)*width+1) by dsimp [ticks]; omega,
    FieldSelect.leaves_segment finished]
  simp [FieldReplay.leaves,code,result,prod]

end FiniteDiagonal.CellTrace.Burst

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCellTrace
section
/-! # Native field factors of fully assigned sparse cells

A repeated site box has one physical subtotal report. On its unique passing
bit pattern, the fixed one-tape private scanner returns the actual product of
the selected fine-table entries. Its fetched event contributes that terminal
scalar to the physical program-counter-dependent path product.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace

open Crossing VPVNP RAMTape BurstRAM FieldDirectory TeamPrivateTape FieldProcessor RoutingISA


private theorem return_mono {Q Γ : Type} {V : Type*} {m : ℕ} (P : TapeTable Q Γ m) (blank : Γ)
    (weight : FieldSelect.Return Q Γ V m) {small big : ℕ} {q : Q} {s : Fin m → SymbolTape Γ}
    {bs : List Bool} {z : V} (h : FieldSelect.nativeReturn P blank weight small q s bs = some z)
    (hle : small ≤ big) : FieldSelect.nativeReturn P blank weight big q s bs = some z := by
  induction small generalizing big q s bs with
  | zero => simp [FieldSelect.nativeReturn] at h
  | succ t ih =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : big ≠ 0)
    cases hp : P q (fun i => (s i).head) with
    | halt => simpa only [FieldSelect.nativeReturn,hp] using h
    | one => simp only [FieldSelect.nativeReturn,hp] at h ⊢; exact ih h (by omega)
    | two =>
      cases bs with
      | nil => simp [FieldSelect.nativeReturn,hp] at h
      | cons b bs =>
        simp only [FieldSelect.nativeReturn,hp] at h ⊢
        exact ih h (by omega)

variable {F : Type*} [Field F] [Fintype F] {k width w : ℕ}

/-- The actual scalar return from a packed RAM event, with any legal larger clock,
requires no private guesses and equals the field product of its count bits. -/
theorem returned_count_burst (hk : 0 < k) (hw : 0 < w) (v : Fin k → F)
    (c : Fin width → Fin k → Bool) (ev : TeamRAM.Event w) (fuel : ℕ)
    (clock : 2*((2*k+1)*width+2) ≤ fuel) (old : ev.old = CompactFrame.pack w (Burst.payload c)) (z : F) :
    FieldProcessor.returned (Burst.macroFor v) (terminalOutput Burst.result) fuel ev = some z ↔
      ev.choices = [] ∧ z = ∏ i, (v i)^FieldPowers.digits (List.ofFn fun a => c a i) := by
  rw [FieldProcessor.returned,old]
  constructor
  · intro h
    apply (Burst.native_burst_return hk hw v c fuel ev.choices z).mp
    exact return_mono _ _ _ h (by omega)
  · intro h
    apply return_mono _ _ _ ((Burst.native_burst_return hk hw v c 0 ev.choices z).mpr h)
    simpa using clock

theorem bitDigits {n : ℕ} (a : Fin n → Bool) :
    FieldPowers.digits (List.ofFn a) = ((RAMSerialization.wordBits n).symm a).val := by
  let x := (RAMSerialization.wordBits n).symm a
  have eq : List.ofFn a = BurstRAM.wordBits x :=
    congrArg List.ofFn ((RAMSerialization.wordBits n).apply_symm_apply a).symm
  rw [eq]
  have digits (xs : List Bool) : FieldPowers.digits xs = TapeWord.value xs := by
    induction xs <;> simp [FieldPowers.digits,TapeWord.value, *]
  rw [digits,TapeWord.value_wordBits]

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {copies : ℕ} (sites : List N.Site) (tbl : N.Tables F) (a : Fin copies → N.Assignment)
  (x : Fin copies → Ports bits)

omit [Fintype P] in
/-- The report's exact IDs and multiplicities give the local entry product in copy and site order. -/
theorem counted_burst_product (c : Fin (Fintype.card F) → Fin width → Bool)
    (valid : ∀ j, (Copies.ids N sites tbl a x).count j.val = ((RAMSerialization.wordBits width).symm (c j)).val) :
    (∏ j, ((Fintype.equivFin F).symm j)^FieldPowers.digits (List.ofFn (c j))) =
      (Copies.entries N sites tbl a x).prod := by
  simp only [bitDigits,← valid]
  have inRange (i : ℕ) (hi : i ∈ Copies.ids N sites tbl a x) : i < Fintype.card F := by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hi
    exact Fin.isLt _
  rw [← FieldPowers.prod_counted (Fintype.equivFin F).symm _ inRange]
  have he (z : F) : FieldPowers.entry (Fintype.equivFin F).symm (Fintype.equivFin F z).val = z := by
    simp [FieldPowers.entry]
  simp [Copies.ids,List.map_map,Function.comp_def,he]

/-- At every fixed set of internal cable words and external ports, precisely one
sparse count report passes. Its actual native burst execution contributes the
correct field product and consumes the empty private tape. -/
theorem unique_report_native (hw : 0 < w) (fit : copies*sites.length < 2^width) :
    ∃! c : Fin (Fintype.card F) → Fin width → Bool,
      CellSparse.countsValid (Copies.bank N a x (Copies.claimBits width c))
        (Copies.directory N sites tbl copies width).reportedCounts
        ((Copies.ids N sites tbl a x).map fun i => (false,some i)) ∧
      ∀ (ev : TeamRAM.Event w) fuel, 2*((2*Fintype.card F+1)*width+2) ≤ fuel →
        ev.old = CompactFrame.pack w (Burst.payload fun i j => c j i) →
        ∀ z : F, FieldProcessor.returned (Burst.macroFor (Fintype.equivFin F).symm)
          (terminalOutput Burst.result) fuel ev = some z ↔
          ev.choices = [] ∧ z = ∏ i : Fin copies, (sites.map (N.read tbl (a i) (x i))).prod := by
  obtain ⟨c,hc,unique⟩ := Copies.unique_claims N sites tbl width fit a x
  refine ⟨c,⟨hc,?_⟩,fun other ho => unique other ho.1⟩
  intro ev fuel clock old z
  rw [returned_count_burst Fintype.card_pos hw _ _ ev fuel clock old z]
  rw [counted_burst_product N sites tbl a x c ((Copies.counts_iff ..).mp hc), Copies.entries_prod]

/-- The fetched private invocation multiplies the remaining architectural path by the
selected scalar product. All register choices and reads in the continuation are retained. -/
theorem pathProduct_count_call {pc reg arg routines : ℕ}
    (v : Fin k → F) (hk : 0 < k) (hw : 0 < w) (c : Fin width → Fin k → Bool)
    (M : TeamOpcode.Program pc reg arg routines) (pub : Fin arg → Word w)
    (lib : Fin routines → TeamSite.Macro (CellMacro.StackTape.Control (Burst.State k (Fintype.card F)) 1)
      (Option Bool) 1 CellDispatch.PrivateCell.symbolWidth)
    (ret : FieldProcessor.Returns (CellMacro.StackTape.Control (Burst.State k (Fintype.card F)) 1) (Option Bool) F 1 routines)
    (fuel : ℕ) (s next : TeamOpcode.State w pc reg) (ev : TeamRAM.Event w) (es : List (TeamRAM.Event w))
    (routine : Fin routines) (addr len target) (tag : (TeamOpcode.prepare M pub s).1 = .call routine addr len target)
    (installed : lib routine = Burst.macroFor v) (out : ret routine = terminalOutput Burst.result)
    (adv : (M.fetch pub (TeamSiteEvents.macros lib fuel) s).advance ev.choices ev.old = some (next,ev.sign))
    (clock : 2*((2*k+1)*width+2) ≤ fuel) (old : ev.old = CompactFrame.pack w (Burst.payload c))
    (tape : ev.choices = []) :
    pathProduct M pub lib ret fuel s (ev::es) =
      (∏ i, (v i)^FieldPowers.digits (List.ofFn fun j => c j i)) * pathProduct M pub lib ret fuel next es := by
  have got := (returned_count_burst hk hw v c ev fuel clock old _).mpr ⟨tape,rfl⟩
  simp only [pathProduct,foldEvents,adv,tag,eventWeight,installed,out,got,Option.getD_some]

end FiniteDiagonal.CellTrace

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteScalarCell
section
/-! # Reconstructing a checked cell weight at a fetched private opcode

The actual scalar-returning private call receives the same binary reports that
the sparse cell directory checked. For each physical assignment this recovers
the product of its field entries. Summing the joint reports gives each repeated
box its true contraction factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldScalar

open Crossing CellSparse FieldDirectory.Copies
open scoped BigOperators Classical


variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Field F] [Fintype F] {copies w d : ℕ}

/-- The exact field multiplier of the validated count bits of a repeated cell. -/
theorem checked_product (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (c : Index F → Fin d → Bool) :
    let B := directory N sites table copies d
    let z := bank N a x (claimBits d c)
    (B.weight z : F) * (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (List.ofFn (c i))) =
      scan N sites table d a x c := by
  intro B z
  rw [scan,FieldPowers.evaluate]
  apply congrArg ((B.weight z : F) * ·)
  let eqn : Index F ≃ Fin B.reportedCounts.length := finCongr (by simp [B,directory])
  rw [← eqn.prod_comp (fun i => scalar N sites table copies d i ^ FieldPowers.digits (B.reportedCounts[i].map z))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hv : scalar N sites table copies d (eqn i) = (Fintype.equivFin F).symm i := by
    unfold scalar
    exact congrArg (Fintype.equivFin F).symm (Fin.ext rfl)
  rw [hv]
  have he : (B.reportedCounts[eqn i]).map z = List.ofFn (c i) := by
    change ((List.ofFn fun v : Index F => List.ofFn (claimAddress N copies d v))[eqn i]).map z = _
    simp only [Fin.getElem_fin,List.getElem_ofFn,List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    change bank N a x (claimBits d c) (claimAddress N copies d i j) = c i j
    exact bank_claim ..
  rw [he]

/-- At any setting of the count bits, evaluating the concrete field return
on the actual RAM words gives the same multiplier as the cell's power scanner. -/
theorem event_cell (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (c : Index F → Fin d → Bool) (hw : 0<w) (e : TeamRAM.Event w) (fuel : ℕ)
    (words : e.old = burst F w (fun i => List.ofFn (c i))) (choices : e.choices = [])
    (fits : Fintype.card F*(2*d+1)+Fintype.card F < fuel) :
    let B := directory N sites table copies d
    let z := bank N a x (claimBits d c)
    (B.weight z : F) * (FieldProcessor.returned (routine F) (output F) fuel e).getD 0 =
      scan N sites table d a x c := by
  intro B z
  let counts := fun i : Index F => List.ofFn (c i)
  have hl := packet_length F counts d (by simp [counts]) (Fintype.card F) le_rfl
  rw [event_value F hw counts fuel e words (hl ▸ fits), choices]
  change (B.weight z : F) * (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (counts i)) = _
  exact checked_product N sites table a x c

/-- The two actual callback factors, the signed directory acceptance and the
field-valued private return, recover all repeated local site entries once. -/
theorem sum_events (sites : List N.Site) (table : N.Tables F) (hw : 0<w)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (fuel : ℕ) :
    let d := Nat.clog 2 (copies*sites.length+1)
    ∀ e : (Index F → Fin d → Bool) → TeamRAM.Event w,
      (∀ c, (e c).old = burst F w (fun i => List.ofFn (c i)) ∧ (e c).choices = []) →
      Fintype.card F*(2*d+1)+Fintype.card F < fuel →
      (∑ c, ((directory N sites table copies d).weight (bank N a x (claimBits d c)) : F) *
        (FieldProcessor.returned (routine F) (output F) fuel (e c)).getD 0) =
      ∏ i, (sites.map (N.read table (a i) (x i))).prod := by
  intro d e he hf
  have each c := event_cell N sites table a x c hw (e c) fuel (he c).1 (he c).2 hf
  exact (Finset.sum_congr rfl fun c _ => each c).trans (sum_scan N sites table a x)

end FieldScalar

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0272x0
section


-- SOURCE OAI.Computability.BorderVNP.FiniteScalarRounds
section
/-! # One ordinary packed burst for all finite-field subtotals

The private scalar routine receives the same packed Boolean format already
written by the team RAM. Digits occur in bit-major order, so one full round
visits every scalar at a common binary place. The current base for each
position belongs to finite control and is squared when the round finishes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteScalarRounds

open TeamPrivateTape TeamPrivateValue RoutingISA
open scoped Classical BigOperators

/-- Field-position number, current bases at every position, and product so far. -/
structure Registers (k : ℕ) where
  /-- Scalar whose binary digit is being read. -/
  position : Fin k
  /-- Current power of each field element, encoded by its ordinal. -/
  bases : Fin k → Fin k
  /-- Accumulated field product, encoded by its ordinal. -/
  product : Fin k
  deriving DecidableEq, Fintype

/-- The routine expects either the next presence bit or the following data bit. -/
inductive Phase (k : ℕ) where
  | tag (r : Registers k)
  | data (r : Registers k)
  deriving DecidableEq, Fintype

variable (F : Type*) [Field F] [Fintype F]
/-- An ordinal in the fixed enumeration of the coefficient field. -/
abbrev Index (F : Type*) [Fintype F] := Fin (Fintype.card F)
noncomputable abbrev number (a : F) := Fintype.equivFin F a
noncomputable abbrev element (a : Index F) := (Fintype.equivFin F).symm a
def zero : Index F := ⟨0,Fintype.card_pos⟩

/-- Encode mathematical field registers as finite control labels. -/
noncomputable def regs (i : Index F) (bases : Index F → F) (acc : F) : Registers (Fintype.card F) :=
  ⟨i,fun j => number F (bases j),number F acc⟩

/-- Visit the next scalar and square every current base on wraparound. -/
noncomputable def advance (r : Registers (Fintype.card F)) (bit : Bool) : Registers (Fintype.card F) :=
  let acc := element F r.product * (if bit then element F (r.bases r.position) else 1)
  if h : r.position.val+1 < Fintype.card F then ⟨⟨r.position.val+1,h⟩,r.bases,number F acc⟩
  else ⟨zero F,fun j => number F ((element F (r.bases j))^2),number F acc⟩

def move (next : Phase (Fintype.card F)) (sym : Fin 1 → Option Bool) :
    TapeChoice (Phase (Fintype.card F)) (Option Bool) 1 := .one ⟨next,sym,fun _ => some true⟩

/-- The single fixed native table used at the scalar macro identifier. A terminator
in a partial round rejects, and the final padding of a packed RAM word is ignored. -/
noncomputable def table : TapeTable (Phase (Fintype.card F)) (Option Bool) 1
  | .tag r, sym => match sym 0 with
    | none => .halt false false
    | some false => .halt (decide (r.position.val = 0)) false
    | some true => move F (.data r) sym
  | .data r, sym => match sym 0 with
    | none => .halt false false
    | some b => move F (.tag (advance F r b)) sym

/-- The authentic return value in an accepting final control. -/
noncomputable def result : FieldSelect.Return (Phase (Fintype.card F)) (Option Bool) F 1
  | .tag r, _, _ => element F r.product
  | .data _, _, _ => 0

/-- A single three-symbol, one-tape private opcode computes all scalar classes. -/
noncomputable def routine : TeamSite.Macro (Phase (Fintype.card F)) (Option Bool) 1 (Fintype.card (Option Bool)) :=
  ⟨Alphabet.ofFintype none,some,0,table F,.tag (regs F (zero F) (element F) 1)⟩

/-- Claims on the real external bank in bit-major order. -/
def stream {d : ℕ} (c : Index F → Fin d → Bool) : List Bool :=
  (List.ofFn fun j : Fin d => List.ofFn fun i : Index F => c i j).flatten

omit [Field F] in
/-- The source interval for the ordinary compact writer has exactly one bit per
scalar and binary place. -/
theorem stream_length {d : ℕ} (c : Index F → Fin d → Bool) :
    (stream F c).length = d*Fintype.card F := by
  simp [stream,List.length_flatten,List.map_ofFn,Function.comp_def]

private noncomputable def partialRow (j : ℕ) (hj : j ≤ Fintype.card F) (values : Index F → F)
    (acc : F) (bits : Index F → Bool) : Registers (Fintype.card F) :=
  let total := acc * ∏ i : Fin j, if bits (i.castLE hj) then values (i.castLE hj) else 1
  if h : j < Fintype.card F then regs F ⟨j,h⟩ values total
  else regs F (zero F) (fun i => (values i)^2) total

private theorem fold_prefix (j : ℕ) (hj : j ≤ Fintype.card F) (values : Index F → F) (acc : F)
    (bits : Index F → Bool) :
    (List.ofFn fun i : Fin j => bits (i.castLE hj)).foldl (advance F) (regs F (zero F) values acc) =
      partialRow F j hj values acc bits := by
  induction j with
  | zero => simp [partialRow,zero, Fintype.card_pos]
  | succ j ih =>
    let hle : j ≤ Fintype.card F := by omega
    have hlt : j < Fintype.card F := by omega
    let i : Index F := ⟨j,hlt⟩
    let subtot := ∏ k : Fin j, if bits (k.castLE hle) then values (k.castLE hle) else 1
    rw [List.ofFn_succ',List.concat_eq_append,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change advance F ((List.ofFn fun z : Fin j => bits (z.castLE hle)).foldl (advance F) _) (bits i) = _
    rw [ih hle]
    unfold partialRow
    rw [dite_eq_left hlt,Fin.prod_univ_castSucc]
    change advance F (regs F i values (acc*subtot)) (bits i) =
      if h : j+1 < Fintype.card F then regs F ⟨j+1,h⟩ values (acc*(subtot*(if bits i then values i else 1)))
      else regs F (zero F) (fun z => (values z)^2) (acc*(subtot*(if bits i then values i else 1)))
    simp only [advance,regs,i,number,element,Equiv.symm_apply_apply,mul_assoc]

private theorem fold_line (values : Index F → F) (acc : F) (bs : Index F → Bool) :
    (List.ofFn bs).foldl (advance F) (regs F (zero F) values acc) =
      regs F (zero F) (fun i => values i^2) (acc * ∏ i, if bs i then values i else 1) := by
  simpa only [partialRow,lt_self_iff_false,dite_false,Fin.castLE_refl] using
    fold_prefix F (Fintype.card F) le_rfl values acc bs

/-- Processing a rectangular stream returns to the first scalar position. Every
reported little-endian count has contributed the indicated power, including zero bases. -/
theorem fold_stream {d : ℕ} (c : Index F → Fin d → Bool) (values : Index F → F) (acc : F) :
    (stream F c).foldl (advance F) (regs F (zero F) values acc) =
      regs F (zero F) (fun i => values i^(2^d))
        (acc*∏ i, values i ^ FieldPowers.digits (List.ofFn (c i))) := by
  induction d generalizing values acc with
  | zero => simp [stream,FieldPowers.digits]
  | succ d ih =>
    change (List.ofFn (fun j : Fin (d+1) => List.ofFn (fun i => c i j))).flatten.foldl _ _ = _
    rw [List.ofFn_succ,List.flatten_cons,List.foldl_append,fold_line]
    let tail (i : Index F) (j : Fin d) := c i j.succ
    change (stream F tail).foldl _ _ = _
    rw [ih]
    have ex (i : Index F) : values i ^ FieldPowers.digits (List.ofFn (c i)) =
        (if c i 0 then values i else 1) * (values i^2) ^ FieldPowers.digits (List.ofFn (tail i)) := by
      rw [List.ofFn_succ,FieldPowers.digits,pow_add,pow_mul]
      cases c i 0 <;> simp [tail]
    have sq (i) : (values i^2)^(2^d) = values i^(2^(d+1)) := by
      rw [←pow_mul,pow_succ (2:ℕ) d,Nat.mul_comm 2 (2^d)]
    simp only [ex,Finset.prod_mul_distrib,mul_assoc,sq]

private def view (left : List (Option Bool)) (xs : List Bool) : Fin 1 → SymbolTape (Option Bool) :=
  fun _ => ⟨left,(xs.map some).head?.getD none,(xs.map some).tail⟩

private theorem raw_read (bits pad choices : List Bool) (left : List (Option Bool)) (slack : ℕ)
    (r : Registers (Fintype.card F)) :
    let out := bits.foldl (advance F) r
    FieldSelect.nativeReturn (table F) none (result F) (2*bits.length+1+slack) (.tag r)
      (view left (CompactFrame.frameBits bits ++ pad)) choices =
      if out.position.val=0 ∧ choices.isEmpty then some (element F out.product) else none := by
  intro out
  induction bits generalizing r left with
  | nil =>
    rw [show 2*List.length ([] : List Bool)+1+slack = slack+1 by simp;omega]
    simp [out,FieldSelect.nativeReturn,CompactFrame.frameBits,CellMacro.FieldDecoder.frame,view,table,result]
  | cons b bs ih =>
    rw [show 2*(b::bs).length+1+slack = (2*bs.length+1+slack)+1+1 by simp;omega]
    simp only [FieldSelect.nativeReturn,CompactFrame.frameBits,CellMacro.FieldDecoder.frame,List.cons_append,
      view,List.map_cons,List.head?_cons,Option.getD_some,table,move]
    exact ih (some b::some true::left) (advance F r b)

/-- The native team routine reads the existing ISA writer's exact contiguous
word burst. On its only choice string it returns the field product of the claims. -/
theorem event_value {w d : ℕ} (hw : 0<w) (c : Index F → Fin d → Bool) (e : TeamRAM.Event w) (fuel : ℕ)
    (words : e.old = CompactFrame.pack w (stream F c)) (budget : 2*d*Fintype.card F < fuel) :
    FieldProcessor.returned (routine F) (result F) fuel e =
      if e.choices.isEmpty then some (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (List.ofFn (c i))) else none := by
  let bs := stream F c
  have he : 2*bs.length+1 + (fuel-(2*bs.length+1)) = fuel := by
    dsimp only [bs]; rw [stream_length,←Nat.mul_assoc];omega
  have hx := CompactFrame.inputBits_pack hw bs
  let raw := CompactFrame.frameBits bs ++ List.replicate (CompactFrame.padding w bs) false
  have head : input none some (0 : Fin 1) raw = view [] raw := by funext i; simp [input,view,Subsingleton.elim i 0]
  unfold FieldProcessor.returned
  rw [words,hx,←he]
  change FieldSelect.nativeReturn (table F) none (result F) _ (.tag (regs F (zero F) (element F) 1)) (input none some 0 raw) e.choices = _
  rw [head,raw_read,fold_stream]
  simp [zero,regs,number,element]

private theorem bounded_view (fuel : ℕ) (q : Phase (Fintype.card F))
    (left : List (Option Bool)) (xs : List Bool) (fits : xs.length < fuel) :
    TapeStops (table F) none fuel q (view left xs) := by
  induction fuel generalizing q left xs with
  | zero => omega
  | succ f ih =>
    cases xs with
    | nil => cases q <;> simp [TapeStops,table,view]
    | cons x xs =>
      have bound : xs.length < f := by simpa using fits
      cases q with
      | tag r =>
        cases x with
        | false => simp [TapeStops,table,view]
        | true => exact ih (.data r) (some true::left) xs bound
      | data r => exact ih (.tag (advance F r x)) (some x::left) xs bound

/-- The private boundedness guard holds on every possible word burst as soon as
there is one native tick beyond its bit length. Malformed tables and incomplete
final rounds therefore cannot overrun the clock. -/
theorem bounded {w : ℕ} (vs : List (VPVNP.BurstRAM.Word w)) (fuel : ℕ) (fits : vs.length*w < fuel) :
    (routine F).bounded fuel vs := by
  let xs := TeamPrivateCall.inputBits vs
  have he : input none some (0 : Fin 1) xs = view [] xs := by funext i; simp [input,view,Subsingleton.elim i 0]
  change TapeStops (table F) none fuel (.tag _) (input none some 0 xs)
  rw [he]
  exact bounded_view F fuel _ [] xs (by simpa only [xs,TeamPrivateCall.inputBits_length] using fits)

end FiniteScalarRounds

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteScalarRoundCell
section
/-! # Finite-field cell return from the checked compact input writer

The suffix of the actual external assignment contains one Boolean word per
subtotal digit. The already installed compact word writer reads that entire
suffix once. Its field-valued private call supplies precisely the coefficient
needed by the original local bit network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteScalarRounds

open Crossing FieldDirectory.Copies VPVNP.BurstRAM RoutingISA
open scoped Classical BigOperators

variable {F : Type*} [Field F] [Fintype F] {w d : ℕ}

omit [Field F] in
/-- The physical subtotal array is exactly the bit-major word supplied to the
existing compact writer, at every index of the source interval. -/
theorem stream_eq_ofFn (c : Index F → Fin d → Bool) :
    stream F c = List.ofFn fun i : Fin (d*Fintype.card F) => claimBits d c i.val := by
  rw [List.ofFn_mul]
  unfold stream
  congr 2
  funext j
  apply congrArg List.ofFn
  funext v
  have he : j.val*Fintype.card F+v.val = (finProdFinEquiv (j,v)).val := by
    change _ = v.val+Fintype.card F*j.val
    ring
  change c v j = claimBits d c (j.val*Fintype.card F+v.val)
  rw [he]
  simp only [claimBits,(finProdFinEquiv (j,v)).isLt,dite_true,Fin.eta,Equiv.symm_apply_apply]

omit [Field F] in
/-- An exact source directory suffices for the existing physical word writer. -/
theorem source (m : Memory w) (start : ℕ) (c : Index F → Fin d → Bool)
    (read : ∀ j : Fin (d*Fintype.card F), (m (start+j.val)).val = (claimBits d c j.val).toNat) :
    CompactWrite.Source m start (stream F c) := by
  rw [stream_eq_ofFn]
  intro i hi
  have h := read ⟨i,by simpa using hi⟩
  simpa only [List.getElem_ofFn] using h

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits) {copies : ℕ}

/-- After the true subtotal suffix has been packed by the native writer, the
one private callback contributes the entire field multiplier for this cell. -/
theorem returned_cell (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (c : Index F → Fin d → Bool)
    (hw : 0<w) (e : TeamRAM.Event w) (fuel : ℕ)
    (words : e.old = CompactFrame.pack w (stream F c)) (choices : e.choices = [])
    (fits : 2*d*Fintype.card F < fuel) :
    let B := directory N sites table copies d
    let z := bank N a x (claimBits d c)
    (B.weight z : F) * (FieldProcessor.returned (routine F) (result F) fuel e).getD 0 =
      scan N sites table d a x c := by
  intro B z
  rw [event_value F hw c e fuel words fits,choices]
  exact FieldScalar.checked_product N sites table a x c

/-- Summing the joint reports in the actual field callback recovers precisely
the repeated local tensor product, with no factor for rejected reports. -/
theorem sum_returns (sites : List N.Site) (table : N.Tables F) (hw : 0<w)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (fuel : ℕ) :
    let d := Nat.clog 2 (copies*sites.length+1)
    ∀ e : (Index F → Fin d → Bool) → TeamRAM.Event w,
      (∀ c, (e c).old = CompactFrame.pack w (stream F c) ∧ (e c).choices = []) →
      2*d*Fintype.card F < fuel →
      (∑ c, ((directory N sites table copies d).weight (bank N a x (claimBits d c)) : F) *
        (FieldProcessor.returned (routine F) (result F) fuel (e c)).getD 0) =
      ∏ i, (sites.map (N.read table (a i) (x i))).prod := by
  intro d e he hf
  exact (Finset.sum_congr rfl fun c _ => returned_cell N sites table a x c hw (e c) fuel (he c).1 (he c).2 hf).trans
    (sum_scan N sites table a x)

end FiniteScalarRounds

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteScalarLibrary
section
/-! # A common native library for the signed cell and its field output

The ordinary cell interpreter and the finite-field scalar scanner both use
blank/zero/one symbols. Their controls embed disjointly in one finite state
type. The scalar routine scans one of the cell interpreter's tapes and leaves
every other tape stationary, preserving its bounded running time and original
choice strings.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteScalarLibrary

open TeamPrivateTape TeamPrivateValue TeamSite VPVNP.BurstRAM
open scoped Classical

variable {Q R Γ : Type} {m g : ℕ} {F : Type*} [Field F] [Fintype F]

def changeControl (f : Q → R) (c : TapeCommand Q Γ m) : TapeCommand R Γ m :=
  ⟨f c.next,c.write,c.direction⟩

private theorem changed_next (f : Q → R) (c : TapeCommand Q Γ m) : (changeControl f c).next = f c.next := rfl

private theorem changed_apply (f : Q → R) (c : TapeCommand Q Γ m) (blank : Γ) (ts : Fin m → SymbolTape Γ) :
    (changeControl f c).apply blank ts = c.apply blank ts := rfl

def changeChoice (f : Q → R) : TapeChoice Q Γ m → TapeChoice R Γ m
  | .halt a b => .halt a b
  | .one c => .one (changeControl f c)
  | .two l r => .two (changeControl f l) (changeControl f r)

/-- Install the original native cell table on the left summand. -/
def leftTable (P : TapeTable Q Γ m) : TapeTable (Q ⊕ R) Γ m
  | .inl q, x => changeChoice Sum.inl (P q x)
  | .inr _, _ => .halt false false

/-- The original private routine uses the same symbols, input, head arrangement,
and signed halt convention on the common control. -/
def leftMacro (M : Macro Q Γ m g) : Macro (Q ⊕ R) Γ m g :=
  ⟨M.alphabet,M.digit,M.inputTape,leftTable M.table,.inl M.start⟩

/-- Include an original field-return convention on the corresponding control summand. -/
def leftReturn (w : FieldSelect.Return Q Γ F m) : FieldSelect.Return (Q ⊕ R) Γ F m
  | .inl q, x, b => w q x b
  | .inr _, _, _ => 0

omit [Fintype F] in
/-- All original field-returning paths survive the embedding with identical
terminal outputs, cutoff and private bits. -/
theorem left_value (P : TapeTable Q Γ m) (blank : Γ) (w : FieldSelect.Return Q Γ F m)
    (f : ℕ) (q : Q) (ts : Fin m → SymbolTape Γ) (bs : List Bool) :
    FieldSelect.nativeReturn (leftTable (R := R) P) blank (leftReturn w) f (.inl q) ts bs =
      FieldSelect.nativeReturn P blank w f q ts bs := by
  induction f generalizing q ts bs with
  | zero => rfl
  | succ f ih =>
    cases h : P q (fun i => (ts i).head) with
    | halt a b => simp [FieldSelect.nativeReturn,leftTable,changeChoice,leftReturn,h]
    | one c => simpa only [FieldSelect.nativeReturn,leftTable,changeChoice,h,changed_next,changed_apply] using ih c.next (c.apply blank ts) bs
    | two l r => cases bs with
      | nil => simp [FieldSelect.nativeReturn,leftTable,changeChoice,h]
      | cons b bs => cases b <;> simp [FieldSelect.nativeReturn,leftTable,changeChoice,h,changed_next,changed_apply,ih]

/-- The unchanged signed cell routine satisfies exactly the same native bound. -/
theorem left_bounded (P : TapeTable Q Γ m) (blank : Γ) (f : ℕ) (q : Q) (ts : Fin m → SymbolTape Γ) :
    TapeStops (leftTable (R := R) P) blank f (.inl q) ts ↔ TapeStops P blank f q ts := by
  induction f generalizing q ts with
  | zero => rfl
  | succ f ih =>
    cases h : P q (fun i => (ts i).head) <;> simp only [TapeStops,leftTable,changeChoice,h,changed_next,changed_apply,ih]

private def trackControl (f : Q → R) (c : Command Q m) : Command R m := ⟨f c.next,c.write,c.direction⟩

private theorem track_left (a : Alphabet Γ g) (P : TapeTable Q Γ m) (q : Q) (bs : Fin (m*g) → Bool) :
    trackTable a (leftTable (R := R) P) (.inl q) bs =
      match trackTable a P q bs with
      | .halt x y => .halt x y
      | .one c => .one (trackControl Sum.inl c)
      | .two l r => .two (trackControl Sum.inl l) (trackControl Sum.inl r) := by
  simp only [trackTable,leftTable]
  cases P q (fun i => a.read (fun j => bs (finProdFinEquiv (i,j)))) <;> rfl

private theorem left_eval (M : Macro Q Γ m g) (f : ℕ) (q : Q) (ts : Fin (m*g) → Track) (bs : List Bool) :
    TeamPrivateCall.evaluate (trackTable M.alphabet (leftTable (R := R) M.table)) f (.inl q) ts bs =
      TeamPrivateCall.evaluate (trackTable M.alphabet M.table) f q ts bs := by
  induction f generalizing q ts bs with
  | zero => rfl
  | succ f ih =>
    rw [TeamPrivateCall.evaluate,TeamPrivateCall.evaluate,track_left]
    cases op : trackTable M.alphabet M.table q (heads ts) with
    | halt x y => rfl
    | one c => exact ih c.next (c.apply ts) bs
    | two l r => cases bs with
      | nil => rfl
      | cons b bs => cases b <;> apply ih

/-- The originally issued signed RAM call returns its same sign, including zero
and invalid or timed-out arguments, after embedding in the combined library. -/
theorem left_eval_eq {w : ℕ} (M : Macro Q Γ m g) (f : ℕ) (vs : List (Word w)) (bs : List Bool) :
    (leftMacro (R := R) M).eval f vs bs = M.eval f vs bs := by
  unfold Macro.eval
  exact congrArg (Option.map _) (left_eval (R := R) M f M.start (M.initial vs) bs)

/-- Widen a command of the one-tape field routine to the fixed caller
architecture. The other scanned symbols and head positions are preserved. -/
def rightCommand (tape : Fin m) (sym : Fin m → Γ) (c : TapeCommand R Γ 1) : TapeCommand (Q ⊕ R) Γ m :=
  ⟨.inr c.next,Function.update sym tape (c.write 0),fun i => if i=tape then c.direction 0 else none⟩

private theorem right_next (tape : Fin m) (sym : Fin m → Γ) (c : TapeCommand R Γ 1) :
    (rightCommand (Q := Q) tape sym c).next = Sum.inr c.next := rfl

/-- Use one designated tape for all native field-input symbols. -/
def rightTable (tape : Fin m) (P : TapeTable R Γ 1) : TapeTable (Q ⊕ R) Γ m
  | .inl _, _ => .halt false false
  | .inr q, sym => match P q (fun _ => sym tape) with
    | .halt a b => .halt a b
    | .one c => .one (rightCommand tape sym c)
    | .two l r => .two (rightCommand tape sym l) (rightCommand tape sym r)

/-- Recover the scalar return from the one active symbol tape and right control. -/
def rightReturn (tape : Fin m) (out : FieldSelect.Return R Γ F 1) : FieldSelect.Return (Q ⊕ R) Γ F m
  | .inr q, sym, b => out q (fun _ => sym tape) b
  | .inl _, _, _ => 0

private theorem active_move (tape : Fin m) (blank : Γ) (ts : Fin m → SymbolTape Γ) (c : TapeCommand R Γ 1) :
    (fun _ : Fin 1 => ((rightCommand (Q := Q) tape (fun i => (ts i).head) c).apply blank ts) tape) =
      c.apply blank (fun _ => ts tape) := by
  funext i
  have hi : i=0 := Subsingleton.elim ..
  simp [rightCommand,TapeCommand.apply,hi]

omit [Fintype F] in
/-- Widening the scalar routine preserves its field result on all choice strings. -/
theorem right_value (tape : Fin m) (P : TapeTable R Γ 1) (blank : Γ) (out : FieldSelect.Return R Γ F 1)
    (fuel : ℕ) (q : R) (ts : Fin m → SymbolTape Γ) (choices : List Bool) :
    FieldSelect.nativeReturn (rightTable (Q := Q) tape P) blank (rightReturn tape out) fuel (.inr q) ts choices =
      FieldSelect.nativeReturn P blank out fuel q (fun _ => ts tape) choices := by
  induction fuel generalizing q ts choices with
  | zero => rfl
  | succ f ih =>
    cases op : P q (fun _ => (ts tape).head) with
    | halt a b => simp [FieldSelect.nativeReturn,rightTable,rightReturn,op]
    | one c => simp only [FieldSelect.nativeReturn,rightTable,op,right_next,ih,active_move]
    | two l r =>
      cases choices with
      | nil => simp [FieldSelect.nativeReturn,rightTable,op]
      | cons b bs => cases b <;> simp only [FieldSelect.nativeReturn,rightTable,op,Bool.false_eq_true,
          ite_false,ite_true,right_next,ih,active_move]

/-- All branches of the widened routine still halt at the same native cutoff. -/
theorem right_bounded (tape : Fin m) (P : TapeTable R Γ 1) (blank : Γ) (f : ℕ) (q : R) (ts : Fin m → SymbolTape Γ) :
    TapeStops (rightTable (Q := Q) tape P) blank f (.inr q) ts ↔ TapeStops P blank f q (fun _ => ts tape) := by
  induction f generalizing q ts with
  | zero => rfl
  | succ f ih =>
    cases op : P q (fun _ => (ts tape).head) <;> simp only [TapeStops,rightTable,op,right_next,ih,active_move]

end FiniteScalarLibrary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteScalarLibraryCalls
section
/-! # Two real private opcodes in the finite-field team

The compact signed validator stays at its original identifiers. Identifier one
runs the bit-major field reader on one tape of the same architecture. It gives a
positive signed RAM return and supplies the genuine field value to the weighted
processor when its actual count word burst is valid.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteScalarLibrary

open TeamSite TeamPrivateTape TeamPrivateValue VPVNP.BurstRAM
open scoped Classical

/-- Number of binary tracks for blank, zero, and one on a native tape. -/
abbrev AlphabetWidth := Fintype.card (Option Bool)
variable {Q : Type} {m w d : ℕ} (F : Type*) [Field F] [Fintype F]
/-- The finite control labels of both installed kinds of private routine. -/
abbrev Control (Q : Type) (F : Type*) [Fintype F] := Q ⊕ FiniteScalarRounds.Phase (Fintype.card F)

/-- Widen the scalar routine to the cell's existing tape count and symbol width. -/
noncomputable def scalarMacro (tape : Fin m) : Macro (Control Q F) (Option Bool) m AlphabetWidth :=
  let M := FiniteScalarRounds.routine F
  ⟨M.alphabet,M.digit,tape,rightTable tape M.table,.inr M.start⟩

/-- Overlay the scalar routine at identifier one without changing any existing
cell validation or administrative routine at the other identifiers. -/
noncomputable def combine (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth) :
    Fin 8 → Macro (Control Q F) (Option Bool) m AlphabetWidth :=
  fun i => if i=1 then scalarMacro F (lib i).inputTape else leftMacro (lib i)

/-- The installed field terminals on the exact same combined library. -/
noncomputable def returns (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth)
    (old : FieldProcessor.Returns Q (Option Bool) F m 8) :
    FieldProcessor.Returns (Control Q F) (Option Bool) F m 8 :=
  fun i => if i=1 then rightReturn (lib i).inputTape (FiniteScalarRounds.result F) else leftReturn (old i)

/-- A call at any original signed opcode retains its old RAM result. -/
theorem original_eval (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth) (j : Fin 8) (hj : j ≠ 1)
    (fuel : ℕ) (vs : List (Word w)) (choices : List Bool) :
    (combine F lib j).eval fuel vs choices = (lib j).eval fuel vs choices := by
  rw [combine,ite_eq_right hj,left_eval_eq]

/-- All non-scalar routine cutoffs still use the original native clock. -/
theorem original_bounded (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth) (j : Fin 8) (hj : j ≠ 1)
    (fuel : ℕ) (vs : List (Word w)) :
    (combine F lib j).bounded fuel vs ↔ (lib j).bounded fuel vs := by
  rw [combine,ite_eq_right hj]
  exact left_bounded ..

private theorem one_input (tape : Fin m) (bs : List Bool) :
    (fun _ : Fin 1 => input none some tape bs tape) = input none some (0 : Fin 1) bs := by
  funext i
  have hi : i=0 := Subsingleton.elim ..
  simp [input,hi]

/-- The added private opcode halts within one native tick per available input bit. -/
theorem scalar_bounded (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth)
    (fuel : ℕ) (vs : List (Word w)) (fits : vs.length*w < fuel) :
    (combine F lib 1).bounded fuel vs := by
  rw [combine,ite_eq_left rfl]
  unfold Macro.bounded scalarMacro
  rw [right_bounded]
  change TapeStops (FiniteScalarRounds.table F) none fuel _ (fun _ => input none some (lib 1).inputTape (TeamPrivateCall.inputBits vs) (lib 1).inputTape)
  rw [one_input]
  exact FiniteScalarRounds.bounded F vs fuel fits

/-- The field return of the actual combined opcode reads precisely the word
array produced by the existing compact writer. -/
theorem scalar_return (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth)
    (old : FieldProcessor.Returns Q (Option Bool) F m 8)
    (c : FiniteScalarRounds.Index F → Fin d → Bool) (hw : 0<w) (event : TeamRAM.Event w) (fuel : ℕ)
    (words : event.old = RoutingISA.CompactFrame.pack w (FiniteScalarRounds.stream F c))
    (fits : 2*d*Fintype.card F < fuel) :
    FieldProcessor.returned (combine F lib 1) (returns F lib old 1) fuel event =
      if event.choices.isEmpty then some (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (List.ofFn (c i))) else none := by
  simp only [combine,returns,ite_true,scalarMacro,FieldProcessor.returned,right_value]
  change FieldSelect.nativeReturn (FiniteScalarRounds.table F) none (FiniteScalarRounds.result F) fuel _
    (fun _ => input none some (lib 1).inputTape (TeamPrivateCall.inputBits event.old) (lib 1).inputTape) event.choices = _
  rw [one_input]
  exact FiniteScalarRounds.event_value F hw c event fuel words fits

/-- Non-scalar field outputs, even outside the prime field, are left unchanged. -/
theorem original_return (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth)
    (old : FieldProcessor.Returns Q (Option Bool) F m 8) (j : Fin 8) (hj : j≠1) (fuel : ℕ) (event : TeamRAM.Event w) :
    FieldProcessor.returned (combine F lib j) (returns F lib old j) fuel event =
      FieldProcessor.returned (lib j) (old j) fuel event := by
  simp only [combine,returns,hj,ite_false,FieldProcessor.returned,leftMacro,left_value]

end FiniteScalarLibrary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteScalarLibrarySign
section
/-! # Exact signed path of the finite-field scalar opcode

The word-RAM still asks its private routine for a signed outcome. On the
canonically packed count interval the field-returning opcode has one accepting
empty choice string, positive in that signed control, even if its actual scalar
output is zero. Every nonempty choice tape is rejected.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteScalarLibrary

open TeamPrivateTape TeamSite VPVNP.BurstRAM

variable {F : Type*} [Field F] [Fintype F] {Q : Type} {m w d : ℕ}

/-- A deterministic bit-track table with a positive sign at every accepting halt. -/
private def Positive {S : Type} {k : ℕ} (P : Table S k) := ∀ q heads,
  match P q heads with
  | .halt _ sign => sign = false
  | .one _ => True
  | .two .. => False

private def positiveSymbol {S Γ : Type} {k : ℕ} : TapeChoice S Γ k → Prop
  | .halt _ b => b=false
  | .one _ => True
  | .two .. => False

private theorem round_rows (q : FiniteScalarRounds.Phase (Fintype.card F)) (h : Fin 1 → Option Bool) :
    positiveSymbol (FiniteScalarRounds.table F q h) := by
  cases q <;> cases val : h 0 <;> first
    | (simp only [FiniteScalarRounds.table,val,positiveSymbol]; trivial)
    | (rename_i b; cases b <;> simp only [FiniteScalarRounds.table,val,positiveSymbol])
  trivial

private theorem scalar_rows (tape : Fin m) :
    let M := scalarMacro (Q := Q) F tape
    Positive (trackTable M.alphabet M.table) := by
  intro M q heads
  have rule (v : Control Q F) (sym : Fin m → Option Bool) : positiveSymbol (M.table v sym) := by
    cases v with
    | inl _ => rfl
    | inr z =>
      change positiveSymbol (rightTable _ (FiniteScalarRounds.table F) (.inr z) sym)
      have hs := round_rows z (fun _ => sym tape)
      cases h : FiniteScalarRounds.table F z (fun _ => sym tape) <;> simp only [rightTable,h,positiveSymbol] at hs ⊢; exact hs
  let sym := fun i => M.alphabet.read (fun j => heads (finProdFinEquiv (i,j)))
  have hs := rule q sym
  unfold trackTable
  cases h : M.table q sym <;> simp only [sym,h,positiveSymbol] at hs ⊢; exact hs

private theorem nonempty_rejected {S : Type} {k : ℕ} (P : Table S k) (pos : Positive P)
    (f : ℕ) (q : S) (t : Fin k → Track) (b : Bool) (bs : List Bool) :
    TeamPrivateCall.evaluate P f q t (b::bs) = none := by
  induction f generalizing q t with
  | zero => rfl
  | succ f ih =>
    have pp := pos q (heads t)
    cases h : P q (heads t) with
    | halt ok sg => simp [TeamPrivateCall.evaluate,h]
    | one c => simpa only [TeamPrivateCall.evaluate,h] using ih c.next (c.apply t)
    | two l r => simp [h] at pp

omit [Field F] [Fintype F] in
private theorem positive_halt {S : Type} {k : ℕ} (P : Table S k) (pos : Positive P)
    (weight : S → (Fin k → Bool) → Bool → F) (fuel : ℕ) (q : S) (ts : Fin k → Track) (v : F)
    (accept : FieldProcessor.trackReturn P weight fuel q ts [] = some v) :
    ∃ u, TeamPrivateCall.evaluate P fuel q ts [] = some (some false,u) := by
  induction fuel generalizing q ts with
  | zero => simp [FieldProcessor.trackReturn] at accept
  | succ fuel ih =>
    have pp := pos q (heads ts)
    cases h : P q (heads ts) with
    | halt ok sg =>
      have sign : sg=false := by simpa only [h] using pp
      cases ok with
      | false => simp [FieldProcessor.trackReturn,h] at accept
      | true => exact ⟨ts,by simp [TeamPrivateCall.evaluate,h,sign]⟩
    | one c => simpa only [TeamPrivateCall.evaluate,h] using ih c.next (c.apply ts) (by simpa only [FieldProcessor.trackReturn,h] using accept)
    | two l r => simp [h] at pp

/-- Exact signed acceptance of the fetched scalar routine on the authentic
word-RAM interval. Surplus bits cannot create a second accepted path. -/
theorem scalar_eval (F : Type*) [Field F] [Fintype F]
    (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth) (c : FiniteScalarRounds.Index F → Fin d → Bool)
    (hw : 0<w) (fuel : ℕ) (budget : 2*d*Fintype.card F < fuel) (bs : List Bool) :
    (combine F lib 1).eval fuel (RoutingISA.CompactFrame.pack w (FiniteScalarRounds.stream F c)) bs =
      if bs.isEmpty then some .plus else none := by
  let M := scalarMacro (Q := Q) F (lib 1).inputTape
  let T := trackTable M.alphabet M.table
  let vs := RoutingISA.CompactFrame.pack w (FiniteScalarRounds.stream F c)
  have hp : Positive T := scalar_rows _
  rw [combine,ite_eq_left rfl]
  change (TeamPrivateCall.evaluate T fuel M.start (M.initial vs) bs).map _ = _
  cases bs with
  | cons b bs => rw [nonempty_rejected T hp]; rfl
  | nil =>
    let ew := rightReturn (Q := Q) (lib 1).inputTape (FiniteScalarRounds.result F)
    let E : TeamRAM.Event w := ⟨.burst 0 vs.length,vs,[],.plus⟩
    have hr := scalar_return F lib (fun _ _ _ _ => 1) c hw E fuel rfl budget
    change FieldSelect.nativeReturn M.table M.alphabet.blank ew fuel M.start
      (input M.alphabet.blank M.digit M.inputTape (TeamPrivateCall.inputBits vs)) [] = some _ at hr
    have ht := (FieldProcessor.trackReturn_eq M ew fuel M.start
      (input M.alphabet.blank M.digit M.inputTape (TeamPrivateCall.inputBits vs)) []).trans hr
    obtain ⟨u,h⟩ := positive_halt T hp _ fuel M.start (M.initial vs) _ ht
    rw [h]
    rfl

/-- The actual library passed to the finite team instruction at slot one. -/
theorem macro_one (F : Type*) [Field F] [Fintype F]
    (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth) (c : FiniteScalarRounds.Index F → Fin d → Bool)
    (hw : 0<w) (fuel : ℕ) (budget : 2*d*Fintype.card F < fuel) (bs : List Bool) :
    TeamSiteEvents.macros (combine F lib) fuel 1 (RoutingISA.CompactFrame.pack w (FiniteScalarRounds.stream F c)) bs =
      if bs.isEmpty then some .plus else none :=
  scalar_eval F lib c hw fuel budget bs

end FiniteScalarLibrary

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0307x3
section


-- SOURCE OAI.Computability.BorderVNP.CellPrivateTranslate
section
/-! # Fixed private translation from sparse typed packets to the cell evaluator

The initial packet holds one copy of each original site table and contains
no generator program. The deterministic private machine resolves the public
box references, constructs the repeated-site and profile checks, and prints
the specialized compact validator. Its input and output registers are
separate from the external wire bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- The compiler bounds a profile's selector width by the number of stored
terms. Every profile generated from a crossing decomposition satisfies this bound. -/
def checkedProgram (D : Directory) (k : ℕ) : Stmt :=
  .seq (.loop (.lit k) (.fixed .guess))
    (.seq D.clipProfiles.recordGuards (.seq (sweep (factorBody 0) D.blocks 0) D.countGuards))

/-- On the paper's profile encodings, the checked program equals the full signed validator. -/
theorem checkedProgram_eq (D : Directory) (k : ℕ) (h : D.ProfileWidths) :
    checkedProgram D k = D.program k := by
  rw [checkedProgram,D.clipProfiles_eq h]
  rfl

/-- Real procedure constructing every signed site-box fragment in scan order. -/
noncomputable def factorSweep : Statement Typed.directory (fun D => sweep (factorBody 0) D.blocks 0) :=
  Local.sweepStmt .signed (Procedure.identity Typed.directory)
    (Procedure.constant Typed.directory Local.paramsCode (0,0,0))

/-- Real procedure that prints the gadget-identifier range check with the actual
number of reported positions. -/
noncomputable def rangeSweep : Statement Typed.directory Directory.rangeGuard := by
  let count := (Procedure.listLength Typed.naturals []).comp getReports
  exact Local.sweepStmt .range (Procedure.identity Typed.directory)
    (count.pair (Procedure.constant Typed.directory (prodCode Nat.bits Nat.bits) (0,0)))

/-- The private guessing prefix depends only on the binary wire-count field. -/
noncomputable def guessPrefix : Statement Nat.bits (fun k => .loop (.lit k) (.fixed .guess)) :=
  loopStmt (litAddr (Procedure.identity Nat.bits)) (constStmt Nat.bits (.fixed .guess))

/-- All physical validity and sign checks on the isolated typed directory. -/
noncomputable def checkStmt : Statement Typed.directory (fun D =>
    .seq D.clipProfiles.recordGuards (.seq (sweep (factorBody 0) D.blocks 0) D.countGuards)) :=
  seqStmt getRecordGuards (seqStmt factorSweep
    (seqStmt rangeSweep (subtotalGuardsStmt (Procedure.identity Typed.directory))))

/-- Native deterministic code constructs the complete compact validator on
the actual typed registers. All loop bounds and offsets depend on the data. -/
noncomputable def programStmt : Statement Typed.input (fun x => checkedProgram x.2 x.1) :=
  seqStmt (guessPrefix.comp (Procedure.first Nat.bits Typed.directory))
    (checkStmt.comp (Procedure.second Nat.bits Typed.directory))

/-- Full physical procedure, starting on the sparse wire packet itself. -/
noncomputable def compiler : Procedure (fun x : ℕ × Directory => bits x.2 x.1) id
    (fun x => CellMacro.Generator.serialized 8 (checkedProgram x.2 x.1)) :=
  programStmt.comp Native.decoder

end CellSparse.Packet.Emit

namespace CellPrivate

open CellSparse CellMacro.Generator ExactQuantumFactoring.BitStackProgram
open VPVNP.RAMTape

/-- One fixed finite stack procedure consumes the packet and returns the
chronological serialized program on the output register. -/
noncomputable def translate : Fragment IO :=
  (PrivateProcedure.call Packet.Emit.compiler IO.row).seq (Fragment.moveWord .row .out)

/-- Actual per-input private time, including both moves between clean stack banks. -/
noncomputable def translateClock (D : Directory) (k : ℕ) : ℕ :=
  Packet.Emit.compiler.cost (k,D) + 8*(Packet.bits D k).length +
    16*(serialized 8 (Packet.Emit.checkedProgram D k)).length + 18

/-- Starting from a well-formed sparse cell packet, the actual finite translator
returns the complete requested program and retains all external wire values. -/
theorem translate_run (D : Directory) (k : ℕ) (ext : List Bool) (widths : D.ProfileWidths) :
    ∃ t ≤ translateClock D k, translate.Runs t (io (Packet.bits D k) ext [])
      (io [] ext (serialized 8 (D.program k))) := by
  let out := serialized 8 (Packet.Emit.checkedProgram D k)
  let s := io (Packet.bits D k) ext []
  have hc := Packet.Emit.compiler.ticks_cost (k,D)
  obtain ⟨t,ht,hr⟩ := PrivateProcedure.call_runs Packet.Emit.compiler IO.row hc s rfl
  have hrow : Function.update s IO.row out = io out ext [] := by
    funext p
    cases p <;> rfl
  change (PrivateProcedure.call Packet.Emit.compiler IO.row).Runs t s (Function.update s IO.row out) at hr
  rw [hrow] at hr
  obtain ⟨u,hu,hm⟩ := Fragment.moveWord_run (src:=IO.row) (dst:=IO.out) (by decide) (io out ext []) rfl
  have hout : Function.update (Function.update (io out ext []) IO.row []) IO.out out = io [] ext out := by
    funext p
    cases p <;> rfl
  change (Fragment.moveWord IO.row IO.out).Runs u (io out ext [])
    (Function.update (Function.update (io out ext []) IO.row []) IO.out out) at hm
  rw [hout] at hm
  refine ⟨t+u, ?_, ?_⟩
  · change t ≤ Packet.Emit.compiler.cost (k,D) + 8*(Packet.bits D k).length+8*out.length+12 at ht
    change u ≤ 2*(4*out.length+3) at hu
    change t+u ≤ Packet.Emit.compiler.cost (k,D) + 8*(Packet.bits D k).length + 16*out.length + 18
    omega
  · have h := Fragment.runs_seq _ _ hr hm
    simpa only [translate,s,out,Packet.Emit.checkedProgram_eq D k widths] using h

end CellPrivate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCellTraceAssignment
section
/-! # Private assignments in the native cell-checker trace

Private wire guesses form a fixed-length prefix of the consumed choice tape.
External bits are deterministic and consume no choice. After fixing the prefix,
the signed sum of the remaining checker leaves is precisely the sparse
directory entry at that wire assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.Compact

open VPVNP RAMTape BurstRAM RoutingISA RoutingISA.CompactMachine
open CellMacro CellMacro.Generator CellSparse


/-- All successfully consumed bytecode tapes, with the Boolean terminal sign. -/
def instructionTraces (ops : List Op) (f : Flags) (v : List Bool) :=
  FieldReplay.leaves code CellMacro.negative (budget ops) (f,.fetch) (bank (stream ops) v [])

/-- A nonbranching opcode changes the flags and value stack without consuming a choice. -/
theorem deterministic (o : Op) (ho : o ≠ .guess) (ops : List Op) (f : Flags) (v : List Bool) :
    instructionTraces (o::ops) f v =
      instructionTraces ops (o.effect f v false).1 (o.effect f v false).2 := by
  obtain ⟨d,hd,run⟩ := deterministic_run o ho f (stream ops) v
  have h : budget ops ≤ budget (o::ops) - d := by simp [budget] at *; omega
  change FieldReplay.leaves code CellMacro.negative (budget (o::ops)) (f,.fetch)
    (bank (o.bits ++ stream ops) v []) = _
  rw [show budget (o::ops) = (budget (o::ops)-d)+d by simp [budget] at *; omega,FieldSelect.leaves_segment run]
  exact stableLeaves _ _ (CellMacro.execute ops _ _ _ le_rfl).1 h

private theorem literalPrefix (bits : List Bool) (ops : List Op) (f : Flags) (v : List Bool) :
    instructionTraces (bits.map Op.literal ++ ops) f v = instructionTraces ops f (bits.reverse ++ v) := by
  induction bits generalizing v with
  | nil => rfl
  | cons b bits ih =>
    rw [List.map_cons,List.cons_append,deterministic (.literal b) (by intro h; cases h)]
    simpa [Op.effect] using ih (b::v)

/-- A genuine guess consumes one leading bit and pushes precisely that bit. -/
theorem guess (ops : List Op) (f : Flags) (v : List Bool) (bs : List Bool) (sg : Bool) :
    (bs,sg) ∈ instructionTraces (.guess::ops) f v ↔
      ∃ b tail, bs = b::tail ∧ (tail,sg) ∈ instructionTraces ops f (b::v) := by
  let n := budget ops
  have h : budget (.guess::ops) = (n+1+1)+2 := by simp [n,budget,Op.ticks]; omega
  change (bs,sg) ∈ FieldReplay.leaves code CellMacro.negative _ (f,.fetch)
    (bank (Op.guess.bits ++ stream ops) v []) ↔ _
  rw [h,FieldSelect.leaves_segment (guess_decode f (stream ops) v)]
  rw [FieldReplay.mem_choose_iff _ _ _ _ _ _ _ (show code (f,.choose) = _ from rfl)]
  simp only [FieldReplay.leaves,CellMacro.code,setValues]
  cases bs with
  | nil => simp
  | cons b bs => cases b <;> simp [instructionTraces,n,bank]

/-- The first bits in chronological order are exactly the private wire bits in
reverse address order. Every remaining bit belongs to the sparse validator. -/
theorem guess_prefix (k : ℕ) (ops : List Op) (f : Flags) (v bs : List Bool) (sg : Bool) :
    (bs,sg) ∈ instructionTraces (List.replicate k .guess ++ ops) f v ↔
      k ≤ bs.length ∧ (bs.drop k,sg) ∈ instructionTraces ops f ((bs.take k).reverse ++ v) := by
  induction k generalizing v bs with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,guess]
    cases bs with
    | nil => simp
    | cons b bs => simp [ih,List.reverse_cons,List.append_assoc]

/-- The directory's traces conditioned on one particular wire assignment.
Its temporary guesses are still ordinary native choice tapes. -/
def assignmentTails (D : Directory) (e : List ℕ) (wires external : List Bool) :=
  instructionTraces (D.checkAssignment.expand e) ⟨true,false⟩ (wires ++ external)

private theorem program_eq (D : Directory) (k : ℕ) (e : List ℕ) :
    (D.program k).expand e = List.replicate k .guess ++ D.checkAssignment.expand e := by
  simp [Directory.program,Stmt.expand,NatExpr.eval,List.flatMap_def,List.map_const']

/-- Decode the true private-wire assignment and the exact remaining choice
tape from a successful trace of the fully seeded directory. -/
theorem directory_prefix (D : Directory) (k : ℕ) (external : List Bool) (e : List ℕ)
    (bs : List Bool) (sg : Bool) :
    (bs,sg) ∈ instructionTraces ((withExternal external (D.program k)).expand e) ⟨true,false⟩ [] ↔
      k ≤ bs.length ∧ (bs.drop k,sg) ∈ assignmentTails D e (bs.take k).reverse external := by
  rw [withExternal,expand_push,literalPrefix,List.reverse_reverse,List.append_nil,program_eq,guess_prefix]
  rfl

/-- Every returning native tape in the physical checker has the advertised
wire prefix and exactly one chronological residual tape. The converse
constructs a true private call trace for every such residual tape. -/
theorem native_assignment_iff {w : ℕ} (gen : Fragment IO) (n : ℕ) (hw : 0 < w)
    (payload : List Bool) (D : Directory) (k : ℕ) (external : List Bool) (e : List ℕ) {genCost : ℕ}
    (compiled : gen.Runs genCost (io payload [] [])
      (io [] [] (stream ((withExternal external (D.program k)).expand e)).reverse))
    (time : let ops := (withExternal external (D.program k)).expand e
      2*(3*((CompactFrame.pack w payload).length*w)+genCost+(2*(stream ops).length+1)+budget ops) ≤ n^25)
    (bs : List Bool) (sg : Bool) :
    (bs,TeamPrivateCall.sign (some sg)) ∈ choices gen n (CompactFrame.pack w payload) ↔
      k ≤ bs.length ∧ (bs.drop k,sg) ∈ assignmentTails D e (bs.take k).reverse external := by
  rw [packed_choices_iff gen n hw payload _ compiled time]
  exact directory_prefix D k external e bs sg

/-- A prescribed assignment and residual checker tape encode a unique full
native tape, including the order in which guessed wires are pushed onto the stack. -/
theorem native_assignment_encode {w : ℕ} (gen : Fragment IO) (n : ℕ) (hw : 0 < w)
    (payload : List Bool) (D : Directory) {k : ℕ} (external : List Bool) (e : List ℕ) {genCost : ℕ}
    (compiled : gen.Runs genCost (io payload [] [])
      (io [] [] (stream ((withExternal external (D.program k)).expand e)).reverse))
    (time : let ops := (withExternal external (D.program k)).expand e
      2*(3*((CompactFrame.pack w payload).length*w)+genCost+(2*(stream ops).length+1)+budget ops) ≤ n^25)
    (x : Fin k → Bool) (tail : List Bool) (sg : Bool) :
    ((List.ofFn x).reverse ++ tail,TeamPrivateCall.sign (some sg)) ∈ choices gen n (CompactFrame.pack w payload) ↔
      (tail,sg) ∈ assignmentTails D e (List.ofFn x) external := by
  rw [native_assignment_iff gen n hw payload D k external e compiled time]
  have hlen : (List.ofFn x).reverse.length = k := by simp
  have hd : ((List.ofFn x).reverse ++ tail).drop k = tail := by
    simpa only [hlen] using (List.drop_left (l₁ := (List.ofFn x).reverse) (l₂ := tail))
  have ht : ((List.ofFn x).reverse ++ tail).take k = (List.ofFn x).reverse := by
    simpa only [hlen] using (List.take_left (l₁ := (List.ofFn x).reverse) (l₂ := tail))
  simp [hd,ht]

/-- Native choices of the fixed typed directory translator and evaluator, with
the metadata parser, literal seeding and clock of the actual library slot. -/
theorem typed_native_assignment {w n : ℕ} (D : Directory) (k : ℕ) (external : List Bool)
    (width : 0 < w) (profile : D.ProfileWidths)
    (time : let payload := Packet.input D k external
      let ops := (withExternal external (D.program k)).expand []
      2*(3*((CompactFrame.pack w payload).length*w)+
        CompactPacket.generationCost 8 (Packet.bits D k) external (D.program k) (CellPrivate.translateClock D k)+
        (2*(stream ops).length+1)+budget ops) ≤ n^25)
    (x : Fin k → Bool) (tail : List Bool) (sg : Bool) :
    ((List.ofFn x).reverse ++ tail,TeamPrivateCall.sign (some sg)) ∈
      choices (CompactPacket.driver CellPrivate.translate 8 3) n (CompactFrame.pack w (Packet.input D k external)) ↔
      (tail,sg) ∈ assignmentTails D [] (List.ofFn x) external := by
  obtain ⟨t,ht,translation⟩ := CellPrivate.translate_run D k external profile
  obtain ⟨cost,hc,run⟩ := CompactPacket.driver_run CellPrivate.translate 8 3 (Packet.bits D k)
    external (D.program k) (D.program_fitsDepth k) translation
  apply native_assignment_encode _ n width _ D external [] run _ x tail sg
  dsimp only [Packet.input,CompactPacket.generationCost] at time hc ⊢
  omega

private theorem signedSum {K Q : Type} [DecidableEq K] (C : StackCode K Q) (neg : Q → Bool)
    (t : ℕ) (q : Q) (s : Stacks K) :
    (∑ p ∈ FieldReplay.leaves C neg t q s, TeamTape.haltWeight true p.2) = TeamStack.paths C neg t q s := by
  induction t generalizing q s with
  | zero => simp [TeamStack.paths,FieldReplay.leaves]
  | succ t ih =>
    cases h : C q with
    | choose l r =>
      simp only [TeamStack.paths,FieldReplay.leaves,h,Finset.sum_disjUnion,Finset.sum_map]
      exact congrArg₂ (·+·) (ih l s) (ih r s)
    | halt a => cases a <;> simp [TeamStack.paths,FieldReplay.leaves,h,TeamTape.haltWeight]
    | _ => simp [TeamStack.paths,FieldReplay.leaves,h,ih]

/-- Summing actual residual native paths for one fixed wire assignment gives
its signed directory weight. Distinct wire assignments are separated before
any sum over the auxiliary checker choices. -/
theorem assignmentTails_sum (D : Directory) (e : List ℕ) (wires external : List Bool) :
    (∑ p ∈ assignmentTails D e wires external, TeamTape.haltWeight true p.2) =
      D.weight (lookup (wires ++ external)) := by
  rw [assignmentTails,instructionTraces,signedSum,(CellMacro.execute _ _ _ _ le_rfl).2,D.value_checkAssignment]
  simp [TeamTape.haltWeight]

end FiniteDiagonal.CellTrace.Compact

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCellTraceCopied
section
/-! # Connecting repeated field boxes to one private wire-guess prefix

The repeated box addresses each copy's interior and exterior wires together.
The private interpreter instead guesses one contiguous prefix. Guess the entire
repeated wire interval and use one strided equality record to tie every exterior
position to its delivered literal. The actual bit-major joint report follows
the delivered exterior bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.Copied

open Crossing CellSparse FieldDirectory VPVNP.RAMSerialization
open scoped Classical BigOperators

variable {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network d P bits)

/-- The private edge lanes of one copy. -/
abbrev Internal := Σ e : N.Edge, Fin (N.width e)
/-- The supplied port lanes of one copy. -/
abbrev Supplied (bits : P → ℕ) := Σ p : P, Fin (bits p)

noncomputable def index {copies : ℕ} (i : Fin copies) (wire : Wire N) : Fin (Copies.width N copies) :=
  finProdFinEquiv (i,wireNumber N wire)

/-- Every initial guessed bit is an interior or exterior lane of exactly one copy. -/
noncomputable def guessedEquiv (copies : ℕ) :
    (Fin copies → N.Assignment) × (Fin copies → Ports bits) ≃ (Fin (Copies.width N copies) → Bool) where
  toFun pair j :=
    let i := finProdFinEquiv.symm j
    match (wireNumber N).symm i.2 with
    | .inl ⟨e,k⟩ => pair.1 i.1 e k
    | .inr ⟨p,k⟩ => pair.2 i.1 p k
  invFun f := (fun i e k => f (index N i (.inl ⟨e,k⟩)), fun i p k => f (index N i (.inr ⟨p,k⟩)))
  left_inv := by
    rintro ⟨a,y⟩
    apply Prod.ext <;> funext i v k <;> simp only [index,Equiv.symm_apply_apply]
  right_inv := by
    intro g
    funext j
    obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective j
    obtain ⟨u,rfl⟩ := (wireNumber N).surjective k
    cases u <;> simp [index]

/-- Supplied lanes arrive in copy order, then the directory's exterior-bit order. -/
noncomputable def publicBits {copies : ℕ} (x : Fin copies → Ports bits) : List Bool :=
  List.ofFn fun j : Fin (copies * Fintype.card (Supplied bits)) =>
    let i := finProdFinEquiv.symm j
    let p := (Fintype.equivFin (Supplied bits)).symm i.2
    x i.1 p.1 p.2

variable {F : Type*} [Fintype F]

/-- Same payload as the single-tape field scalar multiplier. -/
def reportBits {w : ℕ} (c : Fin (Fintype.card F) → Fin w → Bool) :=
  Burst.payload fun i j => c j i

theorem reportBits_eq {w : ℕ} (c : Fin (Fintype.card F) → Fin w → Bool) :
    reportBits c = List.ofFn fun j : Fin (w*Fintype.card F) =>
      c (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1 := by
  rw [List.ofFn_mul]
  unfold reportBits Burst.payload
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  symm
  simpa only [finProdFinEquiv,Equiv.coe_fn_mk,Nat.add_comm,Nat.mul_comm] using
    congrArg (fun z : Fin w × Fin (Fintype.card F) => c z.2 z.1) (finProdFinEquiv.symm_apply_apply (i,j))

/-- The native external literal stack includes the delivered boundary and joint subtotal. -/
noncomputable def external {copies w : ℕ} (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :=
  publicBits x ++ reportBits c

/-- Source and destination of the repeated equality row tying each guessed exterior lane. -/
noncomputable def guessedPort : CellSparse.Port :=
  ⟨Fintype.card (Internal N),Fintype.card (Wire N),1⟩

/-- Beginning and stride of the corresponding delivered exterior lane. -/
noncomputable def deliveredPort (copies : ℕ) : CellSparse.Port :=
  ⟨Copies.width N copies,Fintype.card (Supplied bits),1⟩

/-- Both repetitions use a single stored table list and a single stored tie
record for all exterior lanes, independent of the multiplicity. -/
noncomputable def directory (sites : List N.Site) (table : N.Tables F) (copies w : ℕ) : Directory :=
  let original := Copies.directory N sites table copies w
  { original with
    records := .equal copies (Fintype.card (Supplied bits)) (guessedPort N) (deliveredPort N copies) :: original.records
    reportedCounts := original.reportedCounts.map (List.map (copies * Fintype.card (Supplied bits) + ·)) }

theorem lookupPrefix {k : ℕ} (f : Fin k → Bool) (tail : List Bool) (i : Fin k) :
    CellSparse.lookup (List.ofFn f ++ tail) i.val = f i := by
  simp only [CellSparse.lookup,List.head?_drop,List.getElem?_append_left (by simp : i.val < (List.ofFn f).length),
    List.getElem?_ofFn,dite_eq_left i.isLt,Fin.eta,Option.getD_some]

theorem lookupSuffix {k : ℕ} (f : Fin k → Bool) (tail : List Bool) (i : ℕ) :
    CellSparse.lookup (List.ofFn f ++ tail) (k+i) = CellSparse.lookup tail i := by
  simp only [CellSparse.lookup,List.head?_drop,List.getElem?_append_right (by simp : (List.ofFn f).length ≤ k+i),
    List.length_ofFn,Nat.add_sub_cancel_left]

/-- Every physical wire address in the interpreter's stack agrees with the
repeated field-box bank. The supplied suffix remains present verbatim. -/
theorem lookup_guessed {copies : ℕ} (a : Fin copies → N.Assignment) (y : Fin copies → Ports bits) (tail : List Bool) :
    CellSparse.lookup (List.ofFn (guessedEquiv N copies (a,y)) ++ tail) = Copies.bank N a y (CellSparse.lookup tail) := by
  funext j
  by_cases h : j < Copies.width N copies
  · let i : Fin (Copies.width N copies) := ⟨j,h⟩
    rw [lookupPrefix (guessedEquiv N copies (a,y)) tail i]
    simp only [Copies.bank,dite_eq_left h,FieldDirectory.bank,Fin.eta]
    rw [dite_eq_left ((finProdFinEquiv.symm (⟨j,h⟩ : Fin (copies*Fintype.card (Wire N)))).2.isLt)]
    rfl
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [lookupSuffix,Copies.bank,dite_eq_right (by omega),Nat.add_sub_cancel_left]

private theorem guessed_read {copies : ℕ} (a : Fin copies → N.Assignment) (y : Fin copies → Ports bits)
    (tail : List Bool) (i : Fin copies) (j : Fin (Fintype.card (Supplied bits))) :
    CellSparse.lookup (List.ofFn (guessedEquiv N copies (a,y)) ++ tail) ((guessedPort N).atBit i.val j.val) =
      let p := (Fintype.equivFin (Supplied bits)).symm j
      y i p.1 p.2 := by
  let p := (Fintype.equivFin (Supplied bits)).symm j
  have pos : (guessedPort N).atBit i.val j.val = (index N i (.inr p)).val := by
    simp [guessedPort,CellSparse.Port.atBit,index,number_external,p,Nat.add_comm,Nat.mul_comm]; omega
  rw [pos,lookupPrefix]
  simp [guessedEquiv,index,p]

private theorem delivered_read {copies w : ℕ} (g : Fin (Copies.width N copies) → Bool)
    (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool)
    (i : Fin copies) (j : Fin (Fintype.card (Supplied bits))) :
    CellSparse.lookup (List.ofFn g ++ external x c) ((deliveredPort N copies).atBit i.val j.val) =
      let p := (Fintype.equivFin (Supplied bits)).symm j
      x i p.1 p.2 := by
  have pos : (deliveredPort N copies).atBit i.val j.val = Copies.width N copies + (finProdFinEquiv (i,j)).val := by
    simp [deliveredPort,CellSparse.Port.atBit,Nat.add_comm,Nat.mul_comm]; omega
  rw [pos,lookupSuffix,external,publicBits,lookupPrefix]
  let read := fun (u : Fin copies × Fin (Fintype.card (Supplied bits))) =>
    let p := (Fintype.equivFin (Supplied bits)).symm u.2
    x u.1 p.1 p.2
  exact congrArg read (finProdFinEquiv.symm_apply_apply (i,j))

/-- The one repeated public record admits precisely the guessed exterior
bits supplied on this actual external literal stack. -/
theorem ties_iff {copies w : ℕ} (a : Fin copies → N.Assignment) (y x : Fin copies → Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) :
    equalValid (CellSparse.lookup (List.ofFn (guessedEquiv N copies (a,y)) ++ external x c))
      copies (Fintype.card (Supplied bits)) (guessedPort N) (deliveredPort N copies) ↔ y = x := by
  constructor
  · intro h
    funext i p k
    let j := Fintype.equivFin (Supplied bits) ⟨p,k⟩
    have hj := h i.val i.isLt j.val j.isLt
    rw [guessed_read N a y _ i j,delivered_read N _ x c i j] at hj
    let ly := fun s : Supplied bits => y i s.1 s.2
    let lx := fun s : Supplied bits => x i s.1 s.2
    have he := (Fintype.equivFin (Supplied bits)).symm_apply_apply ⟨p,k⟩
    exact (congrArg ly he).symm.trans (hj.trans (congrArg lx he))
  · rintro rfl i hi j hj
    exact (guessed_read N a y _ ⟨i,hi⟩ ⟨j,hj⟩).trans (delivered_read N _ y c ⟨i,hi⟩ ⟨j,hj⟩).symm

/-- For every interior assignment there is exactly one aligned full guess
prefix, and every aligned prefix decodes to exactly one interior assignment. -/
noncomputable def alignedEquiv {copies w : ℕ} (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    (Fin copies → N.Assignment) ≃ {g : Fin (Copies.width N copies) → Bool //
      equalValid (CellSparse.lookup (List.ofFn g ++ external x c)) copies (Fintype.card (Supplied bits))
        (guessedPort N) (deliveredPort N copies)} where
  toFun a := ⟨guessedEquiv N copies (a,x),(ties_iff N a x x c).mpr rfl⟩
  invFun g := ((guessedEquiv N copies).symm g.val).1
  left_inv := by intro a; simp
  right_inv := by
    rintro ⟨g,hg⟩
    obtain ⟨⟨a,y⟩,rfl⟩ := (guessedEquiv N copies).surjective g
    have hy := (ties_iff N a y x c).mp hg
    subst y
    apply Subtype.ext
    simp

/-- The shifted joint-report address reads exactly its bit in the suffix of the
actual interpreter stack and in the original repeated-box validator. -/
theorem report_read {copies w : ℕ} (g : Fin (Copies.width N copies) → Bool) (x : Fin copies → Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) (v : Fin (Fintype.card F)) (i : Fin w) :
    lookup (List.ofFn g ++ external x c) (copies*Fintype.card (Supplied bits)+Copies.claimAddress N copies w v i) =
      c v i := by
  have h : copies*Fintype.card (Supplied bits)+Copies.claimAddress N copies w v i =
    Copies.width N copies + (copies*Fintype.card (Supplied bits)+(finProdFinEquiv (i,v)).val) := by
    unfold Copies.claimAddress; omega
  rw [h,lookupSuffix,external,publicBits,lookupSuffix,reportBits_eq]
  simp only [lookup,List.head?_drop,List.getElem?_ofFn,dite_eq_left (finProdFinEquiv (i,v)).isLt,
    Fin.eta,Option.getD_some]
  exact congrArg (fun z : Fin w × Fin (Fintype.card F) => c z.2 z.1) (finProdFinEquiv.symm_apply_apply (i,v))

private theorem wordShift (b old : ℕ → Bool) (shift : ℕ) (as : List ℕ)
    (h : ∀ i ∈ as, b (shift+i) = old i) :
    word b (as.map (shift+·)) = word old as := by
  induction as with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons,word,word,h i List.mem_cons_self,ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]



/-- The literal field-directory entry of an aligned guessed prefix is exactly
the original repeated-box entry. Every prefix with a false exterior guess
contributes zero, even if its guessed field counts happen to pass. -/
theorem directory_weight {copies w : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (y x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    (directory N sites table copies w).weight
        (lookup (List.ofFn (guessedEquiv N copies (a,y)) ++ external x c)) =
      if y = x then (Copies.directory N sites table copies w).weight (Copies.bank N a x (Copies.claimBits w c)) else 0 := by
  let b := lookup (List.ofFn (guessedEquiv N copies (a,y)) ++ external x c)
  let old := Copies.bank N a y (Copies.claimBits w c)
  let B := Copies.directory N sites table copies w
  let D := directory N sites table copies w
  let obs := (Copies.ids N sites table a y).map fun j => (false,some j)
  have hd : D.observations b = some obs := by
    change B.observations b = some obs
    dsimp only [b]
    rw [lookup_guessed]
    apply Copies.observations
  have ho : B.observations old = some obs := Copies.observations N sites table w a y (Copies.claimBits w c)
  have hguard : ((∀ r ∈ D.records, r.Valid D.boxes b) ↔ y = x) := by
    simpa [D,directory,Copies.directory,Record.Valid] using (ties_iff N a y x c)
  have recOld : ∀ r ∈ B.records, r.Valid B.boxes old := by simp [B,Copies.directory,Record.Valid]
  have hw (row : List ℕ) (hr : row ∈ B.reportedCounts) :
      word b (row.map (copies*Fintype.card (Supplied bits)+·)) = word old row := by
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hr
    apply wordShift
    intro j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact (report_read N _ x c v i).trans (FieldDirectory.Copies.bank_claim N a y c v i).symm
  have counts : (countsValid b D.reportedCounts obs ↔ countsValid old B.reportedCounts obs) := by
    change countsValid b (B.reportedCounts.map (List.map (copies*Fintype.card (Supplied bits)+·))) obs ↔ _
    constructor
    · rintro ⟨hr,hc⟩
      refine ⟨by simpa using hr,fun i => ?_⟩
      have hi := hc ⟨i.val,by simp⟩
      simpa only [Fin.getElem_fin,List.getElem_map,hw _ (List.getElem_mem _)] using hi
    · rintro ⟨hr,hc⟩
      refine ⟨by simpa using hr,fun i => ?_⟩
      have hi := hc ⟨i.val,by simpa using i.isLt⟩
      simpa only [Fin.getElem_fin,List.getElem_map,hw _ (List.getElem_mem _)] using hi
  by_cases hy : y = x
  · subst y
    change D.weight b = if x = x then B.weight old else 0
    have hg : ((∀ r ∈ D.records, r.Valid D.boxes b) ∧ countsValid b D.reportedCounts obs) ↔
      ((∀ r ∈ B.records, r.Valid B.boxes old) ∧ countsValid old B.reportedCounts obs) :=
      ⟨fun h => ⟨recOld,counts.mp h.2⟩,fun h => ⟨hguard.mpr rfl,counts.mpr h.2⟩⟩
    simp only [ite_true,Directory.weight,hd,ho,hg]
  · change D.weight b = if y = x then _ else 0
    have bad : ¬((∀ r ∈ D.records, r.Valid D.boxes b) ∧ countsValid b D.reportedCounts obs) := fun h => hy (hguard.mp h.1)
    simp only [ite_eq_right hy,Directory.weight,hd,ite_eq_right bad]

/-- Conditioning on the true interior and guessed boundary before summing
residual native checker tapes gives the guarded repeated-box entry. -/
theorem residual_sum {copies w : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (y x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    (∑ p ∈ Compact.assignmentTails (directory N sites table copies w) [] (List.ofFn (guessedEquiv N copies (a,y)))
      (external x c), TeamTape.haltWeight true p.2) =
      if y = x then (Copies.directory N sites table copies w).weight (Copies.bank N a x (Copies.claimBits w c)) else 0 :=
  (Compact.assignmentTails_sum ..).trans (directory_weight ..)

end FiniteDiagonal.CellTrace.Copied

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0300x0
section


-- SOURCE OAI.Computability.BorderVNP.CellEmitAddressCost
section
/-! # Sharp clocks for construction of private arithmetic-address templates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open CellMacro.Generator (exprBits)
open RationalHitting.StackLanguage (codeWord)


variable {α : Type} {ea : α → List Bool} {a b : α → NatExpr} {n : α → ℕ}

/-- Largest actual charge among the nine address layouts used by the fixed
depth-eight generator. -/
noncomputable def addrMeter (p : Address ea a) (x : α) : ℕ :=
  (Finset.range 9).sup (fun d => (p d).meter x)

/-- Every layout read by the native generator lies in this common maximum. -/
theorem meter_le_addrMeter (p : Address ea a) (x : α) {d : ℕ} (hd : d ≤ 8) :
    (p d).meter x ≤ addrMeter p x := by
  unfold addrMeter
  exact Finset.le_sup (f := fun k => (p k).meter x) (Finset.mem_range.mpr (by omega))

/-- Size of a fixed address template at every possible arithmetic depth. -/
def layoutSize (e : NatExpr) : ℕ := (Finset.range 9).sup (fun d => (exprBits d e).length)

private theorem layout_le (e : NatExpr) {d : ℕ} (h : d ≤ 8) : (exprBits d e).length ≤ layoutSize e :=
  Finset.le_sup (f := fun k => (exprBits k e).length) (Finset.mem_range.mpr (by omega))

/-- A fixed address layout charges its stored bits and the source argument once. -/
theorem meter_constAddr (ea : α → List Bool) (e : NatExpr) (x : α) :
    addrMeter (constAddr ea e) x ≤ 3*((ea x).length+layoutSize e+1) := by
  apply Finset.sup_le
  intro d hd
  exact (meter_constWord ea (exprBits d e) x).trans (by
    have := layout_le e (show d ≤ 8 by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hd)
    omega)

private theorem meter_litHead (p : Procedure ea Nat.bits n) (x : α) :
    (litAddr p 0).meter x ≤ 5000*p.meter x := by
  let raw : Word ea (fun z => (n z).bits) := p.result (fun _ => rfl)
  let tag := codeWord [false] ++ codeWord [false] ++ codeWord [false]
  have h := meter_wordPrepend tag (framed raw) x
  have hf := meter_framed raw x
  have hw := p.words_le_meter x
  have hraw : raw.meter x = p.meter x := Procedure.meter_result ..
  have ht : tag.length = 9 := rfl
  rw [ht] at h
  simp only [litAddr,litHead,Procedure.meter_congrFun]
  change (wordPrepend tag (framed raw)).meter x ≤ _
  omega

/-- Even a padded dynamic literal is printed with only linear overhead in the
input-specific numeric procedure and the fixed padding word. -/
theorem meter_litAddr (p : Procedure ea Nat.bits n) (x : α) :
    addrMeter (litAddr p) x ≤ 10^19*(p.meter x+layoutSize (.lit 0)+1) := by
  apply Finset.sup_le
  intro d hd
  have h₀ := meter_litHead p x
  cases d with
  | zero => omega
  | succ d =>
    let pad := codeWord (exprBits d (.lit 0)) ++ exprBits d (.lit 0)
    have ha := meter_wordAppend (framed (litAddr p 0)) (constWord (ea:=ea) pad) x
    have hf := meter_framed (litAddr p 0) x
    have hc := meter_constWord ea pad x
    have hw := p.words_le_meter x
    have hl := layout_le (.lit 0) (d:=d) (by simp only [Finset.mem_range] at hd; omega)
    have hpad : pad.length = 3*(exprBits d (.lit 0)).length+1 := by
      simp only [pad,List.length_append,RationalHitting.StackLanguage.codeWord_length]; omega
    rw [hpad] at hc
    simp only [litAddr]
    change (wordAppend (framed (litAddr p 0)) (constWord (ea:=ea) pad)).meter x ≤ _
    omega

private theorem meter_binAddr (op : NatExpr → NatExpr → NatExpr) (h0 hs) (p : Address ea a)
    (q : Address ea b) (x : α) :
    addrMeter (binAddr op h0 hs p q) x ≤
      10^17*(addrMeter p x+addrMeter q x+(exprBits 0 (op (.lit 0) (.lit 0))).length+1) := by
  apply Finset.sup_le
  intro d hd
  let head := exprBits 0 (op (.lit 0) (.lit 0))
  cases d with
  | zero =>
    have hw := (p 0).words_le_meter x
    have hp := meter_le_addrMeter p x (d:=0) (by decide)
    have hc := meter_constWord ea head x
    simp only [binAddr,Procedure.meter_congrFun]
    change (constWord (ea:=ea) head).meter x ≤ 10^17*(addrMeter p x+addrMeter q x+head.length+1)
    omega
  | succ d =>
    have hle : d ≤ 8 := by simp only [Finset.mem_range] at hd; omega
    have hp := meter_le_addrMeter p x hle
    have hq := meter_le_addrMeter q x hle
    have hf := meter_framed (p d) x
    have ha := meter_wordAppend (framed (p d)) (q d) x
    have hh := meter_wordPrepend (codeWord head) (wordAppend (framed (p d)) (q d)) x
    rw [RationalHitting.StackLanguage.codeWord_length] at hh
    simp only [binAddr,Procedure.meter_congrFun]
    change (wordPrepend (codeWord head) (wordAppend (framed (p d)) (q d))).meter x ≤ 10^17*(addrMeter p x+addrMeter q x+head.length+1)
    omega

/-- Printing an addition layout has linear input-specific charge in the child printers. -/
theorem meter_addAddr (p : Address ea a) (q : Address ea b) (x : α) :
    addrMeter (addAddr p q) x ≤ 10^19*(addrMeter p x+addrMeter q x+1) := by
  have h := meter_binAddr NatExpr.add (fun _ _ => rfl) (fun _ _ _ => rfl) p q x
  have hl : (exprBits 0 (.add (.lit 0) (.lit 0))).length ≤ 32 := by decide
  exact h.trans (by omega)

/-- Multiplication layouts have the same charge. -/
theorem meter_mulAddr (p : Address ea a) (q : Address ea b) (x : α) :
    addrMeter (mulAddr p q) x ≤ 10^19*(addrMeter p x+addrMeter q x+1) := by
  have h := meter_binAddr NatExpr.mul (fun _ _ => rfl) (fun _ _ _ => rfl) p q x
  have hl : (exprBits 0 (.mul (.lit 0) (.lit 0))).length ≤ 32 := by decide
  exact h.trans (by omega)

/-- Truncated subtraction layouts have the same charge. -/
theorem meter_subAddr (p : Address ea a) (q : Address ea b) (x : α) :
    addrMeter (subAddr p q) x ≤ 10^19*(addrMeter p x+addrMeter q x+1) := by
  have h := meter_binAddr NatExpr.sub (fun _ _ => rfl) (fun _ _ _ => rfl) p q x
  have hl : (exprBits 0 (.sub (.lit 0) (.lit 0))).length ≤ 32 := by decide
  exact h.trans (by omega)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellEmitStatementCost
section
/-! # Sharp native printing clocks for compact control statements -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open CellMacro.Generator (serialized)

variable {α : Type} {ea : α → List Bool} {a b : α → NatExpr} {s t : α → Stmt}

/-- Printing a constant statement charges its actual sparse serialization. -/
theorem meter_constStmt (ea : α → List Bool) (s : Stmt) (x : α) :
    (constStmt ea s).meter x ≤ 3*((ea x).length+(serialized 8 s).length+1) :=
  meter_constWord ea _ x

/-- Sequential composition concatenates the actual two outputs. -/
theorem meter_seqStmt (p : Statement ea s) (q : Statement ea t) (x : α) :
    (seqStmt p q).meter x ≤ 10^12*(p.meter x+q.meter x) := by
  have he (z : α) : serialized 8 (s z) ++ serialized 8 (t z) = serialized 8 (.seq (s z) (t z)) := by
    simp [serialized,CellMacro.Generator.wire,records_append]
  change ((wordAppend p q).congrFun he).meter x ≤ _
  rw [Procedure.meter_congrFun (wordAppend p q) he x]
  exact meter_wordAppend p q x

/-- Read records have only constant framing overhead in addition to their address. -/
theorem meter_readStmt (p : Address ea a) (x : α) :
    (readStmt p).meter x ≤ 10^7*(addrMeter p x+1) := by
  have h := meter_singleRecord (wordPrepend [false,false,true] (p 8)) x
  have h₁ := meter_wordPrepend [false,false,true] (p 8) x
  have h₂ := meter_le_addrMeter p x (d:=8) (by decide)
  simp only [List.length_cons,List.length_nil] at h₁
  exact h.trans (by omega)

/-- Binary extraction prints its two address operands with linear overhead. -/
theorem meter_bitStmt (p : Address ea a) (q : Address ea b) (x : α) :
    (bitStmt p q).meter x ≤ 10^20*(addrMeter p x+addrMeter q x+1) := by
  let payload := wordAppend (framed (p 8)) (q 8)
  have h := meter_singleRecord (wordPrepend [false,true] payload) x
  have h₁ := meter_wordPrepend [false,true] payload x
  have h₂ := meter_wordAppend (framed (p 8)) (q 8) x
  have h₃ := meter_framed (p 8) x
  have h₄ := meter_le_addrMeter p x (d:=8) (by decide)
  have h₅ := meter_le_addrMeter q x (d:=8) (by decide)
  change payload.meter x ≤ _ at h₂
  simp only [List.length_cons,List.length_nil] at h₁
  exact h.trans (by omega)

/-- A dynamic loop prints its compact body just once. -/
theorem meter_loopStmt (p : Address ea a) (q : Statement ea s) (x : α) :
    (loopStmt p q).meter x ≤ 10^20*(addrMeter p x+q.meter x+1) := by
  let payload := wordAppend (framed (p 8)) q
  have h := meter_singleRecord (wordPrepend [true,false] payload) x
  have h₁ := meter_wordPrepend [true,false] payload x
  have h₂ := meter_wordAppend (framed (p 8)) q x
  have h₃ := meter_framed (p 8) x
  have h₄ := meter_le_addrMeter p x (d:=8) (by decide)
  change payload.meter x ≤ _ at h₂
  simp only [List.length_cons,List.length_nil] at h₁
  exact h.trans (by omega)

/-- Printing both alternatives, the difference address and their framing adds
only a fixed linear factor to the input-specific charges. -/
theorem meter_ifEqStmt (p : Address ea a) (q : Address ea b) (yes : Statement ea s)
    (no : Statement ea t) (x : α) :
    (ifEqStmt p q yes no).meter x ≤
      10^90*(addrMeter p x+addrMeter q x+yes.meter x+no.meter x+1) := by
  let delta := addAddr (subAddr p q) (subAddr q p)
  let arms := wordAppend (framed yes) no
  let payload := wordAppend (framed (delta 8)) arms
  have hd₀ := meter_addAddr (subAddr p q) (subAddr q p) x
  have hd₁ := meter_subAddr p q x
  have hd₂ := meter_subAddr q p x
  have h₀ := meter_le_addrMeter delta x (d:=8) (by decide)
  have h₁ := meter_framed (delta 8) x
  have h₂ := meter_framed yes x
  have h₃ := meter_wordAppend (framed yes) no x
  have h₄ := meter_wordAppend (framed (delta 8)) arms x
  have h₅ := meter_wordPrepend [true,true] payload x
  have h := meter_singleRecord (wordPrepend [true,true] payload) x
  change addrMeter delta x ≤ _ at hd₀
  simp only [List.length_cons,List.length_nil] at h₅
  change arms.meter x ≤ _ at h₃
  change payload.meter x ≤ _ at h₄
  exact h.trans (by omega)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRows
section
/-! # Native emission of the sparse external argument directory

Two passes emit the crossing cable ends, in source order and then destination
order. A third pass emits the populated seven-word data deliveries whose
destinations are in the supplied bank. Each output names the logical offset
and the physical source. Word 29 of the indirect control frame receives the
number of emitted quadruples.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Cube.HostScatter Diagonal.ExternalSew.Fragments VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The physical lengths and pointers used by the sparse fragment scan. -/
structure Layout where
  /-- Host-scatter layout used to read both ends of each cable. -/
  host : Cube.HostScatter.Layout
  /-- Base address of the seven-word data-delivery rows. -/
  deliveries : ℕ
  /-- Number of data-delivery rows to examine. -/
  count : ℕ
  /-- Number of cells with supplied-width and cell-bank entries. -/
  cells : ℕ
  /-- Base address of the indirect frame holding the output pointer and emitted row count. -/
  control : ℕ
  /-- Base address for the four-word records emitted by the cable and data passes. -/
  quads : ℕ

/-- Decode the addresses used by the native program. -/
def Layout.fromFrame (head : ℕ) (m : ℕ → ℕ) : Layout :=
  ⟨Cube.HostScatter.Layout.fromFrame head m,m (head+8),m (head+9),m (head+11),m (head+92),m (m (head+92)+28)⟩

/-- First supplied-width word after the paired cable offsets. -/
def Layout.supplied (l : Layout) := l.host.relative+2*l.host.count

/-- Decode one seven-word data row in the public directory. -/
def Layout.row (l : Layout) (m : ℕ → ℕ) (i : ℕ) : Packing.Directory.Row :=
  let p := l.deliveries+7*i
  ⟨m p,m (p+1),m (p+2),m (p+3),m (p+4),m (p+5),m (p+6)⟩

/-- Supply intervals and cell-bank base addresses come from the actual geometry. -/
def Layout.liveRow (l : Layout) (m : ℕ → ℕ) (i : ℕ) :=
  live (fun c => m (l.supplied+c)) (fun c => m (l.host.cells+2*c+1)) (l.row m i)

/-- Source arrays that must survive while the compact result is appended. -/
def Layout.Input (l : Layout) (a : ℕ) : Prop :=
  (l.host.cables ≤ a ∧ a < l.host.cables+3*l.host.count) ∨
  (l.deliveries ≤ a ∧ a < l.deliveries+7*l.count) ∨
  (l.host.relative ≤ a ∧ a < l.supplied+l.cells) ∨
  (l.host.cells ≤ a ∧ a < l.host.cells+2*l.cells)

/-- Exact finite allocation and source-row constraints. -/
structure Layout.Fits (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop where
  head : l.host.frame+92 < 2^w
  control : l.control+29 < 2^w
  cableEnd : l.host.cables+3*l.host.count ≤ 2^w
  dataEnd : l.deliveries+7*l.count ≤ 2^w
  relativeEnd : l.supplied+l.cells < 2^w
  cellEnd : l.host.cells+2*l.cells ≤ 2^w
  quadEnd : l.quads+4*(2*l.host.count+l.count) ≤ 2^w
  cableCell : ∀ i < l.host.count, ∀ side, l.host.width m i ≠ 0 → l.host.cell m i false ≠ l.host.cell m i true →
    l.host.cell m i side < l.cells
  dataCell : ∀ i < l.count, (l.row m i).cell < l.cells
  cableSource : ∀ i < l.host.count, ∀ side, l.host.width m i ≠ 0 → l.host.cell m i false ≠ l.host.cell m i true →
    l.host.dest m i side < 2^w
  dataSource : ∀ i < l.count, ∀ q, l.liveRow m i = some q → q.source < 2^w
  outside : ∀ a, l.Input a → a < l.quads ∨ l.quads+4*(2*l.host.count+l.count) ≤ a
  controlOutside : l.control+29 < l.quads ∨ l.quads+4*(2*l.host.count+l.count) ≤ l.control+29

/-- Bind the actual frame and indirect control words once. Register 14 counts
occupied output records, 15 is the local pass index. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 3,.constant 4 4,.constant 5 7,
  readFrame 6 62 63 6,readFrame 7 62 63 7,readFrame 8 62 63 8,readFrame 9 62 63 9,
  readFrame 10 62 63 87,readFrame 11 62 63 72,readFrame 12 62 63 92,
  .constant 25 28,.binary .add 25 12 25,.load 13 25,.copy 14 0,
  .binary .mul 16 2 7,.binary .add 16 10 16]

/-- Store one accepted interval and advance the occupied count. -/
def appendQuad : Code := .block [
  .binary .mul 24 2 20,.binary .add 24 11 24,.binary .add 24 24 1,.load 24 24,.binary .add 24 24 21,
  .binary .mul 25 4 14,.binary .add 25 13 25,
  .store 25 20,.binary .add 25 25 1,.store 25 21,.binary .add 25 25 1,.store 25 24,
  .binary .add 25 25 1,.store 25 22,.binary .add 14 14 1]

/-- Read the width, both cells, and the public within-cell offset for the
selected endpoint. Internal cables and width-zero padding produce no output. -/
def cableStep (side : Bool) : Code := .block [
  .binary .mul 26 3 15,.binary .add 26 6 26,.load 20 26,.binary .add 26 26 1,.load 27 26,
  .binary .add 26 26 1,.load 22 26,
  .ifEq 20 27 .nop (.ifEq 22 0 .nop (.block [
    (if side then .copy 20 27 else .nop),.binary .mul 26 2 15,.binary .add 26 10 26,
    (if side then .binary .add 26 26 1 else .nop),.load 21 26,appendQuad])),
  .binary .add 15 15 1]

/-- Check whether a populated row begins in the actual cell's supplied bank.
Private site tapes lie beyond it. -/
def dataStep : Code := .block [
  .binary .mul 26 5 15,.binary .add 26 8 26,.binary .add 26 26 4,.load 20 26,
  .binary .add 26 26 1,.load 21 26,.binary .add 26 26 1,.load 22 26,
  .binary .add 26 16 20,.load 27 26,
  .ifLt 21 27 (.ifEq 22 0 .nop appendQuad) .nop,.binary .add 15 15 1]

/-- Publish the actual length after all three ordered passes. -/
def finish : Code := .block [.constant 25 29,.binary .add 25 12 25,.store 25 14]

/-- The fixed sparse external argument source program. -/
def program : Code := setup.seq ((FragmentBucket.forEach 15 7 (cableStep false)).seq
  ((FragmentBucket.forEach 15 7 (cableStep true)).seq ((FragmentBucket.forEach 15 9 dataStep).seq finish)))

/-- Exact list specified by the three public scan passes. -/
def Layout.stream (l : Layout) (m : ℕ → ℕ) :=
  Diagonal.ExternalSew.Fragments.stream l.host m (fun c => m (l.supplied+c))
    ((List.range l.count).map (l.row m))

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end
end
end
