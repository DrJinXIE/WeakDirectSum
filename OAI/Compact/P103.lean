module
-- Regrouped for the proof of MO-444412. See NOTICE and audit/.
public import OAI.Grouped.G036
public import OAI.Grouped.G029
public import OAI.Compact.P015
public import OAI.Fused.B0342x0
public import OAI.Grouped.G033
public import OAI.Grouped.G035
public import OAI.Fused.B0342x1
public import OAI.Fused.B0376x0
public import OAI.Compact.P013
public import OAI.Grouped.G001
public import OAI.Grouped.G037
public import OAI.Grouped.G034
public import OAI.Grouped.G039

@[expose] public section

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedBankInheritedPlacedMass
section


/-! # Final placement of a retained sparse history

Absolute bit addresses translate together, and the stable box prefix selects
the same one-copy private factor list. This preserves the serialized record
length, public guard nodes, resolved sweep nodes and individual visit counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical

theorem recordWordLength (r : Record) (off base : ℕ) :
    (Packet.record ((r.shift off).rebaseBox base)).length = (Packet.record r).length := by
  cases r <;> simp [Record.shift,Record.rebaseBox,Packet.record,Packet.port,Packet.fieldList,Packet.route,Function.comp_def]

theorem guardShift (r : Record) (off : ℕ) : (r.shift off).guardMassBound = r.guardMassBound := by
  cases r <;> simp [Record.shift,Record.guardMassBound]

private theorem blocksShift (boxes : List (List Factor)) (rows : List Record) (off : ℕ) :
    Directory.resolvedRows boxes (rows.map (fun r => r.shift off)) =
      (Directory.resolvedRows boxes rows).map (fun b => {b with base := off+b.base}) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases r <;> simp [Directory.resolvedRows,Directory.blocks,Record.shift] at ih ⊢ <;> exact ih

/-- Word counts and all three costs of the actual final relocated records.
Each table lookup uses its true slot in the complete merged table. -/
theorem Site.placed_metrics (s : Site) (off base : ℕ) (boxes : List (List Factor))
    (valid : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length)
    (slot : ∀ i < s.boxes.length, boxes.getD (base+i) [] = s.boxes.getD i []) :
    let rows := s.placedRows off base
    let bs := Directory.resolvedRows boxes rows
    (Packet.fieldList Packet.record rows).length = (Packet.fieldList Packet.record s.rows).length ∧
      Directory.recordNodes rows = Directory.recordNodes s.rows ∧
      Directory.blockNodes bs = Directory.blockNodes s.directory.blocks ∧
      (bs.map fun b => b.copies*b.factors.length).sum = s.directory.visitCount := by
  intro rows bs
  let translated : Directory := ⟨s.boxes,s.rows.map (fun r => r.shift off),[]⟩
  have href : ∀ r ∈ translated.records, r.BoxRefFits s.boxes.length := by
    intro r hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    have ok := valid t ht
    cases t <;> exact ok
  have relocated := translated.blocks_rebaseBoxes_of_getD boxes base href slot
  have hb : bs = s.directory.blocks.map (fun b => {b with base := off+b.base}) := by
    have he : bs = (translated.rebaseBoxes boxes base).blocks := by
      change Directory.resolvedRows boxes (s.rows.map _) = Directory.resolvedRows boxes ((s.rows.map _).map _)
      rw [List.map_map]
      rfl
    rw [he,relocated]
    exact blocksShift s.boxes s.rows off
  refine ⟨?_,?_,?_,?_⟩
  · simp [rows,Site.placedRows,Packet.fieldList,List.length_flatMap,Function.comp_def,recordWordLength]
  · simp only [rows,Site.placedRows,Directory.recordNodes,List.length_map,List.map_map,Function.comp_def,
      Record.rebaseBox_guardMassBound,guardShift]
  · rw [hb]
    simp only [Directory.blockNodes,List.map_map,Function.comp_def]
  · rw [hb]
    simp only [Directory.visitCount,List.map_map,Function.comp_def]

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedFlatOrder
section


/-! # Private incidence order on a flattened pack's free ports

The final public port has a flat copy number and its original slot. Transport
the public port row through that bijection. Its numerical ID, width and local
address then coincide with those used by the last shortening epoch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Flat

open Crossing Shortening Adaptive CellAddresses

open scoped Classical

variable {k D M np : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} (b : ℕ)
    (p : Pack D (Port k P b) (width bits k b) R) (rows : p.layout.Edge ↪ Fin M)
    (portID : Port k P b ↪ Fin np) (v : p.layout.Site)

/-- The stable exterior port IDs expressed on flat leaf and port indices. -/
def portRows (ids : Port k P b ↪ Fin np) : Fin (k^b) × P ↪ Fin np :=
  (portEquiv k P b).symm.toEmbedding.trans ids

abbrev L := (flattenPack b p).layout

/-- Exactly the original attached words with their flat free-port labels. -/
def attached : Attached p.layout v ≃ Attached (L b p) v :=
  (portEquiv k P b).subtypeEquiv (fun u => by
    change p.layout.attach u = v ↔ p.layout.attach ((portEquiv k P b).symm (portEquiv k P b u)) = v
    rw [Equiv.symm_apply_apply])

private def supplied : Supplied p.layout id v ≃ Supplied (L b p) id v :=
  Equiv.sumCongr (Equiv.refl _) (attached b p v)

private theorem supply_width (u : Supplied p.layout id v) :
    suppliedWidth (L b p) id v (supplied b p v u) = suppliedWidth p.layout id v u := by
  rcases u with e|x
  · rfl
  · exact (width_portEquiv bits k b x.val).symm

private theorem supply_row (u : Supplied p.layout id v) :
    suppliedRow (L b p) id v rows (portRows b portID) (supplied b p v u) =
    suppliedRow p.layout id v rows portID u := by
  rcases u with e|x
  · rfl
  · have he : portRows b portID (attached b p v x).val = portID x.val :=
      congrArg portID ((portEquiv k P b).symm_apply_apply x.val)
    exact congrArg (fun j => (finSumFinEquiv (Sum.inr j : Fin (M+M) ⊕ Fin np)).val) he

variable [Fintype P] [Fintype (Port k P b)]

/-- Flat port names give the same full local incidence capacity. -/
theorem incoming_eq : incoming (flattenPack b p).layout v = incoming p.layout v := by
  unfold incoming
  congr 1
  unfold suppliedSize
  rw [←(supplied b p v).sum_comp]
  exact Finset.sum_congr rfl (fun x _ => supply_width b p v x)

private theorem supply_start (u : Supplied p.layout id v) :
    CellSlabs.start (suppliedRow (L b p) id v rows (portRows b portID)) (suppliedWidth (L b p) id v) (supplied b p v u) =
    CellSlabs.start (suppliedRow p.layout id v rows portID) (suppliedWidth p.layout id v) u :=
  start_equiv (supplied b p v) _ _ _ _ (supply_row b p rows portID v) (supply_width b p v) u

/-- Cable starts keep their old local ordinals after port flattening. -/
theorem wireStart_eq (z : Incident p.layout v) :
    wireStart (flattenPack b p).layout rows (portRows b portID) v z = wireStart p.layout rows portID v z := by
  unfold wireStart wireBase
  by_cases h : p.layout.src z.val = p.layout.dst z.val
  · rw [dite_eq_left (show id ((L b p).src z.val) = id ((L b p).dst z.val) from h),
      dite_eq_left (show id (p.layout.src z.val) = id (p.layout.dst z.val) from h)]
    rfl
  · rw [dite_eq_right (show id ((L b p).src z.val) ≠ id ((L b p).dst z.val) from h),
      dite_eq_right (show id (p.layout.src z.val) ≠ id (p.layout.dst z.val) from h)]
    exact congrArg (_ + ·) (supply_start b p rows portID v (.inl ⟨⟨z.val,h⟩,z.property⟩))

/-- The start of a port word at its flat copy-and-port label. -/
theorem portStart_eq (u : Attached p.layout v) :
    portStart (flattenPack b p).layout rows (portRows b portID) v (attached b p v u) =
    portStart p.layout rows portID v u :=
  congrArg (_ + ·) (supply_start b p rows portID v (.inr u))

end Packing.Inherited.Flat

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0026b
section


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedFlatValue
section
/-! # Retaining the final site programs at flat copy-and-port labels -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Adaptive

variable {k D M np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {R : Type*} (b : ℕ)
    [Fintype (Port k P b)] (p : Pack D (Port k P b) (width bits k b) R) (rows : p.layout.Edge ↪ Fin M)
    (portID : Port k P b ↪ Fin np) (v : p.layout.Site)

abbrev flatLayout_W0026b := (flattenPack b p).layout

private theorem flatWireOrd (c : Incident p.layout v) (j : Fin (p.layout.width c.val)) :
    sourceOrder (flatLayout_W0026b b p) rows (Flat.portRows b portID) v (.inl ⟨c,j⟩) =
      Fin.cast (Flat.incoming_eq b p v).symm (sourceOrder p.layout rows portID v (.inl ⟨c,j⟩)) := by
  apply Fin.ext
  exact (wireOrdinal (flatLayout_W0026b b p) _ _ _ c j).trans
    ((congrArg (·+j.val) (Flat.wireStart_eq b p rows portID v c)).trans (wireOrdinal p.layout _ _ _ c j).symm)

private theorem flatPortOrd (u : Attached p.layout v) (j : Fin (width bits k b u.val)) :
    sourceOrder (flatLayout_W0026b b p) rows (Flat.portRows b portID) v (.inr ⟨Flat.attached b p v u,Fin.cast (width_portEquiv bits k b u.val) j⟩) =
      Fin.cast (Flat.incoming_eq b p v).symm (sourceOrder p.layout rows portID v (.inr ⟨u,j⟩)) := by
  apply Fin.ext
  exact (portOrdinal (flatLayout_W0026b b p) _ _ _ (Flat.attached b p v u) _).trans
    ((congrArg (·+j.val) (Flat.portStart_eq b p rows portID v u)).trans (portOrdinal p.layout _ _ _ u j).symm)

/-- The final port relabeling reads the full nested input vector, including every exterior lane. -/
theorem flat_inputWords (z : ∀ c : Incident p.layout v, Fin (p.layout.width c.val) → Bool)
    (x : ∀ u : Attached (flatLayout_W0026b b p) v, Fin (bits u.val.2) → Bool) (j : Fin (incoming p.layout v)) :
    inputWords (flatLayout_W0026b b p) rows (Flat.portRows b portID) v z x (Fin.cast (Flat.incoming_eq b p v).symm j) =
      inputWords p.layout rows portID v z (fun u t => x (Flat.attached b p v u) (Fin.cast (width_portEquiv bits k b u.val) t)) j := by
  obtain ⟨t,rfl⟩ := (sourceOrder p.layout rows portID v).surjective j
  rcases t with ⟨c,j⟩ | ⟨u,j⟩
  · rw [←flatWireOrd]
    exact (inputWords_wire (flatLayout_W0026b b p) _ _ _ z x c j).trans (inputWords_wire p.layout rows portID v z _ c j).symm
  · rw [←flatPortOrd]
    exact (inputWords_port (flatLayout_W0026b b p) _ _ _ z x _ _).trans (inputWords_port p.layout rows portID v z
      (fun u t => x (Flat.attached b p v u) (Fin.cast (width_portEquiv bits k b u.val) t)) u j).symm

/-- The last epoch's program realizes its table on the actual flat copy ports. -/
theorem Site.Models.flattenPack [AddCommMonoid R] (s : Site) (hsize : s.incoming = Inherited.incoming p.layout v)
    (weight : List (Bool × Option ℕ) → R) (models : s.Models p.layout rows portID v hsize weight p.table) :
    let flat := Adaptive.flattenPack b p
    s.Models flat.layout rows (Flat.portRows b portID) v
      (hsize.trans (Flat.incoming_eq b p v).symm) weight flat.table := by
  dsimp only
  intro z x
  have hbits (j : Fin s.incoming) := flat_inputWords b p rows portID v z x (Fin.cast hsize j)
  exact (congrArg (s.value weight) (funext hbits)).trans (models _ _)

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridSeedTape
section
/-! # Exact fixed-length literal tapes for the actual prewired seed-grid boxes -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 2000000

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited InheritedBank Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped BigOperators Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance seedTapeDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "V₀" => GridHosts.tileCount q depth
local notation "width₀" => fun _ : Fin V₀ => GridHosts.inputBlockWidth r n q depth
local notation "lane₀" => GridHosts.wiredLane G V₀ Fintype.card_pos
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "S₀" => seedSiteCapacity n r q depth
local notation "H₀" => seedChannelWidth n r q depth
local notation "K₀" => seedBoxCapacity n r q depth (Fintype.card (Direction q))
local notation "body₀" => bodyBudget K₀

/-- Each true grouped external lane belongs to the same cell as the physically
routed original attached leaf. -/
theorem seedLane_aligned (p : Fin r × Fin (publicWidth G)) :
    order (lane₀ p).1 = cell position W.route ((W.routedFine position).attach p) := by
  exact ((wiredFine G d D W.trees).slotPlace_attach finProdFinEquiv (wiredLayout G d W.trees).distinct_input_leaves order (r*n) _ p).symm

/-- The true public one-copy grid seen by the sparse-bank initializer, with one
common-width external word at each tile. -/
noncomputable abbrev seedGrouped :=
  grouped (H := H₀) (src := fun e : (Fin q → Deck (depth+2)) × Direction q => e.1)
    (dst := fun e => e.1 * step q (depth+2) e.2) (W.routedFine position) (cell position W.route) position width₀ order

/-- A public group contributes exactly one input word, and the wire bits come
from at most two cable endpoints per Cayley direction. -/
theorem seedIncoming_le (c : Fin q → Deck (depth+2)) :
    incoming (W.seedGrouped position) c ≤ 2*Fintype.card (Direction q)*H₀ + GridHosts.inputBlockWidth r n q depth := by
  rw [incoming_eq_widths]
  have hi : incidentWidth (W.seedGrouped position) c ≤ 2*Fintype.card (Direction q)*H₀ := by
    change (∑ _ : {e : (Fin q → Deck (depth+2)) × Direction q // e.1 = c ∨ e.1*step q (depth+2) e.2 = c}, H₀) ≤ _
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (GridPadding.cayley_ends (step q (depth+2)) c)
  have hp : portWidth (W.seedGrouped position) c = GridHosts.inputBlockWidth r n q depth := by
    change (∑ _ : {i : Fin V₀ // order i = c}, GridHosts.inputBlockWidth r n q depth) = _
    have ht : Fintype.card {i : Fin V₀ // order i = c} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨order.symm c,order.apply_symm_apply _⟩,fun j => Subtype.ext (order.injective (j.property.trans (order.apply_symm_apply c).symm))⟩
    simp [ht]
  rw [hp]
  exact Nat.add_le_add_right hi _

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

/-- The complete private factor tape, including the staged source rows, actual
public-boundary ties, every zero constraint, and report suffix padding. -/
noncomputable abbrev seedStored : List Factor :=
  BottomGridBank.stored (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀ (W.seedLane_aligned position)
    siteID edgeID portID channelID groupID c (fun v => W.routedRules position (sidecarReport code) v.val) (3*S₀) S₀

/-- The initial physical site record repeats the same complete stored box in
each copy and ties its live external words to the one grouped tile input. -/
noncomputable abbrev seedBorn (copies : ℕ) : Inherited.Site :=
  BottomGridBank.born (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c
    (fun v => W.routedRules position (sidecarReport code) v.val) copies (3*S₀) S₀

/-- The actual compact report suffix, immediately after the true fine and public
incoming banks of one copy. -/
noncomputable abbrev seedPositions :=
  W.sidecarPositions position code siteID edgeID portID c (3*S₀+incoming (W.seedGrouped position) c)

theorem seedDegree (v : (W.routedFine position).Site) : Fintype.card (CellBox.Lane (W.routedFine position) v) ≤ 3 :=
  let tri := (wiredFine G d D W.trees).trivalent_subdivide
    (BooleanLayout.trivalent (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d)) (wireRoutes position W.route)
  ((W.routedFine position).lane_count_le tri.1 v).trans (tri.2 v)

/-- Cardinality of the true immutable report positions fits the published common cap. -/
theorem seedPositions_length :
    (W.seedPositions position code siteID edgeID portID c).length ≤ S₀ := by
  rw [seedPositions,sidecarPositions,positions_length]
  apply (count_le_length _).trans
  simpa only [factors,List.length_map,siteList_length] using W.seed_sites_le position c

/-- Number of true fine-site records and full staged one-copy bank fit the published uniform capacity. -/
theorem seedBorn_room :
    Fintype.card {v : (W.routedFine position).Site // cell position W.route v = c} +
      bottomStride (3*S₀+incoming (W.seedGrouped position) c) S₀ ≤ K₀ := by
  have hs : Fintype.card {v : (W.routedFine position).Site // cell position W.route v = c} ≤ S₀ := W.seed_sites_le position c
  have hi := W.seedIncoming_le position c
  unfold bottomStride seedBoxCapacity
  omega

/-- Byte-for-byte encoded body of the actual box fits the reserved body region,
uniformly in the routes, field data and chosen physical row names. -/
theorem seedBody_room :
    (Packet.Source.boxBody (W.seedStored position code siteID edgeID portID channelID groupID c)).length ≤ body₀ := by
  apply stored_body_bits (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c
    (fun v => W.routedRules position (sidecarReport code) v.val) (3*S₀) S₀ (W.seed_stride_le position c)
    _ (W.seedDegree position) K₀ (W.seedBorn_room position c)
  simpa only [seedPositions,sidecarPositions,positions_length] using W.seedPositions_length position code siteID edgeID portID c

/-- A private literal of exactly the common published length, containing the
entire staged original box and its actual fixed-width report-position fields. -/
noncomputable def seedTape (header : ℕ) : Fin (seedDescriptionWidth n r q depth header body₀) → Bool :=
  Packet.Source.siteWithTally header body₀ (W.seedStored position code siteID edgeID portID channelID groupID c)
    (TallySidecar.bits header (W.seedPositions position code siteID edgeID portID c))

/-- Once the fixed literal is delivered, the opaque reader sees the full private
factor body and the tally reader sees the exact position words in its separate suffix. -/
theorem seedTape_delivered {w : ℕ} (mem : BurstRAM.Memory w) (header slot : ℕ)
    (received : ∀ j : Fin (seedDescriptionWidth n r q depth header body₀), (mem (slot+j.val)).val =
      (W.seedTape position code siteID edgeID portID channelID groupID c header j).toNat) :
    Packet.Source.Delivered (description := seedDescriptionWidth n r q depth header body₀)
        (fun a => (mem a).val) slot header (W.seedStored position code siteID edgeID portID channelID groupID c) ∧
      DiagonalTallyBits.WordsAt mem (slot+header+body₀) (TallySidecar.words header (W.seedPositions position code siteID edgeID portID c)) := by
  have hb := W.seedBody_room position code siteID edgeID portID channelID groupID c
  have hs := sidecar_room header body₀ _ (W.seedPositions_length position code siteID edgeID portID c)
  exact ⟨(Packet.Source.siteWithTally_read (fun a => (mem a).val) slot header body₀ _ _ hb hs received).1,
    TallySidecar.delivered_words mem slot header body₀ _ _ hb hs received⟩

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridSeedNativeNames
section
/-! # The real prewired seed's named bits in the native report bank

The immutable body and positions come from the routed witness. Each emitted
row reads its own selected wire on the chosen hidden assignment. The report
function that makes the seed tensor survive is therefore the same function
read by the private checker at the real cell's use cursor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))
/-- Equality on the real deck cells used in the hidden grid assignment. -/
noncomputable local instance nativeNamesDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "S₀" => seedSiteCapacity n r q depth
local notation "orig₀" => 3*S₀+incoming (W.seedGrouped position) c
local notation "rows₀" => W.nativeFactors position code siteID edgeID portID c
local notation "body₀" => W.seedStored position code siteID edgeID portID channelID groupID c
local notation "rules₀" => W.routedRules position (sidecarReport code)
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)

/-- The scanner's six public fields for this real initial grid box. -/
noncomputable def seedUseHeader (slot base copies : ℕ) : BundleHeader :=
  ⟨slot,copies,base,bottomStride orig₀ S₀,S₀,orig₀⟩

variable (slot base copies : ℕ)
local notation "h₀" => W.seedUseHeader position c slot base copies

/-- The typed bundle whose body and source positions are precisely the
complete one-copy packet transmitted for the original routed witness. -/
noncomputable abbrev seedUseBundle (bank : ℕ → Bool) : ReportBundle :=
  physicalBundle h₀ body₀ rows₀ bank

local notation "b₀" => W.seedUseBundle position code siteID edgeID portID channelID groupID c slot base copies

/-- Typed native use count of this witness equals the actual sidecar count
times the true local bundle multiplicity. -/
theorem seedUseBundle_count (bank : ℕ → Bool) :
    (b₀ bank).useCount = count rows₀*copies := by
  change (positions orig₀ rows₀).length*copies = _
  rw [positions_length]

private theorem unique_report :
    ∀ u v p, ruleTag ((rules₀) u) = some p → ruleTag ((rules₀) v) = some p → u = v := by
  intro u v p hu hv
  obtain ⟨j,hj,hpj⟩ := (W.routed_ruleTag_iff position (sidecarReport code) u p).mp hu
  obtain ⟨k,hk,hpk⟩ := (W.routed_ruleTag_iff position (sidecarReport code) v p).mp hv
  have hjk := sidecarReport_injective code (hpj.trans hpk.symm)
  exact hj.symm.trans ((congrArg (W.routedPowerSite position) hjk).trans hk)

set_option maxHeartbeats 1000000 in
/-- A true typed operand reads the actual selected fine wire of the uniquely
decoded parameter and exponent, even if that bit is false. -/
theorem seedUseBundle_at (z : W.Hidden position) (a x) (bank : ℕ → Bool) (i : Fin copies)
    (r : Fin (W.seedPositions position code siteID edgeID portID c).length)
    (aligned : ∀ k, bank (base+i.val*(h₀).stride+k.val) = physicalBits (cell position W.route) position z
      pack₀ edgeID portID c a x k) :
    (b₀ bank).uses (finProdFinEquiv (r,i)) = trueReports rules₀ (cell position W.route) position z
      pack₀ c a x (sidecarReport code (W.sidecarEquiv position code siteID edgeID portID c orig₀ r).val) := by
  let rank : Fin (sidecar orig₀ rows₀).length := ⟨r.val,by simpa [seedPositions,sidecarPositions,positions] using r.isLt⟩
  have read := physicalBundle_trueReport rules₀ (cell position W.route) position z pack₀ siteID edgeID portID
    c (unique_report W position code) h₀ body₀ bank i rank a x aligned
  apply read.trans
  exact congrArg _ (W.sidecar_tag_at position code siteID edgeID portID c orig₀ rank)

set_option maxHeartbeats 1000000 in
/-- The emitted native tally operand increments precisely its decoded parameter
by the correct exponent-place value on selection, and by zero otherwise. -/
theorem seedUseBundle_operand_pair (z : W.Hidden position) (a x) (bank : ℕ → Bool) (i : Fin copies)
    (r : Fin (W.seedPositions position code siteID edgeID portID c).length) (cursor : ReportCursor) (external : ℕ)
    (aligned : ∀ k, bank (base+i.val*(h₀).stride+k.val) = physicalBits (cell position W.route) position z
      pack₀ edgeID portID c a x k) :
    let j := (W.sidecarEquiv position code siteID edgeID portID c orig₀ r).val
    ((b₀ bank).operand cursor external (finProdFinEquiv (r,i))).pair =
      (code j.1, if trueReports rules₀ (cell position W.route) position z pack₀ c a x (sidecarReport code j)
        then 2^j.2.val else 0) := by
  intro j
  have fields := W.sidecarEquiv_fields position code siteID edgeID portID c orig₀ r
  have source := physicalBundle_source h₀ body₀ rows₀ bank r i
  have hp : ((b₀ bank).source (finProdFinEquiv (r,i))).parameter = code j.1 :=
    (congrArg TallySidecar.Position.parameter source).trans fields.1
  have he : ((b₀ bank).source (finProdFinEquiv (r,i))).place = j.2.val :=
    (congrArg TallySidecar.Position.place source).trans fields.2.1
  have pair (b : ReportBundle) (k : Fin b.useCount) : (b.operand cursor external k).pair =
      ((b.source k).parameter, if b.uses k then 2^(b.source k).place else 0) :=
    DiagonalTallyMaterialize.unaryOperand_pair _ _ _ _ _ _ _
  apply (pair (b₀ bank) (finProdFinEquiv (r,i))).trans
  rw [hp,he,W.seedUseBundle_at position code siteID edgeID portID channelID groupID c slot base copies z a x bank i r aligned]

set_option maxHeartbeats 1000000 in
/-- The W-specific true report function satisfies the private checker's
recursive name condition on the actual cell tape, following the count words
and all earlier bundles. -/
theorem seedUseBundle_namedAt (z : W.Hidden position) (a x) (bank : ℕ → Bool) (i : Fin copies)
    (aligned : ∀ k, bank (base+i.val*(h₀).stride+k.val) = physicalBits (cell position W.route) position z
      pack₀ edgeID portID c a x k) {l : ReportLayout} (out : ReportCell l) (before after : List ReportBundle)
    (bundleOrder : out.bundles = before++(b₀ bank)::after)
    (tailAt : ∀ k < out.bits.length, bank (out.privateWires+out.supplied+k) = (out.bits[k]?).getD false) :
    NamedAt bank (trueReports rules₀ (cell position W.route) position z pack₀ c a x)
      copies i.val (out.privateWires+out.supplied+l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum)
      (sidecar orig₀ rows₀) := by
  have unique := W.sidecar_tags_nodup position code siteID edgeID portID c orig₀
  have bound := namedAt_report_tape out before after h₀ body₀ rows₀ bank bundleOrder unique i tailAt
  apply (namedAt_iff ..).mpr
  intro j
  have hb := (namedAt_iff ..).mp bound j
  apply hb.trans
  apply (bundleUse_row h₀ body₀ rows₀ bank i unique j).trans
  exact physicalBundle_trueReport rules₀ (cell position W.route) position z pack₀ siteID edgeID portID
    c (unique_report W position code) h₀ body₀ bank i j a x aligned

set_option maxHeartbeats 1000000 in
/-- The tag of a real prewired seed term survives exactly when its physical
padding and every fine check pass with the actual native selected-wire uses. -/
theorem seed_alive_native {Gadget : Type} (z : W.Hidden position) (a x) (bank : ℕ → Bool) (i : Fin copies)
    (aligned : ∀ k, bank (base+i.val*(h₀).stride+k.val) = physicalBits (cell position W.route) position z
      pack₀ edgeID portID c a x k) :
    W.seedTags (Gadget := Gadget) position z c a x ≠ 0 ↔ padOK pack₀ c a x ∧
      ∀ u,cellRead (cell position W.route) position z pack₀ (guard rules₀ (bundleUse h₀ body₀ rows₀ bank i)) c u a x = true := by
  have uses := bundleUse_trueReports rules₀ (cell position W.route) position z pack₀ siteID edgeID portID
    c (unique_report W position code) h₀ body₀ bank i
    (W.sidecar_tags_nodup position code siteID edgeID portID c orig₀) a x aligned
  rw [uses]
  exact W.seed_alive_trueReports position (sidecarReport code) (sidecarReport_injective code) z c a x

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridSeedWordsFit
section
/-! # Exact integer decoding of the prewired seed's padded body and sidecar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open VPVNP VPVNP.ParseGrammar TeamScales
open scoped Classical

/-- The finite parameter number actually written to a canonical seed sidecar. -/
noncomputable def seedLabelCode (n g : ℕ) : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ :=
  (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding

/-- The canonical enumeration takes values strictly inside its public parameter count. -/
theorem seedLabelCode_lt (n g : ℕ) (p : GrammarLabel (Fin n × Bool) (Fin g) n) :
    seedLabelCode n g p < Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n) :=
  (Fintype.equivFin _ p).isLt

/-- The actual state count of the parse circuit fits the parameter header estimate
under the processor hypothesis used to construct the prewired witness. -/
theorem seed_states_le (n s r : ℕ) (hr : (n+s+2)^24 ≤ r) :
    Fintype.card (ParseTable.State (Fin n × Bool) s) ≤ r := by
  simp only [ParseTable.State,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool]
  apply le_trans (b := (n+s+2)^2) (by nlinarith)
  exact (Nat.pow_le_pow_right (by omega : 0 < n+s+2) (by decide : 2 ≤ 24)).trans hr

/-- Grammar labels and exponent places fit in the common fixed binary header.
The parameter numbering can be any enumeration of the actual finite labels. -/
theorem label_header_room {n g r factor : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hg : g ≤ r) (hf : 8 ≤ factor) :
    Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n) ≤ 2^(factor*logWidth r n) := by
  let B := 2*n*r
  have hnB : n ≤ B := by dsimp [B]; nlinarith
  have hrB : r ≤ B := by dsimp [B]; nlinarith
  have hB : 2 ≤ B := by dsimp [B]; nlinarith
  have ht : g*(n*2) ≤ B := by dsimp [B]; nlinarith [Nat.mul_le_mul_right (2*n) hg]
  have hq : n^2*g^3 ≤ B^5 := by
    calc
      _ ≤ B^2*B^3 := Nat.mul_le_mul (Nat.pow_le_pow_left hnB _) (Nat.pow_le_pow_left (hg.trans hrB) _)
      _ = _ := by ring
  have hcount : Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n) ≤ g*(n*2)+n^2*g^3 := by
    simpa using card_grammarLabel_le (Fin n × Bool) (Fin g) n
  have hB5 : B ≤ B^5 := by simpa using Nat.pow_le_pow_right (by omega : 0 < B) (by decide : 1 ≤ 5)
  have hpower : B ≤ 2^(logWidth r n) := by
    rw [Shortening.PublicCapacity.public_logWidth]
    exact Nat.le_pow_clog (by decide) _
  calc
    _ ≤ B+B^5 := hcount.trans (Nat.add_le_add ht hq)
    _ ≤ B*B^5 := by nlinarith [Nat.mul_le_mul_right (B^5) hB]
    _ = B^6 := by ring
    _ ≤ (2^(logWidth r n))^6 := Nat.pow_le_pow_left hpower _
    _ = 2^(6*logWidth r n) := by rw [Nat.mul_comm 6,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))

end Packing.DeckGrid

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar TeamScales
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))
local notation "K₀" => seedBoxCapacity n r q depth (Fintype.card (Direction q))
local notation "body₀" => bodyBudget K₀
local notation "ps₀" => W.seedPositions position code siteID edgeID portID c
local notation "orig₀" => 3*seedSiteCapacity n r q depth + incoming (W.seedGrouped position) c

theorem n_header {factor : ℕ} (hr : 1 ≤ r) (hf : 8 ≤ factor) : n < 2^(factor*logWidth r n) := by
  apply (Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)).trans_le
  apply Nat.pow_le_pow_right (by decide)
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right (logWidth r n) (show 1 ≤ factor by omega)

/-- The true source tape's count, parameter, bit place and staged relative address
all fit before encoding in the fixed header words. -/
theorem seedPositions_fit {factor : ℕ} (hr : 1 ≤ r) (hg : g ≤ r) (hf : 8 ≤ factor) (room : K₀ ≤ n)
    (bounded : ∀ p, code p < Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n)) :
    TallySidecar.Fits (factor*logWidth r n) ps₀ := by
  have hn : 1 ≤ n := by have := d.isLt; omega
  have capS : seedSiteCapacity n r q depth ≤ K₀ := by unfold seedBoxCapacity; omega
  have hnH := n_header (n := n) hr hf
  have len := W.seedPositions_length position code siteID edgeID portID c
  have capRoom := W.seedBorn_room position c
  intro k hk
  rcases List.mem_cons.mp hk with he | hk
  · exact he ▸ (len.trans (capS.trans room)).trans_lt hnH
  obtain ⟨p,hp,hk⟩ := List.mem_flatMap.mp hk
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  let j := W.sidecarEquiv position code siteID edgeID portID c orig₀ i
  have h := W.sidecarEquiv_fields position code siteID edgeID portID c orig₀ i
  change _ = code j.val.1 ∧ _ = j.val.2.val ∧ _ = orig₀+i.val at h
  rcases List.mem_cons.mp hk with h₁ | hk
  · exact h₁ ▸ h.1.symm ▸ (bounded j.val.1).trans_le (label_header_room hn hr hg hf)
  rcases List.mem_cons.mp hk with h₂ | hk
  · rw [h₂,h.2.1]
    have hArg : r*(2*d.val+1)+1 ≤ 2*n*r := by
      have hd : 2*d.val+2 ≤ 2*n := by have := d.isLt; omega
      nlinarith [Nat.mul_le_mul_left r hd]
    have hL : Nat.clog 2 (r*(2*d.val+1)+1) ≤ logWidth r n := by
      rw [Shortening.PublicCapacity.public_logWidth]
      exact Nat.clog_mono_right _ hArg
    apply (j.val.2.isLt.trans_le hL).trans_le (Nat.lt_two_pow_self.le.trans _)
    exact Nat.pow_le_pow_right (by decide) (by simpa using Nat.mul_le_mul_right (logWidth r n) (show 1 ≤ factor by omega))
  have he : k = _ := List.mem_singleton.mp hk
  rw [he,h.2.2]
  have hi := i.isLt.trans_le len
  unfold bottomStride at capRoom
  exact (show orig₀+i.val ≤ K₀ by omega).trans_lt (room.trans_lt hnH)

/-- Any received seed tape satisfying the paper's public common-size bounds
supplies the actual opaque body length and every named metadata integer exactly. -/
theorem seedTape_decoded {w factor : ℕ} (mem : BurstRAM.Memory w) (slot : ℕ)
    (hr : 1 ≤ r) (hg : g ≤ r) (hf : 8 ≤ factor) (room : K₀ ≤ n)
    (lengthRoom : seedDescriptionWidth n r q depth (factor*logWidth r n) body₀ ≤ n)
    (bounded : ∀ p, code p < Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n))
    (received : ∀ j : Fin (seedDescriptionWidth n r q depth (factor*logWidth r n) body₀), (mem (slot+j.val)).val =
      (W.seedTape position code siteID edgeID portID channelID groupID c (factor*logWidth r n) j).toNat) :
    let H := factor*logWidth r n
    let fs := W.seedStored position code siteID edgeID portID channelID groupID c
    (RoutingISA.CellPacket.Chunk.box slot H (Packet.Source.boxBody fs)).Stored (fun a => (mem a).val) ∧
      DiagonalTallyBits.WordsAt mem (slot+H+body₀) (TallySidecar.words H ps₀) ∧
      (TallySidecar.words H ps₀).map TapeWord.value = TallySidecar.fields ps₀ := by
  intro H fs
  have sent := W.seedTape_delivered position code siteID edgeID portID channelID groupID c mem H slot received
  have hb := W.seedBody_room position code siteID edgeID portID channelID groupID c
  have hs := sidecar_room H body₀ _ (W.seedPositions_length position code siteID edgeID portID c)
  have hlen : H + (Packet.Source.boxBody fs).length ≤ seedDescriptionWidth n r q depth H body₀ :=
    (Nat.add_le_add_left hb H).trans (Nat.le_add_right _ _)
  exact ⟨Packet.Source.box_stored _ slot H fs sent.1 hlen ((Nat.le_add_left _ _).trans hlen |>.trans_lt (lengthRoom.trans_lt (n_header hr hf))),
    sent.2,TallySidecar.words_values H _ (W.seedPositions_fit position code siteID edgeID portID c hr hg hf room bounded)⟩

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomWiredSite
section
/-! # The real weighted query seed's pass condition on the padded work slab

This joins the sparse original box interpreter to the prewired verifier's
tagged seed tables. The chosen internal fine wires are the free variables.
Every padding, cable and use slot satisfies the complete reconstruction
equations. The named uses in the physical bit stream are the ones decoded
by the original source sidecar.
-/

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 2000000

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse CellAddresses BottomGridBank BottomReports Inherited GridBoxes
open GridPlacement Cover TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar Diagonal.CellEntries Diagonal.ExternalSew
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)

local notation "Tile₀" => (Fin q → Deck (depth+2))
local notation "cardV" => GridHosts.tileCount q depth
local notation "net₀" => W.routedFine position
local notation "owner₀" => GridPlacement.cell position W.route
local notation "packing₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "liveLane" => GridHosts.wiredLane G cardV Fintype.card_pos
local notation "width₀" => (fun _ : Fin cardV => GridHosts.inputBlockWidth r n q depth)
local notation "cap₀" => seedSiteCapacity n r q depth
local notation "h₀" => seedChannelWidth n r q depth
local notation "rule₀" => W.routedRules position (sidecarReport code)
local notation "pack₀" => W.seedGrouped position
local notation "at₀" => W.seedLane_aligned position

/-- Equality used in the true conditioned prewire tables at each public tile. -/
noncomputable local instance checkedSeedDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

variable {ns ne np qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

/-- The actual fine guesses, grouped incidence bits and weighted slots of the
prewired verifier at this cell, with the certified common public capacities. -/
noncomputable def seedSlab : Slab :=
  BottomGridBank.slab (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a) (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a))
    net₀ owner₀ position width₀ order siteID edgeID portID c (fun u => W.routedRules position (sidecarReport code) u.val)
    (3*cap₀) cap₀ (W.seed_stride_le position c) (W.seed_sites_le position c)

local notation "s₀" => W.seedSlab position code siteID edgeID portID c
local notation "fs" => W.nativeFactors position code siteID edgeID portID c
local notation "pr" => W.seedBorn position code siteID edgeID portID channels groups c
local notation "index₀" => publicIndex net₀ owner₀ position packing₀ width₀ order liveLane at₀ edgeID portID channels groups c
local notation "slice₀" => copyInput (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
local notation "wire₀" => channelRead (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
local notation "port₀" => argumentRead (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order liveLane at₀ channels groups c

/-- In the native supplemented box every non-free lane is forced and every copy
has a nonzero tagged seed entry at its true fine assignment. Conversely these
conditions make all original private and public checks pass. -/
theorem seed_checked_iff {Gadget : Type} (copies cursor : ℕ) (bank : ℕ → Bool) (boxes : List (List Factor))
    (z : Fin copies → W.Hidden position) :
    let input := slice₀ copies (s₀).stride bank
    let wires := fun i => wire₀ (input i)
    let args := fun i => port₀ (input i)
    let uses := fun i => trueReports rule₀ owner₀ position (z i) packing₀ c (wires i) (args i)
    let forced := ∀ i : Fin copies, (s₀).Checks (fun k => bank (i.val*(s₀).stride+k))
      (fun k => input i (index₀ k)) (input i) (fun k => bank (cursor+k.val*copies+i.val))
    (∀ (i : Fin copies) (k : Fin (s₀).guessed), bank (i.val*(s₀).stride+k.val) =
      ((guessedWords net₀ owner₀ c edgeID).symm (z i c)) k) →
    (∀ i : Fin copies, NamedAt bank (uses i) copies i.val cursor (sidecar (s₀).orig fs)) →
    (((pr copies).observe bank).isSome = true ∧
      (∀ row ∈ reportRows 0 (s₀).orig cap₀ copies cursor fs, row.Valid boxes bank) ↔
      forced ∧ ∀ i : Fin copies, W.seedTags (Gadget := Gadget) position (z i) c (wires i) (args i) ≠ 0) := by
  intro input wires args uses forced guess names
  have ok := complete_acceptance net₀ owner₀ position packing₀ width₀ order liveLane at₀ siteID edgeID portID
    channels groups c (fun v => W.routedRules position (sidecarReport code) v.val) copies (3*cap₀) cap₀ cursor
    (W.seed_stride_le position c) (W.seed_sites_le position c) bank boxes uses names
  apply ok.trans
  apply and_congr_right
  intro hforced
  have physical (i : Fin copies) : ∀ k : Fin (GridBoxes.stride net₀ owner₀ c),
      bank (i.val*(s₀).stride+k.val) = physicalBits owner₀ position (z i) packing₀ edgeID portID c (wires i) (args i) k :=
    prefix_physical net₀ owner₀ position packing₀ width₀ order liveLane at₀ edgeID portID channels groups c
      (input i) (z i) bank (i.val*(s₀).stride) (guess i) (hforced i).1
  have guardRead (i : Fin copies) (v : {w : (W.routedFine position).Site // owner₀ w = c}) :
      (rule₀ v.val).passes (fun l => bank (i.val*(s₀).stride+(GridBoxes.lane net₀ owner₀ c edgeID portID v l).val)) (uses i) =
        cellRead owner₀ position (z i) packing₀ (guard rule₀ (uses i)) c v (wires i) (args i) :=
    named_guard_read net₀ owner₀ position packing₀ width₀ order liveLane at₀ edgeID portID channels groups c
      rule₀ (uses i) v (input i) (z i) bank (i.val*(s₀).stride) (physical i)
  have alive (i : Fin copies) := W.seed_alive_trueReports (Gadget := Gadget) position (sidecarReport code)
    (sidecarReport_injective code) (z i) c (wires i) (args i)
  constructor
  · rintro ⟨pad,guards⟩ i
    exact (alive i).mpr ⟨pad i,fun v => (guardRead i v).symm.trans (guards i v)⟩
  · intro h
    exact ⟨fun i => ((alive i).mp (h i)).1,fun i v => (guardRead i v).trans (((alive i).mp (h i)).2 v)⟩

open DiagonalTallyCellReports

/-- The true native report tape closes the named-report premise. The birth
view reads its own incidence suffix, while the retained private prefix and
the final count-following report suffix are read at their physical addresses. -/
theorem seed_physical_iff {Gadget : Type} (slot base copies cursor : ℕ)
    (birthBank physicalBank : ℕ → Bool) (boxes : List (List Factor))
    {l : ReportLayout} (out : ReportCell l) (before after : List ReportBundle)
    (z : Fin copies → W.Hidden position) :
    let realCursor := out.privateWires+out.supplied+l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum
    let bundle := W.seedUseBundle position code siteID edgeID portID channels groups c slot base copies physicalBank
    let input := slice₀ copies (s₀).stride birthBank
    let wires := fun i => wire₀ (input i)
    let args := fun i => port₀ (input i)
    let forced := ∀ i : Fin copies, (s₀).Checks (fun k => birthBank (i.val*(s₀).stride+k))
      (fun k => input i (index₀ k)) (input i) (fun k => birthBank (cursor+k.val*copies+i.val))
    out.bundles = before++bundle::after →
    (∀ k < out.bits.length, physicalBank (out.privateWires+out.supplied+k) = (out.bits[k]?).getD false) →
    (∀ (i : Fin copies) (k : Fin (s₀).stride), physicalBank (base+i.val*(s₀).stride+k.val) =
      birthBank (i.val*(s₀).stride+k.val)) →
    (∀ (i : Fin copies) (rank : Fin (count fs)), birthBank (cursor+rank.val*copies+i.val) =
      physicalBank (realCursor+rank.val*copies+i.val)) →
    (∀ (i : Fin copies) (k : Fin (s₀).guessed), birthBank (i.val*(s₀).stride+k.val) =
      ((guessedWords net₀ owner₀ c edgeID).symm (z i c)) k) →
    (((pr copies).observe birthBank).isSome = true ∧
      (∀ row ∈ reportRows base (s₀).orig cap₀ copies realCursor fs, row.Valid boxes physicalBank) ↔
      forced ∧ ∀ i : Fin copies, W.seedTags (Gadget := Gadget) position (z i) c (wires i) (args i) ≠ 0) := by
  intro realCursor bundle input wires args forced sequence tape workAt use guess
  have rows := reportRows_rebase_iff birthBank physicalBank boxes base (s₀).orig cap₀ copies cursor
    realCursor fs (s₀).reportFits workAt use
  rw [← rows]
  have iffOf (checked : forced) : (((pr copies).observe birthBank).isSome = true ∧
        (∀ row ∈ reportRows 0 (s₀).orig cap₀ copies cursor fs, row.Valid boxes birthBank)) ↔
      forced ∧ ∀ i : Fin copies, W.seedTags (Gadget := Gadget) position (z i) c (wires i) (args i) ≠ 0 := by
    apply W.seed_checked_iff (Gadget := Gadget) position code siteID edgeID portID channels groups c copies cursor
      birthBank boxes z guess
    intro i
    have small : GridBoxes.stride net₀ owner₀ c ≤ (s₀).stride :=
      (W.seed_stride_le position c).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have physical := prefix_physical net₀ owner₀ position packing₀ width₀ order liveLane at₀ edgeID portID channels groups c
      (input i) (z i) birthBank (i.val*(s₀).stride) (guess i) (checked i).1
    have aligned (k : Fin (GridBoxes.stride net₀ owner₀ c)) :
        physicalBank (base+i.val*(s₀).stride+k.val) =
          physicalBits owner₀ position (z i) packing₀ edgeID portID c (wires i) (args i) k :=
      (workAt i ⟨k.val,k.isLt.trans_le small⟩).trans (physical k)
    have names := W.seedUseBundle_namedAt position code siteID edgeID portID channels groups c slot base copies
      (z i) (wires i) (args i) physicalBank i aligned out before after sequence tape
    apply (namedAt_iff ..).mpr
    intro j
    exact (use i ⟨j.val,by simpa using j.isLt⟩).trans ((namedAt_iff ..).mp names j)
  constructor
  · intro hp
    have checked (i : Fin copies) := accepted_checks net₀ owner₀ position packing₀ width₀ order liveLane at₀
      siteID edgeID portID channels groups c (fun v => W.routedRules position (sidecarReport code) v.val)
      copies (3*cap₀) cap₀ cursor (W.seed_stride_le position c) (W.seed_sites_le position c) birthBank boxes i hp.1 hp.2
    exact (iffOf checked).mp hp
  · intro hp
    exact (iffOf hp.1).mpr hp

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0027a
section


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkWords
section
/-! # Arithmetic words for the permanent per-site private areas

Fixed gate frames evaluate one expression per named row from shared input
columns. Birth sites read their accepted multiplicities. Work and current
incidence are kept as distinct fields until the next retention step.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening.StaticRows InheritedProfile ParseBatchSort VPVNP.VerifierNetwork Word
open scoped Classical

variable {A B I σ : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype σ] {w : ℕ}

/-- Read a fixed arithmetic expression at each requested source row, sharing
the circuit that produced all the input words. -/
theorem exists_words (source : Frame σ (A × I × Fin w)) (row : B → A) (expr : B → WidthExpr I) :
    ∃ f : Frame σ (B × Fin w), f.size ≤ source.size + 1 + (∑ b, (expr b).nodes) * (100*(w+1)^2) ∧
      ∀ x b, let args := fun i => value (fun j => source.eval x (row b,i,j))
        (expr b).Fits w args → value (fun j => f.eval x (b,j)) = (expr b).eval args := by
  let leaf (b : B) := ((expr b).frame w).subst (Frame.initial (fun i : I × Fin w => (row b,i)))
  obtain ⟨joint,hs,he⟩ := exists_parallelFrames leaf
  let pick (i : B × Fin w) : Σ _ : B, Fin w := ⟨i.1,i.2⟩
  refine ⟨(joint.select pick).subst source,?_,?_⟩
  · have hsum := Finset.sum_le_sum (s := Finset.univ) fun b _ =>
      show (leaf b).size ≤ (expr b).nodes * (100*(w+1)^2) by
        simpa only [leaf,Frame.subst_size,Frame.initial_size,zero_add] using (expr b).frame_size w
    rw [← Finset.sum_mul] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    omega
  · intro x b args h
    let bits := fun i : I × Fin w => source.eval x (row b,i)
    have hb : (fun j => ((joint.select pick).subst source).eval x (b,j)) = ((expr b).frame w).eval bits := by
      funext j
      simp [pick,he,leaf,bits]
      congr 1
      funext i
      simp
    rw [hb]
    exact (expr b).frame_value w bits h

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- One complete template's arithmetic cost is fixed by the crossing identity. -/
noncomputable def birthNodes := ∑ v : TemplateSite e, (PoolCircuit.scaleExpr (workCount e v) (workScale e v)).nodes

/-- The immutable origin, terminal and paid work fields are computed directly
from the branch's matched count and selected histogram. -/
theorem exists_birth (counts : Frame σ (A × Option (Fin e.count) × Fin w)) :
    ∃ f : Frame σ ((A × TemplateSite e) × Fin w), f.size ≤ counts.size + 1 +
      Fintype.card A * birthNodes e * (100*(w+1)^2) ∧
      ∀ x a v, let cnt := fun i => value (fun j => counts.eval x (a,i,j))
        intrinsicWork e (cnt none) (cnt ∘ some) v < 2^w →
        value (fun j => f.eval x ((a,v),j)) = intrinsicWork e (cnt none) (cnt ∘ some) v := by
  let expr (z : A × TemplateSite e) := PoolCircuit.scaleExpr (workCount e z.2) (workScale e z.2)
  obtain ⟨f,hs,hf⟩ := exists_words counts Prod.fst expr
  refine ⟨f,?_,?_⟩
  · simpa only [expr,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,birthNodes] using hs
  · intro x a v cnt fit
    have eval : (expr (a,v)).eval cnt = intrinsicWork e (cnt none) (cnt ∘ some) v := by
      simp only [expr,PoolCircuit.scale_eval,intrinsicWork]
      cases workCount e v <;> rfl
    rw [← eval] at fit ⊢
    apply hf x (a,v)
    apply PoolCircuit.scale_fits w cnt (workCount e v) (workScale e v) (value_lt _)
    simpa only [expr,PoolCircuit.scale_eval] using fit

/-- A frame covers a live word in each genuine row and produces zero at
every unused slot of the same fixed rectangle. -/
structure Covers {V : Type*} {s : ℕ} (id : V ↪ Fin s) (n : V → ℕ) (f : Frame σ (Fin s × Fin w))
    (x : σ → Bool) : Prop where
  live : ∀ v, value (fun j => f.eval x (id v,j)) = n v
  hole : ∀ i, i ∉ Set.range id → value (fun j => f.eval x (i,j)) = 0

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkRouting
section
/-! # Routing previous extents and birth words to their permanent site rows

The full old rectangle is reused verbatim. The new part contains one template
per public seed name. Vacant seed slots read a common zero gate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows ParseBatchSort VPVNP.VerifierNetwork BankJoint
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

open scoped Classical

variable {σ B : Type*} {A : Type} [Fintype σ] [Fintype A] [Fintype B] {s n w : ℕ}

/-- Pad a publicly named source table to its full rectangle. Every missing
row uses the same zero gate, independently of its number of pins. -/
noncomputable def pad (name : A ↪ Fin n) (f : Frame σ (A × B)) : Frame σ (Fin n × B) :=
  (parallelFrame f zero).select fun z =>
    if h : z.1 ∈ Set.range name then .inl (h.choose,z.2) else .inr ()

theorem pad_size (name : A ↪ Fin n) (f : Frame σ (A × B)) : (pad name f).size ≤ f.size+1 := by
  simpa [pad] using Nat.add_le_add_left (zero_size (σ := σ)) f.size

theorem pad_live (name : A ↪ Fin n) (f : Frame σ (A × B)) (x : σ → Bool) (a : A) (j : B) :
    (pad name f).eval x (name a,j) = f.eval x (a,j) := by
  have h : name a ∈ Set.range name := ⟨a,rfl⟩
  simp only [pad,Frame.select_eval,dite_eq_left h,parallelFrame_eval_inl,name.injective h.choose_spec]

theorem pad_hole (name : A ↪ Fin n) (f : Frame σ (A × B)) (x : σ → Bool) (i : Fin n)
    (hi : i ∉ Set.range name) (j : B) : (pad name f).eval x (i,j) = false := by
  simp only [pad,Frame.select_eval,dite_eq_right hi,parallelFrame_eval_inr,zero,Frame.step_eval,StatementCircuit.Expr.eval]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable (seed : A ↪ Fin n) (old : Frame σ (Fin s × Fin w))
variable (birth : Frame σ ((A × TemplateSite e) × Fin w))

noncomputable def seeded := pad seed (birth.select fun z : A × TemplateSite e × Fin w => ((z.1,z.2.1),z.2.2))

/-- Concatenate the old extents and the actual birth work in precisely the
same row order as the physical sewn network. -/
noncomputable def route : Frame σ (Fin (siteCapacity e s n) × Fin w) :=
  (parallelFrame old (seeded e seed birth)).select fun z =>
    match finSumFinEquiv.symm z.1 with
    | .inl i => .inl (i,z.2)
    | .inr r =>
      let h := finProdFinEquiv.symm r
      .inr (h.1,(Fintype.equivFin (TemplateSite e)).symm h.2,z.2)

theorem route_size : (route e seed old birth).size ≤ old.size+birth.size+1 := by
  have h := pad_size seed (birth.select fun z : A × TemplateSite e × Fin w => ((z.1,z.2.1),z.2.2))
  simp only [Frame.select_size] at h
  simp only [route,Frame.select_size,parallelFrame_size,seeded]
  omega

theorem route_old (x : σ → Bool) (v : Fin s) (j : Fin w) :
    (route e seed old birth).eval x (finSumFinEquiv (.inl v),j) = old.eval x (v,j) := by
  simp [route]

theorem route_birth (x : σ → Bool) (a : A) (v : TemplateSite e) (j : Fin w) :
    (route e seed old birth).eval x (siteSlot e s (seed a) v,j) = birth.eval x ((a,v),j) := by
  simp only [route,siteSlot,Frame.select_eval,Equiv.symm_apply_apply,parallelFrame_eval_inr,seeded,pad_live]

/-- For any sparse set of old sites, the routed words cover the same live
rows as the physical site names. -/
theorem route_covers {P : Type} {bits : P → ℕ} (p : Pack D P bits K) (siteID : p.layout.Site ↪ Fin s)
    (x : σ → Bool) (prev : p.layout.Site → ℕ) (fresh : A → TemplateSite e → ℕ)
    (hp : Covers siteID prev old x)
    (hf : ∀ a v, value (fun j => birth.eval x ((a,v),j)) = fresh a v) :
    Covers (siteRows e p siteID seed) (Sum.elim prev fun z => fresh z.1 z.2) (route e seed old birth) x := by
  constructor
  · rintro (v | ⟨a,v⟩)
    · change value (fun j => (route e seed old birth).eval x (finSumFinEquiv (.inl (siteID v)),j)) = prev v
      simpa only [route_old] using hp.live v
    · change value (fun j => (route e seed old birth).eval x (siteSlot e s (seed a) v,j)) = fresh a v
      simpa only [route_birth] using hf a v
  · intro i hi
    obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective i
    cases u with
    | inl i =>
      have hv : i ∉ Set.range siteID := by rintro ⟨v,rfl⟩; exact hi ⟨.inl v,rfl⟩
      simpa only [route_old] using hp.hole i hv
    | inr r =>
      obtain ⟨⟨a,k⟩,rfl⟩ := finProdFinEquiv.surjective r
      obtain ⟨v,rfl⟩ := (Fintype.equivFin (TemplateSite e)).surjective k
      have ha : a ∉ Set.range seed := by rintro ⟨b,rfl⟩; exact hi ⟨.inr ⟨b,v⟩,rfl⟩
      simpa only [route,Frame.select_eval,Equiv.symm_apply_apply,parallelFrame_eval_inr,seeded,
        pad_hole _ _ _ _ ha] using false_word (w := w)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkParallel
section
/-! # Concatenating child work rows at a normalized sewing node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Shortening.PublicParallel ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {σ : Type*} [Fintype σ] {w : ℕ}
variable {fan V : ℕ}

/-- Concatenate the site words at the input of the next normalized stage.
The preceding frame has already shared all child computations. -/
noncomputable def parallelRows (children : Frame σ (Fin fan × Fin V × Fin w)) : Frame σ (Fin (fan*V) × Fin w) :=
  children.select fun z => let i := finProdFinEquiv.symm z.1; (i.1,i.2,z.2)

/-- Holes in the parallel row numbering come from the corresponding child
rectangle. All other entries retain the exact previous extent. -/
theorem parallel_covers {X : Fin fan → Type*} (names : ∀ i, X i ↪ Fin V) (amount : ∀ i, X i → ℕ)
    (children : Frame σ (Fin fan × Fin V × Fin w)) (x : σ → Bool)
    (h : ∀ i, Covers (names i) (amount i) (children.select fun z => (i,z)) x) :
    Covers (parallelName names) (fun z => amount z.1 z.2) (parallelRows children) x := by
  have atRow (i : Fin fan) (r : Fin V) (j : Fin w) :
      (parallelRows children).eval x (flat i r,j) = children.eval x (i,r,j) := by
    simp only [parallelRows,Frame.select_eval,unflat_flat]
  constructor
  · rintro ⟨i,v⟩
    change value (fun j => (parallelRows children).eval x (flat i (names i v),j)) = amount i v
    simpa only [atRow,Frame.select_eval] using (h i).live v
  · intro i hi
    obtain ⟨⟨a,r⟩,rfl⟩ := finProdFinEquiv.surjective i
    have hr : r ∉ Set.range (names a) := fun he => hi ((parallelName_mem names a r).mpr he)
    change value (fun j => (parallelRows children).eval x (flat a r,j)) = 0
    simpa only [atRow,Frame.select_eval] using (h a).hole r hr

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedExtent
section
/-! # Exact staged site extent from the live endpoints

The virtual scan groups incoming bits by their actual site row and the binary
addition includes its old private work. A hole receives zero from both inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork Word


open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- No live endpoints touch a row outside the image of the physical site table.
The virtual scan returns a zero incidence sum there. -/
theorem incoming_hole {x : σ → Bool} (h : Views.EndpointData N F siteID edgeID portID x)
    (fit : ∀ v, incoming N v < 2^w) (i : Fin s) (hi : i ∉ Set.range siteID) :
    value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j)) = 0 := by
  have hv := CellAddressViews.marker_value N siteID (fun _ => 0) siteID edgeID portID (Views.fields F)
    (OAI.Computability.BorderVNP.Packing.Inherited.Views.virtual_rep N F siteID edgeID portID h) (OAI.Computability.BorderVNP.Packing.Inherited.Views.capacity N siteID fit) i 2
  have outside (v : N.Site) : siteID v ≠ i := fun he => hi ⟨v,he⟩
  let : IsEmpty (N.InsideEdge siteID i) := ⟨fun z => outside _ z.property.1⟩
  let : IsEmpty (Supplied N siteID i) := ⟨fun z => by
    rcases z with e | p
    · exact e.property.elim (outside _) (outside _)
    · exact outside _ p.property⟩
  simpa [Views.frame,guessedSize,siteSize,suppliedSize] using hv

variable (work : Frame σ (Fin s × Fin w))

noncomputable def operands : Frame σ (Fin s × Bool × Fin w) :=
  (parallelFrame work (Views.frame F)).select fun z =>
    if z.2.1 then .inr (.inr (.inr (2,z.1)),z.2.2) else .inl (z.1,z.2.2)

/-- Fixed arithmetic circuit producing every work-plus-incoming width at once.
Endpoint pins suffice to determine the incidence area before any staging
columns or owning cells have been assigned. -/
theorem exists_extent : ∃ f : Frame σ (Fin s × Fin w),
    f.size ≤ work.size + (Views.frame F).size + 1 + s*3*(100*(w+1)^2) ∧
    ∀ x i, let a := value (fun j => work.eval x (i,j))
      let b := value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j))
      a+b < 2^w → value (fun j => f.eval x (i,j)) = a+b := by
  let expr : WidthExpr Bool := .binary .add (.field false) (.field true)
  obtain ⟨f,hs,hf⟩ := exists_words (operands F work) id (fun _ => expr)
  refine ⟨f,?_,?_⟩
  · simpa [operands,expr,WidthExpr.nodes] using hs
  · intro x i a b fit
    let args := fun t => value (fun j => (operands F work).eval x (i,t,j))
    have ha : args false = a := by simp [args,a,operands]
    have hb : args true = b := by simp [args,b,operands]
    have hev : expr.eval args = a+b := by simp [expr,WidthExpr.eval,Op.apply,ha,hb]
    rw [← hev]
    apply hf x i
    exact ⟨value_lt _,value_lt _,(show expr.eval args < 2^w from hev.trans_lt fit)⟩

/-- The incidence scan and extent addition produce a hole-free row image of
the full current site bank, including self-loops and external ports. -/
theorem extent_covers {x : σ → Bool} (rep : Views.EndpointData N F siteID edgeID portID x)
    (state : N.Site → Site) (hin : ∀ v, (state v).incoming = incoming N v)
    (old : Covers siteID (fun v => (state v).work) work x) (room : ∀ v, (state v).size < 2^w)
    (f : Frame σ (Fin s × Fin w))
    (hf : ∀ i, let a := value (fun j => work.eval x (i,j))
      let b := value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j))
      a+b < 2^w → value (fun j => f.eval x (i,j)) = a+b) :
    Covers siteID (fun v => (state v).size) f x := by
  have fit (v : N.Site) : incoming N v < 2^w := by
    rw [← hin v]
    exact (Nat.le_add_left _ _).trans_lt (room v)
  constructor
  · intro v
    have h := hf (siteID v)
    dsimp only at h
    rw [old.live,Views.input_size N F siteID edgeID portID rep fit,← hin v] at h
    exact h (room v)
  · intro i hi
    have h := hf i
    dsimp only at h
    rw [old.hole i hi,incoming_hole N F siteID edgeID portID rep fit i hi,Nat.zero_add] at h
    exact h (Nat.two_pow_pos _)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedParallelValue
section
/-! # Parallel composition of persistent private site programs

Every site in the disjoint union executes its child's original private
program, including the observations of newly born paid entries. Its table
is the actual parallel tensor table, on every external and internal input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening PublicParallel Parallel

variable {copies D M np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Fin copies → Network D P bits)
    (rows : ∀ i, (N i).Edge ↪ Fin M) (portID : P ↪ Fin np) (i : Fin copies) (v : (N i).Site)

private abbrev union := Network.parallel N

private theorem wireOrdinal_eq (z : Incident (N i) v) (k : Fin ((N i).width z.val)) :
    sourceOrder (union N) (parallelName rows) (portRows copies portID) ⟨i,v⟩ (.inl ⟨incident N i v z,k⟩) =
    Fin.cast (incoming_eq N i v).symm (sourceOrder (N i) (rows i) portID v (.inl ⟨z,k⟩)) := by
  apply Fin.ext
  exact (wireOrdinal (union N) _ _ _ (incident N i v z) k).trans
    ((congrArg (· + k.val) (wireStart_eq N rows portID i v z)).trans (wireOrdinal (N i) _ _ _ z k).symm)

private theorem portOrdinal_eq (p : Attached (N i) v) (k : Fin (bits p.val)) :
    sourceOrder (union N) (parallelName rows) (portRows copies portID) ⟨i,v⟩ (.inr ⟨attached N i v p,k⟩) =
    Fin.cast (incoming_eq N i v).symm (sourceOrder (N i) (rows i) portID v (.inr ⟨p,k⟩)) := by
  apply Fin.ext
  exact (portOrdinal (union N) _ _ _ (attached N i v p) k).trans
    ((congrArg (· + k.val) (portStart_eq N rows portID i v p)).trans (portOrdinal (N i) _ _ _ p k).symm)

/-- At a copy-site, the disjoint union's incoming vector reads exactly the original child's rows. -/
theorem parallel_inputWords
    (z : ∀ c : Incident (union N) ⟨i,v⟩, Fin ((union N).width c.val) → Bool)
    (x : ∀ u : Attached (union N) ⟨i,v⟩, Fin (bits u.val.2) → Bool) (k : Fin (incoming (N i) v)) :
    inputWords (union N) (parallelName rows) (portRows copies portID) ⟨i,v⟩ z x (Fin.cast (incoming_eq N i v).symm k) =
      inputWords (N i) (rows i) portID v (fun c => z (incident N i v c)) (fun u => x (attached N i v u)) k := by
  obtain ⟨t,rfl⟩ := (sourceOrder (N i) (rows i) portID v).surjective k
  rcases t with ⟨c,k⟩ | ⟨u,k⟩
  · rw [←wireOrdinal_eq]
    exact (inputWords_wire (union N) _ _ _ z x (incident N i v c) k).trans (inputWords_wire (N i) (rows i) portID v (fun t => z (incident N i v t)) (fun t => x (attached N i v t)) c k).symm
  · rw [←portOrdinal_eq]
    exact (inputWords_port (union N) _ _ _ z x (attached N i v u) k).trans (inputWords_port (N i) (rows i) portID v (fun t => z (incident N i v t)) (fun t => x (attached N i v t)) u k).symm

/-- The child state models its actual table in the parent parallel pack, for arbitrary observation weights. -/
theorem Site.Models.parallelPacks {R : Type*} [AddCommMonoid R] (p : Fin copies → Pack D P bits R)
    (rows : ∀ i, (p i).layout.Edge ↪ Fin M) (portID : P ↪ Fin np) (i : Fin copies) (v : (p i).layout.Site)
    (s : Site) (hsize : s.incoming = Inherited.incoming (p i).layout v) (weight : List (Bool × Option ℕ) → R)
    (models : s.Models (p i).layout (rows i) portID v hsize weight (p i).table) :
    let L := Packing.parallelPacks p
    s.Models L.layout (parallelName rows) (portRows copies portID) ⟨i,v⟩
      (hsize.trans (incoming_eq (fun j => (p j).layout) i v).symm) weight L.table := by
  dsimp only
  intro z x
  have hbits (k : Fin s.incoming) := parallel_inputWords (fun j => (p j).layout) rows portID i v z x (Fin.cast hsize k)
  exact (congrArg (s.value weight) (funext hbits)).trans (models _ _)

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedWorkDirectory
section


/-! # Shared permanent work and extent columns

One shared work circuit and one virtual endpoint scan feed all row additions.
Their old-work outputs are retained directly alongside the computed extent.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork Word

open scoped Classical

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ]
variable (F : Fields s m n C d k w σ) (work : Frame σ (Fin s × Fin w))

/-- The current generation stores the work prefix and full extent in each
named site row. The work gates and incidence scan are run only once. -/
theorem exists_directory :
    ∃ f : Frame σ (Fin s × Bool × Fin w),
      f.size ≤ work.size + (Views.frame F).size + 1 + s*3*(100*(w+1)^2) ∧
      (∀ x i j, f.eval x (i,false,j) = work.eval x (i,j)) ∧
      ∀ x i, let a := value (fun j => work.eval x (i,j))
        let b := value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j))
        a+b < 2^w → value (fun j => f.eval x (i,true,j)) = a+b := by
  let args := operands F work
  let expr : WidthExpr Bool := .binary .add (.field false) (.field true)
  obtain ⟨add,hs,hf⟩ := exists_words (Frame.initial (id : Fin s × Bool × Fin w → _)) id (fun _ => expr)
  let pick (z : Fin s × Bool × Fin w) : (Fin s × Bool × Fin w) ⊕ (Fin s × Fin w) :=
    if z.2.1 then .inr (z.1,z.2.2) else .inl z
  let f := (add.withInput.select pick).subst args
  have cost : add.size ≤ 1+s*3*(100*(w+1)^2) := by simpa [expr,WidthExpr.nodes] using hs
  refine ⟨f,?_,?_,?_⟩
  · simp only [f,args,operands,Frame.subst_size,Frame.select_size,Frame.withInput_size,parallelFrame_size]
    omega
  · intro x i j
    simp [f,pick,args,operands]
  · intro x i a b fit
    let env (t : Bool) := value (fun j => args.eval x (i,t,j))
    have ha : env false = a := by simp [env,args,a,operands]
    have hb : env true = b := by simp [env,args,b,operands]
    have he : expr.eval env = a+b := by simp [expr,WidthExpr.eval,Op.apply,ha,hb]
    have h := hf (args.eval x) i
    simp only [Frame.initial_eval,id_eq] at h
    have hg : expr.Fits w env := ⟨value_lt _,value_lt _,he.trans_lt fit⟩
    simpa only [f,pick,Frame.subst_eval,Frame.select_eval,ite_true,Frame.withInput_eval_inr] using (h hg).trans he

/-- Read the two stored fields as separate gate outputs without recompiling them. -/
noncomputable def column (f : Frame σ (Fin s × Bool × Fin w)) (extent : Bool) : Frame σ (Fin s × Fin w) :=
  f.select fun z => (z.1,extent,z.2)

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Live and vacant words of both columns agree with the actual sparse site
program and physical endpoints. -/
theorem directory_covers {x : σ → Bool} (rep : Views.EndpointData N F siteID edgeID portID x)
    (state : N.Site → Site) (hin : ∀ v, (state v).incoming = incoming N v)
    (old : Covers siteID (fun v => (state v).work) work x) (room : ∀ v, (state v).size < 2^w)
    (f : Frame σ (Fin s × Bool × Fin w)) (hw : ∀ i j, f.eval x (i,false,j) = work.eval x (i,j))
    (he : ∀ i, let a := value (fun j => work.eval x (i,j))
      let b := value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j))
      a+b < 2^w → value (fun j => f.eval x (i,true,j)) = a+b) :
    Covers siteID (fun v => (state v).work) (column f false) x ∧
      Covers siteID (fun v => (state v).size) (column f true) x := by
  constructor
  · constructor
    · intro v; simpa only [column,Frame.select_eval,hw] using old.live v
    · intro i hi; simpa only [column,Frame.select_eval,hw] using old.hole i hi
  · exact extent_covers N F siteID edgeID portID work rep state hin old room (column f true)
      (by simpa only [column,Frame.select_eval] using he)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end
