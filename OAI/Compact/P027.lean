module
-- Regrouped for the proof of MO-444412. See NOTICE and audit/.
public import OAI.Compact.P019
public import OAI.Grouped.G008
public import OAI.Grouped.G014
public import Mathlib.Tactic.FinCases
public import OAI.Grouped.G010
public import OAI.Fused.B0234
public import OAI.Compact.P024
public import OAI.Compact.P025
public import OAI.Compact.P032

@[expose] public section

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CellEmitRange
section


/-! # Native iteration for concatenating compact descriptor fragments

The counter for tabulation is unary, so no loop here requests a number of visits
exponential in a binary input length. Each visit sees the original environment
and its actual binary index. The output concatenates the separately generated
binary fragments in the given order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool}

/-- Tabulate a word-valued function at all smaller indices and concatenate the results. -/
noncomputable def flatRange {n : α → ℕ} {f : α → ℕ → List Bool}
    (hn : Procedure ea unaryCode n) (hf : Procedure (prodCode ea Nat.bits) id (fun x => f x.1 x.2)) :
    Procedure ea id (fun x => (List.range (n x)).flatMap (f x)) := by
  let i := Procedure.first unaryCode ea
  let env := Procedure.second unaryCode ea
  let step := hf.comp (env.pair (Procedure.unaryToBits.comp i))
  let items := (Procedure.tabulate (f := f) [] step).comp (hn.pair (Procedure.identity ea))
  exact (Procedure.listJoinWords.comp items).congrFun (fun _ => List.flatMap_def.symm)

/-- Generate a word for each entry of a named data list, then concatenate. -/
noncomputable def flatMapList (b : β) {items : α → List β} {f : α → β → List Bool}
    (hl : Procedure ea (listCode eb) items)
    (hf : Procedure (prodCode ea eb) id (fun x => f x.1 x.2)) :
    Procedure ea id (fun x => (items x).flatMap (f x)) := by
  let q := (Procedure.listMapWith b [] hf).comp ((Procedure.identity ea).pair hl)
  exact (Procedure.listJoinWords.comp q).congrFun (fun _ => List.flatMap_def.symm)

/-- Use each entry's zero-based binary index together with the original list data. -/
noncomputable def flatMapIdxList (b : β) {items : α → List β} {f : α → ℕ → β → List Bool}
    (hl : Procedure ea (listCode eb) items)
    (hf : Procedure (prodCode ea (prodCode Nat.bits eb)) id (fun x => f x.1 x.2.1 x.2.2)) :
    Procedure ea id (fun x => ((items x).mapIdx (f x)).flatten) :=
  Procedure.listJoinWords.comp ((Procedure.listMapIdxWith b [] hf).comp ((Procedure.identity ea).pair hl))

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0245
section


-- SOURCE OAI.Computability.BorderVNP.PackedGridPublic
section
/-! # A public width and topology independent of the batch network

The public input ordinal fixes each external leaf's tile. A vertex budget suffices
to select a common capacity for all neighbor cables and all batch realizations
of this size, including networks with different private vertex counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Finset
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} {G J : Type} [Group G] [Fintype G] [Fintype J]
variable (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (step : J → G)
variable {n : ℕ} (input : P ≃ Fin n) (order : Fin (Fintype.card G) ≃ G)

/-- Public endpoint-multiplicity budget depending only on the number of slots, the
host size and a common upper bound on the number of fine vertices. -/
def endpointBudget (n s V : ℕ) := 3 * (blockWidth n V + blockWidth s V)

/-- The public grid and external port directory are reconstructed without a fine
network, a choice of private routes, or any of its table entries. -/
def publicGrid (bits : P → ℕ) (s h : ℕ) : Network D P bits where
  Site := G
  Edge := G × J
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src q := q.1
  dst q := q.1 * step q.2
  width _ := cableWidth G (endpointBudget n s (Fintype.card G)) h
  attach p := order (leafSlot (Fintype.card_pos (α := G)) n (input p)).1
  position g := (position g).val
  in_ball g := (position g).property

variable (N : Network D P bits) (inject : Function.Injective N.attach)

/-- The upper bound on the number of fine sites covers the actual number of internal
sites, including when some public blocks are empty. -/
theorem initialLoad_le {s : ℕ} (hv : Fintype.card N.Site ≤ s) :
    N.initialLoad input G ≤ endpointBudget n s (Fintype.card G) := by
  have ht := (Fintype.card_le_of_injective (fun x : N.OtherSite => x.val) Subtype.val_injective).trans hv
  have hh := (gc_mul_ceilDiv (Fintype.card_pos (α := G))).monotone_l ht
  exact Nat.mul_le_mul_left 3 (Nat.add_le_add_left hh _)

omit [Fintype J] in
/-- The private routing certifies the prescribed public cap even when its fine network
uses fewer sites than allowed by the public vertex budget. -/
theorem routed_public (invStep : ∀ j, ∃ k, step k = (step j)⁻¹) {s h : ℕ}
    (hv : Fintype.card N.Site ≤ s)
    (degree : ∀ v, (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card ≤ 3)
    (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    Nonempty (Routed N (N.initialPlace input inject order) step invStep
      (endpointBudget n s (Fintype.card G)) h) := by
  obtain ⟨r⟩ := N.routed_initial step invStep input inject order degree short
  refine ⟨r.walk,fun g => (r.visits g).trans ?_⟩
  have hh := initialLoad_le (G := G) input N hv
  unfold cableWidth
  gcongr

/-- Exposing just the canonical neighbor and leaf names gives exactly this public
layout. Only the private site tables depend on the actual fine circuit. -/
theorem grid_eq_public (s h : ℕ) :
    N.cayleyGrid (N.initialPlace input inject order) position step
      (cableWidth G (endpointBudget n s (Fintype.card G)) h) =
        publicGrid position step input order bits s h := by
  unfold Network.cayleyGrid Network.uniformGrid publicGrid
  congr 1
  funext p
  exact N.initialPlace_attach input inject order p

include inject in
/-- Any bounded-volume degree-three bit network is realized on the common public grid.
One local table per cell works simultaneously for every external input. -/
theorem public_tables {R : Type*} [CommSemiring R] (invStep : ∀ j, ∃ k, step k = (step j)⁻¹)
    {s h : ℕ} (hv : Fintype.card N.Site ≤ s) (unit : ∀ e, N.width e ≤ 1)
    (degree : ∀ v, (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card ≤ 3)
    (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) (table : N.Tables R) :
    ∃ t : (publicGrid position step input order bits s h).Tables R, ∀ x,
      (publicGrid position step input order bits s h).value t x = N.value table x := by
  obtain ⟨r⟩ := routed_public step input order N inject invStep hv degree short
  rw [← grid_eq_public position step input order N inject]
  exact exists_tables position r unit table

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridLocalBounds
section
/-! # Expanded private items per initial grid cell

The original box and its bounded-degree ends cost a constant per fine vertex apart
from its supplied private table description. Each additional routing visit contributes
at most five more expanded items. The public topology charges one descriptor per
directed cable end regardless of the private use of that channel.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Shortening Finset
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)

private theorem testedWidth_const {E : Type*} [Fintype E] (w : ℕ) (test : E → Prop) :
    testedWidth (fun _ : E => w) test = (univ.filter test).card * w := by
  unfold testedWidth
  rw [← sum_filter, sum_const,nsmul_eq_mul]
  rfl

private theorem testedWidth_le {E : Type*} [Fintype E] (w : E → ℕ) (test : E → Prop) (cap : ℕ)
    (hw : ∀ e, w e ≤ cap) :
    testedWidth w test ≤ (univ.filter test).card * cap := by
  rw [← testedWidth_const]
  apply sum_le_sum
  intro e _
  by_cases hh : test e <;> simp [hh,hw]

/-- A single fine site has at most three wire ends and one external bit port. Its
own box and the payload of its table are charged in the expanded count. -/
theorem fine_site_records [Fintype P] (degree : ∀ v, (univ.filter fun e => N.src e = v).card +
    (univ.filter fun e => N.dst e = v).card ≤ 3) (unit : ∀ e, N.width e ≤ 1)
    (external : ∀ p, bits p ≤ 1) (distinct : Function.Injective N.attach)
    (expanded : Bool) (payload : N.Site → ℕ) (v : N.Site) :
    localRecords N expanded (fun _ => 0) payload (· = v) ≤ 9 + payload v := by
  unfold localRecords
  have hcost {w : ℕ} (hw : w ≤ 1) : recordCost expanded w ≤ 2 := by
    cases expanded with
    | false => simp [recordCost]
    | true => simp [recordCost]; omega
  have hs := testedWidth_le (fun e => recordCost expanded (N.width e)) (fun e => N.src e = v) 2
    (fun e => hcost (unit e))
  have hd := testedWidth_le (fun e => recordCost expanded (N.width e)) (fun e => N.dst e = v) 2
    (fun e => hcost (unit e))
  have hp := testedWidth_le (fun p => recordCost expanded (bits p)) (fun p => N.attach p = v) 2
    (fun p => hcost (external p))
  have h1 : (univ.filter fun p => N.attach p = v).card ≤ 1 :=
    card_le_one.mpr fun _ ha _ hb => distinct ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hb : testedWidth (fun i => boxCost expanded 0 (payload i)) (· = v) ≤ 1+payload v := by
    simp [testedWidth,boxCost,recordCost]
    cases expanded <;> simp
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hb hs) hd) hp).trans
  have hv := degree v
  omega

/-- The leaf block and the evenly distributed internal sites bound the number of
actual original fine vertices in a cell. -/
theorem occupancy_initial {G : Type} [Group G] [Fintype G] {n : ℕ} (input : P ≃ Fin n)
    (distinct : Function.Injective N.attach) (order : Fin (Fintype.card G) ≃ G) (g : G) :
    (univ.filter fun v => N.initialPlace input distinct order v = g).card ≤
      blockWidth n (Fintype.card G) + blockWidth (Fintype.card N.OtherSite) (Fintype.card G) := by
  let ix := N.siteOrder input distinct
  let addr := initialAddress (Fintype.card_pos (α := G)) n (Fintype.card N.OtherSite)
  have he : (univ.filter fun v => N.initialPlace input distinct order v = g).card =
      (univ.filter fun v => (addr v).1 = order.symm g).card := by
    simp only [card_eq_sum_ones,sum_filter]
    rw [← ix.sum_comp (fun a => if (addr a).1 = order.symm g then (1:ℕ) else 0)]
    apply sum_congr rfl
    intro v _
    simp [Network.initialPlace,addr,ix,← Equiv.eq_symm_apply]
  exact he.trans_le (initial_occupancy (Fintype.card_pos (α := G)) n (Fintype.card N.OtherSite) _)

/-- With private table payloads of size at most `w`, the original records cost at most
`9+w` per fine site in the two blocks that were allocated to the cell. -/
theorem original_cell_records [Fintype P] {G : Type} [Group G] [Fintype G] {n : ℕ} (input : P ≃ Fin n)
    (distinct : Function.Injective N.attach) (order : Fin (Fintype.card G) ≃ G) (g : G)
    (degree : ∀ v, (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card ≤ 3)
    (unit : ∀ e, N.width e ≤ 1) (external : ∀ p, bits p ≤ 1)
    (expanded : Bool) (payload : N.Site → ℕ) {w : ℕ} (hw : ∀ v, payload v ≤ w) :
    localRecords N expanded (fun _ => 0) payload (fun v => N.initialPlace input distinct order v = g) ≤
      (blockWidth n (Fintype.card G) + blockWidth (Fintype.card N.OtherSite) (Fintype.card G))*(9+w) := by
  let S := univ.filter fun v => N.initialPlace input distinct order v = g
  have he : (fun v => N.initialPlace input distinct order v = g) = (fun v => id v ∈ S) := by
    funext v; simp [S]
  rw [he,localRecords_near]
  calc
    _ ≤ ∑ _v ∈ S, (9+w) := by
      apply sum_le_sum
      intro v _
      exact (fine_site_records N degree unit external distinct expanded payload v).trans
        (Nat.add_le_add_left (hw v) _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply Nat.mul_le_mul_right
      convert! occupancy_initial N input distinct order g using 2
      congr 2
      exact Subsingleton.elim _ _

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridSlots
section
/-! # The paper's padded block width for the live external slots

The prewired tensor exposes only literal, exterior-link and pin positions. Nevertheless
the block width is computed from the full processor-slot budget `r*n`. Embedding the
live ordinals as an initial segment leaves the unused positions empty. In particular
it introduces neither new graph vertices nor artificial external ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Packing
open scoped Classical
variable {D n : ℕ} {P G : Type} {bits : P → ℕ} [Group G] [Fintype G]
variable (N : Network D P bits) (input : P ≃ Fin n) (inject : Function.Injective N.attach)
variable (order : Fin (Fintype.card G) ≃ G) (slots : ℕ) (fit : n ≤ slots)

/-- Live leaves occupy the first `n` positions of the public slot space. The remaining
vertices retain their private internal numbering. -/
noncomputable def slotIndex : N.Site ↪ Fin slots ⊕ Fin (Fintype.card N.OtherSite) :=
  (N.siteOrder input inject).toEmbedding.trans
    ((Fin.castLEEmb fit).sumMap (Function.Embedding.refl _))

/-- Actual cell of each fine site using the paper's prescribed number of slots. -/
noncomputable def slotPlace (v : N.Site) : G :=
  order ((initialAddress (Fintype.card_pos (α := G)) slots (Fintype.card N.OtherSite)
    (N.slotIndex input inject slots fit v)).1)

/-- For every live port, the public slot address uses the full block width
`ceil(slots / card G)` and the original live ordinal. -/
theorem slotPlace_attach (p : P) :
    N.slotPlace input inject order slots fit (N.attach p) =
      order (leafSlot (Fintype.card_pos (α := G)) slots ((input p).castLE fit)).1 := by
  unfold slotPlace slotIndex
  simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,siteOrder_attach]
  rfl

end Crossing.Network

namespace Packing.GridPlacement

open Crossing Finset
open scoped Classical
variable {D n : ℕ} {P G J : Type} {bits : P → ℕ} [Group G] [Fintype G]
variable (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (step : J → G)
variable (input : P ≃ Fin n) (order : Fin (Fintype.card G) ≃ G)

/-- Public host with the exact paper block width, including empty positions at its end. -/
def publicGridSlots [Fintype J] (bits : P → ℕ) (slots : ℕ) (fit : n ≤ slots) (s h : ℕ) :
    Network D P bits where
  Site := G
  Edge := G × J
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src q := q.1
  dst q := q.1 * step q.2
  width _ := cableWidth G (endpointBudget slots s (Fintype.card G)) h
  attach p := order (leafSlot (Fintype.card_pos (α := G)) slots ((input p).castLE fit)).1
  position g := (position g).val
  in_ball g := (position g).property

variable (N : Network D P bits) (inject : Function.Injective N.attach) (slots : ℕ) (fit : n ≤ slots)

/-- A sparse initial segment of live leaves has exactly the same route guarantee as
the full initial slot layout. The vertex budget also bounds all nonleaf blocks. -/
theorem routed_public_slots (invStep : ∀ j, ∃ k, step k = (step j)⁻¹) {s h : ℕ}
    (hv : Fintype.card N.Site ≤ s)
    (degree : ∀ v, (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card ≤ 3)
    (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    Nonempty (Routed N (N.slotPlace input inject order slots fit) step invStep
      (endpointBudget slots s (Fintype.card G)) h) := by
  obtain ⟨p,hp⟩ := CayleyPaths.simple_paths step invStep h short
  let idx := N.slotIndex input inject slots fit
  have hd (v) : (univ.filter fun e => idx (N.src e) = v).card +
      (univ.filter fun e => idx (N.dst e) = v).card ≤ 3 := by
    by_cases used : v ∈ Set.range idx
    · obtain ⟨w,rfl⟩ := used
      simpa only [idx.injective.eq_iff] using degree w
    · have missing (w : N.Site) : idx w ≠ v := fun eq => used ⟨w,eq⟩
      simp [missing]
  have hs (u : G) : (CayleyPaths.sites step invStep p u).card ≤ h+1 := by
    rw [CayleyPaths.sites,List.toFinset_card_of_nodup (p u).nodup_support,(p u).val.length_support]
    exact Nat.succ_le_succ (hp u)
  obtain ⟨mid,hm⟩ := exists_initial_routing order (CayleyPaths.sites step invStep p)
    (fun e => idx (N.src e)) (fun e => idx (N.dst e)) hd hs
  let cell := N.slotPlace input inject order slots fit
  let left := cell ∘ N.src
  let right := cell ∘ N.dst
  refine ⟨fun e => CayleyPaths.route step invStep p (left e) (right e) (mid e),fun g => ?_⟩
  have hOther := (Fintype.card_le_of_injective (fun v : N.OtherSite => v.val) Subtype.val_injective).trans hv
  have hcap : 3*(blockWidth slots (Fintype.card G) + blockWidth (Fintype.card N.OtherSite) (Fintype.card G)) ≤
      endpointBudget slots s (Fintype.card G) := Nat.mul_le_mul_left _ (Nat.add_le_add_left
        ((gc_mul_ceilDiv (Fintype.card_pos (α := G))).monotone_l hOther) _)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_sum]
  apply (Finset.sum_le_sum fun e _ => Nat.cast_le.mpr (CayleyPaths.count_route step invStep p left right e (mid e) g)).trans
  apply (hm g).trans
  apply le_trans _ (real_bound_le_cableWidth G (endpointBudget slots s (Fintype.card G)) h)
  simp only [Nat.cast_add,Nat.cast_one]
  gcongr

/-- The final geometry, port directory and neighbor widths have precisely their
publicly prescribed values after all the choices of private paths. -/
theorem grid_eq_public_slots [Fintype J] (s h : ℕ) :
    N.cayleyGrid (N.slotPlace input inject order slots fit) position step
      (cableWidth G (endpointBudget slots s (Fintype.card G)) h) =
        publicGridSlots position step input order bits slots fit s h := by
  unfold Network.cayleyGrid Network.uniformGrid publicGridSlots
  congr 1
  funext p
  exact N.slotPlace_attach input inject order slots fit p

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridSlotBounds
section
/-! # Counting the sites retained in the paper's padded initial slots

A live input occupies just one slot in its public block, and each internal site has a
different position in its internal block. A route adds one fine site per ordered visit.
The one-copy directory therefore has at most the two block capacities plus the public
congestion width many fine factors, independently of how the private routes were chosen.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Finset
open scoped Classical
variable {D n : ℕ} {P G : Type} {bits : P → ℕ} [Group G] [Fintype G]
variable (N : Network D P bits) (input : P ≃ Fin n) (inject : Function.Injective N.attach)
variable (order : Fin (Fintype.card G) ≃ G) (slots : ℕ) (fit : n ≤ slots)

/-- The public upper vertex budget and the slot budget bound the actual number of old
sites in every padded block. -/
theorem occupancy_slots {s : ℕ} (hv : Fintype.card N.Site ≤ s) (g : G) :
    (univ.filter fun v => N.slotPlace input inject order slots fit v = g).card ≤
      blockWidth slots (Fintype.card G) + blockWidth s (Fintype.card G) := by
  let addr := (N.slotIndex input inject slots fit).trans
    (initialAddress (Fintype.card_pos (α := G)) slots (Fintype.card N.OtherSite))
  let offset (v : {v : N.Site // N.slotPlace input inject order slots fit v = g}) := (addr v.val).2
  have hi : Function.Injective offset := by
    intro a b he
    exact Subtype.ext (addr.injective (Prod.ext (order.injective (a.property.trans b.property.symm)) he))
  have hcard := Fintype.card_le_of_injective offset hi
  have hOther := (Fintype.card_le_of_injective (fun v : N.OtherSite => v.val) Subtype.val_injective).trans hv
  apply le_trans _ (Nat.add_le_add_left ((gc_mul_ceilDiv (Fintype.card_pos (α := G))).monotone_l hOther) _)
  simp only [Fintype.card_subtype,Fintype.card_sum,Fintype.card_fin] at hcard
  convert! hcard using 2
  simp only [blockWidth,Network.OtherSite,Fintype.card_subtype]


variable {G J : Type} [Group G] [Fintype G] {step : J → G} {invStep : ∀ j, ∃ k, step k = (step j)⁻¹}
variable {place : N.Site → G} {k h : ℕ} (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (r : Routed N place step invStep k h)

/-- The number of fine factors stored in a routed cell is the number of original sites
there plus the exact number of added equality sites along all the ordered walks. -/
theorem routed_site_count (g : G) :
    Fintype.card {v : (N.subdivide (wireRoutes position r)).Site // cell position r v = g} =
      (univ.filter fun v => place v = g).card + ∑ e, (r.walk e).support.count g := by
  rw [Fintype.card_subtype]
  simp only [card_eq_sum_ones,sum_filter]
  erw [Fintype.sum_sum_type]
  congr 1
  erw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro e _
  exact WalkLayout.sum_vertex_hits _ (r.walk e) g

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0247
section


-- SOURCE OAI.Computability.BorderVNP.PackedGridDirectory
section
/-! # One private box directory for all copies at an initial grid cell

The directory orders its fine sites by their original names. It stores each site's local
factor once and uses one public repeat record for the bottom bundle. Actual `Packet.factor`
and `Packet.fieldList` word lengths bound its private description.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Finset
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)
variable {m n s : ℕ} (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Ascending fine site names among the sites retained in this cell. -/
noncomputable def siteList : List {v : N.Site // cell v = c} := by
  let order := (Function.Embedding.subtype (fun v => cell v = c)).trans siteID
  letI := LinearOrder.lift' order order.injective
  exact List.ofFn ((Fintype.orderIsoFinOfCardEq _ rfl).toEquiv)

omit [Fintype P] in
@[simp] theorem siteList_length :
    (siteList N cell c siteID).length = Fintype.card {v : N.Site // cell v = c} := List.length_ofFn

omit [Fintype P] in
@[simp] theorem mem_siteList (v : {v : N.Site // cell v = c}) :
    v ∈ siteList N cell c siteID := by
  unfold siteList
  rw [List.mem_ofFn]
  exact Equiv.surjective _ v

variable (rules : ∀ v : {v : N.Site // cell v = c}, Rule N v.val)

/-- Each local factor occurs exactly once in the stored one-copy description. -/
noncomputable def factors : List Factor :=
  (siteList N cell c siteID).map (fun v => ruleFactor N cell c edgeID portID v (Fintype.equivFin _) (rules v))

/-- The private one-copy box is repeated by one public record at the actual per-copy
assignment stride. A unary factor can refer to copy-indexed report bits outside the box. -/
noncomputable def directory (copies : ℕ) : Directory where
  boxes := [factors N cell c siteID edgeID portID rules]
  records := [.box 0 0 copies (stride N cell c)]
  reportedCounts := []

/-- Reading the public repeat record visits each stored factor at its own copy offset. -/
theorem directory_occurrences (copies : ℕ) :
    (directory N cell c siteID edgeID portID rules copies).occurrences =
      (List.range copies).flatMap (fun i => (siteList N cell c siteID).map fun v =>
        (⟨ruleFactor N cell c edgeID portID v (Fintype.equivFin _) (rules v),
          i*stride N cell c,i⟩ : Occurrence)) := by
  simp [Directory.occurrences,directory,factors,List.map_map,Function.comp_def]

theorem mapM_present {A B : Type} (xs : List A) (f : A → Option B) :
    (xs.mapM f).isSome = true ↔ ∀ x ∈ xs, (f x).isSome = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : f x with
    | none => simp [List.mapM_cons,h,Option.pure_def]
    | some y =>
      cases hr : xs.mapM f with
      | none => simpa [List.mapM_cons, h, hr, Option.pure_def] using ih
      | some ys => simp_all [List.mapM_cons,Option.pure_def]

/-- A cell's complete private pass condition checks every fine Boolean factor and
reported unary use in every actual copy of the physical bundle. -/
theorem directory_accepts (copies : ℕ) (bank : ℕ → Bool) :
    ((directory N cell c siteID edgeID portID rules copies).observations bank).isSome = true ↔
      ∀ i < copies, ∀ v : {v : N.Site // cell v = c},
        accepts N cell c edgeID portID v bank (i*stride N cell c) i (rules v) = true := by
  rw [Directory.observations,mapM_present,directory_occurrences]
  simp only [List.mem_flatMap,List.mem_range,List.mem_map,forall_exists_index,and_imp]
  constructor
  · intro hh i hi v
    have hp := hh _ i hi v (mem_siteList N cell c siteID v) rfl
    rw [observe_rule] at hp
    simpa using hp
  · rintro h _ i hi v _ rfl
    rw [observe_rule]
    simp [h i hi v]

/-- The entire private one-copy payload takes at most one length word plus fourteen
words per fine site. It is stored once at any positive or zero repeat count. -/
theorem box_words_le (degree : ∀ v : {v : N.Site // cell v = c}, Fintype.card (CellBox.Lane N v.val) ≤ 3) :
    (Packet.fieldList Packet.factor (factors N cell c siteID edgeID portID rules)).length ≤
      1 + 14*Fintype.card {v : N.Site // cell v = c} := by
  unfold Packet.fieldList factors
  rw [List.length_cons,List.length_flatMap,List.map_map]
  have hh := List.sum_le_sum (l := siteList N cell c siteID) (g := Function.const _ 14)
    (fun v _ => factor_words_le N cell c edgeID portID v (Fintype.equivFin _) (degree v) (rules v))
  simp only [List.map_const,List.sum_replicate,siteList_length,nsmul_eq_mul] at hh
  rw [Nat.add_comm 1, Nat.mul_comm 14]
  apply Nat.succ_le_succ
  convert! hh using 1

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellProfileEmitFields
section
/-! # Decoding the typed payload of a profile record

The transport contains a binary selector width. Every crossing profile's selector
has width at most the length of its histogram. A finite procedure can therefore
recover a unary iteration bound from the histogram and clip the binary field to it.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.ProfileData

open ExactQuantumFactoring ExactQuantumFactoring.BitStackProgram

/-- Typed payload of the fourth public record constructor. -/
abbrev Data := ℕ × Port × ℕ × List ℕ × List Route

/-- Native product/list encoding after the profile tags have been consumed. -/
def code : Data → List Bool :=
  prodCode Nat.bits (prodCode Typed.port (prodCode Nat.bits (prodCode Typed.naturals (listCode Typed.route))))

/-- Physical wire-port triple, read from its existing encoding. -/
noncomputable def portFields : Procedure Typed.port (prodCode Nat.bits (prodCode Nat.bits Nat.bits)) Typed.portFields :=
  (Procedure.identity _).precompose Typed.portFields

/-- Route identifier, width, and the two physical ports. -/
noncomputable def routeFields : Procedure Typed.route (prodCode Nat.bits (prodCode Nat.bits (prodCode Typed.port Typed.port)))
    Typed.routeFields := (Procedure.identity _).precompose Typed.routeFields

variable {α : Type} {ea : α → List Bool} {d : α → Data}

/-- Number of original copies in the reported profile. -/
noncomputable def copies (p : Procedure ea code d) : Procedure ea Nat.bits (fun x => (d x).1) :=
  (Procedure.first ..).comp p

/-- Selector port. -/
noncomputable def selector (p : Procedure ea code d) : Procedure ea Typed.port (fun x => (d x).2.1) :=
  (Procedure.first ..).comp ((Procedure.second ..).comp p)

/-- Number of selector lanes, represented in binary. -/
noncomputable def width (p : Procedure ea code d) : Procedure ea Nat.bits (fun x => (d x).2.2.1) :=
  (Procedure.first ..).comp ((Procedure.second ..).comp ((Procedure.second ..).comp p))

/-- List of announced multiplicities in term order. -/
noncomputable def histogram (p : Procedure ea code d) : Procedure ea Typed.naturals (fun x => (d x).2.2.2.1) :=
  (Procedure.first ..).comp ((Procedure.second ..).comp ((Procedure.second ..).comp ((Procedure.second ..).comp p)))

/-- Ordered physical route records. -/
noncomputable def routes (p : Procedure ea code d) : Procedure ea (listCode Typed.route) (fun x => (d x).2.2.2.2) :=
  (Procedure.second ..).comp ((Procedure.second ..).comp ((Procedure.second ..).comp ((Procedure.second ..).comp p)))

/-- Recover a unary term count from the explicit histogram. -/
noncomputable def terms (p : Procedure ea code d) : Procedure ea unaryCode (fun x => (d x).2.2.2.1.length) :=
  (NativeAIG.Emission.listUnaryLength Nat.bits 0).comp (histogram p)

/-- Obtain the unary selector width bounded by the number of terms. -/
noncomputable def clippedWidth (p : Procedure ea code d) :
    Procedure ea unaryCode (fun x => min (d x).2.2.2.1.length (d x).2.2.1) :=
  Procedure.clippedUnary.comp ((terms p).pair (width p))

/-- For the binary width of the actual crossing profiles, clipping gives the original width. -/
theorem crossing_width (A : ℕ) : min A (Nat.clog 2 A) = Nat.clog 2 A :=
  min_eq_right (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le : A ≤ 2^A))

end CellSparse.Packet.Emit.ProfileData

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellTypedRecordSize
section
/-! # Encoded size of one isolated public wiring record

The variable integer fields cost their binary widths. The number of fields is
the true scalar count in the transport format, including the advertised
histogram values and the routes in the physical order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open ExactQuantumFactoring.BitStackProgram

/-- The raw scalar count of a profile header includes two list counts and eight
fields per route. -/
theorem record_profile_length (c : ℕ) (p : Port) (w : ℕ) (hs : List ℕ) (rs : List Route) :
    (record (.profile c p w hs rs)).length = 8 + hs.length + 8*rs.length := by
  have hr : (rs.flatMap route).length = 8*rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp [route,port] at ih ⊢; omega
  simp [record,port,vector,fieldList,hr]; omega

theorem list_length_le {T : Type} (e : T → List Bool) (xs : List T) (L : ℕ)
    (h : ∀ x ∈ xs, (e x).length ≤ L) : (listCode e xs).length ≤ xs.length*(2*L+2)+1 := by
  simpa using listCode_length_map_bound e id xs L h

theorem port_length_le (p : Port) {U : ℕ} (hp : Profile.PortBound U p) :
    (Typed.port p).length ≤ 5*U.size+2 := by
  obtain ⟨hb,hc,hl⟩ := hp
  have := Nat.size_le_size hb; have := Nat.size_le_size hc; have := Nat.size_le_size hl
  simp only [Typed.port,Typed.portFields,prodCode,pairBits_length,Nat.size_eq_bits_len]
  omega

private theorem route_length_le (r : Route) {U : ℕ}
    (hr : r.term ≤ U ∧ r.lanes ≤ U ∧ Profile.PortBound U r.original ∧ Profile.PortBound U r.compact) :
    (Typed.route r).length ≤ 24*(U.size+1) := by
  have ht := Nat.size_le_size hr.1
  have hl := Nat.size_le_size hr.2.1
  have ho := port_length_le r.original hr.2.2.1
  have hc := port_length_le r.compact hr.2.2.2
  simp only [Typed.route,Typed.routeFields,prodCode,pairBits_length,Nat.size_eq_bits_len]
  omega

/-- One record in the CQF procedure encoding has length linear in its actual
number of transported scalars and the maximum binary field width. -/
theorem typed_record_length (r : Record) {U : ℕ} (hu : RecordFields r U) :
    (Typed.record r).length ≤ 64*(record r).length*(U.size+1) := by
  cases r with
  | zero c l p =>
    obtain ⟨⟨hc,hl,hp⟩,_⟩ := hu
    have := Nat.size_le_size hc; have := Nat.size_le_size hl; have := port_length_le p hp
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    change _ ≤ 64*6*(U.size+1); omega
  | equal c l p q =>
    obtain ⟨⟨hc,hl,hp,hq⟩,_⟩ := hu
    have := Nat.size_le_size hc; have := Nat.size_le_size hl; have := port_length_le p hp; have := port_length_le q hq
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    change _ ≤ 64*9*(U.size+1); omega
  | box i b c s =>
    obtain ⟨_,hi,hb,hc,hs⟩ := hu
    have := Nat.size_le_size hi; have := Nat.size_le_size hb; have := Nat.size_le_size hc; have := Nat.size_le_size hs
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    change _ ≤ 64*5*(U.size+1); omega
  | profile c p w hist rs =>
    obtain ⟨⟨hc,hw,_,_,hp,hr⟩,hh⟩ := hu
    have := Nat.size_le_size hc; have := Nat.size_le_size hw; have := port_length_le p hp
    have hx := list_length_le Nat.bits hist U.size (fun x h => by simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (hh x h))
    have hz := list_length_le Typed.route rs (24*(U.size+1)) (fun r h => route_length_le r (hr r h))
    rw [record_profile_length]
    simp only [Typed.record,Typed.recordFields,Typed.naturals,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    nlinarith only [hx,hz,Nat.size_le_size hc,Nat.size_le_size hw,port_length_le p hp,
      Nat.zero_le (hist.length*U.size),Nat.zero_le (rs.length*U.size),Nat.zero_le U.size,Nat.zero_le hist.length,Nat.zero_le rs.length]

/-- For a fixed number of fields in each source record, only a logarithmic input
reaches the individual leaf serializer on that record. -/
theorem typed_record_length_of_field_count (D : Directory) (p : ℕ) {U B : ℕ}
    (h : RawFields D p U) (hrows : ∀ r ∈ D.records, (record r).length ≤ B) :
    ∀ r ∈ D.records, (Typed.record r).length ≤ 64*B*(U.size+1) := fun r hr =>
  (typed_record_length r (h.records r hr)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hrows _ hr)))

end CellSparse.Packet

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketReadScalar
section
/-! # Reading the actual binary word framing of a sparse packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord)


private def view (s : Store Register) (dst : Register) (src acc token : List Bool) :=
  Function.update (Function.update (Function.update s Register.input src) dst acc) Register.control token

private theorem write_source (s : Store Register) (dst : Register) (hd : dst ≠ Register.input)
    (src acc token xs : List Bool) : Function.update (view s dst src acc token) Register.input xs = view s dst xs acc token := by
  funext k; by_cases hi : k = Register.input <;> by_cases h : k = dst <;> simp_all [view, Function.update]

private theorem write_target (s : Store Register) (dst : Register) (hd : dst ≠ Register.control)
    (src acc token xs : List Bool) : Function.update (view s dst src acc token) dst xs = view s dst src xs token := by
  funext k; by_cases h : k = dst <;> simp_all [view, Function.update]

private theorem write_token (s : Store Register) (dst : Register) (src acc token xs : List Bool) :
    Function.update (view s dst src acc token) Register.control xs = view s dst src acc xs := Function.update_idem ..

def part (dst : Register) (emit : Emit) (b : Bool) : Program Register :=
  .seq (pushWord dst (emit b).reverse) (.push Register.control true)

def tick (dst : Register) (emit : Emit) : Program Register :=
  .cases Register.input .skip (.cases Register.input .skip (part dst emit false) (part dst emit true)) .skip

def wordLoop (dst : Register) (emit : Emit) : Program Register :=
  .loop Register.control (tick dst emit) (tick dst emit)

def cost (emit : Emit) : List Bool → ℕ
  | [] => 4
  | b :: bs => cost emit bs + (emit b).length + 5

private theorem part_run (s : Store Register) (dst : Register) (hd : dst ≠ Register.control)
    (emit : Emit) (b : Bool) (src acc : List Bool) :
    Runs (part dst emit b) (view s dst src acc []) (view s dst src ((emit b).reverse ++ acc) [true])
      ((emit b).length+2) := by
  have hr := pushWord_runs dst (emit b).reverse (view s dst src acc [])
  simp only [view, Function.update_of_ne hd, Function.update_self, List.length_reverse] at hr
  change Runs _ _ (Function.update (view s dst src acc []) dst _) _ at hr
  rw [write_target s dst hd] at hr
  have ht := Runs.push (view s dst src ((emit b).reverse ++ acc) []) Register.control true
  rw [write_token] at ht
  change Runs _ _ (view s dst src ((emit b).reverse ++ acc) [true]) _ at ht
  have h := Runs.seq hr ht
  rw [show 1 + ((emit b).length+1) = (emit b).length+2 by omega] at h
  exact h

private theorem loop_run (s : Store Register) (dst : Register) (hi : dst ≠ Register.input) (hc : dst ≠ Register.control)
    (emit : Emit) (bs rest acc : List Bool) :
    Runs (wordLoop dst emit) (view s dst (codeWord bs ++ rest) acc [true])
      (view s dst rest ((bs.flatMap emit).reverse ++ acc) []) (cost emit bs) := by
  induction bs generalizing acc with
  | nil =>
    let u := view s dst (true :: rest) acc []
    have hr : Runs (tick dst emit) u (view s dst rest acc []) 2 := by
      apply Runs.cases_true (xs := rest)
      · simp [u,view,hi.symm]
      · simpa only [u,write_source s dst hi] using Runs.skip (view s dst rest acc [])
    apply Runs.loop_true (xs := []) (a := 2) (b := 1)
    · rfl
    · simpa only [u, codeWord, List.singleton_append, write_token] using hr
    · exact Runs.loop_nil rfl
  | cons b bs ih =>
    let src := codeWord bs ++ rest
    have hr : Runs (tick dst emit) (view s dst (false::b::src) acc [])
        (view s dst src ((emit b).reverse ++ acc) [true]) ((emit b).length+4) := by
      apply Runs.cases_false (xs := b::src)
      · simp [view,hi.symm]
      · rw [write_source s dst hi]
        cases b with
        | false => apply Runs.cases_false (xs := src) (by simp [view,hi.symm]); rw [write_source s dst hi]; exact part_run s dst hc emit false src acc
        | true => apply Runs.cases_true (xs := src) (by simp [view,hi.symm]); rw [write_source s dst hi]; exact part_run s dst hc emit true src acc
    have ht := ih ((emit b).reverse ++ acc)
    have hh := Runs.loop_true (p := tick dst emit) (xs := []) (s := view s dst (false::b::src) acc [true])
      (by rfl : view s dst (false::b::src) acc [true] Register.control = true :: []) (by simpa only [write_token] using hr) ht
    simpa only [src, cost, wordLoop, codeWord, List.cons_append, List.flatMap_cons,
      List.reverse_append, List.append_assoc, Nat.add_assoc] using hh

private theorem cost_bound (emit : Emit) (w : List Bool) :
    cost emit w+2 ≤ (max (emit false).length (emit true).length+6)*(w.length+1) := by
  induction w with
  | nil => simp [cost]
  | cons b bs ih =>
    have hb : (emit b).length ≤ max (emit false).length (emit true).length := by cases b <;> simp
    simp only [cost, List.length_cons]
    rw [Nat.mul_succ]
    omega

/-- Parse one row marker, its quoted binary payload and its terminator. The supplied static
map expands each payload bit directly to the appropriate output framing. -/
def readScalarCode (dst : Register) (emit : Emit) : Program Register :=
  .cases Register.input .skip .skip (.seq (.push Register.control true) (wordLoop dst emit))

/-- The scalar reader preserves the suffix, emits exactly the payload bits and returns its
control stack to empty. It can instead load the reversed payload onto the digit scratch stack. -/
theorem readScalarCode_runs (s : Store Register) (dst : Register) (hi : dst ≠ Register.input) (hc : dst ≠ Register.control)
    (emit : Emit) (w rest : List Bool) (hsrc : s Register.input = true :: (codeWord w ++ rest)) (hctrl : s Register.control = []) :
    ∃ c ≤ (max (emit false).length (emit true).length + 6)*(w.length+1),
    Runs (readScalarCode dst emit) s
      (Function.update (Function.update s Register.input rest) dst ((w.flatMap emit).reverse ++ s dst)) c := by
  have hv (src out : List Bool) : view s dst src out [] = Function.update (Function.update s Register.input src) dst out := by
    funext k; by_cases hk : k = Register.control <;> simp_all [view,Function.update, hc.symm]
  have hu : Function.update s Register.input (codeWord w ++ rest) = view s dst (codeWord w ++ rest) (s dst) [] := by
    rw [hv]
    have he : Function.update s Register.input (codeWord w ++ rest) dst = s dst := Function.update_of_ne hi ..
    rw [← he, Function.update_eq_self]
  have hr := loop_run s dst hi hc emit w rest (s dst)
  rw [hv] at hr
  have ht := Runs.push (view s dst (codeWord w ++ rest) (s dst) []) Register.control true
  rw [write_token] at ht
  change Runs _ _ (view s dst (codeWord w ++ rest) (s dst) [true]) _ at ht
  refine ⟨cost emit w+2,?_,?_⟩
  · exact cost_bound emit w
  · apply Runs.cases_true hsrc
    rw [hu]
    exact Runs.seq ht hr

/-- Uniform streaming reader for a scalar in the outer packet. -/
def scalarReader (emit : Emit) :
    Reader (fun n : ℕ => wire [n]) (fun n => n.bits.flatMap emit) ∅ where
  program := readScalarCode Register.output emit
  scale := max (emit false).length (emit true).length + 6
  runs n rest out ct _ := by
    let s := bank (wire [n] ++ rest) out ct
    obtain ⟨c,hc,hr⟩ := readScalarCode_runs s Register.output (by decide) (by decide) emit n.bits rest
      (by simp [s,bank]) rfl
    refine ⟨c,hc.trans (Nat.mul_le_mul_left _ ?_),?_⟩
    · simp [wire, CellMacro.Generator.records]
      nlinarith [Nat.zero_le (n.bits.length^2)]
    · convert hr using 1
      funext k; cases k <;> rfl

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketReadMany
section
/-! # Bounded counted-list traversal for the native packet decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram

/-- A checked conversion of a binary length to unary loop tokens. Its clock is measured in
the number of declared members, each of which has a nonempty literal packet encoding. -/
structure CountRoutine (k : Fin 3) where
  /-- Program using the digit scratch stack and the designated list counter. -/
  program : Program Register
  /-- Absolute numerical clock multiplier. -/
  scale : ℕ
  /-- Conversion leaves every other counter and both public streams intact. -/
  runs (n : ℕ) (rest out : List Bool) (ct : Fin 3 → List Bool) (hc : ct k = []) :
    ∃ c ≤ scale*(n+1)^2, Runs program
      (Function.update (bank rest out ct) Register.digits n.bits.reverse)
      (bank rest out (Function.update ct k (List.replicate n true))) c

private theorem update_count (k : Fin 3) (s out : List Bool) (ct : Fin 3 → List Bool) (v : List Bool) :
    Function.update (bank s out ct) (Register.counter k) v = bank s out (Function.update ct k v) := by
  funext r
  cases r <;> simp [bank,Function.update]

def visitsCost {α : Type} (src : α → List Bool) (C : ℕ) (xs : List α) :=
  (xs.map (fun a => C*((src a).length+1)^2+1)).sum

theorem visitsCost_le {α : Type} (src : α → List Bool) (C : ℕ)
    (hp : ∀ a, 0 < (src a).length) (xs : List α) :
    visitsCost src C xs ≤ (4*C+1)*(xs.flatMap src).length^2 := by
  induction xs with
  | nil => simp [visitsCost]
  | cons a as ih =>
    have hl := hp a
    have hw : (src a).length+1 ≤ 2*(src a).length := by omega
    have he := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hw 2)
    have hu : 1 ≤ (src a).length^2 := Nat.one_le_pow _ _ hl
    simp only [visitsCost, List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append] at ih ⊢
    nlinarith only [ih,he,hu,Nat.zero_le (C*(src a).length*(as.flatMap src).length),
      Nat.zero_le ((src a).length*(as.flatMap src).length)]

theorem many_runs {α : Type} {src dst : α → List Bool} {K : Finset (Fin 3)} (k : Fin 3)
    (hk : k ∉ K) (p : Reader src dst K) (xs : List α) (rest out : List Bool)
    (ct : Fin 3 → List Bool) (hc : ∀ j ∈ K, ct j = []) (h0 : ct k = []) :
    ∃ c ≤ visitsCost src p.scale xs+1, Runs (.loop (.counter k) p.program p.program)
      (bank (xs.flatMap src ++ rest) out (Function.update ct k (List.replicate xs.length true)))
      (bank rest ((xs.flatMap dst).reverse ++ out) ct) c := by
  induction xs generalizing out with
  | nil =>
    have he : Function.update ct k [] = ct := by rw [← h0, Function.update_eq_self]
    simp only [List.length_nil, List.replicate_zero, he, List.flatMap_nil, List.nil_append,
      List.reverse_nil, visitsCost, List.map_nil, List.sum_nil, Nat.zero_add]
    exact ⟨1,le_rfl,Runs.loop_nil h0⟩
  | cons a as ih =>
    let ctx := Function.update ct k (List.replicate as.length true)
    obtain ⟨u,hu,run⟩ := p.runs a (as.flatMap src ++ rest) out ctx (fun j hj => by
      have he : j ≠ k := fun h => hk (h ▸ hj)
      simpa only [ctx,Function.update_of_ne he] using hc j hj)
    obtain ⟨v,hv,again⟩ := ih ((dst a).reverse ++ out)
    let start := bank (src a ++ (as.flatMap src ++ rest)) out
      (Function.update ct k (List.replicate (a::as).length true))
    have hs : start (.counter k) = true :: List.replicate as.length true := by simp [start,bank,List.replicate_succ]
    have hup : Function.update start (.counter k) (List.replicate as.length true) =
        bank (src a ++ (as.flatMap src ++ rest)) out ctx := by
      simp only [start,update_count,Function.update_idem,ctx]
    have hloop := Runs.loop_true (p := p.program) hs (hup.symm ▸ run) again
    refine ⟨v+u+1,?_,?_⟩
    · simp only [visitsCost, List.map_cons,List.sum_cons] at hv ⊢
      omega
    · simpa only [start,List.flatMap_cons,List.reverse_append,List.append_assoc] using hloop

/-- Execute the count header, fill a designated counter and visit each serialized member.
The child program sees the remaining count on its caller-owned stack. -/
def readMany {α : Type} {src dst : α → List Bool} {K : Finset (Fin 3)}
    (k : Fin 3) (counter : CountRoutine k) (p : Reader src dst K)
    (hk : k ∉ K) (hp : ∀ a, 0 < (src a).length) :
    Reader (fun xs : List α => wire [xs.length] ++ xs.flatMap src) (fun xs => xs.flatMap dst) (insert k K) where
  program := .seq (readScalarCode .digits (fun b => [b]))
    (.seq counter.program (.loop (.counter k) p.program p.program))
  scale := 8+counter.scale+(4*p.scale+1)
  runs xs rest out ct h := by
    let tail := xs.flatMap src ++ rest
    let s := bank (wire [xs.length] ++ tail) out ct
    have h0 := h k (Finset.mem_insert_self ..)
    obtain ⟨u,hu,word⟩ := readScalarCode_runs s .digits (by decide) (by decide) (fun b => [b])
      xs.length.bits tail (by simp [s,bank]) rfl
    have he : Function.update (Function.update s .input tail) .digits
        ((xs.length.bits.flatMap fun b => [b]).reverse ++ s .digits) =
        Function.update (bank tail out ct) .digits xs.length.bits.reverse := by
      funext r; cases r <;> simp [s,bank,Function.update]
    rw [he] at word
    obtain ⟨v,hv,tokens⟩ := counter.runs xs.length tail out ct h0
    obtain ⟨w,hw,body⟩ := many_runs k hk p xs rest out ct (fun j hj => h j (Finset.mem_insert_of_mem hj)) h0
    refine ⟨w+v+u,?_,?_⟩
    · have hvst := visitsCost_le src p.scale hp xs
      have hlen := length_le_flat src xs hp
      have hwl : xs.length.bits.length+1 ≤ (wire [xs.length]).length := by simp [wire,CellMacro.Generator.records]; omega
      let n := (wire [xs.length] ++ xs.flatMap src).length
      have hB : xs.length.bits.length+1 ≤ (n+1)^2 := by
        have hl : xs.length.bits.length+1 ≤ n+1 := by dsimp only [n]; rw [List.length_append]; omega
        nlinarith only [hl, Nat.zero_le n, Nat.zero_le (n^2)]
      have hN : xs.length+1 ≤ n+1 := by dsimp only [n]; rw [List.length_append]; omega
      have hT : (xs.flatMap src).length ≤ n+1 := by dsimp only [n]; rw [List.length_append]; omega
      have hV := Nat.mul_le_mul_left counter.scale (Nat.pow_le_pow_left hN 2)
      have hW := Nat.mul_le_mul_left (4*p.scale+1) (Nat.pow_le_pow_left hT 2)
      have hn : 1 ≤ (n+1)^2 := Nat.one_le_pow _ _ (by omega)
      change _ ≤ (8+counter.scale+(4*p.scale+1))*(n+1)^2
      simp only [List.length_singleton, max_self] at hu
      rw [Nat.add_mul,Nat.add_mul]
      omega
    · simpa only [s,tail,List.append_assoc] using Runs.seq word (Runs.seq tokens body)

/-- A typed prefix reader can operate under any fixed number of CQF quote layers. -/
abbrev TypedReader {α : Type} (raw : α → List ℕ) (dst : α → List Bool) (clean : Finset (Fin 3)) :=
  (emit : Emit) → Reader (fun a => wire (raw a)) (fun a => (dst a).flatMap emit) clean

/-- Relabel a typed input with pointwise-equal physical field sequences and output bits. -/
def typedOn {α β : Type} {raw : α → List ℕ} {dst : α → List Bool} {K : Finset (Fin 3)}
    (p : TypedReader raw dst K) (f : β → α) {src' : β → List ℕ} {dst' : β → List Bool}
    (hs : ∀ b, raw (f b) = src' b) (hd : ∀ b, dst (f b) = dst' b) : TypedReader src' dst' K :=
  fun emit => ((p emit).on f).castCode (fun b => congrArg wire (hs b)) (fun b => congrArg (List.flatMap emit) (hd b))

/-- Pairing two actual typed readers implements precisely the upstream first-component framing. -/
def typedPair {α β : Type} {raw : α → List ℕ} {dst : α → List Bool}
    {raw' : β → List ℕ} {dst' : β → List Bool} {K L : Finset (Fin 3)}
    (p : TypedReader raw dst K) (q : TypedReader raw' dst' L) :
    TypedReader (fun x : α × β => raw x.1 ++ raw' x.2) (prodCode dst dst') (K ∪ L) := by
  intro emit
  let pp := (p (underQuote emit)).on (Prod.fst : α × β → α)
  let qq := (q emit).on (Prod.snd : α × β → β)
  let endQuote : Reader (fun _ : α × β => []) (fun _ => emit false) K := (Reader.literal _).reserve (Finset.empty_subset K)
  have hK : K ∪ K = K := Finset.union_self K
  let b := (pp.followed endQuote).followed qq
  exact (hK ▸ b).castCode (fun x => by simp)
    (fun x => by simp [prodCode,pairBits,flatMap_quote,List.append_assoc])

/-- A length-prefixed packet list becomes a CQF tagged list with a quoted frame for every
child payload and its own final false marker. -/
def typedList {α : Type} {raw : α → List ℕ} {dst : α → List Bool} {K : Finset (Fin 3)}
    (k : Fin 3) (counter : CountRoutine k) (p : TypedReader raw dst K)
    (hk : k ∉ K) (hp : ∀ a, 0 < (wire (raw a)).length) :
    TypedReader (fieldList raw) (listCode dst) (insert k K) := by
  intro emit
  let add (b : Bool) : Reader (fun _ : α => []) (fun _ => emit b) K :=
    (Reader.literal _).reserve (Finset.empty_subset K)
  have hK : K ∪ K ∪ K = K := by simp
  let child := (add true).followed (p (underQuote emit)) |>.followed (add false)
  let core := readMany k counter (hK ▸ child) hk (fun a => by simpa using hp a)
  let done_ : Reader (fun _ : List α => []) (fun _ => emit false) (insert k K) :=
    (Reader.literal _).reserve (Finset.empty_subset _)
  let total := core.followed done_
  have hKK : insert k K ∪ insert k K = insert k K := Finset.union_self _
  apply (hKK ▸ total).castCode
  · intro xs
    have hw (as : List α) : wire (as.flatMap raw) = as.flatMap (fun a => wire (raw a)) := by
      induction as with | nil => rfl | cons a as ih => simp [ih]
    simp [fieldList,hw]
  · intro xs
    induction xs with
    | nil => simp [listCode]
    | cons a xs ih => simp [listCode,pairBits,flatMap_quote,List.append_assoc] at ih ⊢; exact ih

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketReadTags
section
/-! # Literal binary constructor-tag dispatch for the sparse packet reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram

private theorem headF (p q : Program Register) {src out : List Bool} {ct : Fin 3 → List Bool}
    {s : Store Register} {c : ℕ} (r : Runs p (bank src out ct) s c) :
    Runs (.cases .input .skip p q) (bank (false :: src) out ct) s (c+1) := by
  apply Runs.cases_false (k := Register.input) (s := bank (false::src) out ct) (xs := src) rfl
  have he : Function.update (bank (false::src) out ct) .input src = bank src out ct := by
    funext k; cases k <;> rfl
  exact he.symm ▸ r

private theorem headT (p q : Program Register) {src out : List Bool} {ct : Fin 3 → List Bool}
    {s : Store Register} {c : ℕ} (r : Runs q (bank src out ct) s c) :
    Runs (.cases .input .skip p q) (bank (true :: src) out ct) s (c+1) := by
  apply Runs.cases_true (k := Register.input) (s := bank (true::src) out ct) (xs := src) rfl
  have he : Function.update (bank (true::src) out ct) .input src = bank src out ct := by
    funext k; cases k <;> rfl
  exact he.symm ▸ r

/-- Literal trie for the marker, little-endian bits, and terminating marker of tags zero to three. -/
def tagDispatch (p : Fin 4 → Program Register) : Program Register :=
  let node (f t : Program Register) := Program.cases Register.input .skip f t
  let tt (r : Program Register) := node .skip (node .skip r)
  node .skip (node (node (node (tt (p 2)) .skip) (node (tt (p 3)) (p 1))) (p 0))

/-- Every tag consumes its entire serialized numeral and executes exactly its selected branch. -/
theorem tagDispatch_run (p : Fin 4 → Program Register) (i : Fin 4) (src out : List Bool)
    (ct : Fin 3 → List Bool) (s : Store Register) (c : ℕ) (r : Runs (p i) (bank src out ct) s c) :
    Runs (tagDispatch p) (bank (wire [i.val] ++ src) out ct) s (c+(wire [i.val]).length) := by
  fin_cases i
  · exact headT _ _ (headT _ _ r)
  · exact headT _ _ (headF _ _ (headT _ _ (headT _ _ r)))
  · exact headT _ _ (headF _ _ (headF _ _ (headF _ _ (headT _ _ (headT _ _ r)))))
  · exact headT _ _ (headF _ _ (headT _ _ (headF _ _ (headT _ _ (headT _ _ r)))))

theorem tag_cost (k : Fin 4) (n C c : ℕ) (hc : c ≤ C*(n+1)^2) :
    c+(wire [k.val]).length ≤ (C+1)*((wire [k.val]).length+n+1)^2 := by
  let t := (wire [k.val]).length
  have h₁ := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (show n+1 ≤ t+n+1 by omega) 2)
  have h₂ : t ≤ (t+n+1)^2 := by nlinarith only [Nat.zero_le ((t+n)^2),Nat.zero_le t,Nat.zero_le n]
  change c+t ≤ (C+1)*(t+n+1)^2
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Weaken a typed reader's clean-counter precondition for composition with other constructors. -/
def typedReserve {α : Type} {raw : α → List ℕ} {enc : α → List Bool} {K L : Finset (Fin 3)}
    (p : TypedReader raw enc K) (hk : K ⊆ L) : TypedReader raw enc L :=
  fun emit => (p emit).reserve hk

/-- Tagged sum of four literal packet payloads in the public constructor order. -/
def tagFields {α β γ δ : Type} (f : α → List ℕ) (g : β → List ℕ) (h : γ → List ℕ)
    (j : δ → List ℕ) : α ⊕ β ⊕ γ ⊕ δ → List ℕ :=
  Sum.elim (fun a => 0 :: f a) (Sum.elim (fun b => 1 :: g b) (Sum.elim (fun c => 2 :: h c) (fun d => 3 :: j d)))

def withPrefix {α : Type} {raw : α → List ℕ} {enc : α → List Bool} {K : Finset (Fin 3)}
    (p : TypedReader raw enc K) (bs : List Bool) (emit : Emit) :
    Reader (fun x => wire (raw x)) (fun x => (bs ++ enc x).flatMap emit) K := by
  let lit : Reader (fun _ : α => []) (fun _ => bs.flatMap emit) K :=
    (Reader.literal _).reserve (Finset.empty_subset K)
  let r := lit.followed (p emit)
  exact ((Finset.union_self K) ▸ r).castCode (fun _ => rfl) (fun _ => List.flatMap_append.symm)

/-- A fixed bit-stack switch decodes all four constructor tags and emits their exact nested
sum prefixes under the caller's quote depth. -/
def typedTagged4 {α β γ δ : Type} {K : Finset (Fin 3)}
    {fa : α → List ℕ} {fb : β → List ℕ} {fc : γ → List ℕ} {fd : δ → List ℕ}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool} {ed : δ → List Bool}
    (pa : TypedReader fa ea K) (pb : TypedReader fb eb K) (pc : TypedReader fc ec K) (pd : TypedReader fd ed K) :
    TypedReader (tagFields fa fb fc fd) (sumCode ea (sumCode eb (sumCode ec ed))) K := by
  intro emit
  let a := withPrefix pa [false] emit
  let b := withPrefix pb [true,false] emit
  let c := withPrefix pc [true,true,false] emit
  let d := withPrefix pd [true,true,true] emit
  let progs : Fin 4 → Program Register := ![a.program,b.program,c.program,d.program]
  let C := a.scale + b.scale + c.scale + d.scale
  refine ⟨tagDispatch progs,C+1,?_⟩
  intro x rest out ct hk
  have call {σ : Type} {raw : σ → List ℕ} {enc : σ → List Bool}
      (i : Fin 4) (p : Reader (fun x => wire (raw x)) enc K) (x : σ)
      (he : progs i = p.program) (hs : p.scale ≤ C) :
      ∃ u ≤ (C+1)*((wire (i.val::raw x)).length+1)^2,
        Runs (tagDispatch progs) (bank (wire (i.val::raw x) ++ rest) out ct)
          (bank rest ((enc x).reverse ++ out) ct) u := by
    obtain ⟨t,ht,hr⟩ := p.runs x rest out ct hk
    have hW : wire (i.val::raw x) = wire [i.val] ++ wire (raw x) := wire_append [i.val] _
    have hrun := tagDispatch_run progs i (wire (raw x) ++ rest) out ct _ t (he.symm ▸ hr)
    refine ⟨t+(wire [i.val]).length,?_,?_⟩
    · rw [hW,List.length_append]
      exact tag_cost i _ _ _ (ht.trans (Nat.mul_le_mul_right _ hs))
    · simpa only [hW,List.append_assoc] using hrun
  rcases x with x | (x | (x | x))
  · exact call 0 a x rfl (by dsimp only [C]; omega)
  · exact call 1 b x rfl (by dsimp only [C]; omega)
  · exact call 2 c x rfl (by dsimp only [C]; omega)
  · exact call 3 d x rfl (by dsimp only [C]; omega)

/-- Boolean table rows consume a literal zero or one numeral, and emit the actual Boolean bit. -/
def typedBoolean : TypedReader (fun b : Bool => [b.toNat]) Procedure.boolCode ∅ := by
  intro emit
  let f : Reader (fun _ : Unit => []) (fun _ => emit false) ∅ := Reader.literal _
  let t : Reader (fun _ : Unit => []) (fun _ => emit true) ∅ := Reader.literal _
  let ps : Fin 4 → Program Register := ![f.program,t.program,.skip,.skip]
  refine ⟨tagDispatch ps,f.scale+t.scale+7,?_⟩
  intro b rest out ct _
  cases b with
  | false =>
    obtain ⟨c,h,r⟩ := f.runs () rest out ct (by simp)
    have run := tagDispatch_run ps 0 rest out ct _ c r
    refine ⟨c+2,?_,?_⟩
    · change c ≤ f.scale*(0+1)^2 at h
      change c+2 ≤ (f.scale+t.scale+7)*(2+1)^2
      omega
    · simpa [Procedure.boolCode] using run
  | true =>
    obtain ⟨c,h,r⟩ := t.runs () rest out ct (by simp)
    have run := tagDispatch_run ps 1 rest out ct _ c r
    refine ⟨c+4,?_,?_⟩
    · change c ≤ t.scale*(0+1)^2 at h
      change c+4 ≤ (f.scale+t.scale+7)*(4+1)^2
      omega
    · simpa [Procedure.boolCode] using run

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketBinaryCount
section
/-! # Reading a binary list length into a private unary counter

The input digits are most significant first. Each digit doubles the current
unary count with one scratch stack, then adds its low bit. The source, output
and the two other lexical counters stay available to the enclosing reader.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram

def twice (k : Fin 3) : Program Register :=
  .seq (.push (.counter k) true) (.push (.counter k) true)

def doubleBack (k : Fin 3) : Program Register :=
  .loop .scratch (twice k) (twice k)

def digitStep (k : Fin 3) (b : Bool) : Program Register :=
  .seq (reverseMove (.counter k) .scratch)
    (.seq (doubleBack k) (if b then .push (.counter k) true else .skip))

/-- Consume the most-significant-first digit stack and build a unary count in slot `k`. -/
def countCode (k : Fin 3) : Program Register := .loop .digits (digitStep k false) (digitStep k true)

def work (base : Store Register) (k : Fin 3) (bits : List Bool) (n t : ℕ) : Store Register
  | .digits => bits
  | .scratch => List.replicate t true
  | .counter i => if i = k then List.replicate n true else base (.counter i)
  | r => base r

private theorem write_count (base : Store Register) (k : Fin 3) (bits : List Bool) (n t m : ℕ) :
    Function.update (work base k bits n t) (.counter k) (List.replicate m true) = work base k bits m t := by
  funext r
  cases r <;> simp [Function.update,work]
  rename_i i
  split <;> simp_all

private theorem write_scratch (base : Store Register) (k : Fin 3) (bits : List Bool) (n t m : ℕ) :
    Function.update (work base k bits n t) .scratch (List.replicate m true) = work base k bits n m := by
  funext r; cases r <;> simp [work, Function.update]

private theorem write_digits (base : Store Register) (k : Fin 3) (a b : List Bool) (n t : ℕ) :
    Function.update (work base k a n t) .digits b = work base k b n t := by
  funext r; cases r <;> simp [work, Function.update]

private theorem push_one (base : Store Register) (k : Fin 3) (bits : List Bool) (n t : ℕ) :
    Runs (.push (.counter k) true) (work base k bits n t) (work base k bits (n+1) t) 1 := by
  have a := Runs.push (work base k bits n t) (.counter k) true
  have h : true :: work base k bits n t (.counter k) = List.replicate (n+1) true := by
    simp [work,List.replicate_succ]
  rw [h, write_count] at a
  exact a

private theorem doubleBack_runs (base : Store Register) (k : Fin 3) (bits : List Bool) (n t : ℕ) :
    Runs (doubleBack k) (work base k bits n t) (work base k bits (n+2*t) 0) (3*t+1) := by
  induction t generalizing n with
  | zero =>
    simpa only [doubleBack,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using
      (Runs.loop_nil (k := Register.scratch) (p := twice k) (q := twice k) (s := work base k bits n 0) rfl)
  | succ t ih =>
    have h := (push_one base k bits n t).seq (push_one base k bits (n+1) t)
    have step : Runs (twice k)
        (Function.update (work base k bits n (t+1)) .scratch (List.replicate t true))
        (work base k bits (n+2) t) 2 := by rw [write_scratch]; exact h
    have loop := Runs.loop_true (p := twice k) (q := twice k)
      (show work base k bits n (t+1) .scratch = true :: List.replicate t true by simp [work,List.replicate_succ])
      step (ih (n+2))
    rw [show n+2*(t+1) = n+2+2*t by omega, show 3*(t+1)+1 = (3*t+1)+2+1 by omega]
    exact loop

private theorem digitStep_runs (base : Store Register) (k : Fin 3) (bits : List Bool) (n : ℕ) (b : Bool) :
    Runs (digitStep k b) (work base k bits n 0) (work base k bits (Nat.bit b n) 0) (5*n+3) := by
  have move := reverseMove_runs (Register.counter k) .scratch (by intro h; cases h) (work base k bits n 0)
  have src : work base k bits n 0 (.counter k) = List.replicate n true := by simp [work]
  rw [src, List.reverse_replicate, show work base k bits n 0 .scratch = [] from rfl, List.append_nil,
    show ([] : List Bool) = List.replicate 0 true from rfl, write_count, write_scratch, List.length_replicate] at move
  have back := doubleBack_runs base k bits 0 n
  rw [Nat.zero_add] at back
  cases b with
  | false =>
    have done := move.seq (back.seq (Runs.skip (work base k bits (2*n) 0)))
    rw [show 5*n+3 = (1+(3*n+1))+(2*n+1) by omega]
    exact done
  | true =>
    have done := move.seq (back.seq (push_one base k bits (2*n) 0))
    rw [show 5*n+3 = (1+(3*n+1))+(2*n+1) by omega]
    exact done

def value (n : ℕ) (bits : List Bool) : ℕ := bits.foldl (fun a b => Nat.bit b a) n

private theorem value_ge (n : ℕ) (bits : List Bool) : n ≤ value n bits := by
  induction bits generalizing n with
  | nil => exact le_rfl
  | cons b bs ih =>
    exact (show n ≤ Nat.bit b n by cases b <;> simp [Nat.bit] <;> omega).trans (ih _)

private theorem count_runs (base : Store Register) (k : Fin 3) (bits : List Bool) (n : ℕ) :
    ∃ c ≤ (5*value n bits+4)*bits.length+1,
      Runs (countCode k) (work base k bits n 0) (work base k [] (value n bits) 0) c := by
  induction bits generalizing n with
  | nil => exact ⟨1,by simp,Runs.loop_nil rfl⟩
  | cons b bs ih =>
    let v := value (Nat.bit b n) bs
    obtain ⟨c,hc,tail⟩ := ih (Nat.bit b n)
    have step := digitStep_runs base k bs n b
    rw [← write_digits base k (b::bs) bs n 0] at step
    have hn := value_ge n (b::bs)
    change n ≤ v at hn
    refine ⟨c+(5*n+3)+1,?_,?_⟩
    · change c+(5*n+3)+1 ≤ (5*v+4)*(bs.length+1)+1
      change c ≤ (5*v+4)*bs.length+1 at hc
      rw [Nat.mul_add,Nat.mul_one]
      omega
    · cases b
      · exact Runs.loop_false rfl step tail
      · exact Runs.loop_true rfl step tail

theorem value_bits (n : ℕ) : value 0 n.bits.reverse = n ∧ n.bits.length ≤ n := by
  induction n using Nat.binaryRec' with
  | zero => exact ⟨rfl,le_rfl⟩
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn]
    simp only [value,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_cons]
    constructor
    · exact congrArg (Nat.bit b) ih.1
    · cases b <;> simp [Nat.bit] at hn ⊢ <;> omega

/-- The decoder runs on the actual bank and returns exactly one unary token
per list element, within the clock expected by the nested packet reader. -/
theorem countCode_runs (k : Fin 3) (n : ℕ) (src out : List Bool) (ct : Fin 3 → List Bool) (hc : ct k = []) :
    ∃ c ≤ 20*(n+1)^2, Runs (countCode k) (Function.update (bank src out ct) .digits n.bits.reverse)
      (bank src out (Function.update ct k (List.replicate n true))) c := by
  obtain ⟨a,ha,run⟩ := count_runs (bank src out ct) k n.bits.reverse 0
  obtain ⟨hv,hl⟩ := value_bits n
  rw [hv, List.length_reverse] at ha
  rw [hv] at run
  have initial : Function.update (bank src out ct) .digits n.bits.reverse =
      work (bank src out ct) k n.bits.reverse 0 0 := by
    funext r; cases r <;> simp [work, bank, Function.update]
    rintro rfl
    exact hc
  have final : work (bank src out ct) k [] n 0 = bank src out (Function.update ct k (List.replicate n true)) := by
    funext r; cases r <;> simp [work, bank, Function.update]
  refine ⟨a,?_,initial.symm ▸ final ▸ run⟩
  exact ha.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left (5*n+4) hl) 1).trans (by nlinarith))

/-- The decoder supplies the count header for any of the three nesting levels. -/
def binaryCountRoutine (k : Fin 3) : CountRoutine k := ⟨countCode k,20,countCode_runs k⟩

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketTypedDecoder
section
/-! # Physical decoder from the team packet to the private compiler's typed input

Ports, routes, factor and record tags, tables and repeated directories are read in their
actual transport order. The three list-counter stacks are reused sequentially and never
alias a live outer list. Final reversal returns the canonical CQF tuple on one clean stack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram

abbrev natRaw (n : ℕ) : List ℕ := [n]

def natR : TypedReader natRaw Nat.bits ∅ := scalarReader

theorem wire_pos_cons (n : ℕ) (ns : List ℕ) : 0 < (wire (n::ns)).length := by simp

def portR : TypedReader port Typed.port ∅ := by
  let p := typedPair natR (typedPair natR natR)
  exact typedReserve (typedOn p Typed.portFields (src' := port) (dst' := Typed.port)
    (fun _ => rfl) (fun _ => rfl)) (by simp)

def routeR : TypedReader route Typed.route ∅ := by
  let p := typedPair natR (typedPair natR (typedPair portR portR))
  exact typedReserve (typedOn p Typed.routeFields (src' := route) (dst' := Typed.route)
    (fun _ => rfl) (fun _ => rfl)) (by simp)

abbrev inner : Finset (Fin 3) := {2}
abbrev mid : Finset (Fin 3) := {1,2}

def vectorR : TypedReader vector Typed.naturals inner := by
  let p := typedList 2 (binaryCountRoutine 2) natR (by simp) (fun n => wire_pos_cons n [])
  exact typedOn p id (fun xs => by simp [fieldList,vector]) (fun _ => rfl)

def boolVectorR : TypedReader (fun xs : List Bool => vector (xs.map Bool.toNat)) Typed.booleans inner := by
  let p := typedList 2 (binaryCountRoutine 2) typedBoolean (by simp) (fun b => wire_pos_cons _ [])
  exact typedOn p id (fun xs => by
    simp only [fieldList, vector, List.length_map, List.cons.injEq, true_and, id_eq]
    induction xs with | nil => rfl | cons b bs ih => simp [ih]) (fun _ => rfl)

def factorR : TypedReader factor Typed.factor inner := by
  let a := typedReserve (typedPair vectorR boolVectorR) (L := inner) (by simp)
  let c := typedReserve (typedPair vectorR vectorR) (L := inner) (by simp)
  let d := typedReserve (typedPair natR portR) (L := inner) (by simp)
  exact typedOn (typedTagged4 a a c d) Typed.factorFields
    (fun f => by cases f <;> simp [Typed.factorFields,tagFields,factor,natRaw])
    (fun _ => rfl)

def routesR : TypedReader (fieldList route) (listCode Typed.route) inner :=
  typedList 2 (binaryCountRoutine 2) routeR (by simp) (fun r => wire_pos_cons _ _)

def recordR : TypedReader record Typed.record inner := by
  let a := typedReserve (typedPair natR (typedPair natR portR)) (L := inner) (by simp)
  let b := typedReserve (typedPair natR (typedPair natR (typedPair portR portR))) (L := inner) (by simp)
  let c := typedReserve (typedPair natR (typedPair natR (typedPair natR natR))) (L := inner) (by simp)
  let d := typedReserve (typedPair natR (typedPair portR (typedPair natR (typedPair vectorR routesR))))
    (L := inner) (by simp)
  exact typedOn (typedTagged4 a b c d) Typed.recordFields
    (fun r => by cases r <;> simp [Typed.recordFields,tagFields,record,natRaw,List.append_assoc])
    (fun _ => rfl)

def boxR : TypedReader (fieldList factor) (listCode Typed.factor) mid :=
  typedList 1 (binaryCountRoutine 1) factorR (by decide) (fun f => by cases f <;> exact wire_pos_cons _ _)

def boxesR : TypedReader (fieldList (fieldList factor)) (listCode (listCode Typed.factor)) {0,1,2} :=
  typedList 0 (binaryCountRoutine 0) boxR (by decide) (fun fs => wire_pos_cons _ _)

def recordsR : TypedReader (fieldList record) (listCode Typed.record) mid :=
  typedList 1 (binaryCountRoutine 1) recordR (by decide) (fun r => by cases r <;> exact wire_pos_cons _ _)

def reportsR : TypedReader (fieldList vector) (listCode Typed.naturals) mid :=
  typedList 1 (binaryCountRoutine 1) vectorR (by decide) (fun ws => wire_pos_cons _ _)

def directoryFields (d : Directory) :=
  fieldList (fieldList factor) d.boxes ++ fieldList record d.records ++ fieldList vector d.reportedCounts

def directoryR : TypedReader directoryFields Typed.directory Finset.univ := by
  let p := typedPair boxesR (typedPair recordsR reportsR)
  exact typedReserve (typedOn p (fun d : Directory => (d.boxes,d.records,d.reportedCounts))
    (src' := directoryFields) (dst' := Typed.directory) (fun _ => by simp [directoryFields,List.append_assoc]) (fun _ => rfl))
    (Finset.subset_univ _)

/-- The full packet is read in its literal word order. The output is the canonical typed pair
of private-wire count and directory; all temporary counters are clear after the last field. -/
def packetReader : TypedReader (fun x : ℕ × Directory => words x.2 x.1) Typed.input Finset.univ :=
  typedReserve (typedOn (typedPair natR directoryR) id (src' := fun x : ℕ × Directory => words x.2 x.1)
    (dst' := Typed.input) (fun x => by simp [directoryFields,words,natRaw,List.append_assoc]) (fun _ => rfl))
    (Finset.subset_univ _)

def physicalReader : Reader (fun x : ℕ × Directory => bits x.2 x.1) Typed.input Finset.univ :=
  (packetReader (fun b => [b])).castCode (fun _ => rfl) (fun _ => by simp)

/-- Explicit quadratic-clock clean-stack decoder, using a single final output reversal. -/
noncomputable def decoder : Procedure (fun x : ℕ × Directory => bits x.2 x.1) Typed.input id where
  K := Register
  finiteK := inferInstance
  decideK := inferInstance
  input := .input
  output := .input
  program := .seq physicalReader.program (reverseMove .output .input)
  bound := Polynomial.C (3*physicalReader.scale+1)*(Polynomial.X+1)^2
  runs x := by
    let src := bits x.2 x.1
    let out := Typed.input x
    let ct : Fin 3 → List Bool := fun _ => []
    obtain ⟨c,hc,hr⟩ := physicalReader.runs x [] [] ct (fun _ _ => rfl)
    simp only [List.append_nil] at hr
    change Runs _ (bank src [] ct) (bank [] out.reverse ct) c at hr
    have hlen := hr.length_le .output
    change out.reverse.length ≤ 0+c at hlen
    simp only [List.length_reverse, Nat.zero_add] at hlen
    have hfinish := reverseMove_runs (Register.output) Register.input (by decide) (bank [] out.reverse ct)
    have h₀ : bank src [] ct = singletonStore Register.input src := by funext k; cases k <;> rfl
    have h₁ : Function.update (Function.update (bank [] out.reverse ct) Register.output []) Register.input
        (out.reverse.reverse ++ []) = singletonStore Register.input out := by
      rw [List.reverse_reverse,List.append_nil]
      funext k; cases k <;> rfl
    change Runs _ _ (Function.update (Function.update (bank [] out.reverse ct) Register.output []) Register.input
      (out.reverse.reverse ++ [])) (2*out.reverse.length+1) at hfinish
    rw [h₁,List.length_reverse] at hfinish
    rw [h₀] at hr
    refine ⟨2*out.length+1+c,?_,Runs.seq hr hfinish⟩
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one]
    change _ ≤ (3*physicalReader.scale+1)*(src.length+1)^2
    change c ≤ physicalReader.scale*(src.length+1)^2 at hc
    have hp := Nat.one_le_pow 2 (src.length+1) (by omega)
    rw [Nat.add_mul, Nat.one_mul,Nat.mul_assoc]
    omega

/-- The native private parser has a quadratic time polynomial in the public packet length. -/
theorem decoder_quadratic : ∃ C : ℕ, ∀ n : ℕ, decoder.bound.eval n = C*(n+1)^2 := by
  refine ⟨3*physicalReader.scale+1, fun n => ?_⟩
  change (Polynomial.C (3*physicalReader.scale+1)*(Polynomial.X+1)^2).eval n = _
  simp

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellLeafBit
section
/-! # Evaluating a parameter bit during private bytecode generation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open RationalHitting RationalHitting.StackLanguage CellSparse

abbrev BitInput (d : ℕ) := (Address.Layout d × Address.Layout d) × List ℕ

def literalWord (d : ℕ) (s : BitInput d) : BitWord :=
  ⟨(Op.literal ((Address.eval d (s.1.1,s.2)).testBit (Address.eval d (s.1.2,s.2)))).bits⟩

theorem literalWord_poly (d : ℕ) : Poly (literalWord d) := by
  have hv : Poly (fun s : BitInput d => Address.eval d (s.1.1,s.2)) :=
    (Address.feasible d).comp (show Poly (fun s : BitInput d => (s.1.1,s.2)) by fun_prop)
  have hi : Poly (fun s : BitInput d => Address.eval d (s.1.2,s.2)) :=
    (Address.feasible d).comp (show Poly (fun s : BitInput d => (s.1.2,s.2)) by fun_prop)
  apply (Poly.cond (testBit_poly.comp (hv.pair hi))
    (StackLanguage.Poly.const (BitWord.mk (Op.literal true).bits)) (StackLanguage.Poly.const (BitWord.mk (Op.literal false).bits))).of_eq
  intro s
  dsimp [literalWord]
  cases (Address.eval d (s.1.1,s.2)).testBit (Address.eval d (s.1.2,s.2)) <;> rfl

noncomputable def bitProcedure (d : ℕ) :
    Procedure (pairCode Coding.code Coding.code) BitWord.val (literalWord d) :=
  (literalWord_poly d).some

/-- Evaluate both expressions, select the requested binary digit, and emit its literal instruction. -/
noncomputable def bitLeaf (d : ℕ) : Fragment IO :=
  (pairCall (bitProcedure d)).seq fixedLeaf

/-- A polynomial in the combined binary syntax and lexical environment bounds the entire
instruction emission, regardless of the magnitude of its evaluated bit index. -/
noncomputable def bitClock (d : ℕ) : TimeBound := pairClock (bitProcedure d) + 10

/-- The selected bit is written to the output as reversed bytecode. Both expressions see
the same lexical indices and the caller's earlier output is preserved as a suffix. -/
theorem bitLeaf_run (d : ℕ) (v i : NatExpr) (env : List ℕ) (out : List Bool)
    (hv : Address.depth v ≤ d) (hi : Address.depth i ≤ d) :
    ∃ t ≤ (bitClock d).eval ((Coding.code ((Address.pack d v,Address.pack d i),env)).length+1),
      (bitLeaf d).Runs t (io (Coding.code (Address.pack d v,Address.pack d i)) (Coding.code env) out)
        (io [] (Coding.code env) ((Op.literal ((v.eval env).testBit (i.eval env))).bits.reverse ++ out)) := by
  obtain ⟨t,ht,hr⟩ := pairCall_run (bitProcedure d) (Address.pack d v,Address.pack d i) env out
  dsimp only [literalWord] at hr
  rw [Address.eval_pack v env hv, Address.eval_pack i env hi] at hr
  obtain ⟨u,hu,hs⟩ := fixedLeaf_run (Op.literal ((v.eval env).testBit (i.eval env))).bits (Coding.code env) out
  refine ⟨t+u, ?_, Fragment.runs_seq _ _ hr hs⟩
  simp only [bitClock, TimeBound.eval_add, TimeBound.eval_numeral]
  change u ≤ 4*2+2 at hu
  exact Nat.add_le_add ht hu

end CellMacro.Generator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellLoopDispatch
section
/-! # The physical sparse repeat instruction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Loop

open VPVNP.RAMTape RationalHitting.StackLanguage

def limitPorts : IO → Ports
  | .row => .inr .limit
  | .env => .inl .env
  | .out => .inl .out

private theorem limitPorts_inj : Function.Injective limitPorts := by
  intro i j h; cases i <;> cases j <;> simp_all [limitPorts]

/-- Loop payload stores one expression and just one body, irrespective of the bound. -/
def payload (expr body : List Bool) := codeWord expr ++ body

/-- Actual private repeat dispatcher, including expression evaluation, index update and
release of every retained input and work word. -/
def dispatch (evaluator child : Fragment IO) : Fragment IO := Fragment.hide <|
  (Fragment.split (.inl .row) (.inr .limit)).seq <|
  (evaluator.mount limitPorts).seq <|
  (loopBound (.inr .limit) (.inr .remaining)).seq <|
  (Fragment.each (.inr .remaining) (iteration child)).seq <|
  (Fragment.erase (.inr .index)).seq (Fragment.erase (.inl .row))

private def baseFrame (body env out : List Bool) (i n : ℕ) : Frame :=
  {row := body,env := env,out := out,index := i.bits,remaining := List.replicate n true}

/-- Dynamic time of the repeat sweep with actual child costs; empty loops still check the
end marker. -/
def sweepCost (body env : List Bool) (cost : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => 1 + (overhead body env i + cost i) + sweepCost body env cost (i+1) n

/-- Chronological concatenation over consecutive ordinal numbers. -/
def emittedRange (emit : ℕ → List Bool) (i : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => emit i ++ emittedRange emit (i+1) n

/-- Starting at zero, the native ascending loop visits exactly the pure generator's
ordinal list. -/
theorem emittedRange_zero (emit : ℕ → List Bool) (n : ℕ) :
    emittedRange emit 0 n = (List.range n).flatMap emit := by
  have h (i n : ℕ) : emittedRange emit i n = (List.range' i n).flatMap emit := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp only [emittedRange, List.range'_succ, List.flatMap_cons, ih]
  rw [List.range_eq_range']; exact h 0 n

private theorem sweep_run (child : Fragment IO) (body env out : List Bool) (emit : ℕ → List Bool)
    (cost : ℕ → ℕ) (i n : ℕ)
    (h : ∀ j, i ≤ j → j < i+n → ∀ acc, ∃ t ≤ cost j, child.Runs t
      (io body (codeWord j.bits ++ env) acc) (io [] (codeWord j.bits ++ env) ((emit j).reverse ++ acc))) :
    ∃ t ≤ sweepCost body env cost i n,
      (Fragment.each (.inr .remaining) (iteration child)).Runs t (baseFrame body env out i n).store
        (baseFrame body env ((emittedRange emit i n).reverse ++ out) (i+n) 0).store := by
  induction n generalizing i out with
  | zero =>
    exact ⟨1, le_rfl, Fragment.each_empty _ _ _ rfl⟩
  | succ n ih =>
    obtain ⟨d,hd,hc⟩ := h i le_rfl (by omega) out
    obtain ⟨u,hu,hr⟩ := iteration_run child body env out ((emit i).reverse ++ out) (List.replicate n true) i hc
    obtain ⟨v,hv,ht⟩ := ih ((emit i).reverse ++ out) (i+1) (fun j hj hj' => h j (by omega) (by omega))
    refine ⟨1+u+v, ?_, ?_⟩
    · rw [sweepCost]; omega
    · simp only [emittedRange, List.reverse_append, List.append_assoc, show i+(n+1) = i+1+n by omega]
      apply Fragment.each_cons (u := (baseFrame body env ((emit i).reverse ++ out) (i+1) n).store)
        (rest := List.replicate n true) (by simp [baseFrame,Frame.store,List.replicate_succ]) _ ht
      rw [Frame.update_store]
      exact hr

/-- Decoding and releasing the preserved body and bounds. -/
def overheadDispatch (expr body : List Bool) (n : ℕ) : ℕ :=
  2*(7*expr.length+10) + (7*n+8)*n.bits.length+3 + 2*(2*n.bits.length+1) + 2*(2*body.length+1)

/-- The actual repeat instruction emits the concatenated private bytecode for all copies.
Expression time and child time refer to checked executions of the installed fragments. -/
theorem dispatch_run (evaluator child : Fragment IO) (expr body env out : List Bool)
    (n : ℕ) (emit : ℕ → List Bool) (cost : ℕ → ℕ) {e : ℕ}
    (he : evaluator.Runs e (io expr env out) (io n.bits env out))
    (hc : ∀ j < n, ∀ acc, ∃ t ≤ cost j, child.Runs t
      (io body (codeWord j.bits ++ env) acc) (io [] (codeWord j.bits ++ env) ((emit j).reverse ++ acc))) :
    ∃ t ≤ overheadDispatch expr body n + e + sweepCost body env cost 0 n,
      (dispatch evaluator child).Runs t (io (payload expr body) env out)
        (io [] env (((List.range n).flatMap emit).reverse ++ out)) := by
  let f : Frame := {row := payload expr body,env := env,out := out}
  let f₁ : Frame := {f with row := body, limit := expr}
  let f₂ : Frame := {f₁ with limit := n.bits}
  let newOut := ((List.range n).flatMap emit).reverse ++ out
  let f₃ := baseFrame body env newOut n 0
  obtain ⟨a,ha,ra⟩ := Fragment.split_run (src := (Sum.inl IO.row : Ports)) (dst := .inr .limit)
    (by simp) f.store expr body rfl rfl
  rw [Frame.update_store,Frame.update_store] at ra
  have rb : (evaluator.mount limitPorts).Runs e f₁.store f₂.store := by
    apply evaluator.runs_mount limitPorts_inj he
    · intro j; cases j <;> rfl
    · intro j; cases j <;> rfl
    · rintro (j|j) hj <;> cases j <;> first | rfl | exact (hj .row rfl).elim
  obtain ⟨b,hb,rc⟩ := loopBound_run (src := (Sum.inr Aux.limit : Ports)) (dst := .inr .remaining)
    (by simp) f₂.store n rfl rfl
  rw [Frame.update_store,Frame.update_store] at rc
  obtain ⟨d,hd,rd⟩ := sweep_run child body env out emit cost 0 n (fun j _ hj => hc j (by omega))
  rw [emittedRange_zero, Nat.zero_add] at rd
  obtain ⟨g,hg,rg⟩ := Fragment.erase_run (.inr .index) f₃.store
  rw [Frame.update_store] at rg
  obtain ⟨k,hk,rk⟩ := Fragment.erase_run (.inl .row) (baseFrame body env newOut 0 0).store
  rw [Frame.update_store] at rk
  refine ⟨a+(e+(b+(d+(g+k)))), ?_, ?_⟩
  · change g ≤ 2*(2*n.bits.length+1) at hg
    change k ≤ 2*(2*body.length+1) at hk
    unfold overheadDispatch; omega
  · have hi : f.store = Sum.elim (io (payload expr body) env out) (fun _ => []) := by
      funext k; rcases k with k|k <;> cases k <;> rfl
    have ho : ((baseFrame body env newOut 0 0).set (.inl .row) []).store =
        Sum.elim (io [] env newOut) (fun _ => []) := by
      funext k; rcases k with k|k <;> cases k <;> rfl
    rw [hi] at ra
    rw [ho] at rk
    apply Fragment.runs_hide
    exact Fragment.runs_seq _ _ ra (Fragment.runs_seq _ _ rb (Fragment.runs_seq _ _ rc
      (Fragment.runs_seq _ _ rd (Fragment.runs_seq _ _ rg rk))))

end CellMacro.Generator.Loop

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellCQFListMapCost
section
/-! # Actual cost of the private cell compiler's environment-indexed list maps

The program builds a quoted argument from the common environment, the current index, and
the selected list entry. Its child cost is charged only on that particular argument.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B T : Type} (ea : A → List Bool) (eb : B → List Bool)

private abbrev mapEnvCode := prodCode ea (listCode eb)

private noncomputable abbrev mapIndex :=
  unaryToBits.comp (first unaryCode (mapEnvCode ea eb))

private noncomputable abbrev mapEnv := second unaryCode (mapEnvCode ea eb)

private noncomputable abbrev mapParam :=
  (first ea (listCode eb)).comp (mapEnv ea eb)

private noncomputable abbrev mapList :=
  (second ea (listCode eb)).comp (mapEnv ea eb)

private noncomputable abbrev mapGet (d : B) :=
  (listGet eb d).comp ((mapIndex ea eb).pair (mapList ea eb))

private noncomputable abbrev mapArg (d : B) :=
  (mapParam ea eb).pair (mapGet ea eb d)

private noncomputable abbrev mapIdxArg (d : B) :=
  (mapParam ea eb).pair ((mapIndex ea eb).pair (mapGet ea eb d))

private noncomputable abbrev mapInput (d : B) :=
  ((NativeAIG.Emission.listUnaryLength eb d).comp (second ea (listCode eb))).pair
    (identity (mapEnvCode ea eb))

private theorem map_arg_bounds (d : B) : ∃ K : ℕ, ∀ x : A × List B, ∀ i < x.2.length,
    (mapArg ea eb d).cost (i,x) ≤ K*((mapEnvCode ea eb x).length+1)^9 ∧
    (mapIdxArg ea eb d).cost (i,x) ≤ K*((mapEnvCode ea eb x).length+1)^9 := by
  let U := unaryToBits.bound.eval 1
  let G := (listGet eb d).bound.eval 1
  let K := 10^32 * (U + 4^9 * G + 1)
  refine ⟨K,fun x i hi => ?_⟩
  let s := (mapEnvCode ea eb x).length+1
  let r := s^9
  have hs : 0 < s := Nat.zero_lt_succ _
  have sr : s ≤ r := by simpa only [pow_one] using
    (Nat.pow_le_pow_right hs (show 1 ≤ 9 by decide))
  have s2 : s^2 ≤ r := Nat.pow_le_pow_right hs (by decide)
  have hbits : i.bits.length ≤ i := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hn := list_length_le_code eb x.2
  have henv : (mapEnvCode ea eb x).length = 2*(ea x.1).length + (listCode eb x.2).length + 1 := by
    simp only [mapEnvCode,prodCode,pairBits_length]
  have hi1 : i+1 ≤ s := by dsimp [s]; omega
  have hl : (listCode eb x.2).length+1 ≤ s := by dsimp [s]; omega
  have ha : (ea x.1).length+1 ≤ s := by dsimp [s]; omega
  have ht : (prodCode unaryCode (mapEnvCode ea eb) (i,x)).length+1 ≤ 4*s := by
    simp only [prodCode,pairBits_length,unaryCode,List.length_replicate]
    dsimp only [s] at hi1 ⊢
    omega
  have hb : (prodCode Nat.bits (listCode eb) (i,x.2)).length+1 ≤ 4*s := by
    simp only [prodCode,pairBits_length]; omega
  have hu := cost_unaryToBits i
  simp only [unaryCode,List.length_replicate] at hu
  have ui := hu.trans (Nat.mul_le_mul_left U ((Nat.pow_le_pow_left hi1 2).trans s2))
  have gi := (cost_listGet eb d (i,x.2)).trans
    (Nat.mul_le_mul_left G (Nat.pow_le_pow_left hb 9))
  rw [Nat.mul_pow] at gi
  have fi := cost_first unaryCode (mapEnvCode ea eb) (i,x)
  have ei := cost_second unaryCode (mapEnvCode ea eb) (i,x)
  have ax := cost_first ea (listCode eb) x
  have lx := cost_second ea (listCode eb) x
  have ci := cost_comp unaryToBits (first unaryCode (mapEnvCode ea eb)) (i,x)
  have ca := cost_comp (first ea (listCode eb)) (mapEnv ea eb) (i,x)
  have cl := cost_comp (second ea (listCode eb)) (mapEnv ea eb) (i,x)
  have cp := cost_pair (mapIndex ea eb) (mapList ea eb) (i,x)
  have cg := cost_comp (listGet eb d) ((mapIndex ea eb).pair (mapList ea eb)) (i,x)
  have cp' := cost_pair (mapIndex ea eb) (mapGet ea eb d) (i,x)
  have b := cost_pair (mapParam ea eb) (mapGet ea eb d) (i,x)
  have bi := cost_pair (mapParam ea eb) ((mapIndex ea eb).pair (mapGet ea eb d)) (i,x)
  change unaryToBits.cost i ≤ U*r at ui
  change (listGet eb d).cost (i,x.2) ≤ G*(4^9*r) at gi
  change (mapEnv ea eb).cost (i,x) ≤ _ at ei
  rw [Nat.mul_left_comm G (4^9) r] at gi
  change (mapIndex ea eb).cost (i,x) ≤ unaryToBits.cost i+(4*(unaryCode i).length+2)+_ at ci
  change (mapParam ea eb).cost (i,x) ≤ (first ea (listCode eb)).cost x+
    (4*(mapEnvCode ea eb x).length+2)+_ at ca
  change (mapList ea eb).cost (i,x) ≤ (second ea (listCode eb)).cost x+
    (4*(mapEnvCode ea eb x).length+2)+_ at cl
  change (mapGet ea eb d).cost (i,x) ≤ (listGet eb d).cost (i,x.2)+
    (4*(prodCode Nat.bits (listCode eb) (i,x.2)).length+2)+_ at cg
  change (first ea (listCode eb)).cost x ≤ 16*s at ax
  change (second ea (listCode eb)).cost x ≤ 64*s at lx
  change (mapArg ea eb d).cost (i,x) ≤ _ at b
  change (mapIdxArg ea eb d).cost (i,x) ≤ _ at bi
  change (mapArg ea eb d).cost (i,x) ≤ K*r ∧ (mapIdxArg ea eb d).cost (i,x) ≤ K*r
  have hr : 1 ≤ r := hs.trans_le sr
  have henv' : (mapEnvCode ea eb x).length+1 = s := rfl
  simp only [unaryCode,List.length_replicate] at ci
  simp only [K,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul] at *
  norm_num at gi ⊢
  omega

private theorem map_input_bounds (d : B) : ∃ K : ℕ, ∀ x : A × List B,
    (mapInput ea eb d).cost x ≤ K*((mapEnvCode ea eb x).length+1)^2 := by
  let U := (NativeAIG.Emission.listUnaryLength eb d).bound.eval 1
  refine ⟨10^12*(U+1),fun x => ?_⟩
  let s := (mapEnvCode ea eb x).length+1
  have hl : (listCode eb x.2).length+1 ≤ s := by simp only [s,mapEnvCode,prodCode,pairBits_length]; omega
  have su : s ≤ s^2 := by simpa only [pow_one] using
    (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (show 1 ≤ 2 by decide))
  have hu := (cost_listUnaryLength eb d x.2).trans
    (Nat.mul_le_mul_left U (Nat.pow_le_pow_left hl 2))
  have hp := cost_second ea (listCode eb) x
  have hc := cost_comp (NativeAIG.Emission.listUnaryLength eb d) (second ea (listCode eb)) x
  have hi := cost_identity (mapEnvCode ea eb) x
  have h := cost_pair ((NativeAIG.Emission.listUnaryLength eb d).comp (second ea (listCode eb)))
    (identity (mapEnvCode ea eb)) x
  change (mapInput ea eb d).cost x ≤ 10^9*(_+_+(mapEnvCode ea eb x).length+1) at h
  change (second ea (listCode eb)).cost x ≤ 64*s at hp
  change _ ≤ (NativeAIG.Emission.listUnaryLength eb d).cost x.2+(4*(listCode eb x.2).length+2)+_ at hc
  change (mapInput ea eb d).cost x ≤ 10^12*(U+1)*s^2
  have hs : 0 < s := Nat.zero_lt_succ _
  have hs' : (mapEnvCode ea eb x).length+1=s := rfl
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul]
  norm_num
  omega

/-- The tabulation wrapper charges the current argument preparation, the selected
child and the encoded table prefix. The constant depends only on the fixed
preparation code, result encoder and fallback value. -/
private theorem map_finish {D : Type} {ed : D → List Bool} {et : T → List Bool}
    {select : ℕ × (A × List B) → D} (arg : Procedure (prodCode unaryCode (mapEnvCode ea eb)) ed select)
    (d : B) (e : T) (H : ℕ)
    (hw : ∀ x : A × List B, ∀ i < x.2.length, (ed (select (i,x))).length ≤ 8*((mapEnvCode ea eb x).length+1))
    (hc : ∀ x : A × List B, ∀ i < x.2.length, arg.cost (i,x) ≤ H*((mapEnvCode ea eb x).length+1)^9) :
    ∃ K : ℕ, ∀ {f : D → T} (p : Procedure ed et f) (x : A × List B) {L C : ℕ},
    (∀ i < x.2.length, (et (f (select (i,x)))).length ≤ L) →
    (∀ i < x.2.length, p.cost (select (i,x)) ≤ C) →
    ((tabulate (f:=fun x i => f (select (i,x))) e (p.comp arg)).comp (mapInput ea eb d)).cost x ≤
      K*(x.2.length+1)*(C+((mapEnvCode ea eb x).length+1)^9+
        (tabSpan (mapEnvCode ea eb) x.2.length x L)^2+1) := by
  obtain ⟨I,hI⟩ := map_input_bounds ea eb d
  let M := 10^75*((listReverse et e).bound.eval 1+1)
  refine ⟨M*(H+35)+I+20,?_⟩
  intro f p x L C hL hC
  let s := (mapEnvCode ea eb x).length+1
  let n := x.2.length
  let span := tabSpan (mapEnvCode ea eb) n x L
  let V := C+s^9+span^2+1
  have hs : 0 < s := Nat.zero_lt_succ _
  have hsr : s ≤ s^9 := by simpa only [pow_one] using (Nat.pow_le_pow_right hs (show 1 ≤ 9 by decide))
  have hs2 : s^2 ≤ s^9 := Nat.pow_le_pow_right hs (by decide)
  have hn : n ≤ s := by
    have := list_length_le_code eb x.2
    simp only [n,s,mapEnvCode,prodCode,pairBits_length]; omega
  have hword : (prodCode unaryCode (mapEnvCode ea eb) (n,x)).length ≤ 4*s := by
    simp only [prodCode,pairBits_length,unaryCode,List.length_replicate]
    simp only [s,mapEnvCode,prodCode,pairBits_length] at hn ⊢; omega
  have hstep (i : ℕ) (hi : i < n) : (p.comp arg).cost (i,x) ≤ (H+34)*s^9+C := by
    have hp := cost_comp p arg (i,x)
    have hw' := hw x i hi
    have hc' := hc x i hi
    have hv := hC i hi
    change (ed (select (i,x))).length ≤ 8*s at hw'
    change arg.cost (i,x) ≤ H*s^9 at hc'
    rw [Nat.add_mul]
    omega
  have htab := cost_tabulate (f:=fun x i => f (select (i,x))) e (p.comp arg) n x hL hstep
  have hspan : (H+34)*s^9+C+span^2+1 ≤ (H+35)*V := by
    have hmono := Nat.mul_le_mul_left (H+34) (show s^9 ≤ V by dsimp [V]; omega)
    have hrest : C+span^2+1 ≤ V := by dsimp [V]; omega
    rw [show (H+35)*V=(H+34)*V+V by ring]
    omega
  have hb := htab.trans (Nat.mul_le_mul_left (M*(n+1)) hspan)
  let tab := tabulate (f:=fun x i => f (select (i,x))) e (p.comp arg)
  change tab.cost (n,x) ≤ M*(n+1)*((H+35)*V) at hb
  rw [show M*(n+1)*((H+35)*V)=(M*(H+35))*((n+1)*V) by ring] at hb
  have horig := cost_comp tab (mapInput ea eb d) x
  change (tab.comp (mapInput ea eb d)).cost x ≤ tab.cost (n,x)+
    (4*(prodCode unaryCode (mapEnvCode ea eb) (n,x)).length+2)+(mapInput ea eb d).cost x at horig
  have hVi : V ≤ (n+1)*V := by simpa using (Nat.mul_le_mul_right V (show 1 ≤ n+1 by omega))
  have hrV : s^9 ≤ V := by dsimp [V]; omega
  have him := (hI x).trans (Nat.mul_le_mul_left I ((hs2.trans hrV).trans hVi))
  change (tab.comp (mapInput ea eb d)).cost x ≤ (M*(H+35)+I+20)*(n+1)*V
  let Z := (n+1)*V
  rw [Nat.mul_assoc]
  change _ ≤ (M*(H+35)+I+20)*Z
  rw [Nat.add_mul (M*(H+35)+I) 20 Z, Nat.add_mul (M*(H+35)) I Z]
  change tab.cost (n,x) ≤ (M*(H+35))*Z at hb
  change (mapInput ea eb d).cost x ≤ I*Z at him
  change V ≤ Z at hVi
  omega

/-- Mapping a list with a common environment invokes the child once on each
actual list entry. A ninth power bounds indexed argument preparation, and a
quadratic term bounds manipulation of the partially constructed output table. -/
theorem cost_listMapWith (et : T → List Bool) (d : B) (e : T) :
    ∃ K : ℕ, ∀ {f : A → B → T} (p : Procedure (prodCode ea eb) et (fun y => f y.1 y.2))
      (x : A × List B) {L C : ℕ},
      (∀ b ∈ x.2, (et (f x.1 b)).length ≤ L) → (∀ b ∈ x.2, p.cost (x.1,b) ≤ C) →
      (listMapWith d e p).cost x ≤ K*(x.2.length+1)*
        (C+((prodCode ea (listCode eb) x).length+1)^9+
          (tabSpan (prodCode ea (listCode eb)) x.2.length x L)^2+1) := by
  obtain ⟨H,hH⟩ := map_arg_bounds ea eb d
  have hmem (x : A × List B) (i : ℕ) (hi : i < x.2.length) : (x.2.drop i).headD d ∈ x.2 := by
    rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem hi
  obtain ⟨K,hK⟩ := map_finish ea eb (et:=et) (mapArg ea eb d) d e H (by
    intro x i hi
    have := code_le_of_mem eb (hmem x i hi)
    change (prodCode ea eb (x.1,(x.2.drop i).headD d)).length ≤ _
    simp only [mapEnvCode,prodCode,pairBits_length]
    omega) (fun x i hi => (hH x i hi).1)
  refine ⟨K,?_⟩
  intro f p x L C hL hC
  unfold listMapWith
  rw [cost_congrFun]
  exact hK p x (fun i hi => hL _ (hmem x i hi)) (fun i hi => hC _ (hmem x i hi))

/-- The indexed list-map compiler passes the true binary position and the
corresponding encoded element to its child on each visited position. -/
theorem cost_listMapIdxWith (et : T → List Bool) (d : B) (e : T) :
    ∃ K : ℕ, ∀ {f : A → ℕ → B → T}
      (p : Procedure (prodCode ea (prodCode Nat.bits eb)) et (fun y => f y.1 y.2.1 y.2.2))
      (x : A × List B) {L C : ℕ},
      (∀ i : Fin x.2.length, (et (f x.1 i x.2[i])).length ≤ L) →
      (∀ i : Fin x.2.length, p.cost (x.1,i.val,x.2[i]) ≤ C) →
      (listMapIdxWith d e p).cost x ≤ K*(x.2.length+1)*
        (C+((prodCode ea (listCode eb) x).length+1)^9+
          (tabSpan (prodCode ea (listCode eb)) x.2.length x L)^2+1) := by
  obtain ⟨H,hH⟩ := map_arg_bounds ea eb d
  have hentry (x : A × List B) (i : ℕ) (hi : i < x.2.length) : (x.2.drop i).headD d = x.2[i] := by
    rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem hi,Option.getD_some]
  obtain ⟨K,hK⟩ := map_finish ea eb (et:=et) (mapIdxArg ea eb d) d e H (by
    intro x i hi
    have h := code_le_of_mem eb (List.getElem_mem hi)
    have hb : i.bits.length ≤ i := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
    have hn := list_length_le_code eb x.2
    change (prodCode ea (prodCode Nat.bits eb) (x.1,i,(x.2.drop i).headD d)).length ≤ _
    rw [hentry x i hi]
    simp only [mapEnvCode,prodCode,pairBits_length]
    omega) (fun x i hi => (hH x i hi).2)
  refine ⟨K,?_⟩
  intro f p x L C hL hC
  unfold listMapIdxWith
  rw [cost_congrFun]
  apply hK p x
  · intro i hi
    change (et (f x.1 i ((x.2.drop i).headD d))).length ≤ L
    rw [hentry x i hi]
    exact hL ⟨i,hi⟩
  · intro i hi
    change p.cost (x.1,i,(x.2.drop i).headD d) ≤ _
    rw [hentry x i hi]
    exact hC ⟨i,hi⟩

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  cost_listMapWith
  cost_listMapIdxWith)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellEmitListCost
section
/-! # Native costs of compact record-list emitters

The original environment and list are retained through tabulation. Each actual
element is printed once, and the installed word concatenator sees the encoded
list of those emitted fragments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B : Type} {ea : A → List Bool} {eb : B → List Bool}

private def mapWork (x : A) (rows : List B) (C L : ℕ) :=
  C+((prodCode ea (listCode eb) (x,rows)).length+1)^9+
    (tabSpan (prodCode ea (listCode eb)) rows.length (x,rows) L)^2+1

private theorem flatten_meter {xs : List (List Bool)} {N S L : ℕ}
    (hn : xs.length = N) (hL : ∀ w ∈ xs, w.length ≤ L)
    (hs : (N+1)*(L+1)+1 ≤ S) :
    listJoinWords.meter xs ≤ 16*(listJoinWords.bound.eval 1+1)*S^2 := by
  have h := listCode_length_map_bound (id : List Bool → List Bool) id xs L hL
  simp only [id_eq,List.map_id_fun,hn] at h
  have hnle : N*(L+1) ≤ (N+1)*(L+1) := Nat.mul_le_mul_right _ (Nat.le_succ N)
  rw [show 2*L+2=2*(L+1) by ring,Nat.mul_left_comm N 2] at h
  have sq := Nat.pow_le_pow_left (by omega : (listCode id xs).length+1 ≤ 3*S) 2
  rw [Nat.mul_pow] at sq
  have cost := (cost_listJoinWords xs).trans (Nat.mul_le_mul_left _ sq)
  have hflat := flatten_length_le_code xs
  have ssq : S ≤ S^2 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ S) (show 1 ≤ 2 by decide)
  simp only [meter,id_eq]
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
  rw [show listJoinWords.bound.eval 1*(3^2*S^2) = 9*(listJoinWords.bound.eval 1*S^2) by ring] at cost
  omega

private theorem map_then_join {rows : A → List B} {words : A × List B → List (List Bool)}
    (hl : Procedure ea (listCode eb) rows) (p : Procedure (prodCode ea (listCode eb)) (listCode id) words)
    (x : A) {K C L : ℕ} (hnum : (words (x,rows x)).length = (rows x).length)
    (hout : ∀ w ∈ words (x,rows x), w.length ≤ L)
    (hcall : p.cost (x,rows x) ≤ K*((rows x).length+1)*(mapWork (ea := ea) (eb := eb) x (rows x) C L)) :
    (listJoinWords.comp (p.comp ((identity ea).pair hl))).meter x ≤
      (10^14*(K+1)*(listJoinWords.bound.eval 1+1))*
      (hl.meter x+((rows x).length+1)*(mapWork (ea := ea) (eb := eb) x (rows x) C L)) := by
  let env := (x,rows x)
  let N := (rows x).length
  let raw := (prodCode ea (listCode eb) env).length
  let S := tabSpan (prodCode ea (listCode eb)) N env L
  let V := mapWork (ea := ea) (eb := eb) x (rows x) C L
  let U := hl.meter x + (N+1)*V
  let J := listJoinWords.bound.eval 1+1
  let arg := (identity ea).pair hl
  let m := p.comp arg
  have hraw : raw+1 ≤ V := by
    have h : raw+1 ≤ (raw+1)^9 := Nat.le_self_pow (by decide) _
    change raw+1 ≤ C+(raw+1)^9+S^2+1
    omega
  have hsq : S^2 ≤ V := by change _ ≤ C+(raw+1)^9+S^2+1; omega
  have hnV : V ≤ (N+1)*V := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hu : (N+1)*V ≤ U := by dsimp [U]; omega
  have harg : (ea x).length+1 ≤ raw+1 := by
    simp only [raw,env,prodCode,pairBits_length]; omega
  have hK : 0 < K+1 := Nat.succ_pos K
  have hJ : 0 < J := Nat.succ_pos _
  have hkU : U ≤ (K+1)*J*U := Nat.le_mul_of_pos_left _ (Nat.mul_pos hK hJ)
  have hC : p.cost env ≤ (K+1)*J*U := by
    apply hcall.trans
    change K*(N+1)*V ≤ _
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul _ hu
    exact (Nat.le_succ K).trans (Nat.le_mul_of_pos_right _ hJ)
  have hlen := p.output_length_le_cost env
  have hp : p.meter env ≤ 4*((K+1)*J*U) := by
    change p.cost env+raw+(listCode id (words env)).length+1 ≤ _
    change _ ≤ raw+p.cost env at hlen
    omega
  have hs : (N+1)*(L+1)+1 ≤ S := by dsimp [S,tabSpan]; omega
  have hj := flatten_meter hnum hout hs
  change listJoinWords.meter (words env) ≤ 16*J*S^2 at hj
  have hjsq : J*S^2 ≤ (K+1)*J*U := by
    calc _ ≤ J*U := Nat.mul_le_mul_left _ (hsq.trans (hnV.trans hu))
         _ ≤ (K+1)*(J*U) := Nat.le_mul_of_pos_left _ hK
         _ = _ := (Nat.mul_assoc ..).symm
  have hid := meter_identity ea x
  have hi := meter_pair (identity ea) hl x
  have hm := meter_comp p arg x
  have hf := meter_comp listJoinWords m x
  change arg.meter x ≤ _ at hi
  change m.meter x ≤ 6*(arg.meter x+p.meter env) at hm
  change (listJoinWords.comp m).meter x ≤ 6*(m.meter x+listJoinWords.meter (words env)) at hf
  change (listJoinWords.comp m).meter x ≤ (10^14*(K+1)*J)*U
  have hhl : hl.meter x ≤ U := by dsimp [U]; omega
  rw [show (10^14*(K+1)*J)*U = 10^14*((K+1)*J*U) by ring]
  rw [Nat.mul_assoc] at hj
  omega

/-- True child bounds at the actual stored entries suffice for the nonindexed
record compiler. The list argument is evaluated once before mapping. -/
theorem meter_flatMapList (ea : A → List Bool) (eb : B → List Bool) (d : B) :
    ∃ P : ℕ, ∀ {rows : A → List B} {f : A → B → List Bool}
      (hl : Procedure ea (listCode eb) rows) (hf : Procedure (prodCode ea eb) id (fun z => f z.1 z.2))
      (x : A) {L C : ℕ},
      (∀ b ∈ rows x, (f x b).length ≤ L) → (∀ b ∈ rows x, hf.cost (x,b) ≤ C) →
      (flatMapList d hl hf).meter x ≤ P*(hl.meter x+((rows x).length+1)*
        (C+((prodCode ea (listCode eb) (x,rows x)).length+1)^9+
        (tabSpan (prodCode ea (listCode eb)) (rows x).length (x,rows x) L)^2+1)) := by
  obtain ⟨K,hK⟩ := cost_listMapWith ea eb (id : List Bool → List Bool) d []
  refine ⟨10^14*(K+1)*(listJoinWords.bound.eval 1+1),?_⟩
  intro rows f hl hf x L C hL hC
  let p := listMapWith d [] hf
  have h := hK hf (x,rows x) hL hC
  unfold flatMapList
  rw [meter_congrFun]
  apply map_then_join (K := K) (C := C) (L := L) hl p x (List.length_map ..) _ h
  intro w hw
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hw
  exact hL b hb

/-- The indexed compiler visits each stored record with its original ordinal.
Only the output length and clock at these specific child arguments are charged. -/
theorem meter_flatMapIdxList (ea : A → List Bool) (eb : B → List Bool) (d : B) :
    ∃ P : ℕ, ∀ {rows : A → List B} {f : A → ℕ → B → List Bool}
      (hl : Procedure ea (listCode eb) rows)
      (hf : Procedure (prodCode ea (prodCode Nat.bits eb)) id (fun z => f z.1 z.2.1 z.2.2))
      (x : A) {L C : ℕ},
      (∀ i : Fin (rows x).length, (f x i (rows x)[i]).length ≤ L) →
      (∀ i : Fin (rows x).length, hf.cost (x,i.val,(rows x)[i]) ≤ C) →
      (flatMapIdxList d hl hf).meter x ≤ P*(hl.meter x+((rows x).length+1)*
        (C+((prodCode ea (listCode eb) (x,rows x)).length+1)^9+
        (tabSpan (prodCode ea (listCode eb)) (rows x).length (x,rows x) L)^2+1)) := by
  obtain ⟨K,hK⟩ := cost_listMapIdxWith ea eb (id : List Bool → List Bool) d []
  refine ⟨10^14*(K+1)*(listJoinWords.bound.eval 1+1),?_⟩
  intro rows f hl hf x L C hL hC
  let p := listMapIdxWith d [] hf
  have h := hK hf (x,rows x) hL hC
  apply map_then_join (K := K) (C := C) (L := L) hl p x (List.length_mapIdx ..) _ h
  intro w hw
  have e := List.mem_iff_getElem.mp hw
  obtain ⟨i,hi,rfl⟩ := e
  have ht : i < (rows x).length := by simpa using hi
  rw [List.getElem_mapIdx]
  exact hL ⟨i,ht⟩

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellBoxMapMeter
section
/-! # Metering compact reference lookup on the true input and output table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B T I : Type} {ea : A → List Bool} {eb : B → List Bool}
variable {et : T → List Bool} {f : A → B → T}

/-- Mapping compact references costs at most one degree more than the indexed
lookup. The state that stores output prefixes is charged at their true word lengths. -/
theorem measured_listMapWith (d : B) (e : T)
    (p : Procedure (prodCode ea eb) et (fun y => f y.1 y.2))
    (arg : I → A × List B) (s : I → ℕ) {K H : ℕ}
    (hsize : ∀ i, (prodCode ea (listCode eb) (arg i)).length +
      (listCode et ((arg i).2.map (f (arg i).1))).length + 1 ≤ H*(s i+1))
    (hchild : ∀ i, ∀ b ∈ (arg i).2, p.cost ((arg i).1,b) ≤ K*(s i+1)^9) :
    Measured s 10 (listMapWith d e p) arg := by
  obtain ⟨Q,hQ⟩ := cost_listMapWith (ea:=ea) (eb:=eb) et d e
  let R := 3*(H+1)+(H+1)^2
  refine ⟨Q*(H+1)*(K+H^9+R^2+1)+H,fun i => ?_⟩
  let x := arg i
  let t := s i+1
  let a := (prodCode ea (listCode eb) x).length
  let z := (listCode et (x.2.map (f x.1))).length
  let n := x.2.length
  have ht : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
  have hs : a+z+1 ≤ H*t := hsize i
  have hn : n ≤ a := by
    have := list_length_le_code eb x.2
    simp only [n,a,prodCode,pairBits_length]
    omega
  have hz (b : B) (hb : b ∈ x.2) : (et (f x.1 b)).length ≤ z :=
    code_le_of_mem et (List.mem_map_of_mem hb)
  have hcost := hQ p x hz (hchild i)
  have hn' : n+1 ≤ (H+1)*t := by rw [Nat.add_mul,Nat.one_mul]; omega
  have hz' : z+1 ≤ (H+1)*t := by rw [Nat.add_mul,Nat.one_mul]; omega
  have h₁ : a+1 ≤ H*t := by omega
  have ha := Nat.pow_le_pow_left h₁ 9
  rw [Nat.mul_pow] at ha
  have h₂ : t ≤ t^2 := by simpa only [pow_one] using Nat.pow_le_pow_right ht (show 1 ≤ 2 by decide)
  have h₃ : (H+1)*t ≤ (H+1)*t^2 := Nat.mul_le_mul_left _ h₂
  have hprod := Nat.mul_le_mul hn' hz'
  rw [show ((H+1)*t)*((H+1)*t)=(H+1)^2*t^2 by ring] at hprod
  have hspan : tabSpan (prodCode ea (listCode eb)) n x z ≤ R*t^2 := by
    change a+n+(n+1)*(z+1)+1 ≤ (3*(H+1)+(H+1)^2)*t^2
    rw [Nat.add_mul (3*(H+1)) ((H+1)^2),Nat.mul_assoc 3 (H+1)]
    have hR : H*t ≤ (H+1)*t := Nat.mul_le_mul_right t (by omega)
    omega
  have hsp := Nat.pow_le_pow_left hspan 2
  rw [Nat.mul_pow,← pow_mul] at hsp
  have h₄ : t^(2*2) ≤ t^9 := Nat.pow_le_pow_right ht (by decide)
  have hsp' := hsp.trans (Nat.mul_le_mul_left _ h₄)
  have ht' : 1 ≤ t^9 := Nat.one_le_pow _ _ ht
  have hv : K*t^9+(a+1)^9+(tabSpan (prodCode ea (listCode eb)) n x z)^2+1 ≤
      (K+H^9+R^2+1)*t^9 := by
    simp only [Nat.add_mul,Nat.one_mul]
    omega
  have hfin := hcost.trans (Nat.mul_le_mul (Nat.mul_le_mul_left Q hn') hv)
  change _ ≤ Q*((H+1)*t)*((K+H^9+R^2+1)*t^9) at hfin
  rw [show Q*((H+1)*t)*((K+H^9+R^2+1)*t^9)=Q*(H+1)*(K+H^9+R^2+1)*t^10 by ring] at hfin
  change (listMapWith d e p).cost x+a+z+1 ≤ (Q*(H+1)*(K+H^9+R^2+1)+H)*t^10
  rw [Nat.add_mul]
  have ht₁ : t ≤ t^10 := by simpa only [pow_one] using Nat.pow_le_pow_right ht (show 1 ≤ 10 by decide)
  have hw := hs.trans (Nat.mul_le_mul_left H ht₁)
  omega

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  measured_listMapWith)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0253x0
section


-- SOURCE OAI.Computability.BorderVNP.CellBranchDispatch
section
/-! # Fixed private dispatcher for a dynamically encoded equality branch

The branch record stores one binary address expression followed by a framed
true child and a raw false child. The machine runs its expression evaluator
once, discards the unchosen child, then invokes the same child interpreter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage CellSparse

/-- A natural-number equality test represented by a single nonnegative expression. -/
def difference (a b : NatExpr) : NatExpr := .add (.sub a b) (.sub b a)

/-- The canonical binary result is the empty word exactly on equality. -/
theorem difference_bits_empty (a b : NatExpr) (env : List ℕ) :
    ((difference a b).eval env).bits = [] ↔ a.eval env = b.eval env := by
  constructor
  · intro h
    have hzero := wordValue_bits ((difference a b).eval env)
    rw [h] at hzero
    change 0 = a.eval env - b.eval env + (b.eval env - a.eval env) at hzero
    omega
  · intro h
    change (a.eval env - b.eval env + (b.eval env - a.eval env)).bits = []
    rw [h, Nat.sub_self]
    rfl

/-- The equality expression adds two layers to the larger syntax depth. -/
theorem depth_difference (a b : NatExpr) :
    Address.depth (difference a b) = max (Address.depth a) (Address.depth b) + 2 := by
  simp [difference, Address.depth, max_comm]

/-- Its binary digit cost is bounded by those of the two evaluated operands. -/
theorem difference_bits_length (a b : NatExpr) (env : List ℕ) :
    ((difference a b).eval env).bits.length ≤ (a.eval env).bits.length + (b.eval env).bits.length := by
  by_cases h : a.eval env ≤ b.eval env
  · have hv : (difference a b).eval env ≤ b.eval env := by simp only [difference, NatExpr.eval]; omega
    exact (nat_bits_mono hv).trans (Nat.le_add_left ..)
  · have hv : (difference a b).eval env ≤ a.eval env := by simp only [difference, NatExpr.eval]; omega
    exact (nat_bits_mono hv).trans (Nat.le_add_right ..)

/-- Word framing of the condition, the true child, and the remaining false child. -/
def branchPayload (cond yes no : List Bool) := codeWord cond ++ (codeWord yes ++ no)

namespace Branch

abbrev Ports := IO ⊕ Unit
abbrev row : Ports := .inl .row
abbrev temp : Ports := .inr ()

/-- Call a child with the temporary stack as its row and the caller's environment and output. -/
def tempPorts : IO → Ports
  | .row => temp
  | .env => .inl .env
  | .out => .inl .out

private theorem tempPorts_injective : Function.Injective tempPorts := by
  intro a b h
  cases a <;> cases b <;> simp_all [tempPorts, temp]

/-- The visible registers plus the single private word. -/
private def work (stream env out tmp : List Bool) : Stacks Ports := Sum.elim (io stream env out) fun _ => tmp

private theorem setRow (s e o t x : List Bool) :
    Function.update (work s e o t) row x = work x e o t := by
  funext i
  rcases i with i | ⟨⟩
  · cases i <;> simp [work, row, io]
  · simp [work, row]

private theorem setTemp (s e o t x : List Bool) :
    Function.update (work s e o t) temp x = work s e o x := by
  funext i
  rcases i with i | ⟨⟩ <;> simp [work, temp]

private theorem mount_temp (f : Fragment IO) {n : ℕ} {i e o r e' o' : List Bool}
    (hf : f.Runs n (io i e o) (io r e' o')) (s : List Bool) :
    (f.mount tempPorts).Runs n (work s e o i) (work s e' o' r) := by
  apply f.runs_mount tempPorts_injective hf
  · intro k; cases k <;> rfl
  · intro k; cases k <;> rfl
  · rintro (k | ⟨⟩) hk
    · cases k with
      | row => rfl
      | env => exact (hk .env rfl).elim
      | out => exact (hk .out rfl).elim
    · exact (hk .row rfl).elim

private theorem mount_row (f : Fragment IO) {n : ℕ} {i e o r e' o' : List Bool}
    (hf : f.Runs n (io i e o) (io r e' o')) (tmp : List Bool) :
    (f.mount (Sum.inl : IO → Ports)).Runs n (work i e o tmp) (work r e' o' tmp) := by
  apply f.runs_mount Sum.inl_injective hf
  · exact fun _ => rfl
  · exact fun _ => rfl
  · rintro (k | ⟨⟩) hk
    · exact (hk k rfl).elim
    · rfl

private theorem split_work (w rest e o : List Bool) :
    ∃ t ≤ 2*(7*w.length+10), (Fragment.split row temp).Runs t
      (work (codeWord w ++ rest) e o []) (work rest e o w) := by
  obtain ⟨t, ht, hr⟩ := Fragment.split_run (src := row) (dst := temp) (by decide)
    (work (codeWord w ++ rest) e o []) w rest rfl rfl
  exact ⟨t, ht, by simpa only [setRow, setTemp] using hr⟩

/-- Run the true child on the extracted temporary word, clearing the false child first. -/
def onEqual (child : Fragment IO) : Fragment Ports :=
  (Fragment.split row temp).seq ((Fragment.clearStack row).seq (child.mount tempPorts))

/-- Skip the framed true child, then run the false child directly on the remaining public row. -/
def onDifferent (child : Fragment IO) : Fragment Ports :=
  (Fragment.clearStack temp).seq ((Fragment.split row temp).seq
    ((Fragment.clearStack temp).seq (child.mount Sum.inl)))

/-- A fixed routine running one encoded equality branch with the supplied finite
expression evaluator and recursive child routine. -/
def dispatch (evaluator child : Fragment IO) : Fragment IO :=
  ((Fragment.split row temp).seq ((evaluator.mount tempPorts).seq
    (Fragment.ifEmpty temp (onEqual child) (onDifferent child)))).hide

/-- The additional operations scan the two child words, the condition and its binary value
only a bounded number of times. Exactly one child runtime is charged. -/
def overhead (cond yes no value : List Bool) : ℕ :=
  20*(cond.length + yes.length + no.length + value.length + 3)

private theorem equal_run (child : Fragment IO) {n : ℕ} (yes no env out out' : List Bool)
    (h : child.Runs n (io yes env out) (io [] env out')) :
    ∃ t ≤ n + 2*(7*yes.length+10) + 4*no.length+2,
      (onEqual child).Runs t (work (codeWord yes ++ no) env out []) (work [] env out' []) := by
  obtain ⟨a, ha, split⟩ := split_work yes no env out
  obtain ⟨b, hb, clear⟩ := Fragment.clearStack_run row (work no env out yes)
  rw [setRow] at clear
  change b ≤ 4*no.length+2 at hb
  exact ⟨a+(b+n), by omega, Fragment.runs_seq _ _ split
    (Fragment.runs_seq _ _ clear (mount_temp child h []))⟩

private theorem different_run (child : Fragment IO) {n : ℕ} (yes no val env out out' : List Bool)
    (h : child.Runs n (io no env out) (io [] env out')) :
    ∃ t ≤ n + 4*val.length + 2*(7*yes.length+10) + 4*yes.length+4,
      (onDifferent child).Runs t (work (codeWord yes ++ no) env out val) (work [] env out' []) := by
  obtain ⟨a, ha, clear₁⟩ := Fragment.clearStack_run temp (work (codeWord yes ++ no) env out val)
  rw [setTemp] at clear₁
  change a ≤ 4*val.length+2 at ha
  obtain ⟨b, hb, split⟩ := split_work yes no env out
  obtain ⟨c, hc, clear₂⟩ := Fragment.clearStack_run temp (work no env out yes)
  rw [setTemp] at clear₂
  change c ≤ 4*yes.length+2 at hc
  exact ⟨a+(b+(c+n)), by omega, Fragment.runs_seq _ _ clear₁ (Fragment.runs_seq _ _ split
    (Fragment.runs_seq _ _ clear₂ (mount_row child h [])))⟩

/-- The dispatcher evaluates the condition once and runs precisely the selected
child. Its private word is empty at both ends of the call. -/
theorem dispatch_run (evaluator child : Fragment IO) (cond yes no value env out out' : List Bool)
    {te tc : ℕ} (he : evaluator.Runs te (io cond env out) (io value env out))
    (hc : child.Runs tc (io (if value = [] then yes else no) env out) (io [] env out')) :
    ∃ t ≤ te+tc+overhead cond yes no value, (dispatch evaluator child).Runs t
      (io (branchPayload cond yes no) env out) (io [] env out') := by
  obtain ⟨a, ha, split⟩ := split_work cond (codeWord yes ++ no) env out
  have ev := mount_temp evaluator he (codeWord yes ++ no)
  let w := work (codeWord yes ++ no) env out value
  let f := Fragment.ifEmpty temp (onEqual child) (onDifferent child)
  have finish : ∃ t ≤ tc+2*(7*yes.length+10)+4*no.length+4*value.length+4*yes.length+6,
      f.Runs t w (work [] env out' []) := by
    by_cases hv : value = []
    · subst value
      obtain ⟨t, ht, hr⟩ := equal_run child yes no env out out' (by simpa using hc)
      exact ⟨t+1, by simp; omega, Fragment.ifEmpty_empty (k := temp) (by rfl) hr⟩
    · obtain ⟨t, ht, hr⟩ := different_run child yes no value env out out' (by simpa [hv] using hc)
      exact ⟨t+2, by omega, Fragment.ifEmpty_nonempty (k := temp) hv hr⟩
  obtain ⟨b, hb, ret⟩ := finish
  refine ⟨a+(te+b), ?_, Fragment.runs_hide (Fragment.runs_seq _ _ split (Fragment.runs_seq _ _ ev ret))⟩
  unfold overhead
  omega

/-- The actual compact address encoding gives the branch semantics of
`CellSparse.Stmt.ifEq` on every lexical loop environment. -/
theorem dispatch_equalities (evaluator child : Fragment IO) (d : ℕ) (a b : NatExpr) (env : List ℕ)
    (yes no out out' : List Bool) {te tc : ℕ}
    (he : evaluator.Runs te (io (Coding.code (Address.pack d (difference a b))) (Coding.code env) out)
      (io ((difference a b).eval env).bits (Coding.code env) out))
    (hc : child.Runs tc (io (if a.eval env = b.eval env then yes else no) (Coding.code env) out)
      (io [] (Coding.code env) out')) :
    ∃ t ≤ te+tc+overhead (Coding.code (Address.pack d (difference a b))) yes no
      ((difference a b).eval env).bits, (dispatch evaluator child).Runs t
      (io (branchPayload (Coding.code (Address.pack d (difference a b))) yes no) (Coding.code env) out)
      (io [] (Coding.code env) out') := by
  apply dispatch_run _ _ _ _ _ _ _ _ _ he
  simpa only [difference_bits_empty] using hc

/-- Evaluate a bounded-depth comparison with the installed arithmetic procedure.
The sole recursive premise is the run of the selected child on its original environment. -/
theorem eval_dispatch (d : ℕ) (child : Fragment IO) (a b : NatExpr) (env : List ℕ)
    (yes no out out' : List Bool) {tc : ℕ} (hd : max (Address.depth a) (Address.depth b)+2 ≤ d)
    (hc : child.Runs tc (io (if a.eval env = b.eval env then yes else no) (Coding.code env) out)
      (io [] (Coding.code env) out')) :
    ∃ t ≤ (evalClock d).eval ((Coding.code (Address.pack d (difference a b),env)).length+1) + tc +
      overhead (Coding.code (Address.pack d (difference a b))) yes no ((difference a b).eval env).bits,
      (dispatch (eval d) child).Runs t
        (io (branchPayload (Coding.code (Address.pack d (difference a b))) yes no) (Coding.code env) out)
        (io [] (Coding.code env) out') := by
  obtain ⟨e, he, run⟩ := eval_run d (difference a b) env out (depth_difference a b ▸ hd)
  obtain ⟨t, ht, ret⟩ := dispatch_equalities (eval d) child d a b env yes no out out' run hc
  exact ⟨t, ht.trans (Nat.add_le_add_right (Nat.add_le_add_right he tc) _), ret⟩

end Branch
end CellMacro.Generator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellAddressLength
section
/-! # Length of padded binary address descriptors

Address literals occupy binary fields and de Bruijn indices occupy unary fields. The bound
therefore measures the numerical magnitude of a lexical index separately from the binary
length of an arbitrary literal. Padding depends only on the fixed arithmetic depth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- The largest lexical index stored as a unary field of an address expression. -/
def NatExpr.lexical : NatExpr → ℕ
  | .lit _ => 0
  | .index i => i
  | .add a b | .mul a b | .sub a b => max a.lexical b.lexical

/-- The largest lexical index referenced anywhere in a compact command tree. -/
def Stmt.lexical : Stmt → ℕ
  | .nil | .fixed _ => 0
  | .read a => a.lexical
  | .bit a b => max a.lexical b.lexical
  | .seq s t => max s.lexical t.lexical
  | .loop a s => max a.lexical s.lexical
  | .ifEq a b s t => max (max a.lexical b.lexical) (max s.lexical t.lexical)

/-- Sequencing arbitrarily many commands with bounded lexical indices preserves the bound. -/
theorem sequence_lexical_le (xs : List Stmt) {k : ℕ} (h : ∀ s ∈ xs, s.lexical ≤ k) :
    (sequence xs).lexical ≤ k := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons s xs ih => exact max_le (h _ List.mem_cons_self) (ih (fun t ht => h _ (.tail _ ht)))

end CellSparse

namespace CellMacro.Address

open CellSparse RationalHitting.StackLanguage


private theorem header_length (e : NatExpr) :
    (Coding.code (fields e)).length ≤ 10 + 2*e.field.size + e.lexical := by
  have hb (b : Bool) : (Coding.code b).length = 1 := rfl
  cases e <;> simp [fields, NatExpr.field, NatExpr.lexical, hb, ← Nat.size_eq_bits_len] <;> omega

private theorem bounds_children (e : NatExpr) :
    ((children e).1.field ≤ e.field ∧ (children e).1.lexical ≤ e.lexical) ∧
    ((children e).2.field ≤ e.field ∧ (children e).2.lexical ≤ e.lexical) := by
  cases e <;> simp [children, NatExpr.field, NatExpr.lexical]

private theorem pack_length_rec (d : ℕ) (e : NatExpr) (M J : ℕ) (he : e.field ≤ M) (hj : e.lexical ≤ J) :
    (Coding.code (pack d e)).length ≤ 64^(d+1)*(1+M.size+J) := by
  have hu := (header_length e).trans (show 10+2*e.field.size+e.lexical ≤ 10+2*M.size+J by
    have := Nat.size_le_size he; omega)
  induction d generalizing e with
  | zero => change (Coding.code (fields e)).length ≤ 64*(1+M.size+J); omega
  | succ d ih =>
    obtain ⟨⟨fl,jl⟩,fr,jr⟩ := bounds_children e
    have hl := ih (children e).1 (fl.trans he) (jl.trans hj) ((header_length _).trans (by
      have := Nat.size_le_size (fl.trans he); omega))
    have hr := ih (children e).2 (fr.trans he) (jr.trans hj) ((header_length _).trans (by
      have := Nat.size_le_size (fr.trans he); omega))
    change (Coding.code (fields e, pack d (children e).1, pack d (children e).2)).length ≤ _
    simp only [prod_code_length] at hu
    simp only [prod_code_length, pow_succ (64 : ℕ) (d+1)]
    have hp : 1 ≤ 64^(d+1) := Nat.one_le_pow _ _ (by decide)
    have hbase := Nat.mul_le_mul_right (1+M.size+J) hp
    rw [Nat.one_mul] at hbase
    rw [Nat.mul_right_comm (64^(d+1)) 64 (1+M.size+J)]
    omega

/-- Fixed-depth encoding size is linear in the binary literal width and numerical
lexical index. Both children, including the zero padding at leaves, are accounted for. -/
theorem pack_length (d : ℕ) (e : NatExpr) :
    (Coding.code (pack d e)).length ≤ 64^(d+1)*(1+e.field.size+e.lexical) :=
  pack_length_rec d e _ _ le_rfl le_rfl

end CellMacro.Address

namespace CellMacro.Generator

open CellSparse

/-- Testing equality does not increase the largest referenced lexical index. -/
@[simp] theorem difference_lexical (a b : NatExpr) :
    (difference a b).lexical = max a.lexical b.lexical := by simp [difference, NatExpr.lexical, max_comm]

/-- Testing equality preserves the largest numerical field. -/
@[simp] theorem difference_field (a b : NatExpr) :
    (difference a b).field = max a.field b.field := by simp [difference, NatExpr.field, max_comm]

end CellMacro.Generator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPrefixLexical
section
/-! # Lexical indices of prefix counters and Boolean tests

Only de Bruijn counter references occupy unary index fields in the native address
decoder. Literal strides, table dimensions, and absolute bank offsets contribute
zero to this measure.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Largest referenced loop counter index in a Boolean expression. -/
def Term.lexical : Term → ℕ
  | .lit _ => 0
  | .wire a => a.lexical
  | .paramBit a b => max a.lexical b.lexical
  | .not a => a.lexical
  | .and a b | .or a b => max a.lexical b.lexical

/-- The value-stack adjustments inserted by compilation reference no extra lexical counters. -/
@[simp] theorem Term.emit_lexical (a : Term) (tmp : ℕ) : (a.emit tmp).lexical = a.lexical := by
  induction a generalizing tmp <;>
    simp [emit,sequence,flip,Stmt.lexical,lexical,NatExpr.lexical, *]

@[simp] theorem Term.guard_lexical (a : Term) : a.guard.lexical = a.lexical := by simp [guard,Stmt.lexical]
@[simp] theorem Term.sign_lexical (a : Term) : a.sign.lexical = a.lexical := by simp [sign,Stmt.lexical]

@[simp] theorem Term.equal_lexical (a b : Term) : (a.equal b).lexical = max a.lexical b.lexical := by
  simp [equal,lexical]

@[simp] theorem Term.implies_lexical (a b : Term) : (a.implies b).lexical = max a.lexical b.lexical := rfl

/-- A disjunction uses precisely the counters available to its components. -/
theorem Term.any_lexical_le (as : List Term) {k : ℕ} (h : ∀ a ∈ as, a.lexical ≤ k) : (Term.any as).lexical ≤ k := by
  induction as with
  | nil => exact Nat.zero_le _
  | cons a as ih => exact max_le (h _ List.mem_cons_self) (ih (fun t ht => h _ (.tail _ ht)))

/-- Entering one additional loop raises referenced indices by at most one. -/
theorem NatExpr.weaken_lexical_le (a : NatExpr) : a.weaken.lexical ≤ a.lexical+1 := by
  induction a <;> simp only [weaken,lexical,max_le_iff] <;> omega

theorem Term.weaken_lexical_le (a : Term) : a.weaken.lexical ≤ a.lexical+1 := by
  induction a with
  | lit _ => exact Nat.zero_le _
  | wire a => exact a.weaken_lexical_le
  | paramBit a b =>
    simp only [weaken,lexical,max_le_iff]
    have := a.weaken_lexical_le; have := b.weaken_lexical_le; omega
  | not _ ih => exact ih
  | and a b iha ihb | or a b iha ihb => simp only [weaken,lexical,max_le_iff]; omega

@[simp] theorem Port.expr_lexical (p : Port) (i k : NatExpr) : (p.expr i k).lexical = max i.lexical k.lexical := by
  simp [expr,NatExpr.lexical]

/-- A word equality against a static number mentions only its bit-address counters. -/
theorem wordIs_lexical_le (as : List NatExpr) (j : ℕ) {k : ℕ} (h : ∀ a ∈ as, a.lexical ≤ k) :
    (wordIs as j).lexical ≤ k := by
  induction as generalizing j with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    simp only [wordIs,Term.equal_lexical,Term.lexical,max_zero,max_le_iff]
    exact ⟨h _ List.mem_cons_self, ih _ (fun t ht => h _ (.tail _ ht))⟩

namespace Prefix

@[simp] theorem flagTerm_lexical (base cap : ℕ) (i k : NatExpr) :
    (flagTerm base cap i k).lexical = max i.lexical k.lexical := by simp [flagTerm,Term.lexical,NatExpr.lexical]

/-- Initializing a prefix table only refers to the innermost candidate counter. -/
@[simp] theorem initGen_lexical (base cap : ℕ) : (initGen base cap).lexical = 0 := by
  simp [initGen,Stmt.lexical,NatExpr.lexical,Term.lexical]

/-- One row check embeds the caller's copy expression and predicate under a single fresh candidate loop. -/
theorem stepGen_lexical_le (base cap : ℕ) (i : NatExpr) (m : Term) :
    (stepGen base cap i m).lexical ≤ max i.lexical m.lexical + 1 := by
  simp only [stepGen,Stmt.lexical,NatExpr.lexical,Term.guard_lexical, rowTest,Term.equal_lexical,
    Term.lexical,flagTerm_lexical,zero_max,max_zero,max_le_iff]
  have := i.weaken_lexical_le
  have := m.weaken_lexical_le
  omega

/-- A complete prefix table only needs one index beyond those used by its match expression. -/
theorem generator_lexical_le (base copies cap : ℕ) (m : NatExpr → Term) :
    (generator base copies cap m).lexical ≤ (m (.index 0)).lexical+1 := by
  simpa [generator,Stmt.lexical,NatExpr.lexical] using stepGen_lexical_le base cap (.index 0) (m (.index 0))

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellBoxLexical
section
/-! # Lexical index bounds for repeated one-copy factors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

private theorem row_lexical {α : Type} (off : NatExpr) (ws : List ℕ) (p : α → Bool)
    (rs : List α) : (rowTest (tableWires off ws) p rs).lexical ≤ off.lexical := by
  apply Term.any_lexical_le
  intro t ht
  obtain ⟨z,_,hz⟩ := List.mem_filterMap.mp ht
  split at hz <;> simp_all only [Option.some.injEq, reduceCtorEq]
  subst t
  apply wordIs_lexical_le
  intro a ha
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
  simp [NatExpr.lexical]

/-- A gadget selector references only counters in its supplied offset. -/
theorem factorSelect_lexical_le (off : NatExpr) (id : ℕ) (f : Factor) :
    (factorSelect off id f).lexical ≤ off.lexical := by
  cases f with
  | gadget ws rs => exact row_lexical off ws (fun x => decide (x = id)) rs
  | _ => exact Nat.zero_le _

private theorem pass_lexical (off copy : NatExpr) (f : Factor) :
    (factorPass off copy f).lexical ≤ max off.lexical copy.lexical := by
  cases f with
  | truth w r => exact (row_lexical off w id r).trans (le_max_left ..)
  | sign w r | gadget w r => exact (row_lexical off w (fun _ => true) r).trans (le_max_left ..)
  | unary w p => simp [factorPass, Term.lexical, NatExpr.lexical]

theorem sign_lexical (off : NatExpr) (f : Factor) : (factorSign off f).lexical ≤ off.lexical := by
  cases f with
  | sign w r => exact row_lexical off w id r
  | _ => exact Nat.zero_le _

private theorem range_lexical (off : NatExpr) (limit : ℕ) (f : Factor) : (rangeTerm limit off f).lexical ≤ off.lexical := by
  cases f with
  | gadget w r => exact row_lexical off w (fun x => decide (limit ≤ x)) r
  | _ => exact Nat.zero_le _

private theorem fragment_lexical (b : BoxBlock) (start : ℕ) (body : FactorBody) {K : ℕ}
    (h : ∀ f j off i, j.lexical = 0 → off.lexical = 0 → i.lexical = 0 → (body f j off i).lexical ≤ K) :
    (b.fragment start body).lexical ≤ K := by
  refine max_le (Nat.zero_le _) (sequence_lexical_le _ ?_)
  intro s hs
  obtain ⟨fj,_,rfl⟩ := List.mem_map.mp hs
  exact h _ _ _ _ rfl rfl rfl

/-- Each sparse box introduces only the innermost copy counter. All three
arguments passed to the body have lexical index zero, irrespective of its copy stride. -/
theorem sweep_lexical_le (body : FactorBody) (bs : List BoxBlock) (start : ℕ) {K : ℕ}
    (h : ∀ f j off i, j.lexical = 0 → off.lexical = 0 → i.lexical = 0 → (body f j off i).lexical ≤ K) :
    (sweep body bs start).lexical ≤ K := by
  induction bs generalizing start with
  | nil => exact Nat.zero_le _
  | cons b bs ih => exact max_le (fragment_lexical b start body h) (ih _)

/-- The complete factor scan fits the directory interpreter's lexical-index bound. -/
theorem factorSweep_lexical_le (D : Directory) (aux : ℕ) :
    (sweep (factorBody aux) D.blocks 0).lexical ≤ 2 := by
  apply sweep_lexical_le
  intro f _ off i _ hoff hi
  let a := NatExpr.add (.lit aux) off
  have ha : a.lexical = 0 := by simp [a,NatExpr.lexical,hoff]
  have hp := pass_lexical a i (f.shift aux)
  have hs := sign_lexical a (f.shift aux)
  change max (factorPass a i (f.shift aux)).guard.lexical (factorSign a (f.shift aux)).sign.lexical ≤ 2
  simp only [Term.guard_lexical, Term.sign_lexical, max_le_iff]
  omega

/-- All range checks fit the same lexical-index bound. -/
theorem Directory.rangeGuard_lexical_le (D : Directory) : D.rangeGuard.lexical ≤ 2 := by
  apply sweep_lexical_le
  intro f j off i _ hoff _
  rw [Term.guard_lexical]
  exact (range_lexical off _ f).trans (by omega)

/-- The prefix count steps add only the candidate counter under the box-copy counter. -/
theorem Gadget.steps_lexical_le (D : Directory) (cap aux id : ℕ) :
    (sweep (stepBody cap aux id) D.blocks 0).lexical ≤ 2 := by
  apply sweep_lexical_le
  intro f j off _ hj hoff _
  let a := NatExpr.add (.lit aux) off
  have ha : a.lexical = 0 := by simp [a, NatExpr.lexical, hoff]
  have hs := factorSelect_lexical_le a id (f.shift aux)
  exact (Prefix.stepGen_lexical_le 0 cap j (factorSelect a id (f.shift aux))).trans (by omega)

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellProfileLexical
section
/-! # Lexical indices in the complete compact profile checker -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix

/-- A static term match reads lanes of the given symbolic copy only. -/
theorem selectTerm_lexical_le (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) :
    (selectTerm off p w t i).lexical ≤ i.lexical := by
  apply wordIs_lexical_le
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  simp [portExpr,NatExpr.lexical]

private theorem rangeGen_lexical_le (off copies : ℕ) (s : Port) (w terms : ℕ) :
    (rangeGen off copies s w terms).lexical ≤ 0 := by
  simp only [rangeGen,Stmt.lexical,NatExpr.lexical,zero_max,Term.guard_lexical]
  apply Term.any_lexical_le
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact selectTerm_lexical_le ..

private theorem termGen_lexical_le (base off copies : ℕ) (s : Port) (w t adv : ℕ) :
    (termGen base off copies s w t adv).lexical ≤ 1 := by
  apply max_le
  · have h := generator_lexical_le (termBase base copies t) copies copies (selectTerm off s w t)
    have h₁ := selectTerm_lexical_le off s w t (.index 0)
    change _ ≤ 0 at h₁
    omega
  · rw [Term.guard_lexical]
    split <;> simp [Term.lexical,NatExpr.lexical]

private theorem routeGen_lexical_le (base off copies : ℕ) (s : Port) (w terms : ℕ) (r : Route) :
    (routeGen base off copies s w terms r).lexical ≤ 2 := by
  simp only [routeGen,Stmt.lexical,Term.guard_lexical,Term.lexical,NatExpr.lexical,zero_max,
    laneTest,Term.implies_lexical,Term.equal_lexical,flagTerm_lexical,portExpr,Port.expr_lexical,max_le_iff]
  have h := selectTerm_lexical_le off s w r.term (.index 2)
  change _ ≤ 2 at h
  omega

/-- The deepest three-loop route reads copy index 2, candidate index 1, and lane
index 0. All other profile checks stay within this same absolute index bound. -/
theorem profileGen_lexical_le (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ) (routes : List Route) :
    (profileGen base off copies s w hist routes).lexical ≤ 2 := by
  apply max_le ((rangeGen_lexical_le ..).trans (by decide))
  apply max_le <;> apply sequence_lexical_le <;> intro a ha <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  · exact (termGen_lexical_le ..).trans (by decide)
  · exact routeGen_lexical_le ..

end CellSparse.Profile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellDirectoryLexical
section
/-! # Lexical index bound for the complete sparse cell generator

Absolute positions, widths and counts use binary literal fields. Only lexical
loop references contribute to the unary index length in the address evaluator.
No command in the complete cell generator refers to an index larger than two.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

private theorem all_lexical (l : List Term) {bound : ℕ} (h : ∀ t ∈ l, t.lexical ≤ bound) :
    (Term.all l).lexical ≤ bound := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons t ts ih => exact max_le (h t List.mem_cons_self) (ih (fun u hu => h u (.tail _ hu)))

/-- Scratch allocation and disposal contain only a binary bound and fixed opcodes. -/
theorem localFlags_lexical (len : ℕ) (s : Stmt) : (localFlags len s).lexical = s.lexical := by
  simp [localFlags, Stmt.lexical, NatExpr.lexical]

/-- Every public record uses at most three nested counter positions, indexed from zero. -/
theorem recordGuard_lexical_le (boxes : List (List Factor)) (r : Record) :
    (recordGuard boxes r).lexical ≤ 2 := by
  cases r with
  | zero c l p => simp [recordGuard, zeroRow, Stmt.lexical, Term.lexical, NatExpr.lexical]
  | equal c l p q => simp [recordGuard, equalRow, Stmt.lexical, Term.lexical, NatExpr.lexical]
  | profile c s w hist routes =>
    rw [recordGuard, profileRow, localFlags_lexical]
    exact Profile.profileGen_lexical_le ..
  | box id base c stride => simp [recordGuard, Term.lexical]

/-- The whole stream of public guards preserves the absolute index bound. -/
theorem Directory.recordGuards_lexical_le (D : Directory) : D.recordGuards.lexical ≤ 2 := by
  apply sequence_lexical_le
  intro s hs
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs
  exact recordGuard_lexical_le D.boxes r

/-- The comparison to each supplied count bit uses the innermost lexical counter. -/
theorem finishCount_lexical_le (base off cap : ℕ) (bits : List ℕ) :
    (finishCount base off cap bits).lexical ≤ 2 := by
  have hb : (digitChecks off bits (.index 0)).lexical ≤ 2 := by
    apply all_lexical
    intro t ht
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp ht
    simp [Term.lexical, NatExpr.lexical]
  simpa [finishCount, Stmt.lexical, NatExpr.lexical, Term.lexical] using hb

/-- Complete subtotal rows retain the bound, including their signed-box traversal. -/
theorem Gadget.row_lexical_le (D : Directory) (id : ℕ) (bits : List ℕ) :
    (Gadget.row D id bits).lexical ≤ 2 := by
  rw [Gadget.row, localFlags_lexical]
  simp only [Gadget.checker, Stmt.lexical, max_le_iff]
  exact ⟨by simp, Gadget.steps_lexical_le D _ _ id, finishCount_lexical_le 0 _ _ bits⟩

/-- At most two is stored in any unary lexical-reference field in a full
cell program, independently of all loop trip counts and private data. -/
theorem Directory.program_lexical_le (D : Directory) (privateWires : ℕ) :
    (D.program privateWires).lexical ≤ 2 := by
  simp only [Directory.program, Directory.checkAssignment, Directory.countGuards,
    Stmt.lexical, NatExpr.lexical, max_le_iff]
  refine ⟨⟨by decide, by decide⟩, D.recordGuards_lexical_le, factorSweep_lexical_le D 0,
    D.rangeGuard_lexical_le, sequence_lexical_le _ ?_⟩
  intro s hs
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hs
  exact Gadget.row_lexical_le D z.2 z.1

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellDirectoryLiteralLoops
section
/-! # Literal loop trip counts in the full sparse directory

Copy, lane, flag and term multiplicities are stored in the generator as binary
literals. Runtime arithmetic in reads and conditional guards does not affect
the upper bound on visits arising from loop trip counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

private theorem loopLit (n : ℕ) {s : Stmt} (h : s.LiteralLoops) :
    (Stmt.loop (.lit n) s).LiteralLoops := ⟨⟨n,rfl⟩,h⟩

private theorem seqMap {α : Type*} (l : List α) (s : α → Stmt) (h : ∀ a, (s a).LiteralLoops) :
    (sequence (l.map s)).LiteralLoops := by
  apply sequence_literalLoops
  intro t ht
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
  exact h a

/-- The flag-block machinery contributes only the two literal trip counts. -/
theorem localFlags_literalLoops (n : ℕ) {s : Stmt} (hs : s.LiteralLoops) : (localFlags n s).LiteralLoops :=
  ⟨loopLit n trivial, hs, loopLit n ⟨trivial,trivial,trivial⟩⟩

private theorem initLit (base cap : ℕ) : (Prefix.initGen base cap).LiteralLoops :=
  loopLit _ ⟨Term.guard_literalLoops _,Term.guard_literalLoops _⟩

private theorem stepLit (base cap : ℕ) (i : NatExpr) (m : Term) : (Prefix.stepGen base cap i m).LiteralLoops :=
  loopLit _ ⟨Term.guard_literalLoops _,Term.guard_literalLoops _⟩

private theorem generatorLit (base copies cap : ℕ) (m : NatExpr → Term) :
    (Prefix.generator base copies cap m).LiteralLoops :=
  ⟨initLit _ _,loopLit _ (stepLit ..)⟩

/-- All loops in a public profile checker repeat a literal number of times. -/
theorem Profile.profileGen_literalLoops (base off c : ℕ) (s : Port) (w : ℕ) (hist : List ℕ) (rs : List Route) :
    (Profile.profileGen base off c s w hist rs).LiteralLoops :=
  ⟨loopLit _ (Term.guard_literalLoops _),
    seqMap _ _ (fun _ => ⟨generatorLit .., Term.guard_literalLoops _⟩),
    seqMap _ _ (fun _ => ⟨Term.guard_literalLoops _,loopLit _ (loopLit _ (loopLit _ (Term.guard_literalLoops _)))⟩)⟩

private theorem recordLit (boxes : List (List Factor)) (r : Record) : (recordGuard boxes r).LiteralLoops := by
  cases r with
  | zero _ _ _ | equal _ _ _ _ => exact loopLit _ (loopLit _ (Term.guard_literalLoops _))
  | profile _ _ _ _ _ => exact localFlags_literalLoops _ (Profile.profileGen_literalLoops ..)
  | box _ _ _ _ => exact Term.guard_literalLoops _

/-- A box traversal adds one literal-bound loop per descriptor and sequences
the repeated one-copy factor actions without any data-dependent trip counts. -/
theorem sweep_literalLoops (body : FactorBody) (bs : List BoxBlock) (start : ℕ)
    (hb : ∀ f j off i, (body f j off i).LiteralLoops) : (sweep body bs start).LiteralLoops := by
  induction bs generalizing start with
  | nil => trivial
  | cons b bs ih => exact ⟨loopLit _ (seqMap _ _ (fun _ => hb ..)), ih _⟩

private theorem gadgetLit (D : Directory) (id : ℕ) (bits : List ℕ) :
    (Gadget.row D id bits).LiteralLoops := by
  apply localFlags_literalLoops
  exact ⟨initLit .., sweep_literalLoops _ _ _ (fun _ _ _ _ => stepLit ..),
    loopLit _ ⟨Term.guard_literalLoops _,Term.guard_literalLoops _⟩⟩

/-- Every loop in the actual sparse generator, including all box scans and
both branches of each count check, has a literal repetition count. -/
theorem Directory.program_literalLoops (D : Directory) (privateWires : ℕ) :
    (D.program privateWires).LiteralLoops :=
  ⟨loopLit _ trivial, seqMap _ _ (recordLit D.boxes),
    sweep_literalLoops _ _ _ (fun _ _ _ _ => ⟨Term.guard_literalLoops _,Term.emit_literalLoops _ _,trivial⟩),
    sweep_literalLoops _ _ _ (fun _ _ _ _ => Term.guard_literalLoops _),
    seqMap _ _ (fun z => gadgetLit D z.2 z.1)⟩

end CellSparse

end BorderVNP
end Computability
end OAI
end
end
