module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G001
public import OAI.Grouped.G017
public import OAI.Compact.P031
public import OAI.Grouped.G008
public import OAI.Grouped.G025
public import OAI.Grouped.G015
public import OAI.Compact.P025
public import OAI.Compact.P015
public import OAI.Compact.P002
public import OAI.Compact.P064
public import OAI.Grouped.G014
public import OAI.Compact.P004
public import OAI.Compact.P032
public import OAI.Grouped.G021
public import OAI.Grouped.G012
public import OAI.Fused.B0022
public import OAI.Compact.P027
public import OAI.Grouped.G028
public import OAI.Computability.StackProofs

@[expose] public section

-- CLEAN MODULE OAI.Compact.P081
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedBankPhysical
section


/-! # Physical correctness of the compiled seed bank

The public output words of the bank compiler are the names, endpoints and
widths of the actual cables entering the next combining step. Their address
bounds come directly from the rectangular capacities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open ParseBatchSort VPVNP.VerifierNetwork Shortening StaticRows CombiningStep SeedIntervals

variable {D m : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable (e : Crossing.PaidIdentity K D m) (p : Pack D P bits K)
variable {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {nSites nEdges nSeeds : ℕ} (oldSite : p.layout.Site ↪ Fin nSites)
variable (oldEdge : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)

/-- Look up the column of a bank cable in the actual sewn network. -/
noncomputable def physical (a : A) (u : TemplateEdge e) : Column → ℕ :=
  let L := (output e p bin perm positive first q).layout
  let edge : L.Edge := .inr (.inr ⟨a,u⟩)
  let sites := siteRows e p oldSite seed
  fun c => match c with
    | .row => (outputRows e p bin perm positive first q oldEdge seed edge).val
    | .source => (sites (L.src edge)).val
    | .destination => (sites (L.dst edge)).val
    | .width => L.width edge

/-- The arithmetic formulas agree with the fields of the actual branch for every cable. -/
theorem read_physical (a : A) (u : TemplateEdge e) (c : Column) :
    read e (fun s => (seed s).val) nSites nEdges a u
      (fun f => f.elim (blocks p.layout bin perm m a) (q a).val) c =
    physical e p bin perm positive first q oldSite oldEdge seed a u c := by
  have hf := bank_fields e p bin perm positive first q a u
  cases c with
  | row => exact (bankRow e p bin perm oldEdge seed a u).symm
  | source =>
    change _ = (siteRows e p oldSite seed _).val
    rw [hf.1]
    exact (siteRow_seed e p oldSite seed a _).symm
  | destination =>
    change _ = (siteRows e p oldSite seed _).val
    rw [hf.2.1]
    exact (siteRow_seed e p oldSite seed a _).symm
  | width => exact hf.2.2.symm

/-- A single Boolean frame implements all the physical bank cable rows on every
accepted histogram branch. Word fit is expressed in terms of the physical capacities
and the actual branch cable widths. -/
theorem exists_physicalFrame {σ : Type*} [Fintype σ] (w : ℕ)
    (source : Frame σ (A × Option (Fin e.count) × Fin w))
    (siteFits : siteCapacity e nSites nSeeds ≤ 2^w)
    (edgeFits : edgeCapacity e nEdges nSeeds ≤ 2^w) :
    ∃ f : Frame σ (A × TemplateEdge e × Column × Fin w),
      f.size ≤ source.size + 1 + Fintype.card A *
        (4 * (∑ u : TemplateEdge e, nodeBudget e u) * (100*(w+1)^2)) ∧
      ∀ (x : σ → Bool) (q : Counts e p bin perm),
        (∀ a i, value (fun j => source.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val) →
        (∀ a u, physical e p bin perm positive first q oldSite oldEdge seed a u .width < 2^w) →
        ∀ a u c, value (fun j => f.eval x (a,u,c,j)) =
          physical e p bin perm positive first q oldSite oldEdge seed a u c := by
  obtain ⟨f,hs,hf⟩ := exists_bankFrame e (fun s => (seed s).val) nSites nEdges w source
  refine ⟨f,hs,fun x q hx hwidth a u c => ?_⟩
  have hcolumns : read e (fun s => (seed s).val) nSites nEdges a u
        (fun i => value (fun j => source.eval x (a,i,j))) c =
      physical e p bin perm positive first q oldSite oldEdge seed a u c := by
    rw [funext (hx a)]
    exact read_physical e p bin perm positive first q oldSite oldEdge seed a u c
  have hfit : physical e p bin perm positive first q oldSite oldEdge seed a u c < 2^w := by
    cases c with
    | row => exact (outputRows e p bin perm positive first q oldEdge seed _).isLt.trans_le edgeFits
    | source | destination => exact (siteRows e p oldSite seed _).isLt.trans_le siteFits
    | width => exact hwidth a u
  exact (hf x a u c (hcolumns.trans_lt hfit)).trans hcolumns

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0328
section


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicEndpoint
section
/-!
# Batched lookup of the two old sites of each cable

In a shortening epoch the public cable row contains its width and the two
site addresses. The public site row stores its local position, tile address,
and pointer to its private table. A single sort-and-scan circuit reads both
endpoint records for all cables, using the stable row numbers as table keys.
The cost counts public record bits and is independent of cable widths and
private table lengths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- Fields of a public site record: the local-position tag, the coordinates
of its deck address, and its public table pointer. -/
abbrev SiteBit (tagBits coordinates addressBits pointerBits : ℕ) :=
  Fin tagBits ⊕ ((Fin coordinates × Fin addressBits) ⊕ Fin pointerBits)

/-- Public site payloads and cable rows in stable name order. Each cable
holds a width, source address (true), and destination address (false). -/
abbrev Inputs (FieldBit : Type*) (sites cables k w : ℕ) :=
  (Fin sites × FieldBit) ⊕ (Fin cables × (Fin w ⊕ (Bool × Fin k)))

/-- Joined endpoint records, retaining the original public arrays. -/
abbrev Outputs (FieldBit : Type*) (sites cables k w : ℕ) :=
  Inputs FieldBit sites cables k w ⊕ ((Fin cables × Bool) × FieldBit)

variable {FieldBit : Type*} {sites cables k w : ℕ}

/-- Decoded big-endian address at one end of a public cable row. -/
def address (x : Inputs FieldBit sites cables k w → Bool) (row : Fin cables) (source : Bool) : ℕ :=
  value (fun j => x (.inr (row, .inr (source,j))))

noncomputable def table [Fintype FieldBit] (row : Fin sites) (j : Fin (Fintype.card FieldBit)) :
    Expr (Inputs FieldBit sites cables k w) :=
  .input (.inl (row,(Fintype.equivFin FieldBit).symm j))

def request (q : Fin cables × Bool) (j : Fin k) : Expr (Inputs FieldBit sites cables k w) :=
  .input (.inr (q.1, .inr (q.2,j)))

/-- Join the dynamic source and target addresses of all cables against
the site array in one shared Boolean network. -/
noncomputable def join (FieldBit : Type*) [Fintype FieldBit] {sites cables k : ℕ} (w : ℕ)
    (fit : sites ≤ 2^k) :
    Frame (Inputs FieldBit sites cables k w) (Outputs FieldBit sites cables k w) :=
  ((PackedLookup.lookup (layout (Fin sites) (Fin cables × Bool)) (Fin.castLEEmb fit)
    table request).select (fun qj : (Fin cables × Bool) × FieldBit =>
      (qj.1,Fintype.equivFin FieldBit qj.2))).withInput

/-- Every public input row is still accessible after the join. -/
theorem join_input [Fintype FieldBit] (fit : sites ≤ 2^k)
    (x : Inputs FieldBit sites cables k w → Bool) (j : Inputs FieldBit sites cables k w) :
    (join FieldBit w fit).eval x (.inl j) = x j := Frame.withInput_eval_inl _ _ _

/-- Every bit of a valid source or target record agrees with the addressed
site's public data, even for repeated endpoint requests. -/
theorem join_bits [Fintype FieldBit] (fit : sites ≤ 2^k)
    (x : Inputs FieldBit sites cables k w → Bool) (row : Fin cables) (source : Bool)
    (site : Fin sites) (valid : address x row source = site.val) (j : FieldBit) :
    (join FieldBit w fit).eval x (.inr ((row,source),j)) = x (.inl (site,j)) := by
  rw [join, Frame.withInput_eval_inr, Frame.select_eval]
  have result := PackedLookup.lookup_bits (layout (Fin sites) (Fin cables × Bool))
    (Fin.castLEEmb fit) table request x (row,source) site valid (Fintype.equivFin FieldBit j)
  simpa only [table, Equiv.symm_apply_apply, StatementCircuit.Expr.eval] using result

/-- Gate bound with one physical lane per site or endpoint request up to
binary padding, and cubic overhead in address, row, and ordinal lengths. -/
theorem join_size (FieldBit : Type*) [Fintype FieldBit] {sites cables k : ℕ} (w : ℕ)
    (fit : sites ≤ 2^k) :
    (join (cables := cables) FieldBit w fit).size ≤
      300 * (sites + 2*cables + 1) *
        (Nat.clog 2 (sites + 2*cables) + k + Fintype.card FieldBit + 1)^3 := by
  let Q := Fin cables × Bool
  let b := PackedDeckScore.batchBits (Fin sites) Q
  have hb : b = Nat.clog 2 (sites+2*cables) := by
    simp [b, Q, PackedDeckScore.batchBits, Nat.mul_comm]
  have pad : 2^b ≤ 2*(sites+2*cables+1) := by
    by_cases hp : 0 < sites+2*cables
    · have := PackedHistogram.layout_size (Fin sites) Q (by simpa [Q, Nat.mul_comm] using hp)
      rw [hb]
      simp only [Q, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.mul_comm cables] at this
      omega
    · have hz : sites+2*cables = 0 := Nat.eq_zero_of_not_pos hp
      simp [hb, hz]
  have base : (join (cables := cables) FieldBit w fit).size ≤
      PackedDeckScore.queryCost b k (Fintype.card FieldBit) := by
    rw [join, Frame.withInput_size, Frame.select_size]
    simpa only [PackedLookup.lookup, PackedDeckScore.queryCost, b, PackedDeckScore.batchBits, Nat.mul_one] using
      queries_size (layout (Fin sites) Q) (fun i => PackedHistogram.fixed (Fin.castLEEmb fit i))
        (table (FieldBit := FieldBit) (cables := cables) (k := k) (w := w)) request 1 le_rfl
        (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  calc
    _ ≤ 2^b * (150*(b+k+Fintype.card FieldBit+1)^3) := base.trans (PackedDeckScore.queryCost_le ..)
    _ ≤ (2*(sites+2*cables+1)) * (150*(b+k+Fintype.card FieldBit+1)^3) := Nat.mul_le_mul_right _ pad
    _ = _ := by rw [hb]; ring

end Shortening.PublicEndpoints

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicEndpointSemantics
section
/-!
# Endpoint reads in the public rows of a sewn pack

The query index is the stable public cable number. The padded network stores the
corresponding edge at the inverse of the allocator's naming permutation. Both
endpoints of an unused row therefore read its reserved site, and its width is zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints

open Crossing Packing.Names ParseBatchSort
open scoped Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {S E k w : ℕ} (site : N.Site ↪ Fin S) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)
variable {B : Type*}

/-- Padded layout endpoint addressed by a public row and a source/destination bit. -/
noncomputable def storedSite (i : Fin E) (source : Bool) : Fin S :=
  let L := Packing.Names.layout N rows dummy
  site (if source then L.src (rowSlot i) else L.dst (rowSlot i))

/-- Cable width read at a stable public name, including padding. -/
noncomputable def storedWidth (i : Fin E) : ℕ :=
  (Packing.Names.layout N rows dummy).width (rowSlot i)

/-- The actual live addresses and widths agree with the named padded network. -/
structure Represents (x : Inputs B S E k w → Bool) : Prop where
  /-- Both dynamic address words name the corresponding endpoints. -/
  addresses : ∀ i side, address x i side = (storedSite N site rows dummy i side).val
  /-- Width is read from its independent surviving cable column. -/
  widths : ∀ i, value (fun j => x (.inr (i,.inl j))) = storedWidth N rows dummy i

theorem storedSite_occupied (e : N.Edge) (side : Bool) :
    storedSite N site rows dummy (rows e) side = site (if side then N.src e else N.dst e) := by
  cases side
  · exact congrArg site (dst_slot N rows dummy e)
  · exact congrArg site (src_slot N rows dummy e)

private theorem storedSite_unused (i : Fin E) (hi : i ∉ Set.range rows) (side : Bool) :
    storedSite N site rows dummy i side = site (dummy (rowSlot i)) := by
  cases side
  · exact congrArg site (unused_row N rows dummy i hi).2.1
  · exact congrArg site (unused_row N rows dummy i hi).1

/-- Row-wise field values suffice to present a complete padded cable table. This criterion
also applies to live circuit outputs that were produced by a previous shortening round. -/
theorem represents_of_rows {x : Inputs B S E k w → Bool}
    (occupied : ∀ e : N.Edge,
      (∀ side : Bool, address x (rows e) side = (site (if side then N.src e else N.dst e)).val) ∧
        value (fun j => x (.inr (rows e,.inl j))) = N.width e)
    (unused : ∀ i : Fin E, i ∉ Set.range rows →
      (∀ side, address x i side = (site (dummy (rowSlot i))).val) ∧
        value (fun j => x (.inr (i,.inl j))) = 0) :
    Represents N site rows dummy x := by
  constructor
  · intro i side
    by_cases hi : i ∈ Set.range rows
    · obtain ⟨e,rfl⟩ := hi
      exact ((occupied e).1 side).trans (congrArg Fin.val (storedSite_occupied N site rows dummy e side)).symm
    · exact ((unused i hi).1 side).trans (congrArg Fin.val (storedSite_unused N site rows dummy i hi side)).symm
  · intro i
    by_cases hi : i ∈ Set.range rows
    · obtain ⟨e,rfl⟩ := hi
      exact (occupied e).2.trans (width_slot N rows dummy e).symm
    · exact (unused i hi).2.trans (unused_row N rows dummy i hi).2.2.symm

/-- Canonical serialization of site data, stable endpoint IDs, and cable widths. -/
noncomputable def layoutInput (k w : ℕ) (data : Fin S → B → Bool) : Inputs B S E k w → Bool
  | .inl (s,b) => data s b
  | .inr (i,.inl j) => (storedWidth N rows dummy i).testBit (w-1-j.val)
  | .inr (i,.inr (side,j)) => (storedSite N site rows dummy i side).val.testBit (k-1-j.val)

/-- It suffices to bound the widths of occupied rows when serializing the padded network. -/
theorem represents_layoutInput (data : Fin S → B → Bool) (fit : S ≤ 2^k)
    (hwidth : ∀ e, N.width e < 2^w) :
    Represents N site rows dummy (layoutInput N site rows dummy k w data) := by
  constructor
  · intro i side
    exact (ParseRecords.bigValue_testBit k _).trans (Nat.mod_eq_of_lt ((storedSite N site rows dummy i side).isLt.trans_le fit))
  · intro i
    refine (ParseRecords.bigValue_testBit w _).trans (Nat.mod_eq_of_lt ?_)
    by_cases hi : i ∈ Set.range rows
    · obtain ⟨e,rfl⟩ := hi
      change (Packing.Names.layout N rows dummy).width (slot N rows e) < 2^w
      rw [width_slot]
      exact hwidth e
    · rw [storedWidth, (unused_row N rows dummy i hi).2.2]
      exact Nat.two_pow_pos _

variable [Fintype B]

/-- Both joined endpoint payloads and the forwarded width of one public cable. -/
def JoinedRow (fit : S ≤ 2^k) (x : Inputs B S E k w → Bool) (i : Fin E)
    (src dst : Fin S) (width : ℕ) : Prop :=
  let y := (join B w fit).eval x
  (∀ b, y (.inr ((i,true),b)) = x (.inl (src,b))) ∧
    (∀ b, y (.inr ((i,false),b)) = x (.inl (dst,b))) ∧
    value (fun j => y (.inl (.inr (i,.inl j)))) = width

variable {x : Inputs B S E k w → Bool}

/-- Bitwise reads in any legal public row, at its two actual padded endpoints. -/
theorem join_row (fit : S ≤ 2^k) (h : Represents N site rows dummy x) (i : Fin E) :
    JoinedRow fit x i (storedSite N site rows dummy i true) (storedSite N site rows dummy i false)
      (storedWidth N rows dummy i) := by
  refine ⟨fun b => join_bits fit x i true _ (h.addresses i true) b,
    fun b => join_bits fit x i false _ (h.addresses i false) b, ?_⟩
  simpa only [join_input] using h.widths i

/-- At the assigned public number both endpoints and the width are those of the original edge. -/
theorem join_occupied (fit : S ≤ 2^k) (h : Represents N site rows dummy x) (e : N.Edge) :
    JoinedRow fit x (rows e) (site (N.src e)) (site (N.dst e)) (N.width e) := by
  have result := join_row N site rows dummy fit h (rows e)
  rw [storedSite_occupied, storedSite_occupied] at result
  exact (width_slot N rows dummy e) ▸ result

/-- Substitute identified source, destination and width columns into the joined row. -/
theorem join_occupied_fields (fit : S ≤ 2^k) (h : Represents N site rows dummy x) (e : N.Edge)
    {src dst : N.Site} {width : ℕ} (hs : N.src e = src) (hd : N.dst e = dst) (hw : N.width e = width) :
    JoinedRow fit x (rows e) (site src) (site dst) width := by
  subst src dst width
  exact join_occupied N site rows dummy fit h e

/-- An unoccupied row reads its own reserved site at both ends and forwards width zero. -/
theorem join_unused (fit : S ≤ 2^k) (h : Represents N site rows dummy x) (i : Fin E)
    (hi : i ∉ Set.range rows) :
    JoinedRow fit x i (site (dummy (rowSlot i))) (site (dummy (rowSlot i))) 0 := by
  have result := join_row N site rows dummy fit h i
  rw [storedSite_unused N site rows dummy i hi, storedSite_unused N site rows dummy i hi] at result
  exact (unused_row N rows dummy i hi).2.2 ▸ result

end Shortening.PublicEndpoints

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep PublicEndpoints
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {nSites nEdges nSeeds k w : ℕ} {B : Type*} [Fintype B]
variable (oldSite : p.layout.Site ↪ Fin nSites) (oldEdge : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)

variable (fit : siteCapacity e nSites nSeeds ≤ 2^k)
variable {x : Inputs B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) k w → Bool}
variable (h : Represents (output e p bin perm positive first q).layout
  (siteRows e p oldSite seed) (edgeRows e p bin perm oldEdge seed) dummy x)

include h

/-- A retained interval joins to the sites of its old cable and forwards the interval's own width. -/
theorem join_retained
    (c : {c : (layout p.layout bin perm m).Edge // c ∉ (partition p.layout bin perm m).selected}) :
    JoinedRow fit x (edgeRows e p bin perm oldEdge seed (.inr (.inl c)))
      (siteRows e p oldSite seed (.inl (p.layout.src c.val.1))) (siteRows e p oldSite seed (.inl (p.layout.dst c.val.1)))
      ((layout p.layout bin perm m).width c.val) :=
  join_occupied (output e p bin perm positive first q).layout _ _ dummy fit h (.inr (.inl c))

/-- A bank cable joins to its template sites within its own seed's site rectangle. -/
theorem join_bank (a : A) (u : TemplateEdge e) :
    JoinedRow fit x (edgeRows e p bin perm oldEdge seed (.inr (.inr ⟨a,u⟩)))
      (siteRows e p oldSite seed (.inr ⟨a,templateSrc e u⟩)) (siteRows e p oldSite seed (.inr ⟨a,templateDst e u⟩))
      (templateWidth e (blocks p.layout bin perm m a) (q a).val u) := by
  have field := bank_fields e p bin perm positive first q a u
  exact join_occupied_fields (output e p bin perm positive first q).layout _ _ dummy fit h (.inr (.inr ⟨a,u⟩))
    field.1 field.2.1 field.2.2

/-- A selected interval hook joins its old endpoint to the seed terminal with the correct direction
and crossing sign, while the forwarded width agrees with the descriptor's span. -/
theorem join_hook (binName : A → ℕ) (a : A) (d : Fin D)
    (c : {c : p.layout.Edge // bin c = some (perm d a)}) (source : Bool) :
    JoinedRow fit x (edgeRows e p bin perm oldEdge seed (seedHook e p bin perm a d c source))
      (siteRows e p oldSite seed (.inl (if source then p.layout.src c.val else p.layout.dst c.val)))
      (siteRows e p oldSite seed (.inr ⟨a,.inr (.inl (d, if source then positive c.val else !(positive c.val)))⟩))
      ((descriptor p.layout bin perm m binName c (some (d,true))).span) := by
  have field := hook_fields e p bin perm positive first q binName a d c source
  exact join_occupied_fields (output e p bin perm positive first q).layout _ _ dummy fit h (seedHook e p bin perm a d c source)
    field.1 field.2.1 field.2.2

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicEndpointDense
section
/-!
# Reading the sparse endpoint table in the densely numbered physical layout

Each physical cable queries the stable number of its original edge. Its dense
rank governs allocator order while the lookup table keeps the sparse public rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints

open Crossing Packing.Names ParseBatchSort

variable {D S E k w : ℕ} {P B : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (site : N.Site ↪ Fin S) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)

/-- Public sparse ID of each cable in the dense physical presentation. -/
noncomputable def densePublicRows : (denseLayout N rows).Edge ↪ Fin E :=
  (denseSlot N rows).symm.toEmbedding.trans rows

/-- Going through the dense layout preserves the original sparse query number. -/
theorem densePublicRows_slot (e : N.Edge) : densePublicRows N rows (denseSlot N rows e) = rows e :=
  congrArg rows ((denseSlot N rows).symm_apply_apply e)

/-- The occupied sparse public rows are exactly the same set after the dense relabeling. -/
theorem densePublicRows_range : Set.range (densePublicRows N rows) = Set.range rows := by
  ext i
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨(denseSlot N rows).symm v,rfl⟩
  · rintro ⟨v,rfl⟩
    exact ⟨denseSlot N rows v,densePublicRows_slot N rows v⟩

/-- The same physical input bits represent the dense layout with sparse queries, including
the inactive loops reserved at the same sites. This is the presentation used with
`Packing.Names.localRecords_denseLayout`. -/
theorem represents_denseLayout {x : Inputs B S E k w → Bool} (h : Represents N site rows dummy x) :
    Represents (denseLayout N rows) site (densePublicRows N rows) dummy x := by
  apply represents_of_rows
  · intro v
    obtain ⟨e,rfl⟩ := (denseSlot N rows).surjective v
    rw [densePublicRows_slot]
    have src : (denseLayout N rows).src (denseSlot N rows e) = N.src e := src_slot N _ _ e
    have dst : (denseLayout N rows).dst (denseSlot N rows e) = N.dst e := dst_slot N _ _ e
    have width : (denseLayout N rows).width (denseSlot N rows e) = N.width e := width_slot N _ _ e
    rw [src,dst,width]
    constructor
    · intro side
      cases side
      · exact (h.addresses (rows e) false).trans (congrArg (fun s => (site s).val) (dst_slot N rows dummy e))
      · exact (h.addresses (rows e) true).trans (congrArg (fun s => (site s).val) (src_slot N rows dummy e))
    · exact (h.widths (rows e)).trans (width_slot N rows dummy e)
  · intro i hi
    rw [densePublicRows_range] at hi
    have hole := unused_row N rows dummy i hi
    constructor
    · intro side
      cases side
      · exact (h.addresses i false).trans (congrArg (fun s => (site s).val) hole.2.1)
      · exact (h.addresses i true).trans (congrArg (fun s => (site s).val) hole.1)
    · exact (h.widths i).trans hole.2.2

end Shortening.PublicEndpoints

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicSegmentJoin
section
/-!
# Sparse reconstruction of charged cable rows from stable site pointers

All cable endpoints are joined to the site table in one sort-and-scan. Each
row then reads a geometric type and its enabled bit. The output forwards the
original site and width fields and both joined endpoints, so the downstream
pack-motion and histogram circuits share the same public join.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Crossing Cover Epoch Catalog PackMotions PreparedBins
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BigOperators

/-- Stable public cable charge flags together with the original site/cable arrays. -/
abbrev Raw (Data : Type*) (V E k w : ℕ) := Fin E ⊕ PublicEndpoints.Inputs Data V E k w

/-- Joined site fields and the original stable charge flags. -/
abbrev Expanded (Data : Type*) (V E k w : ℕ) := Fin E ⊕ PublicEndpoints.Outputs Data V E k w

/-- Output wires for all actual or reserved rows, with the complete expanded input. -/
abbrev Classified (Data T : Type*) (V E k w : ℕ) :=
  Expanded Data V E k w ⊕ Fin E × (Unit ⊕ T)

variable {Data X T : Type*} [Fintype Data] [Fintype X] [Fintype T] {V E k w : ℕ}

/-- One shared endpoint lookup, with the charge flags forwarded to every local row. -/
noncomputable def expand (Data : Type*) [Fintype Data] {V E k : ℕ} (w : ℕ) (fit : V ≤ 2^k) :
    Frame (Raw Data V E k w) (Expanded Data V E k w) :=
  parallelFrame (Frame.initial Sum.inl) ((PublicEndpoints.join Data w fit).subst (Frame.initial Sum.inr))

/-- Projection from the batched public join to the ordered pair of endpoint records.
Other site fields, including private table pointers, remain in the expanded output. -/
def pairAt (field : X → Data) (i : Fin E) (z : Bool × X) : Expanded Data V E k w :=
  .inr (.inr ((i,z.1),field z.2))

/-- An endpoint-derived type and activity bit at every padded cable row. -/
theorem batch_frames (field : X → Data) (f : Frame (Bool × X) T) (fit : V ≤ 2^k) :
    ∃ g : Frame (Raw Data V E k w) (Classified Data T V E k w),
      g.size ≤ 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+Fintype.card Data+1)^3 +
        (1+E*(f.size+2*Fintype.card T+3)) ∧
      ∀ x, let y := (expand Data w fit).eval x
        (∀ j, g.eval x (.inl j) = y j) ∧ ∀ i j, g.eval x (.inr (i,j)) =
          (markRow f).eval (Sum.elim (fun _ => x (.inl i)) (y ∘ pairAt field i)) j := by
  let grab (i : Fin E) : Unit ⊕ Bool × X → Expanded Data V E k w :=
    Sum.elim (fun _ => .inl i) (pairAt field i)
  let row (i : Fin E) := (markRow f).subst (Frame.initial (grab i))
  obtain ⟨bank,hb,he⟩ := exists_parallelFrames row
  let all := (bank.select fun ij : Fin E × (Unit ⊕ T) => ⟨ij.1,ij.2⟩).withInput
  refine ⟨all.subst (expand Data w fit),?_,?_⟩
  · have hbank : bank.size ≤ 1 + E*(markRow f).size := by simpa [row] using hb
    have hjoin := PublicEndpoints.join_size (cables := E) Data w fit
    simp only [all, Frame.subst_size,Frame.withInput_size,Frame.select_size,expand,parallelFrame_size,
      Frame.initial_size,zero_add]
    exact Nat.add_le_add hjoin (hbank.trans (Nat.add_le_add_left (Nat.mul_le_mul_left E (markRow_size f)) 1))
  · intro x y
    refine ⟨fun j => ?_,fun i j => ?_⟩
    · simp [all,y,Frame.subst_eval,Frame.withInput_eval_inl]
    · have hr : (Frame.initial (grab i)).eval y = Sum.elim (fun _ => x (.inl i)) (y ∘ pairAt field i) := by
        funext z
        cases z <;> simp [grab,y,expand]
      simp only [Frame.subst_eval,all,Frame.withInput_eval_inr,Frame.select_eval,he,row,hr,y]

/-- Site-field and width values of the shared expansion. -/
theorem expand_join (fit : V ≤ 2^k) (x : Raw Data V E k w → Bool)
    (j : PublicEndpoints.Outputs Data V E k w) :
    (expand Data w fit).eval x (.inr j) = (PublicEndpoints.join Data w fit).eval (x ∘ Sum.inr) j := by
  have hx : (Frame.initial (Sum.inr : PublicEndpoints.Inputs Data V E k w → Raw Data V E k w)).eval x =
      x ∘ Sum.inr := funext fun _ => by simp
  simp [expand,Frame.subst_eval,hx]

variable {D d : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (site : N.Site ↪ Fin V) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)
variable (pos : N.Site → SurfaceHost (Cube D) (d+1)) (valid : ∀ v, relative d (pos v) ∈ S)
variable (field : FieldBit (↥S) (Cube D) (d+1) → Data)
variable (x : Raw Data V E k w → Bool) (fit : V ≤ 2^k)
variable (names : PublicEndpoints.Represents N site rows dummy (x ∘ Sum.inr))
variable (payload : ∀ v j, x (.inr (.inl (site v,field j))) = siteBits (pos v) (valid v) j)

set_option maxHeartbeats 1000000

include names payload

/-- For a live cable, both looked-up endpoint records are exactly the canonical
geometry of its ordered ends, including their tie-resolved tile addresses. -/
theorem expanded_occupied (e : N.Edge) : (expand Data w fit).eval x ∘ pairAt field (rows e) =
    endpointBits (pos (N.src e)) (pos (N.dst e)) (valid _) (valid _) := by
  have hj := PublicEndpoints.join_occupied N site rows dummy fit names e
  funext z
  rcases z with ⟨side,j⟩
  cases side
  · change (expand Data w fit).eval x (.inr (.inr ((_,false),field j))) = siteBits _ _ j
    rw [expand_join, hj.2.1 (field j)]
    exact payload _ j
  · change (expand Data w fit).eval x (.inr (.inr ((_,true),field j))) = siteBits _ _ j
    rw [expand_join, hj.1 (field j)]
    exact payload _ j

/-- An unused cable has two reads of the same reserved site, independently
of the stored charge bit. The type reader therefore emits no segment there. -/
theorem expanded_unused (i : Fin E) (hi : i ∉ Set.range rows) :
    let v := dummy (Packing.Names.rowSlot i)
    (expand Data w fit).eval x ∘ pairAt field i = endpointBits (pos v) (pos v) (valid v) (valid v) := by
  have hj := PublicEndpoints.join_unused N site rows dummy fit names i hi
  funext z
  rcases z with ⟨side,j⟩
  cases side
  · change (expand Data w fit).eval x (.inr (.inr ((_,false),field j))) = siteBits _ _ j
    rw [expand_join, hj.2.1 (field j)]
    exact payload _ j
  · change (expand Data w fit).eval x (.inr (.inr ((_,true),field j))) = siteBits _ _ j
    rw [expand_join, hj.1 (field j)]
    exact payload _ j

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenStaticTerminalCircuit
section
/-!
# Writing terminal-site names from the inverse seed permutation

For each candidate hook the axis is known from the static layout. A shared
Boolean circuit supplies the seed number. Two fixed-scale additions compute
the positive and negative terminal rows; the orientation selector can choose
either one without duplicating the circuit producing the seed numbers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticTerminalCircuit

open Packing Packing.Word ParseBatchSort VPVNP.VerifierNetwork StaticRows
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : Crossing.PaidIdentity K D m)

/-- The physical template row of one of the two signed terminals on the given axis. -/
noncomputable def terminalCode (d : Fin D) (side : Bool) : Fin (Fintype.card (TemplateSite e)) :=
  Fintype.equivFin (TemplateSite e) (.inr (.inl (d,side)))

/-- The reserved rectangle's address at a dynamic seed number. -/
noncomputable def address (oldSites : ℕ) (d : Fin D) (side : Bool) (seed : ℕ) : ℕ :=
  oldSites + ((terminalCode e d side).val + Fintype.card (TemplateSite e) * seed)

/-- This arithmetic address is the actual terminal site in the sewn network's
static row embedding. -/
theorem address_eq_siteRow {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} {oldSites seeds : ℕ} (old : p.layout.Site ↪ Fin oldSites)
    (seed : A ↪ Fin seeds) (a : A) (d : Fin D) (side : Bool) :
    address e oldSites d side (seed a).val =
      (siteRows e p old seed (.inr ⟨a,.inr (.inl (d,side))⟩)).val := rfl

/-- All addresses fit a single word whenever the static site rectangle fits. -/
theorem address_fits (oldSites seeds w : ℕ) (d : Fin D) (side : Bool) {seed : ℕ}
    (hs : seed < seeds) (hcapacity : siteCapacity e oldSites seeds ≤ 2^w) :
    address e oldSites d side seed < 2^w := by
  apply lt_of_lt_of_le _ hcapacity
  unfold address siteCapacity
  apply Nat.add_lt_add_left
  calc
    (terminalCode e d side).val + Fintype.card (TemplateSite e) * seed
        < Fintype.card (TemplateSite e) + Fintype.card (TemplateSite e) * seed :=
      Nat.add_lt_add_right (terminalCode e d side).isLt _
    _ = Fintype.card (TemplateSite e) * (seed+1) := by ring
    _ ≤ seeds * Fintype.card (TemplateSite e) := by
      rw [Nat.mul_comm seeds]
      exact Nat.mul_le_mul_left _ hs

private noncomputable def expression (oldSites : ℕ) (d : Fin D) (side : Bool) : WidthExpr Unit :=
  .binary .add (.const (oldSites + (terminalCode e d side).val))
    (PoolCircuit.scaleExpr () (Fintype.card (TemplateSite e)))

/-- Number of word-expression nodes per signed terminal; it depends only on the fixed template. -/
def nodeBudget : ℕ := (PoolCircuit.scaleExpr () (Fintype.card (TemplateSite e))).nodes + 2

private theorem expression_value (oldSites : ℕ) (d : Fin D) (side : Bool) (x : Unit → ℕ) :
    (expression e oldSites d side).eval x = address e oldSites d side (x ()) := by
  simp only [expression, WidthExpr.eval, Op.apply, PoolCircuit.scale_eval, address, Nat.add_assoc]

private theorem expression_fits (oldSites w : ℕ) (d : Fin D) (side : Bool) (x : Unit → ℕ)
    (hx : x () < 2^w) (haddr : address e oldSites d side (x ()) < 2^w) :
    (expression e oldSites d side).Fits w x := by
  unfold address at haddr
  refine ⟨by change oldSites + _ < _; omega, PoolCircuit.scale_fits _ _ _ _ hx (by omega), ?_⟩
  simpa only [Op.apply, WidthExpr.eval, PoolCircuit.scale_eval, Nat.add_assoc] using haddr

private theorem expression_nodes (oldSites : ℕ) (d : Fin D) (side : Bool) :
    (expression e oldSites d side).nodes = nodeBudget e := by
  change 1 + (PoolCircuit.scaleExpr () (Fintype.card (TemplateSite e))).nodes + 1 =
    (PoolCircuit.scaleExpr () (Fintype.card (TemplateSite e))).nodes + 2
  omega

/-- Compute both signed endpoint addresses for every candidate in parallel.
All candidates share the source frame, so its gates are charged once. -/
theorem exists_terminalFrame {U σ : Type*} [Fintype U] [Fintype σ] (oldSites : ℕ)
    (axis : U → Fin D) (w : ℕ) (source : Frame σ (U × Fin w)) :
    ∃ f : Frame σ (U × Bool × Fin w),
      f.size ≤ source.size + 1 + Fintype.card U * (2 * nodeBudget e * (100*(w+1)^2)) ∧
      ∀ (x : σ → Bool) (u : U) (side : Bool),
        let seed := value (fun j => source.eval x (u,j))
        address e oldSites (axis u) side seed < 2^w →
        value (fun j => f.eval x (u,side,j)) = address e oldSites (axis u) side seed := by
  let single (v : U × Bool) :=
    ((expression e oldSites (axis v.1) v.2).frame w).subst
      (Frame.initial (fun z : Unit × Fin w => (v.1,z.2)))
  obtain ⟨joint,hsize,heval⟩ := Crossing.exists_parallelFrames single
  let out (z : U × Bool × Fin w) : Σ _ : U × Bool, Fin w := ⟨(z.1,z.2.1),z.2.2⟩
  refine ⟨(joint.select out).subst source, ?_, ?_⟩
  · have hs (v : U × Bool) : (single v).size ≤ nodeBudget e * (100*(w+1)^2) := by
      simp only [single, Frame.subst_size, Frame.initial_size, zero_add]
      simpa only [expression_nodes] using (expression e oldSites (axis v.1) v.2).frame_size w
    have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hs v)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      nsmul_eq_mul] at h
    change (∑ v : U × Bool, (single v).size) ≤ (Fintype.card U * 2) *
      (nodeBudget e * (100*(w+1)^2)) at h
    have hsum : joint.size ≤ 1 + Fintype.card U * (2 * nodeBudget e * (100*(w+1)^2)) := by
      apply hsize.trans
      exact Nat.add_le_add_left (by simpa only [Nat.mul_assoc] using h) 1
    simp only [Frame.subst_size, Frame.select_size]
    omega
  · intro x u side seed h
    let z (i : Unit × Fin w) := source.eval x (u,i.2)
    let fields (i : Unit) := value (fun j => z (i,j))
    have hv : (fun j => ((joint.select out).subst source).eval x (u,side,j)) =
        ((expression e oldSites (axis u) side).frame w).eval z := by
      funext j
      simp [Frame.subst_eval, out, heval, single, z]
      congr 1
      funext i
      simp
    rw [hv]
    exact ((expression e oldSites (axis u) side).frame_value w z
      (expression_fits e oldSites w (axis u) side fields (value_lt _) h)).trans
      (expression_value e oldSites (axis u) side fields)

end Shortening.StaticTerminalCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenStaticRowEmit
section
/-!
# Full old-cable row circuit after bin-directory lookup

The directory provides the seed number, old endpoint names, split width and
padding-site name. Both terminal-site addresses are computed by fixed-template
arithmetic before the row enable and orientation mux. The source gates are
charged only once across the entire table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows.Serializer

open Crossing SeedIntervals StaticTerminalCircuit VPVNP.VerifierNetwork ParseBatchSort

/-- Directory words needed after the sorted split widths and inverse seed IDs are available. -/
inductive DirectoryWord | oldSrc | oldDst | span | seed | pad deriving DecidableEq
instance : Fintype DirectoryWord := ⟨{.oldSrc,.oldDst,.span,.seed,.pad}, by intro f; cases f <;> simp⟩

/-- Input block before computing the terminal-site identifiers. -/
abbrev DirectoryInput (w : ℕ) := Flag ⊕ (DirectoryWord × Fin w)

/-- All candidate rows in the three old-band rectangles, independent of the histogram. -/
abbrev Row (oldEdges D : ℕ) := Fin oldEdges × Band D × Fin 3

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The six row words after computing the two signed terminal names from the inverse seed ID. -/
noncomputable def expandWords (oldSites : ℕ) (axis : Fin D) (raw : DirectoryWord → ℕ) : Word → ℕ
  | .oldSrc => raw .oldSrc | .oldDst => raw .oldDst | .span => raw .span | .pad => raw .pad
  | .terminalPos => address e oldSites axis true (raw .seed)
  | .terminalNeg => address e oldSites axis false (raw .seed)

private def expandPin {R : Type*} {w : ℕ} :
    R × Input w → (R × DirectoryInput w) ⊕ (R × Bool × Fin w)
  | (r,.inl f) => .inl (r,.inl f)
  | (r,.inr (.oldSrc,j)) => .inl (r,.inr (.oldSrc,j))
  | (r,.inr (.oldDst,j)) => .inl (r,.inr (.oldDst,j))
  | (r,.inr (.span,j)) => .inl (r,.inr (.span,j))
  | (r,.inr (.pad,j)) => .inl (r,.inr (.pad,j))
  | (r,.inr (.terminalPos,j)) => .inr (r,true,j)
  | (r,.inr (.terminalNeg,j)) => .inr (r,false,j)

/-- Boolean circuit for every reserved hook and retained cable row. The cost is linear in the
number of old descriptors at fixed dimension and paid identity, and quadratic in word bits. -/
theorem exists_oldBandFrame {σ : Type*} [Fintype σ] (oldSites oldEdges w : ℕ)
    (source : Frame σ (Row oldEdges D × DirectoryInput w)) :
    ∃ f : Frame σ (Row oldEdges D × Output w),
      f.size ≤ source.size + 1 + oldEdges * (2*D+1) * 3 *
        (2 * nodeBudget e * (100*(w+1)^2) + 64*(1+3*w)) ∧
      ∀ (x : σ → Bool) (r : Row oldEdges D),
        let flags := fun t => source.eval x (r,.inl t)
        let raw := fun t => value (fun j => source.eval x (r,.inr (t,j)))
        (enabled r.2.2 (isPrefix r.2.1) flags = true → r.2.2.val < 2 →
          ∀ side, address e oldSites (direction r.2.1) side (raw .seed) < 2^w) →
        f.eval x (r,.inl ()) = enabled r.2.2 (isPrefix r.2.1) flags ∧
        ∀ c, value (fun j => f.eval x (r,.inr (c,j))) =
          columnValue r.2.2 (isPrefix r.2.1) flags (expandWords e oldSites (direction r.2.1) raw) c := by
  let R := Row oldEdges D
  let seeds : Frame (R × DirectoryInput w) (R × Fin w) := Frame.initial fun z => (z.1,.inr (.seed,z.2))
  obtain ⟨term,hterm,termValue⟩ := exists_terminalFrame e oldSites (fun r : R => direction r.2.1) w seeds
  let complete := term.withInput.select expandPin
  let kind := fun r : R => r.2.2
  let matched := fun r : R => isPrefix r.2.1
  let localRows := frame kind matched complete
  refine ⟨localRows.subst source,?_,?_⟩
  · have hc : Fintype.card R = oldEdges*(2*D+1)*3 := by
      simp [R,Row,Band,Nat.mul_assoc,Nat.mul_comm]
    have hcpl : complete.size = term.size := by simp [complete]
    have hs := frame_size kind matched complete
    have hseed : seeds.size = 0 := Frame.initial_size _
    rw [hseed,zero_add] at hterm
    rw [hcpl] at hs
    rw [Frame.subst_size]
    change source.size + (frame kind matched complete).size ≤ _
    rw [hc] at hs hterm
    calc
      _ ≤ source.size + ((1 + oldEdges*(2*D+1)*3*(2*nodeBudget e*(100*(w+1)^2))) +
        oldEdges*(2*D+1)*3*(64*(1+3*w))) := Nat.add_le_add_left (hs.trans (Nat.add_le_add_right hterm _)) _
      _ = _ := by ring
  · intro x r flags raw hfit
    let y := source.eval x
    let z := fun i => complete.eval y (r,i)
    have hf : (z ∘ Sum.inl) = flags := by
      funext t
      simp [z,complete,expandPin,Frame.select_eval,Frame.withInput_eval_inl,flags,y]
    let actual := fun t : Word => value (fun j => z (.inr (t,j)))
    let ideal := expandWords e oldSites (direction r.2.1) raw
    have hcopy (t : Word) (hpos : t ≠ .terminalPos) (hneg : t ≠ .terminalNeg) : actual t = ideal t := by
      cases t <;> first | contradiction | (simp only [actual,ideal,z,complete,expandPin,expandWords,
        Frame.select_eval,Frame.withInput_eval_inl]; rfl)
    have he := frame_eval kind matched complete y r
    change localRows.eval y (r,.inl ()) = enabled (kind r) (matched r) (z ∘ Sum.inl) ∧
      ∀ c, value (fun j => localRows.eval y (r,.inr (c,j))) =
        columnValue (kind r) (matched r) (z ∘ Sum.inl) actual c at he
    rw [hf] at he
    simp only [Frame.subst_eval]
    refine ⟨he.1,fun c => (he.2 c).trans ?_⟩
    change columnValue r.2.2 (isPrefix r.2.1) flags actual c = columnValue r.2.2 (isPrefix r.2.1) flags ideal c
    cases hp : enabled r.2.2 (isPrefix r.2.1) flags
    · cases c <;> simp [columnValue,hp,hcopy .pad (by decide) (by decide)]
    · by_cases hk : r.2.2.val = 2
      · cases c <;> simp [columnValue,hp,activeWord,hk,hcopy .span (by decide) (by decide),
          hcopy .oldSrc (by decide) (by decide),hcopy .oldDst (by decide) (by decide)]
      · have haddr (side : Bool) : value (fun j => term.eval y (r,side,j)) =
            address e oldSites (direction r.2.1) side (raw .seed) := by
          have hs : value (fun j => seeds.eval y (r,j)) = raw .seed := by simp [seeds,raw,y]
          exact (termValue y r side (by rw [hs]; exact hfit hp (by omega) side)).trans
            (congrArg (address e oldSites (direction r.2.1) side) hs)
        have hall : actual = ideal := by
          funext t
          cases t <;> first | exact hcopy _ (by decide) (by decide) |
            (simp only [actual,ideal,z,complete,expandPin,expandWords,Frame.select_eval,Frame.withInput_eval_inr];
             exact haddr _)
        rw [hall]

end Shortening.StaticRows.Serializer

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicEndpointIndex
section
/-! # Fixed pin order for the three old-band rectangles and the paid seed bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing SeedIntervals StaticRows

/-- All band codes occur in the rectangle, including the tail at code zero. -/
noncomputable def bandEquiv (D : ℕ) : Band D ≃ Fin (2*D+1) :=
  Equiv.ofBijective (bandRow D) <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨(bandRow D).injective, by simp [Band,Nat.mul_comm,Nat.add_comm]⟩

def oldRect (n D : ℕ) : Serializer.Row n D ≃ (Fin 3 × (Fin n × Band D)) where
  toFun r := (r.2.2,r.1,r.2.1)
  invFun r := (r.2.1,r.2.2,r.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] {nSeeds : ℕ}

/-- The cable pin permutation is fixed by the rectangle capacities and the seed numbering.
It is independent of the old occupancy, the current geometry, and the histogram branch. -/
noncomputable def candidateEquiv (n : ℕ) (seed : A ≃ Fin nSeeds) :
    Serializer.Row n D ⊕ (A × TemplateEdge e) ≃ Fin (edgeCapacity e n nSeeds) :=
  let old := (oldRect n D).trans (((Equiv.refl (Fin 3)).prodCongr
    (((Equiv.refl (Fin n)).prodCongr (bandEquiv D)).trans finProdFinEquiv)).trans finProdFinEquiv)
  let bank := (seed.prodCongr (Fintype.equivFin (TemplateEdge e))).trans finProdFinEquiv
  ((old.sumCongr bank).trans finSumFinEquiv).trans (finCongr (by unfold edgeCapacity; ring))

omit [Fintype A] in
/-- Every old-band input pin is the corresponding static candidate, including its holes. -/
theorem candidateEquiv_old (n : ℕ) (seed : A ≃ Fin nSeeds) (r : Serializer.Row n D) :
    candidateEquiv e n seed (.inl r) = bandCandidate e nSeeds r.2.2 r.1 r.2.1 := by
  apply Fin.ext
  rw [bandCandidate_val]
  change (bandRow D r.2.1).val + (2*D+1)*r.1.val + (n*(2*D+1))*r.2.2.val = _
  ring

variable [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

/-- Every paid-bank input pin occupies the corresponding physical cable row. -/
theorem candidateEquiv_bank {n : ℕ} (old : p.layout.Edge ↪ Fin n) (seed : A ≃ Fin nSeeds)
    (a : A) (u : TemplateEdge e) :
    candidateEquiv e n seed (.inr (a,u)) = edgeRows e p bin perm old seed.toEmbedding (.inr (.inr ⟨a,u⟩)) := by
  apply Fin.ext
  rw [bankRow]
  change 3*(n*(2*D+1)) + ((Fintype.equivFin (TemplateEdge e) u).val + Fintype.card (TemplateEdge e)*(seed a).val) = _
  simp only [Equiv.toEmbedding_apply]
  ring

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicEndpointMerge
section
/-! # Merging the old-band and seed-bank cable circuits in stable row order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing StaticRows VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] {B σ : Type*} [Fintype B] [Fintype σ]
variable {n nSeeds s w : ℕ} (seed : A ≃ Fin nSeeds)

/-- A next-stage input table together with the occupancy bit of every cable candidate. -/
abbrev Next (B : Type*) (s n w : ℕ) := Inputs B s n w w ⊕ Fin n

abbrev Wires (B A : Type*) (s n w : ℕ) :=
  (Fin s × B) ⊕ (Serializer.Row n D × Serializer.Output w) ⊕
    (A × TemplateEdge e × Packing.BankCircuit.Column × Fin w) ⊕ Unit

/-- Bank serializer column read by the corresponding field of the complete cable table. -/
def bankColumn : Serializer.Column → Packing.BankCircuit.Column
  | .src => .source | .dst => .destination | .width => .width

def columnPin (r : Serializer.Row n D ⊕ (A × TemplateEdge e)) (col : Serializer.Column) (j : Fin w) :
    Wires e B A s n w :=
  r.elim (fun t => .inr (.inl (t,.inr (col,j)))) (fun t => .inr (.inr (.inl (t.1,t.2,bankColumn col,j))))

noncomputable def pin : Next B s (edgeCapacity e n nSeeds) w → Wires e B A s n w
  | .inl (.inl t) => .inl t
  | .inl (.inr (i,.inl j)) => columnPin e ((candidateEquiv e n seed).symm i) .width j
  | .inl (.inr (i,.inr (true,j))) => columnPin e ((candidateEquiv e n seed).symm i) .src j
  | .inl (.inr (i,.inr (false,j))) => columnPin e ((candidateEquiv e n seed).symm i) .dst j
  | .inr i => ((candidateEquiv e n seed).symm i).elim (fun r => .inr (.inl (r,.inl ()))) (fun _ => .inr (.inr (.inr ())))

variable (sites : Frame σ (Fin s × B))
variable (old : Frame σ (Serializer.Row n D × Serializer.Output w))
variable (bank : Frame σ (A × TemplateEdge e × Packing.BankCircuit.Column × Fin w))

noncomputable def present (σ : Type*) [Fintype σ] : Frame σ Unit :=
  (Frame.initial (Empty.elim : Empty → σ)).step fun _ => .const true

/-- Emit the site table, padded source and target IDs, widths, and occupancy as one Boolean frame.
All fully populated seed rectangles share a single constant occupancy gate. -/
noncomputable def merge : Frame σ (Next B s (edgeCapacity e n nSeeds) w) :=
  (parallelFrame sites (parallelFrame old (parallelFrame bank (present σ)))).select (pin e seed)

/-- Fixed permutation and field wiring charge at most one gate beyond the producing frames. -/
theorem merge_size : (merge e seed sites old bank).size ≤ sites.size + old.size + bank.size + 1 := by
  have hp : (present σ).size ≤ 1 := by
    simpa [present] using Frame.step_size_le (Frame.initial (Empty.elim : Empty → σ))
      (fun _ : Unit => .const true) 1 (fun _ => le_rfl)
  simp only [merge,Frame.select_size,parallelFrame_size]
  omega

variable (x : σ → Bool)

/-- Site payloads are forwarded without changes to their public names or bits. -/
theorem merge_site (i : Fin s) (j : B) :
    (merge e seed sites old bank).eval x (.inl (.inl (i,j))) = sites.eval x (i,j) := by
  simp [merge,pin]

/-- An old band's occupancy remains the computed enable bit, even for a zero-width live hook. -/
theorem merge_present_old (r : Serializer.Row n D) :
    (merge e seed sites old bank).eval x (.inr (candidateEquiv e n seed (.inl r))) = old.eval x (r,.inl ()) := by
  simp [merge,pin]

/-- Every cable in the fixed seed template is present on every accepted histogram branch. -/
theorem merge_present_bank (a : A) (u : TemplateEdge e) :
    (merge e seed sites old bank).eval x (.inr (candidateEquiv e n seed (.inr (a,u)))) = true := by
  simp [merge,pin,present,StatementCircuit.Expr.eval]

/-- Pin of a width or endpoint ID in a complete public table. -/
def fieldPin {B : Type*} {s n w : ℕ} (i : Fin n) (col : Serializer.Column) (j : Fin w) : Inputs B s n w w :=
  match col with
  | .width => .inr (i,.inl j)
  | .src => .inr (i,.inr (true,j))
  | .dst => .inr (i,.inr (false,j))

/-- The three numeric fields in an old-band row are the outputs of that band serializer. -/
theorem merge_field_old (r : Serializer.Row n D) (col : Serializer.Column) :
    value (fun j => (merge e seed sites old bank).eval x (.inl (fieldPin (candidateEquiv e n seed (.inl r)) col j))) =
      value (fun j => old.eval x (r,.inr (col,j))) := by
  apply congrArg value
  funext j
  cases col <;> simp [merge,pin,fieldPin,columnPin]

/-- The source, target and width words in a seed row are the actual compiled bank fields. -/
theorem merge_field_bank (a : A) (u : TemplateEdge e) (col : Serializer.Column) :
    value (fun j => (merge e seed sites old bank).eval x (.inl (fieldPin (candidateEquiv e n seed (.inr (a,u))) col j))) =
      value (fun j => bank.eval x (a,u,bankColumn col,j)) := by
  apply congrArg value
  funext j
  cases col <;> simp [merge,pin,fieldPin,columnPin]

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenStaticOldRows
section
/-!
# End-to-end shared Boolean circuit for the three old-cable rectangles

Given the computed interval spans, inverse seed IDs and old public row
columns, this one circuit emits every old-cable row of every sewn histogram
branch, including all virtual padding loops. Unused seed words may have any
value: the terminal-address capacity test is needed only at an occupied hook.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows.Serializer

open Crossing SeedIntervals CombiningStep StaticTerminalCircuit VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

variable {D m nEdges nSites nSeeds : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)

/-- Physical span supplied by the cut stage on charged and frozen old cables. -/
noncomputable def emittedSpan (c : p.layout.Edge) (b : Band D) : ℕ :=
  match h : bin c with
  | none => (frozenDescriptor p.layout 0 c b).span
  | some a => (descriptor p.layout bin perm m (fun a => (seed a).val) (⟨c,h⟩ : {c // bin c = some a}) b).span

omit [Field K] [Fintype A] in
/-- Both descriptor cases supply the exact width of the corresponding old band. -/
theorem emittedSpan_eq (c : p.layout.Edge) (b : Band D) :
    emittedSpan (m := m) p bin perm seed c b = (SeedIntervals.layout p.layout bin perm m).width (c,b) := by
  unfold emittedSpan
  split
  · rename_i h
    exact (frozen_width p.layout bin perm m 0 c h b).symm
  · rename_i a h
    exact (descriptor_width p.layout bin perm m (fun a => (seed a).val) (⟨c,h⟩ : {c // bin c = some a}) b).symm

/-- Source-stage correspondence for one candidate row. The seed operand is constrained only
for matched-prefix rows with an actual bin. The span is the preceding cut circuit's result. -/
structure DirectoryRepresents (r : Row nEdges D) (flag : Flag → Bool) (v : DirectoryWord → ℕ) : Prop where
  /-- Old record occupancy in the public rectangle. -/
  occupied : flag .occupied = true ↔ r.1 ∈ Set.range old
  /-- Each occupied old row carries its actual charge and orientation bits. -/
  flags : ∀ c, old c = r.1 → flag .charged = (bin c).isSome ∧ flag .positive = positive c
  /-- Old endpoint site names and retained bit count supplied to the mux. -/
  fields : ∀ c, old c = r.1 → v .oldSrc = (oldSite (p.layout.src c)).val ∧
    v .oldDst = (oldSite (p.layout.dst c)).val ∧ v .span = emittedSpan (m := m) p bin perm seed c r.2.1
  /-- Destination site for unused virtual rows. -/
  padding : v .pad =
    (siteRows e p oldSite seed (dummy (Packing.Names.rowSlot (bandCandidate e nSeeds r.2.2 r.1 r.2.1)))).val
  /-- Inverting the public bin permutation recovers the seed number for either hook. -/
  seedNumber : ∀ c, old c = r.1 → ∀ d, r.2.1 = some (d,true) → ∀ a, bin c = some a →
    v .seed = (seed ((perm d).symm a)).val

variable {e p bin perm positive oldSite old seed dummy} {r : Row nEdges D} {flag : Flag → Bool}
variable {v : DirectoryWord → ℕ}

omit [Fintype A] in
/-- The arithmetic computation of both terminal identifiers supplies the exact mux input
columns required for the physically sewn row. -/
theorem DirectoryRepresents.expanded
    (h : DirectoryRepresents e p bin perm positive oldSite old seed dummy r flag v) :
    Represents e p bin perm positive oldSite old seed dummy r.2.2 r.1 r.2.1 flag
      (expandWords e nSites (direction r.2.1) v) where
  occupied := h.occupied
  charged c hc := (h.flags c hc).1
  orientation c hc := (h.flags c hc).2
  src c hc := (h.fields c hc).1
  dst c hc := (h.fields c hc).2.1
  span c hc := (h.fields c hc).2.2.trans (emittedSpan_eq _ _ _ _ _ _)
  pad := h.padding
  terminal := by
    intro c hc d hb a ha side
    have hid := h.seedNumber c hc d hb a ha
    cases side <;> simp only [expandWords,hb,direction,Option.elim_some,hid] <;> rfl

/-- Every used inverse-seed address fits in the allocated global site-ID field, regardless
of the contents of the unused seed operands of absent or retained candidates. -/
theorem DirectoryRepresents.usedAddressFits
    (h : DirectoryRepresents e p bin perm positive oldSite old seed dummy r flag v) {w : ℕ}
    (hc : siteCapacity e nSites nSeeds ≤ 2^w)
    (hused : enabled r.2.2 (isPrefix r.2.1) flag = true) (hkind : r.2.2.val < 2) (side : Bool) :
    address e nSites (direction r.2.1) side (v .seed) < 2^w := by
  obtain ⟨c,hr,hs⟩ := (bandCandidate_mem_iff e p bin perm old seed _ _ _).mp (h.expanded.enabled_iff.mp hused)
  obtain ⟨ht,d,hb⟩ := (selected_iff p bin perm _ _).mp (hs.mpr hkind)
  cases ha : bin c with
  | none => simp [ha] at ht
  | some a =>
    rw [h.seedNumber c hr d hb a ha]
    exact address_fits e nSites nSeeds w _ _ (seed ((perm d).symm a)).isLt hc

/-- A single shared Boolean circuit returns exact occupancy, source, destination and width
for every reserved hook/retained slot on every histogram branch. -/
theorem exists_physical_oldRows {σ : Type*} [Fintype σ] (e : PaidIdentity K D m) (nSites nEdges w : ℕ)
    (source : Frame σ (Row nEdges D × DirectoryInput w)) :
    ∃ f : Frame σ (Row nEdges D × Output w),
      f.size ≤ source.size + 1 + nEdges * (2*D+1) * 3 *
        (2 * nodeBudget e * (100*(w+1)^2) + 64*(1+3*w)) ∧
      ∀ {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A] {nSeeds : ℕ}
        (p : Pack D P bits K) (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
        (positive : p.layout.Edge → Bool) (oldSite : p.layout.Site ↪ Fin nSites)
        (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
        (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
        (x : σ → Bool) (r : Row nEdges D),
        siteCapacity e nSites nSeeds ≤ 2^w →
        DirectoryRepresents e p bin perm positive oldSite old seed dummy r
          (fun t => source.eval x (r,.inl t))
          (fun t => value (fun j => source.eval x (r,.inr (t,j)))) →
        ∀ (first : Fin D × Bool) (q : Counts e p bin perm),
          (f.eval x (r,.inl ()) = true ↔ bandCandidate e nSeeds r.2.2 r.1 r.2.1 ∈
            Set.range (outputRows e p bin perm positive first q old seed)) ∧
          ∀ c, value (fun j => f.eval x (r,.inr (c,j))) =
            paddedField e p bin perm positive oldSite old seed dummy r.2.2 r.1 r.2.1 first q c := by
  obtain ⟨f,hsize,hf⟩ := exists_oldBandFrame e nSites nEdges w source
  refine ⟨f,hsize,?_⟩
  intro P bits A _ nSeeds p bin perm positive oldSite old seed dummy x r hc hr first q
  have he := hf x r (hr.usedAddressFits hc)
  have hs := hr.expanded.correct first q
  exact ⟨he.1 ▸ hs.1,fun c => (he.2 c).trans (hs.2 c)⟩

end Shortening.StaticRows.Serializer

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicEndpointSuccessor
section
/-!
# Public cable and site table for the next shortening epoch

One circuit consumes the preceding cut descriptors, site payloads and histogram
counts. Its rows describe the actual sewn layout, including the unused slots, on
every branch. A single copy of the frame producing these inputs suffices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing SeedIntervals CombiningStep StaticRows ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable {nSites nEdges nSeeds w : ℕ} (oldSite : p.layout.Site ↪ Fin nSites)
variable (old : p.layout.Edge ↪ Fin nEdges) (seed : A ≃ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
variable (first : Fin D × Bool) (q : Counts e p bin perm) {B : Type*}

/-- Input to the successor serializer after interval cuts and the shared histogram computation. -/
abbrev Source (B A : Type*) (nSites nEdges nSeeds w : ℕ) :=
  (Fin (siteCapacity e nSites nSeeds) × B) ⊕ (Serializer.Row nEdges D × Serializer.DirectoryInput w) ⊕
    (A × Option (Fin e.count) × Fin w)

/-- The data consumed by the cable and bank serializers are the actual current-round outputs. -/
structure SourceData (x : Source e B A nSites nEdges nSeeds w → Bool) : Prop where
  /-- Cut, inverse-seed and old cable records at every physical candidate, including padding. -/
  directory : ∀ r, Serializer.DirectoryRepresents e p bin perm positive oldSite old seed.toEmbedding dummy r
    (fun t => x (.inr (.inl (r,.inl t))))
    (fun t => value (fun j => x (.inr (.inl (r,.inr (t,j)))) ))
  /-- Matched block count and multiplicities of every term in the branch histogram. -/
  histogram : ∀ a (i : Option (Fin e.count)), value (fun j => x (.inr (.inr (a,i,j)))) =
    i.elim (blocks p.layout bin perm m a) (q a).val
  /-- All emitted bank cable widths fit in the width field. -/
  bankWidths : ∀ a u, Packing.BankCircuit.physical e p bin perm positive first q oldSite old seed.toEmbedding a u .width < 2^w

/-- Complete correspondence between the compiled successor table and the sewn pack. -/
structure Result (x : Source e B A nSites nEdges nSeeds w → Bool)
    (y : Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w → Bool) : Prop where
  /-- Old and new site records have their prescribed public data. -/
  sites : ∀ z, y (.inl (.inl z)) = x (.inl z)
  /-- Endpoint words and widths are correct at every cable number, including holes. -/
  rows : PublicEndpoints.Represents (output e p bin perm positive first q).layout (siteRows e p oldSite seed.toEmbedding)
    (outputRows e p bin perm positive first q old seed.toEmbedding) dummy (y ∘ Sum.inl)
  /-- The enable bit agrees with physical cable presence independently of its width. -/
  occupied : ∀ i, y (.inr i) = true ↔ i ∈ Set.range (outputRows e p bin perm positive first q old seed.toEmbedding)

private theorem bank_padded (a : A) (u : TemplateEdge e) (col : Serializer.Column) :
    Packing.BankCircuit.physical e p bin perm positive first q oldSite old seed.toEmbedding a u (bankColumn col) =
      Serializer.fieldAt (Packing.Names.layout (output e p bin perm positive first q).layout
        (outputRows e p bin perm positive first q old seed.toEmbedding) dummy)
        (siteRows e p oldSite seed.toEmbedding) (Packing.Names.rowSlot (candidateEquiv e nEdges seed (.inr (a,u)))) col := by
  rw [candidateEquiv_bank e p bin perm old seed]
  let L := (output e p bin perm positive first q).layout
  let names := outputRows e p bin perm positive first q old seed.toEmbedding
  let z : L.Edge := .inr (.inr ⟨a,u⟩)
  cases col
  · exact congrArg (fun v => (siteRows e p oldSite seed.toEmbedding v).val) (Packing.Names.src_slot L names dummy z).symm
  · exact congrArg (fun v => (siteRows e p oldSite seed.toEmbedding v).val) (Packing.Names.dst_slot L names dummy z).symm
  · exact (Packing.Names.width_slot L names dummy z).symm

/-- Gate budget of the combined serializer, after sharing its incoming table. -/
def cost (nEdges nSeeds w : ℕ) : ℕ :=
  3 + nEdges*(2*D+1)*3 * (2*StaticTerminalCircuit.nodeBudget e * (100*(w+1)^2) + 64*(1+3*w)) +
    nSeeds * (4 * (∑ u : TemplateEdge e, Packing.BankCircuit.nodeBudget e u) * (100*(w+1)^2))

set_option maxHeartbeats 2000000 in
/-- A fixed Boolean frame produces the next table for every choice of the old pack, bins and
histogram, at a cost linear in the number of candidate rows and quadratic in word length. -/
theorem exists_frame (B : Type*) [Fintype B] (nSites nEdges w : ℕ) (seed : A ≃ Fin nSeeds)
    (siteFits : siteCapacity e nSites nSeeds ≤ 2^w) (edgeFits : edgeCapacity e nEdges nSeeds ≤ 2^w) :
    ∃ f : Frame (Source e B A nSites nEdges nSeeds w)
        (Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w),
      f.size ≤ cost e nEdges nSeeds w ∧
      ∀ {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
        (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
        (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges)
        (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
        (first : Fin D × Bool) (q : Counts e p bin perm) (x : Source e B A nSites nEdges nSeeds w → Bool),
        SourceData e p bin perm positive oldSite old seed dummy first q x →
          Result e p bin perm positive oldSite old seed dummy first q x (f.eval x) := by
  let S := Source e B A nSites nEdges nSeeds w
  let sites : Frame S (Fin (siteCapacity e nSites nSeeds) × B) := Frame.initial Sum.inl
  let dir : Frame S (Serializer.Row nEdges D × Serializer.DirectoryInput w) := Frame.initial (Sum.inr ∘ Sum.inl)
  let hist : Frame S (A × Option (Fin e.count) × Fin w) := Frame.initial (Sum.inr ∘ Sum.inr)
  obtain ⟨fo,hfo,eo⟩ := Serializer.exists_physical_oldRows e nSites nEdges w dir
  obtain ⟨fb,hfb,eb⟩ := Packing.BankCircuit.exists_bankFrame e (fun a => (seed a).val) nSites nEdges w hist
  let f := merge e seed sites fo fb
  refine ⟨f,?_,?_⟩
  · have hsize := merge_size e seed sites fo fb
    have ha : Fintype.card A = nSeeds := (Fintype.card_congr seed).trans (Fintype.card_fin _)
    rw [ha] at hfb
    simp only [sites,dir,hist,Frame.initial_size,zero_add] at hsize hfo hfb
    dsimp only [f,cost,sites]
    omega
  intro P bits p bin perm positive oldSite old dummy first q x h
  let L := (output e p bin perm positive first q).layout
  let names := outputRows e p bin perm positive first q old seed.toEmbedding
  let verts := siteRows e p oldSite seed.toEmbedding
  let padded := Packing.Names.layout L names dummy
  have oldVals (r : Serializer.Row nEdges D) := eo p bin perm positive oldSite old seed.toEmbedding dummy x r
    siteFits (by simpa [dir,Function.comp_def] using h.directory r) first q
  have bankVals (a : A) (u : TemplateEdge e) (c : Packing.BankCircuit.Column) :
      value (fun j => fb.eval x (a,u,c,j)) =
        Packing.BankCircuit.physical e p bin perm positive first q oldSite old seed.toEmbedding a u c := by
    let raw (i : Option (Fin e.count)) := value (fun j => hist.eval x (a,i,j))
    have he : raw = fun i => i.elim (blocks p.layout bin perm m a) (q a).val := by
      funext i
      simpa [raw,hist] using h.histogram a i
    have hr : Packing.BankCircuit.read e (fun s => (seed s).val) nSites nEdges a u raw c =
        Packing.BankCircuit.physical e p bin perm positive first q oldSite old seed.toEmbedding a u c := by
      rw [he]
      exact Packing.BankCircuit.read_physical e p bin perm positive first q oldSite old seed.toEmbedding a u c
    have room : Packing.BankCircuit.physical e p bin perm positive first q oldSite old seed.toEmbedding a u c < 2^w := by
      cases c
      · exact (names _).isLt.trans_le edgeFits
      · exact (verts _).isLt.trans_le siteFits
      · exact (verts _).isLt.trans_le siteFits
      · exact h.bankWidths a u
    exact (eb x a u c (hr.trans_lt room)).trans hr
  have fields (i : Fin (edgeCapacity e nEdges nSeeds)) (col : Serializer.Column) :
      value (fun j => f.eval x (.inl (fieldPin i col j))) =
        Serializer.fieldAt padded verts (Packing.Names.rowSlot i) col := by
    obtain ⟨r,rfl⟩ := (candidateEquiv e nEdges seed).surjective i
    rcases r with r | ⟨a,u⟩
    · rw [show f = merge e seed sites fo fb from rfl,merge_field_old,candidateEquiv_old]
      exact (oldVals r).2 col
    · exact (merge_field_bank e seed sites fo fb x a u col).trans
        ((bankVals a u _).trans (bank_padded e p bin perm positive oldSite old seed dummy first q a u col))
  refine ⟨fun z => (merge_site e seed sites fo fb x z.1 z.2).trans (Frame.initial_eval _ _ _),
    ⟨?_,fun i => fields i .width⟩,?_⟩
  · intro i side
    cases side
    · exact fields i .dst
    · exact fields i .src
  · intro i
    obtain ⟨r,rfl⟩ := (candidateEquiv e nEdges seed).surjective i
    rcases r with r | ⟨a,u⟩
    · rw [show f = merge e seed sites fo fb from rfl,merge_present_old,candidateEquiv_old]
      exact (oldVals r).1
    · exact iff_of_true (merge_present_bank e seed sites fo fb x a u)
        ⟨.inr (.inr ⟨a,u⟩), (candidateEquiv_bank e p bin perm old seed a u).symm⟩

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicEndpointCharge
section
/-!
# Successor charge flags on the physical sewn network

Hooks and bank cables are charged. Each retained interval inherits its old
cable's charge, so a present frozen cable can keep its width and both sites
while being excluded from the next shortening population.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing StaticRows SeedIntervals CombiningStep VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] (B : Type*) [Fintype B]
variable (nSites nEdges w : ℕ) {nSeeds : ℕ} (seed : A ≃ Fin nSeeds)

abbrev Pins := Source e B A nSites nEdges nSeeds w ⊕
  Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w

/-- Append one successor charge bit to every row while retaining its separate occupancy. -/
abbrev Charged (B : Type*) (sites edges w : ℕ) := Next B sites edges w ⊕ Fin edges

def inherited : Serializer.Row nEdges D ⊕ (A × TemplateEdge e) → Expr (Pins (A := A) (nSeeds := nSeeds) e B nSites nEdges w)
  | .inr _ => .const true
  | .inl r => if r.2.2.val = 2 then .input (.inl (.inr (.inl (r,.inl .charged)))) else .const true

noncomputable def chargeBit (i : Fin (edgeCapacity e nEdges nSeeds)) : Expr (Pins (A := A) (nSeeds := nSeeds) e B nSites nEdges w) :=
  (.input (.inr (.inr i)) : Expr (Pins (A := A) (nSeeds := nSeeds) e B nSites nEdges w)).and
    (inherited e B nSites nEdges w ((candidateEquiv e nEdges seed).symm i))

variable (f : Frame (Source e B A nSites nEdges nSeeds w) (Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w))

/-- Charge computation using shared presence bits from the completed successor serializer. -/
noncomputable def withCharges : Frame (Source e B A nSites nEdges nSeeds w)
    (Charged B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w) :=
  let reads := (Frame.initial id).step (chargeBit e B nSites nEdges w seed)
  (reads.withInput.select (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr)).subst f.withInput

omit [NeZero D] in
/-- Each reserved cable row incurs at most three gates for the successor charge. -/
theorem withCharges_size : (withCharges e B nSites nEdges w seed f).size ≤ f.size + 3 * edgeCapacity e nEdges nSeeds := by
  have single (i : Fin (edgeCapacity e nEdges nSeeds)) : (chargeBit e B nSites nEdges w seed i).size ≤ 3 := by
    unfold chargeBit inherited
    cases (candidateEquiv e nEdges seed).symm i with
    | inr _ => exact le_rfl
    | inl r => by_cases hr : r.2.2.val = 2 <;> simp [hr,StatementCircuit.Expr.size]
  have hs := Frame.step_size_le (Frame.initial id) _ 3 single
  simp only [Frame.initial_size,Fintype.card_fin,zero_add] at hs
  simpa only [withCharges,Frame.subst_size,Frame.select_size,Frame.withInput_size,Nat.mul_comm 3] using Nat.add_le_add_left hs f.size

variable (x : Source e B A nSites nEdges nSeeds w → Bool)

omit [NeZero D] in
/-- Site and cable bits, including occupancy, agree with the previous frame. -/
theorem withCharges_table (j : Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w) :
    (withCharges e B nSites nEdges w seed f).eval x (.inl j) = f.eval x j := by
  simp [withCharges]

omit [NeZero D] in
private theorem withCharges_read (i : Fin (edgeCapacity e nEdges nSeeds)) :
    (withCharges e B nSites nEdges w seed f).eval x (.inr i) = (f.eval x (.inr i) &&
      (((candidateEquiv e nEdges seed).symm i).elim
        (fun r => if r.2.2.val = 2 then x (.inr (.inl (r,.inl .charged))) else true)
        (fun _ => true))) := by
  simp only [withCharges,Frame.subst_eval,Frame.select_eval,Sum.elim_inr,Frame.withInput_eval_inr,
    Frame.step_eval,chargeBit,StatementCircuit.Expr.eval,Frame.initial_eval,id_eq]
  cases (candidateEquiv e nEdges seed).symm i with
  | inr _ => rfl
  | inl r => by_cases h : r.2.2.val = 2 <;> simp [inherited,h,StatementCircuit.Expr.eval]

variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (src : SourceData e p bin perm positive oldSite old seed dummy first q x)
variable (out : Result e p bin perm positive oldSite old seed dummy first q x (f.eval x))

include src out in
/-- Every physical cable's stored charge is the exact geometric post-mask of the sewn pack. -/
theorem withCharges_edge (z : EdgeShape e p bin perm) :
    (withCharges e B nSites nEdges w seed f).eval x (.inr (edgeRows e p bin perm old seed.toEmbedding z)) =
      postMask p bin perm e positive q z := by
  have present : f.eval x (.inr (edgeRows e p bin perm old seed.toEmbedding z)) = true := (out.occupied _).mpr ⟨z,rfl⟩
  rw [withCharges_read,present,Bool.true_and]
  rcases z with (u | u) | c | ⟨a,v⟩
  · let r : Serializer.Row nEdges D := (old u.val.1,u.val.2,0)
    have hz : edgeRows e p bin perm old seed.toEmbedding (.inl (.inl u)) = candidateEquiv e nEdges seed (.inl r) :=
      (hook_candidate e p bin perm old seed.toEmbedding u).1.trans (candidateEquiv_old e nEdges seed r).symm
    rw [hz,Equiv.symm_apply_apply]
    rfl
  · let r : Serializer.Row nEdges D := (old u.val.1,u.val.2,1)
    have hz : edgeRows e p bin perm old seed.toEmbedding (.inl (.inr u)) = candidateEquiv e nEdges seed (.inl r) :=
      (hook_candidate e p bin perm old seed.toEmbedding u).2.trans (candidateEquiv_old e nEdges seed r).symm
    rw [hz,Equiv.symm_apply_apply]
    rfl
  · let r : Serializer.Row nEdges D := (old c.val.1,c.val.2,2)
    have hz : edgeRows e p bin perm old seed.toEmbedding (.inr (.inl c)) = candidateEquiv e nEdges seed (.inl r) :=
      (retained_candidate e p bin perm old seed.toEmbedding c).trans (candidateEquiv_old e nEdges seed r).symm
    rw [hz,Equiv.symm_apply_apply]
    exact ((src.directory r).flags c.val.1 rfl).1
  · rw [← candidateEquiv_bank e p bin perm old seed a v,Equiv.symm_apply_apply]
    rfl

include out in
/-- Every reserved hole is inactive, independently of its stale inherited charge word. -/
theorem withCharges_hole (i : Fin (edgeCapacity e nEdges nSeeds)) (hi : i ∉ Set.range (edgeRows e p bin perm old seed.toEmbedding)) :
    (withCharges e B nSites nEdges w seed f).eval x (.inr i) = false := by
  have hn : f.eval x (.inr i) = false := Bool.not_eq_true _ |>.mp ((out.occupied i).not.mpr hi)
  rw [withCharges_read,hn,Bool.false_and]

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicEndpointSegmentInput
section
/-! # Wiring a complete successor table into the next segment classifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing StaticRows CombiningStep VPVNP.VerifierNetwork

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] (B : Type*) [Fintype B]
variable (nSites nEdges w : ℕ) {nSeeds : ℕ} (seed : A ≃ Fin nSeeds)
variable (f : Frame (Source e B A nSites nEdges nSeeds w) (Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w))

/-- Select the designated charge and the complete public cable/site table in the exact
input order used by the next epoch's geometric classifier. -/
noncomputable def segmentInput : Frame (Source e B A nSites nEdges nSeeds w)
    (PublicSegments.Raw B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w w) :=
  (withCharges e B nSites nEdges w seed f).select (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl))

/-- The reader costs at most three additional gates per public cable candidate. -/
theorem segmentInput_size : (segmentInput e B nSites nEdges w seed f).size ≤ f.size + 3*edgeCapacity e nEdges nSeeds := by
  rw [segmentInput,Frame.select_size]
  exact withCharges_size e B nSites nEdges w seed f

variable (x : Source e B A nSites nEdges nSeeds w → Bool)

/-- Both the full site payload and the sparse cable fields pass through the selection. -/
theorem segmentInput_table (i : Inputs B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w w) :
    (segmentInput e B nSites nEdges w seed f).eval x (.inr i) = f.eval x (.inl i) :=
  (Frame.select_eval ..).trans (withCharges_table e B nSites nEdges w seed f x (.inl i))

variable [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (src : SourceData e p bin perm positive oldSite old seed dummy first q x)
variable (out : Result e p bin perm positive oldSite old seed dummy first q x (f.eval x))

include out in
/-- The actual successor pointers and widths satisfy the next endpoint join's representation predicate. -/
theorem segmentInput_rows :
    PublicEndpoints.Represents (output e p bin perm positive first q).layout (siteRows e p oldSite seed.toEmbedding)
      (outputRows e p bin perm positive first q old seed.toEmbedding) dummy
      ((segmentInput e B nSites nEdges w seed f).eval x ∘ Sum.inr) := by
  have fields : (segmentInput e B nSites nEdges w seed f).eval x ∘ Sum.inr = f.eval x ∘ Sum.inl :=
    funext (segmentInput_table e B nSites nEdges w seed f x)
  rw [fields]
  exact out.rows

include out in
/-- A public successor site carries exactly the payload supplied by the preceding site circuit. -/
theorem segmentInput_site (s : Fin (siteCapacity e nSites nSeeds)) (j : B) :
    (segmentInput e B nSites nEdges w seed f).eval x (.inr (.inl (s,j))) = x (.inl (s,j)) :=
  (segmentInput_table e B nSites nEdges w seed f x _).trans (out.sites _)

include src out in
/-- The geometric classifier receives the actual post-mask at every occupied cable name. -/
theorem segmentInput_charge (z : EdgeShape e p bin perm) :
    (segmentInput e B nSites nEdges w seed f).eval x (.inl (edgeRows e p bin perm old seed.toEmbedding z)) =
      postMask p bin perm e positive q z :=
  (Frame.select_eval ..).trans (withCharges_edge e B nSites nEdges w seed f x p bin perm positive oldSite old dummy first q src out z)

include out in
/-- Unused physical row numbers arrive at the geometric classifier with a false charge. -/
theorem segmentInput_hole (i : Fin (edgeCapacity e nEdges nSeeds)) (hi : i ∉ Set.range (edgeRows e p bin perm old seed.toEmbedding)) :
    (segmentInput e B nSites nEdges w seed f).eval x (.inl i) = false :=
  (Frame.select_eval ..).trans (withCharges_hole e B nSites nEdges w seed f x p bin perm positive oldSite old dummy first q out i hi)

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancy
section
/-! # Physical occupancy alongside the successor segment table

A live interval can have width zero and a retained cable can have its charge cleared.
The old-cable directory therefore needs the successor serializer's separate occupancy bit.
The same charge computation supplies both this directory and the geometric classifier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints.Successor

open Crossing StaticRows CombiningStep VPVNP.VerifierNetwork

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] (B : Type*) [Fintype B]
variable (nSites nEdges w : ℕ) {nSeeds : ℕ} (seed : A ≃ Fin nSeeds)
variable (f : Frame (Source e B A nSites nEdges nSeeds w)
  (Next B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w))

/-- The geometric segment table together with one independent presence bit per public cable. -/
noncomputable def occupiedSegmentInput : Frame (Source e B A nSites nEdges nSeeds w)
    (Fin (edgeCapacity e nEdges nSeeds) ⊕
      PublicSegments.Raw B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) w w) :=
  (withCharges e B nSites nEdges w seed f).select
    (Sum.elim (Sum.inl ∘ Sum.inr) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl)))

/-- Keeping the occupancy wires uses the same gates as producing the segment table alone. -/
theorem occupiedSegmentInput_size :
    (occupiedSegmentInput e B nSites nEdges w seed f).size =
      (segmentInput e B nSites nEdges w seed f).size := by
  simp only [occupiedSegmentInput,segmentInput,Frame.select_size]

variable (x : Source e B A nSites nEdges nSeeds w → Bool)

/-- Dropping the presence wires recovers the existing next-epoch reader on every input. -/
theorem occupiedSegmentInput_raw :
    (occupiedSegmentInput e B nSites nEdges w seed f).eval x ∘ Sum.inr =
      (segmentInput e B nSites nEdges w seed f).eval x := by
  funext j
  simp only [Function.comp_apply,occupiedSegmentInput,segmentInput,Frame.select_eval,Sum.elim_inr]

/-- The presence wire is the exact output of the successor serializer. -/
theorem occupiedSegmentInput_flag (i : Fin (edgeCapacity e nEdges nSeeds)) :
    (occupiedSegmentInput e B nSites nEdges w seed f).eval x (.inl i) = f.eval x (.inr i) :=
  (Frame.select_eval ..).trans (withCharges_table e B nSites nEdges w seed f x (.inr i))

variable [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (oldSite : p.layout.Site ↪ Fin nSites)
variable (old : p.layout.Edge ↪ Fin nEdges)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
variable (first : Fin D × Bool) (q : Counts e p bin perm)

/-- Presence is equivalent to having a cable in the actual sewn layout, for all widths. -/
theorem occupiedSegmentInput_occupied
    (out : Result e p bin perm positive oldSite old seed dummy first q x (f.eval x))
    (i : Fin (edgeCapacity e nEdges nSeeds)) :
    (occupiedSegmentInput e B nSites nEdges w seed f).eval x (.inl i) = true ↔
      i ∈ Set.range (outputRows e p bin perm positive first q old seed.toEmbedding) := by
  rw [occupiedSegmentInput_flag]
  exact out.occupied i

end Shortening.PublicEndpoints.Successor

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckMean
section
/-!
# Computing the cleared bin means for finite motion candidates

The previous numerator is carried in the mean bank. Each update appends one
weighted dot product over candidates and physical tiles. The extra lane for
the previous numerator permits the same circuit to add it without reading
earlier packs again.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckMean

open PackedDeckCandidate PackedDeckScore ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin

variable {B G : Type*} [Fintype B] [Fintype G] {m w : ℕ}

/-- Previous bin numerator plus this pack's exact contribution. -/
def nextNumerator (pnum : Fin m → ℕ) (x : Input B G m w → Bool) (b : B) : ℕ :=
  meanNumerator x b + weighted pnum (fun c => inputCounts x (some c)) b

/-- Per-bin cost, with a single lane for each pair of candidate and tile,
and one additional lane for the previous numerator. -/
def meanCost (G : Type*) [Fintype G] (m w C e : ℕ) : ℕ :=
  let I := Option (Fin m × G)
  Fintype.card I * (2*w) +
    (1 + Fintype.card I * (C*(w+1)^e) + queryCost (batchBits I Unit) 0 (sumBits I (2*w)))

/-- Sorting contributes a logarithmic-width polynomial per physical lane.
The estimate also covers the empty candidate list. -/
theorem meanCost_le (G : Type*) [Fintype G] (m w C e : ℕ) :
    let n := m * Fintype.card G + 1
    let b := Nat.clog 2 (n+1)
    meanCost G m w C e ≤ n*(2*w) + (1+n*(C*(w+1)^e)+2400*(n+1)*(b+w+1)^3) := by
  let I := Option (Fin m × G)
  let n := m * Fintype.card G + 1
  let b := Nat.clog 2 (n+1)
  have hn : Fintype.card I = n := by simp [I,n]
  have hb : batchBits I Unit = b := by simp [batchBits,hn,b]
  have hw : sumBits I (2*w) = 2*w+b := by simp [sumBits,hn,b]
  have hp : 2^b ≤ 2*(n+1) := by
    have hs := PackedHistogram.layout_size I Unit (by simp)
    simpa [b, hn] using hs.le
  have h₁ : b + 0 + (2*w+b) + 1 ≤ 2*(b+w+1) := by omega
  have hquery := (queryCost_le b 0 (2*w+b)).trans
    (Nat.mul_le_mul hp (Nat.mul_le_mul_left 150 (Nat.pow_le_pow_left h₁ 3)))
  have he : queryCost b 0 (2*w+b) ≤ 2400*(n+1)*(b+w+1)^3 := by
    exact hquery.trans_eq (by ring)
  change Fintype.card I*(2*w) + (1+Fintype.card I*(C*(w+1)^e)+
    queryCost (batchBits I Unit) 0 (sumBits I (2*w))) ≤ _
  rw [hn,hb,hw]
  exact Nat.add_le_add_left (Nat.add_le_add_left he _) _

/-- Compute all updated bin numerators simultaneously. The word width is
shared with the finite-candidate score and sufficient final range implies
exact output for each bin. -/
theorem numeratorFrames :
    ∃ C e : ℕ, ∀ (B G : Type*) [Fintype B] [Fintype G] (m w : ℕ) (_ : 0 < w)
      (pnum : Fin m → ℕ) (_ : ∀ c, pnum c < 2^w),
      ∃ f : Frame (Input B G m w) (B × Fin w), f.size ≤ 1 + Fintype.card B * meanCost G m w C e ∧
        ∀ (x : Input B G m w → Bool) (b : B),
          value (fun j => f.eval x (b,j)) = nextNumerator pnum x b % 2^w := by
  obtain ⟨C,e,makeDot⟩ := dotFrames
  refine ⟨C,e,?_⟩
  intro B G instB instG m w hw pnum hp
  let I := Option (Fin m × G)
  let weight : I → Fin (2^w)
    | none => ⟨1,one_lt_pow₀ (by decide) (by omega)⟩
    | some p => ⟨pnum p.1,hp p.1⟩
  let raw (b : B) : I → Fin w → Input B G m w
    | none, j => .inr (b,j)
    | some p, j => .inl (some p.1,b,p.2,j)
  let pin (b : B) (z : I × (Fin w ⊕ Fin w)) : Expr (Input B G m w) :=
    z.2.elim (fun j => .const ((numberWords w).symm (weight z.1) j)) (fun j => .input (raw b z.1 j))
  let pins (b : B) := (Frame.initial id).step (pin b)
  obtain ⟨dot,hs,heval⟩ := makeDot I w
  have hwidth : w ≤ sumBits I (2*w) := by dsimp [sumBits]; omega
  let one (b : B) := Word.trim hwidth (dot.subst (pins b))
  have hpin (b : B) : (pins b).size ≤ Fintype.card I*(2*w) := by
    have h := Frame.step_size_le (Frame.initial id) (pin b) 1 (fun p => by rcases p with ⟨i,j|j⟩ <;> rfl)
    simpa [pins,two_mul] using h
  have hsize (b : B) : (one b).size ≤ meanCost G m w C e := by
    simpa only [one,Word.trim,Frame.select_size,Frame.subst_size,meanCost] using Nat.add_le_add (hpin b) hs
  have hval (x : Input B G m w → Bool) (b : B) :
      value ((one b).eval x) = nextNumerator pnum x b % 2^w := by
    rw [show value ((one b).eval x) = value ((dot.subst (pins b)).eval x) % 2^w from Word.trim_value ..]
    have hd : (dot.subst (pins b)).eval x = dot.eval ((pins b).eval x) :=
      funext (Frame.subst_eval dot (pins b) x)
    rw [hd,heval]
    have hleft (i : I) : (fun j => (pins b).eval x (i,Sum.inl j)) = (numberWords w).symm (weight i) := by
      funext j; simp [pins,pin,StatementCircuit.Expr.eval]
    have hright (i : I) : (fun j => (pins b).eval x (i,Sum.inr j)) = x ∘ raw b i := by
      funext j; simp [pins,pin,StatementCircuit.Expr.eval]
    simp_rw [hleft,value_encode,hright]
    congr 1
    rw [Fintype.sum_option,Fintype.sum_prod_type]
    simp only [weight,raw,one_mul,nextNumerator,weighted,Finset.mul_sum,inputCounts,meanNumerator,Function.comp_def]
  obtain ⟨all,ha,hal⟩ := Crossing.exists_parallelFrames (out := fun _ : B => Fin w) one
  let f := all.select fun p : B × Fin w => ⟨p.1,p.2⟩
  refine ⟨f,?_,?_⟩
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hsize b)
    simpa [f] using ha.trans (Nat.add_le_add_left h 1)
  · intro x b
    have hrow : (fun j => f.eval x (b,j)) = (one b).eval x := by funext j; simp [f,hal]
    rw [hrow,hval]

/-- Retain the physical count banks and replace the old numerator by the
updated one. The finite-candidate comparison accepts this output directly. -/
theorem updateFrames :
    ∃ C e : ℕ, ∀ (B G : Type*) [Fintype B] [Fintype G] (m w : ℕ) (_ : 0 < w)
      (pnum : Fin m → ℕ) (_ : ∀ c, pnum c < 2^w),
      ∃ f : Frame (Input B G m w) (Input B G m w), f.size ≤ 1 + Fintype.card B * meanCost G m w C e ∧
        (∀ x j, f.eval x (.inl j) = x (.inl j)) ∧
        ∀ x b, nextNumerator pnum x b < 2^w → meanNumerator (f.eval x) b = nextNumerator pnum x b := by
  obtain ⟨C,e,h⟩ := numeratorFrames
  refine ⟨C,e,?_⟩
  intro B G instB instG m w hw pnum hp
  obtain ⟨f,hs,hval⟩ := h B G m w hw pnum hp
  let out := f.withInput.select (Sum.elim (fun j => .inl (.inl j)) Sum.inr)
  refine ⟨out,by simpa [out] using hs,fun _ _ => by simp [out],?_⟩
  intro x b hb
  have he : (fun j => out.eval x (.inr (b,j))) = (fun j => f.eval x (b,j)) := by funext j; simp [out]
  rw [meanNumerator,he,hval,Nat.mod_eq_of_lt hb]

end PackedDeckMean

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckCandidateScore
section
/-! # Computing the entire score of each finite candidate before any digit is chosen -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open PackedDeckScore ParseBatchSort VPVNP.VerifierNetwork

variable {B G : Type*} [Fintype B] [Fintype G] {m w : ℕ}

/-- Scalar formula applied to the four computed moments in one bin. -/
def scalar (D n : ℕ) : Bool → Word.Formula (Fin 4)
  | false => .add (.mul (.num (D*n)) (.var 3)) (.mul (.mul (.num (2*D)) (.var 1)) (.var 2))
  | true => .mul (.mul (.num (2*n)) (.var 0)) (.var 2)

/-- Per-bin positive or negative score before reducing to the working width. -/
def charge (D : ℕ) (x : Input B G m w → Bool) (i : Fin m) (neg : Bool) (t : B) : ℕ :=
  (scalar D (Fintype.card G) neg).eval (moment x i t)

private theorem scalar_nodes (D n : ℕ) (neg : Bool) : (scalar D n neg).nodes ≤ 9 := by
  cases neg <;> simp [scalar, Word.Formula.nodes]

/-- Gates per bin and channel, including all moment computations. -/
def scalarCost (G : Type*) [Fintype G] (w C e M z : ℕ) :=
  momentCost G w C e + 9*(M*(w+1)^z+w*(16*w+22)+1)

/-- All scalar charge circuits use the same constants, independent of the group and candidate list. -/
theorem scalarFrames :
    ∃ C e M z : ℕ, ∀ (B : Type*) (G : Type*) [Fintype B] [Fintype G] (m w D : ℕ)
      (i : Fin m) (neg : Bool) (t : B),
      ∃ f : Frame (Input B G m w) (Fin w), f.size ≤ scalarCost G w C e M z ∧
        ∀ x, value (f.eval x) = charge D x i neg t % 2^w := by
  obtain ⟨C,e,hfields⟩ := exists_moments
  obtain ⟨M,z,hmul⟩ := StackFrame.multiplicationFrames
  refine ⟨C,e,M,z,?_⟩
  intro B G instB instG m w D i neg t
  obtain ⟨fields,hf,he⟩ := hfields B G m w i t
  obtain ⟨mul,hs,hm⟩ := hmul w
  let p := scalar D (Fintype.card G) neg
  refine ⟨(p.compile mul).subst fields, ?_, ?_⟩
  · rw [Frame.subst_size]
    apply Nat.add_le_add hf
    apply (p.compile_size mul).trans
    apply Nat.mul_le_mul (scalar_nodes ..)
    omega
  · intro x
    have hw : ((p.compile mul).subst fields).eval x = (p.compile mul).eval (fields.eval x) :=
      funext fun j => Frame.subst_eval _ _ _ _
    rw [hw, p.compile_value _ hm]
    have hfield : (fun l => value (fun j => fields.eval x (l,j))) = fun l => moment x i t l % 2^w :=
      funext (he x)
    rw [hfield, p.eval_mod]
    rfl

/-- Cost of aggregating one signed score channel over all relative bins. -/
def channelCost (B G : Type*) [Fintype B] [Fintype G] (w C e M z : ℕ) :=
  1 + Fintype.card B*scalarCost G w C e M z + queryCost (batchBits B Unit) 0 (sumBits B w)

/-- The accumulated wide channels give the two exact integer numerators. -/
theorem scoreFrames :
    ∃ C e M z : ℕ, ∀ (B : Type*) (G : Type*) [Fintype B] [Fintype G] (m w D : ℕ),
      ∃ f : Frame (Input B G m w) (ScorePin m (sumBits B w)),
        f.size ≤ 1 + m*2*channelCost B G w C e M z ∧
        ∀ x, (∀ i neg t, charge D x i neg t < 2^w) →
          ∀ i neg, channel (f.eval x) i neg =
            if neg then negative (meanNumerator x) (inputCounts x (some i))
            else positive D (inputCounts x none) (inputCounts x (some i)) := by
  obtain ⟨C,e,M,z,h⟩ := scalarFrames
  refine ⟨C,e,M,z,?_⟩
  intro B G instB instG m w D
  choose sf hsize he using h B G m w D
  have per (ij : Fin m × Bool) := Crossing.exists_parallelFrames (out := fun _ : B => Fin w) (sf ij.1 ij.2)
  choose terms ht hb using per
  let out (ij : Fin m × Bool) :=
    (sumFrame B w).subst ((terms ij).select (fun tj : B × Fin w => ⟨tj.1,tj.2⟩))
  obtain ⟨all,ha,hval⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin m × Bool => Fin (sumBits B w)) out
  let names (p : ScorePin m (sumBits B w)) : Σ _ : Fin m × Bool, Fin (sumBits B w) := ⟨(p.1,p.2.1),p.2.2⟩
  refine ⟨all.select names, ?_, ?_⟩
  · have hc (ij : Fin m × Bool) : (out ij).size ≤ channelCost B G w C e M z := by
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hsize ij.1 ij.2 t)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at hh
      simp only [out, Frame.subst_size, Frame.select_size, channelCost]
      exact Nat.add_le_add ((ht ij).trans (Nat.add_le_add_left hh 1)) (sumFrame_size ..)
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun ij _ => hc ij)
    simpa only [Frame.select_size, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_id] using ha.trans (Nat.add_le_add_left hh 1)
  · intro x fits i neg
    let y := ((terms (i,neg)).select (fun tj : B × Fin w => ⟨tj.1,tj.2⟩)).eval x
    have hs : channel ((all.select names).eval x) i neg = value ((sumFrame B w).eval y) := by
      apply congrArg value
      funext j
      simp only [Frame.select_eval, names, hval, out, Frame.subst_eval, y]
    have hy (t : B) : value (fun j => y (t,j)) = charge D x i neg t := by
      have hh := he i neg t x
      rw [Nat.mod_eq_of_lt (fits i neg t)] at hh
      simpa only [y, Frame.select_eval, hb] using hh
    rw [hs, sumFrame_value]
    simp only [hy]
    cases neg <;> rfl

/-- A full deterministic finite-candidate comparison chooses the first minimum of the exact
unconditioned rational increment, including the candidate-dependent squared norm. -/
theorem exists_choice :
    ∃ C e M z : ℕ, ∀ (B : Type*) (G : Type*) [Fintype B] [Fintype G] [Group G]
      (m w D : ℕ) (_ : 0 < D),
      ∃ f : Frame (Input B G m w) (Fin m),
        f.size ≤ 1 + m*2*channelCost B G w C e M z +
          m*m*(sumBits B w+1)*(16*(sumBits B w+1)+22) + m*((15*(sumBits B w+1)+3)*m+1) ∧
        ∀ x (base mean : B → ℚ), (∀ t, (D:ℚ)*(base t+mean t) = meanNumerator x t) →
          (∀ i neg t, charge D x i neg t < 2^w) →
          ∀ i, f.eval x i = true ↔ (List.finRange m).argmin
            (fun l => uniformScore (inputCounts x none) (inputCounts x (some l)) base mean) = some i := by
  obtain ⟨C,e,M,z,h⟩ := scoreFrames
  refine ⟨C,e,M,z,?_⟩
  intro B G instB instG groupG m w D hd
  obtain ⟨f,hf,he⟩ := h B G m w D
  refine ⟨(compare m (sumBits B w)).subst f, ?_, ?_⟩
  · rw [Frame.subst_size]
    simpa only [Nat.add_assoc] using Nat.add_le_add hf (compare_size m (sumBits B w))
  · intro x base mean ht fits i
    rw [Frame.subst_eval]
    apply compare_eval
    intro j l
    simp only [he x fits, ite_false, ite_true, Bool.false_eq_true]
    exact (score_le_iff D hd (meanNumerator x) (inputCounts x none) (inputCounts x (some j))
      (inputCounts x (some l)) base mean ht).symm

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0331
section


-- SOURCE OAI.Computability.BorderVNP.PackedBankBoxOrdinal
section
/-! # Stable box numbers inside a merged cell

A site contributes its one-copy box list once, independently of the number of
invocations. A stable same-owner scan of these list lengths gives the site's
first box number in the cell packet. Both inherited lists and empty sites use
the same allocation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankBoxOrdinal

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped BigOperators

variable {s k w : ℕ} {α : Type*}

def entries (owner : Fin s → ℕ) (boxes : Fin s → List α) (cell : ℕ) :=
  List.ofFn fun i => if owner i = cell then boxes i else []

/-- One cell's merged box table in increasing public site-row order. -/
def table (owner : Fin s → ℕ) (boxes : Fin s → List α) (cell : ℕ) : List α :=
  (entries owner boxes cell).flatten

/-- The first merged ordinal reserved for a site. -/
def base (owner count : Fin s → ℕ) (v : Fin s) : ℕ :=
  ∑ i, if owner i = owner v ∧ i < v then count i else 0

/-- The stable table is the concatenation of the sites owned by this cell. -/
theorem table_eq_filtered (owner : Fin s → ℕ) (boxes : Fin s → List α) (cell : ℕ) :
    table owner boxes cell = ((List.finRange s).filter fun i => owner i = cell).flatMap boxes := by
  unfold table entries
  rw [List.ofFn_eq_map]
  generalize List.finRange s = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases he : owner i = cell <;> simp [he,ih]

/-- The directory's public count includes all local list entries, even unused ones. -/
theorem table_length (owner : Fin s → ℕ) (boxes : Fin s → List α) (cell : ℕ) :
    (table owner boxes cell).length = ∑ i, if owner i = cell then (boxes i).length else 0 := by
  simp only [table,entries,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  apply Finset.sum_congr rfl
  intro i _
  split <;> rfl

theorem before_length (owner : Fin s → ℕ) (boxes : Fin s → List α) (v : Fin s) :
    ((entries owner boxes (owner v)).take v.val).flatten.length =
      base owner (fun i => (boxes i).length) v := by
  rw [entries,List.length_flatten,List.map_take,List.map_ofFn,List.sum_take_ofFn,Finset.sum_filter,base]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i < v <;> by_cases he : owner i = owner v <;> simp [h,he]

theorem split_table (owner : Fin s → ℕ) (boxes : Fin s → List α) (v : Fin s) :
    let rows := entries owner boxes (owner v)
    table owner boxes (owner v) = (rows.take v.val).flatten ++
      (boxes v ++ (rows.drop (v.val+1)).flatten) := by
  intro rows
  have h : v.val < rows.length := by simp [rows,entries]
  have hv : rows[v.val] = boxes v := by simp [rows,entries]
  rw [← hv,← List.flatten_cons,← List.drop_eq_getElem_cons h,← List.flatten_append,List.take_append_drop]
  rfl

/-- Every local ordinal, relocated by the site prefix, lies in the merged table. -/
theorem index_lt (owner : Fin s → ℕ) (boxes : Fin s → List α) (v : Fin s) (j : Fin (boxes v).length) :
    base owner (fun i => (boxes i).length) v + j.val < (table owner boxes (owner v)).length := by
  rw [split_table,List.length_append,List.length_append,← before_length]
  have := j.isLt
  omega

/-- Reading the relocated number in the cell retrieves exactly the site's original entry. -/
theorem table_get (owner : Fin s → ℕ) (boxes : Fin s → List α) (v : Fin s) (j : Fin (boxes v).length) :
    (table owner boxes (owner v))[base owner (fun i => (boxes i).length) v + j.val]? =
      some ((boxes v).get j) := by
  rw [split_table,← before_length,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_append_left j.isLt]
  exact getElem?_pos (boxes v) j.val j.isLt

/-- Input bit rows carry the owning cell and the number of one-copy box entries. -/
abbrev Input (s k w : ℕ) := Fin s × (Fin k ⊕ Fin w)

def slot (s : ℕ) : Fin s ↪ Fin (2^Nat.clog 2 s) :=
  Fin.castLEEmb (Nat.le_pow_clog (by decide) _)

def pad (u : Stable.Input (Nat.clog 2 s) k w) : Input s k w ⊕ Unit :=
  if h : u.1.val < s then .inl (⟨u.1.val,h⟩,u.2) else .inr ()

noncomputable def source (s k w : ℕ) : Frame (Input s k w) (Stable.Input (Nat.clog 2 s) k w) :=
  (((Frame.initial id).step (fun _ : Unit => .const false)).withInput).select pad

/-- Public Boolean circuit returning a base box number at each real site row. -/
noncomputable def frame (s k w : ℕ) : Frame (Input s k w) (Fin s × Fin w) :=
  ((Stable.frame (Nat.clog 2 s) k w).subst (source s k w)).select fun ij => (slot s ij.1,ij.2)

/-- Stable-sort and scan gates per padded site. -/
def laneCost (b k w : ℕ) : ℕ :=
  ((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + w*(60*k+40*w+63) + b^2*(24*(w+b)+1)

/-- The number of gates is linear in sites times a polynomial in the binary word widths. -/
theorem frame_size (s k w : ℕ) :
    (frame s k w).size ≤ 2 + 2*(s+1)*laneCost (Nat.clog 2 s) k w := by
  have h := Frame.step_size_le (Frame.initial (id : Input s k w → _)) (fun _ : Unit => .const false) 1 (fun _ => le_rfl)
  have hs : (source s k w).size ≤ 1 := by simpa [source] using h
  have hp : 2^Nat.clog 2 s ≤ 2*(s+1) := by
    by_cases hn : s = 0
    · simp [hn]
    · have hlt := layout_size (Fin s) (Fin 0) (by simpa using Nat.pos_of_ne_zero hn)
      simp only [Fintype.card_fin,Nat.add_zero] at hlt
      omega
  have hf : (Stable.frame (Nat.clog 2 s) k w).size ≤ 1 + 2^Nat.clog 2 s*laneCost (Nat.clog 2 s) k w :=
    Stable.frame_size _ _ _
  simp only [frame,Frame.select_size,Frame.subst_size]
  have hm := Nat.mul_le_mul_right (laneCost (Nat.clog 2 s) k w) hp
  omega

/-- Decoded owner word of one real input row. -/
def ownerWord (x : Input s k w → Bool) (i : Fin s) := value fun j => x (i,.inl j)

/-- Decoded one-copy box count, independent of the multiplicity of the local tensor. -/
def countWord (x : Input s k w → Bool) (i : Fin s) := value fun j => x (i,.inr j)

private theorem source_key (x : Input s k w → Bool) (i : Fin s) :
    Stable.key ((source s k w).eval x) (slot s i) = ownerWord x i := by
  simp [Stable.key,source,slot,pad,ownerWord,i.isLt]

private theorem source_count (x : Input s k w → Bool) (i : Fin s) :
    Stable.weight ((source s k w).eval x) (slot s i) = countWord x i := by
  simp [Stable.weight,source,slot,pad,countWord,i.isLt]

private theorem selected_sum (x : Input s k w → Bool) (pick : Fin (2^Nat.clog 2 s) → Prop) [DecidablePred pick] :
    (∑ i, if pick i then Stable.weight ((source s k w).eval x) i else 0) =
      ∑ u, if pick (slot s u) then countWord x u else 0 := by
  symm
  apply Fintype.sum_of_injective (slot s) (slot s).injective
  · intro i hi
    have hn : ¬ i.val < s := fun h => hi ⟨⟨i.val,h⟩,Fin.ext rfl⟩
    have hzero : ∀ a, value (fun _ : Fin a => false) = 0 := by
      intro a
      induction a with
      | zero => rfl
      | succ a ih => simp [value,ih]
    simp [Stable.weight,source,pad,hn,StatementCircuit.Expr.eval,hzero]
  · intro u
    rw [source_count]

/-- Two stable sorts and a segmented scan give the first ordinal of each input site. -/
theorem frame_value (x : Input s k w → Bool)
    (fits : ∀ c, (∑ i, if ownerWord x i = c then countWord x i else 0) < 2^w) (v : Fin s) :
    value (fun j => (frame s k w).eval x (v,j)) = base (ownerWord x) (countWord x) v := by
  let y := (source s k w).eval x
  have hfit (c : ℕ) : bucket (Stable.key y) (Stable.weight y) c < 2^w := by
    unfold bucket
    rw [selected_sum x (fun i => Stable.key y i = c)]
    simpa only [y,source_key] using fits c
  simp only [frame,Frame.select_eval,Frame.subst_eval]
  rw [Stable.frame_value y hfit,selected_sum x (fun i => Stable.key y i = Stable.key y (slot s v) ∧ i < slot s v)]
  simp only [y,source_key]
  rfl

/-- The actual public frame's number selects the intended box in the merged packet. -/
theorem frame_getD (x : Input s k w → Bool) (owner : Fin s → ℕ) (boxes : Fin s → List α)
    (ho : ∀ i, ownerWord x i = owner i) (hc : ∀ i, countWord x i = (boxes i).length)
    (room : ∀ c, (table owner boxes c).length < 2^w) (v : Fin s) (j : Fin (boxes v).length) (d : α) :
    (table owner boxes (owner v)).getD (value (fun b => (frame s k w).eval x (v,b)) + j.val) d =
      (boxes v).get j := by
  have hfit (c : ℕ) : (∑ i, if ownerWord x i = c then countWord x i else 0) < 2^w := by
    simpa only [ho,hc,table_length] using room c
  rw [frame_value x hfit,funext ho,funext hc,List.getD_eq_getElem?_getD,table_get,Option.getD_some]

end Packing.BankBoxOrdinal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellDirectoryRetained
section
/-! # Retaining a site's private records through box-table relocation

New hook records follow the retained records at an old site. Rebasing an old box
ordinal preserves the lookup of its one-copy factors in the new cell. The proof
keeps the sparse syntax and the expanded multiplicities as separate counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Directory

theorem recordNodes_append (a b : List Record) :
    recordNodes (a++b) = recordNodes a+recordNodes b := by simp [recordNodes]; omega

theorem tableNodes_append (a b : List (List Factor)) :
    tableNodes (a++b) = tableNodes a+tableNodes b := by simp [tableNodes]; omega

theorem blockNodes_append (a b : List BoxBlock) :
    blockNodes (a++b) = blockNodes a+blockNodes b := by simp [blockNodes]

theorem resolvedRows_append (table : List (List Factor)) (a b : List Record) :
    resolvedRows table (a++b) = resolvedRows table a++resolvedRows table b := List.filterMap_append

private theorem recordNodes_rebase (rs : List Record) (base : ℕ) :
    recordNodes (rs.map (Record.rebaseBox base)) = recordNodes rs := by
  simp only [recordNodes,List.length_map,List.map_map,Function.comp_def,Record.rebaseBox_guardMassBound]

/-- Complete accounting of the old site's retained rows followed by its new public rows.
The first factor-lookup hypothesis is a valid local box reference. The second is the
actual ordinal guarantee of the stable owner sort. -/
theorem retained_charges (old : Directory) (table : List (List Factor)) (offset : ℕ)
    (extra : List Record) (h : ∀ r ∈ old.records, r.BoxRefFits old.boxes.length)
    (get : ∀ i < old.boxes.length, table.getD (offset+i) [] = old.boxes.getD i []) :
    let rs := old.records.map (Record.rebaseBox offset) ++ extra
    let fresh := resolvedRows table extra
    recordNodes rs = recordNodes old.records + recordNodes extra ∧
      blockNodes (resolvedRows table rs) = blockNodes old.blocks + blockNodes fresh ∧
      ((resolvedRows table rs).map fun b => b.copies*b.factors.length).sum =
        old.visitCount + (fresh.map fun b => b.copies*b.factors.length).sum := by
  dsimp only
  have eqn : resolvedRows table (old.records.map (Record.rebaseBox offset)) = old.blocks :=
    old.blocks_rebaseBoxes_of_getD table offset h get
  rw [recordNodes_append,recordNodes_rebase,resolvedRows_append,eqn,blockNodes_append,List.map_append,List.sum_append]
  exact ⟨rfl,rfl,rfl⟩

/-- A stable sort by physical owner supplies the exact prefix base and factor lookup
needed by each retained old site. -/
theorem retained_sorted {s : ℕ} (owner : Fin s → ℕ) (old : Fin s → Directory)
    (v : Fin s) (extra : List Record) (valid : ∀ r ∈ (old v).records, r.BoxRefFits (old v).boxes.length) :
    let boxes := fun i => (old i).boxes
    let table := Packing.BankBoxOrdinal.table owner boxes (owner v)
    let offset := Packing.BankBoxOrdinal.base owner (fun i => (boxes i).length) v
    let rs := (old v).records.map (Record.rebaseBox offset) ++ extra
    let fresh := resolvedRows table extra
    recordNodes rs = recordNodes (old v).records + recordNodes extra ∧
      blockNodes (resolvedRows table rs) = blockNodes (old v).blocks + blockNodes fresh ∧
      ((resolvedRows table rs).map fun b => b.copies*b.factors.length).sum =
        (old v).visitCount + (fresh.map fun b => b.copies*b.factors.length).sum := by
  intro boxes table offset
  apply retained_charges _ _ _ _ valid
  intro i hi
  have h := Packing.BankBoxOrdinal.table_get owner boxes v ⟨i,hi⟩
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem _ _ hi]
  rw [show table[offset+i]? = some ((old v).boxes[i]) from h]
  rfl

/-- A pure wire hook adds no factor visits, regardless of its copy and lane counts.
Its descriptor still contributes to public syntax in every occupied site. -/
theorem resolvedRows_wires (table : List (List Factor)) (rows : List Record)
    (hw : ∀ r ∈ rows, ∀ id base copies stride, r ≠ .box id base copies stride) :
    resolvedRows table rows = [] := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have hh := ih fun s hs => hw _ (.tail _ hs)
    cases r with
    | box id base c stride => exact (hw _ List.mem_cons_self _ _ _ _ rfl).elim
    | zero | equal | profile => exact hh

end CellSparse.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankRecordWords
section
/-! # Boolean public fields for the origin and terminal sparse records

The public branch supplies the number of matched blocks and one count per fixed
term. Each row's base, its padding offset, and its padding length are computed
by a fixed straight-line expression in those words. The private verifier reads
the resulting rectangles by copy and lane indices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open ParseBatchSort VPVNP.VerifierNetwork Crossing.Profile.Cell Word
open scoped Classical

/-- A selector spoke at the origin, or a selector, original, or feeder at a terminal. -/
abbrev Slice (D A : ℕ) := (Fin D × Bool) ⊕ (Unit ⊕ Unit ⊕ Fin A)

/-- Mutable address columns of a row of the fixed-stride local assignment bank. -/
inductive SliceColumn where | base | padBase | padWidth
  deriving DecidableEq

instance : Fintype SliceColumn :=
  ⟨{.base,.padBase,.padWidth},by intro c; cases c <;> simp⟩

/-- Pass-through count words, followed by the computed addresses of all sparse rows. -/
abbrev Header (D A : ℕ) := Option (Fin A) ⊕ (Slice D A × SliceColumn)

variable {D A : ℕ} (b : ℕ)

noncomputable def rank : Slice D A → ℕ
  | .inl u => (Fintype.equivFin (Fin D × Bool) u).val
  | .inr u => (Fintype.equivFin (Unit ⊕ Unit ⊕ Fin A) u).val

/-- The fixed number of lanes per copy in this physical slice. -/
def lanes : Slice D A → ℕ
  | .inl _ | .inr (.inl _) => Nat.clog 2 A
  | .inr (.inr _) => b

def countField : Slice D A → Option (Fin A)
  | .inr (.inr (.inr a)) => some a
  | _ => none

def strideScale : Slice D A → ℕ
  | .inl _ => Fintype.card (Fin D × Bool) * Nat.clog 2 A
  | .inr _ => Nat.clog 2 A + 2*b

noncomputable def code (r : Slice D A) (c : SliceColumn) : WidthExpr (Option (Fin A)) :=
  let base := PoolCircuit.scaleExpr none (rank r * strideScale b r)
  let stride := PoolCircuit.scaleExpr none (strideScale b r)
  let used := PoolCircuit.scaleExpr (countField r) (lanes b r)
  match c with
  | .base => base
  | .padBase => .binary .add base used
  | .padWidth => .binary .sub stride used

/-- Each accepted header has exactly these linear arithmetic field values. -/
noncomputable def headerWord (x : Option (Fin A) → ℕ) : Header D A → ℕ
  | .inl i => x i
  | .inr (r,c) =>
    let stride := strideScale b r * x none
    let start := rank r * stride
    let used := lanes b r * x (countField r)
    match c with
    | .base => start
    | .padBase => start + used
    | .padWidth => stride - used

noncomputable def headerExpression : Header D A → WidthExpr (Option (Fin A))
  | .inl i => .field i
  | .inr (r,c) => code b r c

private theorem expr_value (x : Option (Fin A) → ℕ) (i : Header D A) :
    (headerExpression b i).eval x = headerWord b x i := by
  rcases i with _ | ⟨r,c⟩
  · rfl
  · cases c <;> simp only [headerExpression,code,headerWord,WidthExpr.eval,PoolCircuit.scale_eval,Op.apply,Nat.mul_assoc]

/-- A bound on the end of every reserved row and its occupied prefix. -/
def HeaderFits (w : ℕ) (x : Option (Fin A) → ℕ) : Prop :=
  ∀ r : Slice D A, (rank r + 1) * (strideScale b r * x none) < 2^w ∧
    lanes b r * x (countField r) ≤ strideScale b r * x none

private theorem expr_fits {w : ℕ} (x : Option (Fin A) → ℕ) (h : ∀ i, x i < 2^w)
    (hf : HeaderFits (D := D) b w x) (i : Header D A) : (headerExpression b i).Fits w x := by
  rcases i with i | ⟨r,c⟩
  · exact h i
  · obtain ⟨hroom,hused⟩ := hf r
    rw [Nat.add_mul,Nat.one_mul] at hroom
    have hstart : rank r * strideScale b r * x none < 2^w := by rw [Nat.mul_assoc]; omega
    have hs := PoolCircuit.scale_fits w x none _ (h none) hstart
    have ht := PoolCircuit.scale_fits w x none (strideScale b r) (h none) (by omega)
    have hu := PoolCircuit.scale_fits w x (countField r) (lanes b r) (h _) (by omega)
    cases c with
    | base => exact hs
    | padBase =>
      refine ⟨hs,hu,?_⟩
      simp only [Op.apply,PoolCircuit.scale_eval,Nat.mul_assoc]
      omega
    | padWidth =>
      refine ⟨ht,hu,?_⟩
      simp only [Op.apply,PoolCircuit.scale_eval]
      omega

/-- Static size coefficient of the public word compiler for one seed. -/
noncomputable def headerNodes (D A b : ℕ) : ℕ :=
  ∑ i : Header D A, (headerExpression b i).nodes

/-- All origin and terminal record operands are emitted by one shared gate list. -/
theorem exists_headerFrame {S σ : Type*} [Fintype S] [Fintype σ] (D A b w : ℕ)
    (source : Frame σ (S × Option (Fin A) × Fin w)) :
    ∃ f : Frame σ (S × Header D A × Fin w),
      f.size ≤ source.size + 1 + Fintype.card S * (headerNodes D A b * (100*(w+1)^2)) ∧
      ∀ x s, let counts := fun i => value (fun j => source.eval x (s,i,j))
        HeaderFits (D := D) b w counts →
          ∀ i, value (fun j => f.eval x (s,i,j)) = headerWord b counts i := by
  classical
  let leaf (p : S × Header D A) := ((headerExpression b p.2).frame w).subst
    (Frame.initial (fun i : Option (Fin A) × Fin w => (p.1,i)))
  obtain ⟨joint,hs,he⟩ := Crossing.exists_parallelFrames leaf
  let pins (i : S × Header D A × Fin w) : Σ _ : S × Header D A, Fin w := ⟨(i.1,i.2.1),i.2.2⟩
  refine ⟨(joint.select pins).subst source, ?_, ?_⟩
  · have hl (p : S × Header D A) : (leaf p).size ≤ (headerExpression b p.2).nodes * (100*(w+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (headerExpression b p.2).frame_size w
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hl t)
    have htotal : (∑ p : S × Header D A, (headerExpression b p.2).nodes * (100*(w+1)^2)) =
        Fintype.card S * (headerNodes D A b * (100*(w+1)^2)) := by
      simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        Nat.cast_id,headerNodes,← Finset.sum_mul,Nat.mul_assoc]
    rw [htotal] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    exact (Nat.add_le_add_left (hs.trans (Nat.add_le_add_left hsum 1)) _).trans_eq (by omega)
  · intro x s counts hfit i
    let z := fun p : Option (Fin A) × Fin w => source.eval x (s,p)
    have hv : (fun j => ((joint.select pins).subst source).eval x (s,i,j)) = ((headerExpression b i).frame w).eval z := by
      funext j
      simp [Frame.subst_eval,pins,he,leaf,z]
      congr 1
      funext k
      simp
    rw [hv]
    exact ((headerExpression b i).frame_value w z (expr_fits b counts (fun _ => value_lt _) hfit i)).trans
      (expr_value b counts i)

/-- Numerical values of the three columns of a physical assignment-bank slice. -/
noncomputable def sliceRead {R : Type*} [Fintype R] (L : BankLayout R) (r : R) : SliceColumn → ℕ
  | .base => address L r 0
  | .padBase => address L r (active L r)
  | .padWidth => L.stride - active L r

/-- At the origin the computed columns use exactly the shared selector-bank stride. -/
theorem origin_word (j : ℕ) (p : Fin A → ℕ) (r : Fin D × Bool) (c : SliceColumn) :
    headerWord b (fun i => i.elim j p) (.inr (.inl r,c)) =
      sliceRead (originLayout (Fin D × Bool) j A) r c := by
  cases c <;> simp only [headerWord,rank,strideScale,lanes,countField,Option.elim,sliceRead,
    address,active,originStride,add_zero] <;> (try simp only [originLayout]) <;> ac_rfl

/-- For an attained histogram the terminal uses the selector and the two copies of the
matched lanes (one gathered and one distributed over the feeders). -/
theorem terminal_word (j : ℕ) (p : Fin A → ℕ) (hp : ∑ a, p a = j)
    (r : Unit ⊕ Unit ⊕ Fin A) (c : SliceColumn) :
    headerWord (D := D) b (fun i => i.elim j p) (.inr (.inr r,c)) =
      sliceRead (terminalLayout j b p) r c := by
  rcases r with _ | _ | _ <;> cases c <;>
    simp only [headerWord,rank,strideScale,lanes,countField,Option.elim,sliceRead,address,
      active,terminalStride j b p hp,add_zero] <;> (try simp only [terminalLayout,Sum.elim_inl,Sum.elim_inr]) <;> ac_rfl

/-- The arithmetic fit conditions follow from the sizes of the two allocated physical
banks and attainability of the count vector. -/
theorem headerFits_of_capacity (w j : ℕ) (p : Fin A → ℕ) (hp : ∑ a, p a = j)
    (ho : Fintype.card (Fin D × Bool) * (originLayout (Fin D × Bool) j A).stride < 2^w)
    (ht : Fintype.card (Unit ⊕ Unit ⊕ Fin A) * (terminalLayout j b p).stride < 2^w) :
    HeaderFits (D := D) b w (fun i => i.elim j p) := by
  intro r
  rcases r with u | v
  · let L := originLayout (Fin D × Bool) j A
    have hstride : strideScale b (.inl u : Slice D A) * j = L.stride := by
      rw [show L.stride = _ from originStride (P := Fin D × Bool) j A]
      dsimp [strideScale]
      ac_rfl
    change (rank (.inl u : Slice D A) + 1) * (strideScale b (.inl u : Slice D A) * j) < 2^w ∧
      Nat.clog 2 A * j ≤ strideScale b (.inl u : Slice D A) * j
    rw [hstride]
    refine ⟨(Nat.mul_le_mul_right _ (Fintype.equivFin (Fin D × Bool) u).isLt).trans_lt ho, ?_⟩
    rw [Nat.mul_comm]
    exact Finset.single_le_sum (f := fun r => L.copies r * L.lanes r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  · let L := terminalLayout j b p
    have hstride : strideScale b (.inr v : Slice D A) * j = L.stride := by
      rw [show L.stride = _ from terminalStride j b p hp]
      exact Nat.mul_comm _ _
    change (rank (.inr v : Slice D A) + 1) * (strideScale b (.inr v : Slice D A) * j) < 2^w ∧
      lanes b (.inr v : Slice D A) * (countField (.inr v : Slice D A)).elim j p ≤ strideScale b (.inr v : Slice D A) * j
    rw [hstride]
    refine ⟨(Nat.mul_le_mul_right _ (Fintype.equivFin (Unit ⊕ Unit ⊕ Fin A) v).isLt).trans_lt ht, ?_⟩
    have h := Finset.single_le_sum (f := fun r => L.copies r * L.lanes r)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    rcases v with _ | _ | _ <;> rw [Nat.mul_comm] <;> exact h

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankRecords
section
/-! # Origin and terminal descriptors assembled from the public words

The generated ports use the computed row addresses. Each row has one suffix
zero check. On the unique padded bank the whole generated list checks exactly
the local predicate of the physical network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open Crossing.Profile Crossing.Profile.Cell CellSparse
open scoped Classical

variable {D A : ℕ} (b : ℕ)

/-- Reconstruct the strided port from its publicly computed base and fixed lane count. -/
def readPort (words : Header D A → ℕ) (r : Slice D A) : Port :=
  ⟨words (.inr (r,.base)),lanes b r,1⟩

/-- The zero-padding command uses the two generated padding columns. -/
def readPadding (words : Header D A → ℕ) (r : Slice D A) : Record :=
  .zero 1 (words (.inr (r,.padWidth))) ⟨words (.inr (r,.padBase)),0,1⟩

/-- Enumerate the fixed rows of one sparse header in public template order. -/
noncomputable def allRows {R : Type*} [Fintype R] (f : R → Record) : List Record :=
  List.ofFn fun i : Fin (Fintype.card R) => f ((Fintype.equivFin R).symm i)

private theorem allRows_valid {R : Type*} [Fintype R] (f : R → Record) (P : Record → Prop) :
    (∀ t ∈ allRows f, P t) ↔ ∀ r, P (f r) := by
  simp only [allRows,List.forall_mem_ofFn_iff]
  constructor
  · intro h r
    simpa using h (Fintype.equivFin R r)
  · exact fun h i => h _

/-- The origin reads one route-free profile header and compares each selector spoke
with its reference spoke. One further row per spoke checks the bank padding. -/
noncomputable def originList (words : Header D A → ℕ) (first : Fin D × Bool) : List Record :=
  originRecords (words (.inl none)) (fun t => words (.inl (some t))) first
    (fun u => readPort b words (.inl u)) ++ allRows (fun u => readPadding words (.inl u))

/-- Each terminal needs one histogram routing record and one zero record per row. -/
noncomputable def terminalList (words : Header D A → ℕ) : List Record :=
  terminalRecord (words (.inl none)) b (fun t => words (.inl (some t))) (readPort b words (.inr (.inl ())))
    (readPort b words (.inr (.inr (.inl ())))) (fun t => readPort b words (.inr (.inr (.inr t)))) ::
      allRows (fun u => readPadding words (.inr u))

/-- The record count at an origin is independent of its matched multiplicity. -/
theorem originList_length (words : Header D A → ℕ) (first : Fin D × Bool) :
    (originList b words first).length = 1+2*Fintype.card (Fin D × Bool) := by
  simp only [originList,originRecords,allRows,List.length_append,List.length_cons,List.length_ofFn]
  omega

/-- Terminal record multiplicity depends only on the alphabet of the paid identity. -/
theorem terminalList_length (words : Header D A → ℕ) : (terminalList b words).length = A+3 := by
  simp [terminalList,allRows]; omega

variable (j : ℕ) (p : Fin A → ℕ)

/-- The compiled public words supply the exact origin ports used by the assignment layout. -/
theorem origin_port (r : Fin D × Bool) :
    readPort b (headerWord b (fun i => i.elim j p)) (.inl r) =
      (originLayout (Fin D × Bool) j A).port r := by
  unfold readPort
  rw [origin_word]
  simp [sliceRead,address,BankLayout.port,lanes,originLayout]

/-- The generated zero record constrains precisely the unused origin suffix. -/
theorem origin_padding (r : Fin D × Bool) :
    readPadding (headerWord b (fun i => i.elim j p)) (.inl r) =
      padding (originLayout (Fin D × Bool) j A) r := by
  unfold readPadding
  rw [origin_word,origin_word]
  rfl

/-- The compiled public words give the exact selector, original, and feeder ports. -/
theorem terminal_port (hp : ∑ a, p a = j) (r : Unit ⊕ Unit ⊕ Fin A) :
    readPort b (headerWord (D := D) b (fun i => i.elim j p)) (.inr r) = (terminalLayout j b p).port r := by
  unfold readPort
  rw [terminal_word b j p hp]
  rcases r with _ | _ | _ <;> simp [sliceRead,address,BankLayout.port,lanes,terminalLayout]

/-- At each terminal the two emitted words constrain precisely the unused suffix. -/
theorem terminal_padding (hp : ∑ a, p a = j) (r : Unit ⊕ Unit ⊕ Fin A) :
    readPadding (headerWord (D := D) b (fun i => i.elim j p)) (.inr r) = padding (terminalLayout j b p) r := by
  unfold readPadding
  rw [terminal_word b j p hp,terminal_word b j p hp]
  rfl

/-- The generated origin records on the padded physical bits test exactly the source
profile's common selector and attained histogram. -/
theorem originList_exact (first : Fin D × Bool) (boxes : List (List Factor))
    (s : (Fin D × Bool) → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
    let L := originLayout (Fin D × Bool) j A
    let bank := paddedBank L (fun u i k => finTwoEquiv (s u i k))
    (∀ r ∈ originList b (headerWord b (fun i => i.elim j p)) first, r.Valid boxes bank) ↔ originTest first p s := by
  intro L bank
  rw [originList,List.forall_mem_append,allRows_valid]
  have hpad (u : Fin D × Bool) : (readPadding (headerWord b (fun i => i.elim j p)) (.inl u)).Valid boxes bank := by
    rw [origin_padding]; exact padded_valid _ _ _ _
  rw [and_iff_left hpad]
  have hports : (fun u => readPort b (headerWord b (fun i => i.elim j p)) (.inl u)) = L.port :=
    funext (origin_port b j p)
  rw [hports]
  change (∀ r ∈ originRecords j p first L.port, r.Valid boxes bank) ↔ _
  rw [origin_records_iff]
  have he : (fun u => selector (A := A) (j := j) bank (L.port u)) = s := by
    funext u i k
    exact (congrArg finTwoEquiv.symm (padded_read L _ u i k)).trans (finTwoEquiv.symm_apply_apply _)
  rw [he]

/-- The generated terminal records check precisely the private order-preserving feeder
routing of the physical profile table. Every padded bit is fixed by the zero rows. -/
theorem terminalList_exact (hp : ∑ a, p a = j) (boxes : List (List Factor))
    (s : Fin j → Fin (Nat.clog 2 A) → Fin 2) (f : ∀ a, Fin (p a) → Fin b → Bool)
    (x : Fin (j*b) → Bool) :
    let L := terminalLayout j b p
    let bank := paddedBank L (terminalData p s f x)
    (∀ r ∈ terminalList b (headerWord (D := D) b (fun i => i.elim j p)), r.Valid boxes bank) ↔ terminalTest p s f x := by
  intro L bank
  rw [terminalList,List.forall_mem_cons,allRows_valid]
  have hpad (r : Unit ⊕ Unit ⊕ Fin A) :
      (readPadding (headerWord (D := D) b (fun i => i.elim j p)) (.inr r)).Valid boxes bank := by
    rw [terminal_padding b j p hp]; exact padded_valid _ _ _ _
  rw [and_iff_left hpad]
  simp only [terminal_port b j p hp]
  change profileValid bank j (L.port (.inl ())) (Nat.clog 2 A) (List.ofFn p)
    (routes A b (L.port (.inr (.inl ()))) (fun a => L.port (.inr (.inr a)))) ↔ _
  rw [terminal_record_iff]
  have hs : selector (A := A) (j := j) bank (L.port (.inl ())) = s := by
    funext i k
    exact (congrArg finTwoEquiv.symm (padded_read L _ (.inl ()) i k)).trans (finTwoEquiv.symm_apply_apply _)
  have hf : feeders (b := b) p bank (fun a => L.port (.inr (.inr a))) = f := by
    funext a i k
    exact padded_read L _ (.inr (.inr a)) i k
  have hx : external (j := j) (b := b) bank (L.port (.inr (.inl ()))) = x := by
    apply blocks.injective
    funext i k
    rw [external,Equiv.apply_symm_apply]
    exact padded_read L _ (.inr (.inl ())) i k
  rw [hs,hf,hx]

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankCharges
section
/-! # Charging the concrete seed-site directories to physical tile records

The spoke at an origin pays for its rectangular staging area. At a terminal the
incoming spoke and the outgoing compact feeders pay for the whole padded
assignment, including the original input area. A paid-term site is charged at
its own multiplicity. All charges stay at the site being tested, even for a
nonlocal cable with its other end in a different tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing Crossing.Profile.Cell Shortening Shortening.CombiningStep Shortening.SeedIntervals
  Shortening.StaticRows Finset
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Local sparse rows, including fixed ties to physical incident words. For a
paid site there is one staging equality per lane and one whole-cable tie per
incident bundle, including a zero-width bundle. Variable terminal hook rows are separate. -/
noncomputable def sparse : TemplateSite e → ℕ
  | .inl _ => 1 + 3*Fintype.card (Fin D × Bool)
  | .inr (.inl _) => (e.count+3) + (e.count+1)
  | .inr (.inr ⟨i,v⟩) =>
    let d := PaidBox.arity e i v
    d + 1 + Fintype.card (PaidBox.Bundle (e.net i) v)

/-- Bits of the actual padded origin/terminal assignment, or all allocated bits
and private factor visits of a repeated paid-term site. -/
noncomputable def volume (j : ℕ) (h : Fin e.count → ℕ) : TemplateSite e → ℕ
  | .inl _ => Fintype.card (Fin D × Bool) * (originLayout (Fin D × Bool) j e.count).stride
  | .inr (.inl _) => Fintype.card (Unit ⊕ Unit ⊕ Fin e.count) * (terminalLayout j m h).stride
  | .inr (.inr ⟨i,v⟩) => h i * (1 + 2*PaidBox.arity e i v)

noncomputable def multiplier : TemplateSite e → ℕ
  | .inl _ => Fintype.card (Fin D × Bool) * Fintype.card (Fin D × Bool)
  | .inr (.inl _) => 2 * Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)
  | .inr (.inr ⟨i,v⟩) => 1 + 2*PaidBox.arity e i v

/-- A common multiplier fixed by the paid identity, before any public branch
or tested output tile. -/
noncomputable def bound := (∑ v : TemplateSite e, sparse e v) + ∑ v : TemplateSite e, multiplier e v

private theorem sparse_le (v : TemplateSite e) : sparse e v ≤ bound e :=
  (single_le_sum (fun z _ => Nat.zero_le (sparse e z)) (mem_univ v)).trans (Nat.le_add_right _ _)

private theorem multiplier_le (v : TemplateSite e) : multiplier e v ≤ bound e :=
  (single_le_sum (fun z _ => Nat.zero_le (multiplier e z)) (mem_univ v)).trans (Nat.le_add_left _ _)

/-- Physical cost summed at just one end of each incident cable. -/
private noncomputable def endAt {E V : Type*} [Fintype E] (w : E → ℕ) (endSite : E → V) (v : V) :=
  ∑ z, if endSite z = v then w z else 0

private theorem endAt_sum {E V : Type*} [Fintype E] [Fintype V] (w : E → ℕ)
    (endSite : E → V) (test : V → Prop) :
    testedWidth (endAt w endSite) test = testedWidth w (fun z => test (endSite z)) := by
  unfold testedWidth endAt
  calc
    _ = ∑ v, ∑ z, if endSite z = v then (if test v then w z else 0) else 0 := by
      apply sum_congr rfl
      intro v _
      by_cases h : test v <;> simp [h]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      simp

private theorem tested_add {E : Type*} [Fintype E] (f g : E → ℕ) (p : E → Prop) :
    testedWidth (fun x => f x + g x) p = testedWidth f p + testedWidth g p := by
  unfold testedWidth
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : p x <;> simp [h]

private theorem tested_mul {E : Type*} [Fintype E] (c : ℕ) (f : E → ℕ) (p : E → Prop) :
    testedWidth (fun x => c * f x) p = c * testedWidth f p := by
  unfold testedWidth
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases h : p x <;> simp [h]

private theorem sub_sum {I E : Type*} [Fintype I] [Fintype E] (f : I ↪ E) (w : E → ℕ) :
    ∑ i, w (f i) ≤ ∑ z, w z := by
  rw [← sum_map univ f w]
  exact sum_le_sum_of_subset (subset_univ _)

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

noncomputable abbrev L := (output e p bin perm positive first q).layout
noncomputable abbrev matched := blocks p.layout bin perm m

/-- Physical charge of the newly emitted sites alone. All variable hook ranges
and any retained input directories may be charged separately. -/
noncomputable def charge (ex : Bool) : (L e p bin perm positive first q).Site → ℕ
  | .inl _ => 0
  | .inr ⟨a,v⟩ => sparse e v + if ex then volume e (matched (m := m) p bin perm a) (q a).val v else 0

omit [Fintype P] in
private theorem spoke_le (a : A) (u : Fin D × Bool) :
    let G := L e p bin perm positive first q
    matched (m := m) p bin perm a * Nat.clog 2 e.count ≤ endAt (fun z => recordCost true (G.width z))
      G.src (.inr ⟨a,.inl ()⟩) ∧
    matched (m := m) p bin perm a * Nat.clog 2 e.count ≤ endAt (fun z => recordCost true (G.width z))
      G.dst (.inr ⟨a,.inr (.inl u)⟩) := by
  let G := L e p bin perm positive first q
  let z : G.Edge := .inr (.inr ⟨a,.inl u⟩)
  have atEnd (get : G.Edge → G.Site) : G.width z ≤ endAt (fun z => recordCost true (G.width z)) get (get z) := by
    have h := single_le_sum (fun x _ => Nat.zero_le
      (if get x = get z then recordCost true (G.width x) else 0)) (mem_univ z)
    exact (Nat.le_add_left _ 1).trans (by simpa only [endAt,ite_true,recordCost] using h)
  exact ⟨atEnd G.src,atEnd G.dst⟩

omit [Fintype P] in
private theorem feeders_le (a : A) (u : Fin D × Bool) :
    let G := L e p bin perm positive first q
    matched (m := m) p bin perm a * m ≤ endAt (fun z => recordCost true (G.width z))
      G.src (.inr ⟨a,.inr (.inl u)⟩) := by
  let G := L e p bin perm positive first q
  let v : G.Site := .inr ⟨a,.inr (.inl u)⟩
  let f : Fin e.count ↪ G.Edge := ⟨fun i => .inr (.inr ⟨a,.inr (.inl (i,u))⟩), by
    intro i k h
    have hk := congrArg (fun z : G.Edge => match z with
      | .inr (.inr ⟨_,.inr (.inl (t,_))⟩) => some t | _ => none) h
    exact Option.some.inj hk⟩
  let cost (z : G.Edge) := if G.src z = v then recordCost true (G.width z) else 0
  have hval (i : Fin e.count) : (q a).val i * m ≤ cost (f i) := by
    change _ ≤ if v = v then 1 + (q a).val i * m else 0
    simp
  rw [← profileCounts_total e (matched (m := m) p bin perm) q a, sum_mul]
  exact (sum_le_sum (s := univ) fun i _ => hval i).trans (sub_sum f cost)

omit [Fintype P] in
private theorem volume_le (a : A) (v : TemplateSite e) :
    let G := L e p bin perm positive first q
    let u : G.Site := .inr ⟨a,v⟩
    volume e (matched (m := m) p bin perm a) (q a).val v ≤ bound e *
      (bankUses e (matched (m := m) p bin perm a) (q a).val v +
        endAt (fun z => recordCost true (G.width z)) G.src u +
        endAt (fun z => recordCost true (G.width z)) G.dst u) := by
  dsimp only
  let G := L e p bin perm positive first q
  let j := matched (m := m) p bin perm a
  let C := bound e
  rcases v with o | u | ⟨i,v⟩
  · cases o
    have hs := (spoke_le e p bin perm positive first q a first).1
    have hc := multiplier_le e (.inl ())
    rw [volume, originStride, ← Nat.mul_assoc (Fintype.card (Fin D × Bool)) (Fintype.card (Fin D × Bool))]
    apply Nat.mul_le_mul hc
    apply hs.trans
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  · let R := Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)
    let s := endAt (fun z => recordCost true (G.width z)) G.src (.inr ⟨a,.inr (.inl u)⟩)
    let d := endAt (fun z => recordCost true (G.width z)) G.dst (.inr ⟨a,.inr (.inl u)⟩)
    have hs : j*m ≤ s := feeders_le e p bin perm positive first q a u
    have hd : j*Nat.clog 2 e.count ≤ d := (spoke_le e p bin perm positive first q a u).2
    have hc : 2*R ≤ C := multiplier_le e (.inr (.inl u))
    change R * (terminalLayout j m (q a).val).stride ≤ C*(0+s+d)
    rw [terminalStride _ _ _ (profileCounts_total e _ q a), zero_add]
    have hslots : j*(Nat.clog 2 e.count + 2*m) ≤ 2*(s+d) := by
      rw [Nat.mul_add, Nat.mul_left_comm j 2]
      omega
    exact (Nat.mul_le_mul_left R hslots).trans
      ((by rw [← Nat.mul_assoc, Nat.mul_comm R 2] : R*(2*(s+d)) = (2*R)*(s+d)).le.trans
        (Nat.mul_le_mul_right _ hc))
  · have hc := multiplier_le e (.inr (.inr ⟨i,v⟩))
    rw [volume,Nat.mul_comm ((q a).val i)]
    exact Nat.mul_le_mul hc (by dsimp only [bankUses]; omega)

/-- For any tile test, the actual new record and bit budgets are bounded by a fixed
multiple of the corresponding physical local record count of the sewn output.
The expanded mode charges every box visit and its two allocated bit regions. -/
theorem tile_le (ex : Bool) (prior payload : p.layout.Site → ℕ)
    (test : (L e p bin perm positive first q).Site → Prop) :
    let G := L e p bin perm positive first q
    let hist := Sum.elim prior (fun _ => 0)
    let pay := Sum.elim payload (fun z => bankUses e (matched (m := m) p bin perm z.1) (q z.1).val z.2)
    testedWidth (charge e p bin perm positive first q ex) test ≤ bound e * localRecords G ex hist pay test := by
  let G := L e p bin perm positive first q
  let hist : G.Site → ℕ := Sum.elim prior (fun _ => 0)
  let pay : G.Site → ℕ := Sum.elim payload (fun z => bankUses e (matched (m := m) p bin perm z.1) (q z.1).val z.2)
  let boxes (v : G.Site) := boxCost ex (hist v) (pay v)
  let wc (z : G.Edge) := recordCost ex (G.width z)
  let mass (v : G.Site) := boxes v + endAt wc G.src v + endAt wc G.dst v
  have h (v : SiteShape e p A) : charge e p bin perm positive first q ex v ≤ bound e * mass v := by
    rcases v with old | ⟨a,v⟩
    · exact Nat.zero_le _
    · cases ex with
      | false =>
        simp only [charge, Bool.false_eq_true, ite_false, add_zero]
        apply (sparse_le e v).trans
        change bound e ≤ bound e * (1 + _ + _)
        exact Nat.le_mul_of_pos_right _ (by omega)
      | true =>
        have hvol := volume_le e p bin perm positive first q a v
        have hs := sparse_le e v
        let payloadHere := bankUses e (matched (m := m) p bin perm a) (q a).val v
        let c := fun z : G.Edge => recordCost true (G.width z)
        let s := endAt c G.src (.inr ⟨a,v⟩)
        let d := endAt c G.dst (.inr ⟨a,v⟩)
        refine (Nat.add_le_add hs hvol).trans_eq ?_
        change bound e + bound e*(payloadHere+s+d) = bound e*((0+(1+payloadHere))+s+d)
        ring
  have hm : testedWidth (charge e p bin perm positive first q ex) test ≤
      testedWidth (fun v => bound e * mass v) test := by
    apply sum_le_sum
    intro v _
    by_cases hv : test v <;> simp [hv,h v]
  rw [tested_mul] at hm
  apply hm.trans (Nat.mul_le_mul_left _ ?_)
  change testedWidth (fun v => boxes v + endAt wc G.src v + endAt wc G.dst v) test ≤ localRecords G ex hist pay test
  rw [tested_add,tested_add,endAt_sum,endAt_sum]
  exact Nat.le_add_right _ _

/-- Any metadata fixed by one template site can be charged to that site's compulsory
physical box record. The same bound applies to any set of tiles and either mode. -/
theorem static_tile_le (cost : TemplateSite e → ℕ) (ex : Bool)
    (prior payload : (L e p bin perm positive first q).Site → ℕ)
    (test : (L e p bin perm positive first q).Site → Prop) :
    let G := L e p bin perm positive first q
    testedWidth (Sum.elim (fun _ : p.layout.Site => 0) (fun z : Σ _ : A, TemplateSite e => cost z.2)) test ≤
      (∑ v : TemplateSite e, cost v) * localRecords G ex prior payload test := by
  let G := L e p bin perm positive first q
  let bo (v : G.Site) := boxCost ex (prior v) (payload v)
  let C := ∑ v : TemplateSite e, cost v
  have h (v : SiteShape e p A) : Sum.elim (fun _ => 0) (fun z : Σ _ : A, TemplateSite e => cost z.2) v
      ≤ C * bo v := by
    rcases v with v | ⟨a,v⟩
    · exact Nat.zero_le _
    · have hc : cost v ≤ C := single_le_sum (fun x _ => Nat.zero_le (cost x)) (mem_univ v)
      exact hc.trans (Nat.le_mul_of_pos_right _ (by dsimp [bo,boxCost,recordCost]; omega))
  have htest : testedWidth (Sum.elim (fun _ : p.layout.Site => 0) (fun z : Σ _ : A, TemplateSite e => cost z.2)) test ≤ testedWidth (fun v => C * bo v) test := by
    apply sum_le_sum
    intro v _
    by_cases hv : test v <;> simp [hv,h v]
  rw [tested_mul] at htest
  refine htest.trans (Nat.mul_le_mul_left _ ?_)
  change testedWidth bo test ≤ testedWidth bo test + _ + _ + _
  omega

/-- An individual seed site's complete expanded charge is bounded by the
uniform tile cap at its own location. -/
theorem site_le {T : Type*} (tile : (L e p bin perm positive first q).Site → T)
    (prior payload : p.layout.Site → ℕ) (M : ℕ)
    (cap : ∀ t, localRecords (L e p bin perm positive first q) true
      (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun z => bankUses e (matched (m := m) p bin perm z.1) (q z.1).val z.2))
      (fun v => tile v = t) ≤ M)
    (a : A) (v : TemplateSite e) :
    sparse e v + volume e (matched (m := m) p bin perm a) (q a).val v ≤ bound e * M := by
  let G := L e p bin perm positive first q
  let u : G.Site := .inr ⟨a,v⟩
  let c := charge e p bin perm positive first q true
  have ht := tile_le e p bin perm positive first q true prior payload (fun z => tile z = tile u)
  have hu := single_le_sum (fun z _ => Nat.zero_le (if tile z = tile u then c z else 0)) (mem_univ u)
  exact (by simpa only [testedWidth,ite_true] using hu : c u ≤ testedWidth c (fun z => tile z = tile u)).trans
    (ht.trans (Nat.mul_le_mul_left _ (cap (tile u))))

end Packing.BankCharges

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankShift
section
/-! # Relocation and ties to the owning cell's physical assignment bank

A public site prefix locates the complete auxiliary subbank inside its cell.
All descriptor tests are invariant under that change of origin. Additional
strided equalities tie the occupied auxiliary rows to their physical data.
Together with the zero suffixes these equalities determine every guessed bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Relocate both ports of one occurrence-routing rule. -/
def Route.shift (r : Route) (off : ℕ) : Route :=
  { r with original := r.original.shift off, compact := r.compact.shift off }

/-- Move every absolute bit address in the record by the owning site's prefix. -/
def Record.shift (r : Record) (off : ℕ) : Record :=
  match r with
  | .zero n w p => .zero n w (p.shift off)
  | .equal n w s t => .equal n w (s.shift off) (t.shift off)
  | .box id base n d => .box id (off+base) n d
  | .profile n s w p rs => .profile n (s.shift off) w p (rs.map (fun r => r.shift off))

private theorem word_shift (bank : ℕ → Bool) (off : ℕ) (xs : List ℕ) :
    word bank (xs.map (off+·)) = word (fun t => bank (off+t)) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,word,ih]

private theorem label_shift (bank : ℕ → Bool) (off : ℕ) (p : Port) (w i : ℕ) :
    label bank (p.shift off) w i = label (fun t => bank (off+t)) p w i := by
  unfold label
  rw [← word_shift]
  congr 1
  simp [Port.lanes,Function.comp_def]

private theorem earlier_shift (bank : ℕ → Bool) (off : ℕ) (p : Port) (w t i : ℕ) :
    earlier bank (p.shift off) w t i = earlier (fun n => bank (off+n)) p w t i := by
  simp only [earlier,funext (label_shift bank off p w)]

/-- A record at the relocated address reads exactly its original site-local assignment. -/
theorem Record.valid_shift (r : Record) (boxes : List (List Factor)) (bank : ℕ → Bool) (off : ℕ) :
    (r.shift off).Valid boxes bank ↔ r.Valid boxes (fun t => bank (off+t)) := by
  cases r with
  | zero n w p => simp [Record.shift,Record.Valid,zeroValid]
  | equal n w s t => simp [Record.shift,Record.Valid,equalValid]
  | box id base n d => rfl
  | profile n s w p rs =>
    simp only [Record.shift,Record.Valid,profileValid,label_shift,earlier_shift,List.forall_mem_map,
      Route.shift,Port.atBit_shift]

end CellSparse

namespace Packing.BankCircuit

open Crossing.Profile.Cell CellSparse
open scoped Classical

variable {R : Type*} [Fintype R] (L : BankLayout R)

/-- One whole-bundle tie from a canonical physical port to its occupied auxiliary row. -/
noncomputable def tie (off : ℕ) (canonical : R → Port) (r : R) : Record :=
  .equal (L.copies r) (L.lanes r) (canonical r) ((L.port r).shift off)

/-- The endpoint comparisons generated by a strided tie are exactly the physical data
equalities for all occupied bits, including zero-width rows. -/
theorem tie_valid (off : ℕ) (canonical : R → Port) (r : R) (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (tie L off canonical r).Valid boxes bank ↔
      ∀ (i : Fin (L.copies r)) (k : Fin (L.lanes r)),
        bank (off + (L.port r).atBit i k) = bank ((canonical r).atBit i k) := by
  constructor
  · intro h i k
    exact ((Port.atBit_shift _ _ _ _).symm ▸ (h i i.isLt k k.isLt).symm)
  · intro h i hi k hk
    simpa only [Port.atBit_shift] using (h ⟨i,hi⟩ ⟨k,hk⟩).symm

/-- The cell's canonical wires, each stored once, determine every auxiliary slot
after applying the sparse ties and relocated suffix pins. -/
theorem tiedBank_unique (off : ℕ) (canonical : R → Port) (boxes : List (List Factor)) (bank : ℕ → Bool)
    (htie : ∀ r, (tie L off canonical r).Valid boxes bank)
    (hpad : ∀ r, ((padding L r).shift off).Valid boxes bank)
    {i : ℕ} (hi : i < Fintype.card R * L.stride) :
    bank (off+i) = paddedBank L (fun r n k => bank ((canonical r).atBit n k)) i := by
  apply padded_unique L _ boxes (fun t => bank (off+t)) _ _ hi
  · exact fun r => (Record.valid_shift _ _ _ _).mp (hpad r)
  · exact fun r => (tie_valid L off canonical r boxes bank).mp (htie r)

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPacketBox
section
/-! # Serialized repeated paid-site boxes

The site contributes one strided tie per fixed incident physical bundle, one
staging equality per one-copy lane, and one box. The box ID is its actual
slot in the merged cell directory. All addresses include the cell-local
site offset and all numerical fields are emitted by public word expressions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Paid

open BankPacket PaidBox CellSparse Word
open scoped Classical

/-- Site prefix, merged box ID, compiled paid-box operands and canonical cable bases. -/
abbrev Input (n d : ℕ) := Unit ⊕ Unit ⊕ Operand d ⊕ Fin n

variable {n : ℕ} (w : Fin n → ℕ)

abbrev I := Input n (∑ r, w r)

def off : WidthExpr (I w) := .field (.inl ())

def field (k : Operand (∑ r,w r)) : WidthExpr (I w) := .field (.inr (.inr (.inl k)))

def relative (k : Operand (∑ r,w r)) : WidthExpr (I w) := .binary .add (off w) (field w k)

def port (base : WidthExpr (I w)) (stride : ℕ) : PortCode (I w) := ⟨base,.const stride,.const 1⟩

def tie (r : Fin n) : RecordCode (I w) :=
  let base := .binary .add (off w) (PoolCircuit.scaleExpr (.inr (.inr (.inl none))) (start w r))
  .equal (field w none) (.const (w r)) (port w (.field (.inr (.inr (.inr r)))) (w r)) (port w base (w r))

/-- Complete fixed public record shape of one repeated paid-term bank site. -/
def rows : List (RecordCode (I w)) :=
  (List.ofFn (fun k : Fin (∑ r,w r) =>
    let r := (finSigmaFinEquiv (n := w)).symm k
    .equal (field w none) (.const 1) (port w (relative w (some (some (k,false)))) (w r.1))
      (port w (relative w (some (some (k,true)))) (∑ r,w r))) ++
    [.box (.field (.inr (.inl ()))) (relative w (some none)) (field w none) (.const (∑ r,w r))]) ++
    List.ofFn (tie w)

/-- Bind the local repeated table to its slot in the merged one-copy directory. -/
def withBoxID (id : ℕ) : Record → Record
  | .box _ base copies stride => .box id base copies stride
  | r => r

variable (x : I w → ℕ)

/-- Numeric tie between a physical canonical cable and its consecutive site-input slice. -/
def bundleTie (r : Fin n) : Record :=
  let copies := x (.inr (.inr (.inl none)))
  .equal copies (w r) ⟨x (.inr (.inr (.inr r))),w r,1⟩
    ⟨x (.inl ()) + start w r * copies,w r,1⟩

private theorem tie_read (r : Fin n) : (tie w r).read x = bundleTie w x r := by
  simp [tie,bundleTie,RecordCode.read,field,port,PortCode.read,WidthExpr.eval,Op.apply,off,PoolCircuit.scale_eval]

/-- The emitted packet materializes the relocated actual staged records and the fixed
physical bundle ties. The incoming operands may be any values; on a genuine branch
the paid-box operand compiler provides exactly the actual multiplicity-dependent header. -/
theorem read_rows :
    (rows w).map (RecordCode.read x) =
      ((decode w (fun i => x (.inr (.inr (.inl i))))).map (fun r => withBoxID (x (.inr (.inl ()))) (r.shift (x (.inl ()))))) ++
        List.ofFn (bundleTie w x) := by
  simp only [rows,PaidBox.decode,List.map_append,List.map_ofFn,Function.comp_def,List.map_cons,List.map_nil,tie_read]
  rfl

/-- Substituting the genuine count header yields the actual sparse records of the paid
site with its cell-local addresses and merged directory ID. -/
theorem physical_rows {K : Type*} [Field K] {D m : ℕ} (e : Crossing.PaidIdentity K D m)
    (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) (copies : ℕ)
    (x : I (widths (e.net a) v) → ℕ)
    (hx : ∀ i, x (.inr (.inr (.inl i))) = header (widths (e.net a) v) copies i) :
    (rows (widths (e.net a) v)).map (RecordCode.read x) =
      ((siteDirectory e position a v copies).records.map
        (fun r => withBoxID (x (.inr (.inl ()))) (r.shift (x (.inl ()))))) ++
        List.ofFn (bundleTie (widths (e.net a) v) x) := by
  rw [read_rows, funext hx, decode_header e position a v copies]

end Packing.BankPacket.Paid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPacketProfiles
section
/-! # Physical origin and terminal packet emitters

The static word tapes cover the relocated profile, padding, and whole-bundle
ties at each fixed site. The terminal's gathered original bundle has an
interval tie for each incoming hook, emitted by the cut-descriptor pass.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open Word BankCircuit CellSparse Crossing.Profile.Cell

/-- The site offset, header operands, and bases of canonical physical bundles. -/
abbrev SiteInput (D A : ℕ) := Option (Header D A ⊕ Slice D A)

variable {D A : ℕ} (b : ℕ)

def header (h : Header D A) : WidthExpr (SiteInput D A) := .field (some (.inl h))

def count (i : Option (Fin A)) : WidthExpr (SiteInput D A) := header (.inl i)

def moved (r : Slice D A) (c : SliceColumn) : WidthExpr (SiteInput D A) :=
  .binary .add (.field none) (header (.inr (r,c)))

def aux (r : Slice D A) : PortCode (SiteInput D A) := ⟨moved r .base,.const (lanes b r),.const 1⟩

def phys (r : Slice D A) : PortCode (SiteInput D A) :=
  ⟨.field (some (.inr r)),.const (lanes b r),.const 1⟩

def zero (r : Slice D A) : RecordCode (SiteInput D A) :=
  .zero (.const 1) (header (.inr (r,.padWidth))) ⟨moved r .padBase,.const 0,.const 1⟩

def ties (i : Option (Fin A)) (r : Slice D A) : RecordCode (SiteInput D A) :=
  .equal (count i) (.const (lanes b r)) (phys b r) (aux b r)

noncomputable def ordered {R T : Type*} [Fintype R] (f : R → T) : List T :=
  List.ofFn fun i : Fin (Fintype.card R) => f ((Fintype.equivFin R).symm i)

/-- Executable record templates at the origin, including the ties from the canonical spokes. -/
noncomputable def origin (first : Fin D × Bool) : List (RecordCode (SiteInput D A)) :=
  (.profile (count none) (aux b (.inl first)) (.const (Nat.clog 2 A)) (List.ofFn (fun a => count (some a))) [] ::
      ordered (fun u => .equal (count none) (.const (Nat.clog 2 A)) (aux b (.inl u)) (aux b (.inl first)))) ++
    ordered (fun u => zero (.inl u)) ++ ordered (fun u => ties b none (.inl u))

/-- Executable record templates at the terminal. Only the gathered original is filled
by the variable list of incoming cut-hook intervals. -/
noncomputable def terminal : List (RecordCode (SiteInput D A)) :=
  let original := aux b (.inr (.inr (.inl ())))
  let routes := List.ofFn fun a : Fin A =>
    (⟨.const a.val,.const b,original,aux b (.inr (.inr (.inr a)))⟩ : RouteCode (SiteInput D A))
  let head := RecordCode.profile (count none) (aux b (.inr (.inl ()))) (.const (Nat.clog 2 A))
    (List.ofFn (fun a => count (some a))) routes
  (head :: ordered (fun r => zero (.inr r))) ++
    (ties b none (.inr (.inl ())) :: List.ofFn (fun a => ties b (some a) (.inr (.inr (.inr a)))))

variable (x : SiteInput D A → ℕ)

/-- Header values at the assigned physical site. -/
def localHeader (h : Header D A) := x (some (.inl h))

/-- Canonical cell-bank port for one physical selector or feeder cable. -/
def physicalPort (r : Slice D A) : Port := ⟨x (some (.inr r)),lanes b r,1⟩

/-- A whole-cable tie produced by the site emitter. -/
def bind (i : Option (Fin A)) (r : Slice D A) : Record :=
  .equal (localHeader x (.inl i)) (lanes b r) (physicalPort b x r) ((readPort b (localHeader x) r).shift (x none))

private theorem aux_read (r : Slice D A) :
    (aux b r).read x = (readPort b (localHeader x) r).shift (x none) := rfl

/-- Exact flattened origin record sequence, with all cell-local address shifts already applied. -/
theorem origin_read (first : Fin D × Bool) :
    (origin (A := A) b first).map (RecordCode.read x) =
      (originList b (localHeader x) first).map (fun r => r.shift (x none)) ++
        allRows (fun u => bind b x none (.inl u)) := by
  simp only [origin,originList,originRecords,allRows,ordered,List.map_append,List.map_cons,
    List.map_ofFn,Function.comp_def,RecordCode.read,aux_read,
    count,header,WidthExpr.eval,List.map_nil,Record.shift,localHeader]
  rfl

/-- Exact flattened terminal record sequence, including the canonical selector and feeder ties. -/
theorem terminal_read :
    (terminal (D := D) (A := A) b).map (RecordCode.read x) =
      (terminalList b (localHeader x)).map (fun r => r.shift (x none)) ++
        (bind b x none (.inr (.inl ())) :: List.ofFn fun a => bind b x (some a) (.inr (.inr (.inr a)))) := by
  simp only [terminal,terminalList,terminalRecord,Crossing.Profile.Cell.routes,allRows,ordered,
    List.map_append,List.map_cons,List.map_ofFn,Function.comp_def,RecordCode.read,aux_read,
    count,header,WidthExpr.eval,Record.shift,localHeader,RouteCode.read,Route.shift]
  rfl

end Packing.BankPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankJoint
section
/-! # Shared preparation of all sparse packets in one seed bank

The public location columns are the site prefixes, merged box IDs and the bases
of the canonical physical cable words. The matched size and histogram compute
the remaining operands. All sites of a seed share those arithmetic gates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open BankCircuit Shortening.StaticRows Crossing ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Actual number of incident physical bundles in a paid site. -/
noncomputable abbrev bundles (a : Fin e.count) (v : (e.net a).Site) :=
  Fintype.card (PaidBox.Bundle (e.net a) v)

/-- Physical bundle-base references needed at a fixed site. -/
noncomputable def Bases : TemplateSite e → Type
  | .inl _ | .inr (.inl _) => Slice D e.count
  | .inr (.inr ⟨a,v⟩) => Fin (bundles e a v)

noncomputable instance (v : TemplateSite e) : Fintype (Bases e v) := by
  rcases v with _ | _ | ⟨a,v⟩ <;> dsimp [Bases] <;> infer_instance

/-- The absent field is the site offset, the second absent field is its merged box ID.
A present physical reference supplies the base of a canonical cable. -/
abbrev Location (v : TemplateSite e) := Option (Option (Bases e v))

/-- Counts and concrete physical addresses supplied by earlier public passes. -/
abbrev Raw := Option (Fin e.count) ⊕ Σ v : TemplateSite e, Location e v

/-- Shared, computed header and paid-box pins, together with the original addresses. -/
abbrev Prepared := Header D e.count ⊕ PaidBox.Pin e ⊕ Σ v : TemplateSite e, Location e v

/-- Numeric semantics of each shared preparation pin. -/
noncomputable def word (raw : Raw e → ℕ) : Prepared e → ℕ
  | .inl h => headerWord m (fun i => raw (.inl i)) h
  | .inr (.inl ⟨a,v,h⟩) => PaidBox.header (PaidBox.widths (e.net a) v) (raw (.inl (some a))) h
  | .inr (.inr z) => raw (.inr z)

/-- The preparation passes use only the physical origin/terminal bank sizes and the
affine input/staging addresses of a one-copy paid table. -/
def Fits (w : ℕ) (raw : Raw e → ℕ) : Prop :=
  HeaderFits (D := D) m w (fun i => raw (.inl i)) ∧
    ∀ u : PaidBox.Pin e, word e raw (.inr (.inl u)) < 2^w

/-- Evaluate all shared preparation gates from the actual source frame, retaining
the address columns without additional gates. -/
theorem exists_prepare {S σ : Type*} [Fintype S] [Fintype σ] (w : ℕ)
    (source : Frame σ (S × Raw e × Fin w)) :
    ∃ f : Frame σ (S × Prepared e × Fin w),
      f.size ≤ source.size + 2 + Fintype.card S *
        ((headerNodes D e.count m + PaidBox.nodeBound e) * (100*(w+1)^2)) ∧
      ∀ x s, let raw := fun r => value (fun j => source.eval x (s,r,j))
        Fits e w raw → ∀ r, value (fun j => f.eval x (s,r,j)) = word e raw r := by
  classical
  let C : Frame (S × Raw e × Fin w) (S × Option (Fin e.count) × Fin w) :=
    Frame.initial (fun i => (i.1,.inl i.2.1,i.2.2))
  let P : Frame (S × Raw e × Fin w) (S × Fin e.count × Fin w) :=
    Frame.initial (fun i => (i.1,.inl (some i.2.1),i.2.2))
  let L : Frame (S × Raw e × Fin w) (S × (Σ v : TemplateSite e, Location e v) × Fin w) :=
    Frame.initial (fun i => (i.1,.inr i.2.1,i.2.2))
  obtain ⟨head,hh,he⟩ := exists_headerFrame D e.count m w C
  obtain ⟨paid,hp,pe⟩ := PaidBox.exists_frame e w P
  let joined := Crossing.parallelFrame head (Crossing.parallelFrame paid L)
  let select (i : S × Prepared e × Fin w) := match i.2.1 with
    | .inl h => Sum.inl (i.1,h,i.2.2)
    | .inr (.inl p) => Sum.inr (Sum.inl (i.1,p,i.2.2))
    | .inr (.inr l) => Sum.inr (Sum.inr (i.1,l,i.2.2))
  refine ⟨(joined.select select).subst source, ?_, ?_⟩
  · simp only [Frame.subst_size,Frame.select_size,joined,Crossing.parallelFrame_size,L,Frame.initial_size,add_zero]
    simp only [C,P,Frame.initial_size,zero_add] at hh hp
    rw [Nat.add_mul,Nat.mul_add]
    omega
  · intro x s raw hfit r
    let input := source.eval x
    have hraw : (fun i => value (fun j => C.eval input (s,i,j))) = (fun i => raw (.inl i)) := by
      funext i
      simp [C,input,raw]
    rcases r with h | u | v
    · have hv : (fun j => ((joined.select select).subst source).eval x (s,.inl h,j)) =
          (fun j => head.eval input (s,h,j)) := by funext j; simp [joined,select,input]
      rw [hv]
      have h := he input s (hraw.symm ▸ hfit.1) h
      rw [hraw] at h
      exact h
    · have hv : (fun j => ((joined.select select).subst source).eval x (s,.inr (.inl u),j)) =
          (fun j => paid.eval input (s,u,j)) := by funext j; simp [joined,select,input]
      rw [hv]
      have hpin : value (fun j => P.eval input (s,u.1,j)) = raw (.inl (some u.1)) := by simp [P,input,raw]
      have h := pe input s u
      dsimp only at h
      rw [hpin] at h
      exact h (hfit.2 u)
    · simp [joined,select,L,word,raw]

/-- Operand type of a physical site's sparse packet. -/
noncomputable def Operands : TemplateSite e → Type
  | .inl _ | .inr (.inl _) => BankPacket.SiteInput D e.count
  | .inr (.inr ⟨a,v⟩) => BankPacket.Paid.Input (bundles e a v) (PaidBox.arity e a v)

noncomputable instance (v : TemplateSite e) : Fintype (Operands e v) := by
  rcases v with _ | _ | ⟨a,v⟩ <;> dsimp [Operands] <;> infer_instance

/-- Static word tape shape selected by the actual site tag of a paid seed bank. -/
noncomputable def rows (first : Fin D × Bool) : (v : TemplateSite e) → List (BankPacket.RecordCode (Operands e v))
  | .inl _ => BankPacket.origin m first
  | .inr (.inl _) => BankPacket.terminal m
  | .inr (.inr ⟨a,v⟩) => BankPacket.Paid.rows (PaidBox.widths (e.net a) v)

def profilePin (v : TemplateSite e) (p : Slice D e.count → Bases e v) :
    BankPacket.SiteInput D e.count → Prepared e
  | none => .inr (.inr ⟨v,none⟩)
  | some (.inl h) => .inl h
  | some (.inr b) => .inr (.inr ⟨v,some (some (p b))⟩)

/-- Input pin wiring of the particular site template. It involves no query or search
over a histogram branch. -/
noncomputable def pin : (v : TemplateSite e) → Operands e v → Prepared e
  | .inl u => profilePin e (.inl u) id
  | .inr (.inl u) => profilePin e (.inr (.inl u)) id
  | .inr (.inr ⟨a,v⟩) => fun i => match i with
    | .inl _ => .inr (.inr ⟨.inr (.inr ⟨a,v⟩),none⟩)
    | .inr (.inl _) => .inr (.inr ⟨.inr (.inr ⟨a,v⟩),some none⟩)
    | .inr (.inr (.inl h)) => .inr (.inl ⟨a,v,h⟩)
    | .inr (.inr (.inr z)) => .inr (.inr ⟨.inr (.inr ⟨a,v⟩),some (some z)⟩)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankBoxBinding
section
/-! # Binding paid-site staging to the shared cable bank

The relocated equality records tie each input bundle to its canonical physical
word and each staged lane to the corresponding input bit. Their valid
assignments are exactly the one canonical two-region bit string, regardless
of which directory slot contains the site's private matrix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBinding


open BankPacket BankPacket.Paid PaidBox CellSparse Crossing.CellBox

variable {n : ℕ} (w : Fin n → ℕ) (copies off id : ℕ) (physical : Fin n → ℕ)

/-- The complete actual operands of the merged paid-site emitter. -/
def fields : Input n (∑ r,w r) → ℕ :=
  Sum.elim (fun _ => off) (Sum.elim (fun _ => id) (Sum.elim (PaidBox.header w copies) physical))

/-- Physical cable-major bits in the shared cell bank, reindexed to single-copy
lane order, prior to the staging guesses. -/
def data (bank : ℕ → Bool) (i : Fin copies) (k : Fin (∑ r,w r)) : Bool :=
  let b := (finSigmaFinEquiv (n := w)).symm k
  bank (physical b.1 + i.val*w b.1 + b.2.val)

/-- The unique canonical bit string in this site's auxiliary slab. -/
def canonical (bank : ℕ → Bool) : ℕ → Bool :=
  stageBank (copies := copies) (inputBank w (data w copies physical bank)) (copies*∑ r,w r) (src w copies)

private theorem decode_shape :
    decode w (PaidBox.header w copies) =
      stageRecords copies (copies * ∑ r,w r) (src w copies) ++ [.box 0 (copies*∑ r,w r) copies (∑ r,w r)] := by
  unfold decode
  simp only [PaidBox.header,affine,stageRecords,stagePort,src,Nat.mul_comm copies,Nat.add_zero]

theorem rows_shape :
    (rows w).map (RecordCode.read (fields w copies off id physical)) =
      ((stageRecords copies (copies * ∑ r,w r) (src w copies)).map (fun r => r.shift off) ++
        [.box id (off + copies*∑ r,w r) copies (∑ r,w r)]) ++
      List.ofFn (bundleTie w (fields w copies off id physical)) := by
  rw [read_rows]
  change ((decode w (PaidBox.header w copies)).map (fun r => withBoxID id (r.shift off))) ++ _ = _
  rw [decode_shape,List.map_append]
  congr 2
  simp [stageRecords,List.map_ofFn,Record.shift,withBoxID,Function.comp_def]

private theorem tie_iff (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (∀ r, (bundleTie w (fields w copies off id physical) r).Valid boxes bank) ↔
    ∀ (i : Fin copies) (k : Fin (∑ r,w r)), bank (off + (src w copies k).atBit i.val 0) =
      data w copies physical bank i k := by
  constructor
  · intro h i k
    let b := (finSigmaFinEquiv (n := w)).symm k
    have hv := h b.1 i.val i.isLt b.2.val b.2.isLt
    change bank (physical b.1 + i.val*w b.1 + b.2.val*1) =
      bank (off+start w b.1 * copies+i.val*w b.1+b.2.val*1) at hv
    change bank (off+(copies*start w b.1+b.2.val+i.val*w b.1+0*1)) = _
    dsimp only [data]
    simpa only [Nat.mul_one,Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.mul_comm copies,
      Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,b] using hv.symm
  · intro h r i hi l hl
    let k := finSigmaFinEquiv (n := w) ⟨r,⟨l,hl⟩⟩
    have hv := h ⟨i,hi⟩ k
    change bank (off + (copies*start w ((finSigmaFinEquiv (n := w)).symm k).1 +
      ((finSigmaFinEquiv (n := w)).symm k).2.val + i*w ((finSigmaFinEquiv (n := w)).symm k).1 + 0*1)) =
      bank (physical ((finSigmaFinEquiv (n := w)).symm k).1 + i*w ((finSigmaFinEquiv (n := w)).symm k).1 +
        ((finSigmaFinEquiv (n := w)).symm k).2.val) at hv
    have hback : (finSigmaFinEquiv (n := w)).symm k = ⟨r,⟨l,hl⟩⟩ :=
      (finSigmaFinEquiv (n := w)).symm_apply_apply _
    rw [hback] at hv
    simp only [Nat.zero_mul,Nat.add_zero] at hv
    change bank (physical r+i*w r+l*1) = bank (off+start w r*copies+i*w r+l*1)
    simpa only [Nat.mul_one,Nat.mul_comm copies,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hv.symm

theorem stage_lt {d c : ℕ} (i : Fin c) (k : Fin d) : i.val*d+k.val < c*d := by
  simpa only [finProdFinEquiv_apply_val,Nat.mul_comm,Nat.add_comm] using
    (finProdFinEquiv (i,k)).isLt

/-- Validity of the merged paid-site rows, expressed solely in terms of the box
ID's presence and the unique allocation of auxiliary bits. Canonical wire
addresses may refer to internal or supplied storage. -/
theorem valid_iff (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (∀ r ∈ (rows w).map (RecordCode.read (fields w copies off id physical)), r.Valid boxes bank) ↔
      id < boxes.length ∧ ∀ t < copies*(∑ r,w r) + copies*(∑ r,w r),
        bank (off+t) = canonical w copies physical bank t := by
  let base := copies*(∑ r,w r)
  let source := src w copies
  let old := inputBank w (data w copies physical bank)
  let localBank := fun t => bank (off+t)
  have hsrc (i : Fin copies) (k : Fin (∑ r,w r)) := src_lt w i k
  have hcanonical := stageBank_valid old base source hsrc boxes
  rw [rows_shape]
  simp only [List.forall_mem_append,List.forall_mem_map,List.forall_mem_singleton,List.forall_mem_ofFn_iff,
    Record.valid_shift]
  constructor
  · rintro ⟨⟨hs,hid⟩,ht⟩
    have hi := (tie_iff w copies off id physical boxes bank).mp ht
    refine ⟨hid, stageBank_unique old localBank base source hsrc (fun t h => ?_) boxes hs⟩
    obtain ⟨i,k,rfl⟩ := src_cover w h
    exact (hi i k).trans (inputBank_read w _ i k).symm
  · rintro ⟨hid,he⟩
    refine ⟨⟨(stageRecords_valid_iff _ _ _ _).2 ?_,hid⟩,(tie_iff w copies off id physical boxes bank).2 ?_⟩
    · intro i k
      have hlt := stage_lt i k
      have hp : base + (i.val*(∑ r,w r)+k.val) < base+base := Nat.add_lt_add_left hlt base
      have hr := (hsrc i k).trans_le (Nat.le_add_right base base)
      rw [he _ hp, he _ hr]
      exact (stageRecords_valid_iff _ _ _ _).1 hcanonical.2 i k
    · intro i k
      rw [he _ ((hsrc i k).trans_le (Nat.le_add_right base base))]
      exact (hcanonical.1 _ (hsrc i k)).trans (inputBank_read w _ i k)

end Packing.PaidBinding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPacketCharges
section
/-! # Static word counts of the emitted seed-site packets

The shapes used here are the actual frozen record emitters. Their operand
values may vary with the history, multiplicity, and relocation, while their
numbers of words are fixed. A paid site's private factor explicitly includes
all entries of its little-endian truth-table directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing CellSparse BankPacket BankCircuit Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The concrete record-emitting tape and its operand type at each seed site. -/
noncomputable def format (first : Fin D × Bool) : TemplateSite e → Σ I : Type, List (RecordCode I)
  | .inl _ => ⟨SiteInput D e.count,origin m first⟩
  | .inr (.inl _) => ⟨SiteInput D e.count,terminal m⟩
  | .inr (.inr ⟨i,v⟩) =>
    let w := PaidBox.widths (e.net i) v
    ⟨Paid.Input (Fintype.card (PaidBox.Bundle (e.net i) v)) (∑ r,w r), Paid.rows w⟩

/-- Actual one-copy private box-directory fragment. -/
noncomputable def metadata (position : e.Entry → ℕ) : TemplateSite e → List (List Factor)
  | .inl _ | .inr (.inl _) => []
  | .inr (.inr ⟨i,v⟩) => [[PaidBox.tableFactor e position i v]]

/-- The single factor contains its tag, two lengths, the lane addresses, and all
two-to-the-arity gadget positions. Its length is independent of the IDs' values. -/
theorem factor_length (position : e.Entry → ℕ) (i : Fin e.count) (v : (e.net i).Site) :
    (Packet.factor (PaidBox.tableFactor e position i v)).length =
      3 + PaidBox.arity e i v + 2^(PaidBox.arity e i v) := by
  simp [PaidBox.tableFactor,CellBox.factor,CellBox.rows,Packet.factor,Packet.vector,PaidBox.arity]
  omega

noncomputable def metadataSize : TemplateSite e → ℕ
  | .inl _ | .inr (.inl _) => 1
  | .inr (.inr ⟨i,v⟩) => 2 + (3 + PaidBox.arity e i v + 2^(PaidBox.arity e i v))

/-- Length-prefixed public records and one-copy box metadata at a single site. -/
noncomputable def wordCount (first : Fin D × Bool) (v : TemplateSite e) : ℕ :=
  (tape (format e first v).2).length + metadataSize e v

/-- Equality with the two length-prefixed parts of the private packet wire format,
for every possible setting of the public arithmetic operands. -/
theorem encoded_words (position : e.Entry → ℕ) (first : Fin D × Bool) (v : TemplateSite e)
    (x : (format e first v).1 → ℕ) :
    (Packet.fieldList Packet.record ((format e first v).2.map (RecordCode.read x))).length +
      (Packet.fieldList (Packet.fieldList Packet.factor) (metadata e position v)).length =
        wordCount e first v := by
  rw [← tape_eval, List.length_map,wordCount]
  congr 1
  rcases v with _ | _ | ⟨i,v⟩
  · rfl
  · rfl
  · simp [metadata,metadataSize,Packet.fieldList,factor_length]
    omega

/-- The three frozen record emitters have the exact counts used by the sparse
per-tile estimate, including one whole-cable tie for each fixed incident bundle. -/
theorem row_count (first : Fin D × Bool) (v : TemplateSite e) :
    (format e first v).2.length = sparse e v := by
  rcases v with _ | u | ⟨i,v⟩
  · let x : SiteInput D e.count → ℕ := fun _ => 0
    have h := congrArg List.length (origin_read m x first)
    simpa [format,sparse,allRows,originList_length] using h.trans (by
      simp [allRows,originList_length]; omega)
  · let x : SiteInput D e.count → ℕ := fun _ => 0
    have h := congrArg List.length (terminal_read m x)
    simpa [format,sparse,terminalList_length] using h
  · simp [format,sparse,Paid.rows,PaidBox.arity]
    omega

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- In any physical output tile, the complete frozen public packets and their
full private one-copy gadget tables use at most a fixed number of words per
physical public record, with no factor from the matched multiplicities. -/
theorem packet_tile_le (prior payload : (output e p bin perm positive first q).layout.Site → ℕ)
    (test : (output e p bin perm positive first q).layout.Site → Prop) :
    testedWidth (Sum.elim (fun _ : p.layout.Site => 0)
      (fun z : Σ _ : A, TemplateSite e => wordCount e first z.2)) test ≤
      (∑ v, wordCount e first v) * localRecords (output e p bin perm positive first q).layout
        false prior payload test :=
  static_tile_le e p bin perm positive first q (wordCount e first) false prior payload test

end Packing.BankCharges

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankSiteProof
section
/-! # Unique staging of the physical origin and terminal packets

The cell checker reads an arbitrary owning-cell assignment. The whole-cable
ties and padding records determine the auxiliary slab on every allocated bit.
The profile record on that slab then tests the actual selector and feeder data.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open BankCircuit Crossing.Profile Crossing.Profile.Cell CellSparse
open scoped Classical

variable {R : Type*} [Fintype R] (L : BankLayout R)

/-- Agreement with the padded physical assignment throughout the allocated slab. -/
def Stages (localBank : ℕ → Bool) (data : L.Data) : Prop :=
  ∀ k : Fin (Fintype.card R * L.stride), localBank k.val = paddedBank L data k.val

/-- All occupied lanes together with the suffix records specify exactly one slab. -/
theorem stages_iff (localBank : ℕ → Bool) (data : L.Data) (boxes : List (List Factor)) :
    Stages L localBank data ↔
      (∀ r, (padding L r).Valid boxes localBank) ∧
        ∀ r (i : Fin (L.copies r)) (k : Fin (L.lanes r)), localBank ((L.port r).atBit i k) = data r i k := by
  constructor
  · intro h
    constructor
    · intro r
      rw [padding_valid]
      intro k hlo hk
      have hidx := (finProdFinEquiv (Fintype.equivFin R r, (⟨k,hk⟩ : Fin L.stride))).isLt
      have hbound : address L r k < Fintype.card R * L.stride := by
        simpa [address, Nat.mul_comm, Nat.add_comm] using hidx
      exact (h ⟨_,hbound⟩).trans ((padding_valid L r boxes _).mp (padded_valid L data boxes r) k hlo hk)
    · intro r i k
      exact (h ⟨_,L.atBit_lt r i k⟩).trans (padded_read L data r i k)
  · rintro ⟨hp,ha⟩ k
    exact padded_unique L data boxes localBank hp ha k.isLt

private theorem rows_iff {T : Type*} [Fintype T] (f : T → Record) (P : Record → Prop) :
    (∀ z ∈ allRows f, P z) ↔ ∀ t, P (f t) := by
  simp only [allRows,List.forall_mem_ofFn_iff]
  constructor
  · intro h t
    simpa using h (Fintype.equivFin T t)
  · exact fun h i => h _

variable {D A : ℕ} (b j : ℕ) (p : Fin A → ℕ) (x : SiteInput D A → ℕ)
variable (hx : localHeader x = headerWord b (fun i => i.elim j p))
variable (boxes : List (List Factor)) (bank : ℕ → Bool)

include hx in
/-- On any assignment of the owning cell, the emitted origin tape checks the
physical origin predicate and fixes every bit of its reserved slab. -/
theorem origin_accept_iff (first : Fin D × Bool) :
    let L := originLayout (Fin D × Bool) j A
    let phys := fun u => physicalPort b x (.inl u)
    let s := fun u => selector (A := A) (j := j) bank (phys u)
    (∀ z ∈ (origin (A := A) b first).map (RecordCode.read x), z.Valid boxes bank) ↔
      Stages L (fun t => bank (x none+t)) (fun u i k => bank ((phys u).atBit i k)) ∧ originTest first p s := by
  intro L phys s
  let g := fun t => bank (x none+t)
  let data : L.Data := fun u i k => bank ((phys u).atBit i k)
  have hbind (u : Fin D × Bool) : bind b x none (.inl u) = tie L (x none) phys u := by
    unfold bind
    rw [hx,origin_port]
    rfl
  have hports : (fun u => readPort b (headerWord b (fun i => i.elim j p)) (.inl u)) = L.port :=
    funext (origin_port b j p)
  rw [origin_read,List.forall_mem_append,List.forall_mem_map,rows_iff,hx]
  simp only [Record.valid_shift,hbind,tie_valid,originList,List.forall_mem_append,rows_iff,
    origin_padding,hports]
  change ((∀ z ∈ originRecords j p first L.port,z.Valid boxes g) ∧
    (∀ u, (padding L u).Valid boxes g)) ∧
    (∀ u (i : Fin (L.copies u)) (k : Fin (L.lanes u)), g ((L.port u).atBit i k) = data u i k) ↔ _
  rw [origin_records_iff,stages_iff L g data boxes]
  have hs (h : ∀ u (i : Fin (L.copies u)) (k : Fin (L.lanes u)), g ((L.port u).atBit i k) = data u i k) :
      (fun u => selector (A := A) (j := j) g (L.port u)) = s := by
    funext u i k
    exact congrArg finTwoEquiv.symm (h u i k)
  constructor
  · rintro ⟨⟨ht,hp⟩,ha⟩
    exact ⟨⟨hp,ha⟩,hs ha ▸ ht⟩
  · rintro ⟨⟨hp,ha⟩,ht⟩
    exact ⟨⟨(hs ha).symm ▸ ht,hp⟩,ha⟩


abbrev TerminalRow (A : ℕ) := Unit ⊕ Unit ⊕ Fin A
private abbrev spoke {A : ℕ} : TerminalRow A := .inl ()
abbrev input {A : ℕ} : TerminalRow A := .inr (.inl ())
abbrev feeder {A : ℕ} (a : Fin A) : TerminalRow A := .inr (.inr a)

/-- Block coordinates of an original terminal bit agree with its consecutive linear address. -/
theorem input_address (i : Fin j) (k : Fin b) :
    let o := (terminalLayout j b p).port (.inr (.inl ()))
    o.atBit i k = o.atBit 0 (finProdFinEquiv (i,k)).val := by
  simp [BankLayout.port,Port.atBit,terminalLayout,Nat.mul_comm,Nat.add_comm,Nat.add_assoc]

private theorem terminal_reads (g : ℕ → Bool) (phys : TerminalRow A → Port) (orig : Fin (j*b) → Bool) :
    let L := terminalLayout j b p
    let s := selector (A := A) (j := j) bank (phys spoke)
    let f := feeders (b := b) p bank (fun a => phys (feeder a))
    (∀ r (i : Fin (L.copies r)) (k : Fin (L.lanes r)),
      g ((L.port r).atBit i k) = terminalData p s f orig r i k) ↔
      ((∀ (i : Fin j) (k : Fin (Nat.clog 2 A)), g ((L.port spoke).atBit i k) = bank ((phys spoke).atBit i k)) ∧
        ∀ a (i : Fin (p a)) (k : Fin b), g ((L.port (feeder a)).atBit i k) = bank ((phys (feeder a)).atBit i k)) ∧
      ∀ k : Fin (j*b), g ((L.port input).atBit 0 k.val) = orig k := by
  intro L s f
  constructor
  · intro h
    refine ⟨⟨fun i k => ?_,fun a i k => h (feeder a) i k⟩,fun z => ?_⟩
    · simpa [terminalData,spoke,s,selector] using h spoke i k
    · obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective z
      rw [← input_address b j p i k]
      exact h input i k
  · rintro ⟨⟨hs,hf⟩,ho⟩ (⟨⟩ | ⟨⟩ | a) i k
    · simpa [terminalData,s,selector] using hs i k
    · exact (congrArg g (input_address b j p i k)).trans (ho _)
    · exact hf a i k

include hx in
/-- The terminal's packet ties the selector and all feeder cables. Once its clipped
hook rows supply the gathered input, its checks fix the entire slab and test the
order-preserving physical feeder routing. -/
theorem terminal_accept_iff (hp : ∑ a, p a = j) (orig : Fin (j*b) → Bool) :
    let L := terminalLayout j b p
    let phys := fun r => physicalPort b x (.inr r)
    let s := selector (A := A) (j := j) bank (phys (.inl ()))
    let f := feeders (b := b) p bank (fun a => phys (.inr (.inr a)))
    ((∀ z ∈ (terminal (D := D) (A := A) b).map (RecordCode.read x), z.Valid boxes bank) ∧
      ∀ k : Fin (j*b), bank (((L.port (.inr (.inl ()))).shift (x none)).atBit 0 k.val) = orig k) ↔
      Stages L (fun t => bank (x none+t)) (terminalData p s f orig) ∧ terminalTest p s f orig := by
  intro L phys s f
  let g := fun t => bank (x none+t)
  let data := terminalData p s f orig
  have hbS : bind b x none (.inr spoke) = tie L (x none) phys spoke := by
    unfold bind
    rw [hx,terminal_port b j p hp]
    rfl
  have hbF (a : Fin A) : bind b x (some a) (.inr (feeder a)) = tie L (x none) phys (feeder a) := by
    unfold bind
    rw [hx,terminal_port b j p hp]
    rfl
  rw [terminal_read,List.forall_mem_append,List.forall_mem_map,hx]
  simp only [List.forall_mem_cons,List.forall_mem_ofFn_iff,Record.valid_shift,terminalList,rows_iff,
    terminal_port b j p hp,terminal_padding b j p hp,hbS,hbF,tie_valid,Port.atBit_shift]
  change (((profileValid g j (L.port spoke) (Nat.clog 2 A) (List.ofFn p)
      (routes A b (L.port input) (fun a => L.port (feeder a))) ∧
    (∀ r, (padding L r).Valid boxes g)) ∧
      (∀ (i : Fin j) (k : Fin (Nat.clog 2 A)), g ((L.port spoke).atBit i k) = bank ((phys spoke).atBit i k)) ∧
        ∀ a (i : Fin (p a)) (k : Fin b), g ((L.port (feeder a)).atBit i k) = bank ((phys (feeder a)).atBit i k)) ∧
    (∀ k : Fin (j*b), g ((L.port input).atBit 0 k.val) = orig k)) ↔ _
  rw [terminal_record_iff,stages_iff L g data boxes]
  have hparts := terminal_reads b j p bank g phys orig
  have replace (h : ∀ r (i : Fin (L.copies r)) (k : Fin (L.lanes r)), g ((L.port r).atBit i k) = data r i k) :
      (terminalTest p (selector g (L.port spoke)) (feeders p g (fun a => L.port (feeder a)))
          (external (j := j) (b := b) g (L.port input))) ↔ terminalTest p s f orig := by
    have hs : selector (A := A) (j := j) g (L.port spoke) = s := by
      funext i k
      exact (congrArg finTwoEquiv.symm (h spoke i k)).trans (finTwoEquiv.symm_apply_apply _)
    have hf : feeders (b := b) p g (fun a => L.port (feeder a)) = f := by
      funext a i k
      exact h (feeder a) i k
    have ho : external (j := j) (b := b) g (L.port input) = orig := by
      apply blocks.injective
      funext i k
      rw [external,Equiv.apply_symm_apply]
      exact h input i k
    rw [hs,hf,ho]
  constructor
  · rintro ⟨⟨⟨ht,hp'⟩,hbind⟩,ho⟩
    have ha := hparts.mpr ⟨hbind,ho⟩
    exact ⟨⟨hp',ha⟩,(replace ha).mp ht⟩
  · rintro ⟨⟨hp',ha⟩,ht⟩
    have hh := hparts.mp ha
    exact ⟨⟨⟨(replace ha).mpr ht,hp'⟩,hh.1⟩,hh.2⟩

end Packing.BankPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
section
/-! # A fixed public word bound for each paid box of a crossing identity -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.BoxRoster

open Crossing CellSparse CellPacketGeometry
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Maximum encoded length of a single known paid box. One word counts its
factor and the next three describe the truth table before its lanes and entries. -/
noncomputable def paidWordLimit : ℕ :=
  Finset.univ.sup fun a : Fin e.count => Finset.univ.sup fun v : (e.net a).Site =>
    (3 + PaidBox.arity e a v + 2^PaidBox.arity e a v) + 1

/-- The complete public one-copy factor stream obeys the fixed identity's
word bound for every numbering of its scalar table entries. -/
theorem paidBoxWords_le {Orig : Type} (number : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) :
    (SiteWords.boxWords (Orig := Orig) [Sum.inl [PaidBox.tableFactor e number a v]]).length ≤ paidWordLimit e := by
  simp only [SiteWords.boxWords,List.map_cons,List.map_nil,Packet.Source.boxPart,List.flatMap_cons,
    Packet.Source.Part.publicBuffer,List.flatMap_nil,List.append_nil,Packet.fieldList,List.length_cons,
    BankCharges.factor_length]
  exact (Finset.le_sup (s := Finset.univ)
    (f := fun z : (e.net a).Site => (3 + PaidBox.arity e a z + 2^PaidBox.arity e a z) + 1)
    (Finset.mem_univ v)).trans (Finset.le_sup (s := Finset.univ)
      (f := fun b : Fin e.count => Finset.univ.sup fun z : (e.net b).Site =>
        (3 + PaidBox.arity e b z + 2^PaidBox.arity e b z) + 1) (Finset.mem_univ a))

end Packing.Inherited.BoxRoster

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P085
section


-- ORIGINAL MODULE OAI.Fused.B0348a
section


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicRelativeSerializer
section
/-!
# Wiring the physical site batch into the next endpoint table

The serializer sees the tile and successor catalog wires produced by the
placement circuit. Its other inputs are the interval directory and the public
histogram. All cable rows share this one site batch, including the repeated
requests for the reserved site of an unused cable row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Epoch Catalog Crossing CombiningStep Cover Cover.AddressCircuit StaticRows PublicEndpoints
open PublicEndpoints.Successor PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] {P : Type*} {bits : P → ℕ}

/-- The two raw cable-field arrays forwarded alongside the generated site payload. -/
abbrev CableFields (e : PaidIdentity K D m) (A : Type*) (edges w : ℕ) :=
  (Serializer.Row edges D × Serializer.DirectoryInput w) ⊕ (A × Option (Fin e.count) × Fin w)

variable {X B : Type*} [Fintype X] [Fintype B] {A : Type} [Fintype A] {sites edges seeds w : ℕ}

/-- Run the geometric circuit once. All directory and histogram columns
are forwarded by wires to the shared successor serializer. -/
noncomputable def preparedSource (e : PaidIdentity K D m)
    (sf : Frame X (Fin (siteCapacity e sites seeds) × B)) :
    Frame (X ⊕ CableFields e A edges w) (Source e B A sites edges seeds w) :=
  parallelFrame (sf.subst (Frame.initial Sum.inl)) (Frame.initial Sum.inr)

/-- The source preparation costs exactly the number of gates in the site batch. -/
theorem preparedSource_size (e : PaidIdentity K D m) (sf : Frame X (Fin (siteCapacity e sites seeds) × B)) :
    (preparedSource (A := A) (edges := edges) (w := w) e sf).size = sf.size := by simp [preparedSource]

/-- Directory and histogram words keep their exact values; the site field
bank contains the outputs of the single geometry circuit. -/
theorem preparedSource_eval (e : PaidIdentity K D m) (sf : Frame X (Fin (siteCapacity e sites seeds) × B))
    (geo : X → Bool) (c : CableFields e A edges w → Bool) :
    (preparedSource e sf).eval (Sum.elim geo c) = Sum.elim (sf.eval geo) c := by
  have h : (Frame.initial (Sum.inl : X → X ⊕ CableFields e A edges w)).eval (Sum.elim geo c) = geo :=
    funext fun _ => by simp
  funext j
  cases j <;> simp [preparedSource,Frame.subst_eval,h]

variable {q : ℕ} {I : Type*} [Fintype I] [NeZero D]

/-- Both circuits at the prescribed static dimensions. For every genuine
directory and histogram the combined circuit gives the sewn network's exact
stable endpoint/width table, occupancy bits, and computed site payloads. -/
theorem serializer_frames (enum : Fin q ≃ I) (pat : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) :
    ∃ C k : ℕ, ∀ (d : ℕ), 1 ≤ d → ∀ (copies sites edges seeds w : ℕ) (home : Fin sites → Fin copies)
      (seed : A ≃ Fin seeds), siteCapacity e sites seeds ≤ 2^w → edgeCapacity e edges seeds ≤ 2^w →
      let B := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ (sf : Frame (BatchPorts q pat S d copies sites seeds) (Fin (siteCapacity e sites seeds) × B))
        (f : Frame (BatchPorts q pat S d copies sites seeds ⊕ CableFields e A edges w)
          (Next B (siteCapacity e sites seeds) (edgeCapacity e edges seeds) w)),
        BatchRows enum pat e S d home sf ∧
        f.size ≤ (1+siteCapacity e sites seeds)*C*(d+1)^k + cost e edges seeds w ∧
        ∀ (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
          (positive : N.layout.Edge → Bool) (old : N.layout.Site ↪ Fin sites) (rows : N.layout.Edge ↪ Fin edges)
          (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
          (first : Fin D × Bool) (hist : Counts e N bin perm) geo c,
          SourceData e N bin perm positive old rows seed dummy first hist (Sum.elim (sf.eval geo) c) →
            Result e N bin perm positive old rows seed dummy first hist (Sum.elim (sf.eval geo) c)
              (f.eval (Sum.elim geo c)) := by
  obtain ⟨C,k,frames⟩ := batchRow_frames enum pat e S
  refine ⟨C,k,?_⟩
  intro d hd copies sites edges seeds w home seed hs he B
  obtain ⟨sf,hgeo,hsize⟩ := frames d hd copies sites seeds home
  obtain ⟨wire,hw,hout⟩ := Successor.exists_frame e B sites edges w seed hs he
  refine ⟨sf,wire.subst (preparedSource e sf),hgeo,?_,?_⟩
  · rw [Frame.subst_size,preparedSource_size]
    exact Nat.add_le_add hsize hw
  · intro N bin perm positive old rows dummy first hist geo c src
    have hv : (wire.subst (preparedSource e sf)).eval (Sum.elim geo c) = wire.eval (Sum.elim (sf.eval geo) c) := by
      funext j; rw [Frame.subst_eval,preparedSource_eval]
    rw [hv]
    exact hout N bin perm positive old rows dummy first hist _ src

/-- Reindex the row's product-address wires to the factor order used by the
oriented segment reader. The finite successor tag is already the same type. -/
def segmentField (enum : Fin q ≃ I) (S : Finset (HyperbolicHost I)) {l lev : ℕ} (hl : lev+1=l) :
    FieldBit (↥S) I (lev+1) → ProductSlots q l ⊕ ↥S :=
  Sum.elim Sum.inr (fun s => .inl (enum.symm s.1,hl ▸ s.2))

omit [NeZero D] in
/-- The actual quotient encoding from the site serializer agrees bit by bit
with the canonical payload expected by the sparse endpoint type join. -/
theorem quotientRow_siteBits (enum : Fin q ≃ Cube D) (S : Finset (HyperbolicHost (Cube D)))
    {l lev : ℕ} (hl : lev+1=l) (x : SurfaceHost (Cube D) (lev+1)) (hx : relative lev x ∈ S) :
    quotientRow enum S lev hl x ∘ segmentField enum S hl = siteBits x hx := by
  subst l
  funext j
  rcases j with t | ⟨i,j⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,segmentField,Sum.elim_inl,quotientRow,siteBits,
      Sum.elim_inr,decide_eq_true_eq,Subtype.ext_iff]
  · simp only [Function.comp_apply,segmentField,Sum.elim_inr,quotientRow,Sum.elim_inl,
      productWires,Equiv.apply_symm_apply,siteBits]

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicRelativeJoined
section
/-!
# Physical meaning of the sparse endpoint join on the successor table

The emitted geometry fields name the actual sewn quotient sites. Consequently
the single sparse join retrieves a canonical pair for each occupied cable and
two copies of the reserved site for each hole. The charge bit remains a
separate input, since the two endpoint lookups do not depend on it.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Epoch Catalog Crossing CombiningStep Cover Cover.AddressCircuit StaticRows PublicEndpoints
open PublicEndpoints.Successor PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D lev V E w : ℕ} {P : Type*} {bits : P → ℕ} {B : Type*} [Fintype B]

/-- Correspondence to the sparse type reader's exact site payload, padded
cable directory and occupancy bit on every stable row. -/
structure GeometryTable (S : Finset (HyperbolicHost (Cube D))) (N : Network D P bits)
    (sites : N.Site ↪ Fin V) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)
    (pos : N.Site → SurfaceHost (Cube D) (lev+1)) (field : FieldBit (↥S) (Cube D) (lev+1) → B)
    (y : Next B V E w → Bool) : Prop where
  /-- Every quotient site is in the fixed successor catalog. -/
  valid : ∀ v, relative lev (pos v) ∈ S
  /-- Addresses and widths of all rows, occupied and padded. -/
  names : PublicEndpoints.Represents N sites rows dummy (y ∘ Sum.inl)
  /-- Cable row occupancy is independent of its width or charge. -/
  occupied : ∀ r, y (.inr r) = true ↔ r ∈ Set.range rows
  /-- Actual site fields in the next-stage reader's wire order. -/
  payload : ∀ v j, y (.inl (.inl (sites v,field j))) = siteBits (pos v) (valid v) j

/-- Physical occupied and padded endpoint pairs read by the sparse join.
The same joined payload works for any choice of downstream charge wires. -/
theorem GeometryTable.join_rows {S : Finset (HyperbolicHost (Cube D))} {N : Network D P bits}
    {sites : N.Site ↪ Fin V} {rows : N.Edge ↪ Fin E} {dummy : Fin E → N.Site}
    {pos : N.Site → SurfaceHost (Cube D) (lev+1)} {field : FieldBit (↥S) (Cube D) (lev+1) → B}
    {y : Next B V E w → Bool} (g : GeometryTable S N sites rows dummy pos field y)
    (charge : Fin E → Bool) (fit : V ≤ 2^w) :
    let input : Raw B V E w w → Bool := Sum.elim charge (y ∘ Sum.inl)
    let output := (expand B w fit).eval input
    (∀ e, output ∘ pairAt field (rows e) =
      endpointBits (pos (N.src e)) (pos (N.dst e)) (g.valid _) (g.valid _)) ∧
    ∀ i, i ∉ Set.range rows → let v := dummy (Packing.Names.rowSlot i)
      output ∘ pairAt field i = endpointBits (pos v) (pos v) (g.valid v) (g.valid v) := by
  intro input out
  exact ⟨expanded_occupied N sites rows dummy pos g.valid field input fit g.names g.payload,
    expanded_unused N sites rows dummy pos g.valid field input fit g.names g.payload⟩

variable {q m : ℕ} [NeZero D] {K : Type*} [Field K] {A : Type} [Fintype A]
variable (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

/-- The source circuit and serializer give exactly the representation consumed
by the sparse geometric join in the next round, for every histogram branch. -/
theorem placement_geometry_of_reads (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) {d copies sites edges seeds w : ℕ}
    (home : Fin sites → Fin copies) {sf : Frame (BatchPorts q pat S d copies sites seeds)
      (Fin (siteCapacity e sites seeds) × (ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)))}
    (batch : BatchRows enum pat e S d home sf) (lev : ℕ) (hl : lev+1=d+2*pat.depth)
    (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
    (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites)
    (rows : N.layout.Edge ↪ Fin edges) (seed : A ≃ Fin seeds)
    (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
    (geo : BatchPorts q pat S d copies sites seeds → Bool)
    (reads : PlacementReads N bin perm enum pat S home g a old seed.toEmbedding geo)
    (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (counts : Counts e N bin perm)
    (c : CableFields e A edges w → Bool)
    (y : Next (ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)) (siteCapacity e sites seeds)
      (edgeCapacity e edges seeds) w → Bool)
    (result : Result e N bin perm positive old rows seed dummy first counts
      (Sum.elim (sf.eval geo) c) y) :
    GeometryTable (pat.nextSites e S) (output e N bin perm positive first counts).layout
      (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first counts rows seed.toEmbedding)
      dummy (g.postSites N bin perm e positive counts) (segmentField enum (pat.nextSites e S) hl) y := by
  have valid := actual_sites e N bin perm positive lev pat S g counts a.copyMotion a.oldLift a.oldDeck
    a.oldType a.moved a.code a.chartEq a.deck a.projects
  refine ⟨valid,result.rows,result.occupied,?_⟩
  intro v j
  let field := segmentField enum (pat.nextSites e S) hl
  have h := batch.placement_rows_of_reads N bin perm enum pat e S home lev hl g a old seed.toEmbedding geo reads
    positive counts v (field j)
  exact (result.sites (_,field j)).trans (h.trans (congrFun
    (quotientRow_siteBits enum (pat.nextSites e S) hl _ (valid v)) j))

/-- The source circuit and serializer give exactly the representation consumed
by the sparse geometric join in the next round, for every histogram branch. -/
theorem placement_geometry (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) {d copies sites edges seeds w : ℕ}
    (home : Fin sites → Fin copies) {sf : Frame (BatchPorts q pat S d copies sites seeds)
      (Fin (siteCapacity e sites seeds) × (ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)))}
    (batch : BatchRows enum pat e S d home sf) (lev : ℕ) (hl : lev+1=d+2*pat.depth)
    (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
    (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites)
    (rows : N.layout.Edge ↪ Fin edges) (seed : A ≃ Fin seeds)
    (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
    (pick : Fin copies → Fin pat.moves) (shift : Fin copies → Cube D → gamma 1)
    (hp : ∀ v, pick (home (old v)) = a.copyMotion v) (hs : ∀ v, shift (home (old v)) = a.oldDeck v)
    (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (counts : Counts e N bin perm)
    (c : CableFields e A edges w → Bool)
    (y : Next (ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)) (siteCapacity e sites seeds)
      (edgeCapacity e edges seeds) w → Bool)
    (result : Result e N bin perm positive old rows seed dummy first counts
      (Sum.elim (sf.eval (placementInput N bin perm enum pat S d lev g a old seed.toEmbedding pick shift)) c) y) :
    GeometryTable (pat.nextSites e S) (output e N bin perm positive first counts).layout
      (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first counts rows seed.toEmbedding)
      dummy (g.postSites N bin perm e positive counts) (segmentField enum (pat.nextSites e S) hl) y := by
  exact placement_geometry_of_reads N bin perm enum pat e S home batch lev hl g a old rows seed dummy _
    (placementInput_reads N bin perm enum pat S d lev g a old seed.toEmbedding pick shift home hp hs)
    positive first counts c y result

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicRelativeCharged
section
/-! # The physical site, pointer and charge banks on the next classifier's input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Epoch Catalog Crossing CombiningStep Cover Cover.AddressCircuit StaticRows PublicEndpoints
open PublicEndpoints.Successor PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D m q lev V E w : ℕ} {P : Type*} {bits : P → ℕ} {B : Type*} [Fintype B]

/-- Exact row contract for the next geometric classifier. Holes have false
charge, width zero, and a duplicate endpoint pointing at their reserved site. -/
structure SegmentReady (S : Finset (HyperbolicHost (Cube D))) (N : Network D P bits)
    (sites : N.Site ↪ Fin V) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)
    (pos : N.Site → SurfaceHost (Cube D) (lev+1)) (field : FieldBit (↥S) (Cube D) (lev+1) → B)
    (mask : N.Edge → Bool) (x : Raw B V E w w → Bool) : Prop where
  /-- Every site belongs to the successor catalog. -/
  valid : ∀ v, relative lev (pos v) ∈ S
  /-- The real stable pointer and width fields, including padding. -/
  names : PublicEndpoints.Represents N sites rows dummy (x ∘ Sum.inr)
  /-- The queried site payload is in the classifier's exact factor order. -/
  payload : ∀ v j, x (.inr (.inl (sites v,field j))) = siteBits (pos v) (valid v) j
  /-- The real post-mask is forwarded on every occupied cable. -/
  charge : ∀ z, x (.inl (rows z)) = mask z
  /-- Empty reserved cable numbers have a false charge. -/
  hole : ∀ i, i ∉ Set.range rows → x (.inl i) = false

/-- The actual charge-bearing frame yields both physical endpoints for a
live cable and the same reserved endpoint twice for a hole. -/
theorem SegmentReady.join_rows {S : Finset (HyperbolicHost (Cube D))} {N : Network D P bits}
    {sites : N.Site ↪ Fin V} {rows : N.Edge ↪ Fin E} {dummy : Fin E → N.Site}
    {pos : N.Site → SurfaceHost (Cube D) (lev+1)} {field : FieldBit (↥S) (Cube D) (lev+1) → B}
    {mask : N.Edge → Bool} {x : Raw B V E w w → Bool}
    (g : SegmentReady S N sites rows dummy pos field mask x) (fit : V ≤ 2^w) :
    let joined := (expand B w fit).eval x
    (∀ e, joined ∘ pairAt field (rows e) =
      endpointBits (pos (N.src e)) (pos (N.dst e)) (g.valid _) (g.valid _)) ∧
    ∀ i, i ∉ Set.range rows → let v := dummy (Packing.Names.rowSlot i)
      joined ∘ pairAt field i = endpointBits (pos v) (pos v) (g.valid v) (g.valid v) := by
  intro out
  exact ⟨expanded_occupied N sites rows dummy pos g.valid field x fit g.names g.payload,
    expanded_unused N sites rows dummy pos g.valid field x fit g.names g.payload⟩

variable {K : Type*} [Field K] [NeZero D] {A : Type} [Fintype A]

set_option maxHeartbeats 1600000 in
/-- Uniform compiled transition from the copy, old-site, seed, interval and
histogram wires to the complete next-classifier input. The geometric batch is
charged once, the serializer once, and three additional gates per cable suffice. -/
theorem uniformOccupiedGeometry_frames (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) :
    ∃ C k : ℕ, ∀ {A : Type} [Fintype A] {P : Type*} {bits : P → ℕ} (d : ℕ), 1 ≤ d → ∀ (copies sites edges seeds w : ℕ)
      (home : Fin sites → Fin copies) (seed : A ≃ Fin seeds),
      siteCapacity e sites seeds ≤ 2^w → edgeCapacity e edges seeds ≤ 2^w →
      let B := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ (sf : Frame (BatchPorts q pat S d copies sites seeds) (Fin (siteCapacity e sites seeds) × B))
        (f : Frame (BatchPorts q pat S d copies sites seeds ⊕ CableFields e A edges w)
          (Fin (edgeCapacity e edges seeds) ⊕ Raw B (siteCapacity e sites seeds) (edgeCapacity e edges seeds) w w)),
        BatchRows enum pat e S d home sf ∧ f.size ≤ (1+siteCapacity e sites seeds)*C*(d+1)^k +
          (cost e edges seeds w + 3*edgeCapacity e edges seeds) ∧
        ∀ (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
          (lev : ℕ) (hl : lev+1=d+2*pat.depth) (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
          (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (rows : N.layout.Edge ↪ Fin edges)
          (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
          (geo : BatchPorts q pat S d copies sites seeds → Bool),
          PlacementReads N bin perm enum pat S home g a old seed.toEmbedding geo →
          ∀ (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (hist : Counts e N bin perm)
            (c : CableFields e A edges w → Bool),
            SourceData e N bin perm positive old rows seed dummy first hist (Sum.elim (sf.eval geo) c) →
            SegmentReady (pat.nextSites e S) (output e N bin perm positive first hist).layout
              (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first hist rows seed.toEmbedding)
              dummy (g.postSites N bin perm e positive hist) (segmentField enum (pat.nextSites e S) hl)
              (postMask N bin perm e positive hist) ((f.eval (Sum.elim geo c)) ∘ Sum.inr) ∧
            ∀ i, f.eval (Sum.elim geo c) (.inl i) = true ↔
              i ∈ Set.range (outputRows e N bin perm positive first hist rows seed.toEmbedding) := by
  obtain ⟨C,k,frames⟩ := batchRow_frames enum pat e S
  refine ⟨C,k,?_⟩
  intro A instA P bits d hd copies sites edges seeds w home seed hs he B
  obtain ⟨sf,hbatch,hsize⟩ := frames d hd copies sites seeds home
  obtain ⟨wire,hw,hout⟩ := Successor.exists_frame e B sites edges w seed hs he
  let read := occupiedSegmentInput e B sites edges w seed wire
  let f := read.subst (preparedSource e sf)
  refine ⟨sf,f,hbatch,?_,?_⟩
  · rw [show f.size = sf.size + read.size by simp [f,preparedSource_size]]
    rw [show read.size = (segmentInput e B sites edges w seed wire).size from occupiedSegmentInput_size ..]
    exact Nat.add_le_add hsize ((segmentInput_size e B sites edges w seed wire).trans (Nat.add_le_add_right hw _))
  intro N bin perm lev hl g a old rows dummy geo reads positive first hist c src
  let z := Sum.elim (sf.eval geo) c
  have result := hout N bin perm positive old rows dummy first hist z src
  have geom := placement_geometry_of_reads N bin perm enum pat e S home hbatch lev hl g a old rows seed dummy geo reads
    positive first hist c (wire.eval z) result
  have heval : f.eval (Sum.elim geo c) = read.eval z := by
    funext j
    simp only [f,Frame.subst_eval,preparedSource_eval,z]
  rw [heval]
  refine ⟨?_,occupiedSegmentInput_occupied e B sites edges w seed wire z N bin perm positive old rows dummy first hist result⟩
  rw [show read.eval z ∘ Sum.inr = (segmentInput e B sites edges w seed wire).eval z from occupiedSegmentInput_raw ..]
  refine ⟨geom.valid,segmentInput_rows e B sites edges w seed wire z N bin perm positive old rows dummy first hist result,
    ?_,segmentInput_charge e B sites edges w seed wire z N bin perm positive old rows dummy first hist src result,
    segmentInput_hole e B sites edges w seed wire z N bin perm positive old rows dummy first hist result⟩
  intro v j
  exact (segmentInput_table e B sites edges w seed wire z _).trans (geom.payload v j)

set_option maxHeartbeats 1600000 in
/-- Uniform compiled transition from the copy, old-site, seed, interval and
histogram wires to the complete next-classifier input. The geometric batch is
charged once, the serializer once, and three additional gates per cable suffice. -/
theorem occupiedGeometry_frames_of_reads (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) :
    ∃ C k : ℕ, ∀ (d : ℕ), 1 ≤ d → ∀ (copies sites edges seeds w : ℕ)
      (home : Fin sites → Fin copies) (seed : A ≃ Fin seeds),
      siteCapacity e sites seeds ≤ 2^w → edgeCapacity e edges seeds ≤ 2^w →
      let B := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ (sf : Frame (BatchPorts q pat S d copies sites seeds) (Fin (siteCapacity e sites seeds) × B))
        (f : Frame (BatchPorts q pat S d copies sites seeds ⊕ CableFields e A edges w)
          (Fin (edgeCapacity e edges seeds) ⊕ Raw B (siteCapacity e sites seeds) (edgeCapacity e edges seeds) w w)),
        BatchRows enum pat e S d home sf ∧ f.size ≤ (1+siteCapacity e sites seeds)*C*(d+1)^k +
          (cost e edges seeds w + 3*edgeCapacity e edges seeds) ∧
        ∀ (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
          (lev : ℕ) (hl : lev+1=d+2*pat.depth) (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
          (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (rows : N.layout.Edge ↪ Fin edges)
          (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
          (geo : BatchPorts q pat S d copies sites seeds → Bool),
          PlacementReads N bin perm enum pat S home g a old seed.toEmbedding geo →
          ∀ (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (hist : Counts e N bin perm)
            (c : CableFields e A edges w → Bool),
            SourceData e N bin perm positive old rows seed dummy first hist (Sum.elim (sf.eval geo) c) →
            SegmentReady (pat.nextSites e S) (output e N bin perm positive first hist).layout
              (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first hist rows seed.toEmbedding)
              dummy (g.postSites N bin perm e positive hist) (segmentField enum (pat.nextSites e S) hl)
              (postMask N bin perm e positive hist) ((f.eval (Sum.elim geo c)) ∘ Sum.inr) ∧
            ∀ i, f.eval (Sum.elim geo c) (.inl i) = true ↔
              i ∈ Set.range (outputRows e N bin perm positive first hist rows seed.toEmbedding) := by
  obtain ⟨C,k,make⟩ := uniformOccupiedGeometry_frames enum pat e S
  exact ⟨C,k,make (A := A) (P := P) (bits := bits)⟩

set_option maxHeartbeats 1600000 in
/-- Uniform compiled transition from the copy, old-site, seed, interval and
histogram wires to the complete next-classifier input. The geometric batch is
charged once, the serializer once, and three additional gates per cable suffice. -/
theorem chargedGeometry_frames_of_reads (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) :
    ∃ C k : ℕ, ∀ (d : ℕ), 1 ≤ d → ∀ (copies sites edges seeds w : ℕ)
      (home : Fin sites → Fin copies) (seed : A ≃ Fin seeds),
      siteCapacity e sites seeds ≤ 2^w → edgeCapacity e edges seeds ≤ 2^w →
      let B := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ (sf : Frame (BatchPorts q pat S d copies sites seeds) (Fin (siteCapacity e sites seeds) × B))
        (f : Frame (BatchPorts q pat S d copies sites seeds ⊕ CableFields e A edges w)
          (Raw B (siteCapacity e sites seeds) (edgeCapacity e edges seeds) w w)),
        BatchRows enum pat e S d home sf ∧ f.size ≤ (1+siteCapacity e sites seeds)*C*(d+1)^k +
          (cost e edges seeds w + 3*edgeCapacity e edges seeds) ∧
        ∀ (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
          (lev : ℕ) (hl : lev+1=d+2*pat.depth) (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
          (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (rows : N.layout.Edge ↪ Fin edges)
          (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
          (geo : BatchPorts q pat S d copies sites seeds → Bool),
          PlacementReads N bin perm enum pat S home g a old seed.toEmbedding geo →
          ∀ (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (hist : Counts e N bin perm)
            (c : CableFields e A edges w → Bool),
            SourceData e N bin perm positive old rows seed dummy first hist (Sum.elim (sf.eval geo) c) →
            SegmentReady (pat.nextSites e S) (output e N bin perm positive first hist).layout
              (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first hist rows seed.toEmbedding)
              dummy (g.postSites N bin perm e positive hist) (segmentField enum (pat.nextSites e S) hl)
              (postMask N bin perm e positive hist) (f.eval (Sum.elim geo c)) := by
  obtain ⟨C,k,frames⟩ := occupiedGeometry_frames_of_reads (P := P) (bits := bits) (A := A) enum pat e S
  refine ⟨C,k,?_⟩
  intro d hd copies sites edges seeds w home seed hs he B
  obtain ⟨sf,f,hbatch,hsize,hr⟩ := frames d hd copies sites edges seeds w home seed hs he
  refine ⟨sf,f.select Sum.inr,hbatch,hsize,?_⟩
  intro N bin perm lev hl g a old rows dummy geo reads positive first hist c src
  have out := (hr N bin perm lev hl g a old rows dummy geo reads positive first hist c src).1
  have eq : (f.select Sum.inr).eval (Sum.elim geo c) = f.eval (Sum.elim geo c) ∘ Sum.inr :=
    funext fun _ => Frame.select_eval ..
  rwa [eq]

set_option maxHeartbeats 1600000 in
/-- Uniform compiled transition from the copy, old-site, seed, interval and
histogram wires to the complete next-classifier input. The geometric batch is
charged once, the serializer once, and three additional gates per cable suffice. -/
theorem chargedGeometry_frames (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) :
    ∃ C k : ℕ, ∀ (d : ℕ), 1 ≤ d → ∀ (copies sites edges seeds w : ℕ)
      (home : Fin sites → Fin copies) (seed : A ≃ Fin seeds),
      siteCapacity e sites seeds ≤ 2^w → edgeCapacity e edges seeds ≤ 2^w →
      let B := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ (sf : Frame (BatchPorts q pat S d copies sites seeds) (Fin (siteCapacity e sites seeds) × B))
        (f : Frame (BatchPorts q pat S d copies sites seeds ⊕ CableFields e A edges w)
          (Raw B (siteCapacity e sites seeds) (edgeCapacity e edges seeds) w w)),
        BatchRows enum pat e S d home sf ∧ f.size ≤ (1+siteCapacity e sites seeds)*C*(d+1)^k +
          (cost e edges seeds w + 3*edgeCapacity e edges seeds) ∧
        ∀ (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
          (lev : ℕ) (hl : lev+1=d+2*pat.depth) (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
          (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (rows : N.layout.Edge ↪ Fin edges)
          (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
          (pick : Fin copies → Fin pat.moves) (shift : Fin copies → Cube D → gamma 1),
          (∀ v, pick (home (old v)) = a.copyMotion v) → (∀ v, shift (home (old v)) = a.oldDeck v) →
          ∀ (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (hist : Counts e N bin perm)
            (c : CableFields e A edges w → Bool),
            let geo := placementInput N bin perm enum pat S d lev g a old seed.toEmbedding pick shift
            SourceData e N bin perm positive old rows seed dummy first hist (Sum.elim (sf.eval geo) c) →
            SegmentReady (pat.nextSites e S) (output e N bin perm positive first hist).layout
              (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first hist rows seed.toEmbedding)
              dummy (g.postSites N bin perm e positive hist) (segmentField enum (pat.nextSites e S) hl)
              (postMask N bin perm e positive hist) (f.eval (Sum.elim geo c)) := by
  obtain ⟨C,k,frames⟩ := chargedGeometry_frames_of_reads (P := P) (bits := bits) (A := A) enum pat e S
  refine ⟨C,k,?_⟩
  intro d hd copies sites edges seeds w home seed hs he B
  obtain ⟨sf,f,hbatch,hsize,hr⟩ := frames d hd copies sites edges seeds w home seed hs he
  refine ⟨sf,f,hbatch,hsize,?_⟩
  intro N bin perm lev hl g a old rows dummy pick shift hp hshift positive first hist c geo src
  exact hr N bin perm lev hl g a old rows dummy geo
    (placementInput_reads N bin perm enum pat S d lev g a old seed.toEmbedding pick shift home hp hshift)
    positive first hist c src

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicParallelFrame
section
/-!
# Merging public tables from a fixed group of successor packs

Child site and cable rows occupy disjoint rectangles. Site payloads, charge
bits and width words are copied by wires. Each endpoint pointer is increased
by the start of its child's site rectangle with one binary addition. No scan
of possible sites or private payloads is required.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open PublicSegments PublicEndpoints Crossing Packing.Word ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {B : Type*} [Fintype B] {copies V E w : ℕ}

/-- Uniform numbering of one rectangular row block per child. -/
def flat (i : Fin copies) (r : Fin V) : Fin (copies*V) := finProdFinEquiv (i,r)

/-- Row offset in the actual increasing integer order. -/
theorem flat_val (i : Fin copies) (r : Fin V) : (flat i r).val = r.val + V*i.val := rfl

/-- Inverting the stable name recovers the child and the original row. -/
theorem unflat_flat (i : Fin copies) (r : Fin V) : finProdFinEquiv.symm (flat i r) = (i,r) :=
  finProdFinEquiv.symm_apply_apply _

/-- All columns read by a parallel merge. The pointer statement applies to
every well-sized address, including those on reserved hole records. -/
structure MergeRows (f : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w)) : Prop where
  /-- Every public bit at every site is passed through, including any auxiliary payload columns. -/
  site : ∀ x i r j, f.eval x (.inr (.inl (flat i r,j))) = x (i,.inr (.inl (r,j)))
  /-- The child charge bits pass through at the corresponding global cable names. -/
  mask : ∀ x i r, f.eval x (.inl (flat i r)) = x (i,.inl r)
  /-- The complete width words pass through bit by bit. -/
  width : ∀ x i r j, f.eval x (.inr (.inr (flat i r,.inl j))) = x (i,.inr (.inr (r,.inl j)))
  /-- A well-sized endpoint address is translated to its child's site rectangle. -/
  address : ∀ x i r side,
    let ptr := PublicEndpoints.address (fun j => x (i,.inr j)) r side
    ptr + V*i.val < 2^w →
      PublicEndpoints.address ((f.eval x) ∘ Sum.inr) (flat i r) side = ptr + V*i.val

private def plus (a : ℕ) : WidthExpr Unit := .binary .add (.field ()) (.const a)

/-- One shared word-adder per source or destination pointer. The bound is
linear in the number of child cable records and quadratic in word width,
independently of the number of other site or cable bits. -/
theorem merge_frames (B : Type*) [Fintype B] (copies V E w : ℕ) :
    ∃ f : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w),
      f.size ≤ 1 + copies*E*600*(w+1)^2 ∧ MergeRows f := by
  let Lane := Fin copies × Fin E × Bool
  let get (z : Lane) (j : Unit × Fin w) : Fin copies × Raw B V E w w :=
    (z.1,.inr (.inr (z.2.1,.inr (z.2.2,j.2))))
  let add (z : Lane) := ((plus (V*z.1.val)).frame w).subst (Frame.initial (get z))
  obtain ⟨bank,hs,he⟩ := exists_parallelFrames add
  let read (p : Raw B (copies*V) (copies*E) w w) : (Fin copies × Raw B V E w w) ⊕ (Σ _ : Lane, Fin w) :=
    match p with
    | .inl u => let r := finProdFinEquiv.symm u; .inl (r.1,.inl r.2)
    | .inr (.inl (u,j)) => let r := finProdFinEquiv.symm u; .inl (r.1,.inr (.inl (r.2,j)))
    | .inr (.inr (u,.inl j)) => let r := finProdFinEquiv.symm u; .inl (r.1,.inr (.inr (r.2,.inl j)))
    | .inr (.inr (u,.inr (side,j))) => let r := finProdFinEquiv.symm u; .inr ⟨(r.1,r.2,side),j⟩
  let f := bank.withInput.select read
  refine ⟨f,?_,⟨?_,?_,?_,?_⟩⟩
  · have bound (z : Lane) : (add z).size ≤ 3*(100*(w+1)^2) := by
      simpa only [add,Frame.subst_size,Frame.initial_size,zero_add,plus,WidthExpr.nodes] using (plus (V*z.1.val)).frame_size w
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => bound i)
    simp only [Finset.sum_const,Finset.card_univ,Lane,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_id] at h
    apply (show f.size = bank.size by simp [f]).le.trans
    apply hs.trans (Nat.add_le_add_left (h.trans_eq ?_) 1)
    ring
  · intro x i r j
    simp only [f,Frame.select_eval,read,unflat_flat,Frame.withInput_eval_inl]
  · intro x i r
    simp only [f,Frame.select_eval,read,unflat_flat,Frame.withInput_eval_inl]
  · intro x i r j
    simp only [f,Frame.select_eval,read,unflat_flat,Frame.withInput_eval_inl]
  · intro x i r side ptr fits
    let z : Unit × Fin w → Bool := fun j => x (i,.inr (.inr (r,.inr (side,j.2))))
    have readWord : (fun j => f.eval x (.inr (.inr (flat i r,.inr (side,j))))) =
        ((plus (V*i.val)).frame w).eval z := by
      funext j
      simp only [f,read,Frame.select_eval,unflat_flat,Frame.withInput_eval_inr,he,add,Frame.subst_eval]
      exact congrArg (fun y => ((plus (V*i.val)).frame w).eval y j) (funext fun k => Frame.initial_eval _ _ _)
    change value (fun j => f.eval x (.inr (.inr (flat i r,.inr (side,j))))) = _
    rw [readWord]
    have hfit : (plus (V*i.val)).Fits w (fun t => value (fun j => z (t,j))) := by
      change ptr < 2^w ∧ V*i.val < 2^w ∧ ptr + V*i.val < 2^w
      omega
    exact (plus (V*i.val)).frame_value w z hfit

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicParallelNames
section
/-!
# Stable geometry and cable names across the disjoint union of packs

The public rectangles use the product ordering of copy and row. A hole in
the union belongs to exactly one child's rectangle and points at the very
same child dummy site. This remains true when the allocator internally
permutes its padded slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open Cover PublicSegments PublicEndpoints PublicRelative Crossing Packing Packing.Names Epoch Catalog ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {copies V E w D lev : ℕ} {B : Type*} [Fintype B] {P : Type} {bits : P → ℕ} {R : Type*}

/-- Stable names for a sigma family of site or cable records. -/
def parallelName {X : Fin copies → Type*} (names : ∀ i, X i ↪ Fin V) :
    (Σ i, X i) ↪ Fin (copies*V) where
  toFun z := flat z.1 (names z.1 z.2)
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have h := finProdFinEquiv.injective eq
    obtain rfl : i=j := congrArg Prod.fst h
    obtain rfl : x=y := (names i).injective (congrArg Prod.snd h)
    rfl

/-- Occupancy of a global rectangle entry is exactly occupancy of the local row. -/
theorem parallelName_mem {X : Fin copies → Type*} (names : ∀ i, X i ↪ Fin V)
    (i : Fin copies) (r : Fin V) :
    flat i r ∈ Set.range (parallelName names) ↔ r ∈ Set.range (names i) := by
  constructor
  · rintro ⟨⟨j,v⟩,h⟩
    have hh := finProdFinEquiv.injective h
    obtain rfl : j=i := congrArg Prod.fst hh
    exact ⟨v,congrArg Prod.snd hh⟩
  · rintro ⟨v,rfl⟩
    exact ⟨⟨i,v⟩,rfl⟩

noncomputable def slotNumber (n : ℕ) : Fin n ≃ Fin n :=
  (Fintype.equivFin (Fin n)).trans (finCongr (Fintype.card_fin n))

/-- Reserved site of the global padded slot. Undo the global slot permutation
before reading the child, then apply the local slot permutation. -/
noncomputable def parallelDummy {X : Fin copies → Type*} (dummy : ∀ i, Fin E → X i)
    (r : Fin (copies*E)) : Σ i, X i :=
  let z := finProdFinEquiv.symm (slotNumber _ r)
  ⟨z.1,dummy z.1 (rowSlot z.2)⟩

/-- The site behind a global hole is precisely the reserved site in its child. -/
theorem parallelDummy_slot {X : Fin copies → Type*} (dummy : ∀ i, Fin E → X i)
    (i : Fin copies) (r : Fin E) :
    parallelDummy dummy (rowSlot (flat i r)) = ⟨i,dummy i (rowSlot r)⟩ := by
  have h : slotNumber _ (rowSlot (flat i r)) = flat i r := (slotNumber _).apply_symm_apply _
  exact congrArg (fun z : Fin copies × Fin E => (⟨z.1,dummy z.1 (rowSlot z.2)⟩ : Σ i, X i))
    ((congrArg finProdFinEquiv.symm h).trans (unflat_flat i r))

variable (input : Fin copies → Pack D P bits R)
variable (sites : ∀ i, (input i).layout.Site ↪ Fin V) (rows : ∀ i, (input i).layout.Edge ↪ Fin E)
variable (dummy : ∀ i, Fin E → (input i).layout.Site)

private theorem stored_occupied {P' : Type*} {b' : P' → ℕ} (N : Network D P' b')
    (s : N.Site ↪ Fin V) (r : N.Edge ↪ Fin E) (pad : Fin E → N.Site)
    (e : N.Edge) (side : Bool) : storedSite N s r pad (r e) side = s (if side then N.src e else N.dst e) := by
  cases side
  · exact congrArg s (dst_slot N r pad e)
  · exact congrArg s (src_slot N r pad e)

private theorem stored_unused {P' : Type*} {b' : P' → ℕ} (N : Network D P' b')
    (s : N.Site ↪ Fin V) (r : N.Edge ↪ Fin E) (pad : Fin E → N.Site)
    (i : Fin E) (hi : i ∉ Set.range r) (side : Bool) : storedSite N s r pad i side = s (pad (rowSlot i)) := by
  cases side
  · exact congrArg s (unused_row N r pad i hi).2.1
  · exact congrArg s (unused_row N r pad i hi).1

/-- The parallel padded source or destination site is the child padded site at the exact global offset. -/
theorem storedSite_parallel (i : Fin copies) (r : Fin E) (side : Bool) :
    storedSite (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy) (flat i r) side =
      flat i (storedSite (input i).layout (sites i) (rows i) (dummy i) r side) := by
  by_cases h : r ∈ Set.range (rows i)
  · obtain ⟨u,rfl⟩ := h
    change storedSite _ _ _ _ (parallelName rows ⟨i,u⟩) side = _
    refine (stored_occupied (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy) ⟨i,u⟩ side).trans ?_
    refine Eq.trans ?_ (congrArg (flat i) (stored_occupied (input i).layout (sites i) (rows i) (dummy i) u side)).symm
    cases side <;> rfl
  · rw [stored_unused (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy)
      (flat i r) (fun hh => h ((parallelName_mem rows i r).mp hh)) side,
      stored_unused (input i).layout (sites i) (rows i) (dummy i) r h side,
      parallelDummy_slot]
    rfl

/-- Width at every global row, including a hole, is exactly the child row's width. -/
theorem storedWidth_parallel (i : Fin copies) (r : Fin E) :
    storedWidth (parallelPacks input).layout (parallelName rows) (parallelDummy dummy) (flat i r) =
      storedWidth (input i).layout (rows i) (dummy i) r := by
  by_cases h : r ∈ Set.range (rows i)
  · obtain ⟨u,rfl⟩ := h
    exact (width_slot (parallelPacks input).layout (parallelName rows) (parallelDummy dummy) ⟨i,u⟩).trans
      (width_slot (input i).layout (rows i) (dummy i) u).symm
  · exact (unused_row (parallelPacks input).layout (parallelName rows) (parallelDummy dummy) (flat i r)
      (fun hh => h ((parallelName_mem rows i r).mp hh))).2.2.trans ((unused_row (input i).layout (rows i) (dummy i) r h).2.2.symm)

/-- The global public arrays preserve the complete actual parallel layout,
all opaque payload fields, live masks, false hole masks and local geometric
catalogs. The only width condition concerns the size of the combined site IDs. -/
theorem merge_ready {S : Finset (HyperbolicHost (Cube D))}
    (pos : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (lev+1))
    (field : FieldBit (↥S) (Cube D) (lev+1) → B) (mask : ∀ i, (input i).layout.Edge → Bool)
    (x : Fin copies → Raw B V E w w → Bool)
    (hchild : ∀ i, SegmentReady S (input i).layout (sites i) (rows i) (dummy i) (pos i) field (mask i) (x i))
    (fit : copies*V ≤ 2^w) {f : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w)}
    (merge : MergeRows f) :
    SegmentReady S (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy)
      (fun v => pos v.1 v.2) field (fun c => mask c.1 c.2) (f.eval fun z => x z.1 z.2) := by
  let z : Fin copies × Raw B V E w w → Bool := fun t => x t.1 t.2
  refine ⟨fun v => (hchild v.1).valid v.2,⟨?_,?_⟩,?_,?_,?_⟩
  · intro j side
    obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective j
    change address ((f.eval z) ∘ Sum.inr) (flat i r) side = _
    let v := storedSite (input i).layout (sites i) (rows i) (dummy i) r side
    have hloc : address (fun b => z (i,.inr b)) r side = v.val := (hchild i).names.addresses r side
    have hbound : v.val + V*i.val < 2^w := (flat i v).isLt.trans_le fit
    refine (merge.address z i r side (hloc ▸ hbound)).trans ?_
    rw [hloc]
    exact (congrArg Fin.val (storedSite_parallel input sites rows dummy i r side)).symm
  · intro j
    obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective j
    change value (fun b => f.eval z (.inr (.inr (flat i r,.inl b)))) = _
    simp only [merge.width,z]
    exact ((hchild i).names.widths r).trans (storedWidth_parallel input rows dummy i r).symm
  · rintro ⟨i,v⟩ j
    exact (merge.site z i (sites i v) (field j)).trans ((hchild i).payload v j)
  · rintro ⟨i,e⟩
    exact (merge.mask z i (rows i e)).trans ((hchild i).charge e)
  · intro j hj
    obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective j
    exact (merge.mask z i r).trans ((hchild i).hole r (fun hh => hj ((parallelName_mem rows i r).mpr hh)))

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancyMerge
section
/-! # Merging the independent cable presence column

Each child occupies one public rectangle. Its presence column follows the same
permutation as its cable rows, while the existing merge translates its pointers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open PublicSegments Crossing
open VPVNP.VerifierNetwork (Frame)

variable {B X : Type*} [Fintype B] [Fintype X] {copies V E w : ℕ}

/-- One Boolean frame for presence and the existing merged table. Presence is direct wiring. -/
noncomputable def occupiedMerge
    (merge : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w)) :
    Frame (Fin copies × (Fin E ⊕ Raw B V E w w)) (Fin (copies*E) ⊕ Raw B (copies*V) (copies*E) w w) :=
  let child : Frame (Fin copies × (Fin E ⊕ Raw B V E w w)) (Fin copies × Raw B V E w w) :=
    Frame.initial fun z => (z.1,.inr z.2)
  (merge.subst child).withInput.select (Sum.elim (fun j =>
    let z := finProdFinEquiv.symm j
    Sum.inl (z.1,Sum.inl z.2)) Sum.inr)

/-- The merged table uses no extra gates for the presence column. -/
theorem occupiedMerge_size
    (merge : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w)) :
    (occupiedMerge merge).size = merge.size := by
  simp [occupiedMerge]

variable (merge : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w))
variable (x : Fin copies × (Fin E ⊕ Raw B V E w w) → Bool)

/-- The merged segment table is precisely the ordinary merger applied to the child tables. -/
theorem occupiedMerge_raw :
    (occupiedMerge merge).eval x ∘ Sum.inr = merge.eval (fun z => x (z.1,.inr z.2)) := by
  funext j
  simp only [Function.comp_apply,occupiedMerge,Frame.select_eval,Sum.elim_inr,Frame.withInput_eval_inr,Frame.subst_eval]
  apply congrArg (fun t => merge.eval t j)
  funext z
  exact Frame.initial_eval _ _ _

/-- Reading the presence column at a flat row reads the corresponding child bit. -/
theorem occupiedMerge_flag (i : Fin copies) (r : Fin E) :
    (occupiedMerge merge).eval x (.inl (flat i r)) = x (i,.inl r) := by
  simp only [occupiedMerge,Frame.select_eval,Sum.elim_inl,unflat_flat,Frame.withInput_eval_inl]

/-- The global presence bit holds exactly on the stable names of the parallel layout. -/
theorem occupiedMerge_occupied {Edge : Fin copies → Type*} (rows : ∀ i, Edge i ↪ Fin E)
    (present : ∀ i r, x (i,.inl r) = true ↔ r ∈ Set.range (rows i))
    (j : Fin (copies*E)) :
    (occupiedMerge merge).eval x (.inl j) = true ↔ j ∈ Set.range (parallelName rows) := by
  obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [show finProdFinEquiv (i,r) = flat i r from rfl,occupiedMerge_flag,present,parallelName_mem]

/-- Build every occupied child once before applying the merged directory reader.
The budget includes the shared pointer-offset circuit and no additional occupancy gates. -/
theorem occupied_children_frames (child : Fin copies → Frame X (Fin E ⊕ Raw B V E w w)) :
    ∃ (g : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w))
      (out : Frame X (Fin (copies*E) ⊕ Raw B (copies*V) (copies*E) w w)),
      MergeRows g ∧ out.size ≤ 2 + (∑ i, (child i).size) + copies*E*600*(w+1)^2 ∧
      ∀ y, out.eval y = (occupiedMerge g).eval (fun z => (child z.1).eval y z.2) := by
  obtain ⟨g,hg,hr⟩ := merge_frames B copies V E w
  obtain ⟨f,hf,he⟩ := exists_parallelFrames child
  let bank := f.select (fun j : Fin copies × (Fin E ⊕ Raw B V E w w) => ⟨j.1,j.2⟩)
  refine ⟨g,(occupiedMerge g).subst bank,hr,?_,?_⟩
  · simp only [Frame.subst_size,occupiedMerge_size,bank,Frame.select_size]
    omega
  · intro y
    have hbank : bank.eval y = fun z => (child z.1).eval y z.2 := by
      funext z
      simp only [bank,Frame.select_eval,he]
    funext j
    rw [Frame.subst_eval,hbank]

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicSubdivisionRows
section
/-!
# Physical row embeddings at epoch boundaries

The sparse rectangles from the capacity recurrence contain the actual sites
and cables. Subdivision preserves all original site IDs and reserves a fixed
range of equality-site and hop numbers for each prior cable, including holes.
Rounding and flattening the external port list leave the same ID maps available.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Epoch Cover Crossing CombiningStep PublicEndpoints PublicParallel Adaptive Packing
open scoped Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ}

/-- Concrete embeddings of the physical layout into a pair of reserved row arrays. -/
structure Rows (s : Shape) (N : Network D P bits) where
  /-- Stable site row. -/
  site : N.Site ↪ Fin s.sites
  /-- Stable cable row, including space for unused IDs. -/
  edge : N.Edge ↪ Fin s.edges

/-- An ordered run of at most `limit` pieces of each physical edge is stored
in the rectangle for that edge's public ID. -/
def stripe {E : Type*} {n limit : ℕ} (row : E ↪ Fin n)
    (length : E → ℕ) (fits : ∀ e, length e ≤ limit) :
    (Σ e, Fin (length e)) ↪ Fin (limit*n) where
  toFun z := Fin.cast (Nat.mul_comm n limit) (flat (row z.1) (Fin.castLE (fits z.1) z.2))
  inj' := by
    rintro ⟨e,i⟩ ⟨f,j⟩ he
    have h := finProdFinEquiv.injective (Fin.cast_injective _ he)
    obtain rfl : e=f := row.injective (congrArg Prod.fst h)
    obtain rfl : i=j := Fin.ext (congrArg (fun v => v.2.val) h)
    rfl

namespace Rows

variable {s : Shape} {N : Network D P bits}

/-- Embed an actual wire subdivision at the precise capacities of the public
recurrence. Source and destination sides of an old cable use the same stripe. -/
def subdivide (old : Rows s N) (r : Network.WireRoutes N) (extra : ℕ)
    (fits : ∀ e, r.interior e ≤ extra) : Rows (s.subdivide extra) (N.subdivide r) where
  site := (old.site.sumMap (stripe old.edge r.interior fits)).trans finSumFinEquiv.toEmbedding
  edge := stripe old.edge (fun e => r.interior e+1) (fun e => Nat.succ_le_succ (fits e))

/-- Retained sites keep their exact integer ID under subdivision. -/
theorem subdivide_old (old : Rows s N) (r : Network.WireRoutes N) (extra : ℕ)
    (fits : ∀ e, r.interior e ≤ extra) (v : N.Site) :
    ((old.subdivide r extra fits).site (.inl v)).val = (old.site v).val := rfl

/-- The `j`th equality site of a real cable is in its fixed reserved stripe. -/
theorem subdivide_inner (old : Rows s N) (r : Network.WireRoutes N) (extra : ℕ)
    (fits : ∀ e, r.interior e ≤ extra) (e : N.Edge) (j : Fin (r.interior e)) :
    ((old.subdivide r extra fits).site (.inr ⟨e,j⟩)).val =
      s.sites + (j.val + extra*(old.edge e).val) := rfl

/-- Hop zero is reserved even for an inactive cable with no inserted sites. -/
theorem subdivide_hop (old : Rows s N) (r : Network.WireRoutes N) (extra : ℕ)
    (fits : ∀ e, r.interior e ≤ extra) (e : N.Edge) (j : Fin (r.interior e+1)) :
    ((old.subdivide r extra fits).edge ⟨e,j⟩).val =
      j.val + (extra+1)*(old.edge e).val := rfl

/-- The route compiler needs at most the fixed number of equality sites from
the move catalog. This includes inactive and zero-width cables. -/
theorem route_interior_le {I : Type*} [Fintype I] {K : Type*} {d : ℕ} {L : ℝ}
    {p : Pack D P bits K} (s : SiteRoutes p I d L) (h : ℝ) (e : p.layout.Edge) :
    (s.routes h).interior e ≤ ⌈L/h⌉₊ := by
  simp [SiteRoutes.routes]
  split <;> omega

/-- Actual equality-subdivided input pack of the new epoch, on these same
reserved site and cable rectangles. -/
noncomputable def siteRoutes {I : Type*} [Fintype I] {K : Type*} [CommSemiring K] {d : ℕ} {L : ℝ}
    {p : Pack D P bits K} (old : Rows s p.layout) (r : SiteRoutes p I d L) (h : ℝ) :
    Rows (s.subdivide ⌈L/h⌉₊) (r.subdivided h).layout :=
  old.subdivide (r.routes h) _ (route_interior_le r h)

/-- Port flattening at a rounded epoch boundary preserves the exact layout
numbers, including the physical row of every original private box. -/
def flatten {k b : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    {p : Pack D (Port k P b) (width bits k b) K} (old : Rows s p.layout) :
    Rows s (flattenPack b p).layout := ⟨old.site,old.edge⟩

/-- Dense physical ranking changes the allocator order but keeps its sparse
query IDs and its entire site table. -/
noncomputable def dense (old : Rows s N) : Rows s (Names.denseLayout N old.edge) :=
  ⟨old.site,densePublicRows N old.edge⟩

/-- Each child has an entire reserved rectangle in the genuine parallel pack. -/
def parallel {fan : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} {p : Fin fan → Pack D P bits K}
    (child : ∀ i, Rows s (p i).layout) : Rows (s.parallel fan) (parallelPacks p).layout :=
  ⟨parallelName (fun i => (child i).site),parallelName (fun i => (child i).edge)⟩

/-- Complete sparse output row embedding at an actual shortening histogram. -/
noncomputable def sew [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (p : Pack D P bits K) {A : Type} [Fintype A] (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (hist : Counts e p bin perm) (first : Fin D × Bool) (old : Rows s p.layout)
    {seeds : ℕ} (seed : A ↪ Fin seeds) :
    Rows (s.sew e seeds) (output e p bin perm positive first hist).layout :=
  ⟨StaticRows.siteRows e p old.site seed,StaticRows.outputRows e p bin perm positive first hist old.edge seed⟩

/-- Counts of physical rows never exceed either reserved rectangle. -/
theorem cards (r : Rows s N) : Fintype.card N.Site ≤ s.sites ∧ Fintype.card N.Edge ≤ s.edges := by
  exact ⟨(Fintype.card_le_of_injective _ r.site.injective).trans_eq (Fintype.card_fin _),
    (Fintype.card_le_of_injective _ r.edge.injective).trans_eq (Fintype.card_fin _)⟩

end Rows
end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0350a
section


-- SOURCE OAI.Computability.BorderVNP.PackedBankHeaderCapacity
section
/-! # Word magnitudes in a bounded seed-site bank

The per-tile estimate bounds every computed paid-box operand and every
origin/terminal header. Even when there are zero selector lanes, a matched
copy count fits because its seed also has a terminal with positive original
width. This uses the cap common to all physical tiles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing Crossing.Profile.Cell Shortening Shortening.CombiningStep Shortening.SeedIntervals
  Shortening.StaticRows BankCircuit Finset
open scoped Classical

theorem slice_le {R : Type*} [Fintype R] (L : BankLayout R) (r : R) (c : SliceColumn) :
    sliceRead L r c ≤ Fintype.card R * L.stride := by
  let d := L.stride
  let rank := (Fintype.equivFin R r).val
  have hr : rank + 1 ≤ Fintype.card R := (Fintype.equivFin R r).isLt
  have hroom := Nat.mul_le_mul_right d hr
  rw [Nat.add_mul,Nat.one_mul] at hroom
  have hbits : active L r ≤ d :=
    single_le_sum (f := fun u => L.copies u * L.lanes u) (fun _ _ => Nat.zero_le _) (mem_univ r)
  cases c with
  | base => change rank*d+0 ≤ Fintype.card R*d; omega
  | padBase => change rank*d+active L r ≤ Fintype.card R*d; omega
  | padWidth => change d-active L r ≤ Fintype.card R*d; omega

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- The same uniform physical capacity bounds all numerical headers, including
both kinds of profile bank and all paid-site bases and multiplicities. -/
theorem header_le_of_tile_cap {T : Type*} (hm : 0 < m)
    (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : ∀ t, localRecords (output e p bin perm positive first q).layout true
      (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
      (fun v => tile v = t) ≤ M)
    (a : A) :
    let j := blocks p.layout bin perm m a
    let h := (q a).val
    (∀ i : Header D e.count, headerWord m (fun k => k.elim j h) i ≤ bound e * M) ∧
      ∀ (i : Fin e.count) (v : (e.net i).Site) (k : PaidBox.Operand (PaidBox.arity e i v)),
        PaidBox.header (PaidBox.widths (e.net i) v) (h i) k ≤ bound e * M := by
  let j := blocks p.layout bin perm m a
  let h := (q a).val
  let B := bound e * M
  have hsite (v : TemplateSite e) : sparse e v + volume e j h v ≤ B :=
    site_le e p bin perm positive first q tile prior payload M cap a v
  have hvol (v : TemplateSite e) : volume e j h v ≤ B := (Nat.le_add_left _ _).trans (hsite v)
  have hsum : ∑ i, h i = j := profileCounts_total e _ q a
  have hterm := hvol (.inr (.inl first))
  change Fintype.card (Unit ⊕ Unit ⊕ Fin e.count) * (terminalLayout j m h).stride ≤ B at hterm
  have hj : j ≤ B := by
    apply le_trans _ hterm
    rw [terminalStride _ _ _ hsum]
    have ha : 0 < Fintype.card (Unit ⊕ Unit ⊕ Fin e.count) := Fintype.card_pos
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_left _ ha)
  refine ⟨?_, ?_⟩
  · intro i
    rcases i with (_ | i) | ⟨(u | r),c⟩
    · exact hj
    · exact ((single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hsum).trans hj
    · rw [origin_word]
      exact (slice_le _ _ _).trans (hvol (.inl ()))
    · rw [terminal_word _ _ _ hsum]
      exact (slice_le _ _ _).trans hterm
  · intro i v k
    have h₁ := hsite (.inr (.inr ⟨i,v⟩))
    let d := PaidBox.arity e i v
    let b := Fintype.card (PaidBox.Bundle (e.net i) v)
    change d+1+b + h i * (1+2*d) ≤ B at h₁
    apply (PaidBox.header_le _ _ k).trans
    change h i + h i*d + d ≤ B
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (h i) 2] at h₁
    omega

end Packing.BankCharges

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankProfileWidths
section
/-! # Width admissibility of the physical crossing profile templates

Origin and terminal sites encode an alphabet of size `A` using its ceiling
binary logarithm and supply exactly one histogram field for each alphabet
element. Relocating these ports and adding wiring ties preserves that fact.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Moving physical wire ports leaves the selector width and histogram lengths unchanged. -/
@[simp] theorem Record.profileWidthOK_shift (r : Record) (off : ℕ) :
    (r.shift off).ProfileWidthOK ↔ r.ProfileWidthOK := by cases r <;> rfl

end CellSparse

namespace Crossing.Profile.Cell

open CellSparse

variable {A : ℕ}

/-- A terminal uses the actual histogram alphabet as its selector bound. -/
theorem terminalRecord_widthOK (j b : ℕ) (p : Fin A → ℕ) (s orig : Port) (compact : Fin A → Port) :
    (terminalRecord j b p s orig compact).ProfileWidthOK := by
  simp only [terminalRecord,Record.ProfileWidthOK,List.length_ofFn]
  exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

/-- The reference profile and all selector equality records at an origin have admissible widths. -/
theorem originRecords_widthOK {P : Type} [Fintype P] (j : ℕ) (p : Fin A → ℕ) (first : P) (spokes : P → Port) :
    ∀ r ∈ originRecords j p first spokes, r.ProfileWidthOK := by
  simp only [originRecords,List.forall_mem_cons,List.forall_mem_ofFn_iff,Record.ProfileWidthOK,List.length_ofFn]
  exact ⟨Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le,fun _ => trivial⟩

end Crossing.Profile.Cell

namespace Packing.BankCircuit

open CellSparse Crossing.Profile.Cell

/-- Padding rows in an origin's physical header do not introduce a new profile. -/
theorem originList_widthOK {D A : ℕ} (b : ℕ) (w : Header D A → ℕ) (first : Fin D × Bool) :
    ∀ r ∈ originList b w first, r.ProfileWidthOK := by
  rw [originList,List.forall_mem_append]
  refine ⟨originRecords_widthOK _ _ _ _,?_⟩
  simp [allRows,readPadding,Record.ProfileWidthOK]

/-- The physical terminal header adds zero pins to its admissible profile record. -/
theorem terminalList_widthOK {D A : ℕ} (b : ℕ) (w : Header D A → ℕ) :
    ∀ r ∈ terminalList b w, r.ProfileWidthOK := by
  rw [terminalList,List.forall_mem_cons]
  refine ⟨terminalRecord_widthOK ..,?_⟩
  simp [allRows,readPadding,Record.ProfileWidthOK]

end Packing.BankCircuit

namespace Packing.BankPacket

open CellSparse BankCircuit

/-- The origin packet decoded from the native site operand fields meets the compiler width condition. -/
theorem origin_read_widthOK {D A : ℕ} (b : ℕ) (x : SiteInput D A → ℕ) (first : Fin D × Bool) :
    ∀ r ∈ (origin (A := A) b first).map (RecordCode.read x), r.ProfileWidthOK := by
  rw [origin_read,List.forall_mem_append,List.forall_mem_map]
  refine ⟨fun r hr => (r.profileWidthOK_shift _).mpr (originList_widthOK b _ first r hr),?_⟩
  simp [allRows,bind,Record.ProfileWidthOK]

/-- A decoded terminal packet meets the same condition after all address shifts and feeder ties. -/
theorem terminal_read_widthOK {D A : ℕ} (b : ℕ) (x : SiteInput D A → ℕ) :
    ∀ r ∈ (terminal (D := D) (A := A) b).map (RecordCode.read x), r.ProfileWidthOK := by
  rw [terminal_read,List.forall_mem_append,List.forall_mem_map]
  refine ⟨fun r hr => (r.profileWidthOK_shift _).mpr (terminalList_widthOK b _ r hr),?_⟩
  simp [bind,Record.ProfileWidthOK]

end Packing.BankPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankProfileRowSize
section
/-! # Public scalar field count per site template

The alphabet size is fixed by the paid crossing identity before the input length
is selected. The number of scalars in a single origin or terminal row therefore
has a uniform bound independent of the values loaded from the physical header.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Relocation preserves the number of source scalars in every wiring record. -/
@[simp] theorem Record.packet_length_shift (r : Record) (off : ℕ) :
    (Packet.record (r.shift off)).length = (Packet.record r).length := by
  cases r with
  | profile c p w hs rs => simp only [shift,Packet.record_profile_length,List.length_map]
  | zero | equal | box => rfl

end CellSparse

namespace Packing.BankCircuit

open CellSparse Crossing.Profile.Cell

/-- One source profile plus one scalar-field-bounded equality or zero pin per spoke. -/
theorem originList_row_size {D A : ℕ} (b : ℕ) (w : Header D A → ℕ) (first : Fin D × Bool) :
    ∀ r ∈ originList b w first, (Packet.record r).length ≤ 16*(A+1) := by
  simp only [originList,originRecords,List.forall_mem_append,List.forall_mem_cons,allRows,List.forall_mem_ofFn_iff,
    Packet.record_profile_length,List.length_ofFn,List.length_nil,Nat.mul_zero,Nat.add_zero]
  refine ⟨⟨by omega,fun _ => ?_⟩,fun _ => ?_⟩
  · change 9 ≤ _; omega
  · change 6 ≤ _; omega

/-- A terminal carries one route and one advertised multiplicity per fixed alphabet symbol. -/
theorem terminalList_row_size {D A : ℕ} (b : ℕ) (w : Header D A → ℕ) :
    ∀ r ∈ terminalList b w, (Packet.record r).length ≤ 16*(A+1) := by
  simp only [terminalList,terminalRecord,Crossing.Profile.Cell.routes,List.forall_mem_cons,allRows,
    List.forall_mem_ofFn_iff,Packet.record_profile_length,List.length_ofFn]
  exact ⟨by omega,fun _ => show 6 ≤ 16*(A+1) by omega⟩

end Packing.BankCircuit

namespace Packing.BankPacket

open CellSparse BankCircuit

/-- The bound holds for each actual emitted and relocated physical origin row. -/
theorem origin_read_row_size {D A : ℕ} (b : ℕ) (x : SiteInput D A → ℕ) (first : Fin D × Bool) :
    ∀ r ∈ (origin (A := A) b first).map (RecordCode.read x), (Packet.record r).length ≤ 16*(A+1) := by
  rw [origin_read,List.forall_mem_append,List.forall_mem_map]
  simp only [Record.packet_length_shift,allRows,List.forall_mem_ofFn_iff]
  exact ⟨originList_row_size _ _ _,fun _ => show 9 ≤ 16*(A+1) by omega⟩

/-- Each actual terminal row satisfies the same bound after its address shifts and ties. -/
theorem terminal_read_row_size {D A : ℕ} (b : ℕ) (x : SiteInput D A → ℕ) :
    ∀ r ∈ (terminal (D := D) (A := A) b).map (RecordCode.read x), (Packet.record r).length ≤ 16*(A+1) := by
  rw [terminal_read,List.forall_mem_append,List.forall_mem_map]
  simp only [Record.packet_length_shift,List.forall_mem_cons,List.forall_mem_ofFn_iff]
  exact ⟨terminalList_row_size _ _, show 9 ≤ 16*(A+1) by omega, fun _ => show 9 ≤ 16*(A+1) by omega⟩

end Packing.BankPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInverseSeeds
section
/-! # Public inverse-permutation reads for hook destinations

The pool of direction d in bin a belongs to the seed at the inverse-permuted address. One
fixed table per direction suffices, independently of the actual bins of the live cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open PackedHistogram VPVNP.VerifierNetwork ParseBatchSort Shortening

/-- Obtain all inverse seed addresses in a single parallel batch of sort-and-scan reads. -/
theorem inverse_seed_frames {A : Type} {U σ : Type*} [Fintype A] [Fintype U] [Fintype σ]
    (D k w : ℕ) (p : PublicPopulation.Pins U σ k w) (code : A ↪ Fin (2^k))
    (name : A → Fin (2^w)) (perm : Fin D → Equiv.Perm A) :
    let n := Fintype.card A + Fintype.card U
    ∃ f : Frame σ (U × Fin D × Fin w),
      f.size ≤ 1 + D * (2*(n+1)*PublicPopulation.laneCost (Nat.clog 2 n) k w) ∧
      ∀ (x : σ → Bool) u a, value (x ∘ p.key u) = (code a).val →
        ∀ d, value (fun j => f.eval x (u,d,j)) = (name ((perm d).symm a)).val := by
  intro n
  let row (d : Fin D) := PackedLookup.lookup (layout A U) code
    (fun a => fixed (name ((perm d).symm a))) (fun u j => .input (p.key u j))
  obtain ⟨g,hg,eg⟩ := Crossing.exists_parallelFrames row
  refine ⟨g.select (fun z => ⟨z.2.1,z.1,z.2.2⟩),?_,?_⟩
  · have pad : 2^(Nat.clog 2 n) ≤ 2*(n+1) := by
      by_cases hz : n = 0
      · simp [hz]
      · exact (layout_size A U (Nat.pos_of_ne_zero hz)).le.trans (by dsimp [n]; omega)
    have hr (d : Fin D) : (row d).size ≤ 2*(n+1)*PublicPopulation.laneCost (Nat.clog 2 n) k w := by
      apply (queries_size _ _ _ _ 3 (by decide)
        (fun _ _ => by change 1 ≤ 3; decide)
        (fun _ _ => by change 1 ≤ 3; decide)
        (fun _ _ => by change 1 ≤ 3; decide)).trans
      exact Nat.mul_le_mul_right _ pad
    rw [Frame.select_size]
    exact hg.trans (Nat.add_le_add_left (by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun d _ => hr d)) 1)
  · intro x u a hu d
    simp only [Frame.select_eval,eg]
    exact (PackedLookup.lookup_value (layout A U) code (fun a => fixed (name ((perm d).symm a)))
      (fun u j => .input (p.key u j)) x u a hu).trans (fixed_value _ _)

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedLiveCuts
section
/-! # Boolean interval clipping on the physical sparse cable table

On an occupied charged cable, all inputs come from actual sort-and-scan circuits. On an
uncharged cable the same fragment uses its full-width tail. Virtual holes can contain
arbitrary old words. They impose no predicate on the other rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CutCircuit

open Crossing Shortening Shortening.SeedIntervals ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin
open scoped Classical

private abbrev Stage (σ : Type*) (D M w : ℕ) := σ ⊕ ((Fin M × Fin w) ⊕ (Fin M × (Band D × Bool) × Fin w))

private def inputFormula {σ : Type*} {D M k w : ℕ} (p : PublicPopulation.Pins (Fin M) σ k w)
    (z : (Fin M × Band D) × Input × Fin w) : Expr (Stage σ D M w) :=
  let u := z.1.1
  let b := z.1.2
  let j := z.2.2
  let width := StatementCircuit.Expr.input (.inl (p.width u j))
  let active := StatementCircuit.Expr.input (.inl (p.active u))
  match z.2.1 with
  | .width => width
  | .start => .and active (.input (.inr (.inl (u,j))))
  | .lo => .and active (.input (.inr (.inr (u,(b,false),j))))
  | .hi => mux active (.input (.inr (.inr (u,(b,true),j))))
      (if b.isNone then width else .const false)

private theorem formula_size {σ : Type*} {D M k w : ℕ} (p : PublicPopulation.Pins (Fin M) σ k w)
    (z : (Fin M × Band D) × Input × Fin w) : (inputFormula p z).size ≤ 12 := by
  rcases z with ⟨⟨u,b⟩, f,j⟩
  cases f <;> cases b <;> simp [inputFormula,mux,StatementCircuit.Expr.size]

private theorem zeroValue (w : ℕ) : value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [value,ih]

/-- One computed layout of all old band starts, spans and matched ordinals. The same layout
works for every geometric network represented by the raw words and any previous history. -/
theorem live_cut_frames (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C e : ℕ, ∀ (M k w : ℕ) {A : Type} {σ : Type*} [Fintype A] [Fintype σ]
      (p : PublicPopulation.Pins (Fin M) σ k w) (code : A ↪ Fin (2^k)) (perm : Fin D → Equiv.Perm A),
      ∃ f : Frame σ ((Fin M × Band D) × Result × Fin w),
        f.size ≤ (PublicPopulation.offsets p).size +
          PoolCircuit.scatterCost (Fintype.card A) M D C e k w +
          M*Fintype.card (Band D)*(48*w) + 1 + M*Fintype.card (Band D)*(3300*(w+1)^2) ∧
        ∀ {P : Type*} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option A)
          (slot : N.Edge ↪ Fin M) (x : σ → Bool),
          PublicPopulation.Represents p N bin slot code x → (∀ a, count N bin a < 2^w) →
          (∀ c, value (x ∘ p.width (slot c)) = N.width c) →
          ∀ c b r, value (fun j => f.eval x ((slot c,b),r,j)) =
            r.read (liveDescriptor N slot bin perm m (fun a => (code a).val) c b) := by
  obtain ⟨C,e,sc⟩ := PoolCircuit.scatter_frames D m hm
  refine ⟨C,e,fun M k w A σ _ _ p code perm => ?_⟩
  obtain ⟨bounds,hb,eb⟩ := sc k w p code perm
  let joined := parallelFrame (Frame.initial (id : σ → σ)) (parallelFrame (PublicPopulation.offsets p) bounds)
  let inputs := joined.step (inputFormula (D := D) p)
  obtain ⟨f,hf,ef⟩ := exists_local_cutFrame w inputs
  refine ⟨f,?_,?_⟩
  · have hi := Frame.step_size_le joined (inputFormula (D := D) p) 12 (formula_size p)
    have hcard : Fintype.card Input = 4 := by decide
    simp only [Fintype.card_prod,Fintype.card_fin,hcard,joined,parallelFrame_size,Frame.initial_size,zero_add] at hi
    simp only [Fintype.card_prod,Fintype.card_fin] at hf hb
    change inputs.size ≤ _ at hi
    calc
      _ ≤ inputs.size + 1 + M*Fintype.card (Band D)*(3300*(w+1)^2) := hf
      _ ≤ ((PublicPopulation.offsets p).size + PoolCircuit.scatterCost (Fintype.card A) M D C e k w +
            ((M*Fintype.card (Band D))*(4*w))*12) + 1 + M*Fintype.card (Band D)*(3300*(w+1)^2) :=
        Nat.add_le_add_right (Nat.add_le_add_right (hi.trans (by omega)) _) _
      _ = _ := by ring
  · intro P bits N bin slot x hx fits widths c b r
    let L := Names.denseLayout N slot
    let dense := denseBin N slot bin
    let q := Names.denseSlot N slot c
    let d := liveDescriptor N slot bin perm m (fun a => (code a).val) c b
    have hc : L.width q = N.width c := Names.width_slot N _ _ c
    have hroom := live_fits N slot bin perm m w (fun a => (code a).val) fits c
      ((widths c).symm ▸ value_lt _) b
    apply ef x (slot c,b) d _ hroom.1 hroom.2.1 hroom.2.2 r
    intro field
    cases ha : bin c with
    | none =>
      have inactive : x (p.active (slot c)) = false := (hx.active c).trans (ha ▸ rfl)
      have hfr : d = frozenDescriptor L 0 q b := live_frozen N slot bin perm m _ c ha b
      rw [hfr]
      cases field <;> cases b <;>
        simp [inputs,Frame.step_eval,joined,inputFormula,mux_eval,StatementCircuit.Expr.eval,
          inactive,Input.read,frozenDescriptor,zeroValue]
      all_goals exact (widths c).trans hc.symm
    | some a =>
      have active : x (p.active (slot c)) = true := (hx.active c).trans (ha ▸ rfl)
      have hdense : PublicPopulation.Represents p L dense (denseRows N slot) code x :=
        dense_represents N slot bin p code x hx
      have hd (a : A) : count L dense a < 2^w := (dense_count N slot bin a).trans_lt (fits a)
      have hlabel : dense q = some a := by simpa only [dense,q,denseBin,Function.comp_apply,Equiv.symm_apply_apply] using ha
      have hrow : denseRows N slot q = slot c := by simp [denseRows,q]
      have hget (t : Bool) := eb L dense (denseRows N slot) x hdense hd q a hlabel b t
      rw [hrow] at hget
      have hoff := PublicPopulation.offsets_dense p N bin slot code x hx fits c a ha
      have hfr := live_charged N slot bin perm m (fun a => (code a).val) c a ha b
      change value _ = field.read (liveDescriptor N slot bin perm m _ c b)
      rw [hfr]
      cases field <;>
        simp only [inputs,Frame.step_eval,joined,inputFormula,mux_eval,StatementCircuit.Expr.eval,
          parallelFrame_eval_inl,parallelFrame_eval_inr,Frame.initial_eval,id_eq,active,
          Bool.true_and,ite_true,Input.read,descriptor]
      · exact hoff
      · exact (widths c).trans hc.symm
      · exact hget false
      · exact hget true

end Packing.CutCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicSegmentPhysical
section
/-!
# Public reconstruction for a family of physically placed packs

Following stable endpoint names once yields all four inputs of the moved-row
histogram: exact positive charge, width, the selected oriented type and the
source tile. Padded cables read their own dummy site at both ends and are
inactive irrespective of their saved flag.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.AddressCircuit Epoch Catalog Crossing Packing PreparedBins PackMotions
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D copies q V E k w d : ℕ} {Data : Type*} [Fintype Data]
variable {P : Type} {bits : P → ℕ} {K : Type*}
variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable (enum : Fin q ≃ Cube D)

/-- The positive part of the old geometric charge flag. -/
noncomputable def positiveMask {l : ℕ} (input : Fin copies → Pack D P bits K)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) l)
    (charged : ∀ i, (input i).layout.Edge → Bool) (i : Fin copies) (e : (input i).layout.Edge) : Bool :=
  charged i e && decide (sites i ((input i).layout.src e) ≠ sites i ((input i).layout.dst e))

/-- Width read from the cable record after the shared endpoint join. -/
def widthPin {T : Type*} (i : Fin E) (j : Fin w) : Classified Data T V E k w :=
  .inl (.inr (.inl (.inr (i,.inl j))))

/-- Tile of the joined source endpoint in the public factor ordering. -/
def sourcePin {T : Type*} {l : ℕ} (field : FieldBit (↥S) (Cube D) l → Data)
    (i : Fin E) (j : ProductSlots q l) : Classified Data T V E k w :=
  .inl (pairAt field i (true,.inr (enum j.1,j.2)))

/-- The geometric fields of a reconstructed batch, valid for all occupied
and reserved physical cable names in a common array. -/
structure PhysicalReads {l : ℕ} (hl : 0 < l) (field : FieldBit (↥S) (Cube D) l → Data)
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) l) (L : Labels B input active sites)
    (rows : (parallelPacks input).layout.Edge ↪ Fin E) (y : Classified Data (↥B.types) V E k w → Bool) : Prop where
  /-- The enable wire agrees with the physical positive charge. -/
  live : ∀ e, y (.inr (rows e,.inl ())) = active e.1 e.2
  /-- An unused padded row has zero charge. -/
  empty : ∀ u, u ∉ Set.range rows → y (.inr (u,.inl ())) = false
  /-- The stored width is the old cable width. -/
  widths : ∀ z : Active input active, ParseBatchSort.value (y ∘ widthPin (rows ⟨z.1,z.2.val⟩)) =
    (input z.1).layout.width z.2.val
  /-- The chosen type belongs to the same joint geometric lift used in the shortening step. -/
  kinds : ∀ z : Active input active, (fun t => y (.inr (rows ⟨z.1,z.2.val⟩,.inr t))) = fun t => decide (t=L.kind z)
  /-- The true source tile of the occupied cable is forwarded in its canonical wire encoding. -/
  sources : ∀ z : Active input active, y ∘ sourcePin enum field (rows ⟨z.1,z.2.val⟩) = productWires l
    (fun j => addressAt l hl ((sites z.1 ((input z.1).layout.src z.2.val)) (enum j)))

set_option maxHeartbeats 1200000 in
/-- The circuit precedes the choice of physical inputs, layout, field coefficients,
charged subset, placement, and cable widths. The linear number of padded rows is
multiplied only by the per-row table cost and the shared join's polylog overhead. -/
theorem physical_batch (field : FieldBit (↥S) (Cube D) (d+1) → Data)
    {f : Frame (Bool × FieldBit (↥S) (Cube D) (d+1)) B.types} (row : TypeRow B d f) (fit : V ≤ 2^k) :
    ∃ g : Frame (Raw Data V E k w) (Classified Data (↥B.types) V E k w),
      g.size ≤ 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+Fintype.card Data+1)^3 +
        (1+E*(f.size+2*Fintype.card B.types+3)) ∧
      ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
        (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+1))
        (valid : ∀ i v, relative d (sites i v) ∈ S) (charged : ∀ i, (input i).layout.Edge → Bool)
        (site : (parallelPacks input).layout.Site ↪ Fin V) (rows : (parallelPacks input).layout.Edge ↪ Fin E)
        (dummy : Fin E → (parallelPacks input).layout.Site) (x : Raw Data V E k w → Bool),
        PublicEndpoints.Represents (parallelPacks input).layout site rows dummy (x ∘ Sum.inr) →
        (∀ (v : (parallelPacks input).layout.Site) j, x (.inr (.inl (site v,field j))) =
          siteBits (sites v.1 v.2) (valid _ _) j) →
        (∀ e : (parallelPacks input).layout.Edge, x (.inl (rows e)) = charged e.1 e.2) →
        (∀ i e, charged i e = true → dist (sites i ((input i).layout.src e))
          (sites i ((input i).layout.dst e)) ≤ 2*h) →
        let active := positiveMask input sites charged
        ∃ L : Labels B input active sites, PhysicalReads B enum (Nat.zero_lt_succ d) field input active sites L rows
          (g.eval x) := by
  obtain ⟨g,gs,read⟩ := batch_frames (w := w) (E := E) field f fit
  refine ⟨g,gs,?_⟩
  intro copies P bits K input sites valid charged site rows dummy x names payload mask short active
  let N := (parallelPacks input).layout
  let pos (v : N.Site) := sites v.1 v.2
  let hc (v : N.Site) := valid v.1 v.2
  let y := (expand Data w fit).eval x
  have hh := read x
  have occupied (e : N.Edge) : y ∘ pairAt field (rows e) = cableBits input sites valid e.1 e.2 :=
    expanded_occupied N site rows dummy pos hc field x fit names payload e
  have empty (i : Fin E) (hi : i ∉ Set.range rows) :
      y ∘ pairAt field i = endpointBits (pos (dummy (Names.rowSlot i))) (pos (dummy (Names.rowSlot i))) (hc _) (hc _) :=
    expanded_unused N site rows dummy pos hc field x fit names payload i hi
  have test (z : Active input active) := z.2.property
  simp only [active,positiveMask,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨L,tags⟩ := labels_of_typeRow B input active sites valid row (fun z => (test z).2)
    (fun z => short _ _ (test z).1)
  refine ⟨L,?_,?_,?_,?_,?_⟩
  · intro e
    rw [hh.2,occupied e,mask e]
    apply Bool.eq_iff_iff.mpr
    rw [markRow_enabled]
    constructor
    · rintro ⟨ch,t,ht⟩
      have hn : sites e.1 ((input e.1).layout.src e.2) ≠ sites e.1 ((input e.1).layout.dst e.2) := by
        intro he
        have hz : f.eval (cableBits input sites valid e.1 e.2) = fun _ => false := by
          have zero (a b : SurfaceHost (Cube D) (d+1)) (ha : relative d a ∈ S) (hb : relative d b ∈ S)
              (eq : a=b) : f.eval (endpointBits a b ha hb) = fun _ => false := by
            subst b
            exact row.1 _ _
          exact zero _ _ _ _ he
        simp [hz] at ht
      simp [active,positiveMask,ch,hn]
    · intro ha
      let z : Active input active := ⟨e.1,e.2,ha⟩
      refine ⟨(test z).1,L.kind z,?_⟩
      exact (congrFun (tags z) (L.kind z)).trans (by simp)
  · intro u hu
    rw [hh.2,empty u hu]
    apply Bool.eq_false_iff.mpr
    intro hLive
    obtain ⟨_,t,ht⟩ := (markRow_enabled _ _ _).mp hLive
    simp [row.1] at ht
  · intro z
    let e : N.Edge := ⟨z.1,z.2.val⟩
    have hj := PublicEndpoints.join_occupied N site rows dummy fit names e
    have hw (j : Fin w) : g.eval x (widthPin (rows e) j) =
        (PublicEndpoints.join Data w fit).eval (x ∘ Sum.inr) (.inl (.inr (rows e,.inl j))) :=
      (hh.1 _).trans (expand_join fit x _)
    exact (congrArg ParseBatchSort.value (funext hw)).trans hj.2.2
  · intro z
    let e : N.Edge := ⟨z.1,z.2.val⟩
    funext t
    exact ((hh.2 (rows e) (.inr t)).trans (markRow_tag f _ _ t)).trans
      ((congrFun (congrArg f.eval (occupied e)) t).trans (congrFun (tags z) t))
  · intro z
    let e : N.Edge := ⟨z.1,z.2.val⟩
    funext j
    exact (hh.1 _).trans (congrFun (occupied e) (true,.inr (enum j.1,j.2)))

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicSegmentStage
section
/-!
# Depth-uniform reconstruction of the geometric histogram input

The circuit first receives ordinary stable site/cable arrays. Its outputs
can feed every candidate histogram before the selector, and the chosen-motion
histogram after the selector, by wiring the shared per-pack motion bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.AddressCircuit Epoch Catalog Crossing Packing PreparedBins PackMotions PublicPopulation
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q V E k w copies l n d : ℕ} {Data M : Type*}
variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable (enum : Fin q ≃ Cube D)

/-- Catalogued relative point at an arbitrary positive depth. -/
noncomputable def relativeAt {I : Type*} : (z : ℕ) → 0 < z → SurfaceHost I z → HyperbolicHost I
  | 0, h, _ => False.elim (Nat.lt_irrefl 0 h)
  | z+1, _, x => relative z x

/-- The concrete public encoding of a quotient site at any positive depth. -/
noncomputable def siteAtBits {l : ℕ} (hl : 0 < l) (x : SurfaceHost (Cube D) l)
    (hx : relativeAt l hl x ∈ S) : FieldBit (↥S) (Cube D) l → Bool :=
  Sum.elim (fun u => decide (u=(⟨relativeAt l hl x,hx⟩ : ↥S)))
    (fun z => deckWires l (addressAt l hl (x z.1)) z.2)

/-- Semantics of the raw stable-name processor at one physical depth. -/
def Reconstructs [Fintype Data] (hl : 0 < l) (field : FieldBit (↥S) (Cube D) l → Data)
    (g : Frame (Raw Data V E k w) (Classified Data (↥B.types) V E k w)) : Prop :=
  ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) l)
    (valid : ∀ i v, relativeAt l hl (sites i v) ∈ S) (charged : ∀ i, (input i).layout.Edge → Bool)
    (site : (parallelPacks input).layout.Site ↪ Fin V) (rows : (parallelPacks input).layout.Edge ↪ Fin E)
    (dummy : Fin E → (parallelPacks input).layout.Site) (x : Raw Data V E k w → Bool),
    PublicEndpoints.Represents (parallelPacks input).layout site rows dummy (x ∘ Sum.inr) →
    (∀ (v : (parallelPacks input).layout.Site) j, x (.inr (.inl (site v,field j))) =
      siteAtBits hl (sites v.1 v.2) (valid _ _) j) →
    (∀ e : (parallelPacks input).layout.Edge, x (.inl (rows e)) = charged e.1 e.2) →
    (∀ i e, charged i e = true → dist (sites i ((input i).layout.src e)) (sites i ((input i).layout.dst e)) ≤ 2*h) →
    ∃ L : Labels B input (positiveMask input sites charged) sites, PhysicalReads B enum hl field input
      (positiveMask input sites charged) sites L rows (g.eval x)

/-- Uniform public reader for raw named cables at any deep input level. -/
theorem reconstruct_frames :
    ∃ cut C e : ℕ, ∀ (l : ℕ) (hl : 0 < l), cut ≤ l → ∀ (Data : Type*) [Fintype Data]
      (V E k w : ℕ) (_ : V ≤ 2^k) (field : FieldBit (↥S) (Cube D) l → Data),
      ∃ g : Frame (Raw Data V E k w) (Classified Data (↥B.types) V E k w),
        g.size ≤ 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+Fintype.card Data+1)^3 +
          (1+E*(C*(l+1)^e+2*Fintype.card B.types+3)) ∧ Reconstructs B enum hl field g := by
  obtain ⟨cut,C,e,rows⟩ := totalTypeRow_frames B
  refine ⟨cut,C,e,?_⟩
  intro l hl hc Data inst V E k w fit field
  cases l with
  | zero => omega
  | succ z =>
    obtain ⟨f,hf,row⟩ := rows z hc
    obtain ⟨g,gs,sem⟩ := physical_batch B enum (E := E) (w := w) field row fit
    refine ⟨g,gs.trans ?_,sem⟩
    gcongr

/-- Per-pack candidate and shift bank. -/
abbrev Motion (M : Type*) (q l copies : ℕ) := Fin copies × (M ⊕ ProductSlots q l)

/-- Real data pins for the histogram, with the selection bank on the left and
the reconstructed public rows on the right. -/
def jointPins (home : Fin E → Fin copies) (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data) :
    JointPins (↥B.types) M (Fin E)
      (Motion M q (d+2*n) copies ⊕ Classified Data (↥B.types) V E k w)
      q (d+2*n) (d+2*n+2*n) w copies where
  home := home
  live i := .inr (.inr (i,.inl ()))
  width i j := .inr (widthPin i j)
  kind i t := .inr (.inr (i,.inr t))
  source i j := .inr (sourcePin enum field i j)
  choice i m := .inl (i,.inl m)
  shift i j := .inl (i,.inr j)

/-- Encoded outputs of the common per-pack choice and translation. -/
def motionWires [DecidableEq M] (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck l) :
    Motion M q l copies → Bool := fun z =>
  z.2.elim (fun m => decide (m=pick z.1)) (productWires l (shift z.1 ∘ enum))

/-- A single recovered set of geometric labels feeds all choices of the
motion bank, without redoing a site lookup or a shortest-lift search. -/
theorem jointReads_of_physical [DecidableEq M] {P : Type} {bits : P → ℕ} {K : Type*}
    (home : Fin E → Fin copies) (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data)
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (L : Labels B input active sites) (rows : (parallelPacks input).layout.Edge ↪ Fin E)
    (owner : ∀ e, home (rows e) = e.1) (y : Classified Data (↥B.types) V E k w → Bool)
    (hd : 1 ≤ d) (physical : PhysicalReads B enum (by omega) field input active sites L rows y)
    (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*n)) :
    JointReads B enum (jointPins B enum home field) input active sites L rows pick shift
      (Sum.elim (motionWires enum pick shift) y) hd :=
  ⟨owner,physical.live,physical.empty,physical.widths,physical.kinds,physical.sources,
    fun _ => rfl,fun _ => rfl⟩

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicPopulationCandidatePhysical
section
/-! # Reading a single pack's candidate input from the physical cable table

The shared endpoint join runs once on all packs. For each pack its reserved
row names form the fiber of the static owner map. The candidate histogram
needs exactly this fiber and reads the joined fields through unchanged wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.AddressCircuit Epoch Catalog Crossing Packing PreparedBins PackMotions PublicPopulation
open scoped Classical

variable {D q V E k w copies n d : ℕ} {Data : Type*}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (enum : Fin q ≃ Cube D) (home : Fin E → Fin copies) (i : Fin copies)
    (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data)

/-- Restrict the joined cable table to the stable names owned by one pack. -/
def candidatePins :
    CandidatePins (↥B.types) {u // home u=i} (Classified Data (↥B.types) V E k w) q (d+2*n+2*n) w where
  live u := .inr (u.val,.inl ())
  width u := widthPin u.val
  kind u t := .inr (u.val,.inr t)
  source u := sourcePin enum field u.val

variable {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (rows : (parallelPacks input).layout.Edge ↪ Fin E) (owner : ∀ e, home (rows e) = e.1)

/-- Original edge names in the reserved row fiber of their pack. -/
def candidateSlot : (input i).layout.Edge ↪ {u // home u=i} where
  toFun e := ⟨rows ⟨i,e⟩,owner ⟨i,e⟩⟩
  inj' := by
    intro e f hef
    have h := rows.injective (congrArg Subtype.val hef)
    exact eq_of_heq (Sigma.mk.inj h).2

/-- Every unused name in a pack's row fiber is also unused in the full physical table. -/
theorem candidateSlot_absent (u : {v // home v=i}) (hu : u ∉ Set.range (candidateSlot home i input rows owner)) :
    u.val ∉ Set.range rows := by
  rintro ⟨⟨j,e⟩,eq⟩
  have hi : j=i := (owner ⟨j,e⟩).symm.trans ((congrArg home eq).trans u.property)
  subst j
  exact hu ⟨e,Subtype.ext eq⟩

variable (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (L : Labels B input active sites)

/-- The actual classifier and endpoint join feed every candidate of a pack
before the motion selection stage has produced any outputs. -/
theorem candidateReads_of_physical (y : Classified Data (↥B.types) V E k w → Bool) (hd : 1 ≤ d)
    (physical : PhysicalReads B enum (by omega) field input active sites L rows y) :
    CandidateReads B enum (candidatePins B enum home i field) input active sites L i
      (candidateSlot home i input rows owner) y hd :=
  ⟨fun e => physical.live ⟨i,e⟩, fun u hu => physical.empty u.val (candidateSlot_absent home i input rows owner u hu),
   fun e he => physical.widths ⟨i,e,he⟩, fun e he => physical.kinds ⟨i,e,he⟩,
   fun e he => physical.sources ⟨i,e,he⟩⟩

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0347
section


-- SOURCE OAI.Computability.BorderVNP.PackedDeckCandidateBounds
section
/-! # A logarithmic working width for the varying-norm score -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open PackedDeckScore

variable {B G : Type*} [Fintype G] {m w : ℕ}

/-- Working width sufficient for input counts, cleared mean numerators, and every scalar
charge before summation over relative bins. -/
def choiceBits (N D K L : ℕ) :=
  Nat.log2 (K + L + 3*D*N^2*K^2 + 2*N^2*L*K) + 1

private theorem sum_bound (f : G → ℕ) (K : ℕ) (hk : ∀ g, f g ≤ K) : (∑ g, f g) ≤ Fintype.card G*K := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun g _ => hk g)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] using h

/-- The capacity needed in the score circuit follows from the magnitude of the raw counts and
the common-denominator numerators. -/
theorem charge_fits (D K L : ℕ) (x : Input B G m w → Bool)
    (counts_le : ∀ p t g, inputCounts x p t g ≤ K) (mean_le : ∀ t, meanNumerator x t ≤ L)
    (width : choiceBits (Fintype.card G) D K L ≤ w) (i : Fin m) (neg : Bool) (t : B) :
    charge D x i neg t < 2^w := by
  let n := Fintype.card G
  have h (p) := sum_bound (inputCounts x p t) K (counts_le p t)
  have hs := sum_bound (fun g => inputCounts x (some i) t g * inputCounts x (some i) t g)
    (K*K) (fun g => Nat.mul_le_mul (counts_le _ _ g) (counts_le _ _ g))
  have hc : charge D x i neg t ≤ K + L + 3*D*n^2*K^2 + 2*n^2*L*K := by
    cases neg with
    | false =>
      change D*n*(∑ g, inputCounts x (some i) t g * inputCounts x (some i) t g) +
        2*D*(∑ g, inputCounts x none t g)*(∑ g, inputCounts x (some i) t g) ≤ _
      calc
        _ ≤ D*n*(n*(K*K)) + 2*D*(n*K)*(n*K) := Nat.add_le_add (Nat.mul_le_mul_left _ hs)
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (h none)) (h (some i)))
        _ = 3*D*n^2*K^2 := by ring
        _ ≤ _ := by omega
    | true =>
      change 2*n*(meanNumerator x t)*(∑ g, inputCounts x (some i) t g) ≤ _
      calc
        _ ≤ 2*n*L*(n*K) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (mean_le t)) (h _)
        _ = 2*n^2*L*K := by ring
        _ ≤ _ := by omega
  exact (lt_of_le_of_lt hc Nat.lt_log2_self).trans_le (Nat.pow_le_pow_right (by decide) width)

/-- Input fields are representable at the same working width. -/
theorem fields_fit (N D K L : ℕ) :
    K < 2^choiceBits N D K L ∧ L < 2^choiceBits N D K L := by
  have h : K + L + 3*D*N^2*K^2 + 2*N^2*L*K < 2^choiceBits N D K L := Nat.lt_log2_self
  omega

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckCandidateCost
section
/-! # Linear-in-volume gate bound for the initial finite motion comparison -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open PackedDeckScore

/-- Combined word and address width for the per-candidate moment, bin, and final sum stages. -/
def workBits (B G : Type*) [Fintype B] [Fintype G] (w : ℕ) :=
  batchBits B Unit + batchBits G Unit + w + 1

private theorem sumCost_le (U : Type*) [Fintype U] (s L : ℕ)
    (hl : batchBits U Unit + sumBits U s + 1 ≤ 2*L) :
    queryCost (batchBits U Unit) 0 (sumBits U s) ≤ 2400*(Fintype.card U+2)*L^3 := by
  have hp := PackedHistogram.layout_size U Unit (by simp)
  have hb : 2^batchBits U Unit ≤ 2*(Fintype.card U+2) := by
    change 2^(Nat.clog 2 (Fintype.card U + Fintype.card Unit)) ≤ _
    simp only [Fintype.card_unit] at hp ⊢
    omega
  calc
    _ ≤ 2^batchBits U Unit * (150*(batchBits U Unit+0+sumBits U s+1)^3) := queryCost_le ..
    _ ≤ (2*(Fintype.card U+2)) * (150*(2*L)^3) :=
      Nat.mul_le_mul hb (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simpa using hl) _))
    _ = _ := by ring

/-- The per-channel gate count is linear in tile volume times a polynomial in count width and
logarithmic index width, for fixed relative bin count. -/
theorem channelCost_le (B G : Type*) [Fintype B] [Fintype G] (w C e M z : ℕ) :
    let L := workBits B G w
    channelCost B G w C e M z ≤
      1 + Fintype.card B * (2 + 7200*(Fintype.card G+2)*L^3 + Fintype.card G*(C*(w+1)^e) +
        9*(M*(w+1)^z+w*(16*w+22)+1)) + 2400*(Fintype.card B+2)*L^3 := by
  intro L
  have hg (s : ℕ) (hs : s ≤ 2*w) : batchBits G Unit + sumBits G s + 1 ≤ 2*L := by
    simp only [sumBits, batchBits, Fintype.card_unit, L, workBits]
    omega
  have hb : batchBits B Unit + sumBits B w + 1 ≤ 2*L := by
    simp only [sumBits, batchBits, Fintype.card_unit, L, workBits]
    omega
  have h₁ := sumCost_le G w L (hg w (by omega))
  have h₂ := sumCost_le G (2*w) L (hg _ le_rfl)
  have h₃ := sumCost_le B w L hb
  unfold channelCost scalarCost momentCost
  calc
    _ ≤ 1 + Fintype.card B * (2 + 2*(2400*(Fintype.card G+2)*L^3) + Fintype.card G*(C*(w+1)^e) +
        2400*(Fintype.card G+2)*L^3 + 9*(M*(w+1)^z+w*(16*w+22)+1)) + 2400*(Fintype.card B+2)*L^3 := by gcongr
    _ = _ := by ring

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckWeightedChoice
section
/-!
# Finite motion choice with its actual rational mean

The finite motion candidates are averaged with their rational probabilities
and the subsequent deck translation is uniform. The Boolean frame updates
the running bin means before scoring the candidates. Its output exposes the
updated banks and the ordinal of the first minimizing candidate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckMean

open PackedDeckCandidate PackedDeckScore
open VPVNP.VerifierNetwork (Frame)

/-- All gates in the mean update and finite-motion choice at one pack. -/
def candidateCost (B G : Type*) [Fintype B] [Fintype G] (m w U t C e M z : ℕ) :=
  (1 + Fintype.card B * meanCost G m w U t) + (1 + m*2*channelCost B G w C e M z +
    m*m*(sumBits B w+1)*(16*(sumBits B w+1)+22) + m*((15*(sumBits B w+1)+3)*m+1))

/-- Positive common-denominator weights specialize the mean updater and
score network to the given distribution. The gate constants are independent
of the finite index types, weights, cover size, and working width. -/
theorem weightedChoice_frames :
    ∃ U t C e M z : ℕ, ∀ (m : ℕ) (prob : Fin m → ℚ) (_ : ∀ c, 0 ≤ prob c) (_ : ∑ c, prob c = 1),
      ∃ P : ℕ, 0 < P ∧ ∀ (B G : Type) [Fintype B] [Fintype G] [Group G] (w : ℕ), P < 2^w →
      ∃ f : Frame (Input B G m w) (Input B G m w ⊕ Fin m),
        f.size ≤ candidateCost B G m w U t C e M z ∧
        (∀ x j, f.eval x (.inl (.inl j)) = x (.inl j)) ∧
        ∀ (x : Input B G m w → Bool) (base : B → ℚ) (K A : ℕ),
          (∀ b, ((P * Fintype.card G : ℕ) : ℚ) * base b = meanNumerator x b) →
          (∀ b, meanNumerator x b ≤ A) →
          (∀ s b g, inputCounts x s b g ≤ K) →
          choiceBits (Fintype.card G) (P * Fintype.card G) K (A+P*(Fintype.card G*K)) ≤ w →
          let μ := fun b => mean prob (fun c => inputCounts x (some c)) b 1
          (∀ b, ((P * Fintype.card G : ℕ) : ℚ) * (base b + μ b) =
            meanNumerator (f.eval x ∘ Sum.inl) b) ∧
          ∀ i, f.eval x (.inr i) = true ↔ (List.finRange m).argmin
            (fun j => uniformScore (inputCounts x none) (inputCounts x (some j)) base μ) = some i := by
  obtain ⟨U,t,makeUpdate⟩ := updateFrames
  obtain ⟨C,e,M,z,makeChoice⟩ := exists_choice
  refine ⟨U,t,C,e,M,z,?_⟩
  intro m prob hn hsum
  obtain ⟨P,pnum,hP,hnum,hprob,hmax⟩ := common_probability_denominator prob hn hsum
  refine ⟨P,hP,?_⟩
  intro B G instB instG groupG w hwidth
  have hw : 0 < w := by cases w with | zero => simp at hwidth; omega | succ _ => omega
  let n := Fintype.card G
  let D := P*n
  have hD : 0 < D := Nat.mul_pos hP Fintype.card_pos
  obtain ⟨upd,hu,bank,hup⟩ := makeUpdate B G m w hw pnum (fun c => (hmax c).trans_lt hwidth)
  obtain ⟨select,hs,hselect⟩ := makeChoice B G m w D hD
  let f := select.withInput.subst upd
  refine ⟨f,by simpa [f,candidateCost] using Nat.add_le_add hu hs,?_,?_⟩
  · intro x j
    simp [f,bank]
  · intro x base K A hbase hold hcount hbits
    let μ := fun b => mean prob (fun c => inputCounts x (some c)) b 1
    let L := A+P*(n*K)
    let y := upd.eval x
    have hcounts (s : Option (Fin m)) : inputCounts y s = inputCounts x s := by
      funext b g
      simp [y,inputCounts,bank]
    have htotal (c : Fin m) (b : B) : ∑ g, inputCounts x (some c) b g ≤ n*K := by
      simpa [n] using Finset.sum_le_sum (s := Finset.univ) (fun g _ => hcount (some c) b g)
    have hnext (b : B) : nextNumerator pnum x b ≤ L := by
      apply Nat.add_le_add (hold b)
      simpa [hnum] using weighted_le pnum (fun c => inputCounts x (some c)) b (fun c => htotal c b)
    have hfit : L < 2^w := (fields_fit n D K L).2.trans_le (Nat.pow_le_pow_right (by decide) hbits)
    have hnum' (b : B) : meanNumerator y b = nextNumerator pnum x b := hup x b ((hnext b).trans_lt hfit)
    have hscale (b : B) : (D : ℚ)*(base b+μ b) = meanNumerator y b := by
      rw [hnum']
      exact scaled_update hP hprob (fun c => inputCounts x (some c)) (meanNumerator x) base hbase b 1
    have hcharge : ∀ i neg b, charge D y i neg b < 2^w :=
      charge_fits D K L y (fun s b g => by rw [hcounts]; exact hcount s b g)
        (fun b => (hnum' b).le.trans (hnext b)) hbits
    have hfirst : f.eval x ∘ Sum.inl = y := by funext i; simp [f,y]
    refine ⟨fun b => by rw [hfirst]; exact hscale b,?_⟩
    intro i
    simpa [f,y,hcounts] using hselect y base μ hscale hcharge i

end PackedDeckMean

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckPackBanks
section
/-!
# The two count banks supplied to deck refinement

The prior tile counts pass through on the first channel. A shared one-hot
motion label selects a complete candidate bank for the second channel.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame Expr)
open BinPackingGames.Foundations.Complexity.CookLevin
open PackedDeckCandidate

/-- Count arrays, updated mean numerators, and one-hot finite motion label. -/
abbrev ChoicePins (B : Type*) (q l m w : ℕ) := Input B (Fin q → Deck l) m w ⊕ Fin m

def bankExpr (B : Type*) (q l m w : ℕ) (p : CountBits B q l w) : Expr (ChoicePins B q l m w) :=
  if p.1 then PackedChoiceMux.read Sum.inr (fun j => .inl (.inl (some j,p.2))) else .input (.inl (.inl (none,p.2)))

/-- Realize the choice of a complete candidate array in parallel, one
short multiplexer per selected output bit. -/
noncomputable def packBanks (B : Type*) [Fintype B] (q l m w : ℕ) :
    Frame (ChoicePins B q l m w) (CountBits B q l w) := (Frame.initial id).step (bankExpr B q l m w)

theorem packBanks_size (B : Type*) [Fintype B] (q l m w : ℕ) :
    (packBanks B q l m w).size ≤ Fintype.card (CountBits B q l w)*(4*m+1) := by
  apply (Frame.step_size_le _ _ (4*m+1) ?_).trans_eq (Nat.zero_add _)
  intro p
  unfold bankExpr
  split
  · exact PackedChoiceMux.read_size _ _
  · change 1 ≤ 4*m+1
    omega

/-- The two physical count words exposed by the selected motion. -/
def bankWord {B : Type*} {q l m w : ℕ} (x : Input B (Fin q → Deck l) m w → Bool)
    (j : Fin m) (p : CountBits B q l w) := x (.inl (if p.1 then some j else none,p.2))

theorem packBanks_eval {B : Type*} [Fintype B] {q l m w : ℕ} (y : ChoicePins B q l m w → Bool)
    (x : Input B (Fin q → Deck l) m w → Bool) (j : Fin m)
    (hraw : ∀ p, y (.inl (.inl p)) = x (.inl p)) (hflag : ∀ i, y (.inr i) = true ↔ i=j) :
    (packBanks B q l m w).eval y = bankWord x j := by
  have hid : (Frame.initial id).eval y = y := funext (Frame.initial_eval id y)
  funext p
  rcases p with ⟨s,tail⟩
  cases s <;> simp [packBanks,bankExpr,bankWord,hid,StatementCircuit.Expr.eval,
    PackedChoiceMux.read_eval _ _ y j hflag,hraw]

@[simp] theorem physicalCount_bankWord {B : Type*} {q l m w : ℕ}
    (x : Input B (Fin q → Deck l) m w → Bool) (j : Fin m) (s : Bool) (b : B) (g : Fin q → Deck l) :
    physicalCount (bankWord x j) s b g = inputCounts x (if s then some j else none) b g := rfl

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckPackCost
section
/-!
# Linear-volume cost of the finite pack choice

The high cover contributes one lane per actual product tile. Only its binary
key width enters the polynomial factors in the sorting and scoring costs.
The number of candidates and the number of relative bins are fixed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting PackedDeckScore

private theorem log_lanes (m q l : ℕ) :
    Nat.clog 2 (m*Fintype.card (Fin q → Deck l)+2) ≤ m+2+keyWidth q l := by
  have h : Fintype.card (Fin q → Deck l) ≤ 2^(keyWidth q l) := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (productKey q l).injective
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  calc
    _ ≤ m*2^(keyWidth q l)+2*2^(keyWidth q l) := Nat.add_le_add (Nat.mul_le_mul_left m h)
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    _ = (m+2)*2^(keyWidth q l) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (m+2).lt_two_pow_self.le

private def keyBound (q : ℕ) : TimeBound := .const (90*q) * TimeBound.variable

private theorem key_le (q l w : ℕ) : keyWidth q l ≤ (keyBound q).eval (l+w+1) := by
  change q*(30*(l+1)*3) ≤ 90*q*(l+w+1)
  calc
    _ = 90*q*(l+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private def channelBound (B : Type*) [Fintype B] (q C e M z : ℕ) : TimeBound :=
  let X := TimeBound.variable
  let L := .const (batchBits B Unit) + (keyBound q+3) + X + 1
  let b := Fintype.card B
  1 + .const b * (2 + 7200*3*L^3 + .const C*X^e + 9*(.const M*X^z+X*(16*X+22)+1)) +
    2400 * .const (b+2) * L^3

private theorem channel_le (B : Type*) [Fintype B] (q l w C e M z : ℕ) :
    PackedDeckCandidate.channelCost B (Fin q → Deck l) w C e M z ≤
      Fintype.card (Fin q → Deck l) * (channelBound B q C e M z).eval (l+w+1) := by
  let G := Fin q → Deck l
  let V := Fintype.card G
  let b := Fintype.card B
  let S := l+w+1
  let L := batchBits B Unit + ((keyBound q).eval S+3) + S + 1
  have hv : 1 ≤ V := Fintype.card_pos
  have hw : w+1 ≤ S := by dsimp [S]; omega
  have hw' : w ≤ S := by omega
  have hkey := key_le q l w
  have hlog := log_lanes 1 q l
  have hg : batchBits G Unit ≤ (keyBound q).eval S+3 := by
    change Nat.clog 2 (V+1) ≤ _
    have hl : Nat.clog 2 (V+1) ≤ Nat.clog 2 (V+2) := Nat.clog_mono_right _ (by omega)
    simp only [one_mul] at hlog
    dsimp [S,V,G] at *; omega
  have hL : PackedDeckCandidate.workBits B G w ≤ L := by
    dsimp only [PackedDeckCandidate.workBits,L]; omega
  have hcount : V+2 ≤ 3*V := by omega
  have hscalar : 9*(M*(w+1)^z+w*(16*w+22)+1) ≤ V*(9*(M*S^z+S*(16*S+22)+1)) :=
    (show _ ≤ 9*(M*S^z+S*(16*S+22)+1) by gcongr).trans (Nat.le_mul_of_pos_left _ hv)
  have hsum : 2400*(b+2)*PackedDeckCandidate.workBits B G w^3 ≤ V*(2400*(b+2)*L^3) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL 3)).trans (Nat.le_mul_of_pos_left _ hv)
  apply (PackedDeckCandidate.channelCost_le B G w C e M z).trans
  calc
    _ ≤ V + b*(2*V+7200*(3*V)*L^3+V*(C*S^e)+V*(9*(M*S^z+S*(16*S+22)+1))) +
        V*(2400*(b+2)*L^3) := by
      change 1+b*(2+7200*(V+2)*_+V*(C*(w+1)^e)+9*(M*(w+1)^z+w*(16*w+22)+1))+
        2400*(b+2)*_ ≤ _
      gcongr
      omega
    _ = V*(channelBound B q C e M z).eval S := by
      simp only [channelBound,L,b,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,
        TimeBound.eval_const,TimeBound.eval_numeral,TimeBound.eval_variable]; ring

private def meanBound (m q U t : ℕ) : TimeBound :=
  let X := TimeBound.variable
  let A := .const (m+2) + keyBound q + X + 1
  .const (m+1)*(2*X) + (1 + .const (m+1)*(.const U*X^t) + 2400*.const (m+2)*A^3)

private theorem mean_le (m q l w U t : ℕ) :
    PackedDeckMean.meanCost (Fin q → Deck l) m w U t ≤
      Fintype.card (Fin q → Deck l) * (meanBound m q U t).eval (l+w+1) := by
  let V := Fintype.card (Fin q → Deck l)
  let S := l+w+1
  let A := m+2 + (keyBound q).eval S + S + 1
  have hV : 1 ≤ V := Fintype.card_pos
  have hW : w+1 ≤ S := by dsimp [S]; omega
  have hw : w ≤ S := by omega
  have hn : m*V+1 ≤ (m+1)*V := by rw [add_mul,one_mul]; omega
  have hn' : m*V+1+1 ≤ (m+2)*V := by rw [add_mul]; omega
  have hb : Nat.clog 2 (m*V+1+1)+w+1 ≤ A := by
    change Nat.clog 2 (m*V+2)+w+1 ≤ A
    have h := log_lanes m q l
    have hk := key_le q l w
    dsimp only [A,S,V] at *; omega
  apply (PackedDeckMean.meanCost_le (Fin q → Deck l) m w U t).trans
  calc
    _ ≤ ((m+1)*V)*(2*S) + (V+((m+1)*V)*(U*S^t)+2400*((m+2)*V)*A^3) := by
      change (m*V+1)*(2*w)+(1+(m*V+1)*(U*(w+1)^t)+2400*(m*V+1+1)*_ ) ≤ _
      gcongr
    _ = V*(meanBound m q U t).eval S := by
      simp only [meanBound,A,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,
        TimeBound.eval_numeral,TimeBound.eval_const,TimeBound.eval_variable]; ring

/-- The motion scoring, mean update, and two selected count banks together
cost one factor of actual product-tile volume times a polynomial in the sum
of the cover depth and count width. The polynomial is common to every pack. -/
theorem packCost_uniform (B : Type*) [Fintype B] (q m U t C e M z : ℕ) :
    ∃ D p : ℕ, ∀ l w : ℕ,
      PackedDeckMean.candidateCost B (Fin q → Deck l) m w U t C e M z +
        Fintype.card (CountBits B q l w)*(4*m+1) ≤
          Fintype.card (Fin q → Deck l)*D*(l+w+1)^p := by
  let b := Fintype.card B
  let X := TimeBound.variable
  let A : TimeBound := X + .const (Nat.clog 2 (b+1)) + 1
  let choice : TimeBound := .const (m*m)*A*(16*A+22) + .const m*((15*A+3)*.const m+1)
  let budget := (1 + .const b * meanBound m q U t) +
    (1 + .const (m*2)*channelBound B q C e M z + choice) + .const (2*b)*X*.const (4*m+1)
  obtain ⟨D,p,_,_,hg⟩ := budget.growth
  refine ⟨D,p,?_⟩
  intro l w
  let G := Fin q → Deck l
  let V := Fintype.card G
  let S := l+w+1
  have hV : 1 ≤ V := Fintype.card_pos
  have hw : w ≤ S := by dsimp [S]; omega
  have ha : sumBits B w + 1 ≤ A.eval S := by
    change w + Nat.clog 2 (b+1) + 1 ≤ S + Nat.clog 2 (b+1) + 1; omega
  have hsel : m*m*(sumBits B w+1)*(16*(sumBits B w+1)+22) +
        m*((15*(sumBits B w+1)+3)*m+1) ≤ V*choice.eval S := by
    apply (Nat.le_mul_of_pos_left _ hV).trans'
    change _ ≤ m*m*A.eval S*(16*A.eval S+22)+m*((15*A.eval S+3)*m+1)
    gcongr
  have hcard : Fintype.card (CountBits B q l w) = 2*b*V*w := by
    simp only [CountBits,b,V,G,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]; ring
  have hm := mean_le m q l w U t
  have hc := channel_le B q l w C e M z
  calc
    _ ≤ (V+b*(V*(meanBound m q U t).eval S)) +
        (V + m*2*(V*(channelBound B q C e M z).eval S) + V*choice.eval S) +
        2*b*V*S*(4*m+1) := by
      rw [hcard]
      unfold PackedDeckMean.candidateCost
      rw [Nat.add_assoc (1+m*2*_) (m*m*_ *_) (m*_)]
      gcongr
    _ = V*budget.eval S := by
      simp only [budget,X,TimeBound.eval_mul,TimeBound.eval_add,TimeBound.eval_const,
        TimeBound.eval_variable,TimeBound.eval_numeral]; ring
    _ ≤ _ := by
      simpa only [mul_assoc] using Nat.mul_le_mul_left V (hg S (by dsimp [S]; omega))

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckPackSelection
section
/-! # One circuit selects the finite pack motion and its deck translation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate
open VPVNP.VerifierNetwork (Frame)

/-- The selected motion, its two count banks, and the pullback tile address. -/
abbrev SelectionPins (B : Type*) (q l m w : ℕ) :=
  (ChoicePins B q l m w ⊕ CountBits B q l w) ⊕ Fin (keyWidth q l)

/-- Natural range and mean-bank invariants of the physical input at one pack. -/
structure PackInputFits {B : Type*} (q l m w P K A : ℕ)
    (x : Input B (Fin q → Deck l) m w → Bool) (base : B → ℚ) : Prop where
  /-- The previous accumulator is the cleared numerator of the previous means. -/
  mean : ∀ b, ((P * Fintype.card (Fin q → Deck l) : ℕ) : ℚ)*base b = meanNumerator x b
  /-- Bound on the stored previous numerator. -/
  old : ∀ b, meanNumerator x b ≤ A
  /-- Bounds on physical counts, including the prior bank. -/
  counts : ∀ s b g, inputCounts x s b g ≤ K
  /-- A common bit width for counts and all scalar charge comparisons. -/
  width : let n := Fintype.card (Fin q → Deck l)
    choiceBits n (P*n) K (A+P*(n*K)) ≤ w

/-- Uniform source mean at one tile, independent of the tile by deck averaging. -/
noncomputable def packMean {B : Type*} {q l m w : ℕ} (prob : Fin m → ℚ)
    (x : Input B (Fin q → Deck l) m w → Bool) (b : B) : ℚ :=
  PackedDeckMean.mean prob (fun c => inputCounts x (some c)) b 1

/-- Meaning of every output port, and the conditional-expectation guarantee
of the combined finite-motion and deck choice. -/
structure PackSelected {B : Type*} [Fintype B] {q l m w : ℕ} (P : ℕ) (prob : Fin m → ℚ)
    (x : Input B (Fin q → Deck l) m w → Bool) (base : B → ℚ)
    (y : SelectionPins B q l m w → Bool) (j : Fin m) (h : Fin q → Deck l) : Prop where
  /-- The first minimizing finite motion is the unique flagged ordinal. -/
  flags : ∀ i, y (.inl (.inl (.inr i))) = true ↔ i = j
  /-- Every unselected count bank remains available to subsequent geometric reads. -/
  original : ∀ p, y (.inl (.inl (.inl (.inl p)))) = x (.inl p)
  /-- Both banks of the selected comparison, in the order expected by deck arithmetic. -/
  banks : ∀ p, y (.inl (.inr p)) = bankWord x j p
  /-- The pullback translation for counts; the physical posttranslation is its inverse. -/
  key : ∀ b, y (.inr b) = keyWord q l h b
  /-- The new accumulated bin means, with the same fixed probability denominator. -/
  updated : ∀ b, ((P * Fintype.card (Fin q → Deck l) : ℕ) : ℚ) * (base b + packMean prob x b) =
    meanNumerator (fun a => y (.inl (.inl (.inl a)))) b
  /-- The actual full choice costs no more than the average over both random choices. -/
  increment_le : CoverDeck.increment (centeredPrior (bankWord x j) base)
    (candidateCounts (bankWord x j)) (packMean prob x) h ≤
    ∑ i, prob i * uniformScore (inputCounts x none) (inputCounts x (some i)) base (packMean prob x)

private theorem first_minimum {m : ℕ} (prob score : Fin m → ℚ) (hn : ∀ i, 0 ≤ prob i)
    (hs : ∑ i, prob i = 1) :
    ∃ j, (List.finRange m).argmin score = some j ∧ score j ≤ ∑ i, prob i * score i := by
  have hm : 0 < m := by
    by_contra! hz
    have he : m = 0 := by omega
    subst m
    simp at hs
  cases he : (List.finRange m).argmin score with
  | none =>
    have hlen := congrArg List.length (List.argmin_eq_none.mp he)
    simp at hlen
    omega
  | some j =>
    refine ⟨j,rfl,?_⟩
    calc
      score j = ∑ i, prob i * score j := by rw [← Finset.sum_mul,hs,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (List.le_of_mem_argmin (List.mem_finRange i) he) (hn i)

/-- One shared circuit for the exact two-part choice. The finite probability
denominator is selected before the cover level. -/
theorem packSelection_frames (B : Type) [Fintype B] (q m : ℕ) (prob : Fin m → ℚ)
    (hn : ∀ i, 0 ≤ prob i) (hsum : ∑ i, prob i = 1) :
    ∃ P U t C e M z D p : ℕ, 0 < P ∧ ∀ (l w : ℕ), 1 ≤ l → P < 2^w →
      ∃ f : Frame (Input B (Fin q → Deck l) m w) (SelectionPins B q l m w),
        f.size ≤ PackedDeckMean.candidateCost B (Fin q → Deck l) m w U t C e M z +
          Fintype.card (CountBits B q l w)*(4*m+1) + Fintype.card (Fin q → Deck l)*D*(l+w+1)^p ∧
        ∀ x base K A, PackInputFits q l m w P K A x base →
          ∃ j h, PackSelected P prob x base (f.eval x) j h := by
  obtain ⟨U,t,C,e,M,z,hfinite⟩ := PackedDeckMean.weightedChoice_frames
  obtain ⟨P,hP,makeFinite⟩ := hfinite m prob hn hsum
  obtain ⟨D,p,makeDeck⟩ := translationChoice_frames B q
  refine ⟨P,U,t,C,e,M,z,D,p,hP,?_⟩
  intro l w hl hw
  obtain ⟨win,hsize,horig,hwin⟩ := makeFinite B (Fin q → Deck l) w hw
  obtain ⟨deck,hdeck,choose⟩ := makeDeck l w hl
  let staged := (packBanks B q l m w).withInput.subst win
  let next := (deck.subst (Frame.initial (Sum.inr : CountBits B q l w → ChoicePins B q l m w ⊕ _))).withInput
  let f := next.subst staged
  refine ⟨f,?_,?_⟩
  · simpa [f,next,staged] using Nat.add_le_add (Nat.add_le_add hsize (packBanks_size B q l m w)) hdeck
  · intro x base K A hx
    obtain ⟨hmean,hflag⟩ := hwin x base K A hx.mean hx.old hx.counts hx.width
    let score i := uniformScore (inputCounts x none) (inputCounts x (some i)) base (packMean prob x)
    obtain ⟨j,hj,havg⟩ := first_minimum prob score hn hsum
    have flags (i : Fin m) : win.eval x (.inr i) = true ↔ i=j := by
      rw [hflag]
      change (List.finRange m).argmin score = some i ↔ _
      rw [hj,Option.some.injEq]
      exact eq_comm
    have hb := packBanks_eval (win.eval x) x j (horig x) flags
    have hmid : staged.eval x = Sum.elim (win.eval x) (bankWord x j) := by
      funext a
      cases a <;> simp [staged,hb]
    let n := Fintype.card (Fin q → Deck l)
    let L := A+P*(n*K)
    have hL : L < 2^w := (fields_fit n (P*n) K L).2.trans_le (Nat.pow_le_pow_right (by decide) hx.width)
    have hcap : n*K < 2^w := lt_of_le_of_lt (by
      have hmult := Nat.mul_le_mul_right (n*K) (show 1 ≤ P from hP)
      dsimp [L]
      simpa only [one_mul] using hmult.trans (Nat.le_add_left _ A)) hL
    have hfits (s : Bool) (b : B) : (∑ g, physicalCount (bankWord x j) s b g) < 2^w := by
      have h := Finset.sum_le_sum (s := Finset.univ) (fun g _ => hx.counts (if s then some j else none) b g)
      exact (by simpa [n] using h : (∑ g, physicalCount (bankWord x j) s b g) ≤ n*K).trans_lt hcap
    obtain ⟨h,hkey,hbound⟩ := choose (bankWord x j) base (packMean prob x) hfits
    have hroute : (Frame.initial (Sum.inr : CountBits B q l w → ChoicePins B q l m w ⊕ _)).eval
        (staged.eval x) = bankWord x j := by funext a; simp [hmid]
    have first (a : ChoicePins B q l m w) : f.eval x (.inl (.inl a)) = win.eval x a := by
      simp [f,next,hmid]
    refine ⟨j,h,⟨fun i => by rw [first]; exact flags i,
      fun p => by rw [first]; exact horig x p, fun a => by simp [f,next,hmid],
      fun b => by simp [f,next,hroute,hkey],?_,?_⟩⟩
    · intro b
      have hbank : (fun a => f.eval x (.inl (.inl (.inl a)))) = win.eval x ∘ Sum.inl :=
        funext fun a => first (.inl a)
      rw [hbank]
      exact hmean b
    · apply hbound.trans
      change score j ≤ ∑ i, prob i * score i
      exact havg

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankEmit
section
/-! # Joint word output of the complete fixed seed-bank packet collection

One frame prepares the shared arithmetic, then emits each site's tagged record
sequence. The gate budget is linear in the seed count, quadratic in word width,
and independent of the matched multiplicity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open CellSparse Word Crossing Shortening.StaticRows ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- One actual packet word of one fixed seed site. -/
noncomputable abbrev Output := Σ v : TemplateSite e, Fin (BankPacket.tape (rows e first v)).length

/-- Arithmetic expression for an emitted packet word. -/
noncomputable def expr (z : Output e first) : WidthExpr (Operands e z.1) :=
  (BankPacket.tape (rows e first z.1))[z.2]

/-- Number of arithmetic expression nodes of the final serialization phase. -/
noncomputable def nodes := ∑ z : Output e first, (expr e first z).nodes

/-- The actual merged-ID, relocated records of a single seed site at these public fields. -/
noncomputable def emitted (raw : Raw e → ℕ) (v : TemplateSite e) : List Record :=
  (rows e first v).map (BankPacket.RecordCode.read (fun i => word e raw (pin e v i)))

/-- The tagged numerical word is exactly its word in the serialized sparse record list. -/
theorem expr_packet (raw : Raw e → ℕ) (z : Output e first) :
    (expr e first z).eval (fun i => word e raw (pin e z.1 i)) =
      (Packet.fieldList Packet.record (emitted e first raw z.1))[z.2.val]?.getD 0 := by
  unfold emitted
  rw [← BankPacket.tape_eval]
  simp [expr]

/-- One shared Boolean circuit produces every flat tagged packet word at every
paid seed site. The input consists of the matched size and guessed histogram
together with the earlier pass's concrete address columns. -/
theorem exists_packetFrame {S σ : Type*} [Fintype S] [Fintype σ] (w : ℕ)
    (source : Frame σ (S × Raw e × Fin w)) :
    ∃ f : Frame σ (S × Output e first × Fin w),
      f.size ≤ source.size + 3 + Fintype.card S *
        ((BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2)) ∧
      ∀ x s, let raw := fun i => value (fun j => source.eval x (s,i,j))
        Fits e w raw → ∀ z : Output e first,
          (expr e first z).Fits w (fun i => word e raw (pin e z.1 i)) →
          value (fun j => f.eval x (s,z,j)) =
            (Packet.fieldList Packet.record (emitted e first raw z.1))[z.2.val]?.getD 0 := by
  classical
  obtain ⟨pre,hpre,pe⟩ := exists_prepare e w source
  let leaf (t : S × Output e first) := ((expr e first t.2).frame w).subst
    (Frame.initial (fun i : Operands e t.2.1 × Fin w => (t.1,pin e t.2.1 i.1,i.2)))
  obtain ⟨joint,hj,he⟩ := Crossing.exists_parallelFrames leaf
  let select (i : S × Output e first × Fin w) : Σ _ : S × Output e first, Fin w := ⟨(i.1,i.2.1),i.2.2⟩
  refine ⟨(joint.select select).subst pre, ?_, ?_⟩
  · have hl (t : S × Output e first) : (leaf t).size ≤ (expr e first t.2).nodes * (100*(w+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (expr e first t.2).frame_size w
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
    have htotal : (∑ i : S × Output e first, (expr e first i.2).nodes * (100*(w+1)^2)) =
        Fintype.card S * (nodes e first * (100*(w+1)^2)) := by
      simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,
        nodes,← Finset.sum_mul,Nat.mul_assoc]
    rw [htotal] at hsum
    simp only [Frame.subst_size,Frame.select_size,Nat.add_mul,Nat.mul_add] at hpre ⊢
    omega
  · intro x s raw hfit z hword
    let input := fun i : Operands e z.1 × Fin w => pre.eval x (s,pin e z.1 i.1,i.2)
    have hinput : (fun i => value (fun j => input (i,j))) = (fun i => word e raw (pin e z.1 i)) :=
      funext fun i => pe x s hfit (pin e z.1 i)
    have hvalue : (fun j => ((joint.select select).subst pre).eval x (s,z,j)) =
        ((expr e first z).frame w).eval input := by
      funext j
      simp [select,he,leaf,input]
      congr 1
      funext k
      simp
    have hsafe : (expr e first z).Fits w (fun i => value (fun j => input (i,j))) := hinput.symm ▸ hword
    rw [hvalue,(expr e first z).frame_value w input hsafe,hinput,expr_packet]

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankSiteHooks
section
/-! # Physical site acceptance for an emitted seed and its clipped hooks

The seed compiler's actual origin packet and terminal packets read the public
site offsets and canonical cable starts. The terminal assignments may belong to
different cells. Each clipped wire supplies its own side of the gathered word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Crossing.Profile Crossing.Profile.Cell Shortening Shortening.SeedIntervals
open BankPacket BankCircuit CellSparse
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable (raw : Raw e → ℕ)

/-- The public operands of the seed's origin packet. -/
noncomputable def originWords : SiteInput D e.count → ℕ :=
  fun i => word e raw (pin e (.inl ()) i)

/-- The public operands of one actual terminal of the seed. -/
noncomputable def terminalWords (t : Fin D × Bool) : SiteInput D e.count → ℕ :=
  fun i => word e raw (pin e (.inr (.inl t)) i)

variable (first : Fin D × Bool)

/-- The returned origin records test the selector words at the physical bases
and fix all allocated bits behind the emitted origin offset. -/
theorem emitted_origin_accept (j : ℕ) (p : Fin e.count → ℕ)
    (hcount : ∀ i, raw (.inl i) = i.elim j p) (boxes : List (List Factor)) (bank : ℕ → Bool) :
    let x := originWords e raw
    let L := originLayout (Fin D × Bool) j e.count
    let phys := fun u => physicalPort m x (.inl u)
    (∀ r ∈ emitted e first raw (.inl ()),r.Valid boxes bank) ↔
      Stages L (fun t => bank (x none+t)) (fun u i k => bank ((phys u).atBit i k)) ∧
        originTest first p (fun u => selector (j := j) bank (phys u)) := by
  apply origin_accept_iff
  change headerWord (D := D) m (fun i => raw (.inl i)) = _
  rw [funext hcount]

/-- The linear terminal destination addressed by all clipped hooks of this orientation. -/
noncomputable def gatheredPort (j : ℕ) (p : Fin e.count → ℕ) (t : Fin D × Bool) : Port :=
  ((terminalLayout j m p).port (.inr (.inl ()))).shift (terminalWords e raw t none)

variable [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {S : Type} (bin : N.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (binName : S → ℕ) (siteName : N.Site → ℕ) (positive : N.Edge → Bool) (a : S)
variable (cuts : Ports ((layout N bin perm m).cutWidths ((partition N bin perm m).part a)))
variable (hooks : ∀ d, {z : N.Edge // bin z = some (perm d a)} → Bool → Port)
variable (boxes : Fin D × Bool → List (List Factor)) (bank : Fin D × Bool → ℕ → Bool)

/-- All emitted terminal packets and all clipped-hook rows accept exactly the
physical terminal predicates on the true gathered exterior words. Each accepted
assignment has the prescribed padded auxiliary bits at every terminal. -/
theorem emitted_terminals_hooks_accept (p : Fin e.count → ℕ)
    (hp : ∑ t, p t = blocks N bin perm m a)
    (hcount : ∀ i, raw (.inl i) = i.elim (blocks N bin perm m a) p)
    (hread : ∀ d z src k, let r := endpointRecord N bin perm m binName siteName positive a d z src
      bank (d,r.side) ((hooks d z src).atBit 0 k.val) = hookBit N bin perm m a cuts d z src k) :
    let j := blocks N bin perm m a
    let L := terminalLayout j m p
    let gathered := (bundle N bin perm m positive a).gather cuts
    ((∀ t r, r ∈ emitted e first raw (.inr (.inl t)) → r.Valid (boxes t) (bank t)) ∧
      ∀ d z src, let r := endpointRecord N bin perm m binName siteName positive a d z src
        (directHook r.wire (hooks d z src) (gatheredPort e raw j p (d,r.side))).Valid
          (boxes (d,r.side)) (bank (d,r.side))) ↔
    ∀ t, let x := terminalWords e raw t
      let phys := fun r => physicalPort m x (.inr r)
      let s := selector (A := e.count) (j := j) (bank t) (phys (.inl ()))
      let f := feeders (b := m) p (bank t) (fun a' => phys (.inr (.inr a')))
      Stages L (fun i => bank t (x none+i)) (terminalData p s f (gathered t)) ∧
        terminalTest p s f (gathered t) := by
  intro j L gathered
  rw [directHooksAt_iff N bin perm m binName siteName positive a cuts hooks
    (gatheredPort e raw j p) boxes bank hread]
  have hh (t : Fin D × Bool) :
      localHeader (terminalWords e raw t) = headerWord m (fun i => i.elim j p) := by
    change headerWord (D := D) m (fun i => raw (.inl i)) = _
    rw [funext hcount]
  have one (t : Fin D × Bool) := terminal_accept_iff m j p (terminalWords e raw t) (hh t)
    (boxes t) (bank t) hp (gathered t)
  constructor
  · rintro ⟨hrec,hhook⟩ t
    exact (one t).mp ⟨hrec t,hhook t⟩
  · intro h
    exact ⟨fun t => ((one t).mpr (h t)).1,fun t => ((one t).mpr (h t)).2⟩

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankProfileFactor
section
/-! # The sewn physical factors at an origin and a terminal

Each seed reads selectors and feeders on its actual named bank cables.
Its input word is the true concatenation of its clipped hooks in the sewn
assignment. These observations identify the factors of the combining step.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankSite

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (a : S)
noncomputable abbrev J := blocks p.layout bin perm m a
noncomputable abbrev part := partition p.layout bin perm m
noncomputable abbrev B := bundle p.layout bin perm m positive a
variable (y : (G e p bin perm positive first q).Assignment)

/-- The actual hook assignment at this seed, in the two-ended cut-port representation. -/
noncomputable def cuts := (part p bin perm (m := m)).inputs (fun z => y (.inl z)) a

/-- The physical selector blocks on a sewn spoke. -/
noncomputable def selectors (t : Fin D × Bool) :
    Fin (J p bin perm (m := m) a) → Fin (Nat.clog 2 e.count) → Fin 2 :=
  Profile.spokeBlocks (y (.inr (.inr ⟨a,.inl t⟩)))

/-- The compacted physical blocks on a feeder for one term at this terminal. -/
def feederBlocks (t : Fin D × Bool) (u : Fin e.count) : Fin ((q a).val u) → Fin m → Bool :=
  Profile.blocks (y (.inr (.inr ⟨a,.inr (.inl (u,t))⟩)))

private theorem parallel_read {D : ℕ} {P A : Type} {bits : P → ℕ} {R : Type*} [Fintype A]
    {N : Network D P bits} (t : AddressPartition N A)
    (G : ∀ a, Network D (N.CutPorts (t.part a)) (N.cutWidths (t.part a)))
    (T : ∀ a, (G a).Tables R)
    (z : (t.parallel G).Assignment) (h : Ports (N.cutWidths t.selected)) (a : A) (v : (G a).Site) :
    (t.parallel G).read (t.parallelTables G T) z h ⟨a,v⟩ =
      (G a).read (T a) (fun u => z ⟨a,u⟩) (t.inputs h a) v := by
  apply congrArg (T a v _)
  funext u
  rcases u with ⟨u | u, hu⟩ <;> rfl

private theorem seed_read (x : Ports bits) (v : TemplateSite e) :
    (G e p bin perm positive first q).read (output e p bin perm positive first q).table y x (.inr ⟨a,v⟩) =
      (e.profile (J p bin perm (m := m) a) (q a).val).read
        (e.profileTables (J p bin perm (m := m) a) (q a).val first)
        (fun z => y (.inr (.inr ⟨a,z⟩))) ((B p bin perm (m := m) positive a).gather
          (cuts e p bin perm positive first q a y)) v := by
  let j := blocks p.layout bin perm m
  let t := partition p.layout bin perm m
  let bundles := bundle p.layout bin perm m positive
  let src := pieces (m := m) p bin perm
  let tables := seedTables e j (p := src) t bundles first q
  let H := seedNetwork e j (p := src) t bundles q
  let z : (t.parallel H).Assignment := fun u => y (.inr (.inr u))
  let h : Ports (src.layout.cutWidths t.selected) := fun u => y (.inl u)
  change (t.parallel H).read (t.parallelTables H tables) z h ⟨a,v⟩ = _
  trans (H a).read (tables a) (fun u => z ⟨a,u⟩) (t.inputs h a) v
  · exact parallel_read t H tables z h a v
  · rfl

/-- The actual sewn table at the origin is exactly its selector/histogram indicator. -/
theorem origin_factor (x : Ports bits) :
    (G e p bin perm positive first q).read (output e p bin perm positive first q).table y x (.inr ⟨a,.inl ()⟩) =
      if Profile.originTest first (q a).val (selectors e p bin perm positive first q a y) then 1 else 0 := by
  rw [seed_read]
  rfl

/-- The physical terminal factor reads precisely the selector, compact feeder
blocks and gathered actual hook assignment of this terminal. -/
theorem terminal_factor (x : Ports bits) (t : Fin D × Bool) :
    (G e p bin perm positive first q).read (output e p bin perm positive first q).table y x (.inr ⟨a,.inr (.inl t)⟩) =
      if Profile.terminalTest (q a).val (selectors e p bin perm positive first q a y t)
        (feederBlocks e p bin perm positive first q a y t)
        ((B p bin perm (m := m) positive a).gather (cuts e p bin perm positive first q a y) t) then 1 else 0 := by
  rw [seed_read]
  rfl

end Packing.BankSite

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankReferences
section
/-! # Physical site and cable addresses of the seed packet operands

Selectors and feeders refer to the fixed bank rectangles of the actual sewn
network. An internal paid-site bundle is either one of its one-copy edges or
an attached terminal feeder. The same static endpoint choice works on every
histogram branch, including self-loops.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

noncomputable def paidReference (a : Fin e.count) (v : (e.net a).Site) :
    PaidBox.Bundle (e.net a) v → Option (TemplateEdge e × Bool)
  | .inl z => some (.inr (.inr ⟨a,z.val⟩),decide ((e.net a).src z.val = v))
  | .inr u => some (.inr (.inl (a,u.val)),false)

/-- Canonical cable and end required by one physical site input. False selects
the destination end, true the source. Unused rectangular pins carry zero. -/
noncomputable def reference : (v : TemplateSite e) → Bases e v → Option (TemplateEdge e × Bool)
  | .inl _, .inl u => some (.inl u,true)
  | .inl _, .inr _ => none
  | .inr (.inl u), .inr (.inl _) => some (.inl u,false)
  | .inr (.inl u), .inr (.inr (.inr a)) => some (.inr (.inl (a,u)),true)
  | .inr (.inl _), _ => none
  | .inr (.inr ⟨a,v⟩), r =>
    paidReference e a v ((Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r)

/-- Every physical reference picks an actual endpoint at its own template site. -/
theorem reference_at (v : TemplateSite e) (r : Bases e v) (u : TemplateEdge e) (source : Bool)
    (h : reference e v r = some (u,source)) :
    (if source then templateSrc e u else templateDst e u) = v := by
  rcases v with o | z | ⟨a,v⟩
  · rcases o with ⟨⟩
    rcases r with s | r
    · cases h; rfl
    · cases h
  · rcases r with s | (_ | _ | t)
    · cases h
    · cases h; rfl
    · cases h
    · cases h; rfl
  · change paidReference e a v ((Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r) = _ at h
    generalize hz : (Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r = z at h
    cases z with
    | inl z =>
      change some (.inr (.inr ⟨a,z.val⟩),decide ((e.net a).src z.val = v)) = some (u,source) at h
      cases h
      by_cases hs : (e.net a).src z.val = v
      · simp [hs,templateSrc]
      · have hd := z.property.resolve_left hs
        simp [hs,hd,templateDst]
    | inr z =>
      change some (.inr (.inl (a,z.val)),false) = some (u,source) at h
      cases h
      simp [templateDst,z.property]

/-- Absolute site slot in the bank rectangle, independent of the input pack. -/
noncomputable def siteSlot {n : ℕ} (old : ℕ) (seed : Fin n) (v : TemplateSite e) :
    Fin (siteCapacity e old n) :=
  finSumFinEquiv (.inr (finProdFinEquiv (seed,Fintype.equivFin (TemplateSite e) v)))

/-- Absolute edge slot after the two hook rectangles and the retained-band rectangle. -/
noncomputable def edgeSlot {n : ℕ} (old : ℕ) (seed : Fin n) (u : TemplateEdge e) :
    Fin (edgeCapacity e old n) :=
  finSumFinEquiv (.inr (finSumFinEquiv (.inr (finProdFinEquiv (seed,Fintype.equivFin (TemplateEdge e) u)))))

/-- The slot read by the public address pass is exactly the seed site's actual stable row. -/
theorem siteSlot_actual {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} {s n : ℕ} (old : p.layout.Site ↪ Fin s) (seed : A ↪ Fin n)
    (a : A) (v : TemplateSite e) : siteSlot e s (seed a) v = siteRows e p old seed (.inr ⟨a,v⟩) := rfl

/-- The slot queried for a selector, feeder or internal cable is its true physical
row in every branch, regardless of the count vector. -/
theorem edgeSlot_actual [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    {k n : ℕ} (old : p.layout.Edge ↪ Fin k) (seed : A ↪ Fin n) (a : A) (u : TemplateEdge e) :
    edgeSlot e k (seed a) u = outputRows e p bin perm positive first q old seed (.inr (.inr ⟨a,u⟩)) := rfl

/-- The actual owner site of the selected end of the sewn edge. -/
theorem reference_site [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (a : A) (v : TemplateSite e) (r : Bases e v) (u : TemplateEdge e) (source : Bool)
    (h : reference e v r = some (u,source)) :
    let L := (output e p bin perm positive first q).layout
    let edge : L.Edge := .inr (.inr ⟨a,u⟩)
    (if source then L.src edge else L.dst edge) = .inr ⟨a,v⟩ := by
  have he := reference_at e v r u source h
  have hf := bank_fields e p bin perm positive first q a u
  cases source
  · change templateDst e u = v at he
    exact hf.2.1.trans (congrArg (fun z => (Sum.inr ⟨a,z⟩ : SiteShape e p A)) he)
  · change templateSrc e u = v at he
    exact hf.1.trans (congrArg (fun z => (Sum.inr ⟨a,z⟩ : SiteShape e p A)) he)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankInstall
section
/-! # Selecting the true physical fields for every seed packet

The cell address pass produces canonical starts for source and destination
cable ends and the site staging areas. Each bank template reads a static
slot of that pass. Empty rectangle pins use one shared zero gate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening.StaticRows VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

/-- Cell address pass output order: cable/argument ends, site prefixes, then
the three ends of the internal, auxiliary, and supplied regions of each cell. -/
abbrev Views := CellAddressViews.View

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) {S : Type*} [Fintype S]
variable {n p C : ℕ} (seed : S ↪ Fin n) (oldSites oldEdges : ℕ)

abbrev V := Views (siteCapacity e oldSites n) (edgeCapacity e oldEdges n) p C

noncomputable def endPin (s : S) (u : TemplateEdge e) (source : Bool) :
    V (p := p) (C := C) e oldSites oldEdges (n := n) :=
  let k := edgeSlot e oldEdges (seed s) u
  if source then .inl (.inl (.inl k)) else .inl (.inl (.inr k))

variable {σ : Type*} [Fintype σ] {w : ℕ}
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (view : Frame σ (V (p := p) (C := C) e oldSites oldEdges (n := n) × Fin w))
variable (ids : Frame σ (Fin (siteCapacity e oldSites n) × Fin w))

/-- Numeric inputs of the bank circuit in terms of true site and cable address views. -/
noncomputable def rawWord (x : σ → Bool) (s : S) : Raw e → ℕ
  | .inl i => value (fun j => counts.eval x (s,i,j))
  | .inr ⟨v,none⟩ => value (fun j => view.eval x (.inr (.inl (siteSlot e oldSites (seed s) v)),j))
  | .inr ⟨v,some none⟩ => value (fun j => ids.eval x (siteSlot e oldSites (seed s) v,j))
  | .inr ⟨v,some (some r)⟩ =>
    match reference e v r with
    | none => 0
    | some (u,source) => value (fun j => view.eval x (endPin e seed oldSites oldEdges s u source,j))

noncomputable def zero : Frame σ Unit :=
  (Frame.initial (Empty.elim : Empty → σ)).step (fun _ => .const false)

theorem zero_size : (zero (σ := σ)).size ≤ 1 := by
  simpa [zero] using Frame.step_size_le (Frame.initial (Empty.elim : Empty → σ))
    (fun _ : Unit => .const false) 1 (fun _ => le_rfl)

theorem false_word {w : ℕ} : value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa only [value,Bool.toNat_false,zero_mul,zero_add] using ih

/-- Concrete Boolean pin selection from the public profile, cell-layout, and box-ID frames.
All operands are read from the exact static geometry rows. -/
noncomputable def install : Frame σ (S × Raw e × Fin w) :=
  let all := Crossing.parallelFrame counts (Crossing.parallelFrame view (Crossing.parallelFrame ids zero))
  all.select fun (i : S × Raw e × Fin w) => match i.2.1 with
    | .inl h => .inl (i.1,h,i.2.2)
    | .inr ⟨v,none⟩ => .inr (.inl (.inr (.inl (siteSlot e oldSites (seed i.1) v)),i.2.2))
    | .inr ⟨v,some none⟩ => .inr (.inr (.inl (siteSlot e oldSites (seed i.1) v,i.2.2)))
    | .inr ⟨v,some (some r)⟩ =>
      match reference e v r with
      | none => .inr (.inr (.inr ()))
      | some (u,source) => .inr (.inl (endPin e seed oldSites oldEdges i.1 u source,i.2.2))

/-- The three source programs occur once, and absent rectangular pins share one zero. -/
theorem install_size :
    (install e seed oldSites oldEdges counts view ids).size ≤ counts.size + view.size + ids.size + 1 := by
  simp only [install,Frame.select_size,Crossing.parallelFrame_size]
  have h := zero_size (σ := σ)
  omega

/-- Every actual input word of the complete packet compiler agrees with its assigned
physical source, merged directory ID, or guessed histogram. -/
theorem install_value (x : σ → Bool) (s : S) (r : Raw e) :
    value (fun j => (install e seed oldSites oldEdges counts view ids).eval x (s,r,j)) =
      rawWord e seed oldSites oldEdges counts view ids x s r := by
  rcases r with i | ⟨v,(_ | _ | b)⟩
  · simp [install,rawWord]
  · simp [install,rawWord]
  · simp [install,rawWord]
  · cases hr : reference e v b with
    | none => simp [install,hr,rawWord,zero,false_word,BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]
    | some u => rcases u with ⟨u,side⟩; simp [install,hr,rawWord]

/-- The installed circuit emits all tagged seed packet words from the real profile,
address and box ordinal passes, with their source gates shared across the entire batch. -/
theorem installed_packets (first : Fin D × Bool) :
    ∃ f : Frame σ (S × Output e first × Fin w),
      f.size ≤ counts.size + view.size + ids.size + 4 + Fintype.card S *
        ((BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2)) ∧
      ∀ x s, let raw := rawWord e seed oldSites oldEdges counts view ids x s
        Fits e w raw → ∀ z : Output e first, (expr e first z).Fits w (fun i => word e raw (pin e z.1 i)) →
          value (fun j => f.eval x (s,z,j)) =
            (CellSparse.Packet.fieldList CellSparse.Packet.record (emitted e first raw z.1))[z.2.val]?.getD 0 := by
  obtain ⟨f,hf,he⟩ := exists_packetFrame e first w (install e seed oldSites oldEdges counts view ids)
  refine ⟨f,?_,?_⟩
  · have hs := install_size e seed oldSites oldEdges counts view ids
    omega
  · intro x s
    have h := he x s
    dsimp only at h ⊢
    rw [funext (install_value e seed oldSites oldEdges counts view ids x s)] at h
    exact h

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankInstalledAddresses
section
/-! # Certified physical addresses in the installed packet program

The returned site offset and cable starts are the addresses actually read
by the private checker in the sewn pack's owning cell. The proof uses the
same shared/private or crossing/supplied selection as the concrete address
circuit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep ParseBatchSort VPVNP.VerifierNetwork
open CellAddressCircuit CellAddressPhysical CellAddresses

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

noncomputable abbrev L := (output e p bin perm positive first q).layout

variable {n s k u C d h w : ℕ} (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k)
variable (seed : S ↪ Fin n) (portID : P ↪ Fin u)
variable (cell : (L e p bin perm positive first q).Site → Fin C)
variable (aux : (L e p bin perm positive first q).Site → ℕ)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (ids : Frame σ (Fin (siteCapacity e s n) × Fin w))
variable {x : σ → Bool}
variable (rep : Represents (L e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
  (outputRows e p bin perm positive first q oldEdge seed) portID F x)
variable (fit : ∀ c, let N := L e p bin perm positive first q
  guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include rep fit in
/-- The geometry packet carries the absolute start of the owning site's auxiliary slab. -/
theorem installed_site_value (a : S) (v : TemplateSite e) :
    let N := L e p bin perm positive first q
    let t : N.Site := .inr ⟨a,v⟩
    value (fun j => (install e seed s k counts (CellAddressViews.frame F) ids).eval x (a,.inr ⟨v,none⟩,j)) =
      siteBase N cell (cell t) (siteRows e p oldSite seed) aux ⟨t,rfl⟩ := by
  rw [install_value]
  change value (fun j => (CellAddressViews.frame F).eval x (.inr (.inl (siteSlot e s (seed a) v)),j)) = _
  rw [siteSlot_actual e p oldSite seed]
  exact CellAddressViews.site_value _ _ _ _ _ _ F rep fit _

include rep fit in
/-- The chosen source/destination reference gives the canonical word start inside its
own cell, both for shared internal cables and for nonlocal supplied cables. -/
theorem installed_endpoint_value (a : S) (v : TemplateSite e) (r : Bases e v) (edge : TemplateEdge e)
    (src : Bool) (hr : reference e v r = some (edge,src)) :
    let N := L e p bin perm positive first q
    let z : N.Edge := .inr (.inr ⟨a,edge⟩)
    let edgeID := outputRows e p bin perm positive first q oldEdge seed
    value (fun j => (install e seed s k counts (CellAddressViews.frame F) ids).eval x (a,.inr ⟨v,some (some r)⟩,j)) =
      if src then wireBase N cell (cell (N.src z)) edgeID portID aux ⟨N.src z,rfl⟩ ⟨z,.inl rfl⟩
      else wireBase N cell (cell (N.dst z)) edgeID portID aux ⟨N.dst z,rfl⟩ ⟨z,.inr rfl⟩ := by
  rw [install_value]
  cases src
  · simp only [rawWord,hr]
    change value (fun j => (CellAddressViews.frame F).eval x (.inl (.inl (.inr (edgeSlot e k (seed a) edge))),j)) = _
    rw [edgeSlot_actual e p bin perm positive first q oldEdge seed]
    exact CellAddressViews.dest_value _ _ _ _ _ _ F rep fit _
  · simp only [rawWord,hr]
    change value (fun j => (CellAddressViews.frame F).eval x (.inl (.inl (.inl (edgeSlot e k (seed a) edge))),j)) = _
    rw [edgeSlot_actual e p bin perm positive first q oldEdge seed]
    exact CellAddressViews.source_value _ _ _ _ _ _ F rep fit _

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPacketLocality
section
/-! # Locality of the complete native profile packets

The origin and terminal acceptance proofs reduce the record list to its
allocated auxiliary slab and physical cable lanes. Consequently two bank
assignments that agree on precisely these addresses give the same verdict.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open Crossing.Profile Crossing.Profile.Cell BankCircuit CellSparse
open scoped Classical

variable {D A : ℕ} (b j : ℕ) (p : Fin A → ℕ) (x : SiteInput D A → ℕ)
variable (hx : localHeader x = headerWord b (fun i => i.elim j p)) (boxes : List (List Factor)) (f g : ℕ → Bool)

private theorem stages_congr {R : Type*} [Fintype R] (L : BankLayout R) (data : L.Data)
    (off : ℕ) (h : ∀ k : Fin (Fintype.card R * L.stride), f (off+k.val) = g (off+k.val)) :
    Stages L (fun k => f (off+k)) data ↔ Stages L (fun k => g (off+k)) data :=
  forall_congr' fun k => by dsimp only; rw [h k]

include hx in
/-- All possible origin checks agree when the auxiliary slab and source spokes agree. -/
theorem origin_congr (first : Fin D × Bool)
    (slab : ∀ k : Fin (Fintype.card (Fin D × Bool)*(originLayout (Fin D × Bool) j A).stride),
      f (x none+k.val) = g (x none+k.val))
    (cables : ∀ t (i : Fin j) (k : Fin (Nat.clog 2 A)),
      f ((physicalPort b x (.inl t)).atBit i k) = g ((physicalPort b x (.inl t)).atBit i k)) :
    (∀ r ∈ (origin (A := A) b first).map (RecordCode.read x),r.Valid boxes f) ↔
      ∀ r ∈ (origin (A := A) b first).map (RecordCode.read x),r.Valid boxes g := by
  apply (origin_accept_iff b j p x hx boxes f first).trans
  apply Iff.trans _ (origin_accept_iff b j p x hx boxes g first).symm
  let L := originLayout (Fin D × Bool) j A
  let bits (bank : ℕ → Bool) : L.Data := fun t i k => bank ((physicalPort b x (.inl t)).atBit i k)
  let s (bank : ℕ → Bool) := fun t => selector (A := A) (j := j) bank (physicalPort b x (.inl t))
  have hbits : bits f = bits g := funext fun t => funext fun i => funext (cables t i)
  have hs : s f = s g := funext fun t => funext fun i => funext fun k => congrArg finTwoEquiv.symm (cables t i k)
  change Stages L _ (bits f) ∧ originTest first p (s f) ↔ Stages L _ (bits g) ∧ originTest first p (s g)
  rw [hbits,hs]
  exact and_congr_left' (stages_congr f g L (bits g) (x none) slab)

/-- A linear bit of the staged original terminal word is inside its allocated slab. -/
theorem inputBit_lt (k : Fin (j*b)) :
    let L := terminalLayout j b p
    (L.port (.inr (.inl ()))).atBit 0 k.val < Fintype.card (Unit ⊕ Unit ⊕ Fin A)*L.stride := by
  intro L
  obtain ⟨⟨i,l⟩,rfl⟩ := finProdFinEquiv.surjective k
  rw [← input_address b j p i l]
  exact L.atBit_lt (.inr (.inl ())) i l

include hx in
/-- Terminal packet validity depends only on the allocated slab, the physical
selector and the compact feeders. Its staged input can be arbitrary. -/
theorem terminal_congr (hp : ∑ a,p a = j)
    (slab : ∀ k : Fin (Fintype.card (Unit ⊕ Unit ⊕ Fin A)*(terminalLayout j b p).stride),
      f (x none+k.val) = g (x none+k.val))
    (spoke : ∀ (i : Fin j) (k : Fin (Nat.clog 2 A)),
      f ((physicalPort b x (.inr (.inl ()))).atBit i k) = g ((physicalPort b x (.inr (.inl ()))).atBit i k))
    (feed : ∀ a (i : Fin (p a)) (k : Fin b), f ((physicalPort b x (.inr (.inr (.inr a)))).atBit i k) =
      g ((physicalPort b x (.inr (.inr (.inr a)))).atBit i k)) :
    (∀ r ∈ (terminal (D := D) (A := A) b).map (RecordCode.read x),r.Valid boxes f) ↔
      ∀ r ∈ (terminal (D := D) (A := A) b).map (RecordCode.read x),r.Valid boxes g := by
  let L := terminalLayout j b p
  let t := ((L.port (.inr (.inl ()))).shift (x none))
  let orig := fun k : Fin (j*b) => f (t.atBit 0 k)
  have hf (k : Fin (j*b)) : f (t.atBit 0 k) = orig k := rfl
  have hg (k : Fin (j*b)) : g (t.atBit 0 k) = orig k := by
    dsimp only [orig,t]
    rw [Port.atBit_shift]
    exact (slab ⟨_,inputBit_lt b j p k⟩).symm
  have htF := terminal_accept_iff b j p x hx boxes f hp orig
  have htG := terminal_accept_iff b j p x hx boxes g hp orig
  dsimp only at htF htG
  rw [and_iff_left hf] at htF
  rw [and_iff_left hg] at htG
  rw [htF,htG]
  let s (bank : ℕ → Bool) := selector (j := j) (A := A) bank (physicalPort b x (.inr (.inl ())))
  let y (bank : ℕ → Bool) := feeders (b := b) p bank (fun a => physicalPort b x (.inr (.inr (.inr a))))
  have hs : s f = s g := funext fun i => funext fun k => congrArg finTwoEquiv.symm (spoke i k)
  have hy : y f = y g := funext fun a => funext fun i => funext (feed a i)
  change Stages L _ (terminalData p (s f) (y f) orig) ∧ terminalTest p (s f) (y f) orig ↔
    Stages L _ (terminalData p (s g) (y g) orig) ∧ terminalTest p (s g) (y g) orig
  rw [hs,hy]
  exact and_congr_left' (stages_congr f g L _ (x none) slab)

end Packing.BankPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPacketFields
section
/-! # Raw field and stored factor bounds for the seed-site packets

The full private row-ID table is charged even for a term of multiplicity zero.
All words of the public packet, including length prefixes and arithmetic
intermediates, have a uniform bound obtained from the fixed arithmetic tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing CellSparse BankPacket Word Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Full static mass of the stored one-copy gadget matrix. -/
theorem paid_staticMass (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) :
    (PaidBox.tableFactor e position a v).staticMass =
      (PaidBox.arity e a v + 1)*(2^(PaidBox.arity e a v) + 1) := by
  simp [PaidBox.tableFactor,CellBox.factor,CellBox.rows,Factor.staticMass,PaidBox.arity]

/-- The stored private directory mass at a paid site includes its one-copy
matrix once, for all multiplicities. -/
theorem paid_storedMass (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) (copies : ℕ) :
    Packet.storedMass (PaidBox.siteDirectory e position a v copies) =
      1 + (PaidBox.arity e a v + 1)*(2^(PaidBox.arity e a v) + 1) := by
  simp [PaidBox.siteDirectory,Packet.storedMass,paid_staticMass]

/-- Bounds all relative wire numbers, dimension prefixes, and actual gadget IDs
in the private one-copy table for this site. -/
theorem paid_factorFields (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)
    (U : ℕ) (hw : PaidBox.arity e a v ≤ U) (hr : 2^(PaidBox.arity e a v) ≤ U)
    (hid : ∀ t, position t ≤ U) : Packet.FactorFields (PaidBox.tableFactor e position a v) U := by
  simp only [Packet.FactorFields,Factor.FieldBound,Factor.TableBound,PaidBox.tableFactor,
    CellBox.factor,CellBox.rows,List.length_ofFn,List.forall_mem_ofFn_iff]
  exact ⟨⟨⟨hw,hr⟩,fun i => i.isLt.le.trans hw⟩,fun _ => hid _⟩

/-- Bounds on all serialized natural words imply the raw field conditions of a
sparse record, including histogram entries and all four box operands. -/
theorem recordFields_of_words (r : Record) (U : ℕ)
    (h : ∀ x ∈ Packet.record r, x ≤ U) : Packet.RecordFields r U := by
  cases r <;>
    simp [Packet.RecordFields,Record.GuardBound,CellSparse.Profile.PortBound,Packet.record,
      Packet.port,Packet.fieldList,Packet.vector,Packet.route] at h ⊢ <;> try tauto
  obtain ⟨_,hc,hb,hs,hl,hw,hh,h⟩ := h
  refine ⟨⟨hc,hw,hh,h _ (Or.inr (Or.inl rfl)),⟨hb,hs,hl⟩,fun r hr => ?_⟩,
    fun k hk => h _ (Or.inl hk)⟩
  repeat' apply And.intro
  all_goals apply h; exact Or.inr (Or.inr ⟨r,hr,by tauto⟩)

/-- Static upper coefficient for any nonnegative value computed by a word expression. -/
def coefficient {I : Type*} : WidthExpr I → ℕ
  | .field _ => 1
  | .const k => k
  | .binary _ a b => coefficient a + coefficient b

private theorem op_le (op : Op) (a b : ℕ) : op.apply a b ≤ a+b := by
  cases op <;> simp only [Op.apply] <;> omega

/-- Every intermediate arithmetic value is at most the sum of the scaled leaf bounds. -/
theorem eval_le {I : Type*} (f : WidthExpr I) (x : I → ℕ) {M : ℕ} (hx : ∀ i, x i ≤ M) :
    f.eval x ≤ coefficient f * (M+1) := by
  induction f with
  | field i => exact (hx i).trans (by simp [coefficient])
  | const k => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  | binary op a b ha hb =>
    rw [coefficient,Nat.add_mul]
    exact (op_le _ _ _).trans (Nat.add_le_add ha hb)

/-- The same static coefficient guarantees that every subexpression fits its installed word. -/
theorem fits_of_coefficient {I : Type*} (f : WidthExpr I) (x : I → ℕ) (w M : ℕ)
    (hx : ∀ i, x i ≤ M) (h : coefficient f * (M+1) < 2^w) : f.Fits w x := by
  induction f with
  | field i => exact ((eval_le (.field i) x hx).trans_lt h)
  | const k => exact ((eval_le (.const k) x hx).trans_lt h)
  | binary op a b ha hb =>
    have hsize := h
    rw [coefficient,Nat.add_mul] at hsize
    exact ⟨ha (by omega),hb (by omega),(eval_le (.binary op a b) x hx).trans_lt h⟩

private theorem entry_le_sum {α : Type*} (f : α → ℕ) (l : List α) (a : α) (ha : a ∈ l) :
    f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · simp
    · exact (ih ha).trans (Nat.le_add_left _ _)

/-- Uniform coefficient for all arithmetic subexpressions of a frozen physical site tape. -/
noncomputable def wordCoefficient (first : Fin D × Bool) (v : TemplateSite e) : ℕ :=
  ((tape (format e first v).2).map coefficient).sum

/-- Every serialized public record at the site satisfies the concrete raw-field bound,
including values affected by offsets, merged IDs and the physical bundle addresses. -/
theorem emitted_recordFields (first : Fin D × Bool) (v : TemplateSite e)
    (x : (format e first v).1 → ℕ) (M : ℕ) (hx : ∀ i, x i ≤ M) (r : Record)
    (hr : r ∈ (format e first v).2.map (RecordCode.read x)) :
    Packet.RecordFields r (wordCoefficient e first v * (M+1)) := by
  apply recordFields_of_words
  intro k hk
  let rows := (format e first v).2
  have hm : k ∈ Packet.fieldList Packet.record (rows.map (RecordCode.read x)) :=
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,hr,hk⟩)
  rw [← tape_eval] at hm
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hm
  exact (eval_le f x hx).trans (Nat.mul_le_mul_right _ (entry_le_sum coefficient (tape rows) f hf))

/-- The frozen frame can be used at this word width simultaneously on every output. -/
theorem emitted_fits (first : Fin D × Bool) (v : TemplateSite e)
    (x : (format e first v).1 → ℕ) (w M : ℕ) (hx : ∀ i, x i ≤ M)
    (h : wordCoefficient e first v * (M+1) < 2^w) :
    ∀ f ∈ tape (format e first v).2, f.Fits w x := by
  intro f hf
  apply fits_of_coefficient f x w M hx
  exact (Nat.mul_le_mul_right _ (entry_le_sum coefficient _ f hf)).trans_lt h

/-- The contribution of a seed site to the full private metadata matrix mass. -/
noncomputable def stored : TemplateSite e → ℕ
  | .inl _ | .inr (.inl _) => 0
  | .inr (.inr ⟨a,v⟩) => 1 + (PaidBox.arity e a v+1)*(2^(PaidBox.arity e a v)+1)

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- Sum of private matrix masses in any tile of the actual sewn output, charged
once per physical site and uniformly over all multiplicities. -/
theorem stored_tile_le (prior payload : (output e p bin perm positive first q).layout.Site → ℕ)
    (test : (output e p bin perm positive first q).layout.Site → Prop) :
    testedWidth (Sum.elim (fun _ : p.layout.Site => 0)
      (fun z : Σ _ : A, TemplateSite e => stored e z.2)) test ≤
      (∑ v, stored e v) * localRecords (output e p bin perm positive first q).layout
        false prior payload test :=
  static_tile_le e p bin perm positive first q (stored e) false prior payload test

end Packing.BankCharges

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankBoxMerged
section
/-! # Paid-site observations from a merged private box directory

The emitted row points at a specified slot in the owning cell's directory.
Resolving that slot in the actual occurrence traversal produces one genuine
paid-entry address per copy, even when distinct entries have equal scalars.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBinding

open BankPacket BankPacket.Paid PaidBox Crossing Crossing.CellBox CellSparse
open scoped Classical


variable {n : ℕ} (w : Fin n → ℕ) (copies off id : ℕ) (physical : Fin n → ℕ)

/-- A site's record segment resolved against the full cell's private box list. -/
def fragment (boxes : List (List Factor)) : Directory :=
  ⟨boxes,(rows w).map (RecordCode.read (fields w copies off id physical)),[]⟩

private theorem fragment_occurrences (boxes : List (List Factor)) (f : Factor) (hbox : boxes.getD id [] = [f]) :
    (fragment w copies off id physical boxes).occurrences = List.ofFn fun i : Fin copies =>
      (⟨f,(off+copies*(∑ r,w r))+i.val*(∑ r,w r),i.val⟩ : Occurrence) := by
  simp only [fragment,Directory.occurrences,rows_shape,List.flatMap_append]
  rw [show ((stageRecords copies (copies*∑ r,w r) (src w copies)).map (fun r => r.shift off)).flatMap _ =
      ([] : List Occurrence) from List.flatMap_eq_nil_iff.mpr (fun r hr => by
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
        obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hq
        rfl)]
  rw [show (List.ofFn (bundleTie w (fields w copies off id physical))).flatMap _ =
      ([] : List Occurrence) from List.flatMap_eq_nil_iff.mpr (fun r hr => by
        obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hr
        rfl)]
  simp only [List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,hbox,List.map_cons,List.map_nil]
  rw [← List.map_eq_flatMap]
  apply List.ext_getElem <;> simp

/-- The copy-major region of the canonical slab reads precisely the physical source lane. -/
theorem canonical_read (bank : ℕ → Bool) (i : Fin copies) (k : Fin (∑ r,w r)) :
    canonical w copies physical bank (copies*(∑ r,w r)+(i.val*(∑ r,w r)+k.val)) =
      data w copies physical bank i k := by
  simp [canonical,stageBank,packedBank_read,inputBank_read]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
  (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)

/-- Genuine local table address recovered from a copy of the wired physical incident lanes. -/
noncomputable def entryAt (physical : Fin (Fintype.card (Bundle (e.net a) v)) → ℕ)
    (bank : ℕ → Bool) (i : Fin copies) : e.Entry :=
  let bit (l : Lane (e.net a) v) := data (widths (e.net a) v) copies physical bank i ((laneOrder (e.net a) v) l)
  ⟨a,v,(fun u k => bit (.inl ⟨u,k⟩)),(fun u k => bit (.inr ⟨u,k⟩))⟩

/-- On a valid physical bank, the merged site's actual occurrence traversal selects
exactly the table positions of its incident wires, with its supplied box ID and cell offset. -/
theorem observations (physical : Fin (Fintype.card (Bundle (e.net a) v)) → ℕ)
    (boxes : List (List Factor)) (bank : ℕ → Bool)
    (hbox : boxes.getD id [] = [tableFactor e position a v])
    (hvalid : ∀ r ∈ (fragment (widths (e.net a) v) copies off id physical boxes).records, r.Valid boxes bank) :
    (fragment (widths (e.net a) v) copies off id physical boxes).observations bank =
      some (List.ofFn (fun i => (false,some (position (entryAt copies e a v physical bank i))))) := by
  let w := widths (e.net a) v
  let d := arity e a v
  have he := ((valid_iff w copies off id physical boxes bank).mp hvalid).2
  let result (i : Fin copies) := (false,some (position (entryAt copies e a v physical bank i)))
  have h (i : Fin copies) : (tableFactor e position a v).observe bank (off+copies*d+i.val*d) i.val = some (result i) := by
    rw [tableFactor,observe_factor]
    let z₁ := fun l => bank (off+copies*d+i.val*d+((laneOrder (e.net a) v) l).val)
    let z₂ := fun l => data w copies physical bank i ((laneOrder (e.net a) v) l)
    change some (false,some (localRow (e.net a) (ids e position a) v z₁)) =
      some (false,some (localRow (e.net a) (ids e position a) v z₂))
    apply congrArg (fun z => some (false,some (localRow (e.net a) (ids e position a) v z)))
    funext l
    let k := laneOrder (e.net a) v l
    change bank (off+copies*d+i.val*d+k.val) = data w copies physical bank i k
    have hlt := stage_lt i k
    rw [show off+copies*d+i.val*d+k.val = off+(copies*d+(i.val*d+k.val)) by omega,
      he _ (Nat.add_lt_add_left hlt _)]
    exact canonical_read w copies physical bank i k
  rw [Directory.observations,fragment_occurrences _ _ _ _ _ boxes _ hbox,List.ofFn_eq_map,List.mapM_map,List.ofFn_eq_map]
  change (List.finRange copies).mapM (fun i => (tableFactor e position a v).observe bank
    (off+copies*d+i.val*d) i.val) = some _
  rw [funext h]
  exact List.mapM_pure (m := Option) (f := result)

end Packing.PaidBinding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankBoxDirectory
section
/-! # Box ordinals in the transmitted sparse cell packet

The chunk schedule mixes opaque original-site strings with fixed paid-term
factors. The public stable count scan indexes this mixed list. Resolving the
private strings and then traversing the actual directory selects the factors
specified by the corresponding paid tensor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankBoxOrdinal

open CellSparse CellSparse.Packet.Source ParseBatchSort Crossing
open scoped Classical

variable {Site : Type} {s k w : ℕ}
variable (x : Input s k w → Bool) (owner : Fin s → ℕ) (boxes : Fin s → List (Box Site))
variable (ho : ∀ i, ownerWord x i = owner i) (hc : ∀ i, countWord x i = (boxes i).length)
variable (room : ∀ c, (table owner boxes c).length < 2^w)

/-- Physical box entries in the order read by the chunk encoder's directory. -/
def resolved (fs : Site → List Factor) (c : ℕ) : List (List Factor) :=
  (table owner boxes c).map (factors fs)

/-- The complete bit packet assembled from these merged boxes is the encoding
of the directory indexed by the public scan. -/
theorem packet_bits (fs : Site → List Factor) (c : ℕ) (slot : Site → ℕ)
    (header wires : ℕ) (rows : List Record) (reports : List (List ℕ)) (start : ℕ) :
    (chunks slot header fs start (plan wires (table owner boxes c) rows reports)).flatMap
      RoutingISA.CellPacket.Chunk.bits =
      CellSparse.Packet.bits ⟨resolved owner boxes fs c,rows,reports⟩ wires :=
  CellSparse.Packet.Source.packet_bits _ _ _ _ _ _ _ _

include ho hc room in
/-- The stable public ordinal resolves the genuine one-copy factors, including
for an inherited box whose bits arrived in a private site string. -/
theorem resolved_getD (fs : Site → List Factor) (r : Fin s) (j : Fin (boxes r).length) :
    (resolved owner boxes fs (owner r)).getD
      (value (fun b => (frame s k w).eval x (r,b)) + j.val) [] =
      factors fs ((boxes r).get j) := by
  have h := frame_getD x owner boxes ho hc room r j (Sum.inl [] : Box Site)
  exact (List.getD_map (table owner boxes (owner r)) (.inl []) (factors fs)).trans (congrArg (factors fs) h)

variable {D m : ℕ} {K : Type*} [Field K]
variable (e : PaidIdentity K D m) (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)

include ho hc room in
/-- The emitted public box ID and the mixed directory discharge the lookup
in the paid site's actual occurrence traversal. -/
theorem paid_observations (fs : Site → List Factor) (r : Fin s)
    (atSite : boxes r = [.inl [PaidBox.tableFactor e position a v]]) (copies off : ℕ)
    (physical : Fin (Fintype.card (PaidBox.Bundle (e.net a) v)) → ℕ) (bank : ℕ → Bool) :
    let id := value (fun b => (frame s k w).eval x (r,b))
    let merged := resolved owner boxes fs (owner r)
    let dir := PaidBinding.fragment (PaidBox.widths (e.net a) v) copies off id physical merged
    (∀ rec ∈ dir.records, rec.Valid merged bank) →
      dir.observations bank =
        some (List.ofFn fun i => (false,some (position (PaidBinding.entryAt copies e a v physical bank i)))) := by
  intro id merged dir valid
  let j : Fin (boxes r).length := ⟨0,by simp [atSite]⟩
  have hread := resolved_getD x owner boxes ho hc room fs r j
  have hj : (boxes r).get j = .inl [PaidBox.tableFactor e position a v] := by
    change (boxes r)[0]'j.isLt = _
    simp only [atSite,List.getElem_cons_zero]
  have hbox : merged.getD id [] = [PaidBox.tableFactor e position a v] := by
    simpa only [j,Nat.add_zero,hj,factors,Sum.elim_inl,id_eq,merged,id] using hread
  exact PaidBinding.observations copies off id e position a v physical merged bank hbox valid

end Packing.BankBoxOrdinal

end BorderVNP
end Computability
end OAI
end
end
end
