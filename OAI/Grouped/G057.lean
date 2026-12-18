module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G052
public import OAI.Grouped.G032
public import OAI.Fused.W0088
public import OAI.Fused.W0086
public import OAI.Compact.P120
public import OAI.Fused.W0078
public import OAI.Grouped.G054
public import OAI.Fused.W0085
public import OAI.Grouped.G035
public import OAI.Grouped.G047
public import OAI.Fused.W0091
public import OAI.Grouped.G056
public import OAI.Grouped.G046
public import OAI.Grouped.G044
public import OAI.Grouped.G053
public import OAI.Grouped.G051
public import OAI.Grouped.G031
public import OAI.Grouped.G040
public import OAI.Compact.P129
public import OAI.Fused.W0099
public import OAI.Fused.W0072a
public import OAI.Grouped.G041
public import OAI.Compact.P118
public import OAI.Grouped.G037

@[expose] public section

-- CLEAN MODULE OAI.Compact.P126
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedFinalCellSparseClock
section


/-! # The private RLE clock on the final owned, sorted cell and its real wiring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Filter Crossing Shortening CellSparse CellAddresses InheritedBank TeamScales DiagonalTallyCellReports
open RoutingISA RoutingISA.CompactMachine RoutingISA.TypedBatch VPVNP.BurstRAM
open scoped Classical


set_option maxHeartbeats 1800000

/-- Choose the stretching exponent before every public geometry, local sparse
source list and exterior assignment. The physically fetched RLE packet recovers
the sorted cell's exact signed contraction within both private machine limits. -/
theorem eventually_sparse_cell_with_wiring (T H B j R k : ℕ) (hH : 9 ≤ H) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ order : ℕ in atTop, ∀ r M E w Z high : ℕ,
      1 ≤ r → (r:ℝ) ≤ 2^((order:ℝ)^ω) → M ≤ TeamScales.width order (1/5) → E ≤ TeamScales.width order (1/4) →
      0 < w → w ≤ order → high.size+1 ≤ B*(logWidth r order+1)^j → 3*M+Z ≤ 4*(M+E+1)^3 →
      ∀ {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
        (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
        (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ) (field : SparseExterior.Field),
      (∀ v, owner (siteID v) = cell v) → (∀ v, (state v).incoming = incoming N v) →
      (∀ v, (state v).Schema) → load N cell state c false ≤ M → load N cell state c true ≤ M →
      gadgets ≤ M+1 → digits ≤ M+1 → digits ≤ R*(logWidth r order+1)^k → field.width+field.tail.length ≤ E → SparseExterior.Ordered field.width 0 field.spans →
      (∀ span ∈ field.spans, 0 < span.bits.length) →
      (∀ v ∈ sites siteID owner c, (state v).ScalarBound Z) →
      (∀ v ∈ sites siteID owner c, (state v).RowBound H) →
      (∀ v, (state v).TableBound T) → (∀ v, (state v).SplitFields (4*(M+E+1)^3) high) →
      ∀ extra : List Record, extra.length ≤ 2*(M+1) →
      (∀ rec ∈ extra, BottomReports.Wiring rec) → (∀ rec ∈ extra, Packet.RecordFields rec (4*(M+E+1)^3)) →
      let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits field.values) extra
      let words := CompactFrame.pack w (Packet.input input.directory input.privateWires field.bytes)
      words.length ≤ TeamScales.width order (1/2) ∧ SparseExterior.clock w input.directory input.privateWires field ≤ order^25 ∧
        ∑ o ∈ choices SparseExterior.driver order words, o.2.value = input.weight := by
  obtain ⟨ω,hω,hcell⟩ := SparseExterior.eventually_private_cell 3076 T (B+10) (j+1) H R k
  refine ⟨ω,hω,?_⟩
  filter_upwards [hcell,eventually_ge_atTop 1] with order hclock hn
  intro r M E w Z high hr hrω hM hE hw hwn hhigh hz D s m p P inst bits N cell siteID edgeID portID owner state
    c gadgets digits field howner hin hschema hpub hexp hg hd hdigits hext horder hpos hscalar hrows htables hfactors
    extra hlen hextra hfields
  let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits field.values) extra
  have format := wiring_clock_format hn hr hH hM hE hhigh hz N cell siteID edgeID portID owner state c gadgets
    digits field.values howner hin hschema hpub hexp hg hd hdigits hscalar hrows htables hfactors extra hlen hextra hfields
  have result := hclock r M E w input.privateWires _ hr hrω hM hE hw hwn input.directory field hext horder hpos
    format.static format.compact format.records format.reports format.mass format.raw format.rawDigits
    format.format format.tables format.digits
  exact ⟨result.1,result.2,SparseExterior.cell_value input.directory input.privateWires field hw format.widths result.2⟩

open BottomReports

/-- The genuine source bundles determine the copied row count, the count/use
tail and the final sparse packet. The physically fetched word cap and full
signed private clock follow from the original factors and cell loads. -/
theorem eventually_sparse_supplemented_cell (T H B j R k : ℕ) (hH : 9 ≤ H) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ order : ℕ in atTop, ∀ r M E w Z high : ℕ,
      1 ≤ r → (r:ℝ) ≤ 2^((order:ℝ)^ω) → M ≤ TeamScales.width order (1/5) → E ≤ TeamScales.width order (1/4) →
      0 < w → w ≤ order → high.size+1 ≤ B*(logWidth r order+1)^j → 3*M+Z ≤ 4*(M+E+1)^3 →
      ∀ {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
        (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
        (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ) (field : SparseExterior.Field),
      (∀ v, owner (siteID v) = cell v) → (∀ v, (state v).incoming = incoming N v) →
      (∀ v, (state v).Schema) → load N cell state c false ≤ M → load N cell state c true ≤ M →
      gadgets ≤ M+1 → digits ≤ M+1 → digits ≤ R*(logWidth r order+1)^k →
      SparseExterior.Ordered field.width 0 field.spans → (∀ span ∈ field.spans, 0 < span.bits.length) →
      (∀ v ∈ sites siteID owner c, (state v).ScalarBound Z) →
      (∀ v ∈ sites siteID owner c, (state v).RowBound H) →
      (∀ v, (state v).TableBound T) → (∀ v, (state v).SplitFields (4*(M+E+1)^3) high) →
      ∀ bundles : List Bundle, (bundles.map (fun x => count x.factors)).sum + bundles.length ≤ 2*(M+1) →
      field.width = suppliedSize N cell c → field.tail.length = gadgets*digits+(bundles.map Bundle.useBits).sum →
      field.width+field.tail.length ≤ E →
      (∀ x ∈ bundles, count x.factors ≤ x.header.cap ∧ x.header.copies ≤ 4*(M+E+1)^3 ∧
        x.header.boxBase+x.header.orig+x.header.cap ≤ 4*(M+E+1)^3) →
      let start := countBase N cell state c + gadgets*digits
      let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits field.values)
        (supplements start bundles)
      let words := CompactFrame.pack w (Packet.input input.directory input.privateWires field.bytes)
      words.length ≤ TeamScales.width order (1/2) ∧ SparseExterior.clock w input.directory input.privateWires field ≤ order^25 ∧
        ∑ o ∈ choices SparseExterior.driver order words, o.2.value = input.weight := by
  obtain ⟨ω,hω,valid⟩ := eventually_sparse_cell_with_wiring T H B j R k hH
  refine ⟨ω,hω,?_⟩
  filter_upwards [valid] with order bound
  intro r M E w Z high hr hrω hM hE hw hwn hhigh hz D s m p P inst bits N cell siteID edgeID portID owner state
    c gadgets digits field howner hin hschema hpub hexp hg hd hdigits ord pos hscalar hrows htables hfactors
    bundles hsum supplied tail extent hboxes
  have total : suppliedSize N cell c+gadgets*digits+(bundles.map Bundle.useBits).sum ≤ E := by omega
  have checks := supplement_resources N state cell hin hexp bundles hsum total hboxes
  exact bound r M E w Z high hr hrω hM hE hw hwn hhigh hz N cell siteID edgeID portID owner state
    c gadgets digits field howner hin hschema hpub hexp hg hd hdigits extent ord pos hscalar hrows htables hfactors
    (supplements (countBase N cell state c+gadgets*digits) bundles) checks.1 checks.2.1 checks.2.2

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0102
section


-- SOURCE OAI.Computability.BorderVNP.PackedScheduledSparseCell
section
/-! # A scheduled physical private call at a genuine owner-sorted cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Filter Crossing Shortening CellSparse CellAddresses InheritedBank TeamScales BottomReports
open RoutingISA RoutingISA.CompactMachine RoutingISA.TypedBatch VPVNP.BurstRAM
open scoped Classical


/-- The private budget in the common selected stretch schedule applies to the
actual supplemented cell. Its inputs are the inherited loads, physical sparse
field, and genuine original bundle rows at that length. -/
theorem scheduled_sparse_cell {order r M E w Z high T H B j R k : ℕ}
    (scheduled : Diagonal.SparseCellBudgetAt 3076 T (B+10) (j+1) H R k order r)
    (hn : 1 ≤ order) (hr : 1 ≤ r) (hH : 9 ≤ H) (hM : M ≤ TeamScales.width order (1/5))
    (hE : E ≤ TeamScales.width order (1/4)) (hw : 0<w) (hwn : w≤order)
    (hhigh : high.size+1 ≤ B*(logWidth r order+1)^j) (hz : 3*M+Z ≤ 4*(M+E+1)^3)
    {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
    (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ)
    (field : SparseExterior.Field)
    (howner : ∀ v, owner (siteID v)=cell v) (hin : ∀ v, (state v).incoming=incoming N v)
    (hschema : ∀ v, (state v).Schema) (hpub : load N cell state c false ≤ M) (hexp : load N cell state c true ≤ M)
    (hg : gadgets ≤ M+1) (hd : digits ≤ M+1) (hdigits : digits ≤ R*(logWidth r order+1)^k)
    (hord : SparseExterior.Ordered field.width 0 field.spans) (hpos : ∀ span ∈ field.spans, 0 < span.bits.length)
    (hscalar : ∀ v ∈ sites siteID owner c, (state v).ScalarBound Z)
    (hrows : ∀ v ∈ sites siteID owner c, (state v).RowBound H) (htables : ∀ v, (state v).TableBound T)
    (hfactors : ∀ v, (state v).SplitFields (4*(M+E+1)^3) high)
    (bundles : List Bundle) (hsum : (bundles.map (fun x => count x.factors)).sum+bundles.length ≤ 2*(M+1))
    (supplied : field.width = suppliedSize N cell c) (tail : field.tail.length = gadgets*digits+(bundles.map Bundle.useBits).sum)
    (extent : field.width+field.tail.length ≤ E) (hboxes : ∀ x ∈ bundles,
      count x.factors ≤ x.header.cap ∧ x.header.copies ≤ 4*(M+E+1)^3 ∧ x.header.boxBase+x.header.orig+x.header.cap ≤ 4*(M+E+1)^3) :
    let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits field.values)
      (supplements (countBase N cell state c+gadgets*digits) bundles)
    let words := CompactFrame.pack w (Packet.input input.directory input.privateWires field.bytes)
    words.length ≤ TeamScales.width order (1/2) ∧ SparseExterior.clock w input.directory input.privateWires field ≤ order^25 ∧
      ∑ o ∈ choices SparseExterior.driver order words, o.2.value = input.weight := by
  let extra := supplements (countBase N cell state c+gadgets*digits) bundles
  let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits field.values) extra
  have total : suppliedSize N cell c + gadgets*digits + (bundles.map Bundle.useBits).sum ≤ E := by omega
  have checks := supplement_resources N state cell hin hexp bundles hsum total hboxes
  have cert := wiring_clock_format hn hr hH hM hE hhigh hz N cell siteID edgeID portID owner state c gadgets digits
    field.values howner hin hschema hpub hexp hg hd hdigits hscalar hrows htables hfactors extra checks.1 checks.2.1 checks.2.2
  exact scheduled M E w input.privateWires _ hM hE hw hwn input.directory field extent hord hpos
    cert.static cert.compact cert.records cert.reports cert.mass cert.raw cert.rawDigits cert.format cert.tables cert.digits cert.widths

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedNamedBoxReplay
section
/-! # The complete factor roster on a selected named inner history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Shortening Shortening.Adaptive Shortening.StaticRows Epoch Epoch.Round Cover
open Packing Packing.Inherited Packing.Inherited.BoxRoster CellSparse Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

universe u
variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
    {V E cap : ℕ → ℕ} {w : ℕ} {Extra : ℕ → Type u}
    {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0 < k}
    {nodes : ∀ i : Fin b, src.Node last high V E w k i}
    (r : src.NamedRun last high V E w cap keep hk nodes)
local notation3 "States" => NamedState.Admissible (src.NamedGood last high V E w cap keep)
variable (rows : r.program.SiteRows) (number : e.Entry → ℕ)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val)
    (rosterSeeds src last high i))
variable (base : Fin (V 0) → List (List Factor))

/-- Every attained original histogram has the same public slot array, with
the actual original factors in the repeated input rows and all holes preserved. -/
theorem replayPrivatePrograms_roster (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → States 0)
    (initial : ∀ z, Site.Programs (flat z).val.placed.pack.layout)
    (leaf : ∀ z, Realizes (flat z).val.names.sites (fun v => (initial z v).program.boxes) base)
    (q : (r.program.system.histories n hn (leavesEquiv k _ n flat)).Index) :
    let state := RowTrace.state r.program.system n hn (leavesEquiv k _ n flat) q
    let input := nestedPrivatePrograms (fun a : States 0 => a.val.placed.pack) n flat initial
    Realizes state.val.names.sites
      (fun v => (r.program.replayPrivatePrograms r.saveNames rows number n hn (leavesEquiv k _ n flat) input q v).program.boxes)
      (boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base n) := by
  intro state input
  let valid := fun (n : ℕ) (x : States n) (pr : Site.Programs x.val.placed.pack.layout) =>
    Realizes x.val.names.sites (fun v => (pr v).program.boxes) (boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base n)
  have start : Program.LeavesWithin (view := fun _ (a : States _) => a.val.placed) valid n (leavesEquiv k _ n flat) input :=
    Program.nestedLeaves_within (fun _ (a : States _) => a.val.placed) valid n flat initial leaf
  exact r.program.replayPrivatePrograms_invariant r.saveNames rows number valid
    (fun i c q old h => r.savePrivatePrograms_roster rows number rect base i c q old h) n hn _ input start q

/-- The actual terminal flatten keeps every prescribed public row at its native
site index, including unused slots and original private table references. -/
theorem flatPrivatePrograms_roster (flat : Fin (k^b) → States 0) (initial : ∀ z, Site.Programs (flat z).val.placed.pack.layout)
    (leaf : ∀ z, Realizes (flat z).val.names.sites (fun v => (initial z v).program.boxes) base)
    (q : r.program.Hist flat) :
    let state := RowTrace.state r.program.system b le_rfl (leavesEquiv k _ b flat) q
    Realizes state.val.names.sites
      (fun v => (r.program.flatPrivatePrograms r.saveNames rows number flat initial q v).program.boxes)
      (boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base b) := by
  intro state
  exact r.replayPrivatePrograms_roster rows number rect base b le_rfl flat initial leaf q

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedScheduledPlacedCall
section
/-! # Resource bounds for the actually placed sparse call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Filter Crossing Shortening CellSparse CellAddresses InheritedBank TeamScales BottomReports
open RoutingISA RoutingISA.CompactMachine RoutingISA.TypedBatch VPVNP.BurstRAM
open scoped Classical


/-- The native task that restored this augmented logical cell satisfies both
the word bound on the physical burst and the interpreter's time bound
on every sampled digit. -/
theorem scheduled_placed_call {order r M E w Z high T H B j R k : ℕ}
    (scheduled : Diagonal.SparseCellBudgetAt 3076 T (B+10) (j+1) H R k order r)
    (hn : 1 ≤ order) (hr : 1 ≤ r) (hH : 9 ≤ H) (hM : M ≤ TeamScales.width order (1/5))
    (hE : E ≤ TeamScales.width order (1/4)) (hw : 0<w) (hwn : w≤order)
    (hhigh : high.size+1 ≤ B*(logWidth r order+1)^j) (hz : 3*M+Z ≤ 4*(M+E+1)^3)
    {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
    (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ)
    (field : SparseExterior.Field)
    (howner : ∀ v, owner (siteID v)=cell v) (hin : ∀ v, (state v).incoming=incoming N v)
    (hschema : ∀ v, (state v).Schema) (hpub : load N cell state c false ≤ M) (hexp : load N cell state c true ≤ M)
    (hg : gadgets ≤ M+1) (hd : digits ≤ M+1) (hdigits : digits ≤ R*(logWidth r order+1)^k)
    (hord : SparseExterior.Ordered field.width 0 field.spans) (hpos : ∀ span ∈ field.spans, 0 < span.bits.length)
    (hscalar : ∀ v ∈ sites siteID owner c, (state v).ScalarBound Z)
    (hrows : ∀ v ∈ sites siteID owner c, (state v).RowBound H) (htables : ∀ v, (state v).TableBound T)
    (hfactors : ∀ v, (state v).SplitFields (4*(M+E+1)^3) high)
    (bundles : List Bundle) (hsum : (bundles.map (fun x => count x.factors)).sum+bundles.length ≤ 2*(M+1))
    (supplied : field.width = suppliedSize N cell c) (tail : field.tail.length = gadgets*digits+(bundles.map Bundle.useBits).sum)
    (extent : field.width+field.tail.length ≤ E) (hboxes : ∀ x ∈ bundles,
      count x.factors ≤ x.header.cap ∧ x.header.copies ≤ 4*(M+E+1)^3 ∧ x.header.boxBase+x.header.orig+x.header.cap ≤ 4*(M+E+1)^3)
    {Origin : Type} (placed : CellPacket.Placed Origin) (extra : List Record)
    (read : SparseExterior.logicalCell placed extra field =
      withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits field.values)
        (supplements (countBase N cell state c+gadgets*digits) bundles)) :
    let input := SparseExterior.logicalCell placed extra field
    (CompactFrame.pack w (Packet.input input.directory input.privateWires field.bytes)).length ≤ TeamScales.width order (1/2) ∧
      input.directory.ProfileWidths ∧ SparseExterior.clock w input.directory input.privateWires field ≤ order^25 := by
  intro input
  have bound := scheduled_sparse_cell scheduled hn hr hH hM hE hw hwn hhigh hz N cell siteID edgeID portID owner state
    c gadgets digits field howner hin hschema hpub hexp hg hd hdigits hord hpos hscalar hrows htables hfactors
    bundles hsum supplied tail extent hboxes
  have base := directory_profileWidths owner N cell siteID edgeID portID state c
    (DiagonalTallyCellReports.countFields (countBase N cell state c) gadgets digits) (fun v _ => hschema v)
  dsimp only [input]
  rw [read]
  refine ⟨bound.1,?_,bound.2.1⟩
  intro row hr
  rcases List.mem_append.mp hr with rowOld | rowNew
  · exact base row rowOld
  · exact wiring_profile (supplements_wiring _ bundles row rowNew)

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCompiledEpochBoxRoster
section
/-! # The public box roster on every return of a compiled outer epoch

The native histogram consumes the subdivided child array and fills the fixed
rectangles of its paid templates. Its returned site numbers preserve this
array across the final port flattening.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.StaticRows Packing Packing.Inherited CellSparse
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

private theorem returnedRoster {D : ℕ} {K : Type*} {P : Type} {bits : P → ℕ} (p : Pack D P bits K)
    {s s' : Shape} (hs : s' = s) (rows : Rows s p.layout)
    {body : p.layout.Site → List (List Factor)} {known : Fin s.sites → List (List Factor)}
    (h : BoxRoster.Realizes rows.site body known) :
    BoxRoster.Realizes (returnedRows (p := p) hs rows).site body (known ∘ finCongr (congrArg Shape.sites hs)) := by
  subst s'
  exact h

variable {D m start T t w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

local notation "d" => offset S start t
local notation "counts" => SourcePath.NamedRun.rosterSeeds S.source S.last (S.high d)

/-- Every actual histogram of the compiled outer epoch returns the same public
roster when all children realize the given padded input roster. -/
theorem epochBoxRoster (rows : A.epoch.F.SiteRows) (number : e.Entry → ℕ)
    (rect : ∀ i : Fin S.rounds, V (i.val+1) = siteCapacity e (S.fanIn*V i.val) (counts i))
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (known : Fin (shape t).sites → List (List Factor))
    (hprev : ∀ i, BoxRoster.Realizes (c i).val.rows.site (fun v => (old i v).program.boxes) known)
    (q : A.epoch.F.Hist (A.epoch.run c).flat) :
    BoxRoster.Realizes (A.epoch.term c q).val.rows.site
      (fun v => (A.epoch.privatePrograms rows c old number q v).program.boxes)
      (SourcePath.NamedRun.boxRoster (src := S.source) (last := S.last) (high := S.high d)
        (k := S.fanIn) (V := V) number rect
        (BoxRoster.subdivided ⌈S.budget/S.radius⌉₊ known ∘ finCongr (A.input c).siteWidth) S.rounds
        ∘ finCongr (congrArg Shape.sites endShape)) := by
  let flat := (A.epoch.run c).flat
  let initial := A.epoch.installedPrivatePrograms rows c old
  let input := BoxRoster.subdivided ⌈S.budget/S.radius⌉₊ known ∘ finCongr (A.input c).siteWidth
  have leaf := fun i => A.installedBoxRoster rows c old i known (hprev i)
  have root := A.program.flatPrivatePrograms_roster rows number rect input flat initial leaf q
  let p := flattenPack S.rounds (A.epoch.F.terminal flat q).pack
  let dir := ((A.returned c).run.root q).val.names
  let nativeRows : Rows ⟨V S.rounds,E S.rounds⟩ p.layout := (Terminal.boundaryRows dir).flatten
  change BoxRoster.Realizes ((A.returned c).rows q).site _ _
  rw [(A.returned c).rows_eq q]
  exact returnedRoster p endShape nativeRows root

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSelectedHistoryBoxRoster
section
/-! # The padded box roster on the selected schedule

Starting from the initial factor tables, each epoch extends the site array
with relay slots and appends the scheduled template rectangles. Every private
history of the selected machine realizes this array at its physical site rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited PublicCapacity EnrichedOuter CellSparse Diagonal.ExternalSew
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) (start : ℕ) (number : e.Entry → ℕ)
    (initialRoster : Fin (boundaryShape S start 0).sites → List (List Factor))

/-- Fixed table bodies on the full outer site rectangle, including every unused slot. -/
noncomputable def historyRoster : (t : ℕ) → Fin (boundaryShape S start t).sites → List (List Factor)
  | 0 => initialRoster
  | t+1 => BoxRoster.steps (b := S.rounds) (k := S.fanIn) (V := fun j => (before S start t j).sites)
      e number (fun i => seedCount S start t i.val) (fun _ => rfl)
      (BoxRoster.subdivided (s := boundaryShape S start t) (interiors S)
        (historyRoster t)) S.rounds

omit [NeZero D] in
private theorem steps_congr {b k : ℕ} {V : ℕ → ℕ} {n₁ n₂ : Fin b → ℕ} (h : n₁ = n₂)
    (r₁ : ∀ i, V (i.val+1) = StaticRows.siteCapacity e (k*V i.val) (n₁ i))
    (r₂ : ∀ i, V (i.val+1) = StaticRows.siteCapacity e (k*V i.val) (n₂ i))
    (base : Fin (V 0) → List (List Factor)) :
    BoxRoster.steps e number n₁ r₁ base = BoxRoster.steps e number n₂ r₂ base := by
  subst n₂
  rfl

variable {S start} {P : Type} [Fintype P] {bits : P → ℕ} {T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}

/-- Every attained history realizes the same scheduled table roster as the initial
tables propagate through the actual private programs and returned site directories. -/
theorem Compiled.historyBoxRoster (C : Compiled bits deep budget cap w)
    (rows : ∀ n hn, (C.machine n hn).F.SiteRows) (number : e.Entry → ℕ)
    (bottom : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) 0)
    (base : Site.Programs bottom.val.pack.layout)
    (initialRoster : Fin (boundaryShape S start 0).sites → List (List Factor))
    (initial : BoxRoster.Realizes bottom.val.rows.site (fun v => (base v).program.boxes) initialRoster)
    (t : ℕ) (ht : t ≤ T) (q : (packHistory bottom C.machine.epoch t).Index) :
    BoxRoster.Realizes ((packHistory bottom C.machine.epoch t).term q).val.rows.site
      (fun v => (C.machine.historyPrivatePrograms rows number bottom base t ht q v).program.boxes)
      (historyRoster S start number initialRoster t) := by
  refine C.machine.historyPrivatePrograms_roster rows number (historyRoster S start number initialRoster)
    bottom base initial ?_ t ht q
  intro n hn c old previous z
  let oldRoster := historyRoster S start number initialRoster n
  let extended := BoxRoster.subdivided (s := boundaryShape S start n) (interiors S) oldRoster
  let native := SourcePath.NamedRun.rosterSeeds S.source S.last (S.high (offset S start n))
  have counts : native = fun i => seedCount S start n i.val := funext (stageSeeds_offset S deep hn)
  have rect (i : Fin S.rounds) : (before S start n (i.val+1)).sites =
      StaticRows.siteCapacity e (S.fanIn*(before S start n i.val).sites) (native i) := by
    rw [congrFun counts i]
    rfl
  have step := (C.atLevel n hn).epochBoxRoster (rows n hn) number rect c old oldRoster previous z
  have agree := steps_congr (k := S.fanIn) (V := fun j => (before S start n j).sites)
    number counts rect (fun _ => rfl) extended
  change BoxRoster.Realizes _ _ (BoxRoster.steps (k := S.fanIn) (V := fun j => (before S start n j).sites)
    e number (fun i : Fin S.rounds => seedCount S start n i.val) (fun _ => rfl) extended S.rounds)
  rw [← agree]
  exact step

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSelectedSchemas
section
/-! # Fixed cumulative record formats for all physical epochs

A child first receives its subdivision records. The subsequent path has one
complete copy of this child format at each of its leaves. Flattening and the
outer return use the format of the path's root without appending another
record. All types are fixed by the public schedule and capacities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Shortening Shortening.PublicCapacity Cover Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : Normalized.SiteSchedule e) (start w : ℕ)

/-- Full old endpoint/relay block installed separately for each child at the start of an epoch. -/
noncomputable def installed (t : ℕ) (prior : Format) : Format :=
  prior.append (Format.subdivision (boundaryShape S start t).edges (portSlots S start t 0) (interiors S) w)

/-- The public template for this epoch, beginning with one already subdivided child. -/
noncomputable def pathFrom (t : ℕ) (prior : Format) (j : ℕ) : Format :=
  inner S.source S.last (S.high (EnrichedOuter.offset S start t)) S.fanIn (fun i => (before S start t i).edges)
    (portSlots S start t 0) w (installed S start w t prior) j

/-- The cumulative format at each actual outer boundary. The root of the complete inner tree
is also the source tape of the flattened outer return. -/
noncomputable def epoch (base : Format) : ℕ → Format
  | 0 => base
  | t+1 => pathFrom S start w t (epoch base t) S.rounds

/-- Actual inner state format of an epoch entered with the full saved previous history. -/
noncomputable def stage (base : Format) (t j : ℕ) : Format :=
  pathFrom S start w t (epoch S start w base t) j

/-- The original bottom frame supplies exactly this initial format. -/
@[simp] theorem epoch_zero (base : Format) : epoch S start w base 0 = base := rfl

/-- Subdivision is the first chronological append in each of the outer fan's true children. -/
theorem stage_zero (base : Format) (t : ℕ) :
    stage S start w base t 0 = installed S start w t (epoch S start w base t) := rfl

/-- Flattening ports and final outer placement reuse the root format of the attained inner path. -/
theorem epoch_next (base : Format) (t : ℕ) :
    epoch S start w base (t+1) = stage S start w base t S.rounds := rfl

/-- The named nested-port capacity equals the row-major exterior port count of the same schedule. -/
theorem stage_ports (t j : ℕ) : Parallel.nestedCapacity S.fanIn (portSlots S start t 0) j = portSlots S start t j := by
  rw [nested_ports]; simp [portSlots]

/-- Real seed cardinality on an attained epoch, before any histogram is read. -/
theorem stage_seeds {T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) (i : Fin S.rounds) :
    Fintype.card (Seeds S.source S.last (S.high (EnrichedOuter.offset S start t)) i) = seedCount S start t i :=
  stageSeeds_offset S deep ht i

/-- Exact successor format in the physical schedule's child, cable, argument and seed order.
The inherited port count is the named replay's nested capacity, measured by `stage_ports`. -/
theorem stage_next (base : Format) (t : ℕ) (i : Fin S.rounds) :
    stage S start w base t (i.val+1) =
      innerRound S.source S.last (S.high (EnrichedOuter.offset S start t)) S.fanIn
        (fun j => (before S start t j).edges) (portSlots S start t 0) w i
        (stage S start w base t i.val) :=
  inner_next S.source S.last (S.high (EnrichedOuter.offset S start t)) S.fanIn
    (fun j => (before S start t j).edges) (portSlots S start t 0) w
    (installed S start w t (epoch S start w base t)) i

/-- Complete raw public output at a saved outer site/cable boundary. -/
noncomputable abbrev outerPins (base : Format) (t : ℕ) :=
  (epoch S start w base t).Output (EnrichedOuter.Boundary.Pins S start (boundaryShape S start) w t)
    (boundaryShape S start t).sites w w

/-- Complete named inner output, including the two measured per-site widths and all retained records. -/
noncomputable abbrev stagePins (base : Format) (t j : ℕ) :=
  (stage S start w base t j).Output
    (S.source.StatePins S.last (S.high (EnrichedOuter.offset S start t))
      (fun i => (before S start t i).sites) (fun i => (before S start t i).edges) w j)
    (before S start t j).sites w w

/-- Total state dimensions after adding the earlier record chronology to the returned route. -/
theorem outerPins_card (base : Format) (t : ℕ) :
    Fintype.card (outerPins S start w base t) =
      Fintype.card (EnrichedOuter.Boundary.Pins S start (boundaryShape S start) w t) +
      (boundaryShape S start t).sites*(2*w) +
      (Fintype.card (epoch S start w base t).Rows*(1+w)+Fintype.card (epoch S start w base t).Payload) :=
  Format.output_card ..

/-- The actual inputs and outputs of subdivision include all leaves of the inner combining tree. -/
theorem pre_card (base : Format) (t : ℕ) :
    Fintype.card (Fin (EnrichedOuter.fan S) × outerPins S start w base t) =
      S.fanIn^S.rounds * Fintype.card (outerPins S start w base t) ∧
    Fintype.card (Fin (EnrichedOuter.fan S) × stagePins S start w base t 0) =
      S.fanIn^S.rounds * Fintype.card (stagePins S start w base t 0) := by
  simp only [Fintype.card_prod,Fintype.card_fin,EnrichedOuter.fan,true_and]

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalAugmentedPins
section
/-! # Zero-gate terminal geometry, private extent and chronology on the actual augmented history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained.Terminal

open Packing.Inherited FrozenTape VPVNP.VerifierNetwork

variable {X G Geo : Type} [Fintype X] [Fintype G] [Fintype Geo] {a w d active reserve : ℕ}
variable (S : Format)

local notation "allInputs" => ((X ⊕ Fin reserve) ⊕ S.Output Geo a w d)

/-- Retain the full terminal state for post-sewing work and history adapters. -/
noncomputable def saved : Frame allInputs (S.Output Geo a w d) := Frame.initial Sum.inr

@[simp] theorem saved_size : (saved (X := X) (Geo := Geo) (a := a) (w := w) (d := d) (reserve := reserve) S).size=0 := rfl

/-- Select a terminal route or geometry bit from the saved full outer program. -/
noncomputable def route : Frame allInputs Geo := Frame.initial fun i => .inr (.inl (.inl i))

/-- The width used by the address/export stage. The false column is the true
private work width and the true column is the installed full site extent. -/
noncomputable def width (extent : Bool) : Frame allInputs (Fin a × Fin w) := Frame.initial fun z => .inr (.inl (.inr (z.1,extent,z.2)))

/-- Every frozen enable, owner and scalar field comes from the very same saved
terminal history. No additional evaluation of the chronological tree is needed. -/
noncomputable def history : Frame allInputs (Pins S.Rows S.Payload d) := Frame.initial fun z => .inr (.inr z)

@[simp] theorem route_size : (route (X := X) (a := a) (w := w) (d := d) (reserve := reserve) S (Geo := Geo)).size = 0 := rfl
@[simp] theorem width_size (b : Bool) : (width (X := X) (Geo := Geo) (d := d) (reserve := reserve) (a := a) (w := w) S b).size = 0 := rfl
@[simp] theorem history_size : (history (X := X) (Geo := Geo) (a := a) (w := w) (d := d) (reserve := reserve) S).size = 0 := rfl

variable (aug : Frame (X ⊕ G) ((S.Output Geo a w d) ⊕ Unit)) (ord : G ≃ Fin active) (fit : active≤reserve)
variable (x : X → Bool) (raw : Fin reserve → Bool)
local notation3 "out₀" => fun j : S.Output Geo a w d => aug.eval (Sum.elim x (readProfile ord fit raw)) (.inl j)
local notation3 "branch₀" => Retained.branch aug ord fit x raw

/-- The complete numerical and chronological saved state, at the actual native
profile literal, is exposed directly on these three input selections. -/
theorem read :
    (route S).eval branch₀ = (fun i => out₀ (.inl (.inl i))) ∧
    (∀ b, (width S b).eval branch₀ = fun z => out₀ (.inl (.inr (z.1,b,z.2)))) ∧
    (history S).eval branch₀ = fun j => out₀ (.inr j) := by
  refine ⟨funext fun j => ?_,fun b => funext fun j => ?_,funext fun j => ?_⟩
  · simp [route,Retained.branch]
  · simp [width,Retained.branch]
  · simp [history,Retained.branch]

/-- The input bank for post-sewing transformations and original tape projection
is exactly the augmented history output evaluated on the active broadcast. -/
theorem saved_read : (saved S).eval branch₀ = out₀ := by
  funext j; simp [saved,Retained.branch]

/-- Transport the selected schedule's actual semantic image onto the history
pins consumed by the joined terminal packet. -/
theorem image {A : Type} (siteID : A ↪ Fin a) (program : A → Site) (g : G → Bool)
    (code : readProfile ord fit raw=g)
    (selected : S.schema.Image (fun j => aug.eval (Sum.elim x g) (.inl (.inr j)))
      (siteID.trans Fin.valEmbedding) program) :
    S.schema.Image ((history S).eval branch₀) (siteID.trans Fin.valEmbedding) program := by
  rw [(read S aug ord fit x raw).2.2,code]
  exact selected

end PackedHistoryCircuit.Retained.Terminal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSelectedMeasures
section
/-! # Exact measures at every saved boundary and every attained selected subround

The increments use the actual finite seed type selected at that epoch, the routed
endpoint rectangle, the parallel old cable capacity, and the grouped external port
count. In particular, payload bits are counted independently of the roster length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch Shortening Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : Normalized.SiteSchedule e) (start w : ℕ)

/-- Row, roster, scalar, or bit cost of the actual subdivision block. -/
noncomputable def subIncrement (M : Measure) (t : ℕ) :=
  M.count (Format.subdivision (boundaryShape S start t).edges (portSlots S start t 0) (interiors S) w)

/-- Row, roster, scalar, or bit cost of the actual three fresh rectangles at an
attained round of the schedule. -/
noncomputable def roundIncrement (M : Measure) (t j : ℕ) :=
  if hj : j < S.rounds then
    let A := Seeds S.source S.last (S.high (EnrichedOuter.offset S start t)) ⟨j,hj⟩
    M.count (freshFormat e A ((before S start t j).parallel S.fanIn).edges (portSlots S start t (j+1)) w)
  else 0

/-- Inside an epoch, every fresh node measure is added to all carried children. -/
theorem stage_from_epoch_count (M : Measure) (base : Format) (t j : ℕ) (hj : j ≤ S.rounds) :
    M.count (stage S start w base t j) = combineSlots S.fanIn (roundIncrement S start w M t)
      (M.count (epoch S start w base t)+subIncrement S start w M t) j := by
  induction j with
  | zero => rw [stage_zero,installed,M.append]; rfl
  | succ j ih =>
    have lt : j < S.rounds := hj
    rw [stage_next S start w base t ⟨j,lt⟩,innerRound,Measure.round,combineSlots,ih lt.le,stage_ports]
    simp only [roundIncrement,dite_eq_left lt,Shape.parallel]
    apply congrArg (fun z => _ + M.count z)
    exact congrArg (fun fin => @freshFormat D m _ K _ e _ fin _ _ w) (Subsingleton.elim _ _)

/-- At all outer boundaries the physical measures obey the exact outer cardinality
recurrence, with no previously computed child tape omitted. -/
theorem epoch_count (M : Measure) (base : Format) (t : ℕ) :
    M.count (epoch S start w base t) = epochSlots S.fanIn S.rounds (subIncrement S start w M)
      (roundIncrement S start w M) (M.count base) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [epoch_next,stage_from_epoch_count S start w M base t S.rounds le_rfl,ih]
    rfl

/-- Exact physical row, scalar and bit counts at a node of the true nested tree. -/
theorem stage_count (M : Measure) (base : Format) (t j : ℕ) (hj : j ≤ S.rounds) :
    M.count (stage S start w base t j) = combineSlots S.fanIn (roundIncrement S start w M t)
      (epochSlots S.fanIn S.rounds (subIncrement S start w M) (roundIncrement S start w M) (M.count base) t +
        subIncrement S start w M t) j := by
  rw [stage_from_epoch_count S start w M base t j hj,epoch_count S start w M base t]

/-- Subdivision row cardinality is exactly the number charged by the public owner-lookup tree. -/
theorem sub_slots (t : ℕ) : subIncrement S start w .slots t = subdividedSlots S start t := rfl

/-- The true finite seed type has the very same row cardinality as the indexed directory
used in the proved outer resource recurrence. -/
theorem round_slots {T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) (i : Fin S.rounds) :
    roundIncrement S start w .slots t i.val = freshSlots S start t i.val := by
  rw [roundIncrement,dite_eq_left i.isLt]
  let A := Seeds S.source S.last (S.high (EnrichedOuter.offset S start t)) i
  let old := ((before S start t i.val).parallel S.fanIn).edges
  let n := portSlots S start t (i.val+1)
  change Fintype.card (RoundRows e (0,false) A old n) =
    Fintype.card (RoundRows e (0,false) (Fin (seedCount S start t i.val)) old n)
  have a : Fintype.card A = seedCount S start t i.val := stage_seeds S start deep ht i
  simp only [RoundRows,Fintype.card_sum,main_card,a,Fintype.card_fin]

theorem combine_congr (k base : ℕ) (f g : ℕ → ℕ) (j : ℕ) (he : ∀ i<j, f i = g i) :
    combineSlots k f base j = combineSlots k g base j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [combineSlots,combineSlots,ih (fun i h => he i (Nat.lt_succ_of_lt h)),he j (Nat.lt_succ_self j)]

/-- The actual finite row type at a completed epoch has the exact slot count used by
the parallel carry gate bound. -/
theorem epoch_slots (base : Format) {T : ℕ} (deep : S.floor+1+S.drop*T ≤ start) {t : ℕ} (ht : t ≤ T) :
    Fintype.card (epoch S start w base t).Rows =
      epochSlots S.fanIn S.rounds (subdividedSlots S start) (freshSlots S start) (Fintype.card base.Rows) t := by
  change Measure.slots.count (epoch S start w base t) = _
  induction t with
  | zero => rfl
  | succ t ih =>
    have lt : t < T := ht
    rw [epoch_next,stage_from_epoch_count S start w .slots base t S.rounds le_rfl,ih lt.le,sub_slots,epochSlots]
    apply combine_congr
    intro i hi
    exact round_slots S start w deep lt ⟨i,hi⟩

/-- At every attained subround the actual finite row type is precisely the prior
immutable roster charged in the selected schedule's resource estimate. -/
theorem stage_slots (base : Format) {T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start)
    (ht : t < T) (j : ℕ) (hj : j ≤ S.rounds) :
    Fintype.card (stage S start w base t j).Rows = priorSlots S start (Fintype.card base.Rows) t j := by
  change Measure.slots.count (stage S start w base t j) = _
  rw [stage_from_epoch_count S start w .slots base t j hj,sub_slots]
  change combineSlots S.fanIn _ (Fintype.card (epoch S start w base t).Rows+_) j = _
  rw [epoch_slots S start w base deep ht.le]
  apply combine_congr
  intro i hi
  exact round_slots S start w deep ht ⟨i,hi.trans_le hj⟩

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedNamedResultFields
section
/-! # The unsorted physical endpoint table in the shared selected-node frame

The actual geometric node emits the sparse source and destination words.
The exterior words are the static grouped header, and each inactive
width is zero. These fields supply the native saved bank emitter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open CellAddressCircuit Shortening.PublicEndpoints PackedHistoryCircuit.TerminalCells

/-- Static fields in the common source frame, using the geometric output
selectors, literal bit selectors, and fixed successor rectangle sizes. -/
def Ports.sharedResultFields {np v e v' e' w : ℕ} {B σ τ : Type*}
    (header : Ports np) (fit : v ≤ 2^w) (pin : Inputs B v e w w → σ)
    (sv : v = v') (se : e = e') (select : σ ⊕ Bool → τ) :
    Fields v' e' np 1 w 0 w τ :=
  ((endpointFields fit pin header.host header.width).castRect sv se).mapPins select

/-- Each successor site key is its actual row ordinal in the frozen
rectangle, also after pin selection and capacity transport. -/
theorem Ports.sharedResultSite {np v e v' e' w : ℕ} {B σ τ : Type*}
    (header : Ports np) (fit : v ≤ 2^w) (pin : Inputs B v e w w → σ)
    (sv : v = v') (se : e = e') (select : σ ⊕ Bool → τ) (i : Fin v') :
    ((header.sharedResultFields fit pin sv se select).sites i).val = i.val :=
  (endpointFields fit pin header.host header.width).castRect_site sv se i

end Packing.Inherited.WorkWords

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicRelative Shortening.PublicParallel
open Shortening.StaticRows Shortening.CombiningStep Shortening.PublicEndpoints Packing Inherited CellAddressCircuit
open DirectoryCircuit Diagonal.ExternalSew.FieldExport
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

variable {D m b k np last high w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e)
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "dir" => r.directory i c q
variable (header : WorkWords.Ports np) (port : Port k P i.val ↪ Fin np)
    (oldReads : ∀ j, header.Reads (c j).val.placed.pack.layout (c j).val.names.sites port)
    (small : (WorkWords.PortTable.mk _ port header).Widths (Shortening.Adaptive.width bits k i.val) w)
local notation3 (prettyPrint := false) "next" => header.parallel k (V i.val)
local notation3 (prettyPrint := false) "portRows" => Parallel.portRows k port
local notation3 (prettyPrint := false) "child" => fun z : Fin k × path.StatePins last high V E w i.val => (c z.1).val.words z.2
local notation3 (prettyPrint := false) "geom" => (nodes i).eval (Sum.elim child (NamedReceipt.word st (r.fits i c) q)) ∘ Sum.inl

include oldReads small in
/-- The literal output of the selected geometry node supplies all seven
endpoint columns on its original combining result. -/
theorem rawResultPortEndpoints (fit : V (i.val+1) ≤ 2^w) :
    let pin := fun z : Inputs (Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D))
      (path.asPath.depth last high (i.val+1)+1) ⊕ ↥(path.catalog (i.val+1)))
      (V (i.val+1)) (E (i.val+1)) w w => (Sum.inr (Sum.inr z) : path.StatePins last high V E w (i.val+1))
    Views.EndpointData ((st).result e q).pack.layout
      (TerminalCells.endpointFields fit pin (next).host (next).width) (dir).sites (dir).cables portRows
      ((constants _).eval geom) := by
  intro pin
  let result := (st).result e q
  let saved := result.dense (dir).cables
  let n := (dir).dense
  have hw := small.parallel k (V i.val)
  have portRead : (next).Reads saved.pack.layout n.sites portRows := by
    refine ⟨?_,hw.live,hw.holes⟩
    rintro ⟨j,z⟩
    have pair := finProdFinEquiv.symm_apply_apply (j,port z)
    have prior := NamedRun.retained_sites path last high V E w cap keep hk r i c q ⟨j,(c j).val.placed.pack.layout.attach z⟩
    change (finProdFinEquiv.symm (finProdFinEquiv (j,port z))).1.val * V i.val +
      header.host (finProdFinEquiv.symm (finProdFinEquiv (j,port z))).2 =
      ((dir).sites (.inl ⟨j,(c j).val.placed.pack.layout.attach z⟩)).val
    rw [pair,(oldReads j).attach,prior]
    change j.val * V i.val + _ = _ + V i.val * j.val
    ac_rfl
  let fields := TerminalCells.endpointFields fit pin (next).host (next).width
  have endpoints := TerminalCells.named_endpoints fit pin (next).host (next).width saved.pack.layout n.sites n.cables
    (dir).dummy portRows geom (r.geometry_endpoints i c q) portRead.attach portRead.size hw.fit portRead.hole
  exact Views.EndpointData.of_named_save result saved dir n fields portRows rfl HEq.rfl endpoints

local notation3 (prettyPrint := false) "seedN" => Fintype.card (Shortening.PublicDenseReceipt.Seed (path.pattern i).bins (path.asPath.depth last high (i.val+1)))
local notation3 (prettyPrint := false) "site" => siteRows e (st).input (parallelName fun j => (c j).val.names.sites) (r.directorySeed i).toEmbedding

include oldReads small in
/-- The selected successor fields in the combined source represent every
original output endpoint at its actual static arithmetic name. -/
theorem sharedResultEndpoints (fit : V (i.val+1) ≤ 2^w)
    (sv : V (i.val+1) = siteCapacity e (k*V i.val) seedN)
    (se : E (i.val+1) = edgeCapacity e (k*E i.val) seedN) {τ : Type}
    (select : (path.StatePins last high V E w (i.val+1) ⊕ Bool) → τ) (y : τ → Bool) (wires : y ∘ select = (constants _).eval geom) :
    let pin := fun z : Inputs (Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D))
      (path.asPath.depth last high (i.val+1)+1) ⊕ ↥(path.catalog (i.val+1)))
      (V (i.val+1)) (E (i.val+1)) w w => (Sum.inr (Sum.inr z) : path.StatePins last high V E w (i.val+1))
    Views.EndpointData ((st).result e q).pack.layout ((next).sharedResultFields (w := w) (v := V (i.val+1)) (e := E (i.val+1)) fit pin sv se select)
      site (r.resultCableRows i c q) portRows y := by
  intro pin
  have nativeEnds := r.rawResultPortEndpoints i c q header port oldReads small fit
  let F := TerminalCells.endpointFields fit pin (next).host (next).width
  have sized := r.resultFieldRows i c q F portRows sv se nativeEnds
  exact Views.EndpointData.mapPins (F.castRect sv se) portRows select y wires sized

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkWrapped
section
/-! # Width readback on the wrapped physical epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}

/-- The assigned physical boundary pins, including the two per-site widths. -/
noncomputable abbrev OuterWidthPins (S : SiteSchedule e) (start : ℕ) (shape : ℕ → Shape) (w t : ℕ) :=
  WithWidths (Pins S start shape w t) (shape t).sites w

/-- The assigned physical pins of one source stage, including the two per-site widths. -/
noncomputable abbrev InnerWidthPins (S : SiteSchedule e) (start t : ℕ) (V E : ℕ → ℕ) (w j : ℕ) :=
  WithWidths (S.source.StatePins S.last (S.high (offset S start t)) V E w j) (V j) w

local notation "outer" => Pins S start shape w
local notation "child" => WithWidths (outer t) (Shape.sites (shape t)) w
local notation "next" => WithWidths (outer (t+1)) (Shape.sites (shape (t+1))) w
local notation "stagePins" => S.source.StatePins S.last (S.high (offset S start t)) V E w
local notation "stages" => (fun j => WithWidths (stagePins j) (V j) w)
local notation "counts" => Count S start t (fun _ => w)
local notation "admitted" => Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget)

/-- Full geometric words, live work and extent, and zeros in all vacant width slots of the
actual physical boundary state. -/
structure WidthReads (a : State S start P bits shape outer t) (programs : Site.Programs a.pack.layout)
    (z : child → Bool) : Prop where
  geometry : z ∘ Sum.inl = a.words
  covers : ∀ b, WorkWords.Covers a.rows.site
    (fun v => if b then (programs v).program.size else (programs v).program.work) (assignedColumn b) z

namespace Compilation

variable (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)
    (preFrame : Frame (Fin (fan S) × OuterWidthPins S start shape w t) (Fin (fan S) × InnerWidthPins S start t V E w 0))
    (step : Steps S.fanIn S.rounds (InnerWidthPins S start t V E w) (Count S start t (fun _ => w)))

/-- One augmented physical step, wrapping its actual width subdivision, shared inner nodes,
and geometric return with the two retained root width columns. -/
noncomputable def widthStep : Frame ((Fin (fan S) × child) ⊕ Slot S.fanIn counts S.rounds) (Result next) :=
  wrappedEpoch (W := stages) (G := counts) preFrame step A.widthPost

/-- Exactly the subdivision gates, the inner history gates, and the original terminal placement. -/
theorem widthStep_size : (A.widthStep preFrame step).size = preFrame.size + (flatEpoch step).size + A.post.size :=
  (wrappedEpoch_size preFrame step A.widthPost).trans (congrArg (_+·) A.widthPost_size)

variable (rows : A.epoch.F.SiteRows) (number : e.Entry → ℕ)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t) (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (q : A.epoch.F.Hist (A.epoch.run c).flat) (x : Fin (fan S) × OuterWidthPins S start shape w t → Bool)

/-- The augmented root assignment reached by the real histogram in this wrapped step. -/
noncomputable def widthRoot : stages S.rounds → Bool := fun j => (flatEpoch (k := S.fanIn) (b := S.rounds) (W := stages) (G := counts) step).eval (Sum.elim (preFrame.eval x)
    ((A.epoch.run c).word A.epoch.room q)) (.inl j)

/-- The last inner traversal has read the whole assigned root and its true replayed programs. -/
structure RootWidthReads (y : stages S.rounds → Bool) : Prop where
  geometry : y ∘ Sum.inl = ((A.returned c).run.root q).val.words
  covers : ∀ b, WorkWords.Covers (((A.returned c).run.root q).val.names.sites)
    (fun v => let p := (A.rootPrivate rows c old number q v).program
              if b then p.size else p.work) (assignedColumn b) y

/-- The wrapped circuit on the canonical count words returns the complete boundary assignment
and both width columns on this actual physical successor. -/
theorem widthStep_read (childRead : ∀ i, WidthReads (c i).val (old i) (fun j => x (i,j)))
    (rootRead : A.RootWidthReads rows number c old q (A.widthRoot preFrame step c q x)) :
    WidthReads (A.epoch.term c q).val (A.epoch.privatePrograms rows c old number q)
      (fun j => (A.widthStep preFrame step).eval (Sum.elim x ((A.epoch.run c).word A.epoch.room q)) (.inl j)) := by
  let y := A.widthRoot preFrame step c q x
  rw [widthStep,wrappedEpoch_state]
  constructor
  · funext j
    have oldWords : (fun a : Fin (fan S) × outer t => x (a.1,.inl a.2)) = childWords c :=
      funext fun a => congrFun (childRead a.1).geometry a.2
    change A.widthPost.eval (Sum.elim x y) (.inl j) = A.post.eval
      (Sum.elim (childWords c) ((A.returned c).run.root q).val.words) j
    rw [A.widthPost_geo,oldWords,rootRead.geometry]
  · exact fun b => A.widthPost_covers rows c old number q x y b (rootRead.covers b)

end Compilation
end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkCompiledTree
section
/-! # The complete width-augmented tree on the selected machine's native histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords EnrichedOuter
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}

local notation "bounds" => boundaryShape S start
local notation "outer" => Boundary.Pins S start bounds w
local notation "aug" => (fun t => WithWidths (outer t) (Shape.sites (bounds t)) w)
local notation "sites" => (fun t j => Shape.sites (before S start t j))
local notation "edges" => (fun t j => Shape.edges (before S start t j))
local notation "inner" => (fun t j => WithWidths
  (S.source.StatePins S.last (S.high (offset S start t)) (sites t) (edges t) w j) (sites t j) w)
local notation "guesses" => Machine.Guess S start (fun _ _ => w)
local notation "admitted" => Admissible (Boundary.Good (S := S) (start := start) (bits := bits) (shape := bounds) (w := w) budget)

variable (C : Compiled bits deep budget cap w)

/-- The fixed batched subdivision and width-augmented source nodes on every active processor
rectangle. The outer return uses the minimizing frame of the same compilation. -/
structure WidthFrames (C : Compiled bits deep budget cap w) where
  /-- Subdivision frame that converts the width-augmented outer children to the inner leaf inputs. -/
  pre : ∀ t, t<T → Frame (Fin (fan S) × aug t) (Fin (fan S) × inner t 0)
  /-- Crossing-round circuits on the width-augmented inner states and their count pins. -/
  innerStep : ∀ t, t<T → Steps S.fanIn S.rounds (inner t) (Count S start t (fun _ => w))

variable {C} (frames : WidthFrames C)

/-- The native width-bearing outer circuit steps. Each step is one wrapped physical epoch. -/
noncomputable def WidthFrames.steps : Steps (fan S) T aug guesses :=
  fun t ht => (C.atLevel t ht).widthStep (frames.pre t ht) (frames.innerStep t ht)

variable (rows : ∀ t ht, (C.machine t ht).F.SiteRows) (number : e.Entry → ℕ)
    (invariant : ∀ t (a : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t), Site.Programs a.val.pack.layout → Prop)

/-- Local inner readback on the actual canonical word, and the numerical or placement
invariants needed by the succeeding subdivision. -/
def WidthFrames.InnerReads : Prop :=
  ∀ t (ht : t<T) (c : Fin (fan S) → admitted t) (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (y : Fin (fan S) → aug t → Bool),
    (∀ i, invariant t (c i) (old i) ∧ Boundary.WidthReads (c i).val (old i) (y i)) →
    ∀ q : (C.machine t ht).F.Hist ((C.machine t ht).run c).flat,
    let A := C.atLevel t ht
    let x := fun z : Fin (fan S) × aug t => y z.1 z.2
    invariant (t+1) (A.epoch.term c q) (A.epoch.privatePrograms (rows t ht) c old number q) ∧
    A.RootWidthReads (rows t ht) number c old q (A.widthRoot (frames.pre t ht) (frames.innerStep t ht) c q x)

theorem transferChoice {α I : Type*} (program : α → Type*) (test : ∀ a : α, program a → I → Prop)
    {a b : ProfileSum α} (h : a=b) (p : ∀ q : b.Index, program (b.term q)) (z : b.Index → I)
    (ok : ∀ q, test (b.term q) (p q) (z q)) :
    ∀ q : a.Index, test (a.term q)
      ((Eq.mpr (congrArg (fun r : ProfileSum α => ∀ q : r.Index, program (r.term q)) h) p) q)
      (z (Equiv.cast (congrArg ProfileSum.Index h) q)) := by
  subst b; exact ok

variable {σ : Type} [Fintype σ] (base : Frame σ (Boundary.OuterWidthPins S start (boundaryShape S start) w 0)) (x : σ → Bool)
    (seed : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) 0) (old : Site.Programs seed.val.pack.layout)

/-- The output of the complete augmented circuit on each native packed histogram has
exact geometry and both named widths of its actual recursively installed programs. -/
theorem WidthFrames.pack_read (startRead : invariant 0 seed old ∧ Boundary.WidthReads seed.val old (base.eval x))
    (ok : frames.InnerReads rows number invariant) (n : ℕ) (hn : n ≤ T)
    (q : (packHistory seed C.machine.epoch n).Index) :
    Boundary.WidthReads ((packHistory seed C.machine.epoch n).term q).val
      (C.machine.historyPrivatePrograms rows number seed old n hn q)
      (output frames.steps n hn (repeatLeaf (fan S) base n) x (C.machine.packBits seed n hn q)) := by
  let read t (a : admitted t) (p : Site.Programs a.val.pack.layout) (y : aug t → Bool) :=
    invariant t a p ∧ Boundary.WidthReads a.val p y
  apply (C.machine.private_pack_output seed frames.steps rows number read base x old startRead ?_ n hn q).2
  intro t ht c programs y childRead
  let E := C.machine t ht
  let test (a : admitted (t+1)) (p : Site.Programs a.val.pack.layout) (g : guesses t → Bool) :=
    read (t+1) a p (fun j => (frames.steps t ht).eval (Sum.elim (fun z => y z.1 z.2) g) (.inl j))
  have hlocal (j : E.F.Hist (E.run c).flat) :
      test (E.term c j) (E.privatePrograms (rows t ht) c programs number j) ((E.run c).word E.room j) := by
    obtain ⟨inv,root⟩ := ok t ht c programs y childRead j
    exact ⟨inv,(C.atLevel t ht).widthStep_read (frames.pre t ht) (frames.innerStep t ht) (rows t ht) number c
      programs j (fun z => y z.1 z.2) (fun i => (childRead i).2) root⟩
  have he : C.machine.epoch t c = E.choice c := dite_eq_left ht
  exact transferChoice (fun a : admitted (t+1) => Site.Programs a.val.pack.layout) test he
    (E.privatePrograms (rows t ht) c programs number) ((E.run c).word E.room) hlocal

/-- In the flattened terminal network the same site directory indexes the work and complete
extent of the true terminal program at each host, and every vacant word is zero. -/
theorem WidthFrames.terminal_read
    (startRead : invariant 0 seed old ∧ Boundary.WidthReads seed.val old (base.eval x))
    (ok : frames.InnerReads rows number invariant) (q : (packHistory seed C.machine.epoch T).Index) :
    let a := ((packHistory seed C.machine.epoch T).term q).val
    let y := output frames.steps T le_rfl (repeatLeaf (fan S) base T) x (C.machine.packBits seed T le_rfl q)
    y ∘ Sum.inl = a.words ∧ ∀ b, WorkWords.Covers a.rows.flatten.site
      (fun v => let p := (C.machine.terminalPrivatePrograms rows number seed old q v).program
                if b then p.size else p.work) (assignedColumn b) y := by
  let h := frames.pack_read rows number invariant base x seed old startRead ok T le_rfl q
  exact ⟨h.geometry,h.covers⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalOwnedControlReportSetup
section


/-! # Preparing actual signed report guesses after a returning owned-control program

The compact owned rows come from the stable bundle and control producers. The
physical cell assignments are attached to those rows in that order. The signed
report setup follows from the true returned memory image and the address bounds
and delivered original-site words of the native directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM
open scoped Classical

/-- The report instruction and the positive native fiber use the same public
frame, seed, word bounds and genuine source reads at every possible tape. -/
theorem PreparedReportInput.reportSetup {l : ReportLayout} {w : ℕ} {pub : Arg → Word w} {m : Memory w}
    {q : ReportCursor} {description : ℕ} (ss : List (AssignedCell l))
    (setup : PreparedReportInput pub m (ss.map AssignedCell.report) q description) :
    ReportSetup pub m q description ss :=
  ⟨setup.framePointer,setup.first,by simpa only [List.length_map] using setup.seeded,setup.frameRoom,setup.controlRoom,
    by simpa only [List.length_map] using setup.headerRoom,setup.rawRoom,setup.inputs⟩

namespace ReportDirectory

open Crossing Packing Packing.Inherited Packing.CellAddresses CellSparse
open FiniteEvaluator.OpenSuffix DiagonalTallyAllocation
open RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep

variable {D ns ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (siteOwner : Fin ns → ℕ) (state : N.Site → Site)
variable (g : ∀ c, Fin (guessedSize N cell c) → Bool)
variable (a : ∀ c, Fin (siteSize N cell c (fun v => (state v).size)) → Bool)
variable (x : ∀ c, Fin (suppliedSize N cell c) → Bool)
variable (bottom : ℕ → List BottomReports.Bundle) (observed : ℕ → List (Bool × Option ℕ))

/-- Attach the actual private wire choices, supplied words and original box
inventory to each compact row at its own global cell. -/
noncomputable def assigned {l : ReportLayout} (cs : List (ReportCell l)) :=
  cs.map fun r => FinalCell.assignedReport N cell r.number siteID edgeID portID siteOwner state r
    (g r.number) (a r.number) (x r.number) (bottom r.number) (observed r.number)

/-- Erasing the private assignment leaves the native producer's original rows. -/
theorem assigned_report {l : ReportLayout} (cs : List (ReportCell l)) :
    (assigned N cell siteID edgeID portID siteOwner state g a x bottom observed cs).map AssignedCell.report = cs := by
  simp [assigned,FinalCell.assignedReport,List.map_map,Function.comp_def]

variable {w : ℕ} {p : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {l : ReportLayout} {q : ReportCursor}

/-- Every actual four-stage control return with its proved image enters signed
report preparation on the compact directory's real header, source and count
tables. No prior report choices are used in the source-read certification. -/
theorem setup_after_controls (d : BundleDirectory.Layout) (rows : CellControlRows.Layout)
    (owner : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)
    (sortWidth description : ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (ret : Returns controls p mac s m) :
    let H : Inputs := ⟨d,BundleDirectory.groups owner fun j => (source j).header,sortWidth,rows⟩
    let raw := hostImage (p 0).val (readings m)
    let middle := grouped d owner source raw
    let cs := directoryCells d rows l owner source middle counts
    let ss := assigned N cell siteID edgeID portID siteOwner state g a x bottom observed cs
    H.ReturnImage ret → Bindings pre d rows l → (p 0).val=l.frame → l.seed q (raw (l.frame+90)) raw →
    rows.Room w → l.ScannerControls raw → l.control+28 ≤ banks.bankStart →
    (l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control) →
    (∀ j, (∃ c∈cs, (owner j).val=c.number) → (source j).delivered l description raw ∧ (source j).SiteRoom l w description) →
    l.fieldWidth ≤ w → l.parameters+l.gadgets < 2^w → l.fieldWidth+l.bodyCap < 2^w → post.fresh < 2^w →
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
    (∀ c∈cs, c.privateWires+c.supplied+c.tailWidth<2^w) → ReportSetup p ret.val.2.2 q description ss := by
  intro H raw middle cs ss actual bind fp seed room ctrl controlBefore apart delivered width coord rawRoom space alloc slots endFit
  have image : readings ret.val.2.2=rows.published middle := actual.2.2
  have real := preparedInput_owned d rows owner source raw counts bind fp seed room ctrl controlBefore apart
    delivered width coord rawRoom space alloc slots endFit image
  have original := assigned_report N cell siteID edgeID portID siteOwner state g a x bottom observed cs
  exact PreparedReportInput.reportSetup ss (original.symm ▸ real)

end ReportDirectory
end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalSignedReportEntry
section


/-! # Seeding the genuine signed cell-report directory on the native control return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Packing FiniteEvaluator BorderVNP.Cube DiagonalTallyAllocation DiagonalTallyCellReports
open ReportDirectory TeamContraction.JointHeader

variable (t : Layout) {w team frame offsets control live ports bundles b : ℕ}
variable (owner : Fin bundles → Fin t.cube.cells) (source : Fin bundles → ReportBundle)

local notation "r" => reportLayout t.before t.after frame control t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation "d" => t.bundleLayout frame control bundles
local notation "rows" => t.controlRows team frame offsets control live ports

/-- The actual directory layout identifies all row and bundle pointers. The
physical cell count can be strictly smaller than its padded table capacity. -/
theorem Layout.signedReportBindings (room : t.OpenRoom frame offsets control live ports bundles (2^b) w) :
    Bindings t.before d rows r :=
  ⟨rfl,room.cells,room.bundles,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Recover the descriptor, true zero address and parameter dimension from the
parsed tally frame and the same installed lookup deck used by the signed suffix. -/
theorem Layout.signedReportWords {n b' h K s reserve axes groups cap width : ℕ} {pub : Arg → Word w}
    {mem : Memory w} {P : CubePacket.Inputs n b' h K s ℕ} {id : TableEntry n b' h K s → ℕ}
    {p : PositiveFields reserve axes groups cap t.cube.teams t.dim width} {raw : ℕ}
    (ptr : (pub 0).val=frame) (seed : HeaderSeed t p pub raw team mem)
    (deck : CubePacket.WordPrepared P id pub mem) (zeroAddr : P.frame.zeroAddr=t.cube.stop) :
    readings mem (frame+44)=t.after.descriptors ∧ readings mem (frame+81)=t.cube.stop ∧
      readings mem (frame+95)=t.p.parameters := by
  rw [←ptr]
  exact ⟨seed.seed.words.1,deck.frame.2.2.2.2.2.1.trans zeroAddr,seed.parameters⟩

variable {m : ℕ → ℕ}
variable (place : OpenSuffix.Placement (t.openInputs team frame offsets control live ports bundles b owner
    (fun j => (source j).header)) t.cube t.before frame m)
variable (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)

include place in
/-- Genuine host cable writes target the receiver banks. The reference frame,
geometry counters, and low control table retain their original values. -/
theorem Layout.signedHostWord (x : ℕ) (low : x<t.cube.cellBank) : OpenSuffix.hostImage frame m x=m x := by
  have destination := CubeAllocation.host_dest t.cube frame m place.pointer place.bank place.ends
  exact HostScatter.Layout.prefix_outside _ _ _ _ (fun i hi side own => .inl (low.trans_le (destination i hi side own).1))

include room place in
/-- Read all thirteen report seed words and four scanner controls on the actual
post-host image. The value of count word 90 is then supplied by the real cell
control publisher. -/
theorem Layout.signedReportSeed (base : m (frame+92)=control)
    (inputs : m (frame+44)=t.after.descriptors ∧ m (frame+81)=t.cube.stop ∧ m (frame+95)=t.p.parameters)
    (ctl : ∀ i : Fin 37, m (control+i.val)=t.controls i.val) :
    let host := OpenSuffix.hostImage frame m
    (r).seed t.after.reportCursor (host (frame+90)) host ∧ (r).ScannerControls host := by
  intro host
  have bank := t.open_table_order.2.1
  have primary := room.primary
  have upper := room.controlEnd.trans t.open_table_order.1
  have field (i : ℕ) (hi : i<112) : host (frame+i)=m (frame+i) :=
    t.signedHostWord owner source place _ (by omega)
  have word (i : Fin 37) : host (control+i.val)=t.controls i.val :=
    (t.signedHostWord owner source place _ (by have := i.isLt; omega)).trans (ctl i)
  refine ⟨⟨(field 92 (by decide)).trans base,rfl,(field 95 (by decide)).trans inputs.2.2,
    (field 81 (by decide)).trans inputs.2.1,(field 44 (by decide)).trans inputs.1,
    word 17,word 19,word 22,word 23,word 24,word 25,word 26,word 27⟩,
    ⟨word 12,word 13,word 14,word 7⟩⟩

include room place in
/-- Allocate the report cells that the genuine sorted directory actually owns,
using the physical receiver extent and the true global one-copy source bounds. -/
theorem Layout.signedDirectoryAllocation (axis : Fin (t.cube.n+1))
    (counts : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
    (receive : ∀ c : Fin t.cube.cells, m (offsets+2*t.cube.cables+c.val)+
      (t.p.report.gadgets*t.p.report.countWidth+weightedCopies ((BundleDirectory.sourceRows owner c.val).map source))
        ≤ t.cube.cellStride)
    (supp : ∀ c : Fin t.cube.cells, supplementWords ((BundleDirectory.sourceRows owner c.val).map source) ≤ t.p.report.supplementStride)
    (marks : ∀ j,(source j).positions.length ≤ t.p.report.marked)
    (expanded : (∑ j,(source j).useCount) ≤ t.p.report.uses) :
    let host := OpenSuffix.hostImage frame m
    let cs := directoryCells d rows r owner source (grouped d owner source host) counts
    ReportAllocation t.before t.after (t.cube.cellWriter frame control axis) r cs t.after.reportCursor := by
  intro host cs
  have order := t.open_table_order
  have primary := room.primary
  have offsetTop := room.offsetsEnd
  have after : t.before.limit ≤ t.after.start := by
    change t.before.limit ≤ t.before.limit+3*t.cube.cells+7*t.cube.cells+
      t.p.scratchStride*t.cube.cells+t.p.burstStride*t.cube.cells
    omega
  have past : t.cube.stop ≤ t.before.start := by
    apply LE.le.trans _ t.constants_le_before
    unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  apply allocation_le t.before t.after (t.cube.cellWriter frame control axis) d rows frame control t.p.parameters
    t.p.siteWidth t.p.bodyCap t.cube.stop (t.signedReportBindings room) owner source host counts le_rfl room.cells rfl
    (by change frame+96 ≤ t.cube.cellBank; omega) past after (order.2.1.trans order.2.2)
    (offsetTop.trans order.2.2) _ _ supp room.bundles marks expanded
  · intro c
    change host (t.cube.hostDirectory+2*c.val+1)=t.cube.cellBank+c.val*t.cube.cellStride
    have hc : c.val < t.cube.cells := c.isLt
    have hd := order.2.1
    exact (t.signedHostWord owner source place _ (by omega)).trans (place.bank c.val hc)
  · intro c
    change OpenSuffix.hostImage frame m (offsets+2*t.cube.cables+c.val)+_ ≤ t.cube.cellStride
    have hc : c.val < t.cube.cells := c.isLt
    rw [t.signedHostWord owner source place (offsets+2*t.cube.cables+c.val) (by omega)]
    exact receive c

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalSignedReportSetup
section


/-! # The real signed report setup on each returning owned control path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Packing FiniteEvaluator BorderVNP.Cube DiagonalTallyAllocation DiagonalTallyCellReports
open ReportDirectory TeamContraction.JointHeader DiagonalResidueRAM Crossing Packing.Inherited Packing.CellAddresses CellSparse
open RoutingISA.Evaluator

variable {D ns ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
    (portID : P ↪ Fin np) (siteOwner : Fin ns → ℕ) (state : N.Site → Site)
    (g : ∀ c, Fin (guessedSize N cell c) → Bool)
    (a : ∀ c, Fin (siteSize N cell c (fun v => (state v).size)) → Bool)
    (x : ∀ c, Fin (suppliedSize N cell c) → Bool)
    (bottom : ℕ → List BottomReports.Bundle) (observed : ℕ → List (Bool × Option ℕ))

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

/-- Any authentic return of the four control stages supplies the signed report
input for precisely its owned cells. The original site strings and private
sizes are checked only where the native traversal reads them. -/
theorem Layout.signedReportSetup (axis : Fin (t.cube.n+1)) (description : ℕ)
    (ret : Returns SignedPrep.controls pub mac s mem)
    (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
    (place : OpenSuffix.Placement H t.cube t.before frame (readings mem))
    (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)
    (base : (pub 0).val=frame) (ctrlAt : readings mem (frame+92)=control)
    (inputs : readings mem (frame+44)=t.after.descriptors ∧ readings mem (frame+81)=t.cube.stop ∧
      readings mem (frame+95)=t.p.parameters)
    (ctl : ∀ i : Fin 37, readings mem (control+i.val)=t.controls i.val) (frameEnd : frame+112 ≤ control)
    (receive : ∀ c : Fin t.cube.cells, readings mem (offsets+2*t.cube.cables+c.val)+
      (t.p.report.gadgets*t.p.report.countWidth+weightedCopies ((BundleDirectory.sourceRows owner c.val).map source))
        ≤ t.cube.cellStride)
    (supp : ∀ c : Fin t.cube.cells, supplementWords ((BundleDirectory.sourceRows owner c.val).map source) ≤ t.p.report.supplementStride)
    (marks : ∀ j,(source j).positions.length ≤ t.p.report.marked)
    (expanded : (∑ j,(source j).useCount) ≤ t.p.report.uses)
    (delivered : ∀ j,(∃ c∈cs,(owner j).val=c.number) → (source j).delivered r description host ∧
      (source j).SiteRoom r w description)
    (intervals : SiteIntervals cs description t.cube.cellStride)
    (privateFit : ∀ c∈cs,c.privateWires+c.supplied+c.tailWidth<2^w)
    (widthFit : t.p.siteWidth ≤ w) (sourceFit : t.p.siteWidth+t.p.bodyCap<2^w)
    {u v k : ℕ} (endFit : t.endAddress w u v k<2^w) :
    ReportSetup pub ret.val.2.2 t.after.reportCursor description
      (assigned N cell siteID edgeID portID siteOwner state g a x bottom observed cs) := by
  have returned := (OpenSuffix.control_return_facts H ready ret).2
  obtain ⟨seed,controls⟩ := t.signedReportSeed owner source place room ctrlAt inputs ctl
  have alloc := t.signedDirectoryAllocation owner source place room axis counts receive supp marks expanded
  have controlBound := room.controlEnd.trans t.open_table_order.1
  have space : t.after.fresh<2^w ∧ t.dim<2^w := by
    unfold Layout.endAddress Layout.entry gateBase Layout.valuation Layout.tallyBits AfterTasks.localBase at endFit
    omega
  have actual := setup_after_controls (banks:=t.cube.cellWriter frame control axis) (pre:=t.before) (post:=t.after) (l:=r) (q:=t.after.reportCursor) N cell siteID edgeID portID siteOwner state g a x bottom observed d rows owner source
    (2^b) description counts ret
  dsimp only at actual
  rw [base] at actual
  exact actual returned (t.signedReportBindings room) rfl seed (room.controls_fit team) controls
    (by change control+28 ≤ t.cube.cellBank; omega) (.inr (by change frame+96 ≤ control; omega))
    delivered widthFit space.2 sourceFit space.1 alloc intervals privateFit

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Compact.P133
section


-- ORIGINAL MODULE OAI.Fused.W0112
section


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSelectedReturn
section
/-! # Returning the complete frozen root tape through a physical epoch

The selected minimizing frame already returns the geometry and the two
site-width columns. Aliasing the full root tape adds no gates and forwards
its row flags, sparse site IDs, and immutable public field bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open VPVNP.VerifierNetwork

variable {k : ℕ} {X Y Z OldTape RootTape : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype OldTape] [Fintype RootTape] (post : Frame ((Fin k × X) ⊕ Y) Z)

/-- Apply the existing return on its geometric and width pins and forward the root's frozen tape. -/
noncomputable def forwardRoot :
    Frame ((Fin k × (X ⊕ OldTape)) ⊕ (Y ⊕ RootTape)) (Z ⊕ RootTape) :=
  let select := Sum.map (fun a : Fin k × X => (a.1,.inl a.2)) (Sum.inl : Y → Y ⊕ RootTape)
  (post.subst (Frame.initial select)).withInput.select (Sum.elim Sum.inr (fun t => .inl (.inr (.inr t))))

/-- The complete tape is forwarded by wiring from the already computed root state. -/
theorem forwardRoot_size : (forwardRoot (OldTape:=OldTape) (RootTape:=RootTape) post).size = post.size := by
  simp [forwardRoot]

variable (x : Fin k × (X ⊕ OldTape) → Bool) (y : Y ⊕ RootTape → Bool)

/-- The computed geometry and widths use the original return's input fields. -/
theorem forwardRoot_post (z : Z) : (forwardRoot post).eval (Sum.elim x y) (.inl z) =
    post.eval (Sum.elim (fun i => x (i.1,.inl i.2)) (y ∘ Sum.inl)) z := by
  have eqn : (Frame.initial (Sum.map (fun a : Fin k × X => (a.1,.inl a.2)) (Sum.inl : Y → Y ⊕ RootTape))).eval
      (Sum.elim x y) = Sum.elim (fun i => x (i.1,.inl i.2)) (y ∘ Sum.inl) := by
    funext a; cases a <;> simp
  simp [forwardRoot,eqn]

/-- Every owner, enable, and scalar pin is read from the attained root with the very same index. -/
theorem forwardRoot_tape (j : RootTape) : (forwardRoot post).eval (Sum.elim x y) (.inr j) = y (.inr j) := by
  simp [forwardRoot]

end Packing.Inherited.FrozenTape.ProgramSchemas

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity Packing Inherited FrozenTape
open ProgramSchemas EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : FrozenTape.Format) (t : ℕ) (ht : t<T)
local notation3 "outer" => ProgramSchemas.outerPins S start w base
local notation3 "stage" => ProgramSchemas.stagePins S start w base t
local notation3 "counts" => Count S start t (fun _ => w)

/-- The actual selected post-frame, preserving the cumulative root schema through the outer return. -/
noncomputable def tapePost : Frame ((Fin (fan S) × outer t) ⊕ stage S.rounds) (outer (t+1)) :=
  forwardRoot (C.atLevel t ht).widthPost

/-- The cost of the complete terminal return is just the existing minimizing geometry pass. -/
theorem tapePost_size : (tapePost C base t ht).size = (C.atLevel t ht).post.size :=
  (forwardRoot_size _).trans (C.atLevel t ht).widthPost_size

variable (pre : Frame (Fin (fan S) × ProgramSchemas.outerPins S start w base t)
      (Fin (fan S) × ProgramSchemas.stagePins S start w base t 0))
    (nodes : Steps S.fanIn S.rounds (ProgramSchemas.stagePins S start w base t) (Count S start t (fun _ => w)))

/-- The batched preparation on all real outer children and the complete inner tree run on the
same histogram. The return then keeps the root tape of this actual epoch. -/
noncomputable def tapeStep : Frame ((Fin (fan S) × outer t) ⊕ Slot S.fanIn counts S.rounds) (Result (outer (t+1))) :=
  wrappedEpoch (k := S.fanIn) (b := S.rounds) (X := Fin (fan S) × outer t) (V := outer (t+1))
    (W := ProgramSchemas.stagePins S start w base t) (G := counts) pre nodes (tapePost C base t ht)

/-- The actual gate lists of the three passes, with zero overhead for passing immutable records. -/
theorem tapeStep_size :
    (tapeStep C base t ht pre nodes).size = pre.size + (flatEpoch nodes).size + (C.atLevel t ht).post.size :=
  (wrappedEpoch_size (k := S.fanIn) (b := S.rounds) (X := Fin (fan S) × outer t) (V := outer (t+1))
    (W := ProgramSchemas.stagePins S start w base t) (G := counts) pre nodes (tapePost C base t ht)).trans (congrArg (_+·) (tapePost_size C base t ht))

variable (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)
    (guess : Slot S.fanIn (Count S start t (fun _ => w)) S.rounds → Bool)

/-- Every public tape pin of the saved boundary is the same pin of the chosen inner root. -/
theorem tapeStep_read (i : FrozenTape.Pins (ProgramSchemas.epoch S start w base (t+1)).Rows
    (ProgramSchemas.epoch S start w base (t+1)).Payload w) :
    (tapeStep C base t ht pre nodes).eval (Sum.elim x guess) (.inl (.inr i)) =
      (flatEpoch nodes).eval (Sum.elim (pre.eval x) guess) (.inl (.inr i)) := by
  have read := congrFun (wrappedEpoch_state (k := S.fanIn) (b := S.rounds) (X := Fin (fan S) × outer t)
    (V := outer (t+1)) (W := ProgramSchemas.stagePins S start w base t) (G := counts)
    pre nodes (tapePost C base t ht) x guess) (.inr i)
  exact read.trans (forwardRoot_tape _ _ _ _)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenHistoryBudget
section
/-! # The complete public tree including frozen records, widths and histogram words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter
open Inherited FrozenTape ProgramSchemas EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}

local notation3 "word" => 60*logWidth r n
local notation3 "tiles" => CoverScale.sites (Cube D) start

/-- Per-rectangle charges of the actual additional frozen-tape and work/extent
gates. The fixed multiple of the original selected pass allows reading its
old-only population table, routing and saved geometry on this same node. -/
structure TapeCosts {σ : Type} [Fintype σ] (multiplier C exponent : ℕ)
    (R : Compiled bits deep budget cap word) (base : Format)
    (f : Frame σ (outerPins S start word base 0))
    (pre : ∀ t, t<T → Frame (Fin (fan S) × outerPins S start word base t)
      (Fin (fan S) × stagePins S start word base t 0))
    (nodes : ∀ t, t<T → Steps S.fanIn S.rounds (stagePins S start word base t) (Count S start t (fun _ => word))) : Prop where
  /-- The original grouped grid, its two width fields and its immutable birth records. -/
  leaf : f.size+1 ≤ rowWork C tiles (logWidth r n) exponent (bottom (D:=D) start)
  /-- Full batched subdivisions, owner translations and added relay rows. -/
  subdivision : ∀ t ht, (pre t ht).size ≤ multiplier*(R.machine t ht).pre.size+
    rowWork C tiles (logWidth r n) exponent (boundaryShape S start t)
  /-- Actual selected branch on the same pins, including all chronology, delivery and width updates. -/
  round : ∀ t ht i (hi : i<S.rounds), (nodes t ht i hi).size+(2*S.fanIn+4) ≤
    multiplier*((R.machine t ht).step i hi).size+
      rowWork C tiles (logWidth r n) exponent ((before S start t i).parallel S.fanIn)

private theorem work_mono {c c' u u' V L : ℕ} (shape : Shape)
    (hc : c≤c') (hu : u≤u') (hL : 1≤L) : rowWork c V L u shape ≤ rowWork c' V L u' shape :=
  Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) (Nat.pow_le_pow_right hL hu)

private theorem add_work {k c f u v U V L : ℕ} (shape : Shape) (hu : u≤U) (hv : v≤U) (hL : 1≤L) :
    k*rowWork c V L u shape+rowWork f V L v shape ≤ rowWork (k*c+f) V L U shape := by
  have a := work_mono (V:=V) (L:=L) shape (le_refl c) hu hL
  have b := work_mono (V:=V) (L:=L) shape (le_refl f) hv hL
  exact (Nat.add_le_add (Nat.mul_le_mul_left k a) b).trans_eq (by unfold rowWork; ring)

variable (S) (A a B b J j multiplier fresh extra Q : ℕ)

set_option maxHeartbeats 1500000 in
/-- The complete augmented computation has the same guessed count pins as the
physical source. Each stage reads the public frozen chronology from its actual
predecessors. The seam forwards the root tape without another computation. -/
theorem eventually_tape_budget {p x : ℕ} (scales : EpochScales S p x) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let T := epochs scales.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      let w := 60*logWidth r n
      ∀ (P : Type) [Fintype P] (bits : P → ℕ) (deep : S.floor+1+S.drop*T ≤ start)
        (budget : ℕ → ℕ) (cap : ℕ → ℕ → ℕ) (R : Compiled bits deep budget cap w),
        Machine.LocalSizes (r:=r) (n:=n) A a B b J j R.machine → ∀ (base : Format) {σ : Type} [Fintype σ]
        (f : Frame σ (outerPins S start w base 0))
        (pre : ∀ t, t<T → Frame (Fin (fan S) × outerPins S start w base t) (Fin (fan S) × stagePins S start w base t 0))
        (nodes : ∀ t, t<T → Steps S.fanIn S.rounds (stagePins S start w base t) (Count S start t (fun _ => w))),
        TapeCosts (r:=r) (n:=n) multiplier fresh extra R base f pre nodes →
        ((Q*(compile (fun t ht => R.tapeStep base t ht (pre t ht) (nodes t ht)) T le_rfl (repeatLeaf (fan S) f T)).size+
          Fintype.card (Slot (fan S) (Machine.Guess S start (fun _ _ => w)) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ) := by
  obtain ⟨H,h,bounds⟩ := boundary_costs (Cube D) 60 (Fintype.card (Cube D)) (interiors S) A a B b (fan S)
  let c := H+J+(multiplier*H+fresh)+(multiplier*J+fresh)
  let exp := max extra (max h j)
  obtain ⟨ω,hω,fold⟩ := eventually_schedule_history S scales c exp Q
  refine ⟨ω,hω,?_⟩
  filter_upwards [fold,eventually_boundaries S scales,eventually_ge_atTop 1] with n sum available hn
  intro r hr room T start w P fp bits deep budget cap R original base σ _ f pre nodes measured
  let L := logWidth r n
  let V := CoverScale.sites (Cube D) start
  have hL : 1≤L := by
    change 1≤logWidth r n
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith only [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  have hx : extra≤exp := le_max_left ..
  have hh : h≤exp := (le_max_left h j).trans (le_max_right ..)
  have hj : j≤exp := (le_max_right h j).trans (le_max_right ..)
  apply sum r hr room σ (outerPins S start w base) (stagePins S start w base) (fun t => Count S start t (fun _ => w))
    f nodes pre (fun t ht => R.tapePost base t ht)
  constructor
  · exact measured.leaf.trans (work_mono _ (by dsimp [c]; omega) hx hL)
  · intro t ht
    let shape := boundaryShape S start t
    have high : S.high (offset S start t) ≤ start+1 := by rw [(levels S deep ht).2.2]; dsimp [EnrichedOuter.depth]; omega
    have preRaw := (bounds (r:=r) (n:=n) (z:=start+1) shape hr hn ((available r hr).1 t ht.le) high le_rfl).1
    have preSize := (original.subdivision t ht).trans preRaw
    have total := (measured.subdivision t ht).trans (Nat.add_le_add_right (Nat.mul_le_mul_left multiplier preSize) _)
    exact total.trans ((add_work shape hh hx hL).trans (work_mono shape (by dsimp [c]; omega) le_rfl hL))
  · intro t ht
    let shape := boundaryShape S start (t+1)
    have low : offset S start t ≤ start+1 := by dsimp [offset,EnrichedOuter.depth]; omega
    have postRaw := (bounds (r:=r) (n:=n) (z:=start+1) shape hr hn ((available r hr).1 (t+1) ht) low le_rfl).2
    rw [R.tapePost_size]
    exact (original.terminal t ht).trans (postRaw.trans (work_mono shape (by dsimp [c]; omega) hh hL))
  · intro t ht i hi
    let shape := (before S start t i).parallel S.fanIn
    have old : ((R.machine t ht).step i hi).size ≤ rowWork J V L j shape :=
      (Nat.le_add_right _ _).trans (original.round t ht i hi)
    have sum' := (measured.round t ht i hi).trans (Nat.add_le_add_right (Nat.mul_le_mul_left multiplier old) _)
    exact ⟨sum'.trans ((add_work shape hj hx hL).trans (work_mono shape (by dsimp [c]; omega) le_rfl hL)),
      (original.counts t ht i hi).trans (work_mono shape (by dsimp [c]; omega) hj hL)⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSelectedPrivateFieldRows
section
/-! # Coherent private field rows on the selected machine at every outer level

The repeated flattening of the public inner copy-and-port rectangle defines
the outer port numbering. Each active selected compilation supplies the
actual subdivision, stage and terminal sparse cable rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing Inherited PublicCapacity EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Public outer port capacity, growing by precisely the inner copy fan at each level. -/
def portCapacity (base : ℕ) : ℕ → ℕ
  | 0 => base
  | t+1 => Parallel.nestedCapacity S.fanIn (portCapacity base t) S.rounds

/-- Public outer ports obtained by flattening the genuine nested-copy names. -/
def privatePorts {P : Type} {np : ℕ} (leaf : P ↪ Fin np) :
    (t : ℕ) → Port (fan S) P t ↪ Fin (portCapacity S np t)
  | 0 => leaf
  | t+1 => Flat.portRows S.rounds (Parallel.nestedPorts S.fanIn (privatePorts leaf t) S.rounds)

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {w np : ℕ} (C : Compiled bits deep budget cap w) (leaf : P ↪ Fin np)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)

/-- The actual site/cable/port metadata used by the complete selected machine's private tapes. -/
noncomputable def Compiled.privateSiteRows (t : ℕ) (ht : t<T) : (C.machine t ht).F.SiteRows :=
  (C.atLevel t ht).program.privateSiteRows (privatePorts S leaf t) (seeds t)

/-- No cable or port naming hypothesis is required of the selected physical machine. -/
noncomputable def Compiled.privateFieldRows (t : ℕ) (ht : t<T) :
    (C.machine t ht).FieldRows (C.privateSiteRows leaf seeds t ht) (privatePorts S leaf t) (privatePorts S leaf (t+1)) :=
  (C.atLevel t ht).fieldRows (privatePorts S leaf t) (seeds t)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedNamedPortHeaders
section
/-! # Grouped exterior-port headers in the named replay

The private program uses the nested public port injection at each combining
stage. Its numerical header is the work-width compiler's static port path.
The formulas below connect the exact same public names to the original
port row and the successive site-rectangle offsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Shortening.Adaptive Diagonal.ExternalSew.RowTrace
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open scoped Classical

variable {P : Type} {np : ℕ} (p : Ports np) (leaf : P ↪ Fin np) (k : ℕ) (V : ℕ → ℕ)

/-- The stage's grouped headers indexed by the very same copy-and-port
rectangle used to replay the persistent site programs. -/
def Ports.nested {np : ℕ} (p : Ports np) (k : ℕ) (V : ℕ → ℕ) : (j : ℕ) → Ports (Parallel.nestedCapacity k np j)
  | 0 => p
  | j+1 => (p.nested k V j).parallel k (V j)

/-- The work compiler and the private tape emitter enumerate identical slots. -/
theorem Ports.nested_table (j : ℕ) :
    (PortTable.mk np leaf p).path k V j =
      ⟨Parallel.nestedCapacity k np j,Parallel.nestedPorts k leaf j,p.nested k V j⟩ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [PortTable.path,ih]; rfl

/-- One actual attachment pointer, expressed solely in terms of its original
group and the rectangle displacements along its copy address. -/
theorem Ports.nested_host (j : ℕ) (z : Port k P j) :
    (p.nested k V j).host (Parallel.nestedPorts k leaf j z) =
      flatOffset (fun i a => a.val*V i) j (portEquiv k P j z).1 + p.host (leaf (portEquiv k P j z).2) := by
  induction j with
  | zero => exact (Nat.zero_add _).symm
  | succ j ih =>
    rcases z with ⟨a,z⟩
    have pair := finProdFinEquiv.symm_apply_apply (a,Parallel.nestedPorts k leaf j z)
    rw [portEquiv_succ,flatOffset_succ]
    change (finProdFinEquiv.symm (finProdFinEquiv (a,Parallel.nestedPorts k leaf j z))).1.val * V j +
      (p.nested k V j).host (finProdFinEquiv.symm (finProdFinEquiv (a,Parallel.nestedPorts k leaf j z))).2 = _
    rw [pair,ih,Nat.add_assoc]

/-- The occupied port widths, hole widths and width-word fits all propagate
through a path of the actual nested private-program rows. -/
theorem Ports.nested_widths {bits : P → ℕ} {w : ℕ}
    (small : (PortTable.mk np leaf p).Widths bits w) (j : ℕ) :
    (PortTable.mk _ (Parallel.nestedPorts k leaf j) (p.nested k V j)).Widths (Shortening.Adaptive.width bits k j) w := by
  rw [← p.nested_table leaf k V]
  exact small.path k V j

/-- There is one header per grouped argument slot in each leaf. -/
theorem nested_count (k np j : ℕ) : Parallel.nestedCapacity k np j = k^j*np := by
  induction j with
  | zero => simp [Parallel.nestedCapacity]
  | succ j ih => rw [Parallel.nestedCapacity,ih,pow_succ]; ac_rfl

open Crossing Epoch Epoch.Round Cover Packing
open scoped BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
variable (S : SiteSchedule e) (start : ℕ)

/-- Grouped port header on the public boundary of each outer epoch. The
terminal flattening relabels ports, retaining their compiled numerical slots. -/
noncomputable def Ports.outer {np : ℕ} (p : Ports np) (S : SiteSchedule e) (start : ℕ) : (t : ℕ) → Ports (SelectedSchedule.portCapacity S np t)
  | 0 => p
  | t+1 => (p.outer S start t).nested S.fanIn (fun j => (SelectedSchedule.before S start t j).sites) S.rounds

/-- Physical row of an original argument at the outer boundary. -/
theorem Ports.outer_host (t : ℕ) (z : Port (fan S) P t) :
    (p.outer S start t).host (SelectedSchedule.privatePorts S leaf t z) =
      flatOffset (compiledOffset S start) t (portEquiv (fan S) P t z).1 +
        p.host (leaf (portEquiv (fan S) P t z).2) := by
  induction t with
  | zero => exact (Nat.zero_add _).symm
  | succ t ih =>
    rcases z with ⟨i,z⟩
    let pr := SelectedSchedule.privatePorts S leaf t
    let a := (portEquiv S.fanIn (Port (fan S) P t) S.rounds).symm (i,z)
    have ha := (portEquiv S.fanIn (Port (fan S) P t) S.rounds).apply_symm_apply (i,z)
    have h := (p.outer S start t).nested_host pr S.fanIn
      (fun j => (SelectedSchedule.before S start t j).sites) S.rounds a
    rw [show portEquiv S.fanIn (Port (fan S) P t) S.rounds a = (i,z) from ha] at h
    rw [portEquiv_succ,flatOffset_succ]
    exact h.trans ((congrArg (compiledOffset S start t i + ·) (ih z)).trans (Nat.add_assoc ..).symm)

/-- Complete width receipt at every outer boundary. -/
theorem Ports.outer_widths {bits : P → ℕ} {w : ℕ}
    (small : (PortTable.mk np leaf p).Widths bits w) (t : ℕ) :
    (PortTable.mk _ (SelectedSchedule.privatePorts S leaf t) (p.outer S start t)).Widths (Shortening.Adaptive.width bits (fan S) t) w := by
  induction t with
  | zero => exact small
  | succ t ih =>
    exact ((p.outer S start t).nested_widths (SelectedSchedule.privatePorts S leaf t) S.fanIn
      (fun j => (SelectedSchedule.before S start t j).sites) ih S.rounds).flatten

/-- Count grouped headers in an entire outer tree and an additional partial inner tree. -/
theorem path_count (t j : ℕ) :
    Parallel.nestedCapacity S.fanIn (SelectedSchedule.portCapacity S np t) j = S.fanIn^j * ((fan S)^t*np) := by
  have total (u : ℕ) : SelectedSchedule.portCapacity S np u = (fan S)^u*np := by
    induction u with
    | zero => simp [SelectedSchedule.portCapacity]
    | succ u ih => rw [SelectedSchedule.portCapacity,nested_count,ih,pow_succ]; dsimp only [fan]; ac_rfl
  rw [nested_count,total]

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenPrepHeader
section
/-! # Reindexing the native outer port header to the selected epoch's input rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Epoch Epoch.Round Shortening.Adaptive Packing Packing.Inherited Packing.Inherited.WorkWords Packing.Inherited.FrozenTape
open scoped BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {start : ℕ} (t : ℕ)

/-- Reindex a static port table along equality of its actual capacities. -/
def castHeader {n n' : ℕ} (h : n=n') (p : WorkWords.Ports n) : WorkWords.Ports n' :=
  ⟨p.host ∘ Fin.cast h.symm,p.width ∘ Fin.cast h.symm⟩

/-- Reindexing preserves every named attachment and every public width. -/
theorem castHeader_reads {n n' d v : ℕ} {A : Type} {a : A → ℕ} (N : Network d A a)
    (site : N.Site ↪ Fin v) (port : A ↪ Fin n) (h : n=n') (p : WorkWords.Ports n)
    (read : p.Reads N site port) : (castHeader h p).Reads N site (port.trans (finCongr h).toEmbedding) := by
  subst n'; exact read

/-- The named replay's port count agrees with the full port rectangle at the epoch's input. -/
theorem input_port_count :
    portCapacity S (CoverScale.sites (Cube D) start) t = portSlots S start t 0 :=
  path_count S t 0

/-- The machine's actual recursively flattened header presented on the fixed tape's index type. -/
noncomputable def prepHeader (p : WorkWords.Ports (CoverScale.sites (Cube D) start)) : WorkWords.Ports (portSlots S start t 0) :=
  castHeader (input_port_count (S := S) (start := start) t) (p.outer S start t)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkOuterPorts
section
/-! # Preserving a grouped exterior-port directory through the minimizing return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000

variable {D m np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (q : A.epoch.F.Hist (A.epoch.run c).flat)
    (p : WorkWords.Ports np) (ports : Port S.fanIn (Port (fan S) P t) S.rounds ↪ Fin np)

local notation3 (prettyPrint := false) "R" => A.returned c
local notation3 (prettyPrint := false) "root" => (R).run.root q

/-- The grouped width and attachment directory of the final named inner state is the
directory of the flattened outer state, with the ports enumerated by their original leaves. -/
theorem widthReturn_ports
    (read : p.Reads (root).val.placed.pack.layout (root).val.names.sites ports) :
    p.Reads (A.epoch.term c q).val.pack.layout (A.epoch.term c q).val.rows.site (Flat.portRows S.rounds ports) := by
  have flat := p.flatten (root).val.placed.pack (root).val.names.sites ports read
  refine ⟨fun z => ?_,flat.size,flat.hole⟩
  exact (flat.attach z).trans ((R).rows_attach q z).symm

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteCandidatePortNames
section
/-! # Original private incidence rows in the finite candidate's flattened terminal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Shortening.Adaptive Packing Inherited EnrichedOuter

private theorem nestedPort_val {P : Type} {np : ℕ} (leaf : P ↪ Fin np) (k j : ℕ) (p : Port k P j) :
    let z := portEquiv k P j p
    (Parallel.nestedPorts k leaf j p).val = z.1.val*np+(leaf z.2).val := by
  induction j with
  | zero =>
    change (leaf p).val = 0 * np + (leaf p).val
    simp
  | succ j ih =>
    obtain ⟨a,p⟩ := p
    change (Parallel.nestedPorts k leaf j p).val + Parallel.nestedCapacity k np j * a.val = _
    rw [ih,WorkWords.nested_count,portEquiv_succ,copyIndex_val]
    ring

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

private theorem privatePort_val {P : Type} {np : ℕ} (leaf : P ↪ Fin np) (t : ℕ) (p : Port (fan S) P t) :
    let z := portEquiv (fan S) P t p
    (privatePorts S leaf t p).val = z.1.val*np+(leaf z.2).val := by
  induction t with
  | zero =>
    change (leaf p).val = 0 * np + (leaf p).val
    simp
  | succ t ih =>
    obtain ⟨i,p⟩ := p
    let a := (portEquiv S.fanIn (Port (fan S) P t) S.rounds).symm (i,p)
    have h := nestedPort_val (privatePorts S leaf t) S.fanIn S.rounds a
    rw [show portEquiv S.fanIn (Port (fan S) P t) S.rounds a = (i,p) from Equiv.apply_symm_apply _ _] at h
    have cap : portCapacity S np t = (fan S)^t*np := by
      simpa only [Parallel.nestedCapacity,pow_zero,one_mul] using WorkWords.path_count (np := np) S t 0
    refine h.trans ?_
    rw [ih,cap,portEquiv_succ,copyIndex_val]
    ring

/-- The physical port directory used by the inherited private evaluator
of the selected program on its true flattened terminal. -/
def fieldIncomingPorts (tiles t : ℕ) :=
  Flat.portRows t (privatePorts S (Function.Embedding.refl (Fin tiles)) t)

/-- The numerical input ordinals of the inherited evaluator agree with
the row-major port IDs used by the native geometry exporter. -/
theorem fieldIncomingPorts_val (tiles t : ℕ) (z : Fin ((fan S)^t) × Fin tiles) :
    (fieldIncomingPorts S tiles t z).val = (finProdFinEquiv z).val := by
  have h := privatePort_val S (Function.Embedding.refl (Fin tiles)) t ((portEquiv (fan S) (Fin tiles) t).symm z)
  rw [Equiv.apply_symm_apply] at h
  exact h.trans (by change z.1.val * tiles + z.2.val = z.2.val + tiles * z.1.val; ac_rfl)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGroupedPortFrame
section
/-! # The literal bit frame of the grouped exterior-port header

The two static words of each argument slot share the same two Boolean
constant gates. The wire count depends on the number of grouped tile
arguments, even when a group holds many private block copies.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule PackedHistoryCircuit.Normalized.EnrichedOuter
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {np w D : ℕ} {σ : Type*} [Fintype σ] (p : Ports np)

/-- Two fixed public word columns, selected from the common pair of constants. -/
noncomputable def Ports.frame (p : Ports np) (w : ℕ) (σ : Type*) [Fintype σ] :
    Frame σ (Fin np × Bool × Fin w) :=
  (constants σ).select fun z => constPins w (if z.2.1 then p.width z.1 else p.host z.1) z.2.2

/-- The whole rectangular port header shares two Boolean gates. -/
theorem Ports.frame_size : (p.frame w σ).size ≤ 2 := by
  rw [Ports.frame,Frame.select_size]
  exact constants_size σ

/-- Every fitted literal word evaluates to its designated natural number. -/
theorem Ports.frame_word (x : σ → Bool) (i : Fin np) (size : Bool)
    (fits : (if size then p.width i else p.host i) < 2^w) :
    value (fun j => (p.frame w σ).eval x (i,size,j)) = (if size then p.width i else p.host i) := by
  simp only [Ports.frame,Frame.select_eval]
  exact constPins_value x w _ fits

variable {P : Type} {bits : P → ℕ} (N : Network D P bits) {V : ℕ}
    (sites : N.Site ↪ Fin V) (id : P ↪ Fin np) (reads : p.Reads N sites id)
    (vf : V ≤ 2^w) (wf : ∀ i, p.width i < 2^w) (x : σ → Bool)

include reads vf wf in
/-- The executable bit frame represents the true occupied physical rows and
zero width at each unused argument slot. -/
theorem Ports.frame_reads :
    (∀ a, value (fun j => (p.frame w σ).eval x (id a,false,j)) = (sites (N.attach a)).val) ∧
    (∀ a, value (fun j => (p.frame w σ).eval x (id a,true,j)) = bits a) ∧
    ∀ i ∉ Set.range id, value (fun j => (p.frame w σ).eval x (i,true,j)) = 0 := by
  refine ⟨fun a => ?_,fun a => (p.frame_word x (id a) true (wf _)).trans (reads.size a),
    fun i hi => (p.frame_word x i true (wf i)).trans (reads.hole i hi)⟩
  have fit : p.host (id a) < 2^w := (reads.attach a) ▸ (sites (N.attach a)).isLt.trans_le vf
  exact (p.frame_word x (id a) false fit).trans (reads.attach a)

/-- Tile-indexed exterior bank of the physical grouped grid. -/
def grouped (tiles extent : ℕ) : Ports tiles := ⟨Fin.val,fun _ => extent⟩

/-- Every base row is occupied by its own tile argument. -/
theorem grouped_widths (tiles extent : ℕ) (fit : extent < 2^w) :
    (PortTable.mk tiles (Function.Embedding.refl _) (grouped tiles extent)).Widths (fun _ => extent) w :=
  ⟨fun _ => rfl,fun i hi => (hi ⟨i,rfl⟩).elim,fun _ => fit⟩

variable {m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : PackedHistoryCircuit.Normalized.SiteSchedule e)
    {n r d copies T headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
local notation "axes" => Fintype.card (Cube D)
local notation "tileN" => GridHosts.tileCount axes d
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "word" => 60*TeamScales.logWidth r n

include plan in
/-- The accepted seed plan pays the actual grouped argument width. -/
theorem seed_widths :
    (PortTable.mk tileN (Function.Embedding.refl _) (grouped tileN extent)).Widths (fun _ => extent) word :=
  grouped_widths tileN extent ((Nat.mul_le_mul_left copies (DeckGrid.seed_capacity_le n r axes d).1).trans_lt plan.small)

/-- Every wire in the two-word frame is indexed by a grouped port slot and
one word bit. At every intermediate stage these slots fit its site rectangle. -/
theorem grouped_frame_card (t j : ℕ) :
    let rows := Parallel.nestedCapacity S.fanIn (portCapacity S (GridHosts.tileCount axes d) t) j
    Fintype.card (Fin rows × Bool × Fin w) = 2*rows*w ∧ rows ≤ (before S (d+1) t j).sites := by
  intro rows
  constructor
  · simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; ac_rfl
  · have size : GridHosts.tileCount axes d = CoverScale.sites (Cube D) (d+1) := by
      simp only [GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
    rw [show rows = S.fanIn^j*((fan S)^t*GridHosts.tileCount axes d) from path_count S t j,size]
    exact (FrozenTape.ports_fit S (d+1)).2 t j

/-- The published selector ranges bound the site pointer at every attained
intermediate stage, including the last dense save. -/
theorem path_sites_fit {r n start t : ℕ} {den cut : Fin S.rounds → ℕ}
    (ranges : ∀ i : Fin S.rounds, Ranges S r n start t i (den i) (cut i))
    (j : ℕ) (hj : j ≤ S.rounds) : (before S start t j).sites ≤ 2^(60*TeamScales.logWidth r n) := by
  by_cases hi : j < S.rounds
  · exact (Nat.le_mul_of_pos_left _ S.positiveFanIn).trans ((ranges ⟨j,hi⟩).words.2.2.2.1)
  · obtain rfl : j = S.rounds := by omega
    exact (boundary_fits (S := S) ranges).2

open TeamContraction EnrichedOuter.Boundary

variable {R time pins link inner : ℕ} {Edge : Type} (G : Wiring R r time pins link inner n Edge)


/-- The real physical seed uses its own tile ordinal for every grouped
attachment, for every installed private table and initializer assignment. -/
theorem seed_header_reads
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (table : (DeckGrid.seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*TeamScales.logWidth r n) 0 → Bool) :
    let a := seedState S G d order position copies table words
    (grouped tileN extent).Reads a.pack.layout a.rows.site (Function.Embedding.refl _) := by
  intro a
  exact ⟨fun z => ((seedState_rows S G d order position copies table words).1 z).symm,
    fun _ => rfl,fun i hi => (hi ⟨i,rfl⟩).elim⟩

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNativePort
section
/-! # Physical numbering of the true grouped seed ports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch TeamContraction Packing Shortening Shortening.PublicCapacity
open Diagonal Diagonal.ExternalSew TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D : ℕ}

/-- The original finite array has one grouped port per tile of the selected cover. -/
theorem seedPortCount (d : ℕ) : GridHosts.tileCount (Fintype.card (Cube D)) d = CoverScale.sites (Cube D) (d+1) := by
  simp only [GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]

variable {m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The initial cable directory and its logarithmic words fit at the actual
selected cover, uniformly in the number of teams. -/
theorem eventually_native_bottom_range {a x : ℕ} (scales : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let L := logWidth r n
      1≤L ∧ (boundaryShape S start 0).edges ≤ 2^(60*L) := by
  filter_upwards [eventually_boundaries S scales,eventually_ge_atTop 1] with n rows hn
  intro r hr start L
  have log : 1≤L := by
    rw [show L=Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (Nat.clog_mono_right 2 (by nlinarith only [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  have pow : 2*n*r ≤ 2^L := by
    rw [show L=Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact Nat.le_pow_clog (by decide) _
  have fit : r*n ≤ 2^(60*L) := (show r*n ≤ 2*n*r by nlinarith).trans
    (pow.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  exact ⟨log,(show (boundaryShape S start 0).edges ≤ (boundaryShape S start 0).volume (CoverScale.sites (Cube D) start)
    by dsimp only [Shape.volume]; omega).trans (((rows r hr).1 0 (Nat.zero_le _)).trans fit)⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankCompiledScalars
section
/-! # Terminal scalar fields on the selected physical machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing Inherited PublicCapacity EnrichedOuter
  PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {w np : ℕ} (C : Compiled bits deep budget cap w)

/-- Every active epoch of the selected processor obtains its measurement from
the original installed normalized node and its actual input tuple. -/
theorem Compiled.machine_measures (t : ℕ) (ht : t<T) : (C.machine t ht).Measures :=
  fun i c => ((C.atLevel t ht).program.installed i c).measure

variable (leaf : P ↪ Fin np) (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ) (bottom : Admissible
      (Boundary.Good (S := S) (start := start) (bits := bits) (shape := boundaryShape S start) (w := w) budget) 0)
    (base : Site.Programs bottom.val.pack.layout)

/-- Raw local fields of the terminal private program using the selected machine's
native site, cable, and port numbering. The tile and scalar caps at the bottom
are the sole data-dependent premises. -/
theorem Compiled.terminalPrivatePrograms_localScalars (hm : 0 < m) (B U₀ : ℕ)
    (hcap : SiteCap bottom.val.route base.bankFields true B) (hbase : ∀ v, (base v).program.ScalarBound U₀)
    (q : (packHistory bottom C.machine.epoch T).Index) (v) :
    let L := S.publicProgramFactor^T*B
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    (C.machine.terminalPrivatePrograms (C.privateSiteRows leaf seeds) number bottom base q v).program.ScalarBound
      (max U₀ (coeff*(L+1))) :=
  C.machine.terminalPrivatePrograms_localScalars (C.privateSiteRows leaf seeds) number bottom base hm C.machine_measures
    B U₀ hcap hbase q v

/-- The extent-sensitive finite-grid bottom invariant also gives the same terminal
word bound on the actual selected machine. -/
theorem Compiled.terminalPrivatePrograms_localScalars_of_extent (hm : 0 < m) (B U₀ : ℕ)
    (hcap : SiteCap bottom.val.route base.bankFields true B) (hbase : ∀ v, let s := (base v).program
      s.ScalarBound (max U₀ (max 1 s.size)))
    (q : (packHistory bottom C.machine.epoch T).Index) (v) :
    let L := S.publicProgramFactor^T*B
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    (C.machine.terminalPrivatePrograms (C.privateSiteRows leaf seeds) number bottom base q v).program.ScalarBound
      (max U₀ (coeff*(L+1))) :=
  C.machine.terminalPrivatePrograms_localScalars_of_extent (C.privateSiteRows leaf seeds) number bottom base hm C.machine_measures
    B U₀ hcap hbase q v

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnWirePrivatePorts
section
/-! # Identifying the flattened private port rows in the retained-wire intervals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew

variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype U] [Fintype Cable]
    {bits : A → ℕ} (L : Network D A bits) (lane : P ↪ Σ a, Fin (bits a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout L lane) Free Cable cw)
    (gw : U → ℕ) (owner : U → L.Site)
    {ae ap aq be bp : ℕ} (oldEdge : L.Edge ↪ Fin ae) (before : A ↪ Fin ap) (other : A ↪ Fin aq)
    (edge : (L.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp)

/-- Relabelling the port capacity by equality and preserving each actual row number
preserves the full old-to-new cable interval. -/
theorem wireInterval_ports (capacity : ap=aq) (same : ∀ z, (before z).val=(other z).val)
    (v : L.Site) (z : Incident L v) :
    wireInterval L lane B gw owner oldEdge before edge port v z =
      wireInterval L lane B gw owner oldEdge other edge port v z := by
  subst aq
  obtain rfl : before=other := DFunLike.ext _ _ fun z => Fin.ext (same z)
  rfl

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0104b
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalLocalReportSetup
section
/-! # Physical per-team report data on every chronological choice

The owned directory supplies the same cell descriptors on each control return.
The serializer reads the memory left by the report run for the chosen private
rows, so its fitting conditions can use the corresponding native return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA

/-- Recover the input of the executable report traversal from the physical
allocation, forgetting only the logical native assignments attached to its cells. -/
theorem ReportSetup.preparedInput {l : ReportLayout} {w : ℕ} {pub : Arg → Word w} {m : Memory w}
    {q : ReportCursor} {description : ℕ} {ss : List (AssignedCell l)} (setup : ReportSetup pub m q description ss) :
    PreparedReportInput pub m (ss.map AssignedCell.report) q description :=
  ⟨setup.framePointer,setup.priorZero,by simpa only [List.length_map] using setup.seeded,setup.frameRoom,setup.controlRoom,
    by simpa only [List.length_map] using setup.headersRoom,setup.rawRoom,setup.arena⟩

end DiagonalTallyCellReports

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyCellReports

/-- Install the actual cell list from the owned directory. Every private row
choice runs on the genuine control return and supplies its own post-report
registers and memory to the sparse serializer. -/
noncomputable def LocalReportData.ofReportSetup {l : ReportLayout} {w : ℕ} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w} (cs : List (ReportCell l))
    (cursor : ReportCursor) (description : ℕ)
    (ss : (d : Returns controls pub mac s m) → List (AssignedCell l))
    (actual : ∀ d, (ss d).map AssignedCell.report=cs)
    (setup : ∀ d, ReportSetup pub d.val.2.2 cursor description (ss d))
    (arguments : ∀ (d : Returns controls pub mac s m) (r : Returns prepareCellReports pub mac d.val.2.1 d.val.2.2),
      ArgumentInput pub mac r.val.2.1 r.val.2.2) : LocalReportData pub mac s m where
  layout := l
  cells := cs
  cursor := cursor
  description := description
  seed d := actual d ▸ (setup d).preparedInput
  argumentsFit d rows := arguments d (assignedReportReturnEquiv (actual d ▸ (setup d).preparedInput) mac d.val.2.1 rows)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPhysicalReportData
section
/-! # Physical local report rows and the sparse continuation -/

namespace OAI
namespace Computability
namespace BorderVNP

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

/-- The returned controls supply a fitted report scan and the true allocation
before the private report digits or the sparse argument have been chosen. -/
theorem Layout.signedReportPreparation (axis : Fin (t.cube.n+1)) (description : ℕ)
    (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
    (place : OpenSuffix.Placement H t.cube t.before frame (readings mem))
    (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)
    (base : (pub 0).val=frame) (ctrlAt : readings mem (frame+92)=control)
    (inputs : readings mem (frame+44)=t.after.descriptors ∧ readings mem (frame+81)=t.cube.stop ∧
      readings mem (frame+95)=t.p.parameters)
    (ctl : ∀ i : Fin 37, readings mem (control+i.val)=t.controls i.val) (frameEnd : frame+112 ≤ control)
    (receive : ∀ c : Fin t.cube.cells, readings mem (offsets+2*t.cube.cables+c.val)+
      (t.p.report.gadgets*t.p.report.countWidth+weightedCopies ((BundleDirectory.sourceRows owner c.val).map source))
        ≤ t.cube.cellStride)
    (supp : ∀ c : Fin t.cube.cells, supplementWords ((BundleDirectory.sourceRows owner c.val).map source) ≤ t.p.report.supplementStride)
    (marks : ∀ j,(source j).positions.length ≤ t.p.report.marked)
    (expanded : (∑ j,(source j).useCount) ≤ t.p.report.uses)
    (delivered : ∀ j,(∃ c∈cs,(owner j).val=c.number) → (source j).delivered r description host ∧
      (source j).SiteRoom r w description)
    (intervals : SiteIntervals cs description t.cube.cellStride)
    (privateFit : ∀ c∈cs,c.privateWires+c.supplied+c.tailWidth<2^w)
    (widthFit : t.p.siteWidth ≤ w) (sourceFit : t.p.siteWidth+t.p.bodyCap<2^w)
    {u v k : ℕ} (endFit : t.endAddress w u v k<2^w)
    : ReportAllocation t.before t.after (t.cube.cellWriter frame control axis) r cs t.after.reportCursor ∧
      ∀ ret : Returns SignedPrep.controls pub mac s mem,
        PreparedReportInput pub ret.val.2.2 cs t.after.reportCursor description := by
  classical
  have alloc := t.signedDirectoryAllocation owner source place room axis counts receive supp marks expanded
  refine ⟨alloc,?_⟩
  intro ret
  obtain ⟨seed,controls⟩ := t.signedReportSeed owner source place room ctrlAt inputs ctl
  have controlBound := room.controlEnd.trans t.open_table_order.1
  have space : t.after.fresh<2^w ∧ t.dim<2^w := by
    unfold Layout.endAddress Layout.entry gateBase Layout.valuation Layout.tallyBits AfterTasks.localBase at endFit
    omega
  have image := (OpenSuffix.control_return_facts H ready ret).2.2.2
  change readings ret.val.2.2=(rows).published (grouped d owner source (OpenSuffix.hostImage (pub 0).val (readings mem))) at image
  rw [base] at image
  exact ReportDirectory.preparedInput_owned (banks:=t.cube.cellWriter frame control axis) (pre:=t.before) (post:=t.after)
    (l:=r) (q:=t.after.reportCursor) d rows owner source host counts (t.signedReportBindings room) base seed
    (room.controls_fit team) controls (by change control+28≤t.cube.cellBank; omega)
    (.inr (by change frame+96≤control; omega)) delivered widthFit space.2 sourceFit space.1
    alloc intervals privateFit image

/-- Construct the genuine per-team report directory immediately after its own
control scans. The original bundles and all received header widths determine
the cell list before any report digits or sparse calls have been sampled. -/
noncomputable def Layout.signedLocalReportData (axis : Fin (t.cube.n+1)) (description : ℕ)
    (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
    (place : OpenSuffix.Placement H t.cube t.before frame (readings mem))
    (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)
    (base : (pub 0).val=frame) (ctrlAt : readings mem (frame+92)=control)
    (inputs : readings mem (frame+44)=t.after.descriptors ∧ readings mem (frame+81)=t.cube.stop ∧
      readings mem (frame+95)=t.p.parameters)
    (ctl : ∀ i : Fin 37, readings mem (control+i.val)=t.controls i.val) (frameEnd : frame+112 ≤ control)
    (receive : ∀ c : Fin t.cube.cells, readings mem (offsets+2*t.cube.cables+c.val)+
      (t.p.report.gadgets*t.p.report.countWidth+weightedCopies ((BundleDirectory.sourceRows owner c.val).map source))
        ≤ t.cube.cellStride)
    (supp : ∀ c : Fin t.cube.cells, supplementWords ((BundleDirectory.sourceRows owner c.val).map source) ≤ t.p.report.supplementStride)
    (marks : ∀ j,(source j).positions.length ≤ t.p.report.marked)
    (expanded : (∑ j,(source j).useCount) ≤ t.p.report.uses)
    (delivered : ∀ j,(∃ c∈cs,(owner j).val=c.number) → (source j).delivered r description host ∧
      (source j).SiteRoom r w description)
    (intervals : SiteIntervals cs description t.cube.cellStride)
    (privateFit : ∀ c∈cs,c.privateWires+c.supplied+c.tailWidth<2^w)
    (widthFit : t.p.siteWidth ≤ w) (sourceFit : t.p.siteWidth+t.p.bodyCap<2^w)
    {u v k : ℕ} (endFit : t.endAddress w u v k<2^w)
    (arguments : ∀ (ret : Returns SignedPrep.controls pub mac s mem)
      (report : Returns prepareCellReports pub mac ret.val.2.1 ret.val.2.2),
      Nonempty (SignedPrep.ArgumentInput pub mac report.val.2.1 report.val.2.2)) :
    SignedPrep.LocalReportData pub mac s mem := by
  classical
  have prepared := (t.signedReportPreparation (mac:=mac) (s:=s) owner source counts axis description ready place room base ctrlAt inputs
    ctl frameEnd receive supp marks expanded delivered intervals privateFit widthFit sourceFit endFit).2
  exact ⟨r,cs,t.after.reportCursor,description,prepared,fun ret choices =>
    (arguments ret (assignedReportReturnEquiv (prepared ret) mac ret.val.2.1 choices)).some⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalCellRetainedRows
section
/-! # The complete cell guard on the retained sites in their native row order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open scoped Classical


private theorem combine_some {α : Type*} (a b : Option (List α)) (out : List α) :
    combine a b = some out ↔ ∃ x y, a=some x ∧ b=some y ∧ x++y=out := by
  cases a <;> cases b <;> simp [combine]

/-- Every successful merged guard splits into the actual checked observations
of each site, in the order of the padded, stably sorted physical rows. -/
theorem Directory.flatMap_guarded_iff {V : Type*} (sites : List V) (distinct : sites.Nodup)
    (boxes : List (List Factor)) (rows : V → List Record) (bank : ℕ → Bool) (out : List (Bool × Option ℕ)) :
    (⟨boxes,sites.flatMap rows,[]⟩ : Directory).guardedObservations bank = some out ↔
      ∃ chunks : V → List (Bool × Option ℕ), (∀ v∈sites,
        (⟨boxes,rows v,[]⟩ : Directory).guardedObservations bank=some (chunks v)) ∧ sites.flatMap chunks=out := by
  induction sites generalizing out with
  | nil =>
    simp [Directory.guardedObservations,Directory.observations,Directory.occurrences]
  | cons v vs ih =>
    have fresh := List.nodup_cons.mp distinct
    rw [List.flatMap_cons,append_groups,combine_some]
    constructor
    · rintro ⟨x,y,head,tail,rfl⟩
      obtain ⟨chunks,each,rfl⟩ := (ih fresh.2 y).mp tail
      let all := Function.update chunks v x
      have outside (u : V) (hu : u∈vs) : all u=chunks u := Function.update_of_ne (show u≠v from fun eq => fresh.1 (eq ▸ hu)) ..
      refine ⟨all,?_,?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with eq | belongs
        · subst u; simpa only [all,Function.update_self] using head
        · rw [outside u belongs]; exact each u belongs
      · rw [List.flatMap_cons,show all v=x from Function.update_self ..]
        exact congrArg (x++·) (List.flatMap_congr outside)
    · rintro ⟨all,each,rfl⟩
      exact ⟨all v,vs.flatMap all,each _ List.mem_cons_self,
        (ih fresh.2 _).mpr ⟨all,fun u hu => each u (.tail _ hu),rfl⟩,rfl⟩

end CellSparse

namespace Packing.Inherited.FinalCell

open Crossing CellAddresses CellSparse BankBoxOrdinal
open scoped Classical



variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits' : P → ℕ}
variable (N : Network D P bits') (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
variable (portID : P ↪ Fin np) (state : Site.Programs N) (owner : Fin ns → ℕ)
abbrev program := fun v : N.Site => (state v).program
abbrev sizes := fun v : N.Site => (state v).program.size

/-- From the actual checked compact directory recover each live site's intrinsic
work and observation list. Conversely these birth witnesses with exactly their
forced work and incoming lanes reconstruct the whole checked list, including
sites with zero observations. -/
theorem guarded_birth_iff (c : ℕ) (reports : List (List ℕ)) (ho : ∀ v, owner (siteID v)=cell v)
    (birthLocal : ∀ v, (state v).birth.Local) (schema : ∀ v, (state v).program.Schema)
    (relative : ∀ v, (state v).program.RelativeBoxes) (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c (sizes N state)) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (out : List (Bool × Option ℕ)) :
    let live := sites siteID owner c
    let mem := lookup (bank N cell c (sizes N state) g a x)
    (directory owner N cell siteID edgeID portID (program N state) c reports).guardedObservations mem = some out ↔
      ∃ chunks : N.Site → List (Bool × Option ℕ), live.flatMap chunks=out ∧
        ∀ v (hv : v∈live), let vv : {v : N.Site // cell v=c} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
          let L := state v
          let inputs := Placement.canonical N cell c edgeID portID vv g x ∘ Fin.cast L.size
          ∃ orig : Fin L.birth.work → Bool, L.birth.observe (bits orig (L.retention.readInput inputs)) = some (chunks v) ∧
            siteWords N cell c siteID (sizes N state) a vv = Fin.append (L.retention.complete inputs orig) inputs := by
  intro live mem
  let progs := program N state
  let merged := live.flatMap fun u => (progs u).boxes
  let first := firstBox siteID owner progs
  let rs := fun v => (progs v).placedRows (off N cell siteID progs v) (first v) ++ binding N cell siteID edgeID portID progs v
  change (⟨merged,live.flatMap rs,[]⟩ : Directory).guardedObservations mem=some out ↔ _
  rw [Directory.flatMap_guarded_iff live (sites_nodup siteID owner c)]
  have one (v : N.Site) (hv : v∈live) (chunk : List (Bool × Option ℕ)) :
      let vv : {v : N.Site // cell v=c} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
      let L := state v
      let inputs := Placement.canonical N cell c edgeID portID vv g x ∘ Fin.cast L.size
      (⟨merged,rs v,[]⟩ : Directory).guardedObservations mem = some chunk ↔
        ∃ orig : Fin L.birth.work → Bool, L.birth.observe (bits orig (L.retention.readInput inputs)) = some chunk ∧
          siteWords N cell c siteID (sizes N state) a vv = Fin.append (L.retention.complete inputs orig) inputs := by
    have same := (ho v).symm.trans (site_owner siteID owner hv)
    subst c
    exact Placement.checked_site_birth_iff N cell (cell v) siteID edgeID portID state g a x merged first ⟨v,rfl⟩
      (birthLocal v) (schema v) (firstBox_span N (cell v) siteID owner progs hv) (box_get siteID owner progs hv) (relative v) chunk
  constructor
  · rintro ⟨chunks,each,flat⟩
    exact ⟨chunks,flat,fun v hv => (one v hv _).mp (each v hv)⟩
  · rintro ⟨chunks,flat,each⟩
    exact ⟨chunks,fun v hv => (one v hv _).mpr (each v hv),flat⟩

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalCellTaggedGuard
section
/-! # Recovering the tagged observation fiber from the checked cell bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

variable {inc : ℕ} (L : Site.Lineage inc)

/-- The original private work occupies the initial portion of the physically
staged site word, before the inherited and final incidence intervals. -/
def originalWord (slab : Fin L.program.size → Bool) (j : Fin L.birth.work) : Bool :=
  slab ((j.castLE L.retention.work_le).castAdd L.program.incoming)

/-- A correctly retained site yields its actual birth work at this prefix. -/
theorem originalWord_complete (inputs : Fin L.program.incoming → Bool) (orig : Fin L.birth.work → Bool) :
    L.originalWord (Fin.append (L.retention.complete inputs orig) inputs) = orig := by
  funext j
  change Fin.append (L.retention.complete inputs orig) inputs ((j.castLE L.retention.work_le).castAdd _) = orig j
  rw [Fin.append_left]
  exact L.retention.complete_prefix inputs orig j

end Packing.Inherited.Site.Lineage

namespace Packing.Inherited.FinalCell

open Crossing CellAddresses CellSparse BankBoxOrdinal Diagonal.CellEntries
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits' : P → ℕ}
variable (N : Network D P bits') (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
variable (portID : P ↪ Fin np) (state : Site.Programs N) (owner : Fin ns → ℕ)
variable (c : ℕ) (g : Fin (guessedSize N cell c) → Bool) (x : Fin (suppliedSize N cell c) → Bool)

abbrev progs := fun v : N.Site => (state v).program
abbrev widths := fun v : N.Site => (state v).program.size

/-- True final incidence vector of a site in this cell, in the local program's
input order. -/
noncomputable abbrev currentInput (v : {v : N.Site // cell v=c}) :=
  Placement.canonical N cell c edgeID portID v g x ∘ Fin.cast (state v.val).size

/-- Given the original private bits selected at this term, the real final guard
accepts exactly the canonical retained and incident lanes of all nonzero tagged
sites. The checked output is their genuine observation list in the native stable
order, including successful occurrences whose field value specializes to zero. -/
theorem guarded_tagged_iff {Param Gadget : Type*} (number : Gadget ↪ ℕ)
    (tag : N.Site → Entry Param Gadget) (compatible : (v : N.Site) → (Fin (state v).birth.work → Bool) → Prop)
    (read : (v : {v : N.Site // cell v=c}) → (state v.val).birth.TagRead
      ((state v.val).retention.readInput (currentInput N cell edgeID portID state c g x v))
      (compatible v.val) (tag v.val) number)
    (reports : List (List ℕ)) (ho : ∀ v, owner (siteID v)=cell v)
    (birthLocal : ∀ v, (state v).birth.Local) (schema : ∀ v, (state v).program.Schema)
    (relative : ∀ v, (state v).program.RelativeBoxes)
    (a : Fin (siteSize N cell c (widths N state)) → Bool)
    (selected : ∀ v : {v : N.Site // cell v=c}, compatible v.val ((state v.val).originalWord
      (siteWords N cell c siteID (widths N state) a v))) (out : List (Bool × Option ℕ)) :
    let live := sites siteID owner c
    let mem := lookup (bank N cell c (widths N state) g a x)
    let obs := fun v : N.Site => if hv : cell v=c then (read ⟨v,hv⟩).observations else []
    (directory owner N cell siteID edgeID portID (progs N state) c reports).guardedObservations mem = some out ↔
      live.flatMap obs = out ∧ ∀ v (hv : v∈live),
        let vv : {v : N.Site // cell v=c} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
        let input := currentInput N cell edgeID portID state c g x vv
        tag v ≠ 0 ∧ siteWords N cell c siteID (widths N state) a vv =
          Fin.append ((state v).retention.complete input (read vv).work) input := by
  intro live mem obs
  apply (guarded_birth_iff N cell siteID edgeID portID state owner c reports ho birthLocal schema relative g a x out).trans
  let word := siteWords N cell c siteID (widths N state) a
  let input := currentInput N cell edgeID portID state c g x
  have see (v : {v : N.Site // cell v=c}) (orig : Fin (state v.val).birth.work → Bool) (chunk : List (Bool × Option ℕ))
      (birth : (state v.val).birth.observe (bits orig ((state v.val).retention.readInput (input v)))=some chunk)
      (placed : word v = Fin.append ((state v.val).retention.complete (input v) orig) (input v)) :
      tag v.val≠0 ∧ orig=(read v).work ∧ chunk=(read v).observations := by
    have raw := selected v
    have recovered := (congrArg (state v.val).originalWord placed).trans ((state v.val).originalWord_complete (input v) orig)
    exact ((read v).read orig chunk (recovered ▸ raw)).mp birth
  constructor
  · rintro ⟨chunks,flat,checked⟩
    have each (v : N.Site) (hv : v∈live) :
        let vv : {v : N.Site // cell v=c} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
        (tag v ≠ 0 ∧ word vv = Fin.append ((state v).retention.complete (input vv) (read vv).work) (input vv)) ∧
          chunks v = obs v := by
      let vv : {v : N.Site // cell v=c} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
      obtain ⟨orig,birth,placed⟩ := checked v hv
      obtain ⟨passed,eq,seen⟩ := see vv orig (chunks v) birth placed
      refine ⟨⟨passed,eq ▸ placed⟩,?_⟩
      simpa only [obs,dite_eq_left (show cell v=c from vv.property)] using seen
    exact ⟨(List.flatMap_congr fun v hv => (each v hv).2.symm).trans flat,fun v hv => (each v hv).1⟩
  · rintro ⟨flat,all⟩
    refine ⟨obs,flat,?_⟩
    intro v hv
    let vv : {v : N.Site // cell v=c} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
    have hit := all v hv
    refine ⟨(read vv).work,?_,hit.2⟩
    exact ((read vv).read _ _ (read vv).chosen).mpr ⟨hit.1,rfl,dite_eq_left (show cell v=c from vv.property)⟩

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExtractedBirthPredicate
section
/-! # The predicate recovered from arbitrary raw physical private bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs
open scoped Classical

variable {J : Type*} (slabs : J → Slab) (mult : J → ℕ)

/-- In each original tile, the guessed fine-wire digits of all copies
are precisely the digits assigned by the independent source witness. -/
def birthPredicate (z : BottomChoices slabs mult) (j : J) (w : ℕ → Bool) : Prop :=
  ∀ (i : Fin (mult j)) (k : Fin (slabs j).guessed), w (i.val*(slabs j).stride+k.val) = z j i k

variable {D ns : ℕ} {P Cell : Type} [Fintype P] [DecidableEq Cell] {widths : P → ℕ}
    (N : Network D P widths) (cell : N.Site → Cell) (siteID : N.Site ↪ Fin ns)
    (state : Site.Programs N) (host : J ↪ N.Site)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    {n d blocks b h K s : ℕ} {Team : Type*}
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (q : Routed (b:=b) (s:=s) owners)

local notation3 "size" => placedSize N state
local notation3 "whereAt" => (fun (_ : Routed (b:=b) (s:=s) owners) j => retainedLocation N state host slabs mult birthWidth j)

/-- Actual original-site tape read from the beginning of its own current
staging slab, before validating any of its retained rows. -/
noncomputable def rawBirth (raw : (c : Cell) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    (v : N.Site) : Fin (state v).birth.work → Bool :=
  let bank := privateStaging N cell size (cell v) (raw (cell v))
  (state v).originalWord (siteWords N cell (cell v) siteID size bank ⟨v,rfl⟩)

omit [DecidableEq Cell] in
/-- Even on malformed, unvalidated work vectors, extracting the bottom
choices fixes exactly the native offset-zero original digits of every
retained site. Fresh sites have the vacuous carried predicate. -/
theorem extracted_compatible (raw : (c : Cell) → Fin (externalBase N cell c (placedSize N state)) → Bool) (v : N.Site) :
    let z := extractBottom N cell siteID size owners slabs mult whereAt q raw
    carryPred host (birthPredicate slabs mult z) v (extendWork (rawBirth N cell siteID state raw v)) := by
  intro z j hv
  subst v
  intro i k
  let site := host j
  let loc := retainedLocation N state host slabs mult birthWidth j
  let L := state site
  have fits : k.val < (slabs j).stride := by
    have sfit := (slabs j).fineFits
    have h := k.isLt
    simp only [Slab.stride,Slab.orig,bottomStride]
    omega
  let offset : Fin (slabs j).stride := ⟨k.val,fits⟩
  let ordinal := finProdFinEquiv (i,offset)
  have index : ordinal.val = i.val*(slabs j).stride+k.val := by
    dsimp [ordinal,finProdFinEquiv,offset]
    ac_rfl
  have lim : i.val*(slabs j).stride+k.val < (state site).birth.work :=
    index ▸ ((birthWidth j).symm ▸ ordinal.isLt)
  change (if h : i.val*(slabs j).stride+k.val < (state site).birth.work then
    rawBirth N cell siteID state raw site ⟨_,h⟩ else false) = (BottomLocation.read N cell siteID size loc raw i) offset
  rw [dite_eq_left lim]
  let actual := siteWords N cell (cell site) siteID size (privateStaging N cell size (cell site) (raw (cell site)))
    ⟨site,rfl⟩
  change actual _ = actual _
  apply congrArg actual
  apply Fin.ext
  change i.val*(slabs j).stride+k.val = 0+ordinal.val
  rw [Nat.zero_add]
  exact index.symm

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTaggedPrivateCells
section
/-! # The unique physical site staging for prescribed bottom and cube choices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries
open scoped Classical

variable {D ns ne np : ℕ} {P Cell J Param Gadget : Type} [Fintype P] [DecidableEq Cell]
    {bits' : P → ℕ} (N : Network D P bits') (cell : N.Site → Cell)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    {n d blocks b h K s : ℕ} {Team : Type}
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (supply : Routed (b:=b) (s:=s) owners → ∀ c, Fin (suppliedSize N cell c) → Bool)
    (number : Gadget ↪ ℕ) (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N edgeID portID state (tags z) number (carryPred host (birthPredicate slabs mult z)))

local notation3 "size" => placedSize N state
local notation3 "whereAt" => (fun (_ : Routed (b:=b) (s:=s) owners) j => retainedLocation N state host slabs mult birthWidth j)

section Fixed

variable (z : BottomChoices slabs mult) (q : Routed (b:=b) (s:=s) owners) (c : Cell)
    (g : Fin (guessedSize N cell c) → Bool) (v : {v : N.Site // cell v=c})

/-- The physically addressed cable word in the true compact call's core. -/
noncomputable abbrev localWire := fun (e : Incident N v.val) (i : Fin (N.width e.val)) =>
  (wire N cell c edgeID portID v e i).elim g (supply q c)

/-- The physically addressed free input to this original local factor. -/
noncomputable abbrev localPort := fun (p : Attached N v.val) (i : Fin (bits' p.val)) =>
  supply q c (port N cell c edgeID portID v p i)

/-- The prescribed birth work and ordered scalar observations at this
actual incoming cable word and this independent original assignment. -/
noncomputable def tagReadAt :
    let L := state v.val
    let input := Placement.canonical N cell c edgeID portID v g (supply q c) ∘ Fin.cast L.size
    Site.TagRead L.birth (L.retention.readInput input)
      (fun a => carryPred host (birthPredicate slabs mult z) v.val (extendWork a))
      (tags z v.val (localWire N cell edgeID portID owners supply q c g v)
        (localPort N cell edgeID portID owners supply q c v)) number :=
  (model z v.val (localWire N cell edgeID portID owners supply q c g v)
    (localPort N cell edgeID portID owners supply q c v)).some

end Fixed

/-- All true site lanes, including the independent birth work, forced
retained suffixes and the complete physically addressed incidence vector. -/
noncomputable def taggedExpected (z : BottomChoices slabs mult) (q : Routed (b:=b) (s:=s) owners) :
    Expected N cell (placedSize N state) := fun c g v =>
  let L := state v.val
  let x := Placement.canonical N cell c edgeID portID v g (supply q c) ∘ Fin.cast L.size
  let h := tagReadAt N cell edgeID portID state host slabs mult owners supply number tags model z q c g v
  Fin.append (L.retention.complete x h.work) x

local notation3 "expected" => taggedExpected N cell edgeID portID state host slabs mult owners supply number tags model

omit [DecidableEq Cell] in
/-- Reading arbitrary staged words that agree with the complete local
tag models recovers the specified original private choices bit for bit.
Only the actual original digits are used in this inverse. -/
theorem taggedExpected_recovers (z : BottomChoices slabs mult) (q : Routed (b:=b) (s:=s) owners)
    (raw : Staged N cell siteID size (expected z q)) :
    extractBottom N cell siteID size owners slabs mult whereAt q raw.val = z := by
  funext j i k
  let v := host j
  let c := cell v
  let g := privateWires N cell size c (raw.val c)
  let u : {v : N.Site // cell v=c} := ⟨v,rfl⟩
  let read := tagReadAt N cell edgeID portID state host slabs mult owners supply number tags model z q c g u
  let input := Placement.canonical N cell c edgeID portID u g (supply q c) ∘ Fin.cast (state v).size
  have placed := congrFun (raw.property c) u
  have recovered : rawBirth N cell siteID state raw.val v = read.work :=
    (congrArg (state v).originalWord placed).trans ((state v).originalWord_complete input read.work)
  have actual := extracted_compatible slabs mult N cell siteID state host birthWidth owners q raw.val v j rfl i k
  have canonical := read.chosen j rfl i k
  exact actual.symm.trans ((congrArg (fun bits => extendWork bits (i.val*(slabs j).stride+k.val)) recovered).trans canonical)

/-- With the true tagged site observations, every staged routed assignment
is in bijection with independent bottom choices and one complete cube path. -/
noncomputable def taggedCellsEquiv :
    CheckedCells N cell siteID size owners expected (extractBottom N cell siteID size owners slabs mult whereAt) ≃
      (BottomChoices slabs mult × Physical.Path N cell n d blocks b h K s) :=
  checkedPathEquiv N cell edgeID siteID size owners expected (extractBottom N cell siteID size owners slabs mult whereAt)
    (fun q z raw => taggedExpected_recovers N cell siteID edgeID portID state host slabs mult birthWidth owners supply
      number tags model z q raw)

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end
end
end
