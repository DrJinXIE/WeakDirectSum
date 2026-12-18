module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G040
public import OAI.Grouped.G047
public import OAI.Grouped.G048
public import OAI.Grouped.G052
public import OAI.Grouped.G045
public import OAI.Compact.P119
public import OAI.Grouped.G044
public import OAI.Grouped.G037
public import OAI.Grouped.G050
public import OAI.Grouped.G049
public import OAI.Grouped.G041
public import OAI.Grouped.G033

@[expose] public section

-- CLEAN MODULE OAI.Compact.P128
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.CellSparseExteriorNativeOwned
section


/-! # Initial native exterior task of a genuinely owned signed cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open FragmentBucket Diagonal.ExternalSew.Fragments VPVNP.BurstRAM


variable {w : ℕ} (a : SignedTaskArena.Layout) (f : FragmentRows.Layout) (orig : ℕ → ℕ)
    (fit : f.Fits w orig) (cells : a.fragments.cells=f.cells)

local notation "B" => a.fragments.bucket (List.length (f.stream orig))
local notation "tagOf" => f.bucketTag fit B rfl cells
local notation "quadAt" => f.bucketRow orig B rfl

/-- Its true global ordinal, sorted triple start, dense bank and compact input. -/
noncomputable def emittedOwned (c : Fin a.fragments.cells) (data : ℕ → ℕ → Bool) (dense width : ℕ) (tail : List Bool) : Owned :=
  ⟨c.val,dense,start tagOf c.val,⟨width,spans (f.stream orig) data c.val,tail⟩⟩

/-- The bucket output plus the physical task and report scan supply every
precondition of the per-owned-cell writer. Only the assigned cell's data
words enter this statement. The other teams' inputs may differ. -/
theorem initial_from_emission (c : Fin a.fragments.cells) (data : ℕ → ℕ → Bool)
    (dense width : ℕ) (tail : List Bool) (frame ctl count i : ℕ) {before : NatState}
    (bankRegs : Bank w) (bucketMem m : Memory w)
    (result : Result B tagOf (fun j => FragmentRows.fieldValue (quadAt j)) before (.ofWords bankRegs bucketMem))
    (kept : ∀ addr, (a.fragments.pairs ≤ addr ∧ addr<a.fragments.pairs+2*a.fragments.cells) ∨
      (a.fragments.triples≤addr ∧ addr<a.fragments.triples+3*(f.stream orig).length) →
      readings m addr=readings bucketMem addr)
    (header : readings m (a.before.six+6*i)=c.val ∧ readings m (a.before.six+6*i+2)=width)
    (task : readings m ((a.tasks 0 0 0 0).tasks+7*i+2)=dense ∧
      readings m ((a.tasks 0 0 0 0).tasks+7*i+3)=width+tail.length)
    (ordered : Ordered width 0 (spans (f.stream orig) data c.val))
    (reads : ∀ r ∈ spans (f.stream orig) data c.val, r.Reads m)
    (reports : CompactWrite.Source m (dense+width) tail)
    (low : ∀ r ∈ spans (f.stream orig) data c.val, r.source+r.bits.length≤a.fragments.start)
    (tailLow : dense+width+tail.length≤a.fragments.start)
    (extent : (encode width tail 0 (spans (f.stream orig) data c.val)).length≤a.fragments.stride)
    (capacity : (f.stream orig).length≤a.fragments.capacity)
    (idx : i<a.cube.cells ∧ i<a.p.report.cells)
    (wide : 7<2^w) (high : (a.tasks 0 0 0 0).scratch<2^w) :
    (emittedOwned a f orig fit cells c data dense width tail).Initial (batchLayout a frame ctl count) i m := by
  let o := emittedOwned a f orig fit cells c data dense width tail
  let sp := spans (f.stream orig) data c.val
  let first := start tagOf c.val
  have enum : List.ofFn quadAt=f.stream orig := List.ofFn_getElem
  have own (j : Fin (f.stream orig).length) : (tagOf j).val=(quadAt j).cell := rfl
  obtain ⟨p,h⟩ := Native.cell_header quadAt data c (f.stream orig) enum own result
  change readings bucketMem (a.fragments.pairs+2*c.val)=first at p
  change readings bucketMem (a.fragments.pairs+2*c.val+1)=sp.length at h
  have num : FragmentBucket.count tagOf c = sp.length := (result.counts c).symm.trans h
  have past : first+sp.length≤(f.stream orig).length := by
    rw [←num]
    change start tagOf c.val+FragmentBucket.count tagOf c≤(f.stream orig).length
    exact (start_step tagOf c).symm.le.trans (start_le_rows tagOf (Nat.succ_le_of_lt c.isLt))
  have bankRows := Native.rows_from_bucket quadAt data c (f.stream orig) enum own result
  have inputRows : Native.Stored m (a.fragments.triples+3*first) (dense+width) sp tail := by
    refine ⟨?_,reads,reports⟩
    intro j
    have row := bankRows j
    have words (k : ℕ) (hk : k<3) :
        readings m (a.fragments.triples+3*first+3*j.val+k)=readings bucketMem (a.fragments.triples+3*first+3*j.val+k) := by
      have hi := j.isLt
      apply kept _ (.inr ⟨by omega,by omega⟩)
    exact ⟨(words 0 (by decide)).trans row.logical,(words 1 (by decide)).trans row.physical,
      (words 2 (by decide)).trans row.length⟩
  have layout := batch_regions a
  have scratch : (a.tasks 0 0 0 0).scratch=(a.tasks 0 0 0 0).tasks+7*a.cube.cells := rfl
  have lim : a.fragments.limit≤2^w := by omega
  have room := Native.room_from_arena a.fragments c.val first (dense+width) _ sp tail c.isLt
    (past.trans capacity) low tailLow extent lim
  have countEnd : a.fragments.counts+c.val<a.fragments.limit := by
    have := c.isLt
    dsimp only [FragmentArena.Layout.limit]; omega
  have tableFits := room.tableFits
  have tailFits := room.reportFits
  have outFits := room.outputFits
  have pairLo : a.fragments.pairs+2*a.fragments.cells≤a.fragments.triples := le_rfl
  have tripleLow : a.fragments.triples≤a.fragments.limit := by
    dsimp only [FragmentArena.Layout.limit,FragmentArena.Layout.counts,FragmentArena.Layout.external,
      FragmentArena.Layout.cursors]; omega
  have ci := c.isLt
  have firstKept := kept (a.fragments.pairs+2*c.val) (.inl ⟨by omega,by omega⟩)
  have secondKept := kept (a.fragments.pairs+2*c.val+1) (.inl ⟨by omega,by omega⟩)
  change o.Initial _ _ _
  refine ⟨⟨header.1,header.2,task.1,task.2,firstKept.trans p,secondKept.trans h⟩,inputRows,?_,ordered,room⟩
  refine ⟨wide,?_,?_,?_,?_,tailFits,outFits,?_,?_⟩
  · change a.before.six+6*i+2<2^w; omega
  · change (a.tasks 0 0 0 0).tasks+7*i+3<2^w; omega
  · change a.fragments.pairs+2*c.val+1<2^w; omega
  · change a.fragments.triples+3*(first+sp.length)<2^w
    rw [Nat.mul_add]; omega
  · change a.fragments.counts+c.val<2^w; omega
  · omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedHistoryNormalizedGridShape
section


/-! # The grouped deck grid at the initial schedule boundary -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover _root_.OAI.Computability.BorderVNP.Epoch Packing Shortening.PublicCapacity Diagonal.ExternalSew

/-- At depth zero the schedule allocates exactly the site and cable rows of the grouped grid. -/
theorem gridShape_zero {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) (gridDepth : ℕ) :
    SelectedSchedule.boundary S (gridDepth + 1) 0 =
      RowTrace.bottomShape (Fintype.card (Cube D)) gridDepth := by
  simp only [SelectedSchedule.boundary, epochRows, SelectedSchedule.bottom, RowTrace.bottomShape,
    CoverScale.sites, GridHosts.tileCount, Fintype.card_fun, Fintype.card_fin]

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FragmentRowsOwnedFit
section


/-! # Physical window bounds for an owned cell in the signed cube allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM SparseExterior Diagonal.ExternalSew.Fragments

theorem ordered_stop {width pos : ℕ} {rs : List Span} (h : Ordered width pos rs)
    {r : Span} (hr : r ∈ rs) : r.stop≤width := by
  induction rs generalizing pos with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp hr with rfl|ht
    · exact Native.ordered_bound h.2
    · exact ih h.2 ht

variable {w : ℕ} (a : SignedTaskArena.Layout) (f : FragmentRows.Layout) (orig : ℕ → ℕ)
    (fit : f.Fits w orig) (cells : a.fragments.cells=f.cells)
local notation "B" => a.fragments.bucket (List.length (f.stream orig))
local notation "tagOf" => f.bucketTag fit B rfl cells
local notation "quadAt" => f.bucketRow orig B rfl

/-- Every stored fragment of this cell and the raw suffix lie inside its true
fixed-stride cube bank, below the fragment arena. -/
theorem owned_bank_bounds (c : Fin a.fragments.cells) (data : ℕ → ℕ → Bool) (tail : List Bool)
    (bank : orig (f.host.cells+2*c.val+1)=a.cube.cellBank+c.val*a.cube.cellStride)
    (full : orig (f.supplied+c.val)+tail.length≤a.cube.cellStride)
    (ordered : Ordered (orig (f.supplied+c.val)) 0 (spans (f.stream orig) data c.val)) :
    (∀ r ∈ spans (f.stream orig) data c.val, r.source+r.bits.length≤a.fragments.start) ∧
      orig (f.host.cells+2*c.val+1)+orig (f.supplied+c.val)+tail.length≤a.fragments.start := by
  have hmul := Nat.mul_le_mul_right a.cube.cellStride (show c.val+1≤a.cube.cells from c.isLt)
  rw [Nat.succ_mul] at hmul
  have cap := (arena_order a).2.2.1
  change a.cube.cellBank+a.cube.cells*a.cube.cellStride≤a.fragments.start at cap
  constructor
  · intro r hr
    have size := ordered_stop ordered hr
    obtain ⟨q,member,rfl⟩ := List.mem_map.mp hr
    obtain ⟨qmem,tag⟩ := List.mem_filter.mp member
    have qc : q.cell=c.val := of_decide_eq_true tag
    have pos := (stream_located f.host orig _ _ q qmem).2
    rw [qc,bank] at pos
    simp only [Span.stop,Quad.span,List.length_ofFn] at size ⊢
    omega
  · omega

theorem scratch_below (a : SignedTaskArena.Layout) (w u v k : ℕ) :
    (a.tasks 0 0 0 0).scratch≤a.endAddress w u v k := by
  have last := (a.task_bounds 0 0 0 0).2.2.1
  have bursts : (a.tasks 0 0 0 0).scratch≤(a.tasks 0 0 0 0).bursts := Nat.le_add_right ..
  have before : a.after.start≤a.after.localBase := by
    rw [DiagonalTallyAllocation.AfterTasks.localBase,a.after.footprint]; omega
  dsimp only [SignedTaskArena.Layout.endAddress,SignedTaskArena.Layout.entry,DiagonalResidueRAM.gateBase,
    SignedTaskArena.Layout.valuation,SignedTaskArena.Layout.tallyBits]
  omega

/-- Real source addresses, row capacity and every task fit follow from the physical
cube bank, the occupied row counts, and the signed arena's single high-water bound. -/
theorem owned_initial_in_arena (c : Fin a.fragments.cells) (data : ℕ → ℕ → Bool) (tail : List Bool)
    (frame ctl count i u v k : ℕ) {before : NatState} (regs : Bank w) (bucketMem now : Memory w)
    (result : FragmentBucket.Result B tagOf (fun j => fieldValue (quadAt j)) before (.ofWords regs bucketMem))
    (kept : ∀ addr, (a.fragments.pairs≤addr ∧ addr<a.fragments.pairs+2*a.fragments.cells) ∨
      (a.fragments.triples≤addr ∧ addr<a.fragments.triples+3*(f.stream orig).length) →
        readings now addr=readings bucketMem addr)
    (bank : orig (f.host.cells+2*c.val+1)=a.cube.cellBank+c.val*a.cube.cellStride)
    (full : orig (f.supplied+c.val)+tail.length≤a.cube.cellStride)
    (cables : f.host.count=a.cube.cables) (raw : f.count≤a.cube.maxRows)
    (idx : i<a.cube.cells ∧ i<a.p.report.cells) (high : a.endAddress w u v k<2^w) :
    let dense := orig (f.host.cells+2*c.val+1)
    let width := orig (f.supplied+c.val)
    let ss := spans (f.stream orig) data c.val
    readings now (a.before.six+6*i)=c.val → readings now (a.before.six+6*i+2)=width →
    readings now ((a.tasks 0 0 0 0).tasks+7*i+2)=dense →
    readings now ((a.tasks 0 0 0 0).tasks+7*i+3)=width+tail.length →
    Ordered width 0 ss → (∀ r ∈ ss, r.Reads now) → CompactWrite.Source now (dense+width) tail →
    (encode width tail 0 ss).length≤a.fragments.stride →
    (emittedOwned a f orig fit cells c data dense width tail).Initial (batchLayout a frame ctl count) i now := by
  intro dense width ss num wid base len ordered reads reports extent
  obtain ⟨sources,tailFits⟩ := owned_bank_bounds a f orig c data tail bank full ordered
  have rows := stream_length f.host orig (fun c => orig (f.supplied+c)) ((List.range f.count).map (f.row orig))
  simp only [List.length_map,List.length_range,cables] at rows
  change (f.stream orig).length≤2*a.cube.cables+f.count at rows
  have capacity : (f.stream orig).length≤a.fragments.capacity := by
    change (f.stream orig).length≤2*a.cube.cables+a.cube.maxRows+1; omega
  exact initial_from_emission a f orig fit cells c data dense width tail frame ctl count i regs bucketMem now
    result kept ⟨num,wid⟩ ⟨base,len⟩ ordered reads reports sources tailFits extent capacity idx
    (by have := fit.head; omega) ((scratch_below a w u v k).trans_lt high)

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedHistoryNormalizedGrid
section


/-! # The assigned grouped grid at the base of the normalized site history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Packing.PhysicalEpochs Packing.DeckGrid
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction Shortening.PreparedBins
open Shortening.PublicCapacity Shortening.Adaptive
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge) (d : ℕ)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (copies : ℕ) {w : ℕ}

local notation "axes" => Fintype.card (Cube D)
local notation "N" => seedBundle G axes d order position copies
local notation "B" => SelectedSchedule.boundary S (d+1)
local notation "tileWidth" => GridHosts.inputBlockWidth r n axes d
local notation "O" => Pins S (d+1) B w

/-- The assigned bottom pack carries the exact public grid routes, tile and direction
numbers, arbitrary private field tables, and the words computed by the initializer. -/
noncomputable def seedState (table : (N).Tables K) (words : O 0 → Bool) :
    State S (d+1) (Fin (GridHosts.tileCount axes d)) (fun _ => copies*tileWidth) B O 0 :=
  ⟨⟨N,table⟩,seedRoutes S G d order position copies table,
    returnedRows (p := Pack.mk N table) (gridShape_zero S d) (groupedGridRows G axes d order position copies),
    fun _ => (1 : Fin axes → Deck (d+2)),words⟩

private theorem rowNumbers {D : ℕ} {P : Type} {K : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    {s s' : Shape} (hs : s' = s) (rows : Rows s p.layout) :
    (∀ v, ((returnedRows (p := p) hs rows).site v).val = (rows.site v).val) ∧
    (∀ a, ((returnedRows (p := p) hs rows).edge a).val = (rows.edge a).val) := by
  subst s'; exact ⟨fun _ => rfl,fun _ => rfl⟩

/-- The row of an exterior block is its original tile ordinal. The cable row is the
row-major pair of its source tile ordinal and its physical Cayley direction. -/
theorem seedState_rows (table : (N).Tables K) (words : O 0 → Bool) :
    let a := seedState S G d order position copies table words
    (∀ i, (a.rows.site (a.pack.layout.attach i)).val = i.val) ∧
    (∀ z : (N).Edge, (a.rows.edge z).val =
      (finProdFinEquiv (order.symm z.1,Fintype.equivFin (Direction axes) z.2)).val) := by
  intro a
  have ids := rowNumbers (Pack.mk N table) (gridShape_zero S d) (groupedGridRows G axes d order position copies)
  refine ⟨fun i => (ids.1 (order i)).trans ?_,ids.2⟩
  exact congrArg Fin.val (order.symm_apply_apply i)

set_option maxHeartbeats 1200000 in
/-- A single two-gate initializer supplies every physical row on all private tables of
the grouped seed. Its expanded budget is the measured box, cable, and external cost on
each original tile, with the supplied retained descriptor and payload fields. -/
theorem exists_seed_frame (σ : Type) [Fintype σ] (fit : GridHosts.tileCount axes d ≤ 2^w)
    (small : copies * seedChannelWidth n r axes d < 2^w) :
    ∃ base : Frame σ (O 0), base.size ≤ 2 ∧
    ∀ (table : (N).Tables K) (x : σ → Bool) (budget : ℕ → ℕ) (prior payload : (N).Site → ℕ),
      (∀ v, boxCost true (prior v) (payload v) +
        2*Fintype.card (Direction axes)*recordCost true (copies*seedChannelWidth n r axes d) +
        recordCost true (copies*tileWidth) ≤ budget 0) →
      Good budget 0 (seedState S G d order position copies table (base.eval x)) := by
  let zero : (N).Tables K := fun _ _ _ => 0
  let p := Pack.mk N zero
  let row := returnedRows (p := p) (gridShape_zero S d) (groupedGridRows G axes d order position copies)
  let route := seedRoutes S G d order position copies zero
  have fit' : (B 0).sites ≤ 2^w := by rw [gridShape_zero]; exact fit
  obtain ⟨base,cost,ready⟩ := RouteRows.ready_constant_frames (factorEnum D) p route row (fun _ => (1 : Fin axes → Deck (d+2))) σ fit' (fun _ => small)
  refine ⟨base,cost,?_⟩
  intro table x budget prior payload within
  constructor
  · obtain ⟨names,origins,present,active,hole,move⟩ := ready x
    exact ⟨names,origins,present,active,hole,move⟩
  · refine ⟨⟨prior,payload⟩,?_⟩
    intro tile
    let orderCube := GridShape.coordinate (d := d+1) (factorEnum D).symm
    let v := orderCube.symm tile
    have same : (fun y : (N).Site => reduceMove (d+1) ((seedRoutes S G d order position copies table).origin y) = tile)
        = (· = v) := by
      funext y
      rw [seed_origin]
      exact propext orderCube.eq_symm_apply.symm
    change @localRecords D _ (portFintype (k := fan S) (P := Fin (GridHosts.tileCount axes d)) (b := 0)) _
      N true prior payload (fun y => reduceMove (d+1) ((seedRoutes S G d order position copies table).origin y) = tile) ≤ budget 0
    rw [same,show portFintype (k := fan S) (P := Fin (GridHosts.tileCount axes d)) (b := 0) =
        Fin.fintype (GridHosts.tileCount axes d) from Subsingleton.elim _ _]
    exact (seed_localRecords G axes d order position copies true prior payload v).trans_le (within v)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedBankPrivateScalarReplay
section


/-! # Local scalar words through the actual normalized private history

Every physical birth has a bound from its expanded tile and its old bin
population. A retained site's equality intervals use its current physical
extent. Both properties follow the original ordinal through the two dense
sorts, including zero-width intervals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Shortening.Adaptive Shortening.SeedIntervals Packing Packing.Inherited
  InheritedProfile InheritedBank Epoch Epoch.Round Diagonal.ExternalSew
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2000000

variable {D m k d d' : ℕ} [NeZero D] {I P K Bin : Type} [Fintype P] [Fintype I] [Fintype Bin] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
    (q : s.Index e) (old : ∀ j, Site.Programs (child j).pack.layout) (data : ∀ j, RecordData (child j).pack.layout)
    {ns ne np : ℕ} (sites : (s.result e q).pack.layout.Site ↪ Fin ns) (edges : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (ports : Fin k × P ↪ Fin np) (seeds : ((I → Deck (d'+1)) × Bin) → ℕ) (number : e.Entry → ℕ)

namespace Stage

/-- The ordinary normalized record-factor certificate bounds every physical birth tile
from the expanded budgets of the actual children selected by the history. -/
theorem birthTileCap_of_children {C T : ℕ} (cert : s.RecordFactor e C) (hT : 0<T)
    (cap : ∀ j, RecordsWithin (child j) (data j) true T) :
    BirthTileCap e s.input s.label s.perm s.orient (0,false) q
      (fun v => productTileName d' ((s.result e q).site v)) (fun u => (data u.1).prior u.2)
      (fun u => (data u.1).payload u.2) (C*k*T) := by
  have bound := cert q true (fun j => (data j).prior) (fun j => (data j).payload) (T-1) (fun j t => by
    apply Nat.le_sub_of_add_le
    rw [Nat.add_comm]
    exact cap j t)
  rw [show 1+(T-1)=T by omega] at bound
  exact fun t => (Nat.le_add_left _ 1).trans (bound t)

/-- An attained normalized crossing preserves the scalar bound given by the
birth budget and the current site's extent, on retained and fresh sites alike. -/
theorem privatePrograms_scalarBound {M B U : ℕ} (hm : 0 < m)
    (cap : BirthTileCap e s.input s.label s.perm s.orient (0,false) q
      (fun v => productTileName d' ((s.result e q).site v)) (fun u => (data u.1).prior u.2)
      (fun u => (data u.1).payload u.2) M)
    (pool : ∀ a, count s.input.layout s.label a ≤ B) (limit : birthScalarLimit e M B ≤ U)
    (base : ∀ j v, let pr := (old j v).program
      pr.ScalarBound (max U (max 1 pr.size))) (v : (s.result e q).pack.layout.Site) :
    let pr := (s.privatePrograms e q old sites edges ports seeds number v).program
    pr.ScalarBound (max U (max 1 pr.size)) := by
  let previous := fun u : s.input.layout.Site => (old u.1 u.2).program
  let oldID := CutCircuit.denseRows (raw child).layout s.slot
  let cuts := fun u => Layer.orderedCuts s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges
  rcases v with v | ⟨a,v⟩
  · let s₀ := previous v
    let inc := incoming (s.result e q).pack.layout (.inl v)
    have hin : s₀.incoming = incoming s.input.layout v := (old v.1 v.2).size.trans (s.input_incoming v.1 v.2).symm
    have cover := Layer.ordered_covers s.input oldID ports v e s.label s.perm seeds s.orient (0,false) q edges
    have retained := s₀.scalarBound_retain (base v.1 v.2) (fun z hz => (cover.oldFit z hz).trans_eq hin.symm) cover.newFit
    change (s₀.retain inc (cuts v)).ScalarBound (max U (max 1 (s₀.size+inc)))
    intro x hx
    have h := retained x hx
    change x.2 ≤ max (max U (max 1 s₀.size)) (max 1 (s₀.size+inc)) at h
    omega
  · have h := roundSites_fresh_scalarBound e s.input s.label s.perm s.orient (0,false) q _ _ _ M cap hm a
      sites edges ports seeds number B pool previous cuts v
    intro pr x hx
    exact (h x hx).trans (limit.trans (le_max_left ..))

end Stage

namespace Program

variable {b : ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

omit [NeZero D] in
/-- Each stage's ordinary expanded tile bound fits the complete epoch's cumulative
factor, even when that stage occurs on a selected inner branch of the history. -/
theorem stageCapacity_le (C : Fin b → ℕ) (T : ℕ) (i : Fin b) :
    C i*k*((1+∑ j, loadMultiplier e*C j*k)^i.val*T) ≤ (1+∑ j, loadMultiplier e*C j*k)^b*T := by
  let f := 1+∑ j, loadMultiplier e*C j*k
  have hf : 0<f := Nat.add_pos_left (by decide : 0<1) _
  have hm : 0<loadMultiplier e := by unfold loadMultiplier; omega
  have step := (Finset.single_le_sum (f := fun j => loadMultiplier e*C j*k) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans (Nat.le_add_left _ 1)
  have h : C i*k ≤ f := (Nat.mul_le_mul_right k (Nat.le_mul_of_pos_left _ hm)).trans step
  have pow := Nat.pow_le_pow_right hf (Nat.succ_le_of_lt i.isLt)
  calc
    C i*k*(f^i.val*T) ≤ f*(f^i.val*T) := Nat.mul_le_mul_right _ h
    _ = f^(i.val+1)*T := by rw [pow_succ',Nat.mul_assoc]
    _ ≤ f^b*T := Nat.mul_le_mul_right _ pow

set_option maxHeartbeats 2400000 in
/-- Scalar bounds on the genuinely executed programs of every selected normalized
branch. The expanded tile budget is derived recursively from the original leaves;
the locality premise bounds the population of each selected bin on those tiles. -/
theorem replayPrivatePrograms_scalarBound (hm : 0 < m) (C : Fin b → ℕ) (cert : ∀ i c, (F.stage i c).RecordFactor e (C i))
    (T : ℕ) (hT : 0<T) (L V U : ℕ)
    (large : (1+∑ j, loadMultiplier e*C j*k)^b*T ≤ L)
    (pool : ∀ i c (q : (F.stage i c).Index e) (prior payload : (F.stage i c).input.layout.Site → ℕ),
      let s := F.stage i c
      BirthTileCap e s.input s.label s.perm s.orient (0,false) q
        (fun v => productTileName (depth (i.val+1)) ((s.result e q).site v)) prior payload L →
      ∀ a, count s.input.layout s.label a ≤ V*L)
    (limit : birthScalarLimit e L (V*L) ≤ U) (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (data : ∀ j, RecordData (view 0 (flat j)).pack.layout) (leafCap : ∀ j, RecordsWithin (view 0 (flat j)) (data j) true T)
    (initial : Site.Programs (parallelLeaves (fun a => (view 0 a).pack) n (leavesEquiv k _ n flat)).layout)
    (base : ∀ v, let s := (initial v).program
      s.ScalarBound (max U (max 1 s.size))) (q : F.FlatHist n hn flat) :
    ∀ v, let pr := (F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat) initial q v).program
         pr.ScalarBound (max U (max 1 pr.size)) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    let i : Fin b := ⟨n,Nat.lt_of_succ_le hn⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let a (j : Fin k) := leavesEquiv k _ n (sub j)
    let c (j : Fin k) := RowTrace.state F.system n (by omega) (a j) (q.1 j)
    let networks := fun j : Fin k => (parallelLeaves (fun a => (view 0 a).pack) n (a j)).layout
    let src (j : Fin k) (v : (networks j).Site) := (initial ⟨j,v⟩).castWidth
      ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq networks j v))
    let subData (j : Fin k) (x : Fin (k^n)) := data (copyIndex k n (j,x))
    let old (j : Fin k) := F.replayPrivatePrograms store rows number n (by omega) (a j) (src j) (q.1 j)
    let fields (j : Fin k) := F.replayBankRecords store n (by omega) (sub j) (subData j) (q.1 j)
    let factor := 1+∑ j, loadMultiplier e*C j*k
    have child (j : Fin k) : RecordsWithin (view n (c j)) (fields j) true (factor^n*T) :=
      F.replayBankRecords_bound store C cert true T hT n (by omega) (sub j) (subData j) (fun x => leafCap _) (q.1 j)
    have hp : 0<factor^n*T := Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide : 0<1) _) _) hT
    let s := F.stage i c
    have cap := s.birthTileCap_of_children e q.2 fields (cert i c) hp child
    have full : BirthTileCap e s.input s.label s.perm s.orient (0,false) q.2
        (fun v => productTileName (depth (i.val+1)) ((s.result e q.2).site v)) (fun u => (fields u.1).prior u.2)
        (fun u => (fields u.1).payload u.2) L :=
      fun t => (cap t).trans ((stageCapacity_le (e := e) C T i).trans large)
    have good (j : Fin k) := ih (by omega) (sub j) (subData j) (fun x => leafCap _) (src j) (fun u => base ⟨j,u⟩) (q.1 j)
    exact F.savePrivatePrograms_forall store rows number (fun pr => pr.ScalarBound (max U (max 1 pr.size))) i c q.2 old
      (s.privatePrograms_scalarBound e q.2 old fields (rows.sites i c q.2) (store.number i c q.2) (rows.ports (i.val+1))
        (rows.seeds i) number hm full (pool i c q.2 _ _ full) limit good)

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedFrozenVirtualMeasured
section


/-! # Population and address bounds from the actual measured normalized stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Packing Packing.Inherited Packing.InheritedHook Packing.InheritedBank Packing.DirectoryCircuit
open CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork Epoch Epoch.Round
open scoped Classical

variable {D m k d d' sites n np C pbits kbits bbits w : ℕ} [NeZero D]
variable {I P K Bin : Type} [Fintype I] [Fintype P] [Fintype Bin] [Field K] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
variable (q : s.Index e) (data : ∀ i, RecordData (child i).pack.layout)
variable {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin s.rowCount) σ bbits w) (col : Columns σ s.rowCount D w)
variable (code : Seed I Bin d' ↪ Fin (2^bbits)) (seed : Seed I Bin d' ≃ Fin n)
variable (oldSite : (raw child).layout.Site ↪ Fin sites) (portID : Fin k × P ↪ Fin np)
variable (dummy : Fin (edgeCapacity e s.rowCount n) → SiteShape e s.input (Seed I Bin d'))
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e s.rowCount n) np C pbits kbits w σ)
variable (literal : Bool → σ) (counts : Frame σ (Seed I Bin d' × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e s.rowCount n) → σ)
local notation3 "sID" => siteRows e s.input oldSite seed.toEmbedding
local notation3 "eID" => outputRows e s.input s.label s.perm s.orient (0,false) q
  (CutCircuit.denseRows (raw child).layout s.slot) seed.toEmbedding
local notation3 "G₀" => (s.result e q).pack.layout

/-- The measured geometry discharges even the bound on empty clipped bands'
original bin ordinals. The neighborhood multiplier is fixed before the input
stage or histogram, and the stage may use a larger shared word budget. -/
theorem frozenMeasuredSourceData (radius : ℝ) (hk : 0 < k) {ν u v : ℝ} (measure : s.Measurements hk radius ν u v)
    (x : σ → Bool) (lit : ∀ b,x (literal b) = b)
    (old : Ready e pop col code seed (raw child) s.bin s.positive oldSite s.slot dummy x)
    (ends : Views.EndpointData G₀ F sID eID portID x) (enabled : ∀ r,x (occupied r) = true ↔ r ∈ Set.range eID)
    (hist : ∀ a i,value (fun j => counts.eval x (a,i,j)) = i.elim (s.matched a) (q a).val)
    {factor T M B : ℕ} (cert : s.RecordFactor e factor) (hT : 0 < T)
    (childCap : ∀ i,RecordsWithin (child i) (data i) true T)
    (recordsFit : loadMultiplier e*factor*k*T ≤ M)
    (binsFit : (measured_population_cap (I := I) (B := Bin) e radius).choose*(factor*k*T) ≤ B)
    (room : HookTape.sourceRoom e (0,false) M B < 2^w) :
    HookTape.SourceData pop code s.perm e seed.toEmbedding (Views.literalFields F literal) counts occupied
      (raw child) s.slot s.bin s.positive (0,false) q oldSite portID sID (fun _ => 0) x
      (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2) M B := by
  have cap := s.bankRecordData_within e q data cert true T hT childCap
  have birth := s.birthTileCap_of_children e q data cert hT childCap
  have pool := (measured_population_cap (I := I) (B := Bin) e radius).choose_spec hk child s measure q _ _ _ birth
  refine HookTape.virtualSourceData pop code s.perm e seed.toEmbedding F literal counts occupied
    (raw child) s.slot s.bin s.positive (0,false) q oldSite portID
    (fun v => productAddress d' ((s.result e q).site v)) x lit _ _ M B old.population old.widths ?_
    ends enabled hist ?_ room
  · intro a
    exact (CutCircuit.dense_count (raw child).layout s.slot s.bin a).symm.le.trans ((pool a).trans binsFit)
  · intro t
    exact (Nat.le_add_left _ 1).trans ((cap t).trans recordsFit)

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedFrozenMeasuredNode
section


/-! # The actual selected geometric stage emits the four chronological tape sections -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Packing Packing.Inherited Packing.InheritedHook Packing.InheritedBank Packing.DirectoryCircuit
open Epoch Epoch.Round CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m k d d' sites n np C pbits kbits bbits C₀ db₀ kb₀ w : ℕ} [NeZero D]
variable {I P K Bin : Type} [Fintype I] [Fintype P] [Fintype Bin] [Field K] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
variable (q : s.Index e) (data : ∀ i, RecordData (child i).pack.layout)
variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (S : FrozenTape.Schema R B)
variable (pop : PublicPopulation.Pins (Fin s.rowCount) σ bbits w) (col : Columns σ s.rowCount D w)
variable (code : Seed I Bin d' ↪ Fin (2^bbits)) (seed : Seed I Bin d' ≃ Fin n)
variable (oldSite : (raw child).layout.Site ↪ Fin sites) (portID : Fin k × P ↪ Fin np)
variable (dummy : Fin (edgeCapacity e s.rowCount n) → SiteShape e s.input (Seed I Bin d'))
variable (oldF : Fields sites s.rowCount np C₀ db₀ kb₀ w σ)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e s.rowCount n) np C pbits kbits w σ)
variable (literal : Bool → σ) (counts : Frame σ (Seed I Bin d' × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin s.rowCount × Band D) × CutCircuit.Result × Fin w))
variable (carried : Frame σ (FrozenTape.Pins R B pbits)) (work extent : Fin sites → Fin w → σ)
variable (ports : Fin np → Bool) (occupied : Fin (edgeCapacity e s.rowCount n) → σ)
variable (states : (raw child).layout.Site → Site) (name : Seed I Bin d' → ℕ) (position : e.Entry → ℕ)
local notation3 "sID" => siteRows e s.input oldSite seed.toEmbedding
local notation3 "eID" => outputRows e s.input s.label s.perm s.orient (0,false) q
  (CutCircuit.denseRows (raw child).layout s.slot) seed.toEmbedding
local notation3 "L" => (s.result e q).pack.layout
local notation3 "key" => (sID).trans (F.sites.trans Fin.valEmbedding)
local notation3 "slices" => (fun v => Layer.orderedCuts s.input (CutCircuit.denseRows (raw child).layout s.slot)
  portID v e s.label s.perm name s.orient (0,false) q eID)

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full immutable tape image is obtained from the selected ready table, the
old and saved endpoint pins, and the independently verified child records.
The geometric measurement bounds each population and the row-count pass bounds
every physical tile, including unused ordinal slots. -/
theorem frozen_node (hm : 0 < m) (radius : ℝ) (hk : 0 < k) {ν u v : ℝ} (measure : s.Measurements hk radius ν u v)
    (x : σ → Bool) (lit : ∀ b,x (literal b) = b)
    (ready : Ready e pop col code seed (raw child) s.bin s.positive oldSite s.slot dummy x)
    (cuts : ComputesCuts (m := m) pop code s.perm cut)
    (oldEnds : Views.EndpointData (raw child).layout oldF oldSite s.slot portID x)
    (ends : Views.EndpointData L F sID eID portID x) (enabled : ∀ r,x (occupied r) = true ↔ r ∈ Set.range eID)
    (hist : ∀ a i,value (fun j => counts.eval x (a,i,j)) = i.elim (s.matched a) (q a).val)
    (previous : S.Section (carried.eval x) key (FrozenTape.carriedRows e s.input states))
    (hw : ∀ v,value (x ∘ work (oldSite v)) = (states v).work)
    (he : ∀ v,value (x ∘ extent (oldSite v)) = (states v).size)
    (hin : ∀ v,(states v).incoming = incoming (raw child).layout v)
    (paid : ∀ v,(states v).work ≤ (data v.1).payload v.2) (hp : ∀ r,ports r = true ↔ r ∈ Set.range portID)
    {factor T M U : ℕ} (cert : s.RecordFactor e factor) (hT : 0 < T)
    (childCap : ∀ i,RecordsWithin (child i) (data i) true T)
    (recordsFit : loadMultiplier e*factor*k*T ≤ M)
    (binsFit : (measured_population_cap (I := I) (B := Bin) e radius).choose*(factor*k*T) ≤ U)
    (room : HookTape.sourceRoom e (0,false) M U < 2^w) :
    (FrozenTape.Node.schema e (0,false) (A := Seed I Bin d') S s.rowCount np w).Image
      ((FrozenTape.Node.frame e (0,false) hm seed.toEmbedding carried oldF (Views.literalFields F literal) cut counts
        work extent col.occupied ports occupied).eval x) key
      (roundSites e s.input s.label s.perm s.orient (0,false) q name position sID eID portID states slices) := by
  have source := s.frozenMeasuredSourceData e q data pop col code seed oldSite portID dummy F literal counts occupied
    radius hk measure x lit ready ends enabled hist cert hT childCap recordsFit binsFit room
  have cap := s.bankRecordData_within e q data cert true T hT childCap
  have bound : M < 2^w := by
    have f := (HookTape.sourceRoom_fits e (0,false) M U room).2.1
    omega
  have masks (r : Fin s.rowCount) : x (col.occupied r) = true ↔ r ∈ Set.range (CutCircuit.denseRows (raw child).layout s.slot) := by
    rw [ready.occupied]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨Names.denseSlot (raw child).layout s.slot z,by simp [CutCircuit.denseRows]⟩
    · rintro ⟨z,rfl⟩
      exact ⟨(Names.denseSlot (raw child).layout s.slot).symm z,rfl⟩
  apply FrozenTape.Node.image e (0,false) hm seed.toEmbedding S carried oldF (Views.literalFields F literal) cut counts
    work extent col.occupied ports occupied pop code s.perm cuts (raw child) s.slot s.bin s.positive q oldSite portID
    states (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2) position sID (fun _ => 0)
    x M U source previous oldEnds hw he hin paid _ masks hp name
  intro r
  apply (HookTape.virtual_capacity L sID (fun v => productAddress d' ((s.result e q).site v)) M _ _ _ r).trans_lt bound
  intro t
  exact ((Nat.le_add_left _ 1).trans (cap t)).trans recordsFit

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0089b
section


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenOldFields
section
/-! # The measured old-endpoint fields on occupied and vacant cable rows

The selected pre-stage gives genuine widths at occupied rows. A single
bitwise mask supplies the zero widths on holes required by the incidence
prefix scan. The grouped ports use the fixed attachment and width headers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.OldFields

open Crossing Shortening DirectoryCircuit ParseBatchSort CellAddressCircuit VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

open scoped Classical

variable {D m rows sites np b w : ℕ} {σ : Type*} [Fintype σ]
    (pop : PublicPopulation.Pins (Fin rows) σ b w) (col : Columns σ rows D w)

/-- Source pins followed by the masked old width fields and the two shared literal values. -/
abbrev Pin (σ : Type*) (rows w : ℕ) := σ ⊕ ((Fin rows × Fin w) ⊕ Bool)

def expr : ((Fin rows × Fin w) ⊕ Bool) → StatementCircuit.Expr σ
  | .inl (i,j) => .and (.input (col.occupied i)) (.input (pop.width i j))
  | .inr b => .const b

/-- All live old widths and the two shared literal wires on the same original assignment. -/
noncomputable def frame : Frame σ (Pin σ rows w) :=
  ((Frame.initial id).step (expr pop col)).withInput

/-- Each old cable-width bit uses one conjunction and two wire references. -/
theorem frame_size : (frame pop col).size ≤ (rows*w+2)*3 := by
  have h := Frame.step_size_le (Frame.initial (id : σ → σ)) (expr pop col) 3 (fun z => by
    rcases z with ⟨_,_⟩ | b
    · exact le_rfl
    · exact (by decide : 1 ≤ 3))
  simpa only [frame,Frame.withInput_size,Frame.initial_size,zero_add,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool] using h

/-- The original selected fields keep their wire identities. -/
theorem original (x : σ → Bool) (v : σ) : (frame pop col).eval x (.inl v) = x v := by simp [frame]

/-- Both constant values are shared by the old and the new virtual fields. -/
theorem literal (x : σ → Bool) (b : Bool) : (frame pop col).eval x (.inr (.inr b)) = b := by
  simp [frame,expr,StatementCircuit.Expr.eval]

/-- The width of a vacant row is always zero, and an occupied row reads the selected population field. -/
theorem masked (x : σ → Bool) (r : Fin rows) (j : Fin w) :
    (frame pop col).eval x (.inr (.inl (r,j))) = (x (col.occupied r) && x (pop.width r j)) := by
  simp [frame,expr,StatementCircuit.Expr.eval]

variable (fit : sites ≤ 2^w) (host width : Fin np → ℕ)

/-- Endpoint pointers are the actual selected parallel positions. The masked
widths and the grouped external headers use the same common pins. -/
noncomputable def fields : Fields sites rows np 1 w 0 w (Pin σ rows w) where
  sites := Fin.castLEEmb fit
  cells := Fin.castLEEmb (by decide)
  owner _ _ := .inr (.inr false)
  ptr
    | .inl (.inl r),j => .inl (col.endpoint r true j)
    | .inl (.inr r),j => .inl (col.endpoint r false j)
    | .inr r,j => .inr (.inr ((host r).testBit (w-1-j.val)))
  edgeWidth r j := .inr (.inl (r,j))
  auxWidth _ _ := .inr (.inr false)
  portWidth r j := .inr (.inr ((width r).testBit (w-1-j.val)))

variable [NeZero D] {K P A : Type} [Field K] [Fintype P] [Fintype A] {bits : P → ℕ} {n : ℕ}
    (e : PaidIdentity K D m) (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
    (positive : p.layout.Edge → Bool) (code : A ↪ Fin (2^b)) (seed : A ≃ Fin n)
    (site : p.layout.Site ↪ Fin sites) (slot : p.layout.Edge ↪ Fin rows) (port : P ↪ Fin np)
    (dummy : Fin (StaticRows.edgeCapacity e rows n) → StaticRows.SiteShape e (densePack p slot) A)

omit [NeZero D] [Fintype P] [Fintype A] in
/-- Every real endpoint, including every original grouped port, and every
unused physical width are represented in the old virtual incidence frame. -/
theorem represented (x : σ → Bool) (ready : Ready e pop col code seed p bin positive site slot dummy x)
    (attach : ∀ a,host (port a) = (site (p.layout.attach a)).val) (sizes : ∀ a,width (port a) = bits a)
    (fits : ∀ i,width i < 2^w) (holes : ∀ i,i ∉ Set.range port → width i = 0) :
    Views.EndpointData p.layout (fields col fit host width) site slot port ((frame pop col).eval x) := by
  constructor
  · intro z
    simpa only [fields,Function.comp_def,original,Fin.castLEEmb_apply,Fin.val_castLE] using (ready.endpoints z).1
  · intro z
    simpa only [fields,Function.comp_def,original,Fin.castLEEmb_apply,Fin.val_castLE] using (ready.endpoints z).2
  · intro a
    simp only [fields,Function.comp_def,literal,ParseRecords.bigValue_testBit,Fin.castLEEmb_apply,Fin.val_castLE]
    rw [attach,Nat.mod_eq_of_lt ((site (p.layout.attach a)).isLt.trans_le fit)]
  · intro z
    have live := (ready.occupied (slot z)).2 ⟨z,rfl⟩
    simpa only [fields,Function.comp_def,masked,live,Bool.true_and] using ready.widths z
  · intro a
    simp only [fields,Function.comp_def,literal,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (fits _),sizes]
  · intro i hi
    have gone : x (col.occupied i) = false := Bool.eq_false_iff.mpr fun on => hi ((ready.occupied i).1 on)
    simp only [fields,Function.comp_def,masked,gone,Bool.false_and]
    exact OAI.Computability.BorderVNP.Packing.CellAddressCircuit.zero_value w
  · intro i hi
    simp only [fields,Function.comp_def,literal,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (fits _),holes i hi]

end Packing.Inherited.FrozenTape.OldFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenMeasuredFixed
section
/-! # Running the same selected shortening-node frame at its fixed public row capacity -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Packing Packing.Inherited Packing.InheritedHook Packing.InheritedBank Packing.DirectoryCircuit
open Epoch Epoch.Round CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m k d d' sites n np C pbits kbits bbits C₀ db₀ kb₀ w : ℕ} [NeZero D]
variable {I P K Bin : Type} [Fintype I] [Fintype P] [Fintype Bin] [Field K] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
variable (q : s.Index e) (data : ∀ i, RecordData (child i).pack.layout)
variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (S : FrozenTape.Schema R B)
abbrev NamedSeed (I Bin : Type) (d' : ℕ) := (I → Deck (d'+1)) × Bin
variable {rows : ℕ} (cap : s.rowCount = rows)
local notation3 "orig" => s.slot.trans (finCongr cap).toEmbedding
variable (pop : PublicPopulation.Pins (Fin rows) σ bbits w) (col : Columns σ rows D w)
variable (code : NamedSeed I Bin d' ↪ Fin (2^bbits)) (seed : NamedSeed I Bin d' ≃ Fin n)
variable (oldSite : (raw child).layout.Site ↪ Fin sites) (portID : Fin k × P ↪ Fin np)
variable (dummy : Fin (edgeCapacity e rows n) → SiteShape e (densePack (raw child) (s.slot.trans (finCongr cap).toEmbedding)) (NamedSeed I Bin d'))
variable (oldF : Fields sites rows np C₀ db₀ kb₀ w σ)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e rows n) np C pbits kbits w σ)
variable (literal : Bool → σ) (counts : Frame σ (NamedSeed I Bin d' × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin rows × Band D) × CutCircuit.Result × Fin w))
variable (carried : Frame σ (FrozenTape.Pins R B pbits)) (work extent : Fin sites → Fin w → σ)
variable (ports : Fin np → Bool) (occupied : Fin (edgeCapacity e rows n) → σ)
variable (states : (raw child).layout.Site → Site) (name : NamedSeed I Bin d' → ℕ) (position : e.Entry → ℕ)
local notation3 "sID" => siteRows e s.input oldSite seed.toEmbedding
local notation3 (prettyPrint := false) "eID" => (outputRows e s.input s.label s.perm s.orient (0,false) q
  (CutCircuit.denseRows (raw child).layout s.slot) seed.toEmbedding).trans
    (finCongr (congrArg (fun t => edgeCapacity e t n) cap)).toEmbedding
local notation3 "L" => (s.result e q).pack.layout
local notation3 "key" => (sID).trans (F.sites.trans Fin.valEmbedding)
local notation3 (prettyPrint := false) "slices" => (fun v => Layer.orderedCuts s.input (CutCircuit.denseRows (raw child).layout s.slot)
  portID v e s.label s.perm name s.orient (0,false) q eID)

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full immutable tape image is obtained from the selected ready table, the
old and saved endpoint pins, and the independently verified child records.
The geometric measurement bounds each population and the row-count pass bounds
every physical tile, including unused ordinal slots. -/
theorem frozen_node_fixed (hm : 0 < m) (radius : ℝ) (hk : 0 < k) {ν u v : ℝ} (measure : s.Measurements hk radius ν u v)
    (x : σ → Bool) (lit : ∀ b,x (literal b) = b)
    (ready : Ready e pop col code seed (raw child) s.bin s.positive oldSite orig dummy x)
    (cuts : ComputesCuts (m := m) pop code s.perm cut)
    (oldEnds : Views.EndpointData (raw child).layout oldF oldSite orig portID x)
    (ends : Views.EndpointData L F sID eID portID x) (enabled : ∀ r,x (occupied r) = true ↔ r ∈ Set.range eID)
    (hist : ∀ a i,value (fun j => counts.eval x (a,i,j)) = i.elim (s.matched a) (q a).val)
    (previous : S.Section (carried.eval x) key (FrozenTape.carriedRows e s.input states))
    (hw : ∀ v,value (x ∘ work (oldSite v)) = (states v).work)
    (he : ∀ v,value (x ∘ extent (oldSite v)) = (states v).size)
    (hin : ∀ v,(states v).incoming = incoming (raw child).layout v)
    (paid : ∀ v,(states v).work ≤ (data v.1).payload v.2) (hp : ∀ r,ports r = true ↔ r ∈ Set.range portID)
    {factor T M U : ℕ} (cert : s.RecordFactor e factor) (hT : 0 < T)
    (childCap : ∀ i,RecordsWithin (child i) (data i) true T)
    (recordsFit : loadMultiplier e*factor*k*T ≤ M)
    (binsFit : (measured_population_cap (I := I) (B := Bin) e radius).choose*(factor*k*T) ≤ U)
    (room : HookTape.sourceRoom e (0,false) M U < 2^w) :
    (FrozenTape.Node.schema e (0,false) (A := NamedSeed I Bin d') S rows np w).Image
      ((FrozenTape.Node.frame e (0,false) hm seed.toEmbedding carried oldF (Views.literalFields F literal) cut counts
        work extent col.occupied ports occupied).eval x) key
      (roundSites e s.input s.label s.perm s.orient (0,false) q name position sID eID portID states slices) := by
  cases cap
  exact s.frozen_node e q data S pop col code seed oldSite portID dummy oldF F literal counts cut carried work
    extent ports occupied states name position hm radius hk measure x lit ready cuts oldEnds ends enabled hist
    previous hw he hin paid hp cert hT childCap recordsFit binsFit room

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedOuterBoxRoster
section
/-! # A fixed public box directory throughout the enriched outer history

The whole epoch's physical serializer realizes the same reserved body list at
each attained profile, including unoccupied row numbers. Recursing over the
actual histogram tuple then realizes the same list on each complete history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1400000
universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)
    (known : ∀ n, Fin (shape n).sites → List (List CellSparse.Factor))

/-- Carry the branch-independent physical site roster through the true outer profile
index and its returned directory, preserving both occupied rows and holes. -/
theorem stepPrivatePrograms_roster {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout)
    (step : ∀ q, BoxRoster.Realizes (((M n hn).term c q).val.rows.site)
      (fun v => ((M n hn).privatePrograms (rows n hn) c old number q v).program.boxes) (known (n+1)))
    (q : (M.epoch n c).Index) :
    BoxRoster.Realizes ((M.epoch n c).term q).val.rows.site
      (fun v => (M.stepPrivatePrograms rows number hn c old q v).program.boxes) (known (n+1)) := by
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  have carry {z y : ProfileSum (Admissible good (n+1))} (he : z=y) (f : family y)
      (h : ∀ j : y.Index, BoxRoster.Realizes (y.term j).val.rows.site (fun v => (f j v).program.boxes) (known (n+1))) :
      ∀ j : z.Index, BoxRoster.Realizes (z.term j).val.rows.site
        (fun v => ((Eq.mpr (congrArg family he) f) j v).program.boxes) (known (n+1)) := by
    subst y
    exact h
  have he : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  exact carry he ((M n hn).privatePrograms (rows n hn) c old number) step q

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- A roster chosen independently of the outer histogram is realized at every actual
stored row, following the incoming child tuple of that very profile. -/
theorem historyPrivatePrograms_roster
    (initial : BoxRoster.Realizes bottom.val.rows.site (fun v => (base v).program.boxes) (known 0))
    (step : ∀ (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
      (old : ∀ j, Site.Programs (c j).val.pack.layout),
      (∀ j, BoxRoster.Realizes (c j).val.rows.site (fun v => (old j v).program.boxes) (known n)) →
      ∀ q, BoxRoster.Realizes (((M n hn).term c q).val.rows.site)
        (fun v => ((M n hn).privatePrograms (rows n hn) c old number q v).program.boxes) (known (n+1)))
    (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index) :
    BoxRoster.Realizes ((packHistory bottom M.epoch n).term q).val.rows.site
      (fun v => (M.historyPrivatePrograms rows number bottom base n hn q v).program.boxes) (known n) := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let c := fun j : Fin (fan S) => (packHistory bottom M.epoch n).term (q.1 j)
    let old := fun j : Fin (fan S) => M.historyPrivatePrograms rows number bottom base n hl.le (q.1 j)
    exact M.stepPrivatePrograms_roster rows number known hl c old (step n hl c old (fun j => ih hl.le (q.1 j))) q.2

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedOriginalBoxResolution
section
/-! # Resolving opaque original boxes at their retained terminal sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited

/-- Resolving the original transmission at each retained site and keeping the public
table elsewhere gives the exact padded site array, including empty slots. -/
theorem originalBoxes_resolved {X : Type} {s n : ℕ} (old : Fin n ↪ X) (siteID : X ↪ Fin s)
    (known full : Fin s → List (List Factor)) (body : X → List (List Factor))
    (fs : Fin n → List Factor) (realizes : BoxRoster.Realizes siteID body full)
    (outside : ∀ i, i ∉ Set.range (old.trans siteID) → known i = full i)
    (singleton : ∀ j, body (old j) = [fs j]) (i : Fin s) :
    (originalBoxes (old.trans siteID) known i).map (Source.factors fs) =
      FinalCell.slots siteID body i := by
  rw [realizes.slots_eq]
  cases hi : Function.partialInv (old.trans siteID) i with
  | none =>
    have absent : i ∉ Set.range (old.trans siteID) := by
      rintro ⟨j,rfl⟩
      rw [Function.partialInv_left (old.trans siteID).injective] at hi
      contradiction
    rw [originalBoxes,hi,Option.elim_none,List.map_map]
    change (known i).map id = full i
    simpa only [List.map_id_fun,id_eq] using outside i absent
  | some j =>
    obtain rfl := ((old.trans siteID).injective.isPartialInv j i).mp hi
    rw [originalBoxes_at,show (old.trans siteID) j = siteID (old j) from rfl,realizes.live,singleton]
    rfl

end CellPacketGeometry.History

namespace Diagonal.ExternalSew

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open CellSparse Packet CellPacketGeometry.History Inherited
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
    {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{0,u} deep good V w)
    (rows : ∀ t ht, (M t ht).F.SiteRows) (number : e.Entry → ℕ) (bottom : Admissible good 0)
    (base : Site.Programs bottom.val.pack.layout) (q : (packHistory bottom M.epoch T).Index)
    (dir : Directory.Layout) (count : dir.entries = (fan S)^T*dir.sites)
    (order : Fin dir.sites ≃ bottom.val.pack.layout.Site)

local notation3 "leaf(" j ")" => descriptionOrder bottom.val.pack ((fan S)^T) dir.sites dir.entries count order j
local notation "old" => originalDescriptionRows M bottom q dir count order
local notation3 "siteID" => ((packHistory bottom M.epoch T).term q).val.rows.site
local notation "program" => M.terminalPrivatePrograms rows number bottom base q

/-- A terminal site's original transmission row contains exactly the one-copy
factor tables of the corresponding bottom program. -/
theorem originalDescription_boxes (j : Fin dir.entries) :
    ((program) ((old) j)).program.boxes = (base (leaf(j)).2).program.boxes := by
  rw [Site.Lineage.boxes_eq_birth,Site.Lineage.boxes_eq_birth]
  exact congrArg Site.boxes (M.terminalPrivatePrograms_birth rows number bottom base q (leaf(j)).1 (leaf(j)).2)

/-- In a selected outer history the opaque entries resolve to their original bottom
boxes. The remaining physical rows contain the public factor tables of that history. -/
theorem originalDescription_resolved
    (known full : Fin (shape T).sites → List (List Factor)) (fs : Fin dir.entries → List Factor)
    (realizes : BoxRoster.Realizes (siteID) (fun v => ((program) v).program.boxes) full)
    (outside : ∀ i, i ∉ Set.range ((old).trans (siteID)) → known i = full i)
    (single : ∀ j, (base (leaf(j)).2).program.boxes = [fs j]) (i : Fin (shape T).sites) :
    (originalBoxes ((old).trans (siteID)) known i).map (Source.factors fs) =
      FinalCell.slots (siteID) (fun v => ((program) v).program.boxes) i :=
  originalBoxes_resolved (old) (siteID) known full _ fs realizes outside
    (fun j => (originalDescription_boxes M rows number bottom base q dir count order j).trans (single j)) i

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPublicSubdivisionEpoch
section
/-! # Public record cap at the actual inputs of an enriched epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Subdivision PhysicalEpochs Diagonal.ExternalSew PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem subdivision_within {D d a m n np : ℕ} {P I K : Type} [fin : Fintype P] (outFin : Fintype P) [Fintype I] [Field K]
    {bits : P → ℕ} {L δ : ℝ} {hδ : 0 < δ} {leaf : PlacedPack D P bits K I d} (s : InitialSites leaf L hδ)
    {input : Pack D P bits K} (route : SiteRoutes input I a L)
    (hd : d = a) (hp : s.pack = input) (hr : HEq s.routes route)
    (old : @Site.Programs D P fin bits input.layout) (oldID : s.pack.layout.Edge ↪ Fin m)
    (newID : (s.pack.layout.subdivide (s.routes.routes δ)).Edge ↪ Fin n) (portID : P ↪ Fin np)
    (ex : Bool) (B : ℕ) (hc : @SiteCap D K P I fin _ bits a L input route (@publicProgramData D P fin bits _ old) ex B) :
    let prior := @samePrivatePrograms D P fin bits _ _ (congrArg Pack.layout hp.symm) old
    let next := @subdividePrivatePrograms D m n np P outFin bits s.pack.layout (s.routes.routes δ) oldID newID portID
      (changePrivateInstance s.pack.layout (fin := fin) (fin' := outFin) prior)
    let actual := @samePrivatePrograms D P outFin bits _ _ (congrArg (fun q => q.pack.layout) s.realizes.symm) next
    @RecordsWithin D d P I outFin _ bits K leaf (@publicProgramData D P outFin bits _ actual) ex
      (1040*(1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*B) := by
  obtain rfl : outFin = fin := Subsingleton.elim _ _
  subst a
  subst input
  obtain rfl := eq_of_heq hr
  rcases s with ⟨input,r,rfl⟩
  let init : InitialSites (r.initialPlacedPack hδ) L hδ := ⟨input,r,rfl⟩
  have pos := hc 1
  have shift : 1+(B-1) = B := by omega
  have bound := init.installedBankPrograms_within oldID newID portID old (publicProgramData old)
    (fun _ => le_rfl) ex (fun _ _ => le_rfl) (B-1) (fun t => Nat.le_sub_of_add_le (by simpa only [Nat.add_comm] using hc t))
  rw [shift,←Nat.mul_assoc] at bound
  exact bound

universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T}
    {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

set_option maxHeartbeats 1400000 in
/-- Record cap in either mode of the native subdivision on this child, using its own physical cable
numbering, its routed insertion sites, and the saved layout of the epoch's actual leaf. -/
theorem installedPrivatePrograms_bank_within (ex : Bool) (B : ℕ)
    (cap : ∀ i, SiteCap (c i).val.route (publicProgramData (old i)) ex B) (i : Fin (fan S)) :
    RecordsWithin (E.view 0 ((E.run c).flat i)) (publicProgramData (E.installedPrivatePrograms rows c old i)) ex
      (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B) := by
  let run := E.run c
  let s := run.initialSites i
  let raw := RowTrace.sameRows (congrArg Pack.layout (run.originalPack i).symm) (c i).val.rows
  let new := raw.siteRoutes s.routes S.radius
  have hd := (S.start_level (offset S start t)).trans (levels S deep ht).2.2
  have hr := (run.originalRoutes i).trans (reindexRoutes_heq (levels S deep ht).2.2.symm (c i).val.route)
  exact subdivision_within (P := Port (fan S) P t) (fin := portFintype (P := P) (k := fan S) (b := t))
    (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0)) s (c i).val.route hd (run.originalPack i) hr (old i)
    raw.edge new.edge (rows.ports 0) ex B (cap i)

/-- Public tile cap of the native subdivision on this child, using its own physical cable
numbering, its routed insertion sites, and the saved layout of the epoch's actual leaf. -/
theorem installedPrivatePrograms_public_within (B : ℕ)
    (cap : ∀ i, SiteCap (c i).val.route (publicProgramData (old i)) false B) (i : Fin (fan S)) :
    RecordsWithin (E.view 0 ((E.run c).flat i)) (publicProgramData (E.installedPrivatePrograms rows c old i)) false
      (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B) :=
  E.installedPrivatePrograms_bank_within rows c old false B cap i

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPrivateSubdivisionScalars
section
/-! # Scalar words in the installed subdivision programs

The new endpoint fields address intervals in the extended site bank.
A relay stores the two intrinsic hop addresses and their common width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing CellSparse
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m)
    (newID : (N.subdivide routes).Edge ↪ Fin n) (portID : P ↪ Fin np)
local notation "G" => N.subdivide routes

private theorem relay_scalarBound (j : (e : N.Edge) × Fin (routes.interior e)) :
    (relaySite N routes newID portID j).ScalarBound (max 1 (relaySite N routes newID portID j).size) := by
  intro a ha
  obtain ⟨r,hr,ha⟩ := List.mem_flatMap.mp ha
  have eqn : r = relayRecord N routes newID portID j := by simpa [relaySite,Site.rows] using hr
  subst r
  let left := wireStart G newID portID (.inr j) (leftHop N routes j)
  let right := wireStart G newID portID (.inr j) (rightHop N routes j)
  let inc := incoming G (.inr j)
  have hl : left + N.width j.1 ≤ inc := wireEnd_le G newID portID (.inr j) (leftHop N routes j)
  have hr : right + N.width j.1 ≤ inc := wireEnd_le G newID portID (.inr j) (rightHop N routes j)
  change a ∈ [(Kind.plain,1),(.plain,1),(.plain,N.width j.1),(.bitAddress,left),
    (.plain,0),(.plain,1),(.bitAddress,right),(.plain,0),(.plain,1)] at ha
  change a.2 ≤ max 1 (0+inc)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

/-- Retention bounds each new scalar by the extended size. At a relay the width and both
hop bases fit in its current incidence bank, also for zero-width words. -/
theorem subdividePrivatePrograms_scalarBound (old : Site.Programs N) (U : ℕ)
    (bound : ∀ v, (old v).program.ScalarBound (max U (max 1 (old v).program.size))) (z : (G).Site) :
    let s := (subdividePrivatePrograms N routes oldID newID portID old z).program
    s.ScalarBound (max U (max 1 s.size)) := by
  dsimp only
  cases z with
  | inl v =>
    let s := (old v).program
    let inc := incoming G (.inl v)
    let fits := covers N routes v oldID newID portID
    have h := s.scalarBound_retain (n := inc) (bound v)
      (fun p hp => (fits.oldFit p hp).trans (old v).size.symm.le) fits.newFit
    intro a ha
    have val := h a ha
    change a.2 ≤ max (max U (max 1 s.size)) (max 1 (s.size+inc)) at val
    change a.2 ≤ max U (max 1 (s.size+inc))
    omega
  | inr j =>
    intro a ha
    exact (relay_scalarBound N routes newID portID j a ha).trans (le_max_right ..)

end Packing.Inherited.Subdivision

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Cover Crossing BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Subdivision Diagonal.ExternalSew PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem same_scalarBound {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N M : Network D P bits}
    (eqn : N = M) (old : Site.Programs N) (U : ℕ)
    (bound : ∀ v, (old v).program.ScalarBound (max U (max 1 (old v).program.size))) (v : M.Site) :
    let s := (samePrivatePrograms eqn old v).program
    s.ScalarBound (max U (max 1 s.size)) := by
  subst M
  exact bound v

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T}
    {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

set_option maxHeartbeats 1600000 in
/-- The scalar invariant follows the actual child rows, subdivision and saved network of
this enriched epoch, with the full current site extent at each installed leaf program. -/
theorem installedPrivatePrograms_scalarBound (U : ℕ)
    (bound : ∀ i v, (old i v).program.ScalarBound (max U (max 1 (old i v).program.size)))
    (i : Fin (fan S)) (v : (E.view 0 ((E.run c).flat i)).pack.layout.Site) :
    let s := (E.installedPrivatePrograms rows c old i v).program
    s.ScalarBound (max U (max 1 s.size)) := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  let changed := changePrivateInstance (fin' := portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0))
    a.pack.layout prior
  have cap (u) : (changed u).program.ScalarBound (max U (max 1 (changed u).program.size)) :=
    same_scalarBound orig (old i) U (bound i) u
  let installed := subdividePrivatePrograms a.pack.layout (a.routes.routes S.radius)
    raw.edge new.edge (rows.ports 0) changed
  exact same_scalarBound saved installed U
    (subdividePrivatePrograms_scalarBound a.pack.layout (a.routes.routes S.radius)
      raw.edge new.edge (rows.ports 0) changed U cap) v

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalNativeSparseValues
section


/-! # The actual signed sparse cell driver reads the original geometric end assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited
open RoutingISA RoutingISA.SparseExterior RoutingISA.CompactMachine Cube.Physical CellSparse
open scoped Classical

variable {D R r literalWidth link V g m n entries desc w : ℕ}
variable (arena : SignedTaskArena.Layout) (N : Network D (FreeBlock R V) (fun _ => g))
variable (cell : N.Site → Fin arena.fragments.cells) (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
variable (head base : ℕ) (old : Memory w) (mem : ℕ → ℕ)
local notation "f" => FragmentRows.Layout.fromFrame head mem
variable (fits : (FragmentRows.Layout.fromFrame head mem).Fits w mem)
variable (cells : arena.fragments.cells=(FragmentRows.Layout.fromFrame head mem).cells)
variable (rows : CableRows N cell edgeID portID (FragmentRows.Layout.fromFrame head mem).host mem)
variable (hg : 0<g) (room : r*(2*literalWidth+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ)
variable (place : LivePlacement N cell edgeID portID lp)
local notation "supplied" => (fun c : ℕ => mem (FragmentRows.Layout.supplied f+c))
variable (counts : ∀ c, mem ((FragmentRows.Layout.fromFrame head mem).supplied+c.val)=suppliedSize N cell c)
variable (privateAfter : ∀ j : Fin entries, mem ((FragmentRows.Layout.fromFrame head mem).supplied+(pp j.val).1) ≤ (pp j.val).2)
variable (input : FreePort R r literalWidth → Bool) (ends : Bool → LiveBit N cell → Bool)
local notation "bank" => fillFree hg room input (fun _ => false)
local notation "data" => endData N cell edgeID portID bank ends
local notation "dir" => freeDirectory R r literalWidth link V g entries desc
local notation "published" => readings (Directory.ISA.publish old head base (Packing.Directory.Layout.directory dir pp lp))

include rows place counts privateAfter in
/-- The return of the physical serializer for a true global cell restores its precise
typed supply and report tail. This uses the compact seven-word directory that the
original-site and live data passes published, even when a supplied lane is unused. -/
theorem emitted_owned_values (c : Fin arena.fragments.cells) (dense : ℕ) (tail : List Bool)
    (original : readings old (head+8)=base) (apart : head+9 < base)
    (rowRoom : ((dir).directory pp lp).length < 2^w)
    (words : ∀ i : Fin ((dir).directory pp lp).length, ∀ x ∈ ((dir).directory pp lp)[i.val].words, x<2^w)
    (ptr : mem (head+8)=published (head+8)) (num : mem (head+9)=published (head+9))
    (kept : ∀ addr, base ≤ addr → addr < base+7*((dir).directory pp lp).length → mem addr=published addr)
    (order : Ordered (supplied c.val) 0 (spans ((f).stream mem) data c.val)) :
    (emittedOwned arena f mem fits cells c data dense (supplied c.val) tail).field.values =
      List.ofFn (Placement.endSupply N cell c edgeID portID bank ends) ++ tail := by
  have actual := FragmentRows.stream_from_published old head base dir pp lp mem original apart rowRoom words ptr num kept
  change expand (supplied c.val) tail 0 (spans ((f).stream mem) data c.val) = _
  rw [actual] at order ⊢
  exact expand_endSupply (desc:=desc) N cell edgeID portID rows hg room pp lp supplied place counts privateAfter input ends c tail order

include rows place counts privateAfter in
/-- The private machine on the true physically compressed burst has the signed
sum of the original cell's sparse terms on its complete end vector and report tail. -/
theorem emitted_owned_value (c : Fin arena.fragments.cells) (dense : ℕ) (tail : List Bool)
    (directory : CellSparse.Directory) (privateWires length : ℕ) (hw : 0 < w)
    (original : readings old (head+8)=base) (apart : head+9 < base)
    (rowRoom : ((dir).directory pp lp).length < 2^w)
    (words : ∀ i : Fin ((dir).directory pp lp).length, ∀ x ∈ ((dir).directory pp lp)[i.val].words, x<2^w)
    (ptr : mem (head+8)=published (head+8)) (num : mem (head+9)=published (head+9))
    (kept : ∀ addr, base ≤ addr → addr < base+7*((dir).directory pp lp).length → mem addr=published addr)
    (order : Ordered (supplied c.val) 0 (spans ((f).stream mem) data c.val)) (profile : directory.ProfileWidths) :
    let field := (emittedOwned arena f mem fits cells c data dense (supplied c.val) tail).field
    SparseExterior.clock w directory privateWires field ≤ length^25 →
      (∑ o ∈ choices SparseExterior.driver length (CompactFrame.pack w (Packet.input directory privateWires field.bytes)), o.2.value) =
        (⟨directory,privateWires,List.ofFn (Placement.endSupply N cell c edgeID portID bank ends) ++ tail⟩ : CellInput).weight := by
  intro field paid
  have trueData := emitted_owned_values (desc := desc) arena N cell edgeID portID head base old mem fits cells rows
    hg room pp lp place counts privateAfter input ends c dense tail original apart rowRoom words ptr num kept order
  have value := SparseExterior.cell_value directory privateWires field hw profile paid
  change field.values = _ at trueData
  rw [trueData] at value
  exact value

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end
