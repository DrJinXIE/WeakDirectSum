module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Fused.B0357
public import OAI.Compact.P015
public import OAI.Grouped.G009
public import OAI.Grouped.G027
public import OAI.Grouped.G037
public import OAI.Grouped.G035
public import OAI.Grouped.G032
public import OAI.Grouped.G026
public import OAI.Compact.P031
public import OAI.Grouped.G033
public import OAI.Grouped.G008
public import OAI.Grouped.G034
public import OAI.Grouped.G001
public import OAI.Fused.B0364
public import OAI.Compact.P006
public import OAI.Grouped.G023
public import OAI.Fused.B0312
public import OAI.Fused.B0321x0
public import OAI.Grouped.G028
public import OAI.Grouped.G018
public import OAI.Fused.B0376x0
public import OAI.Grouped.G036
public import OAI.Grouped.G029
public import OAI.Grouped.G014
public import OAI.Compact.P002
public import OAI.Fused.B0324
public import OAI.Grouped.G012

@[expose] public section

-- CLEAN MODULE OAI.Compact.P101
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedDirectoryIncoming
section


/-! # Incoming data bits at each actual packed cell

A populated row of the seven-word directory uses a subinterval of a private description or
a live site word. Its source processor and offset can be recovered from that word and lane.
Consequently the incident widths can be charged once to retained private boxes and attached
external intervals. The reserved gap in the native address space carries no incoming bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open Crossing Shortening Finset
open scoped Classical


theorem embedded_sum_le {I J : Type*} [Fintype I] [Fintype J] (e : I ↪ J) (f : J → ℕ) :
    ∑ i, f (e i) ≤ ∑ j, f j := by
  rw [← Finset.sum_map univ e f]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem sum_lanes {I : Type*} [Fintype I] (width : I → ℕ) (test : I → Prop) [DecidablePred test] :
    (∑ b : (i : I) × Fin (width i), if test b.1 then 1 else 0) = testedWidth width test := by
  rw [Fintype.sum_sigma, testedWidth]
  apply sum_congr rfl
  intro i _
  by_cases hi : test i <;> simp [hi]

/-- Even when a destination description or live word straddles several processors, each
of its lanes can be counted at most once by the compact delivery directory. -/
theorem Layout.populated_incoming (d : Layout) (pp lp : ℕ → ℕ × ℕ) (bounds : d.DestinationBounds)
    (c : ℕ) :
    testedWidth (fun i : Fin (d.directory pp lp).length => (d.directory pp lp)[i.val].width)
        (fun i => (d.directory pp lp)[i.val].cell = c) ≤
      (∑ j : Fin d.entries, if (pp j.val).1 = c then d.description else 0) +
      ∑ a : Fin d.teams × Fin d.sites, if (lp (a.1.val*d.sites+a.2.val)).1 = c then d.block else 0 := by
  let toSlot : d.PopulatedBit pp lp ↪ d.DestinationSlot :=
    ⟨d.destinationKey pp lp bounds ∘ d.rawBit pp lp,
      (d.destinationKey_injective pp lp bounds).comp (rawBit_injective d pp lp)⟩
  have owner (b : d.PopulatedBit pp lp) :
      (d.directory pp lp)[b.1.val].cell = (d.keyPlacement pp lp (toSlot b).1).1 :=
    (congrArg Row.cell (d.populatedRow pp lp b.1)).trans
      (d.destinationKey_placement pp lp bounds (d.rawBit pp lp b)).1
  rw [←sum_lanes]
  simp_rw [owner]
  have bound := embedded_sum_le toSlot (fun b => if (d.keyPlacement pp lp b.1).1 = c then 1 else 0)
  rw [sum_lanes d.keyWidth (fun k => (d.keyPlacement pp lp k).1 = c),testedWidth,
    Fintype.sum_sum_type] at bound
  refine bound.trans_eq (congrArg₂ (· + ·) ?_ ?_)
  · apply sum_congr rfl
    intro j _
    by_cases h : (pp j.val).1 = c <;> simp [Layout.keyPlacement,Layout.keyWidth,h]
  · apply sum_congr rfl
    intro a _
    by_cases h : (lp (a.1.val*d.sites+a.2.val)).1 = c <;> simp [Layout.keyPlacement,Layout.keyWidth,h]

/-- The native destination widths fit the receiving cell's retained payloads and physical
free port widths. Both injections are used, since distinct descriptions and distinct live
words may have the same cell owner. -/
theorem Layout.incoming_le_records {D C : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (d : Layout) (N : Network D P bits) (cell : N.Site → Fin C) (pp lp : ℕ → ℕ × ℕ)
    (bounds : d.DestinationBounds) (old : Fin d.entries ↪ N.Site)
    (live : (Fin d.teams × Fin d.sites) ↪ P) (prior payload : N.Site → ℕ)
    (desc : ∀ j, d.description ≤ payload (old j)) (block : ∀ a, bits (live a) = d.block)
    (privateCell : ∀ j : Fin d.entries, (pp j.val).1 = (cell (old j)).val)
    (liveCell : ∀ a : Fin d.teams × Fin d.sites,
      (lp (a.1.val*d.sites+a.2.val)).1 = (cell (N.attach (live a))).val)
    (c : Fin C) :
    testedWidth (fun i : Fin (d.directory pp lp).length => (d.directory pp lp)[i.val].width)
      (fun i => (d.directory pp lp)[i.val].cell = c.val) ≤
        localRecords N true prior payload (fun v => cell v = c) := by
  have b := d.populated_incoming pp lp bounds c.val
  simp_rw [privateCell,liveCell,← Fin.ext_iff] at b
  have privateBound := embedded_sum_le old
    (fun v => if cell v = c then boxCost true (prior v) (payload v) else 0)
  have liveBound := embedded_sum_le live
    (fun p => if cell (N.attach p) = c then recordCost true (bits p) else 0)
  have pr : (∑ j : Fin d.entries, if cell (old j) = c then d.description else 0) ≤
      testedWidth (fun v => boxCost true (prior v) (payload v)) (fun v => cell v = c) := by
    refine le_trans (sum_le_sum (s := univ) ?_) (privateBound.trans_eq ?_)
    swap
    · unfold testedWidth
      exact sum_congr rfl fun j _ => by by_cases h : cell j = c <;> simp [h]
    intro j _
    by_cases hj : cell (old j) = c
    · simp only [hj, ite_true, boxCost, recordCost]
      have := desc j
      omega
    · simp [hj]
  have lv : (∑ a : Fin d.teams × Fin d.sites, if cell (N.attach (live a)) = c then d.block else 0) ≤
      testedWidth (fun p => recordCost true (bits p)) (fun p => cell (N.attach p) = c) := by
    refine le_trans (sum_le_sum (s := univ) ?_) (liveBound.trans_eq ?_)
    swap
    · unfold testedWidth
      exact sum_congr rfl fun p _ => by by_cases h : cell (N.attach p) = c <;> simp [h]
    intro a _
    by_cases ha : cell (N.attach (live a)) = c <;> simp [ha,recordCost,block]
  unfold localRecords
  dsimp only
  omega

end Packing.Directory

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedRoutingIncidence
section


/-! # Incidence at the physical cells of the routed batch

Both inputs to the public label selector count individual lanes. Their sparse directory
pointers and widths come from the same packed network and prefix pass. The incidence
bound follows from the local expanded record count of that network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing Shortening CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Finset
open Cube.Physical Cube.Balancing
open scoped Classical


variable {D C : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}

/-- The live cable incidence count used by the balancing scan is bounded by the
expanded weights at the same physical cell. -/
theorem cable_incidence_le_records (N : Network D P bits) (cell : N.Site → Fin C)
    (prior payload : N.Site → ℕ) (c : Fin C) :
    (univ.filter (fun b : LiveBit N cell =>
      c ∈ ({crossSrc N cell b.1, crossDst N cell b.1} : Finset (Fin C)))).card ≤
      localRecords N true prior payload (fun v => cell v = c) := by
  let hit (e : N.Edge) := c ∈ ({cell (N.src e), cell (N.dst e)} : Finset (Fin C))
  rw [card_filter, OAI.Computability.BorderVNP.Packing.Directory.sum_lanes (crossWidth N cell) (fun e => hit e.val),testedWidth]
  let inc (e : N.Edge) :=
    (if cell (N.src e) = c then recordCost true (N.width e) else 0) +
      if cell (N.dst e) = c then recordCost true (N.width e) else 0
  have first : (∑ e : N.CrossingEdge cell, if hit e.val then N.width e.val else 0) ≤
      ∑ e : N.CrossingEdge cell, inc e.val := by
    apply sum_le_sum
    intro e _
    by_cases hs : c = cell (N.src e.val) <;> by_cases hd : c = cell (N.dst e.val) <;>
      simp [hit,inc,hs,hd,eq_comm,recordCost] <;> omega
  have second := OAI.Computability.BorderVNP.Packing.Directory.embedded_sum_le (Function.Embedding.subtype (fun e : N.Edge => cell (N.src e) ≠ cell (N.dst e))) inc
  have ends : (∑ e, inc e) =
      testedWidth (fun e => recordCost true (N.width e)) (fun e => cell (N.src e) = c) +
      testedWidth (fun e => recordCost true (N.width e)) (fun e => cell (N.dst e) = c) := by
    unfold inc testedWidth
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases hs : cell (N.src e) = c <;> by_cases hd : cell (N.dst e) = c <;> simp [hs,hd]
  have f := first.trans (second.trans_eq ends)
  have hb : testedWidth (fun e => recordCost true (N.width e)) (fun e => cell (N.src e) = c) +
      testedWidth (fun e => recordCost true (N.width e)) (fun e => cell (N.dst e) = c) ≤
      localRecords N true prior payload (fun v => cell v = c) := by
    unfold localRecords
    dsimp only
    omega
  refine le_trans ?_ (f.trans hb)
  apply le_of_eq
  apply sum_congr rfl
  intro e _
  by_cases he : hit e.val <;> simp [he,crossWidth]

/-- The positive seven-word delivery rows in the actual private-prefix image give the
per-cell incoming-bit incidence used by the balancing scan, including any pinned field. -/
theorem Image.private_incoming {s m n d k w W : ℕ} {σ : Type*} [Fintype σ]
    (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (F : Fields s m n C d k w σ) {x : σ → Bool}
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (width : ∀ p, bits (live p) = dir.block) (bound : dir.DestinationBounds)
    (head origin gap : ℕ) (before after : ℕ → ℕ)
    (img : Image F (siteID ∘ old) (portID ∘ live ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout head origin m C dir.entries dir.description gap).Image before dir.entries after)
    (room : (privateLayout head origin m C dir.entries dir.description gap).Fits W before)
    (prior payload : N.Site → ℕ) (desc : ∀ j, dir.description ≤ payload (old j)) :
    let pp := Directory.ISA.placement after (bases origin m C dir.entries).privatePairs
    let lp := Directory.ISA.placement after (bases origin m C dir.entries).livePairs
    let rows := dir.directory pp lp
    ∀ (recv : Fin rows.length → Fin C), (∀ i, (recv i).val = rows[i.val].cell) → ∀ c,
      (univ.filter (fun b : Bits (fun i : Fin rows.length => rows[i.val].width) => c = recv b.1)).card ≤
        localRecords N true prior payload (fun v => cell v = c) := by
  intro pp lp rows recv atCell c
  let p := img.networkPlacement N cell aux siteID edgeID portID F net code fit dir old live width
    head origin gap before after run room
  have oldCell (j : Fin dir.entries) : (pp j.val).1 = (cell (old j)).val :=
    congrArg Prod.fst (p.entry (.inl j))
  have liveCell (a : Fin dir.teams × Fin dir.sites) :
      (lp (a.1.val*dir.sites+a.2.val)).1 = (cell (N.attach (live a))).val :=
    congrArg Prod.fst (p.entry (.inr a))
  have h := dir.incoming_le_records N cell pp lp bound old live prior payload desc width oldCell liveCell c
  rw [card_filter, OAI.Computability.BorderVNP.Packing.Directory.sum_lanes (fun i : Fin rows.length => rows[i.val].width) (fun i => c = recv i)]
  convert h using 2
  funext i
  exact propext (Fin.ext_iff.trans ((eq_comm).trans (by rw [atCell])))

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0381x1
section


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeBanksAllocation
section
/-! # Joint physical allocation for the finite-field cube lookup

The immutable cube deck follows the routed input arena. Report controls follow
that deck, then the signed task windows and the three cube lookup arrays.
All reservations use the original public length capacities. Only the owned
vertex prefix is written and read by the team.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open RoutingISA BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open BorderVNP.Cube.Padding.Banks DiagonalTallyAllocation DiagonalTallyPacketEmit


variable {F : Type*} [Fintype F] (a : CubeArena.Layout)
variable (table : TableEntry a.n a.b a.h a.K a.s → F) (B : Bounds) (l : TypedTaskBuilder.Layout) (sw bw : ℕ)

local notation "stop" => CubeConstants.arenaEnd a.stop (CubeDeck.entry table)
local notation "width" => argumentWidth a.n a.b a.h a.K a.s
local notation "bank" => bankWidth a.n a.b a.h a.K a.s

/-- Use the true cube shape and the maximal public vertex count in the report allocation. -/
noncomputable def sizes : Bounds := {B with vertices := a.vertexCap, cubeWidth := width}

/-- The report controls and supplemental row source banks begin after the fixed field deck. -/
noncomputable def before : BeforeTasks := ⟨stop,sizes a B⟩

/-- All writable cell call, task, scratch and burst words follow the public inputs. -/
noncomputable def tasks : TypedTaskBuilder.Layout := l.windows (before a table B).limit sw bw

/-- Lookup rows, bit references and selected scalar words follow all signed task windows. -/
noncomputable def after : AfterTasks := ⟨l.windowsEnd (before a table B).limit sw bw,sizes a B⟩

/-- Frame supplied to the scalar cube lookup. The dynamic count is exactly the
published number of owned triples. -/
noncomputable def frame (count : ℕ) : Frame :=
  ⟨count,a.vertexBase,a.stop+2,(after a table B l sw bw).lookupRefs,(after a table B l sw bw).lookupRows,
    a.stop,a.stop+1,width,Fintype.card (Vertex (a.n+1))⟩

/-- Native counts of the real ordered roles fit the preallocated triple column. -/
theorem team_count (axis : Fin (a.n+1)) (owner : Fin a.header.d → ℕ) (t : ℕ) :
    (CubeVisits.teamList axis a.header.blocks owner t).length ≤ a.vertexCap := by
  let scan := a.scanner 0 t axis.val 0
  let total := scan.d*scan.d
  have c := CubeTriple.prefix_length (l:=scan) axis a.header.blocks owner total le_rfl
  have full : CubeTriple.visited axis a.header.blocks owner t total = CubeVisits.teamList axis a.header.blocks owner t := by
    simp only [CubeTriple.visited,CubeVisits.teamList,total,scan,CubeArena.Layout.scanner,
      List.take_of_length_le (show (List.finRange (a.header.d*a.header.d)).length ≤ a.header.d*a.header.d by simp)]
  have published := (congrArg List.length full).symm.trans c
  have cap := a.scanner_capacity 0 t axis.val 0 (TeamRows.wordOwner owner)
  change a.vertexBase+3*TeamRows.vertexPrefix scan (TeamRows.wordOwner owner) a.n a.header.blocks total ≤ a.vertexBase+3*a.vertexCap at cap
  exact published.le.trans (show TeamRows.vertexPrefix scan (TeamRows.wordOwner owner) a.n a.header.blocks total ≤ a.vertexCap by omega)

private theorem order : a.header.header ≤ a.header.packetBase ∧ a.header.packetBase ≤ a.packetEnd ∧
    a.packetEnd ≤ a.singleBank ∧ a.singleBank ≤ a.vertexBase ∧ a.publicBase ≤ a.stop ∧
    a.stop ≤ stop ∧ stop ≤ (before a table B).limit ∧ (before a table B).limit ≤ (after a table B l sw bw).start := by
  have sep := a.separated
  have pair : a.pairBase ≤ a.cellBank := Nat.le_add_right ..
  refine ⟨?_,Nat.le_add_right ..,?_,sep.2.1,sep.2.2.2.1.trans (pair.trans sep.2.2.2.2.2),?_,?_,?_⟩
  · unfold CubeHeaderInstall.Inputs.packetBase; omega
  · unfold CubeArena.Layout.singleBank; omega
  · unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  · rw [BeforeTasks.footprint]; dsimp only [before]; omega
  · dsimp only [after,TypedTaskBuilder.Layout.windowsEnd]; omega

/-- The deck, triple directory and every true packet-bank interval all precede
the cell call table and scratch arena, for this one fixed allocation. -/
theorem sources (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (placed : A.packetBase = a.header.packetBase) {count : ℕ} (cap : count ≤ a.vertexCap) :
    let C := tasks a table B l sw bw
    C.SourceRange a.stop (stop-a.stop) ∧ C.SourceRange a.vertexBase (3*count) ∧
      ∀ p, C.SourceRange (A.packetAddr p) bank := by
  intro C
  obtain ⟨_,_,packetHi,singleHi,publicHi,deckStart,limit,_⟩ := order a table B l sw bw
  have vertexHi : a.vertexBase+3*count ≤ a.publicBase := Nat.add_le_add_left (Nat.mul_le_mul_left 3 cap) _
  have vertexLo : a.vertexBase ≤ a.publicBase := Nat.le_add_right ..
  have keep (base len : ℕ) (h : base+len ≤ (before a table B).limit) : C.SourceRange base len :=
    ⟨h.trans (by dsimp [C,tasks,TypedTaskBuilder.Layout.windows]; omega),.inl h⟩
  refine ⟨keep _ _ (by omega),keep _ _ (by omega),fun p => keep _ _ ?_⟩
  have row := packet_end_le A p
  rw [placed] at row
  change A.packetAddr p+bank ≤ a.packetEnd at row
  omega

/-- Every bound used by the native field lookup holds on the allocated addresses.
Only the top word needs to fit in the actual machine width. -/
theorem rooms (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (placed : A.packetBase = a.header.packetBase) {w count origin : ℕ} (cap : count ≤ a.vertexCap)
    (frameRoom : origin+112 ≤ a.header.header) (space : (after a table B l sw bw).packed ≤ 2^w) :
    let f := frame a table B l sw bw count
    let dst := (after a table B l sw bw).ids
    origin+112 ≤ a.stop ∧ stop ≤ f.descriptors ∧ f.triples+3*f.count ≤ f.descriptors ∧
      (∀ p, A.packetAddr p+bank ≤ f.descriptors) ∧
      f.descriptors+2*f.count ≤ f.refs ∧ f.refs+f.count*width ≤ dst ∧ dst+f.count < 2^w := by
  intro f dst
  obtain ⟨head,packetLo,packetHi,singleHi,publicHi,deckStart,limit,afterStart⟩ := order a table B l sw bw
  have vertexHi : a.vertexBase+3*count ≤ a.publicBase := Nat.add_le_add_left (Nat.mul_le_mul_left 3 cap) _
  have vertexLo : a.vertexBase ≤ a.publicBase := Nat.le_add_right ..
  have start : stop ≤ f.descriptors := limit.trans afterStart
  have ref : f.refs = f.descriptors+2*a.vertexCap := rfl
  have pos : dst = f.refs+a.vertexCap*width := rfl
  have words : dst+a.vertexCap+1 ≤ 2^w := space
  change origin+112 ≤ a.stop ∧ stop ≤ f.descriptors ∧ a.vertexBase+3*count ≤ f.descriptors ∧
      (∀ p, A.packetAddr p+bank ≤ f.descriptors) ∧
      f.descriptors+2*count ≤ f.refs ∧ f.refs+count*width ≤ dst ∧ dst+count < 2^w
  refine ⟨by omega,start,by omega,fun p => ?_,by omega,?_,by omega⟩
  · have row := packet_end_le A p
    rw [placed] at row
    change A.packetAddr p+bank ≤ a.packetEnd at row
    omega
  · rw [pos]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ cap) _

end FiniteEvaluator.CubeAllocation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeTripleNative
section
/-! # The field lookup directory returned by the complete native team traversal

The team receives the installed fixed deck above the mutable vertex arena.
The actual strict and diagonal callbacks thread the complete triple column
through every ordered role. The publication returns both its length and each
owned vertex's physical input bank in the same memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.TeamRowSources BorderVNP.Cube.Tally VPVNP.BurstRAM RoutingISA RoutingISA.Owned
open DiagonalTallyPacketEmit (Visit Frame)
open scoped Classical

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} (A : Data n l.d blocks b h K s)
variable (owner : Fin l.d → ℕ)

local notation "vertices" => CubeVisits.teamList A.axis blocks owner l.teamID
local notation "reading" => visit A.packetBase (bankWidth n b h K s) A.select A.demand A.supply

/-- Concrete chronological visits and their actual field lookup inputs on this team. -/
noncomputable def visits (i : Fin (vertices).length) : Visit n b h K s := reading ((vertices).get i)

/-- Physical readout returned to the cube lookup and the subsequent cell routines. -/
structure Readback (power base stop : ℕ) (original mem : Memory w) : Prop where
  count : readings mem (l.frame+46)=(vertices).length
  pointer : readings mem (l.frame+78)=base
  triples : ∀ i, (visits (l := l) A owner i).tripleAt (readings mem) (base+3*i.val)
  views : ∀ x : View n l.d blocks (h*b), owner (x.row A.axis).1=l.teamID → A.Holds mem x
  sourceWords : ∀ a ∈ source l power n, a ≠ l.frame+46 → mem a=original a
  above : ∀ a, stop ≤ a → mem a=original a

variable {A owner} {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {original mem : Memory w}
variable (P : PhysicalSetup A owner power base stop actual claimed rows pub original)

include P in
/-- The real `ownedGroups` program executes on its physical length advice and
routed packet input. Its actual returned memory contains every triple in the
team's chronological list and every incident bank, and retains the fixed deck
placed above the column. -/
theorem native_run (mac : TeamOpcode.Macros w 8) (r : Bank w) :
    TraceRun pub mac (ownedGroups n b h K s) r original (choices l (wordOwner owner) (A.privateTapeAt l))
      (4+(ticks l (wordOwner owner) (physicalCostAt l blocks b h K s A.axis)+11))
      (fun _ mt => Readback A owner power base stop original mt) := by
  let J (q : ℕ) (mu : Memory w) := Past (l := l) A owner base q mu ∧ ∀ a, stop ≤ a → mu a=original a
  have start : J 0 original := ⟨past_zero A owner base original,fun _ _ => rfl⟩
  have skip (v : Fin l.d × Fin l.d) (miss : owner v.1 ≠ l.teamID) (mu : Memory w) (old : J (key v) mu) :
      J (key v+1) mu := by
    let q := finProdFinEquiv v
    have pair : pairAt l.d q = v := finProdFinEquiv.symm_apply_apply _
    exact ⟨old.1.skip q (pair ▸ miss),old.2⟩
  have step (v : Fin l.d × Fin l.d) (own : owner v.1 = l.teamID) (u : Bank w) (mu : Memory w) (t : Bank w) (mt : Memory w)
      (old : J (key v) mu) (cursor : readings u 7=base+3*vertexPrefix l (wordOwner owner) n blocks (key v))
      (stages : PhysicalStages A power actual pub u mu t mt v) : J (key v+1) mt :=
    ⟨stage P v own cursor old.1 stages,fun a upper => (stage_above P v own cursor stages a upper).trans (old.2 a upper)⟩
  apply (P.physical_run_induction mac r J start skip step).mono le_rfl
  intro t mt done
  obtain ⟨pre,⟨past,above⟩,rfl⟩ := done.publication
  have ptr : readings pre (l.frame+78)=base := by
    have same := done.sourceWords _ (primary (by decide : 78<112)) (by omega)
    rw [publishVertexCount_other _ _ _ _ (by omega)] at same
    exact (congrArg Fin.val same).trans P.directory
  obtain ⟨count,here,triples⟩ := published A owner base pre t past ptr (frame_before P) done.vertex
  refine ⟨count,here,triples,done.views,done.sourceWords,?_⟩
  intro a upper
  have before := frame_before P
  have stopRoom : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
  exact (publishVertexCount_other _ _ _ _ (by omega)).trans (above a upper)

/-- Every selected triple's vertex input is available at its physical local bank. -/
theorem Readback.banks (done : Readback (l := l) A owner power base stop original mem) (i : Fin (vertices).length) :
    let v := visits (l := l) A owner i
    VertexAt mem v.base v.selector v.vertex v.ends v.supply := by
  let pv := (vertices).get i
  let x : View n l.d blocks (h*b) := .vertex pv.1 pv.2
  have owns := (CubeVisits.mem_teamList A.axis blocks owner l.teamID pv).mp (List.get_mem vertices i)
  apply done.views x
  exact (View.vertex_row_owner A.axis pv.1 pv.2) ▸ owns

/-- The genuine fixed field deck survives the entire row traversal and publication.
The final frame may use its newly computed directory count. -/
theorem Readback.deck {F : Type*} [Fintype F] (done : Readback (l := l) A owner power base stop original mem)
    (table : TableEntry n b h K s → F) (before after : Frame) (fresh : ℕ) (place : stop ≤ fresh)
    (boot : CubeDeck.At table before fresh (readings original)) : CubeDeck.At table after fresh (readings mem) :=
  CubeDeck.At.preserve table before fresh boot after fun a lo _ => congrArg Fin.val (done.above a (place.trans lo))

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalSignedVisitOrder
section
/-! # Actual owned-cube triple ranks for the signed path tally -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open Crossing Diagonal Diagonal.CellEntries RoutingISA FiniteEvaluator
open BorderVNP.Cube.Tally VPVNP.BurstRAM
open scoped Classical

variable {n d blocks b h K s D B T H U : ℕ} {P : Type*} {bits : P → ℕ}
    {Cell : Type} [DecidableEq Cell] {N : Network D P bits} {cell : N.Site → Cell}
    (tags : N.Tables (Entry (Fin H) (Fin U))) (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
    (label : Cell → Label (n+1) d) (team : Fin d → Fin T)
    (a : Path N cell n d blocks b h K s) (t : Fin T)

/-- The genuine vertex ordering of the team's native directed symbol-pair scan. The
grouping coordinate is chosen from this very path's packet selectors. -/
noncomputable def nativeVertexOrder :
    Fin (CubeVisits.teamList (chosen b s a.2.2.2.1) blocks (Fin.val ∘ team) t.val).length ≃
      {v // pathOwner label team a (.inr v)=t} :=
  (CubeVisits.teamEquiv (chosen b s a.2.2.2.1) blocks (Fin.val ∘ team) t.val).trans
    (Equiv.subtypeEquivRight fun _ => Fin.val_inj)

/-- Keep the proven cell and use orders and number the owned vertices by their
physical rank in the true generated three-word column. -/
noncomputable def Orders.withNativeVertices (o : Orders tags words label team a t) :
    Orders tags words label team a t :=
  { o with
    nVertex := (CubeVisits.teamList (chosen b s a.2.2.2.1) blocks (Fin.val ∘ team) t.val).length
    vertices := nativeVertexOrder label team a t }

/-- The packet selectors, incident words and edge assignments passed to the native
lookup are those of the same physical path. The singleton reservation is filled
from its actual singleton word at each legal lane. -/
noncomputable def pathBanks (base singles : ℕ) : Padding.Banks.Data n d blocks b h K s :=
  ⟨chosen b s a.2.2.2.1,base,singles,a.2.2.2.1,a.2.2.1,a.2.2.2.2,
    Scatter.SingleRowData.extendSlots a.2.1⟩

variable {d' : TeamRowPrepare.Layout} {NN : Network D P bits} {host : NN.Site → Cell}

omit [DecidableEq Cell] in
/-- Reading the actual triple at its finite native rank returns the table position
of that packet and vertex in the mathematical signed expansion. -/
theorem nativeVisit_id (base singles : ℕ) (owner : Fin d'.d → Fin T)
    (path : Path NN host n d'.d blocks b h K s) (labels : Cell → Label (n+1) d'.d)
    (thisTeam : Fin T) (same : d'.teamID=thisTeam.val) (id : TableEntry n b h K s → Fin U)
    (i : Fin (CubeVisits.teamList (chosen b s path.2.2.2.1) blocks (Fin.val ∘ owner) thisTeam.val).length) :
    id ((CubeTriple.visits (l:=d') (pathBanks path base singles) (Fin.val ∘ owner)
      (Fin.cast (by rw [same]; rfl) i)).entry D) =
      pathPacketID (fun _ => id) path ((nativeVertexOrder labels owner path thisTeam) i).val := by
  let line := fun v => CubeVisits.teamList (chosen b s path.2.2.2.1) blocks (Fin.val ∘ owner) v
  have get {A : Type} {xs ys : List A} (hxy : xs=ys) (j : Fin xs.length) :
      ys.get (Fin.cast (congrArg List.length hxy) j)=xs.get j := by subst ys; rfl
  have agree := get (congrArg line same.symm) i
  let atEntry := fun pv : Packet n d'.d blocks × Vertex (n+1) =>
    id (packetEntry D b s (path.2.2.2.1 pv.1) pv.2 (path.2.2.1 pv.1) (path.2.2.2.2 pv.1))
  exact congrArg atEntry agree

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedRoutingLabelBudget
section


/-! # The label-selection budget on the actual compact demand array

At the chosen paper scales both variance estimates hold for the cable and data rows
emitted by geometry. Cell incidences use the local expanded weight. The total data
volume uses the per-team processor tails, independent of the placement of their contents.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing Shortening CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Finset
open BorderVNP.Cube Cube.Physical Cube.Balancing TeamScales Filter
open scoped Classical


theorem live_volume {D C : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) :
    Fintype.card (LiveBit N cell) = Diagonal.ExternalSew.intercellWidth N cell := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, Diagonal.ExternalSew.intercellWidth,testedWidth]
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro e unused
    have h : ¬ cell (N.src e) ≠ cell (N.dst e) := fun live => unused ⟨⟨e,live⟩,rfl⟩
    simp [h]
  · intro e
    simp [e.property]

theorem data_volume (rows : List Directory.Row) :
    Fintype.card (Bits (fun i : Fin rows.length => rows[i.val].width)) = (rows.map Directory.Row.width).sum := by
  rw [Fintype.card_sigma, OAI.Computability.BorderVNP.Packing.Directory.list_get_sum]
  simp only [Fintype.card_fin]
  rfl

/-- The balancing scan receives a genuine `PackedLabelBudget` for every sufficiently
large processor size and for every realized native layout at that size. The length
threshold precedes the choice of the field-dependent local programs, number of teams,
compact row pointers, network, and receiving-cell map. -/
theorem eventually_native_labelBudget {α ξ : ℝ} (hα : 0 < α) (a : ℕ) (hξ : ξ < α/3)
    (hgap : 24*α*a+1/4 < 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ {D C s m t d k w W : ℕ} {P σ : Type} [Fintype P] [Fintype σ]
      {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
      (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin t)
      (F : Fields s m t C d k w σ) (x : σ → Bool)
      (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
      (head origin gap : ℕ) (before after : ℕ → ℕ) (prior payload : N.Site → ℕ),
      Represents N cell aux siteID edgeID portID F x → (∀ c, (F.cells c).val = c.val) →
      (∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w) →
      (∀ p, bits (live p) = dir.block) → dir.DestinationBounds → 0 < dir.teams → 0 < dir.fields →
      dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) →
      dir.literal = literal α n → (∀ j, dir.description ≤ payload (old j)) →
      Image F (siteID ∘ old) (portID ∘ live ∘ finProdFinEquiv.symm) x origin before →
      (privateLayout head origin m C dir.entries dir.description gap).Image before dir.entries after →
      (privateLayout head origin m C dir.entries dir.description gap).Fits W before →
      let X := exterior ξ dir.processors n
      let rows := dir.directory (Directory.ISA.placement after (bases origin m C dir.entries).privatePairs)
        (Directory.ISA.placement after (bases origin m C dir.entries).livePairs)
      Diagonal.ExternalSew.intercellWidth N cell ≤ 2*dir.teams*X →
      (∀ c, localRecords N true prior payload (fun v => cell v = c) ≤ TeamScales.width n (1/5)) →
      ∀ recv : Fin rows.length → Fin C, (∀ i, (recv i).val = rows[i.val].cell) →
        PackedLabelBudget N cell recv (fun i => rows[i.val].width) (dir.teams*X : ℕ)
          (TeamScales.width n (1/4)) (labelCount α a n) := by
  have he : 0 < 1-ξ := by nlinarith [Nat.cast_nonneg (α := ℝ) a]
  filter_upwards [eventually_balancing_slack hα a hgap, eventually_exterior_volume_lower he,
    eventually_literals_le hξ 3, eventually_ge_atTop 1] with n variance volume outgoing hn
  intro D C s m t d k w W P σ _ _ bits N cell aux siteID edgeID portID F x dir old live head origin gap
    before after prior payload net code fit widthEq bound teams fields tails literalEq desc img run room X rows wires localCap recv atCell
  have hM := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (1/4 : ℝ))
  change (TeamScales.width n (1/4) : ℝ) ≤ (n:ℝ)^(1/4 : ℝ) at hM
  have hw := volume dir.processors dir.teams bound.processors teams
  rw [Nat.mul_comm] at hw
  have hv := variance (dir.teams*X : ℕ) (TeamScales.width n (1/4)) hw (Nat.cast_nonneg _) hM
  have localRoom : TeamScales.width n (1/5) ≤ TeamScales.width n (1/4) :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))
  have arrivals := img.private_incoming N cell aux siteID edgeID portID F net code fit dir old live
    widthEq bound head origin gap before after run room prior payload desc recv atCell
  refine ⟨?_,?_,fun c => (cable_incidence_le_records N cell prior payload c).trans ((localCap c).trans localRoom),
    fun c => (arrivals c).trans ((localCap c).trans localRoom),hv⟩
  · rw [live_volume]
    exact_mod_cast (wires.trans_eq (by ring : 2*dir.teams*X = 2*(dir.teams*X)))
  · let pp := Directory.ISA.placement after (bases origin m C dir.entries).privatePairs
    let lp := Directory.ISA.placement after (bases origin m C dir.entries).livePairs
    have h := dir.populated_width pp lp bound.processors fields bound.block tails
    rw [literalEq] at h
    have nf : dir.fields+1 ≤ 3 := by have := bound.fields; omega
    have data : (rows.map Directory.Row.width).sum ≤ dir.teams*X := calc
      _ ≤ dir.teams*((dir.fields+1)*(dir.processors*literal α n)) := h
      _ ≤ dir.teams*(3*(dir.processors*literal α n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ nf)
      _ ≤ dir.teams*X := Nat.mul_le_mul_left _ (by simpa only [←Nat.mul_assoc] using outgoing dir.processors)
    rw [data_volume]
    exact_mod_cast data

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0384a
section


-- SOURCE OAI.Computability.BorderVNP.CellTeamGeometryCharge
section
/-! # Public words, delivered sites and supplemental bindings of a team

The public words and the reserved descriptors are disjoint sections of the
true sparse geometry arrays. Delivered one-copy strings and bottom bundles
are indexed by their actual source ordinals. The additional count vectors
charge their existing public address words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry Cube.TeamRowClock DiagonalTallyCellReports
open scoped Classical

/-- Restriction of an actual group load to the team's selected cells. -/
theorem assigned_eq_sum {I : Type*} [Fintype I] (owner : I → ℕ) (team : ℕ) (f : I → ℕ) :
    assignedSum owner team f = ∑ i ∈ Finset.univ.filter (fun i => owner i=team), f i := by
  rw [assignedSum,Finset.sum_filter]

/-- Each selected item ordinal occurs once in its declared delivery range. -/
theorem delivered_ordinals {C A : Type*} [Fintype C] [Fintype A]
    (owner : C → ℕ) (team desc : ℕ) (num : C → ℕ) (recv : A → C) (width : A → ℕ)
    (item : ((c : C) × Fin (num c)) ↪ A) (route : ∀ c j, recv (item ⟨c,j⟩)=c)
    (span : ∀ c j, desc ≤ width (item ⟨c,j⟩)) :
    desc*assignedSum owner team num ≤ assignedSum (owner ∘ recv) team width := by
  let I := (c : C) × Fin (num c)
  have h := assignedSum_subitems item (fun x : I => x.1) recv owner team (fun _ => desc) width
    (fun x => route x.1 x.2) (fun x => span x.1 x.2)
  apply le_trans _ h
  rw [assignedSum,assignedSum,Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  by_cases own : owner c=team
  · simp [own,Nat.mul_comm]
  · simp [own]

/-- The word count of the geometry packet pays for both of the physical sorts,
including the bit-width cost of examining a public word in a cell initializer. -/
theorem geometry_words_le_ticks (p d k u b w : ℕ) (hb : 1 ≤ b) (hw : 1 ≤ w) :
    (w+1)*(2^p+2^d) ≤ GeometryAdviceRate.ticks k u (Total p d) b w := by
  let o := Total p d
  have oSize : o = 2*(2^p+2^d) := by dsimp [o,Total]; ring
  have oBits : o ≤ o*b := Nat.le_mul_of_pos_right _ hb
  have words : o ≤ GeometryAdviceRate.packetWords k u o b := by unfold GeometryAdviceRate.packetWords; omega
  have copies : 1 ≤ GeometryAdvice.copyStripeBit.slots+1 := by omega
  have stripe := Nat.mul_le_mul (Nat.mul_le_mul_right w words) copies
  have base : (w+1)*(2^p+2^d) ≤ (o*w)*1 := by
    rw [oSize,mul_one]
    have c : 2^p+2^d ≤ (2^p+2^d)*w := Nat.le_mul_of_pos_right _ hw
    nlinarith only [c]
  apply base.trans (stripe.trans ?_)
  unfold GeometryAdviceRate.ticks
  change _ ≤ GeometryAdvice.beginStripe.slots + GeometryAdviceRate.packetWords k u o b*w*(GeometryAdvice.copyStripeBit.slots+1)+1+
    GeometryAdvicePrepare.stageTicks u k (GeometryAdviceRate.packetWords k u o b) w+GeometryOutput.ticks o b
  omega

/-- Agreement of the real per-cell public fields with their shared live geometry
sections. The four fields come from the frozen merged site streams. -/
structure SourceShape {Site S : Type} {C : ℕ} (p : Fin C → Placed Site) (D : SiteWords.Directory S Site C) : Prop where
  privateWires : ∀ c, (p c).privateWires=D.privateWires c
  boxes : ∀ c, (p c).boxes=D.cellBoxes c
  records : ∀ c, (p c).rows=D.cellRecords c
  reports : ∀ c, (p c).reports=D.reports c

/-- The public sort pays the full word count, and the descriptor sort pays
the box count of each cell. These counts allow a stable reorder of public
records within a cell, as performed by the frozen history emitter. -/
structure SourceFootprint {Site J : Type} {C : ℕ} (p : Fin C → Placed Site) (D : SiteWords.Directory J Site C) : Prop where
  /-- Total number of actual published source packet words. -/
  publicWords : (∑ c, ((p c).parts.flatMap Part.publicBuffer).length)=D.words.length
  /-- Actual one-copy box count at each original cell. -/
  boxes : ∀ c, (p c).boxes.length=(D.cellBoxes c).length

/-- Pointwise typed source replay supplies the public footprint immediately. -/
theorem SourceShape.footprint {Site J : Type} {C : ℕ} {p : Fin C → Placed Site} {D : SiteWords.Directory J Site C}
    (source : SourceShape p D) : SourceFootprint p D :=
  ⟨by simpa only [Placed.parts,source.privateWires,source.boxes,source.records,source.reports] using D.public_sum,
    fun c => congrArg List.length (source.boxes c)⟩

/-- Actual public field counts and all base and spare descriptors of the owned
cell array are bounded by the two geometry sort sizes. -/
theorem geometry_counts_of_footprint {s C p d : ℕ} {E I Site : Type}
    (T : LiveWords.Template E I Site s C) (cell : Fin s → Fin C) (args : E → ℕ) (fields : Fin s → I → ℕ)
    (places : Fin C → Placed Site) (shape : SourceFootprint places (T.directory cell args fields))
    (fit : C+T.atoms.length+C ≤ 2^p) (space : C+(Schema.coords T.chunkLabels.length).length+C ≤ 2^d)
    (owner : Fin C → ℕ) (team : ℕ) :
    assignedSum owner team (fun c => ((places c).parts.flatMap Part.publicBuffer).length) ≤ 2^p ∧
      assignedSum owner team (fun c => (places c).boxes.length+6) ≤ 2^d := by
  let selected := Finset.univ.filter fun c => owner c=team
  let D := T.directory cell args fields
  have total := shape.publicWords.trans (T.wordCapacity cell args fields)
  have pub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ selected)
    (fun c _ _ => Nat.zero_le (((places c).parts.flatMap Part.publicBuffer).length))
  have paid := pub.trans_eq total
  have headers := T.descriptors_sum_le cell args fields space selected
  rw [assigned_eq_sum,assigned_eq_sum]
  constructor
  · exact paid.trans (by omega)
  · apply le_trans _ headers
    apply Finset.sum_le_sum
    intro c _
    change (places c).boxes.length+6 ≤ 3*((plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).length+3)
    rw [shape.boxes c]
    change (D.cellBoxes c).length+6 ≤ _
    simp [plan]
    omega


/-- Actual public field counts and all base and spare descriptors of the owned
cell array are bounded by the two geometry sort sizes. -/
theorem geometry_counts {s C p d : ℕ} {E I Site : Type}
    (T : LiveWords.Template E I Site s C) (cell : Fin s → Fin C) (args : E → ℕ) (fields : Fin s → I → ℕ)
    (places : Fin C → Placed Site) (shape : SourceShape places (T.directory cell args fields))
    (fit : C+T.atoms.length+C ≤ 2^p) (space : C+(Schema.coords T.chunkLabels.length).length+C ≤ 2^d)
    (owner : Fin C → ℕ) (team : ℕ) :
    assignedSum owner team (fun c => ((places c).parts.flatMap Part.publicBuffer).length) ≤ 2^p ∧
      assignedSum owner team (fun c => (places c).boxes.length+6) ≤ 2^d :=
  geometry_counts_of_footprint T cell args fields places shape.footprint fit space owner team

/-- The physical owner scan stops before the terminal emitter's spare row.
Give this sentinel a different owner to restrict the emitted buffer counts
exactly to the actual cells, including when there are no real cells. -/
theorem real_geometry_counts_of_footprint {s C p d : ℕ} {E I Site : Type} (T : LiveWords.Template E I Site s (C+1))
    (cell : Fin s → Fin (C+1)) (arg : E → ℕ) (fields : Fin s → I → ℕ) (places : ℕ → Placed Site)
    (shape : SourceFootprint (fun c : Fin (C+1) => places c.val) (T.directory cell arg fields))
    (pf : (C+1)+T.atoms.length+(C+1) ≤ 2^p)
    (df : (C+1)+(Schema.coords T.chunkLabels.length).length+(C+1) ≤ 2^d)
    (owner : Fin C → ℕ) (team : ℕ) :
    assignedSum owner team (fun c => ((places c.val).parts.flatMap Part.publicBuffer).length) ≤ 2^p ∧
      assignedSum owner team (fun c => (places c.val).boxes.length+6) ≤ 2^d := by
  let full : Fin (C+1) → ℕ := Fin.lastCases (team+1) owner
  have eqn (size : ℕ → ℕ) : assignedSum full team (fun c => size c.val) = assignedSum owner team (fun c => size c.val) := by
    unfold assignedSum
    rw [Fin.sum_univ_castSucc]
    simp only [full,Fin.lastCases_castSucc,Fin.val_castSucc,Fin.lastCases_last,Nat.add_one_ne_self,ite_false,add_zero]
  obtain ⟨pub,box⟩ := geometry_counts_of_footprint T cell arg fields (fun c => places c.val) shape pf df full team
  exact ⟨(eqn (fun c => ((places c).parts.flatMap Part.publicBuffer).length)).symm.trans_le pub,
    (eqn (fun c => (places c).boxes.length+6)).symm.trans_le box⟩

/-- Restriction to emitted real cells of an exactly replayed public directory. -/
theorem real_geometry_counts {s C p d : ℕ} {E I Site : Type} (T : LiveWords.Template E I Site s (C+1))
    (cell : Fin s → Fin (C+1)) (arg : E → ℕ) (fields : Fin s → I → ℕ) (places : ℕ → Placed Site)
    (shape : SourceShape (fun c : Fin (C+1) => places c.val) (T.directory cell arg fields))
    (pf : (C+1)+T.atoms.length+(C+1) ≤ 2^p)
    (df : (C+1)+(Schema.coords T.chunkLabels.length).length+(C+1) ≤ 2^d)
    (owner : Fin C → ℕ) (team : ℕ) :
    assignedSum owner team (fun c => ((places c.val).parts.flatMap Part.publicBuffer).length) ≤ 2^p ∧
      assignedSum owner team (fun c => (places c.val).boxes.length+6) ≤ 2^d :=
  real_geometry_counts_of_footprint T cell arg fields places shape.footprint pf df owner team

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellTeamPreparedUnits
section
/-! # Complete sparse input charge for the Section 11 owned cell tasks

The common geometry packet pays for its public words, its box ordinals and all
count addresses. Both original-site tables and per-bundle binding records charge
the delivered source intervals. Extra individual-use bits are indexed by their
original batch, parameter and binary place.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open BorderVNP.Cube Cube.Physical Cube.TeamRowClock Crossing Packing.CellAddresses CellPacket
open DiagonalTallyCellReports CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacketGeometry
open scoped Classical

private theorem report_width {l : ReportLayout} {Site : Type} (p : Placed Site)
    (number : p.reports.length=l.gadgets) (widths : ∀ v ∈ p.reports, v.length=l.countWidth) :
    l.gadgets*l.countWidth ≤ (p.parts.flatMap Part.publicBuffer).length := by
  have eq : (p.reports.map List.length).sum = p.reports.length*l.countWidth := by
    rw [List.map_congr_left (g := fun _ => l.countWidth) (fun v h => widths v h)]
    simp
  rw [←number,←eq]
  exact count_digits_le_public p

/-- Account for the genuine public and private parts of a supplemented packet.
The true external input may be either a contiguous field or a compressed stream. -/
theorem prepared_by_width {Site A : Type} [Fintype A] {dim blocks b K h : ℕ}
    {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ} {D : LengthDeclaration dim g.groups}
    {label : Fin g.cells → Label (dim+1) g.groups} {recv : A → Fin g.cells} {incoming : A → ℕ}
    (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (X w description : ℕ) (positive : 1 ≤ description)
    (pass : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256)
    (places : Fin g.cells → Placed Site) (p d : ℕ)
    (counts : ∀ owner team, assignedSum owner team (fun c => ((places c).parts.flatMap Part.publicBuffer).length) ≤ 2^p ∧
      assignedSum owner team (fun c => (places c).boxes.length+6) ≤ 2^d)
    (l : ReportLayout) (r : Fin g.cells → ReportCell l) (cursor : Fin g.cells → LocalReportCursor)
    (bundleBase : Fin g.cells → ℕ) (memory : Fin g.cells → ℕ → ℕ)
    (rc : ∀ c, (places c).reports.length=l.gadgets)
    (digits : ∀ c, ∀ v ∈ (places c).reports, v.length=l.countWidth)
    (supply : Fin g.cells → ℕ) (limit : ℕ)
    (exterior : ∀ c, assigned (teams.owners+(label c D.1).val)=team.val →
      (places c).external.length=supply c+(r c).tailWidth)
    (hidden : BitDelivery (fun j : (c : Fin g.cells) × Fin ((places c).boxes.filterMap Sum.getRight?).length => j.1)
      (fun _ => description) recv incoming)
    (bundles : BitDelivery (fun j : (c : Fin g.cells) × Fin (r c).bundles.length => j.1) (fun _ => description) recv incoming)
    (R H B : ℕ) :
    let owner := fun c : Fin g.cells => assigned (teams.owners+(label c D.1).val)
    assignedSum owner team.val supply ≤ limit →
    (∀ c, owner c=team.val → bundleInputs w l description (r c).bundles (cursor c) (bundleBase c) (memory c)) →
    (((c : {c : Fin g.cells // owner c=team.val}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) →
    assignedSum owner team.val (fun c => Supplement.units (places c) (bindingRows (r c).bundles (cursor c)) w description) ≤
      2*(w+1)*(2^p+2^d) + 18*(w+1)*X + 2*X + limit + R*(H*B) := by
  intro owner supplied bundleInput original
  let selected := Finset.univ.filter fun c => owner c=team.val
  let Pwords (c : Fin g.cells) := ((places c).parts.flatMap Part.publicBuffer).length
  let Box (c : Fin g.cells) := (places c).boxes.length+6
  let O (c : Fin g.cells) := ((places c).boxes.filterMap Sum.getRight?).length
  let Fwords (c : Fin g.cells) := ((bindingRows (r c).bundles (cursor c)).flatMap record).length
  let U (c : Fin g.cells) := ((r c).bundles.map ReportBundle.useCount).sum
  let weight (f : Fin g.cells → ℕ) := ∑ c ∈ selected, f c
  have re (f : Fin g.cells → ℕ) : assignedSum owner team.val f = weight f := assigned_eq_sum ..
  obtain ⟨pub,box⟩ := counts owner team.val
  change assignedSum owner team.val Pwords ≤ 2^p at pub
  change assignedSum owner team.val Box ≤ 2^d at box
  rw [re] at pub box
  obtain ⟨del,_⟩ := assigned_input_bounds schedule image team X pass
  change assignedSum (owner ∘ recv) team.val incoming ≤ X at del
  have o := (hidden.ordinal_load O description owner team.val).trans del
  have ob := (bundles.ordinal_load (fun c => (r c).bundles.length) description owner team.val).trans del
  rw [re] at o ob
  have Fbound : weight Fwords ≤ 18*X := by
    have each (c : Fin g.cells) (hc : c ∈ selected) :
        Fwords c ≤ 18*description*(r c).bundles.length := by
      have h := binding_words_le l _ _ _ _ (bundleInput c (Finset.mem_filter.mp hc).2)
      exact h.trans (Nat.mul_le_mul_right _ (by omega))
    have h := Finset.sum_le_sum (s:=selected) each
    rw [←Finset.mul_sum,Nat.mul_assoc] at h
    exact h.trans (Nat.mul_le_mul_left 18 ob)
  have metadataCost : (description+1)*weight O ≤ 2*X := by
    have bound := Nat.le_mul_of_pos_left (weight O) positive
    rw [Nat.add_mul,Nat.one_mul]; omega
  rw [re] at supplied
  have uses := owned_use_le owner team.val (fun c => (r c).bundles) original
  change assignedSum owner team.val U ≤ R*(H*B) at uses
  rw [re] at uses
  have countBits : weight (fun _ => l.gadgets*l.countWidth) ≤ weight Pwords :=
    Finset.sum_le_sum (fun c _ => report_width (places c) (rc c) (digits c))
  have eq (c : Fin g.cells) (hc : owner c=team.val) : Supplement.units (places c) (bindingRows (r c).bundles (cursor c)) w description =
      (w+1)*(Pwords c+Box c+Fwords c) + (description+1)*O c + supply c + l.gadgets*l.countWidth + U c := by
    rw [Supplement.units,Placed.units_plan,exterior c hc,ReportCell.tailWidth]
    dsimp only [Pwords,Box,Fwords,O,U]
    ring
  rw [assigned_eq_sum]
  change (∑ c ∈ selected, _) ≤ _
  rw [Finset.sum_congr rfl (fun c (hc : c ∈ selected) => eq c (Finset.mem_filter.mp hc).2)]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  rw [show l.gadgets*(∑ _ ∈ selected,l.countWidth) = weight (fun _ => l.gadgets*l.countWidth) from Finset.mul_sum ..]
  change (w+1)*(weight Pwords+weight Box+weight Fwords)+(description+1)*weight O+weight supply+
    weight (fun _ => l.gadgets*l.countWidth)+weight U ≤ _
  have geom := Nat.mul_le_mul_left (w+1) (Nat.add_le_add pub box)
  have extra := Nat.mul_le_mul_left (w+1) Fbound
  have pay : weight Pwords ≤ (w+1)*(2^p+2^d) := pub.trans ((Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ (by omega)))
  rw [Nat.mul_add (w+1) _ (weight Fwords)]
  calc
    _ ≤ (w+1)*(2^p+2^d)+(w+1)*(18*X)+2*X+limit+(w+1)*(2^p+2^d)+R*(H*B) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add geom extra) metadataCost) supplied)
        (countBits.trans pay)) uses
    _ = _ := by ring

/-- True source ordinals, geometry sections and group-schedule loads bound the sum
of every native input unit in the owned supplemental tasks. The hypothesis about
power slots is a map on individual marked uses and preserves their multiplicity. -/
theorem prepared_units {Site E I A P : Type} [Fintype A] [Fintype P] {z s dim edges blocks b K h : ℕ}
    {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ} {D : LengthDeclaration dim g.groups}
    {label : Fin g.cells → Label (dim+1) g.groups} {recv : A → Fin g.cells} {incoming : A → ℕ}
    {bits : P → ℕ} (N : Network z P bits) (cell : N.Site → Fin g.cells) (ord : N.CrossingEdge cell ≃ Fin edges)
    (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (X w description : ℕ) (positive : 1 ≤ description)
    (pass : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256)
    (capacity : ∀ pair, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) pair ≤ blocks*(h*b))
    (portDelivery : BitDelivery (cell ∘ N.attach) bits recv incoming)
    (T : LiveWords.Template E I Site s g.cells) (site : Fin s → Fin g.cells) (arg : E → ℕ)
    (fields : Fin s → I → ℕ) (places : Fin g.cells → Placed Site) (shape : SourceShape places (T.directory site arg fields))
    (p d : ℕ) (pf : g.cells+T.atoms.length+g.cells ≤ 2^p)
    (df : g.cells+(Schema.coords T.chunkLabels.length).length+g.cells ≤ 2^d)
    (l : ReportLayout) (r : Fin g.cells → ReportCell l) (cursor : Fin g.cells → LocalReportCursor)
    (bundleBase : Fin g.cells → ℕ) (memory : Fin g.cells → ℕ → ℕ)
    (rc : ∀ c, (places c).reports.length=l.gadgets)
    (digits : ∀ c, ∀ v ∈ (places c).reports, v.length=l.countWidth)
    (exterior : ∀ c, (places c).external.length=suppliedSize N cell c+(r c).tailWidth)
    (hidden : BitDelivery (fun j : (c : Fin g.cells) × Fin ((places c).boxes.filterMap Sum.getRight?).length => j.1)
      (fun _ => description) recv incoming)
    (bundles : BitDelivery (fun j : (c : Fin g.cells) × Fin (r c).bundles.length => j.1) (fun _ => description) recv incoming)
    (R H B : ℕ) :
    let owner := fun c : Fin g.cells => assigned (teams.owners+(label c D.1).val)
    (∀ c, owner c=team.val → bundleInputs w l description (r c).bundles (cursor c) (bundleBase c) (memory c)) →
    (((c : {c : Fin g.cells // owner c=team.val}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) →
    assignedSum owner team.val (fun c => Supplement.units (places c) (bindingRows (r c).bundles (cursor c)) w description) ≤
      2*(w+1)*(2^p+2^d) + 18*(w+1)*X + 3*X + 2*(1000000*X/256) + R*(H*B) := by
  intro owner bundleInput original
  have supplied := supplied_le N cell ord schedule image team X pass capacity portDelivery
  have paid := prepared_by_width schedule image team X w description positive pass places p d
    (geometry_counts T site arg fields places shape pf df) l r cursor bundleBase memory rc digits (fun c => suppliedSize N cell c) (2*(1000000*X/256)+X)
    (fun c _ => exterior c) hidden bundles R H B supplied bundleInput original
  dsimp only [owner]
  omega

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellTeamOccurrenceClock
section
/-! # Native report-clock charge from original metadata and checked power slots -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA CellPacket CellSparse.Packet CellSparse.Packet.Source Cube.TeamRowClock
open scoped Classical

/-- A delivered sidecar pays for decoding its actual header and one-copy positions.
The field width is paid only once per such physical bit. -/
theorem original_decode_le {w description : ℕ} {l : ReportLayout} (bs : List ReportBundle) (q : LocalReportCursor)
    (p : ℕ) (m : ℕ → ℕ) (input : bundleInputs w l description bs q p m) :
    originalFields bs*(l.fieldWidth+1) ≤ 2*(description+1)*bs.length := by
  induction bs generalizing q p m with
  | nil => simp [originalFields]
  | cons b bs ih =>
    have size := input.1.descriptionRoom
    rw [TallySidecar.bits_length] at size
    have width := input.1.marked_le
    have tail := ih _ _ _ input.2
    have head : (1+b.positions.length)*(l.fieldWidth+1) ≤ 2*(description+1) := by
      nlinarith only [size,width,Nat.zero_le (b.positions.length*l.fieldWidth)]
    change (1+b.positions.length+originalFields bs)*(l.fieldWidth+1) ≤ 2*(description+1)*(bs.length+1)
    rw [Nat.add_mul,Nat.mul_succ]
    exact (Nat.add_le_add head tail).trans_eq (Nat.add_comm ..)

/-- This also holds for the complete chronological report input, including every
source's actual intermediate memory after the previous scans. -/
theorem original_team_le {w description : ℕ} {l : ReportLayout} (cs : List (ReportCell l))
    (q : ReportCursor) (p : ℕ) (m : ℕ → ℕ) (input : cellInputs w description cs q p m) :
    teamOriginal cs*(l.fieldWidth+1) ≤ 2*(description+1)*(cs.map (fun c => c.bundles.length)).sum := by
  induction cs generalizing q p m with
  | nil => simp [teamOriginal]
  | cons c cs ih =>
    have head := original_decode_le c.bundles (c.localStart q) _ _ input.1.1.bundles
    have tail := ih _ _ _ input.2
    change (originalFields c.bundles+teamOriginal cs)*(l.fieldWidth+1) ≤ 2*(description+1)*(c.bundles.length+_)
    rw [Nat.add_mul,Nat.mul_add (2*(description+1))]
    exact Nat.add_le_add head tail

/-- The vector length header and every actual count-bit address are public words. -/
theorem count_fields_le_public {Site : Type} (p : Placed Site) :
    p.reports.length+(p.reports.map List.length).sum ≤ (p.parts.flatMap Part.publicBuffer).length := by
  have bound (rs : List (List ℕ)) : rs.length+(rs.map List.length).sum ≤ (fieldList vector rs).length := by
    induction rs with
    | nil => simp [fieldList]
    | cons r rs ih =>
      simp only [fieldList,List.flatMap_cons,List.length_cons,List.length_append,vector,List.map_cons,List.sum_cons] at ih ⊢
      omega
  have h := bound p.reports
  simp only [Placed.parts,plan,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,Part.publicBuffer,
    List.length_append,List.length_cons,List.length_nil,List.append_nil]
  omega

/-- The actual compact task order exactly reindexes the assigned global group load. -/
theorem report_sum {C count : ℕ} {α : Type} (owner : Fin C → ℕ) (team : ℕ)
    (order : Fin count ≃ {c : Fin C // owner c=team}) (row : Fin C → α) (f : α → ℕ) :
    ((List.ofFn (fun i => row (order i).val)).map f).sum = assignedSum owner team (f ∘ row) := by
  rw [List.map_ofFn,List.sum_ofFn,TypedBatch.assigned_eq_sum,
    Finset.sum_subtype (p:=fun c => owner c=team) _ (fun _ => by simp)]
  exact order.sum_comp (fun c => f (row c.val))

/-- All per-cell count headers and their digits occupy disjoint public words.
This compares the exact owning team's compact cell count to the sorted capacity. -/
theorem count_public_capacity {Site : Type} {C count p : ℕ} (owner : Fin C → ℕ) (team : ℕ)
    (order : Fin count ≃ {c : Fin C // owner c=team}) (l : ReportLayout) (places : Fin C → Placed Site)
    (number : ∀ c, (places c).reports.length=l.gadgets) (width : ∀ c, ∀ v ∈ (places c).reports, v.length=l.countWidth)
    (pub : assignedSum owner team (fun c => ((places c).parts.flatMap Part.publicBuffer).length) ≤ 2^p) :
    count*(l.gadgets+l.gadgets*l.countWidth) ≤ 2^p := by
  have both (c : Fin C) : l.gadgets+l.gadgets*l.countWidth ≤ ((places c).parts.flatMap Part.publicBuffer).length := by
    have len : ((places c).reports.map List.length).sum = l.gadgets*l.countWidth := by
      rw [List.map_congr_left (g:=fun _ => l.countWidth) (fun x hx => width c x hx)]
      simp [number c]
    have h := count_fields_le_public (places c)
    rwa [number c,len] at h
  let selected := Finset.univ.filter (fun c => owner c=team)
  let cs := List.ofFn (fun i => (order i).val)
  have size : cs.length=count := List.length_ofFn
  have cnt := report_sum owner team order id (fun _ => l.gadgets+l.gadgets*l.countWidth)
  change (cs.map (fun _ => l.gadgets+l.gadgets*l.countWidth)).sum = _ at cnt
  simp [size] at cnt
  rw [TypedBatch.assigned_eq_sum] at pub cnt
  have pay := Finset.sum_le_sum (s:=selected) fun c _ => both c
  exact cnt.trans_le (pay.trans pub)

/-- The ordinary clock for the genuine report-byte guesses and the occurrence
descriptor/bit stores is charged to the sorted public words, the original delivered
source bits and the individually indexed expanded power slots. -/
theorem occurrence_charge {Site A : Type} [Fintype A] {C p count : ℕ}
    (owner : Fin C → ℕ) (team w description X : ℕ) (positive : 1 ≤ description)
    (order : Fin count ≃ {c : Fin C // owner c=team}) (l : ReportLayout) (r : Fin C → ReportCell l)
    (recv : A → Fin C) (incoming : A → ℕ) (load : assignedSum (owner ∘ recv) team incoming ≤ X)
    (bundles : BitDelivery (fun j : (c : Fin C) × Fin (r c).bundles.length => j.1) (fun _ => description) recv incoming)
    (places : Fin C → Placed Site)
    (pub : assignedSum owner team (fun c => ((places c).parts.flatMap Part.publicBuffer).length) ≤ 2^p)
    (number : ∀ c, (places c).reports.length=l.gadgets) (width : ∀ c, ∀ v ∈ (places c).reports, v.length=l.countWidth)
    (R H B : ℕ) (original : ((c : {c : Fin C // owner c=team}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) (q : ReportCursor) (base : ℕ) (m : ℕ → ℕ) :
    let cs := List.ofFn (fun i => r (order i).val)
    cellInputs w description cs q base m →
    prepareSetup.slots+cellTicks cs q+(writeFrame 32 60 61 35).slots ≤
      54+79*count+105*2^p+516*X+131*(R*(H*B)) := by
  intro cs input
  have size : cs.length=count := List.length_ofFn
  have bound := original_team_le cs q base m input
  have del := (bundles.ordinal_load (fun c => (r c).bundles.length) description owner team).trans load
  have eq := report_sum owner team order r (fun c => c.bundles.length)
  change (cs.map (fun c => c.bundles.length)).sum = assignedSum owner team (fun c => (r c).bundles.length) at eq
  rw [←eq] at del
  have one := Nat.le_mul_of_pos_left (cs.map (fun c => c.bundles.length)).sum positive
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at bound
  have orig : teamOriginal cs*(l.fieldWidth+1) ≤ 4*X := by omega
  have use := owned_use_le owner team (fun c => (r c).bundles) original
  have corr := report_sum owner team order r (fun c => weightedCopies c.bundles)
  change teamWeighted cs = _ at corr
  have weighted : teamWeighted cs ≤ R*(H*B) := corr.trans_le use
  have gp := count_public_capacity owner team order l places number width pub
  have e := prepare_sparse_charge cs q
  rw [size] at e
  have paid : (105*l.gadgets+16*(l.gadgets*l.countWidth))*count ≤ 105*(2^p) := by
    apply le_trans _ (Nat.mul_le_mul_left 105 gp)
    calc
      _ ≤ (105*(l.gadgets+l.gadgets*l.countWidth))*count := Nat.mul_le_mul_right count (by omega)
      _ = _ := by ring
  nlinarith only [e,paid,orig,weighted]
end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorLoads
section
/-! # Actual per-team width of the native sparse cable and live-delivery stream -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open RoutingISA SparseExterior Packing.Directory Crossing Packing.CellAddresses BorderVNP.Cube Cube.Physical Cube.TeamRowClock

open scoped Classical

/-- Bit volume physically copied by the RLE encoder for a single list of nonempty intervals. -/
def activeWidth (ss : List Span) := (ss.map (fun s => s.bits.length)).sum

private def pay (cells : Finset ℕ) (q : Quad) := if q.cell∈cells then q.width else 0

private theorem count_selected (cells : Finset ℕ) (qs : List Quad) (data : ℕ → ℕ → Bool) :
    (∑ c ∈ cells, activeWidth (spans qs data c))=(qs.map (pay cells)).sum := by
  induction qs with
  | nil => simp [spans,activeWidth]
  | cons q qs ih =>
    have item (c : ℕ) : activeWidth (spans (q::qs) data c) =
        (if c=q.cell then q.width else 0)+activeWidth (spans qs data c) := by
      by_cases eq : q.cell=c
      · subst c; simp [spans,activeWidth,Quad.span]
      · simp [spans,activeWidth,Quad.span,eq,Ne.symm eq]
    simp only [item,Finset.sum_add_distrib,ih,List.map_cons,List.sum_cons,pay]
    simp

private def optPay (cells : Finset ℕ) : Option Quad → ℕ
  | none => 0
  | some q => pay cells q

private theorem filter_pay {α : Type*} (cells : Finset ℕ) (xs : List α) (f : α → Option Quad) :
    ((xs.filterMap f).map (pay cells)).sum = (xs.map (fun x => optPay cells (f x))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : f x <;> simp [e,ih,optPay]

private theorem range_pay (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [←ExactQuantumFactoring.ofFn_val_range,List.map_ofFn,List.sum_ofFn]
  rfl

variable {z C m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network z P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (l : HostScatter.Layout) (mem : ℕ → ℕ) (rect : CableRows N cell edgeID portID l mem)

include rect in
private theorem cable_charge (cells : Finset ℕ) (side : Bool) :
    (((List.range l.count).filterMap (cable l mem side)).map (pay cells)).sum =
      ∑ e : N.CrossingEdge cell, if (endpointCell N cell side e).val ∈ cells then N.width e.val else 0 := by
  rw [filter_pay,rect.count,range_pay]
  symm
  apply Fintype.sum_of_injective (Packing.CableTriples.wireOrd N cell edgeID) (Packing.CableTriples.wireOrd N cell edgeID).injective
  · intro i outside
    rw [rect.unused side i outside]
    rfl
  · intro e
    change _ = optPay cells (cable l mem side (edgeID e.val).val)
    rw [rect.crossing]
    by_cases pos : 0<N.width e.val
    · simp only [ite_eq_left pos,optPay,pay,actualQuad]
    · simp [Nat.eq_zero_of_not_pos pos,optPay]

private theorem live_charge (cells : Finset ℕ) (rows : List Row) (supplied base : ℕ → ℕ) :
    ((rows.filterMap (live supplied base)).map (pay cells)).sum ≤
      (rows.map (fun r => if r.cell∈cells then r.width else 0)).sum := by
  rw [filter_pay]
  apply List.sum_le_sum
  intro r _
  unfold live
  split <;> simp [optPay,pay]

include rect in
/-- A single real cell receives only its true crossing cable ends and the occupied
intervals among the rows delivered to that cell. -/
theorem cell_active_le (c : Fin C) (supplied : ℕ → ℕ) (rows : List Row) (data : ℕ → ℕ → Bool) :
    activeWidth (spans (stream l mem supplied rows) data c.val) ≤
      (∑ e : N.CrossingEdge cell, if endpointCell N cell false e=c then N.width e.val else 0)+
      (∑ e : N.CrossingEdge cell, if endpointCell N cell true e=c then N.width e.val else 0)+
      (rows.map (fun r => if r.cell=c.val then r.width else 0)).sum := by
  have sum := count_selected {c.val} (stream l mem supplied rows) data
  simp only [Finset.sum_singleton] at sum
  rw [sum]
  simp only [stream,List.map_append,List.sum_append]
  rw [cable_charge N cell edgeID portID l mem rect {c.val} false,cable_charge N cell edgeID portID l mem rect {c.val} true]
  simp only [Finset.mem_singleton,Fin.val_inj]
  apply Nat.add_le_add_left
  simpa only [Finset.mem_singleton] using live_charge {c.val} rows supplied (fun i => mem (l.cells+2*i+1))

/-- Directly sum the actual three-pass source stream over the assigned host cells.
The private metadata rows need not occupy one interval per original site. -/
theorem active_load {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
    {dim blocks b K h m' : ℕ} {D : LengthDeclaration dim g.groups} {label : Fin g.cells → Label (dim+1) g.groups}
    {A : Type*} [Fintype A] {recv : A → Fin g.cells} {incoming : A → ℕ}
    {bits : P → ℕ} (N : Network z P bits) (cell : N.Site → Fin g.cells)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (ord : N.CrossingEdge cell ≃ Fin m')
    (l : HostScatter.Layout) (mem supplied : ℕ → ℕ) (rows : List Row) (data : ℕ → ℕ → Bool)
    (rect : CableRows N cell edgeID portID l mem)
    (installed : RowLocations rows (Fin.val : Fin g.cells → ℕ) recv incoming)
    (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming) (team : Fin (teams.r+1)) (X : ℕ)
    (pass : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256)
    (cap : ∀ pair, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) pair ≤ blocks*(h*b)) :
    let who := fun c : Fin g.cells => assigned (teams.owners+(label c D.1).val)
    assignedSum who team.val (fun c => activeWidth (spans (stream l mem supplied rows) data c.val)) ≤
      2*(1000000*X/256)+X := by
  intro who
  let selected := Finset.univ.filter (fun c : Fin g.cells => who c=team.val)
  let numeric := selected.image Fin.val
  have select (c : Fin g.cells) : c.val∈numeric ↔ who c=team.val := by
    change c.val ∈ selected.image Fin.val ↔ _
    constructor
    · intro h; obtain ⟨a,ha,e⟩ := Finset.mem_image.mp h
      exact Fin.ext e ▸ (Finset.mem_filter.mp ha).2
    · intro h; exact Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ c,h⟩,rfl⟩
  rw [TypedBatch.assigned_eq_sum]
  change (∑ c ∈ selected, activeWidth (spans (stream l mem supplied rows) data c.val)) ≤ _
  have imageSum : (∑ c ∈ numeric, activeWidth (spans (stream l mem supplied rows) data c)) =
      ∑ c ∈ selected, activeWidth (spans (stream l mem supplied rows) data c.val) :=
    Finset.sum_image (fun _ _ _ _ e => Fin.ext e)
  rw [←imageSum,count_selected]
  simp only [stream,List.map_append,List.sum_append]
  change ((((List.range l.count).filterMap (cable l mem false)).map (pay numeric)).sum +
    (((List.range l.count).filterMap (cable l mem true)).map (pay numeric)).sum) +
    ((rows.filterMap (live supplied fun c => mem (l.cells+2*c+1))).map (pay numeric)).sum ≤ _
  rw [cable_charge N cell edgeID portID l mem rect numeric false,cable_charge N cell edgeID portID l mem rect numeric true]
  simp_rw [select]
  let owner := fun u : Fin g.groups => assigned (teams.owners+u.val)
  have inc := incidence (blocks*(h*b)) D.1 (cablePair ord (crossSrc N cell) (crossDst N cell) label)
    (crossWidth N cell ∘ ord.symm) owner team.val cap
  have re (side : Bool) : (∑ e : N.CrossingEdge cell, if who (endpointCell N cell side e)=team.val then N.width e.val else 0) =
      ∑ i : Fin m', if who (endpointCell N cell side (ord.symm i))=team.val then N.width (ord.symm i).val else 0 :=
    (ord.symm.sum_comp _).symm
  rw [re false,re true]
  have ⟨del,raw⟩ := assigned_input_bounds schedule image team X pass
  apply Nat.add_le_add (inc.trans (Nat.mul_le_mul_left 2 raw))
  apply (live_charge numeric rows supplied _).trans
  have mapped := assignedSum_subitems installed.ordinal (fun i => recv (installed.ordinal i)) recv who team.val
    (fun i => (rows.get i).width) incoming (fun _ => rfl) (fun i => (installed.span i).ge)
  apply le_trans _ (mapped.trans del)
  conv_lhs => rw [←List.ofFn_get rows,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_le_sum
  intro i _
  have cellEq := installed.cell i
  change (recv (installed.ordinal i)).val=(rows.get i).cell at cellEq
  simp only [Function.comp_apply]
  rw [←cellEq]
  simp only [select,le_refl]

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorTeamCost
section
/-! # The native compression time and the bytes passed to the typed initializer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open RoutingISA SparseExterior Packing.Directory BorderVNP.Cube

/-- Each descriptor emitted in the three native passes represents at least one live bit. -/
theorem stream_positive (l : HostScatter.Layout) (mem supplied : ℕ → ℕ) (rows : List Row)
    (data : ℕ → ℕ → Bool) (c : ℕ) (s : Span) (hs : s ∈ spans (stream l mem supplied rows) data c) :
    0 < s.bits.length := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
  have h := (stream_located l mem supplied rows q (List.mem_filter.mp hq).1).1
  simpa only [Quad.span,List.length_ofFn] using h

/-- The number of positive descriptors is bounded by the number of copied bits. -/
theorem span_count (ss : List Span) (pos : ∀ s ∈ ss, 0 < s.bits.length) : ss.length ≤ activeWidth ss := by
  induction ss with
  | nil => simp [activeWidth]
  | cons s ss ih =>
    have head := pos s (by simp)
    have tail := ih (fun x hx => pos x (by simp [hx]))
    simp only [activeWidth,List.map_cons,List.sum_cons,List.length_cons] at tail ⊢
    omega

end Diagonal.ExternalSew.Fragments

namespace RoutingISA.SparseExterior

open Cube.TeamRowClock Diagonal.ExternalSew.Fragments DiagonalTallyCellReports CellPacket
open scoped Classical

/-- The sparse field before the verbatim raw report suffix. -/
def Field.prefix (f : Field) := encode f.width [] 0 f.spans

/-- The report suffix has no framing cost beyond the already emitted end marker. -/
theorem Field.bytes_eq (f : Field) : f.bytes = f.prefix ++ f.tail := by
  have go (pos : ℕ) (ss : List Span) : encode f.width f.tail pos ss = encode f.width [] pos ss ++ f.tail := by
    induction ss generalizing pos with
    | nil => simp [encode]
    | cons s ss ih => simp [encode,ih,List.append_assoc]
  exact go 0 f.spans

private theorem prefix_charge (w : ℕ) (f : Field) (ordered : Ordered f.width 0 f.spans)
    (fit : f.width < 2^w) (pos : ∀ s ∈ f.spans, 0 < s.bits.length) :
    f.prefix.length ≤ (6*(w+1))*(activeWidth f.spans+1) := by
  have h := encode_length (w:=w) [] f.spans ordered fit
  change f.prefix.length ≤ (2*w+4)*(f.spans.length+1)+2*activeWidth f.spans+0 at h
  have pay := Nat.mul_le_mul_left (2*w+4) (Nat.add_le_add_right (span_count f.spans pos) 1)
  nlinarith only [h,pay,Nat.zero_le (w*activeWidth f.spans),Nat.zero_le w]

/-- Sum of the genuine compressed supplied fields, excluding their report suffixes.
Logical lengths of omitted zero runs are only read as word-sized integers. -/
theorem team_prefix {C : ℕ} (owner : Fin C → ℕ) (team w volume : ℕ) (f : Fin C → Field)
    (ordered : ∀ c, owner c=team → Ordered (f c).width 0 (f c).spans) (fit : ∀ c, owner c=team → (f c).width < 2^w)
    (pos : ∀ c, owner c=team → ∀ s ∈ (f c).spans, 0 < s.bits.length)
    (load : assignedSum owner team (fun c => activeWidth (f c).spans) ≤ volume) :
    assignedSum owner team (fun c => (f c).prefix.length) ≤ 6*(w+1)*(volume+C) := by
  let owned := Finset.univ.filter fun c => owner c=team
  have card : owned.card ≤ C := (Finset.card_le_card (Finset.filter_subset ..)).trans_eq (by simp)
  have sum := Finset.sum_le_sum (s:=owned) fun c hc =>
    let h := (Finset.mem_filter.mp hc).2
    prefix_charge w (f c) (ordered c h) (fit c h) (pos c h)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at sum
  rw [TypedBatch.assigned_eq_sum] at load ⊢
  exact sum.trans (Nat.mul_le_mul_left _ (Nat.add_le_add load card))

/-- The actual owned order reindexes all natural-valued physical row charges. -/
theorem owned_sum {C count : ℕ} (owner : Fin C → ℕ) (team : ℕ) (order : Fin count ≃ {c : Fin C // owner c=team})
    (weight : Fin C → ℕ) :
    (∑ i : Fin count, weight (order i).val) = assignedSum owner team weight := by
  have h := report_sum owner team order id weight
  simpa only [id_eq,List.map_ofFn,List.sum_ofFn,Function.comp_def] using h

/-- The raw report suffix contains the actual public count positions and one bit
per source-indexed original use. -/
theorem team_tails {Site : Type} {C count p R H B : ℕ} (owner : Fin C → ℕ) (team : ℕ)
    (order : Fin count ≃ {c : Fin C // owner c=team}) (l : ReportLayout) (r : Fin C → ReportCell l)
    (places : Fin C → Placed Site) (number : ∀ c, (places c).reports.length=l.gadgets)
    (width : ∀ c, ∀ v ∈ (places c).reports, v.length=l.countWidth)
    (pub : assignedSum owner team (fun c => ((places c).parts.flatMap CellSparse.Packet.Source.Part.publicBuffer).length) ≤ 2^p)
    (original : ((c : {c : Fin C // owner c=team}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) :
    assignedSum owner team (fun c => (r c).tailWidth) ≤ 2^p+R*(H*B) := by
  have uses := owned_use_le owner team (fun c => (r c).bundles) original
  have counts := count_public_capacity owner team order l places number width pub
  rw [←owned_sum owner team order] at uses ⊢
  simp only [ReportCell.tailWidth,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  have paid := Nat.mul_le_mul_left count (Nat.le_add_left (l.gadgets*l.countWidth) l.gadgets)
  omega

private theorem row_charge (o : Owned) (w : ℕ) (pos : ∀ s ∈ o.field.spans, 0 < s.bits.length) :
    o.charge w ≤ 200*(w+1)*(activeWidth o.field.spans+1)+7*o.field.tail.length := by
  have rows := Nat.mul_le_mul_left (20+11*w) (Nat.add_le_add_right (span_count o.field.spans pos) 1)
  change 1+readOwned.slots+(4+((20+11*w)*(o.field.spans.length+1)+7*activeWidth o.field.spans+7*o.field.tail.length))+publish.slots ≤ _
  have read : readOwned.slots=30 := by decide
  have out : publish.slots=6 := by decide
  rw [read,out]
  nlinarith only [rows,Nat.zero_le (w*activeWidth o.field.spans),Nat.zero_le w]

/-- The instruction-level budget in `prepare_run`, with charges for the true
owned cell spans, report bits and populated row headers. -/
theorem team_prepare {C count : ℕ} (owner : Fin C → ℕ) (team w volume reports : ℕ)
    (order : Fin count ≃ {c : Fin C // owner c=team}) (f : Fin C → Field) (os : ℕ → Owned)
    (fields : ∀ i : Fin count, (os i.val).field=f (order i).val)
    (pos : ∀ c, owner c=team → ∀ s ∈ (f c).spans, 0 < s.bits.length)
    (load : assignedSum owner team (fun c => activeWidth (f c).spans) ≤ volume)
    (tail : assignedSum owner team (fun c => (f c).tail.length) ≤ reports) :
    setup.slots+(∑ i ∈ Finset.range count, (os i).charge w)+1 ≤ 40+200*(w+1)*(C+volume)+7*reports := by
  have nrows : count ≤ C :=
    (Fintype.card_fin count ▸ Fintype.card_le_of_injective (fun i => (order i).val)
      (Subtype.val_injective.comp order.injective)).trans_eq (Fintype.card_fin C)
  have hs (i : Fin count) := row_charge (os i.val) w (fields i ▸ pos (order i).val (order i).property)
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hs i)
  simp only [fields,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id,mul_one] at sum
  rw [←owned_sum owner team order] at load tail
  have both := Nat.mul_le_mul_left (200*(w+1)) (Nat.add_le_add load nrows)
  rw [Nat.add_comm volume C] at both
  have seven := Nat.mul_le_mul_left 7 tail
  rw [← Fin.sum_univ_eq_sum_range]
  have st : setup.slots ≤ 39 := by decide
  omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellTeamOperandClock
section
/-! # Exact input size of the true physically emitted tally descriptors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA DiagonalTallyMaterialize DiagonalTallyOperandArray Cube.TeamRowClock

private theorem bundle_digits (bs : List ReportBundle) (q : ReportCursor) (ext : ℕ) :
    ((bundleOperands bs q ext).map (fun o => o.digits.length)).sum = weightedCopies bs := by
  induction bs generalizing q ext with
  | nil => simp [bundleOperands,weightedCopies]
  | cons b bs ih =>
    simp [bundleOperands,weightedCopies,List.map_ofFn,Function.comp_def,ReportBundle.operand,unaryOperand,ih]

/-- Each actual unary descriptor reads exactly one bit, and each count descriptor
reads its own complete width. This counts the materializer's dereferences. -/
theorem actual_operand_sizes {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    (cellOperands cs q).length = cs.length*l.gadgets+teamWeighted cs ∧
    ((cellOperands cs q).map (fun o => o.digits.length)).sum = cs.length*(l.gadgets*l.countWidth)+teamWeighted cs := by
  induction cs generalizing q with
  | nil => simp [cellOperands,teamWeighted]
  | cons c cs ih =>
    obtain ⟨rows,digits⟩ := ih (c.after q)
    simp only [cellOperands,List.length_append,ReportCell.operands,List.map_append,List.sum_append,rows,digits,
      List.length_ofFn,bundleOperands_length,bundle_digits,List.map_ofFn,Function.comp_def,Frame.countRow,
      Frame.countDigits,List.length_reverse,ReportCell.countFrame,List.length_cons,teamWeighted,
      List.map_cons,List.sum_cons]
    simp only [List.ofFn_const,List.sum_replicate,nsmul_eq_mul,Nat.cast_id,Nat.succ_mul]
    unfold teamWeighted at rows digits
    constructor <;> omega

/-- One true physical cube record adds one descriptor and one bit dereference to
the preceding owned-cell data. Relocating its data pointers does not alter these lengths. -/
theorem materialize_charge {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (vertices : ℕ) (record : Fin vertices → Operand) (cube : ∀ j, (record j).digits.length=1)
    (pub powers : ℕ) (countFields : cs.length*(l.gadgets+l.gadgets*l.countWidth) ≤ pub)
    (use : teamWeighted cs ≤ powers) :
    let os := cellOperands cs q ++ List.ofFn record
    DiagonalTallyMaterialize.setup.slots+21*os.length+8*(os.map (fun o => o.digits.length)).sum+1 ≤
      DiagonalTallyMaterialize.setup.slots+1+21*pub+29*(powers+vertices) := by
  intro os
  obtain ⟨rows,digits⟩ := actual_operand_sizes cs q
  have one : ((List.ofFn record).map (fun o => o.digits.length)).sum = vertices := by
    simp [List.map_ofFn,Function.comp_def,cube]
  dsimp only [os]
  rw [List.length_append,rows,List.length_ofFn,List.map_append,List.sum_append,digits,one]
  rw [Nat.mul_add] at countFields
  omega

/-- Exact common constants for the ordinary global control and task-row producers.
Both scan the global cell array once. -/
theorem header_task_charge (cells : ℕ) :
    CellControlRows.setup.slots+cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots+
      (TypedTaskBuilder.setup.slots+cells*(TypedTaskBuilder.body.slots+1)+2) ≤ 512*(cells+1) := by
  have a : CellControlRows.setup.slots+1+CellControlRows.finish.slots+TypedTaskBuilder.setup.slots+2 ≤ 512 := by decide
  have b : CellControlRows.body.slots+1+(TypedTaskBuilder.body.slots+1) ≤ 512 := by decide
  have h := Nat.mul_le_mul_left cells b
  rw [Nat.mul_add] at h
  omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellTeamSupplementalClock
section
/-! # Native clock of the complete owned supplemental task preparation and calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement.Batch

open VPVNP.BurstRAM CellDispatch CellSparse CellSparse.Packet CellMacro.Generator CompactMachine

variable {w count table controls : ℕ} {Site : Type}

/-- The true task data resulting from all the preceding owned supplemental writes. -/
theorem patchedSource (m : Memory w) (owned : ℕ → Owned Site) (frame : ℕ)
    (init : ∀ i < count, Initial (owned i) table controls i m) (alloc : Allocation frame table controls count w owned)
    (i : ℕ) (hi : i < count) : (owned i).typed.cell.Stored (written m (fun j => (owned j).cell) count) := by
  have h := init i hi
  exact typed_stored m (fun j => (owned j).cell) hi (owned i).placed (owned i).geometry
    (owned i).callRow (owned i).extra rfl h.report h.prefixEnd h.stored h.mergeRoom h.original
    h.separateCount (alloc.originals i hi) (alloc.patched i hi)

/-- The actual prepass, seven-word initializer and three-word call-directory allowances,
including the probes of the words published by the initializer. -/
def nativeCharge (owned : ℕ → Owned Site) (f : Frame) (mt : Memory w) (count : ℕ) :=
  17+62*count+TypedBatch.loadDirectory.slots+TypedBatch.setup.slots+
      (∑ j ∈ Finset.range count, TypedBatch.rowCharge (fun k => (owned k).typed.cell.cost w) j)+1+
    (17+7*f.count+4*(f.ownedRows mt 0 f.count).length+
      ∑ j ∈ Finset.range count, ((owned j).typed.cell.burst w).length)

/-- The charge uses the initializer's actual source memory and the dispatch frame
read after initialization. This also applies when a native pass repoints the exterior. -/
theorem nativeCharge_of_stored (m : Memory w) (owned : ℕ → Owned Site) (description : ℕ)
    (f : Frame) (mt : Memory w) (hw : 0 < w) (stored : ∀ i < count, (owned i).typed.cell.Stored m)
    (body : ∀ i < count, ∀ j, (owned i).placed.headerWidth+(Source.boxBody ((owned i).placed.factors j)).length ≤ description) :
    nativeCharge owned f mt count ≤ 64+11*f.count+100*count+
      308*(∑ i ∈ Finset.range count, units (owned i).placed (owned i).extra w description) := by
  let q (i : ℕ) := ((owned i).typed.cell.burst w).length
  let charge (i : ℕ) := TypedBatch.rowCharge (fun k => (owned k).typed.cell.cost w) i
  have each (i : ℕ) (hi : i < count) :
      charge i+q i ≤ TypedBatch.fetch.slots+TypedBatch.publish.slots+2+308*units (owned i).placed (owned i).extra w description := by
    obtain ⟨c,_,b⟩ := limits (owned i).placed (owned i).layout (owned i).geometry (owned i).extra
      m description hw (stored i hi) (body i hi)
    have div := Nat.div_le_self (8*units (owned i).placed (owned i).extra w description) w
    change (owned i).typed.cell.cost w ≤ _ at c
    change q i ≤ _ at b
    dsimp only [charge,TypedBatch.rowCharge]
    omega
  have total := Finset.sum_le_sum (s:=Finset.range count) fun i hi => each i (Finset.mem_range.mp hi)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,←Finset.mul_sum] at total
  have length : (f.ownedRows mt 0 f.count).length ≤ f.count := (List.length_filter_le ..).trans_eq (List.length_range' ..)
  change 17+62*count+TypedBatch.loadDirectory.slots+TypedBatch.setup.slots+(∑ j ∈ Finset.range count,charge j)+1+
    (17+7*f.count+4*(f.ownedRows mt 0 f.count).length+∑ j ∈ Finset.range count,q j) ≤ _
  norm_num [TypedBatch.loadDirectory,TypedBatch.setup,TypedBatch.fetch,TypedBatch.publish,Code.block,Code.slots,
    readFrame] at total ⊢
  omega

/-- Charge the true sized bursts resulting from the exclusive supplemental tail
patches, using the source image produced by that prepass. -/
theorem nativeCharge_le (m : Memory w) (owned : ℕ → Owned Site) (description frame : ℕ)
    (f : Frame) (mt : Memory w) (hw : 0 < w) (init : ∀ i < count, Initial (owned i) table controls i m)
    (alloc : Allocation frame table controls count w owned)
    (body : ∀ i < count, ∀ j, (owned i).placed.headerWidth+(Source.boxBody ((owned i).placed.factors j)).length ≤ description) :
    nativeCharge owned f mt count ≤ 64+11*f.count+100*count+
      308*(∑ i ∈ Finset.range count, units (owned i).placed (owned i).extra w description) :=
  nativeCharge_of_stored (written m (fun j => (owned j).cell) count) owned description f mt hw
    (patchedSource m owned frame init alloc) body

/-- The true compact row order in the produced tasks charges precisely the same
sum as the all-cell filtered geometry bound. Absolute relocations do not affect lengths. -/
theorem produced_units (l : CellControlRows.Layout) (mem : ℕ → ℕ) (p : ℕ → Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List Record) (w description : ℕ) :
    (∑ i ∈ Finset.range (l.before mem l.cells),
      units (produced l mem p geom extra i).placed (produced l mem p geom extra i).extra w description) =
    Cube.TeamRowClock.assignedSum (fun c : Fin l.cells => l.owner mem c.val) l.team
      (fun c => units (p c.val) (extra c.val) w description) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact TypedTaskBuilder.sum_owned l.toLayout mem (fun c => units (p c) (extra c) w description)

end RoutingISA.CellPacket.Supplement.Batch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellTeamSignedScales
section
/-! # Absorbing true cell preparation and original unary occurrences into the team clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open TeamScales VPVNP ParseTable CellPacketGeometry

/-- In the actual degree-`n` coefficient chart the number of batch/parameter pairs
fits the replication budget of the stretched sequence. -/
theorem chart_pairs_le (k s r R : ℕ) (teams : R ≤ k+1) (rep : (k+1+s+2)^24 ≤ r) :
    R*Branch.parameterCount (2*(k+1)) k s ≤ r := by
  let n := k+1
  let M := n+s+2
  have two : 2 ≤ M := by dsimp [M]; omega
  have small : n ≤ M := by dsimp [M]; omega
  have vars : 2*n+s+1 ≤ 2*M := by dsimp [M]; omega
  have par : Branch.parameterCount (2*n) k s ≤ (2*n+s+1)*(2*n) + n^2*(2*n+s+1)^3 := by
    simpa only [Branch.parameterCount,Fintype.card_fin] using parameter_count_le (Fin (2*n)) k s
  have deg : M^2 ≤ M^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have factor : 12 ≤ M^4 := (by decide : 12 ≤ 2^4).trans (Nat.pow_le_pow_left two 4)
  have coeff : Branch.parameterCount (2*n) k s ≤ 12*M^5 := calc
    _ ≤ (2*M)*(2*M)+M^2*(2*M)^3 := par.trans (by gcongr)
    _ ≤ _ := by nlinarith only [deg]
  calc
    R*Branch.parameterCount (2*(k+1)) k s ≤ M*(12*M^5) := Nat.mul_le_mul (teams.trans small) coeff
    _ ≤ M*(M^4*M^5) := Nat.mul_le_mul_left M (Nat.mul_le_mul_right _ factor)
    _ = M^10 := by ring
    _ ≤ M^24 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ r := rep

/-- The request-count bit width in Section 11 fits the true logarithmic address
scale. This includes the final `+1` inside the binary ceiling. -/
theorem request_bits_le {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    Nat.clog 2 (r*(2*n-1)+1) ≤ logWidth r n := by
  have h : (2*n-1)+1=2*n := by omega
  have step : r*((2*n-1)+1)=r*(2*n-1)+r := by ring
  rw [h] at step
  have rep : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  rw [rep]
  apply Nat.clog_mono_right
  rw [Nat.mul_comm (2*n)]
  omega

/-- The global number of potential expanded power positions is paid by one
logarithmic factor times the true batch length. -/
theorem chart_power_le (k s r R : ℕ) (hr : 1 ≤ r) (teams : R ≤ k+1) (rep : (k+1+s+2)^24 ≤ r) :
    R*(Branch.parameterCount (2*(k+1)) k s*Nat.clog 2 (r*(2*(k+1)-1)+1)) ≤ r*logWidth r (k+1) := by
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul (chart_pairs_le k s r R teams rep) (request_bits_le (by omega) hr)

/-- Summing the native prepared-call and report allowances from the physical
geometry, ownership, incoming bits and power-slot bounds. -/
theorem signed_cell_charge {p d w X R H B global localCount U prep reports : ℕ}
    (fit : global ≤ 2^p) (localFit : localCount ≤ global)
    (units : U ≤ 2*(w+1)*(2^p+2^d)+18*(w+1)*X+3*X+2*(1000000*X/256)+R*(H*B))
    (prepared : prep ≤ 64+11*global+100*localCount+308*U)
    (occurrence : reports ≤ 54+79*localCount+105*2^p+516*X+131*(R*(H*B))) :
    prep+reports ≤ 1200*((w+1)*(2^p+2^d)) + 700000000*((w+1)*X) + 439*(R*(H*B)) := by
  have big := Nat.div_le_self (1000000*X) 256
  have pub : 2^p ≤ (w+1)*(2^p+2^d) := (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ (by omega))
  have one := Nat.one_le_two_pow (n:=p)
  have live : X ≤ (w+1)*X := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.mul_assoc 2] at units
  rw [Nat.mul_assoc 18] at units
  omega

/-- Charge fixed multiples of the public geometry work, the live exterior bits and
the original parameter positions to the true logarithmic team scale. -/
theorem cell_scale (publicFactor liveFactor useFactor : ℕ) (p d k u b w a D n r R : ℕ) (α ξ A L : ℝ)
    (hL : 0 ≤ L) (hn : 1 ≤ n) (hr : 1 ≤ r) (hξ : ξ ≤ 1) (hD : 1 ≤ D)
    (bw : 1 ≤ b) (ww : 1 ≤ w)
    (geo : (GeometryAdviceRate.ticks k u (Total p d) b w : ℝ) ≤ A*publicWork a α r n R)
    (words : (w:ℝ)+1 ≤ L*(logWidth r n:ℝ)^D)
    (positions : ℕ) (origin : positions ≤ r*logWidth r n) (cost : ℕ)
    (physical : cost ≤ publicFactor*((w+1)*(2^p+2^d)) + liveFactor*((w+1)*exterior ξ r n) + useFactor*positions) :
    (cost : ℝ) ≤ publicFactor*A*publicWork a α r n R+(liveFactor*L+useFactor)*localWork a D α ξ r n R := by
  let X : ℝ := exterior ξ r n
  let scale : ℝ := (logWidth r n:ℝ)^D
  have geot := TypedBatch.geometry_words_le_ticks p d k u b w bw ww
  have g : (((w+1)*(2^p+2^d):ℕ):ℝ) ≤ A*publicWork a α r n R :=
    (by exact_mod_cast geot : (((w+1)*(2^p+2^d):ℕ):ℝ) ≤ (GeometryAdviceRate.ticks k u (Total p d) b w:ℝ)).trans geo
  have xp : 0 ≤ X := by dsimp [X]; positivity
  have npos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have oneWidth : 1 ≤ width n (1-ξ) :=
    Nat.le_floor (by simpa using Real.one_le_rpow npos (sub_nonneg.mpr hξ))
  have rx : (r:ℝ) ≤ X := by
    dsimp only [X]
    exact_mod_cast (Nat.le_mul_of_pos_right r oneWidth : r ≤ exterior ξ r n)
  have logs : 1 ≤ (logWidth r n:ℝ) := by exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1
  have pow : (logWidth r n:ℝ) ≤ scale := by simpa only [pow_one] using pow_le_pow_right₀ logs hD
  have locBound : X*scale ≤ localWork a D α ξ r n R := by
    unfold localWork
    change X*scale ≤ (X+((Routing.labelCount a α n:ℝ)+R)^10)*scale
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by dsimp [scale]; positivity)
  have charged : ((w:ℝ)+1)*X ≤ L*localWork a D α ξ r n R := calc
    _ ≤ (L*scale)*X := mul_le_mul_of_nonneg_right words xp
    _ = L*(X*scale) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left locBound hL
  have use : (positions:ℝ) ≤ localWork a D α ξ r n R := calc
    _ ≤ (r:ℝ)*(logWidth r n:ℝ) := by exact_mod_cast origin
    _ ≤ X*scale := mul_le_mul rx pow (by positivity) xp
    _ ≤ _ := locBound
  have h : (cost:ℝ) ≤ publicFactor*(((w+1)*(2^p+2^d):ℕ):ℝ)+liveFactor*(((w:ℝ)+1)*X)+useFactor*positions := by
    dsimp only [X]; exact_mod_cast physical
  have pbound := mul_le_mul_of_nonneg_left g (show 0 ≤ (publicFactor:ℝ) by positivity)
  have lbound := mul_le_mul_of_nonneg_left charged (show 0 ≤ (liveFactor:ℝ) by positivity)
  have ubound := mul_le_mul_of_nonneg_left use (show 0 ≤ (useFactor:ℝ) by positivity)
  linarith only [h,pbound,lbound,ubound]

/-- Applying the public geometry allowance and the logarithmic word-width bound to
the signed native cell clocks at the rounded exterior scale. -/
theorem signed_cell_scale (p d k u b w a D n r R : ℕ) (α ξ A L : ℝ)
    (hL : 0 ≤ L) (hn : 1 ≤ n) (hr : 1 ≤ r) (hξ : ξ ≤ 1) (hD : 1 ≤ D)
    (bw : 1 ≤ b) (ww : 1 ≤ w)
    (geo : (GeometryAdviceRate.ticks k u (Total p d) b w : ℝ) ≤ A*publicWork a α r n R)
    (words : (w:ℝ)+1 ≤ L*(logWidth r n:ℝ)^D)
    (positions : ℕ) (origin : positions ≤ r*logWidth r n) (cost : ℕ)
    (physical : cost ≤ 1200*((w+1)*(2^p+2^d)) + 700000000*((w+1)*exterior ξ r n) + 439*positions) :
    (cost : ℝ) ≤ 1200*A*publicWork a α r n R+(700000000*L+439)*localWork a D α ξ r n R := by
  simpa using cell_scale 1200 700000000 439 p d k u b w a D n r R α ξ A L hL hn hr hξ hD bw ww
    geo words positions origin cost physical
end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedRoutingTeamAgreement
section


/-! # Agreement of the positive delivery directories reconstructed on different teams

The current-team RAM can contain arbitrary unrelated words. Only actual
occupied private/live placement keys are relevant to the populated directory.
Their owners and within-cell offsets come from the same numbered network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory



/-- The original processor, field, source offset and width of a candidate are
independent of the RAM values read by the placement tables. -/
private theorem source_parts (d : Layout) (p l p' l' : ℕ → ℕ × ℕ) (i : ℕ) :
    let a := d.row p l i
    let b := d.row p' l' i
    (a.team,a.processor,a.field,a.offset,a.width) = (b.team,b.processor,b.field,b.offset,b.width) := by
  simp only [Layout.row]
  split <;> rfl

/-- The ordered compact row lists agree as soon as all genuine destination
keys agree, including runs where unused final-slice reads differ. -/
theorem Layout.directory_congr_keys (d : Layout) (p l p' l' : ℕ → ℕ × ℕ) (bounds : d.DestinationBounds)
    (keys : ∀ k, d.keyPlacement p l k = d.keyPlacement p' l' k) :
    d.directory p l = d.directory p' l' := by
  let z : ℕ → ℕ × ℕ := fun _ => (0,0)
  let positive (i : ℕ) := decide (0 < (d.row z z i).width)
  have same (pp lp : ℕ → ℕ × ℕ) : (fun (r : Row) => decide (0 < r.width)) ∘ d.row pp lp = positive := by
    funext j
    exact congrArg (fun w => decide (0<w)) (width_eq d pp lp j)
  simp only [Layout.directory,List.filter_map,same]
  apply List.map_congr_left
  intro i hi
  obtain ⟨range,h⟩ := List.mem_filter.mp hi
  have inRange := List.mem_range.mp range
  have nonzero : 0 < (d.row z z i).width := of_decide_eq_true h
  obtain ⟨k,_,occ⟩ := slot_exists d bounds ⟨i,inRange⟩ 0 nonzero
  obtain ⟨hc,hs⟩ := occ p l
  obtain ⟨hc',hs'⟩ := occ p' l'
  have cell : (d.row p l i).cell = (d.row p' l' i).cell := hc.trans ((congrArg Prod.fst (keys k.1)).trans hc'.symm)
  have slot : (d.row p l i).slot = (d.row p' l' i).slot := by
    simpa only [Nat.add_zero] using hs.trans ((congrArg (fun v : ℕ × ℕ => v.2+k.2.val) (keys k.1)).trans hs'.symm)
  have src := source_parts d p l p' l' i
  generalize d.row p l i = a at src cell slot ⊢
  generalize d.row p' l' i = b at src cell slot ⊢
  cases a
  cases b
  simpa only [Row.mk.injEq,Prod.mk.injEq] using
    (show _ from by simp only [Prod.mk.injEq] at src; exact ⟨src.1,src.2.1,src.2.2.1,src.2.2.2.1,cell,slot,src.2.2.2.2⟩)

end Packing.Directory

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA VPVNP.BurstRAM
open scoped Classical

variable {D s m n C d k w W : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {σ : Type*} [Fintype σ]

/-- Two actual private placement returns yield the same seven-word directory
at the same selected external network, irrespective of their physical origins. -/
theorem common_directory (dir : Directory.Layout) (bounds : dir.DestinationBounds)
    (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n C d k w σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (width : ∀ i, bits (live i) = dir.block) (gap : ℕ) (head origin : Bool → ℕ) (before after : Bool → ℕ → ℕ)
    (image : ∀ i, Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x (origin i) (before i))
    (run : ∀ i, (privateLayout (head i) (origin i) m C dir.entries dir.description gap).Image
      (before i) dir.entries (after i))
    (room : ∀ i, (privateLayout (head i) (origin i) m C dir.entries dir.description gap).Fits W (before i)) :
    let p i := Directory.ISA.placement (after i) (bases (origin i) m C dir.entries).privatePairs
    let l i := Directory.ISA.placement (after i) (bases (origin i) m C dir.entries).livePairs
    dir.directory (p false) (l false) = dir.directory (p true) (l true) := by
  intro p l
  let place (i : Bool) := (image i).networkPlacement N cell aux siteID edgeID portID F net code fit dir original live
    width (head i) (origin i) gap (before i) (after i) (run i) (room i)
  exact dir.directory_congr_keys (p false) (l false) (p true) (l true) bounds
    (fun a => ((place false).entry a).trans ((place true).entry a).symm)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0384ba
section


-- SOURCE OAI.Computability.BorderVNP.CellTeamPreparedPaths
section
/-! # Live operand words and charged histories through the native private-cell stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement.Batch

open VPVNP.BurstRAM CellDispatch CompactMachine

variable {w count : ℕ} {Site : Type}

/-- The typed-task producer writes only its compact rows, the global call owner
column and its returned row count. -/
theorem task_published_outside (l : TypedTaskBuilder.Layout) (m : ℕ → ℕ) (a : ℕ) (clear : ¬ l.outputAt a) :
    l.published m a = m a := by
  have frame : a ≠ l.frame+90 := fun h => clear (.inr (.inr h))
  rw [TypedTaskBuilder.Layout.published,Function.update_of_ne frame,l.image_outside m l.cells le_rfl a clear]

/-- Read back any genuine live descriptor, reference, source field or guessed bit
that lies outside all three mutation regions. This holds for every private signed
call outcome and includes every intermediate store of the packet preparation. -/
theorem preserved_after_calls {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (l : TypedTaskBuilder.Layout) (m m₁ : Memory w) (owned : ℕ → Owned Site)
    (published : readings m₁=l.published (readings m)) (a : ℕ) (clear : ¬ l.outputAt a)
    (outside : ∀ i < count, (owned i).cell.Outside a ∧ (owned i).typed.Outside w a) :
    let patched := written m₁ (fun i => (owned i).cell) count
    let mt := TypedBatch.written patched (fun i => (owned i).typed) count
    (pub 0).val+15 < 2^w →
    (Frame.ofMemory pub mt).base+3*(Frame.ofMemory pub mt).count ≤ 2^w →
    ∀ {s es t mf}, Runs pub mac callOwnedCells s mt es t mf → mf a=m a := by
  intro patched mt frame room s es t mf run
  obtain ⟨_,_,_,_,_,done⟩ := directory_decode frame room run
  rw [done]
  have typed : mt a=patched a :=
    TypedBatch.preserve patched (fun i => (owned i).typed) (i:=0) (Nat.zero_le count) a
      (fun i _ hi => (outside i hi).2)
  have patch : patched a=m₁ a :=
    preserve m₁ (fun i => (owned i).cell) (i:=0) (Nat.zero_le count) a (fun i _ hi => (outside i hi).1)
  rw [typed,patch]
  apply Fin.ext
  change readings m₁ a=readings m a
  rw [published,task_published_outside l _ a clear]

/-- Accepted histories of the combined supplemental prepass, real typed initializer
and signed directory calls fit the actual accumulated sparse charge. The private
tape clock and probe width apply separately to every instruction. -/
theorem within_prepared {table controls n : ℕ} {pub : Arg → Word w}
    (routines : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (owned : ℕ → Owned Site)
    (cells : ℕ → CellInput) (frame : (pub 0).val+92 < 2^w) (pointer : readings m ((pub 0).val+92)+11 < 2^w)
    (width : readings m ((pub 0).val+30)=w) (len : readings m ((pub 0).val+90)=count)
    (base : readings m ((pub 0).val+89)=table) (ctrl : readings m (readings m ((pub 0).val+92)+11)=controls)
    (taskFit : table+7*count ≤ 2^w) (controlFit : controls+4*count ≤ 2^w)
    (init : ∀ i < count, Initial (owned i) table controls i m)
    (alloc : Allocation (pub 0).val table controls count w owned) :
    let rows := fun i => (owned i).typed
    let patched := written m (fun i => (owned i).cell) count
    let mt := TypedBatch.written patched rows count
    let f := Frame.ofMemory pub patched
    let mac := install TypedBatch.cellDriver n routines
    TypedBatch.PlacedRows pub patched rows count n cells → TypedBatch.ControlLayout pub patched rows count →
    f.base+3*f.count ≤ 2^w →
    ∀ bits es, TeamRAM.execute ((prepareArguments.seq callOwnedCells).program.fetch pub mac) ⟨0,s⟩ m bits = some es →
      TeamContraction.Within (nativeCharge owned f mt count) (TeamScales.width n (1/2)) (n^25) es := by
  intro rows patched mt f mac placed control space bits es returned
  obtain ⟨pre,t,prep,cost,flags,_⟩ := prepareArguments_run (pub:=pub) (mac:=mac) s m owned frame pointer width len
    base ctrl taskFit controlFit init alloc
  have ff : Frame.ofMemory pub mt=f := control.survives.1
  have fit : (Frame.ofMemory pub mt).base+3*(Frame.ofMemory pub mt).count ≤ 2^w := ff ▸ space
  have mem := ((CompactBatch.mem_prepared_iff_of (by decide) (by decide) prep
    (mem_choices TypedBatch.cellDriver n routines) (by omega) fit).mp returned).1
  rw [ff] at mem
  obtain ⟨post,hpost,rfl⟩ := Finset.mem_map.mp mem
  have bounded := TypedBatch.directory_within TypedBatch.cellDriver routines placed alloc.typed
    (fun i hi => (init i hi).typedRoom.2) control post hpost
  have ordinary (e : TeamRAM.Event w) (he : e ∈ pre) : e.action.extra ≤ TeamScales.width n (1/2) ∧ e.choices.length ≤ n^25 := by
    have zero := prep.deterministic_extra (by decide) e he
    rw [(flags e he).1]
    exact ⟨by omega,Nat.zero_le _⟩
  change TeamContraction.Within _ _ _ (pre++post)
  refine ⟨?_,fun e he => (List.mem_append.mp he).elim (fun hp => (ordinary e hp).1) (bounded.length e),
    fun e he => (List.mem_append.mp he).elim (fun hp => (ordinary e hp).2) (bounded.choices e)⟩
  rw [VPVNP.RAMBuckets.cost_append]
  exact Nat.add_le_add cost bounded.cost

end RoutingISA.CellPacket.Supplement.Batch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorSupplementalCost
section
/-! # Charging the supplemental initializer after native exterior compression -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellPacket CellSparse Cube.TeamRowClock

variable {Site : Type} {w : ℕ}

/-- The cell placement used by the initializer after the sparse pass publishes
the address and length of its encoded field. -/
def Owned.placed (o : Owned) (l : Layout) (p : Placed Site) : Placed Site :=
  { p with externalBase := o.dest l, external := o.field.bytes }

/-- Updating the exterior preserves the typed public and original-site parts. -/
theorem Owned.placed_parts (o : Owned) (l : Layout) (p : Placed Site) :
    (o.placed l p).parts = p.parts := rfl

/-- The compressed placements still describe the cells in the live geometry sort. -/
theorem supplemental_shape {S : Type} {C : ℕ} {D : CellPacketGeometry.SiteWords.Directory S Site C}
    (l : Layout) (o : Fin C → Owned) (p : Fin C → Placed Site) (shape : TypedBatch.SourceShape p D) :
    TypedBatch.SourceShape (fun c => (o c).placed l (p c)) D :=
  ⟨shape.privateWires,shape.boxes,shape.records,shape.reports⟩

/-- The supplemental task in the same compact slot after publishing its sparse field. -/
def Owned.supplemental (o : Owned) (l : Layout) (src : Supplement.Batch.Owned Site) :
    Supplement.Batch.Owned Site :=
  { src with placed := o.placed l src.placed }

/-- Its seven-word initializer is exactly the task whose row and sources were
established by the native sparse writer. -/
theorem Owned.supplemental_typed (o : Owned) (l : Layout) (src : Supplement.Batch.Owned Site) :
    (o.supplemental l src).typed = o.typed l src.typed := rfl

/-- The compact ordinal selects both the true original supplemental task and
the exterior encoded for its global cell. -/
noncomputable def supplementalRow (l : CellControlRows.Layout) (mem : ℕ → ℕ) (sl : Layout)
    (cells : ℕ → Owned) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (i : ℕ) : Supplement.Batch.Owned Site :=
  (cells (TypedTaskBuilder.globalCell l.toLayout mem i)).supplemental sl
    (Supplement.Batch.produced l mem p geom extra i)

/-- Read the compact task row, encoded bytes, and original chunk sources from the
native sparse pass's output. The prepass only supplies the old row and its geometry. -/
theorem produced_stored_after (l : CellControlRows.Layout) (mem : ℕ → ℕ) (sl : Layout)
    (cells : ℕ → Owned) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (before after : Memory w) (i : ℕ) (hi : i < sl.count) :
    let owned := fun j => cells (TypedTaskBuilder.globalCell l.toLayout mem j)
    let tasks := fun j => (Supplement.Batch.produced l mem p geom extra j).typed
    readings after = written sl owned (readings before) sl.count →
      Protected sl owned tasks →
      (tasks i).Stored before sl.tasks i →
      WordsAt (readings before) (tasks i).cell.descriptorBase (descriptors (tasks i).cell.chunks) →
      (∀ c ∈ (tasks i).cell.chunks, c.Stored (readings before)) →
      let task := (supplementalRow l mem sl cells p geom extra i).typed
      task.Stored after sl.tasks i ∧ task.cell.Stored after := by
  intro owned tasks post safe row desc chunks
  exact stored_after sl owned tasks before after post safe i hi row desc chunks

/-- Sum the compressed task units in their physical row order. Relocation of the
descriptor, scratch, and burst addresses does not affect the global cell charge. -/
theorem produced_units (l : CellControlRows.Layout) (mem : ℕ → ℕ) (sl : Layout)
    (cells : ℕ → Owned) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (w description : ℕ) :
    let rows := supplementalRow l mem sl cells p geom extra
    (∑ i ∈ Finset.range (l.before mem l.cells), Supplement.units (rows i).placed (rows i).extra w description) =
      assignedSum (fun c : Fin l.cells => l.owner mem c.val) l.team
        (fun c => Supplement.units ((cells c.val).placed sl (p c.val)) (extra c.val) w description) := by
  intro rows
  rw [←Fin.sum_univ_eq_sum_range]
  exact TypedTaskBuilder.sum_owned l.toLayout mem
    (fun c => Supplement.units ((cells c).placed sl (p c)) (extra c) w description)

/-- Bound the supplemental prepass, typed initializer, and dispatch using the
stored sources of the compressed cells and the exact global owner-indexed sum. -/
theorem produced_nativeCharge_le (l : CellControlRows.Layout) (mem : ℕ → ℕ) (sl : Layout)
    (cells : ℕ → Owned) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (description : ℕ) (f : CellDispatch.Frame) (m mt : Memory w) (hw : 0<w)
    (stored : ∀ i < l.before mem l.cells, (supplementalRow l mem sl cells p geom extra i).typed.cell.Stored m)
    (body : ∀ c < l.cells, l.owner mem c=l.team → ∀ j,
      (p c).headerWidth+(Packet.Source.boxBody ((p c).factors j)).length ≤ description) :
    Supplement.Batch.nativeCharge (supplementalRow l mem sl cells p geom extra) f mt (l.before mem l.cells) ≤
      64+11*f.count+100*(l.before mem l.cells)+308*(assignedSum (fun c : Fin l.cells => l.owner mem c.val) l.team
        (fun c => Supplement.units ((cells c.val).placed sl (p c.val)) (extra c.val) w description)) := by
  rw [←produced_units l mem sl cells p geom extra w description]
  apply Supplement.Batch.nativeCharge_of_stored m _ description f mt hw stored
  intro i hi
  obtain ⟨hc,ho,_⟩ := TypedTaskBuilder.global_spec l.toLayout mem hi
  exact body _ hc ho

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorProducedCharge
section
/-! # Native charge for the produced tasks with compressed exterior inputs

The seven-word row producer uses global cell ordinals in the physical owner
table. Its cost can therefore be summed in the same cell order as the
group-schedule geometry and delivery bounds. Each compressed field contributes
its encoded prefix and its actual count and individual-use suffix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open BorderVNP.Cube Cube.Physical Cube.TeamRowClock Crossing Packing.CellAddresses
open CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacketGeometry
open DiagonalTallyCellReports VPVNP.BurstRAM

private theorem assigned_cell_count {n m : ℕ} (same : n=m) (owner cost : ℕ → ℕ) (team : ℕ) :
    assignedSum (fun c : Fin n => owner c.val) team (fun c => cost c.val) =
      assignedSum (fun c : Fin m => owner c.val) team (fun c => cost c.val) := by
  subst m
  rfl

/-- Bound the native initializer and call-directory charges of the actual
compacted rows using the two geometry sorts, the scheduled deliveries, the
encoded supplied prefixes, and the original per-use power slots. -/
theorem prepared_nativeCharge_le {Site E I A : Type} [Fintype A] {s dim blocks b K h : ℕ}
    {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
    {D : LengthDeclaration dim g.groups} {label : Fin g.cells → Label (dim+1) g.groups}
    {recv : A → Fin g.cells} {incoming : A → ℕ}
    (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (X w description : ℕ) (hw : 0 < w) (positive : 1 ≤ description)
    (pass : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256)
    (l : CellControlRows.Layout) (mem : ℕ → ℕ) (sl : Layout) (cells : ℕ → Owned)
    (places : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (cellCount : l.cells=g.cells) (teamId : l.team=team.val)
    (T : LiveWords.Template E I Site s (g.cells+1)) (site : Fin s → Fin (g.cells+1)) (arg : E → ℕ)
    (fields : Fin s → I → ℕ)
    (shape : TypedBatch.SourceFootprint (fun c => places c.val) (T.directory site arg fields))
    (p d : ℕ) (pf : (g.cells+1)+T.atoms.length+(g.cells+1) ≤ 2^p)
    (df : (g.cells+1)+(Schema.coords T.chunkLabels.length).length+(g.cells+1) ≤ 2^d)
    (rl : ReportLayout) (r : Fin g.cells → ReportCell rl) (cursor : Fin g.cells → LocalReportCursor)
    (bundleBase : Fin g.cells → ℕ) (memory : Fin g.cells → ℕ → ℕ)
    (rc : ∀ c : Fin g.cells, (places c.val).reports.length=rl.gadgets)
    (digits : ∀ c : Fin g.cells, ∀ v ∈ (places c.val).reports, v.length=rl.countWidth)
    (tail : ∀ c : Fin g.cells, assigned (teams.owners+(label c D.1).val)=team.val → (cells c.val).field.tail.length=(r c).tailWidth)
    (hidden : BitDelivery (fun j : (c : Fin g.cells) × Fin ((places c.val).boxes.filterMap Sum.getRight?).length => j.1)
      (fun _ => description) recv incoming)
    (bundles : BitDelivery (fun j : (c : Fin g.cells) × Fin (r c).bundles.length => j.1)
      (fun _ => description) recv incoming)
    (f : CellDispatch.Frame) (m mt : Memory w)
    (stored : ∀ i < l.before mem l.cells, (supplementalRow l mem sl cells places geom extra i).typed.cell.Stored m)
    (body : ∀ c < l.cells, l.owner mem c=l.team → ∀ j,
      (places c).headerWidth+(boxBody ((places c).factors j)).length ≤ description)
    (limit R H B : ℕ) :
    let owner := fun c : Fin g.cells => assigned (teams.owners+(label c D.1).val)
    (∀ c : Fin g.cells, l.owner mem c.val=owner c) →
    assignedSum owner team.val (fun c => (cells c.val).field.prefix.length) ≤ limit →
    (∀ c, owner c=team.val → extra c.val=bindingRows (r c).bundles (cursor c)) →
    (∀ c, owner c=team.val → bundleInputs w rl description (r c).bundles (cursor c) (bundleBase c) (memory c)) →
    (((c : {c : Fin g.cells // owner c=team.val}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) →
    Supplement.Batch.nativeCharge (supplementalRow l mem sl cells places geom extra) f mt (l.before mem l.cells) ≤
      64+11*f.count+100*(l.before mem l.cells)+
        308*(2*(w+1)*(2^p+2^d)+18*(w+1)*X+2*X+limit+R*(H*B)) := by
  intro owner owners supplied bindings input original
  let compact (c : Fin g.cells) := (cells c.val).placed sl (places c.val)
  have exterior (c : Fin g.cells) (hc : owner c=team.val) : (compact c).external.length =
      (cells c.val).field.prefix.length+(r c).tailWidth := by
    change (cells c.val).field.bytes.length = _
    rw [Field.bytes_eq,List.length_append,tail c hc]
  have shapes := TypedBatch.real_geometry_counts_of_footprint T site arg fields places shape pf df
  have units := TypedBatch.prepared_by_width schedule image team X w description positive pass
    compact p d shapes rl r cursor bundleBase memory rc digits (fun c => (cells c.val).field.prefix.length)
    limit exterior hidden bundles R H B supplied input original
  let cost (c : ℕ) := Supplement.units ((cells c).placed sl (places c)) (extra c) w description
  have paid : assignedSum (fun c : Fin l.cells => l.owner mem c.val) l.team (fun c => cost c.val) ≤
      2*(w+1)*(2^p+2^d)+18*(w+1)*X+2*X+limit+R*(H*B) := by
    rw [assigned_cell_count cellCount (l.owner mem) cost,teamId,show (fun c : Fin g.cells => l.owner mem c.val)=owner
      from funext owners]
    apply le_trans _ units
    rw [TypedBatch.assigned_eq_sum,TypedBatch.assigned_eq_sum]
    apply Finset.sum_le_sum
    intro c hc
    change Supplement.units (compact c) (extra c.val) w description ≤ _
    rw [bindings c (Finset.mem_filter.mp hc).2]
  have native := produced_nativeCharge_le l mem sl cells places geom extra description f m mt hw stored body
  exact native.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 308 paid) _)

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorSignedScales
section
/-! # The rounded team clock for the physical sparse argument path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open TeamScales VPVNP CellPacketGeometry

/-- Sum the actual prepared-call, sparse exterior and occurrence allowances.
Each coefficient is independent of the stretched batch length and the team. -/
theorem sparse_cell_charge {p d w X R H B global localCount units prefixSize prepared compression reports : ℕ}
    (fit : global ≤ 2^p) (localFit : localCount ≤ global)
    (encoded : prefixSize ≤ 6*(w+1)*(2*(1000000*X/256)+X+global))
    (mass : units ≤ 2*(w+1)*(2^p+2^d)+18*(w+1)*X+2*X+prefixSize+R*(H*B))
    (typed : prepared ≤ 64+11*global+100*localCount+308*units)
    (sparse : compression ≤ 40+200*(w+1)*(global+(2*(1000000*X/256)+X))+7*(2^p+R*(H*B)))
    (occurrence : reports ≤ 54+79*localCount+105*2^p+516*X+131*(R*(H*B))) :
    prepared+compression+reports ≤ 5000*((w+1)*(2^p+2^d))+700000000*((w+1)*X)+500*(R*(H*B)) := by
  let G := (w+1)*(2^p+2^d)
  let L := (w+1)*X
  have pub : 2^p ≤ G := (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ (by omega))
  have one : 1 ≤ 2^p := Nat.one_le_two_pow
  have live : X ≤ L := Nat.le_mul_of_pos_left _ (by omega)
  have geo : (w+1)*global ≤ G := Nat.mul_le_mul_left _ (fit.trans (Nat.le_add_right ..))
  have div : 1000000*X/256 ≤ 4000*X := by omega
  have volume : (w+1)*(2*(1000000*X/256)+X) ≤ 8001*L :=
    (Nat.mul_le_mul_left (w+1) (show 2*(1000000*X/256)+X ≤ 8001*X by omega)).trans_eq (by dsimp only [L]; ring)
  rw [Nat.mul_assoc,Nat.mul_add] at encoded
  rw [Nat.mul_assoc 200,Nat.mul_add (w+1),Nat.mul_add 7] at sparse
  rw [Nat.mul_assoc 2,Nat.mul_assoc 18] at mass
  change units ≤ 2*G+18*L+2*X+prefixSize+R*(H*B) at mass
  change prepared+compression+reports ≤ 5000*G+700000000*L+500*(R*(H*B))
  omega

/-- Apply the real geometry and word-size allowances to the actual RLE schedule. -/
theorem sparse_cell_scale (p d k u b w a D n r R : ℕ) (α ξ A L : ℝ)
    (hL : 0 ≤ L) (hn : 1 ≤ n) (hr : 1 ≤ r) (hξ : ξ ≤ 1) (hD : 1 ≤ D) (bw : 1 ≤ b) (ww : 1 ≤ w)
    (geo : (GeometryAdviceRate.ticks k u (Total p d) b w : ℝ) ≤ A*publicWork a α r n R)
    (words : (w:ℝ)+1 ≤ L*(logWidth r n:ℝ)^D)
    (positions : ℕ) (origin : positions ≤ r*logWidth r n) (cost : ℕ)
    (physical : cost ≤ 5000*((w+1)*(2^p+2^d)) + 700000000*((w+1)*exterior ξ r n) + 500*positions) :
    (cost : ℝ) ≤ 5000*A*publicWork a α r n R+(700000000*L+500)*localWork a D α ξ r n R := by
  simpa using cell_scale 5000 700000000 500 p d k u b w a D n r R α ξ A L hL hn hr hξ hD bw ww
    geo words positions origin cost physical

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedNativeDemandRows
section


/-! # Native delivery rows determined by the sewn history before any team runs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Directory Directory.PrivateBank
open scoped Classical

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)

/-- The private descriptor prefix follows genuine supplied slots and the report gap.
Live destinations use the original supplied-port row ordinal. -/
noncomputable def destination (k : dir.DestinationKey) : Fin C × ℕ :=
  let sc := Sum.elim (fun x : SuppliedWord N cell => x.1) (id : Fin C → Fin C)
  let sw := Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap)
  let si := PrivateBank.reserveID (C:=C) (suppliedID N cell edgeID portID)
  let owner := Sum.elim sc (cell ∘ old)
  let widths := Sum.elim sw (fun _ : Fin dir.entries => dir.description)
  let key := Sum.elim Sum.inr (fun u => Sum.inl (Sum.inl (suppliedPort N cell (live u)))) k
  (owner key,DataSlabs.base owner (PrivateBank.numbered si) widths key)

def pair {I : Type} (f : I → Fin C × ℕ) (i : I) := ((f i).1.val,(f i).2)

local notation "coords" => destination N cell edgeID portID dir old live gap
/-- Fully defined address table, with zero in inaccessible private slots. -/
noncomputable def privatePair (j : ℕ) : ℕ × ℕ := if h : j < dir.entries then pair coords (.inl ⟨j,h⟩) else (0,0)
/-- Fully defined team-major address table for live grouped words. -/
noncomputable def livePair (j : ℕ) : ℕ × ℕ :=
  if h : j < dir.teams*dir.sites then pair coords (.inr (finProdFinEquiv.symm ⟨j,h⟩)) else (0,0)

local notation "pp" => privatePair N cell edgeID portID dir old live gap
local notation "lp" => livePair N cell edgeID portID dir old live gap

theorem keyPair (k : dir.DestinationKey) : dir.keyPlacement pp lp k = pair coords k := by
  cases k with
  | inl j => exact dite_eq_left j.isLt
  | inr p =>
    have val : (finProdFinEquiv p).val = p.1.val*dir.sites+p.2.val := by
      simp only [finProdFinEquiv_apply_val]; ring
    change lp (p.1.val*dir.sites+p.2.val) = _
    rw [←val]
    simp only [livePair,dite_eq_left (finProdFinEquiv p).isLt,Fin.eta,Equiv.symm_apply_apply]

/-- The complete positive-length seven-word directory determined by the sewn network. -/
noncomputable def rows := dir.directory pp lp

/-- Any real invocation that returns on this history emits this very directory,
including the source offsets and the absolute destination slots. -/
theorem rows_eq_native {s d k w word : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (F : Fields s ne np C d k w σ) (x : σ → Bool) (head origin : ℕ) (before after : ℕ → ℕ)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (bounds : dir.DestinationBounds) (width : ∀ p, bits (live p) = dir.block)
    (img : Image F (siteID ∘ old) (portID ∘ live ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout head origin ne C dir.entries dir.description gap).Image before dir.entries after)
    (room : (privateLayout head origin ne C dir.entries dir.description gap).Fits word before) :
    rows N cell edgeID portID dir old live gap = dir.directory
      (ISA.placement after (bases origin ne C dir.entries).privatePairs)
      (ISA.placement after (bases origin ne C dir.entries).livePairs) := by
  let image := img.networkPlacement N cell aux siteID edgeID portID F net code fit dir old live width
    head origin gap before after run room
  apply dir.directory_congr_keys _ _ _ _ bounds
  intro k
  refine (keyPair N cell edgeID portID dir old live gap k).trans ?_
  cases k with
  | inl j => exact (image.entry (.inl j)).symm
  | inr p => exact (image.entry (.inr p)).symm

local notation "rows₀" => rows N cell edgeID portID dir old live gap

theorem positive_width (i : Fin (rows₀).length) : 0 < rows₀[i.val].width := by
  have h : rows₀[i.val] ∈ rows₀ := List.getElem_mem i.isLt
  exact of_decide_eq_true (List.mem_filter.mp h).2

/-- The native cell ordinal for each occupied delivery. -/
noncomputable def receiver (bounds : dir.DestinationBounds) (i : Fin (rows₀).length) : Fin C :=
  let lane : dir.PopulatedBit pp lp := ⟨i,0,positive_width N cell edgeID portID dir old live gap i⟩
  (coords (dir.destinationKey pp lp bounds (dir.rawBit pp lp lane)).1).1

/-- Every typed receiver is precisely the cell on the published seven-word row. -/
theorem receiver_val (bounds : dir.DestinationBounds) (i : Fin (rows₀).length) :
    (receiver N cell edgeID portID dir old live gap bounds i).val = rows₀[i.val].cell := by
  let lane : dir.PopulatedBit pp lp := ⟨i,0,positive_width N cell edgeID portID dir old live gap i⟩
  let raw := dir.rawBit pp lp lane
  let dest := dir.destinationKey pp lp bounds raw
  have h := (dir.destinationKey_placement pp lp bounds raw).1
  exact (h.trans (congrArg Prod.fst (keyPair N cell edgeID portID dir old live gap dest.1))).symm.trans
    (congrArg Directory.Row.cell (dir.populatedRow pp lp i)).symm

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedNativeDemandLabels
section


/-! # The label placement fixed by a history's actual delivery directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Shortening CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Finset
open BorderVNP.Cube Cube.Physical Cube.Balancing TeamScales Filter
open scoped Classical



/-- Construct the balancing budget for the semantic seven-word array before
installing any guessed shared or private bits. The cell and width of each
incoming item are read directly from its occupied delivery row. -/
theorem eventually_rows_budget {α ξ : ℝ} (hα : 0 < α) (a : ℕ) (hξ : ξ < α/3)
    (hgap : 24*α*a+1/4 < 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
      (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
      (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
      (gap : ℕ) (bounds : dir.DestinationBounds) (prior payload : N.Site → ℕ),
      let list := rows N cell edge port dir old live gap
      let recv := receiver N cell edge port dir old live gap bounds
      let X := exterior ξ dir.processors n
      0 < dir.teams → 0 < dir.fields → dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) →
      dir.literal = literal α n → (∀ j, dir.description ≤ payload (old j)) →
      (∀ p, bits (live p) = dir.block) → Diagonal.ExternalSew.intercellWidth N cell ≤ 2*dir.teams*X →
      (∀ c, localRecords N true prior payload (fun v => cell v=c) ≤ TeamScales.width n (1/5)) →
      PackedLabelBudget N cell recv (fun i : Fin list.length => list[i.val].width) (dir.teams*X : ℕ)
        (TeamScales.width n (1/4)) (labelCount α a n) := by
  have he : 0 < 1-ξ := by nlinarith [Nat.cast_nonneg (α := ℝ) a]
  filter_upwards [eventually_balancing_slack hα a hgap,eventually_exterior_volume_lower he,
    eventually_literals_le hξ 3,eventually_ge_atTop 1] with n variance volume outgoing hn
  intro D C ne np P _ bits N cell edge port dir old live gap bounds prior payload list recv X teams fields tails
    literalEq desc block wires cap
  let pp := privatePair N cell edge port dir old live gap
  let lp := livePair N cell edge port dir old live gap
  have priv (j : Fin dir.entries) : (pp j.val).1 = (cell (old j)).val :=
    congrArg Prod.fst (keyPair N cell edge port dir old live gap (.inl j))
  have liveCell (p : Fin dir.teams × Fin dir.sites) :
      (lp (p.1.val*dir.sites+p.2.val)).1 = (cell (N.attach (live p))).val :=
    congrArg Prod.fst (keyPair N cell edge port dir old live gap (.inr p))
  have hw := volume dir.processors dir.teams bounds.processors teams
  rw [Nat.mul_comm] at hw
  have hm := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (1/4 : ℝ))
  have var := variance (dir.teams*X : ℕ) (TeamScales.width n (1/4)) hw (Nat.cast_nonneg _) hm
  have room : TeamScales.width n (1/5) ≤ TeamScales.width n (1/4) :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))
  refine ⟨?_,?_,fun c => (cable_incidence_le_records N cell prior payload c).trans ((cap c).trans room),?_,var⟩
  · rw [live_volume]
    exact_mod_cast wires.trans_eq (by ring : 2*dir.teams*X = 2*(dir.teams*X))
  · have h := dir.populated_width pp lp bounds.processors fields bounds.block tails
    rw [literalEq] at h
    have nf : dir.fields+1 ≤ 3 := by have := bounds.fields; omega
    have data : (list.map Directory.Row.width).sum ≤ dir.teams*X :=
      h.trans ((Nat.mul_le_mul_left dir.teams (Nat.mul_le_mul_right _ nf)).trans
        (Nat.mul_le_mul_left _ (by simpa only [←Nat.mul_assoc] using outgoing dir.processors)))
    rw [data_volume]
    exact_mod_cast data
  · intro c
    have h := dir.incoming_le_records N cell pp lp bounds old live prior payload desc block priv liveCell c
    apply le_trans _ (h.trans ((cap c).trans room))
    rw [card_filter,OAI.Computability.BorderVNP.Packing.Directory.sum_lanes (fun i : Fin list.length => list[i.val].width) (fun i => c = recv i)]
    apply le_of_eq
    congr 1
    funext i
    exact propext (Fin.ext_iff.trans (eq_comm.trans (by rw [receiver_val]; rfl)))

/-- Order occupied directed edges by the actual sparse physical RAM slot. -/
noncomputable def cableOrder {D C ne : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) :
    N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)) :=
  (NativeIntervals.exists_ordered_rows ((Function.Embedding.subtype _).trans edge)).choose

/-- The monotone addresses of those ordered cables are exactly their stored row slots. -/
theorem cableOrder_stored {D C ne : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) :
    ∃ row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin ne,
      ∀ e : N.CrossingEdge cell, row (cableOrder N cell edge e) = edge e.val :=
  (NativeIntervals.exists_ordered_rows ((Function.Embedding.subtype _).trans edge)).choose_spec

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Compact.P096
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubeISAOwnedDeliveredView
section


/-! # True delivered strict-row words at the outer team's native row entry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRowSources

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {a q blocks K h b s : ℕ}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- A passing physical shared assignment, when read from the actual successful
receivers, prepares either owner's complete strict-side scatter and vertex role.
The current memory may already contain earlier role outputs. -/
theorem SharedWriters.strict_side_ready (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (A : Padding.Banks.Data a q blocks b h K s) (p : Symbols q) (high : Bool)
    (pass : passesLengths b s A.select decl)
    (emits : sharedWords decl ⟨⟨A.select,pass⟩,fun _ => rowCrossValue A.supply (fun z => A.value z.1.val z.2)⟩ =
      f.receivedRows g group)
    (pub : Arg → Word w) (r₀ : Bank w) (m : Memory w) (power vertexBase stop out : ℕ) :
    let u := if high then group p.val.2 else group p.val.1
    let l := TeamRowPrepare.Layout.ofShared g u.val
    let k := key (oriented p high)
    let old := (H u).history.val.2.2
    Seed A l power pub old → Allocation A l power vertexBase stop w →
    readings r₀ 7 = out → vertexBase ≤ out → out+(2*blocks*(q.choose 2)^a)*(3*2^a) ≤ stop →
    (∀ j ∈ source l power a, m j = old j) → TeamRowPrepare.ReadyRow l (readings m) k (.ofWords r₀ m) →
    OwnedStages.SideReady (A.packet p high (l.view k) (l.crossing k)) (A.side power l.header out)
      pub (source l power a) r₀ m := by
  intro u l k old seed room cursor low endRoom previous ready
  have axis : A.axis = decl.1 := Fin.ext (seed.axis.symm.trans frame.axis)
  obtain ⟨sels,crosses⟩ := writer.physical_streams frame A.select pass A.supply (fun z => A.value z.1.val z.2) emits p high
  have ptr : l.view k = if high then g.view p.val.2 p.val.1 else g.view p.val.1 p.val.2 := by
    rw [TeamRowPrepare.Layout.ofShared_view,frame.groups,(key_digits (oriented p high)).1,(key_digits (oriented p high)).2]
    cases high <;> rfl
  have region : Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d)) = pairRegion g := by
    simp only [l,TeamRowPrepare.Layout.ofShared,pairRegion,pow_two]
  apply strict_ready seed room p high r₀ out cursor low endRoom previous ready
  · rw [region,ptr,axis]
    exact sels
  · rw [region,ptr,axis]
    exact crosses

end TeamContraction

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0376x1
section


-- SOURCE OAI.Computability.BorderVNP.PackedBundleGeometryHeaders
section
/-! # Identifying the sorted header source with the actual native placement

The public circuit reads final owner and staging columns, computes private displacements,
and sorts the six fields. Its values coincide with the private-placement RAM image even
when the two operations are different blocks of the common reconstruction program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Diagonal.ExternalSew
open VPVNP.VerifierNetwork ParseBatchSort PackedHistogram CellPacketGeometry


variable {D s m n C d k w J : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Original-row public header program, prior to marker insertion and stable sorting. -/
noncomputable def geometryHeaders (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w))
    (shape : Fin J → Shape) : Frame σ (Pins J k w) :=
  headerFrame F.cells shape (geometryOperands F old desc cfg)

variable {N M : Network D P bits} (retain : Retains N M)
variable (cell : M.Site → Fin C) (aux : M.Site → ℕ) (siteID : M.Site ↪ Fin s)
variable (edgeID : M.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {x : σ → Bool} (net : Represents M cell aux siteID edgeID portID F x)
variable (code : ∀ c, (F.cells c).val = c.val)
variable (fit : ∀ c, guessedSize M cell c+siteSize M cell c aux+suppliedSize M cell c < 2^w)

include net code fit

/-- The scalar fields and owner of the actual circuit agree with the header read
from the real placement and retained-site view. Its relative address was constructed
from the original owner scan, so there is no read dependency on the prefix pass. -/
theorem geometryHeaders_values (l : PrivatePlacement.Layout) (before placed after : ℕ → ℕ)
    (run : l.Image before l.entries placed) (layoutFit : l.Fits w before)
    (keep : ∀ i : Fin l.entries, after (l.raw+2*i.val) = placed (l.raw+2*i.val) ∧
      after (l.raw+2*i.val+1) = placed (l.raw+2*i.val+1))
    (receive : ℕ) (origin : Fin l.entries → N.Site) (cfg : Frame σ (Config C w))
    (shape : Fin l.entries → Shape)
    (owners : ∀ i, l.owner before i.val = (cell (retain.site (origin i))).val)
    (supplied : ∀ c : Fin C, before (l.supplied+c.val) = suppliedSize M cell c)
    (config : ∀ c : Fin C, value (fun j => cfg.eval x (.inl (c,j))) = after (receive+2*c.val+1)+l.gap)
    (desc : l.desc < 2^w) (scanRoom : 2^Nat.clog 2 l.entries*l.desc < 2^w)
    (copies : ∀ i, (shape i).copies < 2^w)
    (stride : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^w) :
    let host := fun i => retain.site (origin i)
    let old := siteID ∘ host
    let headers := fun i => geometryHeader retain siteID F (x:=x) l after receive origin i
      (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
    (∀ i, (headers i).siteSlot < 2^w) →
    (∀ i, value (fun j => (geometryHeaders F old l.desc cfg shape).eval x (.inl (i,.inl j))) = (cell (host i)).val) ∧
    ∀ i f, value (fun j => (geometryHeaders F old l.desc cfg shape).eval x (.inl (i,.inr (f,j)))) =
      scalar (headers i) f := by
  intro host old headers room
  let up := geometryOperands F old l.desc cfg
  have pin (i : Fin l.entries) :
      value (fun j => up.eval x (.inl (i,.inl j))) = (F.cells (cell (host i))).val := by
    simpa only [up,geometryOperands_owner,Function.comp_def,old] using net.owner (host i)
  refine ⟨fun i => ?_, fun i f => ?_⟩
  · simpa only [geometryHeaders,headerFrame_key] using (pin i).trans (code _)
  · let c := cell (host i)
    let ptr := after (receive+2*c.val+1)
    let amount := suppliedSize M cell c
    let off := PrivatePlacement.prefixCounts (l.owner before) l.desc i.val (l.owner before i.val)
    let base := value (fun j => (CellAddressViews.frame F).eval x (.inr (.inl (old i)),j))
    have relative : value (fun j => up.eval x (.inl (i,.inr (false,j)))) = off :=
      geometryOperands_prefix F old l.desc cfg x (l.owner before)
        (fun a => (net.owner _).trans ((code _).trans (owners a).symm)) desc scanRoom i
    have address : (headers i).siteSlot = ptr+l.gap+amount+off := by
      change (rawHeader after l.raw receive i.val (shape i).copies base (shape i).fine (shape i).incoming
        (shape i).cap).siteSlot = _
      simp only [rawHeader,(keep i).1,(keep i).2,run.owner_eq layoutFit i.isLt,run.slots i.val i.isLt,owners i,supplied]
      dsimp [ptr,amount,off,c,host]
      rw [owners i]; omega
    have absRoom : ptr+l.gap+amount+off < 2^w := address ▸ room i
    have fetch := geometryOperands_receive F old l.desc cfg x c (ptr+l.gap) amount (config c)
      (SuppliedOffsets.cell_size M cell aux siteID edgeID portID F net fit c) (by omega)
    have stage : value (fun j => up.eval x (.inl (i,.inr (true,j)))) = base := by simp only [up,retained,base]
    have out := headerFrame_value F.cells shape up x i c (pin i) off base (ptr+l.gap+amount)
      relative stage fetch absRoom (copies i) (stride i) f
    have headerEq : (shape i).header (ptr+l.gap+amount+off) base = headers i := by
      rw [←address]; rfl
    exact out.trans (congrArg (fun h => scalar h f) headerEq)

variable {A b : ℕ}

/-- The private prefix and routing image of the same run identify the entire sorted
section with the six true geometry headers per retained site. The stable-sort output
may occur inside a larger shared geometry advice block. -/
theorem SectionSpec.of_geometryHeaders (head origin receive desc gap : ℕ)
    (original : Fin J → N.Site) (live : Fin A → P) (cfg : Frame σ (Config C w)) (shape : Fin J → Shape)
    (before placed after mem : ℕ → ℕ) (dest : ℕ) (rect : C+6*J+C ≤ 2^b)
    (keysFit : C < 2^k) (positionsFit : 2^b ≤ 2^w)
    (config : ∀ c : Fin C, value (fun j => cfg.eval x (.inl (c,j))) = after (receive+2*c.val+1)+gap)
    (width : desc < 2^w) (scanRoom : 2^Nat.clog 2 J*desc < 2^w) (copies : ∀ i, (shape i).copies < 2^w)
    (stride : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^w) :
    let host := fun i => retain.site (original i)
    let old := siteID ∘ host
    let l := RoutingOutputs.privateLayout head origin m C J desc gap
    let hs := fun i => geometryHeader retain siteID F (x:=x) l after receive original i
      (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
    let up := geometryHeaders F old desc cfg shape
    RoutingOutputs.Image F old (portID ∘ live) x origin before → l.Image before J placed → l.Fits w before →
    (∀ i : Fin J, after (l.raw+2*i.val) = placed (l.raw+2*i.val) ∧
      after (l.raw+2*i.val+1) = placed (l.raw+2*i.val+1)) →
    (∀ i, (hs i).siteSlot < 2^w) →
    (∀ i : Fin (2^b+2^b), mem (dest+i.val) =
      value (fun j => (geometry (source C b up)).eval x (.inl (i,j)))) →
    SectionSpec rect (cell ∘ host) hs mem dest := by
  intro host old l hs up geom run layoutFit keep room result
  have facts := geom.placed M cell aux siteID edgeID portID F net code fit host live origin before
  have owner (i : Fin J) : l.owner before i.val = (cell (host i)).val := by
    simpa only [l,RoutingOutputs.privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm i.val 2]
      using congrArg Prod.fst (facts.1 i)
  have supplied (c : Fin C) : before (l.supplied+c.val) = suppliedSize M cell c := by
    simpa only [l,RoutingOutputs.privateLayout,PrivatePlacement.Layout.supplied,RoutingOutputs.bases,Nat.mul_comm 2 m]
      using facts.2.1 c
  obtain ⟨keys,values⟩ := geometryHeaders_values F retain cell aux siteID edgeID portID net code fit
    l before placed after run layoutFit keep receive original cfg shape owner supplied config width scanRoom copies stride room
  exact SectionSpec.of_words up x (cell ∘ host) hs rect keysFit positionsFit keys values mem dest result

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBundleBankConfig
section
/-! # Header configuration from the actual fixed-stride cell-bank allocator

The public circuit knows the fixed physical stride before the team chooses its
group coordinate. The later native allocation writes these same base pointers to
RAM. Only each bundle's two placement words need to survive the intervening stages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Diagonal.ExternalSew
open VPVNP.VerifierNetwork ParseBatchSort PackedHistogram CellPacketGeometry
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ : Type*} [Fintype σ] {w : ℕ}

noncomputable def configPin (banks : CellBanks.Layout) (gap : ℕ) : Config banks.cells w → Expr Unit
  | .inl (c,j) => fixed (Fin.ofNat (2^w) (banks.bank c.val+gap)) j
  | .inr _ => .input ()

/-- Public fixed-stride receive-base and reserved-gap words plus the actual validity gate. -/
noncomputable def bankConfig (banks : CellBanks.Layout) (gap : ℕ) (valid : Frame σ Unit) :
    Frame σ (Config banks.cells w) := valid.step (configPin banks gap)

/-- All the hardwired configuration words have the pointers later installed by the native loop. -/
theorem bankConfig_value (banks : CellBanks.Layout) (gap : ℕ) (valid : Frame σ Unit) (x : σ → Bool)
    (mid : ℕ → ℕ) (c : Fin banks.cells) (room : banks.bank c.val+gap < 2^w) :
    value (fun j => (bankConfig (w:=w) banks gap valid).eval x (.inl (c,j))) =
      banks.written mid banks.cells (banks.dest+2*c.val+1)+gap := by
  rw [(banks.written_at mid c.isLt).2]
  simp only [bankConfig,Frame.step_eval,configPin]
  exact (fixed_value (valid.eval x) (Fin.ofNat (2^w) (banks.bank c.val+gap))).trans (Nat.mod_eq_of_lt room)

/-- Bank allocation never changes the source profile validity bit. -/
theorem bankConfig_valid (banks : CellBanks.Layout) (gap : ℕ) (valid : Frame σ Unit) (x : σ → Bool) :
    (bankConfig (w:=w) banks gap valid).eval x (.inr ()) = valid.eval x () := by
  simp [bankConfig,configPin,StatementCircuit.Expr.eval]

/-- One constant gate per configured pointer bit and one validity wire. -/
theorem bankConfig_size (banks : CellBanks.Layout) (gap : ℕ) (valid : Frame σ Unit) :
    (bankConfig (w:=w) banks gap valid).size ≤ valid.size+banks.cells*w+1 := by
  have h (p : Config banks.cells w) : (configPin banks gap p).size ≤ 1 := by cases p <;> rfl
  simpa only [bankConfig,Config,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,
    mul_one,Nat.add_assoc] using Frame.step_size_le valid (configPin banks gap) 1 h

variable {D s m n d k J A b : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable {N M : Network D P bits} (retain : Retains N M) (banks : CellBanks.Layout)
variable (cell : M.Site → Fin banks.cells) (aux : M.Site → ℕ) (siteID : M.Site ↪ Fin s)
variable (edgeID : M.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (F : Fields s m n banks.cells d k w σ) {x : σ → Bool}
variable (net : Represents M cell aux siteID edgeID portID F x)
variable (code : ∀ c, (F.cells c).val = c.val)
variable (fit : ∀ c, guessedSize M cell c+siteSize M cell c aux+suppliedSize M cell c < 2^w)

include net code fit

/-- Identify the headers with the completed native allocator's physical memory in
the actual stage order. The shared circuit is independent of these later RAM images. -/
theorem SectionSpec.of_cellBanks (head origin desc gap : ℕ)
    (original : Fin J → N.Site) (live : Fin A → P) (valid : Frame σ Unit) (shape : Fin J → Shape)
    (before placed mid mem : ℕ → ℕ) (dest : ℕ) (rect : banks.cells+6*J+banks.cells ≤ 2^b)
    (keysFit : banks.cells < 2^k) (positionsFit : 2^b ≤ 2^w)
    (baseRoom : ∀ c : Fin banks.cells, banks.bank c.val+gap < 2^w)
    (width : desc < 2^w) (scanRoom : 2^Nat.clog 2 J*desc < 2^w) (copies : ∀ i, (shape i).copies < 2^w)
    (stride : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^w) :
    let host := fun i => retain.site (original i)
    let old := siteID ∘ host
    let l := RoutingOutputs.privateLayout head origin m banks.cells J desc gap
    let after := banks.written mid banks.cells
    let hs := fun i => geometryHeader retain siteID F (x:=x) l after banks.dest original i
      (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
    let up := geometryHeaders F old desc (bankConfig banks gap valid) shape
    RoutingOutputs.Image F old (portID ∘ live) x origin before → l.Image before J placed → l.Fits w before →
    (∀ i : Fin J, mid (l.raw+2*i.val) = placed (l.raw+2*i.val) ∧ mid (l.raw+2*i.val+1) = placed (l.raw+2*i.val+1)) →
    (l.raw+2*J ≤ banks.dest ∨ banks.dest+2*banks.cells ≤ l.raw) →
    (∀ i, (hs i).siteSlot < 2^w) →
    (∀ i : Fin (2^b+2^b), mem (dest+i.val) =
      value (fun j => (geometry (source banks.cells b up)).eval x (.inl (i,j)))) →
    SectionSpec rect (cell ∘ host) hs mem dest := by
  intro host old l after hs up geom run layoutFit keep apart room result
  have preserves (i : Fin J) : after (l.raw+2*i.val) = placed (l.raw+2*i.val) ∧
      after (l.raw+2*i.val+1) = placed (l.raw+2*i.val+1) := by
    have hi := i.isLt
    exact ⟨(banks.written_outside mid banks.cells _ (by omega)).trans (keep i).1,
      (banks.written_outside mid banks.cells _ (by omega)).trans (keep i).2⟩
  exact SectionSpec.of_geometryHeaders F retain cell aux siteID edgeID portID net code fit head origin banks.dest
    desc gap original live (bankConfig banks gap valid) shape before placed after mem dest rect keysFit positionsFit
    (fun c => bankConfig_value banks gap valid x mid c (baseRoom c)) width scanRoom copies stride geom run layoutFit
    preserves room result

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBundleRoutingReturn
section
/-! # Returning bundle-header and routing words from one shared geometry execution

The two stable-sort banks follow the ordinary routing and private-placement columns.
Further geometry output can follow them, retaining its original validity wire.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open RoutingISA ParseBatchSort PackedHistogram CellPacketGeometry CellAddressCircuit
open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM

variable {σ : Type*} [Fintype σ] {s m n d k w J A o b u W : ℕ} (banks : CellBanks.Layout)
variable (F : Fields s m n banks.cells d k w σ)

/-- The two dense sort banks for the true original site rows, with no extra native calls. -/
noncomputable def headerBanks (b : ℕ) (old : Fin J → Fin s) (desc gap : ℕ)
    (shape : Fin J → Shape) (valid : Frame σ Unit) : Frame σ (Fin (2^b+2^b) × Fin w) :=
  (geometry (source banks.cells b (geometryHeaders F old desc (bankConfig banks gap valid) shape))).select Sum.inl

/-- Append the rest of the required geometry result after the header words. -/
noncomputable def withHeaderBanks (b : ℕ) (old : Fin J → Fin s) (desc gap : ℕ) (shape : Fin J → Shape)
    (valid : Frame σ Unit) (rest : Frame σ (Outputs o w)) : Frame σ (Outputs ((2^b+2^b)+o) w) :=
  GeometryOutput.prepend (headerBanks banks F b old desc gap shape valid) rest

/-- The true geometry interpreter writes the routing rows, both header-sort banks,
and any additional public outputs to distinct consecutive intervals in its own RAM. -/
theorem routing_return (old : Fin J → Fin s) (ports : Fin A → Fin n) (desc gap : ℕ)
    (shape : Fin J → Shape) (valid : Frame σ Unit) (rest : Frame σ (Outputs o w))
    (hk : k ≤ w) (width : w ≤ W) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (s₀ : RoutingISA.Bank W) (m₀ : Memory W)
    (f : BroadcastFrame) (st : Stripe) (L : RoutingISA.Pins.Layout) (P : RoutingISA.Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (fit : f.Fits W (pub 0).val) (space : st.Fits f W (pub 0).val) :
    let up := geometryHeaders F old desc (bankConfig banks gap valid) shape
    let suff := withHeaderBanks banks F b old desc gap shape valid rest
    let t := compile (RoutingOutputs.full F hk old ports suff) pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let dest := l.dest+m*3+RoutingOutputs.count m banks.cells J A
    GeometryOutput.Placement pub l base start st.dense src t → PhysicalInput pub m₀ f st L P l base start src t x →
    rest.eval input (.inr ()) = true →
    ∃ es z mz, Runs pub mac reconstruct s₀ m₀ es z mz ∧
      traceCost es ≤ GeometryAdvice.cost W u t.size (m*3+(RoutingOutputs.count m banks.cells J A+((2^b+2^b)+o))) w ∧
      RoutingOutputs.Image F old ports input l.dest (readings mz) ∧
      (∀ i : Fin (2^b+2^b), readings mz (dest+i.val) =
        value (fun j => (geometry (source banks.cells b up)).eval input (.inl (i,j)))) ∧
      (∀ i : Fin o, mz (dest+(2^b+2^b)+i.val) = word W (value (fun j => rest.eval input (.inl (i,j))))) ∧
      ∀ addr, addr < base → addr < start → addr < l.temp → addr < l.dest → addr < st.dense → mz addr = m₀ addr := by
  intro up suff t input dest place physical accepted
  have pass : suff.eval input (.inr ()) = true := (GeometryOutput.prepend_valid ..).trans accepted
  obtain ⟨es,z,mz,run,ticks,image,out,keep⟩ := RoutingOutputs.export_runs F hk width old ports suff pins x pub mac
    s₀ m₀ f st L P l base start src fit space place physical pass
  refine ⟨es,z,mz,run,ticks,image,fun i => ?_,fun i => ?_,keep⟩
  · have result := congrArg Fin.val (out (i.castAdd o))
    simp only [suff,withHeaderBanks,GeometryOutput.prepend_first,Fin.val_castAdd,headerBanks,Frame.select_eval] at result
    exact result.trans (word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) width)))
  · simpa only [suff,withHeaderBanks,GeometryOutput.prepend_rest,Fin.val_natAdd,dest,Nat.add_assoc] using
      out (Fin.natAdd (2^b+2^b) i)

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBundleHeaderFit
section
/-! # Word fit from the true capacity of each physical receive bank

Only descriptions placed in the same cell enter its stride bound. The fixed-stride
allocator supplies the remaining global address room.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open RoutingISA

variable (banks : CellBanks.Layout) (l : PrivatePlacement.Layout) {w : ℕ}
variable (bankFit : banks.Fits w) (before placed mid : ℕ → ℕ)

include bankFit

private theorem bank_end (c : Fin banks.cells) : banks.bank c.val+banks.stride < 2^w := by
  have step := Nat.mul_le_mul_right banks.stride (show c.val+1 ≤ banks.cells from c.isLt)
  rw [Nat.add_mul,one_mul] at step
  have hb := bankFit.bankRoom
  unfold CellBanks.Layout.bank
  omega

/-- The common configuration word fits whenever the reserved gap fits one stride. -/
theorem bankConfig_fits (gap : ℕ) (capacity : gap ≤ banks.stride) (c : Fin banks.cells) :
    banks.bank c.val+gap < 2^w :=
  (Nat.add_le_add_left capacity _).trans_lt (bank_end banks bankFit c)

/-- The absolute metadata slot in the actual post-allocation RAM is bounded by
the end of its owner's stride. This proves the per-header address premise of
`SectionSpec.of_cellBanks` from the native placement's own per-cell census. -/
theorem bankHeader_fits (layoutFit : l.Fits w before) (cells : l.cells = banks.cells)
    (run : l.Image before l.entries placed)
    (keep : ∀ i : Fin l.entries, mid (l.raw+2*i.val) = placed (l.raw+2*i.val) ∧
      mid (l.raw+2*i.val+1) = placed (l.raw+2*i.val+1))
    (apart : l.raw+2*l.entries ≤ banks.dest ∨ banks.dest+2*banks.cells ≤ l.raw)
    (capacity : ∀ c : Fin banks.cells, before (l.supplied+c.val)+l.gap+
      PrivatePlacement.prefixCounts (l.owner before) l.desc l.entries c.val ≤ banks.stride)
    (i : Fin l.entries) (copies base fine incoming cap : ℕ) :
    (rawHeader (banks.written mid banks.cells) l.raw banks.dest i.val copies base fine incoming cap).siteSlot <
      2^w := by
  have hi := i.isLt
  let c : Fin banks.cells := ⟨l.owner before i.val,cells ▸ layoutFit.owners i.val hi⟩
  have hc := capacity c
  have endRoom := bank_end banks bankFit c
  have hpre : PrivatePlacement.prefixCounts (l.owner before) l.desc i.val c.val ≤
      PrivatePlacement.prefixCounts (l.owner before) l.desc l.entries c.val :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hi.le)
  let mem := banks.written mid banks.cells
  have owner : mem (l.raw+2*i.val) = c.val :=
    (banks.written_outside mid banks.cells _ (by omega)).trans ((keep i).1.trans (run.owner_eq layoutFit hi))
  have slot : mem (l.raw+2*i.val+1) = before (l.supplied+c.val)+l.gap+
      PrivatePlacement.prefixCounts (l.owner before) l.desc i.val c.val :=
    (banks.written_outside mid banks.cells _ (by omega)).trans ((keep i).2.trans (run.slots i.val hi))
  change mem (banks.dest+2*mem (l.raw+2*i.val)+1)+mem (l.raw+2*i.val+1) < _
  rw [owner,slot,show mem (banks.dest+2*c.val+1) = banks.bank c.val from (banks.written_at mid c.isLt).2]
  omega

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnTileEnumeration
section
/-! # Grouping the physical six-slot tile directory by attached port and copy -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.Tile

open Crossing Inherited Diagonal.ExternalSew.GridHosts
open scoped Classical

/-- Grouping the physical row directory by original grouped port and copy permutes
the rows. Each of the six slots keeps the ordinal of its actual team and tile. -/
theorem ordinal_grouped_perm {R groups copies : ℕ} (V : ℕ) (count : groups*copies = R+1) :
    (List.finRange (6*(R+1)*V)).Perm
      ((Finset.univ.toList : List (Fin groups × Fin V)).flatMap fun p =>
        (Finset.univ.toList : List (Fin copies)).flatMap fun i =>
          (List.finRange 6).map fun j => ordinal R V ((teamBlocks groups copies count).symm (p.1,i),p.2,j)) := by
  apply List.Subperm.perm_of_length_le
  · apply (List.nodup_finRange _).subperm
    intro q _
    obtain ⟨⟨u,v,j⟩,rfl⟩ := (ordinal R V).surjective q
    let z := teamBlocks groups copies count u
    apply List.mem_flatMap.mpr
    refine ⟨(z.1,v),by simp,List.mem_flatMap.mpr ⟨z.2,by simp,?_⟩⟩
    exact List.mem_map.mpr ⟨j,List.mem_finRange j,by simp [z]⟩
  · simp [List.length_flatMap,List.map_const']
    rw [← count]
    exact le_of_eq (by ring)

/-- Filtering a global port directory by the original host gives precisely that
host's attached-port directory, with each port retaining its original name. -/
theorem attached_port_perm {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (v : N.Site) :
    ((Finset.univ.toList : List P).filter fun p => decide (N.attach p = v)).Perm
      ((Finset.univ.toList : List (Attached N v)).map Subtype.val) := by
  apply (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _)
    ((Finset.nodup_toList _).map Subtype.val_injective)).mpr
  intro p
  simp [Attached]

/-- Reindex a guarded pass over all original ports by the attached-port subtype.
The emitted rows may depend on the proof that a port belongs to the chosen host. -/
theorem grouped_attached_flatMap_perm {D : ℕ} {P α : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (v : N.Site) (emit : Attached N v → List α) :
    ((Finset.univ.toList : List P).flatMap fun p =>
      if h : N.attach p = v then emit ⟨p,h⟩ else []).Perm
      ((Finset.univ.toList : List (Attached N v)).flatMap emit) := by
  let f (p : P) := if h : N.attach p = v then emit ⟨p,h⟩ else []
  have skip (l : List P) : l.flatMap f = (l.filter fun p => decide (N.attach p = v)).flatMap f := by
    induction l with
    | nil => rfl
    | cons a as ih => by_cases h : N.attach a = v <;> simp [f,h,ih]
  change (Finset.univ.toList.flatMap f).Perm _
  rw [skip]
  have reindex := (attached_port_perm N v).flatMap_right f
  rw [List.flatMap_map] at reindex
  have onPort (a : Attached N v) : f a.val = emit a := by simp only [f,dite_eq_left a.property]
  simpa only [Function.comp_apply,onPort] using reindex

/-- Reading the physical six-slot rows through an owner-selecting partial decoder gives
the complete attached-port and copy roster, including all multiplicities. -/
theorem selected_slot_image {D R V groups copies : ℕ} {α : Type*} {bits : Fin groups × Fin V → ℕ}
    (count : groups*copies = R+1) (N : Network D (Fin groups × Fin V) bits) (v : N.Site)
    (read : Fin (6*(R+1)*V) → Option α) (emit : Attached N v → Fin copies → List α)
    (each : ∀ (p : Fin groups × Fin V) (i : Fin copies),
      (List.finRange 6).filterMap (fun j => read (ordinal R V ((teamBlocks groups copies count).symm
        (p.1,i),p.2,j))) = if h : N.attach p = v then emit ⟨p,h⟩ i else []) :
    ((List.finRange (6*(R+1)*V)).filterMap read).Perm
      ((Finset.univ.toList : List (Attached N v)).flatMap fun a =>
        (Finset.univ.toList : List (Fin copies)).flatMap (emit a)) := by
  have perm := (ordinal_grouped_perm V count).filterMap read
  simp only [List.filterMap_flatMap,List.filterMap_map,Function.comp_def,each] at perm
  apply perm.trans
  let chunks (a : Attached N v) := (Finset.univ.toList : List (Fin copies)).flatMap (emit a)
  have guard (p : Fin groups × Fin V) :
      ((Finset.univ.toList : List (Fin copies)).flatMap fun i =>
        if h : N.attach p = v then emit ⟨p,h⟩ i else []) =
        if h : N.attach p = v then chunks ⟨p,h⟩ else [] := by
    by_cases h : N.attach p = v <;> simp [h,chunks]
  simp only [guard]
  exact grouped_attached_flatMap_perm N v chunks

end Packing.SewnField.Fragment.Tile

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedBankBirthCharges
section


/-! # Exact resource accounting when a persistent seed site is born

The frozen packet and its actual private table determine the fixed costs.
Clipped-hook equalities contribute nine words and 1,025 public guard nodes
each. All paid visits resolve to the unique local table at the selected count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse Crossing BankCharges BankPacket Shortening Shortening.StaticRows
open scoped Classical

theorem equalityCosts (rs : List Record)
    (hr : ∀ r ∈ rs, ∃ n w s t, r = .equal n w s t) :
    (rs.flatMap Packet.record).length = 9*rs.length ∧ Directory.recordNodes rs = 1025*rs.length := by
  induction rs with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    obtain ⟨n,w,s,t,rfl⟩ := hr r List.mem_cons_self
    obtain ⟨hword,hguard⟩ := ih (fun u hu => hr u (.tail _ hu))
    constructor
    · simp [Packet.record,Packet.port,hword,Nat.mul_succ]
    · change Directory.recordNodes ([Record.equal n w s t] ++ rs) = _
      rw [Directory.recordNodes_append,hguard]
      simp [Directory.recordNodes,Record.guardMassBound,Nat.mul_succ,Nat.add_comm]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The complete intrinsic site directory created by a frozen seed template
with appended clipped equalities. The formulas hold for all installed bit
addresses and every attained count vector. -/
theorem Site.birth_metrics (s : Site) (position : e.Entry → ℕ) (first : Fin D × Bool)
    (v : TemplateSite e) (x : (format e first v).1 → ℕ) (extra : List Record) (j : ℕ) (h : Fin e.count → ℕ)
    (hb : s.boxes = metadata e position v)
    (hr : s.rows = (format e first v).2.map (RecordCode.read x) ++ extra)
    (he : ∀ r ∈ extra, ∃ n w a b, r = .equal n w a b)
    (hx : ResolvedOperands e position first s.boxes h v x) :
    s.staticNodes = InheritedBank.staticLoad e first v + 1034*extra.length ∧
      s.expandedLoad = s.work + bankUses e j h v := by
  let rs := (format e first v).2.map (RecordCode.read x)
  let bs := Directory.resolvedRows s.boxes rs
  have none : Directory.resolvedRows s.boxes extra = [] := by
    apply Directory.resolvedRows_wires
    intro r hm id b c st
    obtain ⟨n,w,a,d,rfl⟩ := he r hm
    simp
  have blocks : s.directory.blocks = bs := by
    change Directory.resolvedRows s.boxes s.rows = _
    rw [hr,Directory.resolvedRows_append,none,List.append_nil]
  have words := encoded_words e position first v x
  change (Packet.fieldList Packet.record rs).length +
    (Packet.fieldList (Packet.fieldList Packet.factor) (metadata e position v)).length = wordCount e first v at words
  obtain ⟨hw,hg⟩ := equalityCosts extra he
  have wg : (Packet.fieldList Packet.record s.rows).length = (Packet.fieldList Packet.record rs).length + 9*extra.length := by
    rw [hr]
    simp only [Packet.fieldList,List.length_cons,List.flatMap_append,List.length_append,hw,rs]
    omega
  have g : Directory.recordNodes s.rows = guardNodes e first v + 1025*extra.length := by
    rw [hr,Directory.recordNodes_append,emitted_recordNodes,hg]
  have t : Directory.tableNodes s.boxes = stored e v := hb ▸ emitted_tableNodes e position v
  obtain ⟨hs,hv⟩ := emitted_blocks e position first s.boxes j h v x hx
  change Directory.blockNodes bs = _ at hs
  change (bs.map fun b => b.copies*b.factors.length).sum = _ at hv
  constructor
  · rw [staticNodes,wg,g,t,blocks,hs,hb,InheritedBank.staticLoad]
    omega
  · rw [expandedLoad,Directory.visitCount,blocks,hv]

namespace PaidSite

variable (position : e.Entry → ℕ) (first : Fin D × Bool) (a : Fin e.count) (v : (e.net a).Site)
  (j : ℕ) (h : Fin e.count → ℕ) (incoming : ℕ)
  (starts : Fin (Fintype.card (PaidBox.Bundle (e.net a) v)) → ℕ)

/-- The actual intrinsic paid birth directory has its fixed sparse template
cost and the exact copy-dependent work/visit volume of the physical output. -/
theorem born_charges :
    let w := PaidBox.widths (e.net a) v
    let born := born w (h a) incoming starts (PaidBox.tableFactor e position a v)
    let site : TemplateSite e := .inr (.inr ⟨a,v⟩)
    born.staticNodes = InheritedBank.staticLoad e first site ∧ born.expandedLoad = volume e j h site := by
  intro w state site
  let x := PaidBinding.fields w (h a) 0 0 (source w (h a) starts)
  have hb : state.boxes = metadata e position site := rfl
  have hr : state.rows = (format e first site).2.map (RecordCode.read x) ++ [] := by
    simp [state,Site.rows,born,PaidBinding.fragment,x,site,format,w]
  have hx : ResolvedOperands e position first state.boxes h site x := ⟨rfl,rfl⟩
  obtain ⟨hs,he⟩ := state.birth_metrics e position first site x [] j h hb hr (by simp) hx
  refine ⟨by simpa using hs,he.trans ?_⟩
  change (h a*(∑ r,w r)+h a*(∑ r,w r)) + h a = h a*(1+2*(∑ r,w r))
  ring

end PaidSite

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedParallelOrder
section


/-! # Site-local incidence order in a parallel pack

A copy receives one rectangular block of public cable rows and one block of
external port rows. Its site's internal cables, source ends, destination ends
and exterior ports retain their individual order within each of the four
blocks. Thus the original compressed input addresses can be reused.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Parallel

open Crossing Shortening PublicParallel CellAddresses

open scoped Classical

variable {copies D M np : ℕ} {P : Type} {bits : P → ℕ} (N : Fin copies → Network D P bits)
    (rows : ∀ i, (N i).Edge ↪ Fin M) (portID : P ↪ Fin np) (i : Fin copies) (v : (N i).Site)

/-- Row-major public port slots in a disjoint union, in child then port order. -/
def portRows (copies : ℕ) (p : P ↪ Fin np) : Fin copies × P ↪ Fin (copies*np) :=
  ((Function.Embedding.refl (Fin copies)).prodMap p).trans finProdFinEquiv.toEmbedding

abbrev union := Network.parallel N

noncomputable def fiber {I : Type} {X : I → Type*} (i : I)
    (localPred : X i → Prop) (globalPred : (Σ j,X j) → Prop)
    (iff' : ∀ x, localPred x ↔ globalPred ⟨i,x⟩)
    (tag : ∀ z, globalPred z → z.1 = i) :
    {x // localPred x} ≃ {z // globalPred z} :=
  Equiv.ofBijective (fun x => ⟨⟨i,x.val⟩,(iff' x.val).1 x.property⟩) ⟨by
    intro x y eq
    exact Subtype.ext (Sigma.mk.inj_iff.mp (congrArg Subtype.val eq) |>.2 |> eq_of_heq), by
    rintro ⟨⟨j,x⟩,hx⟩
    obtain rfl := tag ⟨j,x⟩ hx
    exact ⟨⟨x,(iff' x).2 hx⟩,rfl⟩⟩

/-- Each incident cable at the global copy-site is a cable of that copy. -/
noncomputable def incident : Incident (N i) v ≃ Incident (union N) ⟨i,v⟩ :=
  fiber (X := fun j => (N j).Edge) i (fun e => (N i).src e = v ∨ (N i).dst e = v)
    (fun z => (union N).src z = ⟨i,v⟩ ∨ (union N).dst z = ⟨i,v⟩)
    (fun e => by simp only [union,Network.parallel,Sigma.mk.inj_iff,heq_eq_eq,true_and])
    (fun _ h => h.elim (congrArg Sigma.fst) (congrArg Sigma.fst))

private noncomputable def loops : (N i).InsideEdge id v ≃ (union N).InsideEdge id ⟨i,v⟩ :=
  fiber (X := fun j => (N j).Edge) i (fun e => (N i).src e = v ∧ (N i).dst e = v)
    (fun z => (union N).src z = ⟨i,v⟩ ∧ (union N).dst z = ⟨i,v⟩)
    (fun e => by simp only [union,Network.parallel,Sigma.mk.inj_iff,heq_eq_eq,true_and])
    (fun _ h => congrArg Sigma.fst h.1)

private def boundaryIncident {Q : Type} {widths : Q → ℕ} (L : Network D Q widths) (u : L.Site) :
    Boundary L id u ≃ {z : Incident L u // L.src z.val ≠ L.dst z.val} where
  toFun e := ⟨⟨e.val.val,e.property⟩,e.val.property⟩
  invFun z := ⟨⟨z.val.val,z.property⟩,z.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def boundary : Boundary (N i) id v ≃ Boundary (union N) id ⟨i,v⟩ :=
  (boundaryIncident (N i) v).trans (((incident N i v).subtypeEquiv (fun z => by
    change ((N i).src z.val ≠ (N i).dst z.val) ↔ (Sigma.mk i ((N i).src z.val) : Σ j,(N j).Site) ≠ ⟨i,(N i).dst z.val⟩
    exact ⟨fun h he => h (eq_of_heq (Sigma.mk.inj_iff.mp he).2), fun h he => h (congrArg (Sigma.mk i) he)⟩)).trans (boundaryIncident (union N) ⟨i,v⟩).symm)

/-- Every global exterior port at the copy-site is one of its original exterior ports. -/
noncomputable def attached : Attached (N i) v ≃ Attached (union N) ⟨i,v⟩ :=
  Equiv.ofBijective (fun u => ⟨(i,u.val),congrArg (Sigma.mk i) u.property⟩) ⟨by
    intro x y h
    exact Subtype.ext (congrArg Prod.snd (congrArg Subtype.val h)), by
    rintro ⟨⟨j,p⟩,hp⟩
    obtain rfl : j=i := congrArg Sigma.fst hp
    exact ⟨⟨p,by simpa [union,Network.parallel] using hp⟩,rfl⟩⟩

private noncomputable def supplied : Supplied (N i) id v ≃ Supplied (union N) id ⟨i,v⟩ :=
  Equiv.sumCongr (boundary N i v) (attached N i v)

private theorem supplyWidth (u : Supplied (N i) id v) :
    suppliedWidth (union N) id ⟨i,v⟩ (supplied N i v u) = suppliedWidth (N i) id v u := by cases u <;> rfl

private theorem guessed : guessedSize (union N) id ⟨i,v⟩ = guessedSize (N i) id v := by
  unfold guessedSize
  rw [← (loops N i v).sum_comp]
  rfl

variable [Fintype P]

/-- Parallel composition retains the child's full virtual-site bit capacity. -/
theorem incoming_eq : incoming (Network.parallel N) ⟨i,v⟩ = incoming (N i) v := by
  unfold incoming
  rw [guessed N i v]
  congr 1
  unfold suppliedSize
  rw [← (supplied N i v).sum_comp]
  exact Finset.sum_congr rfl (fun z _ => supplyWidth N i v z)

private theorem flat_lt {m : ℕ} (a b : Fin m) : flat i a < flat i b ↔ a < b := by
  simp only [Fin.lt_def,flat_val,Nat.add_lt_add_iff_right]

private theorem sum_lt {a b c d : ℕ} (f : Fin a → Fin c) (g : Fin b → Fin d)
    (hf : ∀ x y, f x < f y ↔ x < y) (hg : ∀ x y, g x < g y ↔ x < y)
    (x y : Fin a ⊕ Fin b) :
    finSumFinEquiv (Sum.map f g x) < finSumFinEquiv (Sum.map f g y) ↔ finSumFinEquiv x < finSumFinEquiv y := by
  rcases x with x|x <;> rcases y with y|y
  · exact hf x y
  · change (f x).val < c+(g y).val ↔ x.val < a+y.val
    exact iff_of_true ((f x).isLt.trans_le (Nat.le_add_right _ _)) (x.isLt.trans_le (Nat.le_add_right _ _))
  · change c+(g x).val < (f y).val ↔ a+x.val < y.val
    exact iff_of_false (not_lt_of_ge ((f y).isLt.le.trans (Nat.le_add_right _ _))) (not_lt_of_ge (y.isLt.le.trans (Nat.le_add_right _ _)))
  · change c+(g x).val < c+(g y).val ↔ a+x.val < a+y.val
    rw [Nat.add_lt_add_iff_left,Nat.add_lt_add_iff_left]
    exact hg x y

private def endpointLift (i : Fin copies) : Fin (M+M) → Fin (copies*M+copies*M) :=
  fun r => finSumFinEquiv (Sum.map (flat i) (flat i) (finSumFinEquiv.symm r))

private theorem endpoint_lt (x y : Fin (M+M)) :
    endpointLift i x < endpointLift i y ↔ x < y := by
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y,rfl⟩ := finSumFinEquiv.surjective y
  simp only [endpointLift,Equiv.symm_apply_apply]
  exact sum_lt _ _ (flat_lt i) (flat_lt i) x y

private noncomputable def key {Q : Type} {widths : Q → ℕ} (L : Network D Q widths)
    (c : L.Site) (edge : L.Edge ↪ Fin M) (port : Q ↪ Fin np) : Supplied L id c → Fin (M+M) ⊕ Fin np :=
  Sum.elim (fun e => .inl (finSumFinEquiv (endRow L id c edge e))) (fun p => .inr (port p.val))

omit [Fintype P] in
private theorem key_eq (u : Supplied (N i) id v) :
    key (union N) ⟨i,v⟩ (parallelName rows) (portRows copies portID) (supplied N i v u) =
      Sum.map (endpointLift i) (flat i) (key (N i) v (rows i) portID u) := by
  rcases u with e|p
  · have hrow : endRow (union N) id ⟨i,v⟩ (parallelName rows) (boundary N i v e) =
        Sum.map (flat i) (flat i) (endRow (N i) id v (rows i) e) := by
      by_cases hs : (N i).src e.val.val = v
      · have hg : (union N).src (boundary N i v e).val.val = ⟨i,v⟩ := congrArg (Sigma.mk i) hs
        change (if (union N).src (boundary N i v e).val.val = ⟨i,v⟩ then Sum.inl _ else Sum.inr _) =
          Sum.map _ _ (if (N i).src e.val.val = v then Sum.inl _ else Sum.inr _)
        rw [ite_eq_left hg,ite_eq_left hs]
        rfl
      · have hg : (union N).src (boundary N i v e).val.val ≠ ⟨i,v⟩ :=
          fun h => hs (Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq)
        simp only [endRow,Function.Embedding.coeFn_mk,id_eq,hg,hs,ite_false,Sum.map_inr]
        rfl
    change Sum.inl (finSumFinEquiv (endRow _ _ _ _ _)) = Sum.inl (endpointLift i (finSumFinEquiv _))
    rw [hrow]
    simp only [endpointLift,Equiv.symm_apply_apply]
  · rfl

omit [Fintype P] in
private theorem supply_lt (x y : Supplied (N i) id v) :
    suppliedRow (union N) id ⟨i,v⟩ (parallelName rows) (portRows copies portID) (supplied N i v x) <
      suppliedRow (union N) id ⟨i,v⟩ (parallelName rows) (portRows copies portID) (supplied N i v y) ↔
    suppliedRow (N i) id v (rows i) portID x < suppliedRow (N i) id v (rows i) portID y := by
  have keyVal {Q : Type} {widths : Q → ℕ} {M' n' : ℕ} (L : Network D Q widths) (c : L.Site)
      (r : L.Edge ↪ Fin M') (p : Q ↪ Fin n') (z : Supplied L id c) :
      suppliedRow L id c r p z = (finSumFinEquiv (key L c r p z)).val := by cases z <;> rfl
  let l := key (N i) v (rows i) portID
  have hg (t : Supplied (N i) id v) :
      suppliedRow (union N) id ⟨i,v⟩ (parallelName rows) (portRows copies portID) (supplied N i v t) =
      (finSumFinEquiv (Sum.map (endpointLift i) (flat i) (l t))).val :=
    (keyVal (union N) _ _ _ (supplied N i v t)).trans (congrArg (fun r => (finSumFinEquiv r).val) (key_eq N rows portID i v t))
  exact Iff.trans (Iff.of_eq (congrArg₂ (fun a b : ℕ => a < b) (hg x) (hg y))) ((sum_lt _ _ (endpoint_lt i) (flat_lt i) (l x) (l y)).trans
    (Iff.of_eq (congrArg₂ (fun a b : ℕ => a < b) (keyVal (N i) v (rows i) portID x).symm (keyVal (N i) v (rows i) portID y).symm)))

private theorem start_eq {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (a : A ↪ ℕ) (b : B ↪ ℕ)
    (wa : A → ℕ) (wb : B → ℕ) (lt : ∀ x y, b (e x) < b (e y) ↔ a x < a y)
    (width : ∀ x, wb (e x) = wa x) (x : A) :
    CellSlabs.start b wb (e x) = CellSlabs.start a wa x := by
  unfold CellSlabs.start
  rw [←e.sum_comp]
  exact Finset.sum_congr rfl (fun y _ => by simp only [lt,width])

private theorem supply_start (u : Supplied (N i) id v) :
    CellSlabs.start (suppliedRow (union N) id ⟨i,v⟩ (parallelName rows) (portRows copies portID))
      (suppliedWidth (union N) id ⟨i,v⟩) (supplied N i v u) =
    CellSlabs.start (suppliedRow (N i) id v (rows i) portID) (suppliedWidth (N i) id v) u :=
  start_eq (supplied N i v) _ _ _ _ (supply_lt N rows portID i v) (supplyWidth N i v) u

omit [Fintype P] in
private theorem ext_base :
    externalBase (union N) id ⟨i,v⟩ (fun _ => 0) = externalBase (N i) id v (fun _ => 0) := by
  simp only [externalBase,siteSize,Finset.sum_const_zero,Nat.add_zero,guessed N i v]

/-- The full local address of a shared loop or supplied endpoint in the parallel pack. -/
theorem wireStart_eq (z : Incident (N i) v) :
    wireStart (Network.parallel N) (parallelName rows) (portRows copies portID) ⟨i,v⟩ (incident N i v z) =
    wireStart (N i) (rows i) portID v z := by
  unfold wireStart wireBase
  by_cases h : (N i).src z.val = (N i).dst z.val
  · have h' : id ((union N).src (incident N i v z).val) = id ((union N).dst (incident N i v z).val) :=
      congrArg (Sigma.mk i) h
    rw [dite_eq_left h',dite_eq_left (show id ((N i).src z.val) = id ((N i).dst z.val) from h)]
    have both : (N i).src z.val = v ∧ (N i).dst z.val = v := by rcases z.property with hv|hv <;> simp_all
    exact start_eq (loops N i v) _ _ _ _ (fun x y => flat_lt i (rows i x.val) (rows i y.val))
      (fun _ => rfl) ⟨z.val,both⟩
  · have h' : id ((union N).src (incident N i v z).val) ≠ id ((union N).dst (incident N i v z).val) :=
      fun eqn => h (Sigma.mk.inj_iff.mp eqn |>.2 |> eq_of_heq)
    rw [dite_eq_right h',dite_eq_right (show id ((N i).src z.val) ≠ id ((N i).dst z.val) from h),ext_base N i v]
    exact congrArg (_ + ·) (supply_start N rows portID i v (.inl ⟨⟨z.val,h⟩,z.property⟩))

/-- The full local address of a supplied argument port in the parallel pack. -/
theorem portStart_eq (u : Attached (N i) v) :
    portStart (Network.parallel N) (parallelName rows) (portRows copies portID) ⟨i,v⟩ (attached N i v u) =
    portStart (N i) (rows i) portID v u := by
  unfold portStart portBase
  rw [ext_base N i v]
  exact congrArg (_ + ·) (supply_start N rows portID i v (.inr u))

end Packing.Inherited.Parallel

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0005a
section


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedPlacementTies
section
/-! # Final compressed incidence ties in the owning cell

Each persistent site receives one staging slab for its complete finite state.
One contiguous equality per live cable or port binds its incidence region to
the cell's canonical assignment. A loop has one equality, and empty-width
rows are harmless. The ties fix exactly the incidence bits, for arbitrary
choices of all remaining site work bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open Crossing CellAddresses CellSparse
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)

/-- One final binding row per cable or attached argument at a virtual site. -/
abbrev Row (v : N.Site) := Incident N v ⊕ Attached N v

/-- Number of lanes tied by this single final binding row. -/
def width (v : N.Site) : Row N v → ℕ := Sum.elim (fun e => N.width e.val) (fun p => bits p.val)

/-- Persistent site's intrinsic start for the incident word. -/
noncomputable def localStart (v : N.Site) : Row N v → ℕ :=
  Sum.elim (wireStart N edgeID portID v) (portStart N edgeID portID v)

/-- Start of the same physical word in its owning cell's guessed or supplied regions. -/
noncomputable def physicalStart (v : {v : N.Site // cell v = c}) : Row N v.val → ℕ :=
  Sum.elim (wireBase N cell c edgeID portID (fun u => (state u).size) v)
    (portBase N cell c edgeID portID (fun u => (state u).size) v)

noncomputable abbrev offset (v : {v : N.Site // cell v = c}) :=
  siteBase N cell c siteID (fun u => (state u).size) v

/-- One contiguous equality tying a site's staged word to the real shared cable or port. -/
noncomputable def tie (v : {v : N.Site // cell v = c}) (r : Row N v.val) : Record :=
  .equal 1 (width N v.val r) ⟨offset N cell c siteID state v+(state v.val).work+localStart N edgeID portID v.val r,0,1⟩
    ⟨physicalStart N cell c edgeID portID state v r,0,1⟩

/-- Directory order uses the stable sparse IDs of the cables followed by the stable port IDs. -/
def rowID (v : N.Site) : Row N v ↪ Fin (M+np) :=
  ((((Function.Embedding.subtype _).trans edgeID).sumMap ((Function.Embedding.subtype _).trans portID))).trans finSumFinEquiv.toEmbedding

/-- Live rows at one site, in public ID order. -/
noncomputable def ordered (v : N.Site) : List (Row N v) :=
  let _ := LinearOrder.lift' (rowID N edgeID portID v) (rowID N edgeID portID v).injective
  Finset.univ.sort

/-- Final binding rows for the complete persistent input region. -/
noncomputable def ties (v : {v : N.Site // cell v = c}) : List Record :=
  (ordered N edgeID portID v.val).map (tie N cell c siteID edgeID portID state v)

/-- Each live wire and port has one record, including any empty word. -/
theorem length_ties (v : {v : N.Site // cell v = c}) :
    (ties N cell c siteID edgeID portID state v).length =
    Fintype.card (Incident N v.val) + Fintype.card (Attached N v.val) := by
  simp only [ties,List.length_map,ordered,Finset.length_sort,Finset.card_univ,Fintype.card_sum]

/-- The full width of the binding rows equals the site's complete incoming array. -/
theorem sum_width (v : N.Site) : (∑ r : Row N v, width N v r) = incoming N v := by
  have h := Fintype.card_congr (sourceOrder N (Fintype.equivFin N.Edge).toEmbedding (Fintype.equivFin P).toEmbedding v)
  simp only [InputLane,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin] at h
  simpa only [Row,Fintype.sum_sum_type,width,Sum.elim_inl,Sum.elim_inr] using h

private noncomputable def ord (v : N.Site) (r : Row N v) (j : Fin (width N v r)) : Fin (incoming N v) :=
  match r with
  | .inl e => sourceOrder N edgeID portID v (.inl ⟨e,j⟩)
  | .inr p => sourceOrder N edgeID portID v (.inr ⟨p,j⟩)

private theorem ord_val (v : N.Site) (r : Row N v) (j : Fin (width N v r)) :
    (ord N edgeID portID v r j).val = localStart N edgeID portID v r+j.val := by
  rcases r with e|p
  · exact wireOrdinal N edgeID portID v e j
  · exact portOrdinal N edgeID portID v p j

variable (v : {v : N.Site // cell v = c}) (hs : (state v.val).incoming = incoming N v.val)
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c (fun u => (state u).size)) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool)

abbrev aux := fun u => (state u).size
noncomputable abbrev bankBits := lookup (bank N cell c (aux N state) g a x)

/-- Incoming vector that the physical assignment presents to the private site. -/
noncomputable def canonical : Fin (incoming N v.val) → Bool :=
  inputWords N edgeID portID v.val (fun e j => (wire N cell c edgeID portID v e j).elim g x)
    (fun p j => x (Packing.CellAddresses.port N cell c edgeID portID v p j))

/-- Incoming portion of the guessed site slab, in its exact local order. -/
noncomputable def staged (j : Fin (incoming N v.val)) : Bool :=
  siteWords N cell c siteID (aux N state) a v (Fin.natAdd (state v.val).work (Fin.cast hs.symm j))

private theorem physical_at (r : Row N v.val) (j : Fin (width N v.val r)) :
    bankBits N cell c state g a x (physicalStart N cell c edgeID portID state v r+j.val) =
      canonical N cell c edgeID portID v g x (ord N edgeID portID v.val r j) := by
  rcases r with e|p
  · exact (wire_at N cell c edgeID portID (aux N state) g a x v e j).trans
      (inputWords_wire N edgeID portID v.val (fun t k => (wire N cell c edgeID portID v t k).elim g x)
        (fun t k => x (Packing.CellAddresses.port N cell c edgeID portID v t k)) e j).symm
  · exact (port_at N cell c edgeID portID (aux N state) g a x v p j).trans
      (inputWords_port N edgeID portID v.val (fun t k => (wire N cell c edgeID portID v t k).elim g x)
        (fun t k => x (Packing.CellAddresses.port N cell c edgeID portID v t k)) p j).symm

private theorem staged_at (r : Row N v.val) (j : Fin (width N v.val r)) :
    bankBits N cell c state g a x (offset N cell c siteID state v+(state v.val).work+localStart N edgeID portID v.val r+j.val) =
    staged N cell c siteID state v hs a (ord N edgeID portID v.val r j) := by
  let z := Fin.natAdd (state v.val).work (Fin.cast hs.symm (ord N edgeID portID v.val r j))
  have loc : z.val = (state v.val).work + (localStart N edgeID portID v.val r+j.val) := by
    change _ + (ord N edgeID portID v.val r j).val = _
    rw [ord_val]
  have atBit := site_at N cell c (aux N state) siteID g a x v z
  rw [loc] at atBit
  change lookup (bank N cell c (aux N state) g a x)
      (siteBase N cell c siteID (aux N state) v+(state v.val).work+localStart N edgeID portID v.val r+j.val) =
      siteWords N cell c siteID (aux N state) a v z
  simpa only [Nat.add_assoc] using atBit

private theorem tie_iff (boxes : List (List Factor)) (r : Row N v.val) :
    (tie N cell c siteID edgeID portID state v r).Valid boxes (bankBits N cell c state g a x) ↔
    ∀ j : Fin (width N v.val r),
      staged N cell c siteID state v hs a (ord N edgeID portID v.val r j) =
      canonical N cell c edgeID portID v g x (ord N edgeID portID v.val r j) := by
  change (∀ i < 1, ∀ j < _, _ = _) ↔ _
  constructor
  · intro valid j
    have eq := valid 0 Nat.zero_lt_one j.val j.isLt
    simp only [Port.atBit,Nat.mul_zero,Nat.add_zero,Nat.mul_one] at eq
    exact (staged_at N cell c siteID edgeID portID state v hs g a x r j).symm.trans
      (eq.trans (physical_at N cell c edgeID portID state v g a x r j))
  · intro valid i _ j hj
    have eq := (staged_at N cell c siteID edgeID portID state v hs g a x r ⟨j,hj⟩).trans
      ((valid ⟨j,hj⟩).trans (physical_at N cell c edgeID portID state v g a x r ⟨j,hj⟩).symm)
    simpa only [Port.atBit,Nat.mul_zero,Nat.add_zero,Nat.mul_one] using eq

/-- Satisfying all final sparse ties is exactly equality of the staged and physical incoming vectors. -/
theorem ties_valid (boxes : List (List Factor)) :
    (∀ r ∈ ties N cell c siteID edgeID portID state v, r.Valid boxes (bankBits N cell c state g a x)) ↔
      staged N cell c siteID state v hs a = canonical N cell c edgeID portID v g x := by
  simp only [ties,List.forall_mem_map,ordered,Finset.mem_sort,Finset.mem_univ,true_implies,tie_iff N cell c siteID edgeID portID state v hs g a x]
  constructor
  · intro h
    funext j
    obtain ⟨t,rfl⟩ := (sourceOrder N edgeID portID v.val).surjective j
    rcases t with ⟨e,k⟩|⟨p,k⟩
    · exact h (.inl e) k
    · exact h (.inr p) k
  · intro h r j
    exact congrFun h _

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedPlacementSum
section
/-! # Eliminating the final canonical incidence staging

For each assignment of the cell's internal wires, the sparse ties force one
incidence word vector at each site. Its earlier private work remains free.
The packed cell-wide staging sum therefore factors into the actual private
site sums, with all multiplicities and weights retained.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open Crossing CellAddresses CellSparse
open scoped Classical

def extent (s : Site) (z : Fin s.size → Bool) (j : ℕ) : Bool :=
  if h : j < s.size then z ⟨j,h⟩ else false

noncomputable def slabValue {R : Type*} [Zero R] (s : Site) (weight : List (Bool × Option ℕ) → R)
    (input : Fin s.incoming → Bool) (z : Fin s.size → Bool) : R :=
  if (fun j => z (Fin.natAdd s.work j)) = input then (s.observe (extent s z)).elim 0 weight else 0

private theorem sum_slab {R : Type*} [AddCommMonoid R] (s : Site) (weight : List (Bool × Option ℕ) → R)
    (input : Fin s.incoming → Bool) :
    (∑ z, slabValue s weight input z) = s.value weight input := by
  have split : (∑ z : Fin s.size → Bool, slabValue s weight input z) =
      ∑ gx : (Fin s.work → Bool) × (Fin s.incoming → Bool), slabValue s weight input (Fin.append gx.1 gx.2) :=
    ((Fin.appendEquiv (α := Bool) s.work s.incoming).sum_comp (slabValue s weight input)).symm
  rw [split,Fintype.sum_prod_type]
  unfold Site.value
  apply Finset.sum_congr rfl
  intro g _
  have h (x : Fin s.incoming → Bool) : slabValue s weight input (Fin.append g x) =
      if x = input then (s.observe (bits g x)).elim 0 weight else 0 := by
    unfold slabValue
    rw [show (fun j => Fin.append g x (Fin.natAdd s.work j)) = x from funext (Fin.append_right g x)]
    rfl
  change (∑ x, slabValue s weight input (Fin.append g x)) = _
  simp_rw [h]
  simp

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)
variable {R : Type*} [CommSemiring R] (weight : N.Site → List (Bool × Option ℕ) → R)
    (merged : List (List Factor)) (base : N.Site → ℕ) (g : Fin (guessedSize N cell c) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool)

abbrev sizes := fun v => (state v).size
noncomputable abbrev address (v : {v : N.Site // cell v = c}) := siteBase N cell c siteID (sizes N state) v

/-- Contribution of a physically located site program and all of its final binding rows on the cell bank. -/
noncomputable def siteFactor (v : {v : N.Site // cell v = c}) (a : Fin (siteSize N cell c (sizes N state)) → Bool) : R :=
  let bankBits := lookup (bank N cell c (sizes N state) g a x)
  if ∀ r ∈ ties N cell c siteID edgeID portID state v, r.Valid merged bankBits then
    ((state v.val).placedObserve merged (address N cell c siteID state v) (base v.val) bankBits).elim 0 (weight v.val)
  else 0

variable (hs : ∀ v, (state v).incoming = incoming N v) (loc : ∀ v, (state v).Local)
    (fit : ∀ v r, r ∈ (state v).rows → r.BoxRefFits (state v).boxes.length)
    (span : ∀ v : {v : N.Site // cell v = c}, base v.val + (state v.val).boxes.length ≤ merged.length)
    (get : ∀ v : {v : N.Site // cell v = c}, ∀ j < (state v.val).boxes.length,
      merged.getD (base v.val+j) [] = (state v.val).boxes.getD j [])
    (fixed : ∀ v : {v : N.Site // cell v = c}, ∀ o ∈ (state v.val).directory.occurrences,
      o.factor.shift (address N cell c siteID state v) = o.factor)

noncomputable abbrev expected (v : {v : N.Site // cell v = c}) :=
  canonical N cell c edgeID portID v g x ∘ Fin.cast (hs v.val)

include loc fit span get fixed in
theorem siteFactor_eq (v : {v : N.Site // cell v = c}) (a : Fin (siteSize N cell c (sizes N state)) → Bool) :
    siteFactor N cell c siteID edgeID portID state weight merged base g x v a =
    slabValue (state v.val) (weight v.val) (expected N cell c edgeID portID state g x hs v)
      (siteWords N cell c siteID (sizes N state) a v) := by
  let s := state v.val
  let z := siteWords N cell c siteID (sizes N state) a v
  let off := address N cell c siteID state v
  let bankBits := lookup (bank N cell c (sizes N state) g a x)
  have guards : (∀ r ∈ ties N cell c siteID edgeID portID state v, r.Valid merged bankBits) ↔
      (fun j => z (Fin.natAdd s.work j)) = expected N cell c edgeID portID state g x hs v := by
    refine (ties_valid N cell c siteID edgeID portID state v (hs v.val) g a x merged).trans ?_
    constructor
    · intro eq
      funext j
      exact congrFun eq (Fin.cast (hs v.val) j)
    · intro eq
      funext j
      exact congrFun eq (Fin.cast (hs v.val).symm j)
  have value_eq : s.placedObserve merged off (base v.val) bankBits = s.observe (extent s z) := by
    rw [s.placed_observe merged off (base v.val) (fit v.val) (span v) (get v) (fixed v) bankBits]
    apply loc v.val
    intro j hj
    rw [extent,dite_eq_left hj]
    exact site_at N cell c (sizes N state) siteID g a x v ⟨j,hj⟩
  unfold siteFactor slabValue
  exact if_congr guards (congrArg (Option.elim · 0 (weight v.val)) value_eq) rfl

set_option maxHeartbeats 900000 in
include loc fit span get fixed in
/-- Eliminating all final staging guesses yields exactly the tensor's local product
for this cell, with the shared internal wire assignment held fixed. -/
theorem sum_siteFactor (table : N.Tables R)
    (models : ∀ v, (state v).Models N edgeID portID v (hs v) (weight v) table) :
    (∑ a, ∏ v : {v : N.Site // cell v = c},
      siteFactor N cell c siteID edgeID portID state weight merged base g x v a) =
    CellAddresses.factor N cell c edgeID portID table g x := by
  let term := fun z : ∀ v : {v : N.Site // cell v = c}, Fin ((state v.val).size) → Bool =>
    ∏ v, slabValue (state v.val) (weight v.val) (expected N cell c edgeID portID state g x hs v) (z v)
  calc
    _ = ∑ a, term (siteWords N cell c siteID (sizes N state) a) := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.prod_congr rfl; intro v _
      exact siteFactor_eq N cell c siteID edgeID portID state weight merged base g x hs loc fit span get fixed v a
    _ = ∑ z, term z := (siteWords N cell c siteID (sizes N state)).sum_comp term
    _ = ∏ v : {v : N.Site // cell v = c}, ∑ z : Fin ((state v.val).size) → Bool,
        slabValue (state v.val) (weight v.val) (expected N cell c edgeID portID state g x hs v) z :=
      (Fintype.prod_sum (fun (v : {v : N.Site // cell v = c}) z =>
        slabValue (state v.val) (weight v.val) (expected N cell c edgeID portID state g x hs v) z)).symm
    _ = CellAddresses.factor N cell c edgeID portID table g x := by
      unfold CellAddresses.factor
      apply Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
      intro v _
      exact (sum_slab (state v.val) (weight v.val) (expected N cell c edgeID portID state g x hs v)).trans
        (models v.val (fun e j => (wire N cell c edgeID portID v e j).elim g x) (fun p j => x (Packing.CellAddresses.port N cell c edgeID portID v p j)))

include loc fit span get fixed in
/-- The complete sum of the physically relocated programs and their sparse bindings is
the contracted cell tensor on its actual crossing words and attached exterior ports. -/
theorem sum_cell [Fintype C] [DecidableEq C]
    (position : C → {z : EuclideanSpace ℝ (Fin D) // ‖z‖ ≤ 1}) (table : N.Tables R)
    (models : ∀ v, (state v).Models N edgeID portID v (hs v) (weight v) table)
    (w : ∀ e : Boundary N cell c, Fin (N.width e.val.val) → Bool)
    (args : ∀ u : {u : P // cell (N.attach u) = c}, Fin (bits u.val) → Bool) :
    let values : ∀ u : Supplied N cell c, Fin (suppliedWidth N cell c u) → Bool := fun u =>
      match u with | .inl e => w e | .inr p => args p
    let x := (suppliedWords N cell c edgeID portID).symm values
    (∑ g, ∑ a, ∏ v : {v : N.Site // cell v = c},
      siteFactor N cell c siteID edgeID portID state weight merged base g x v a) =
    N.cellTables cell position table c w args := by
  intro values x
  refine (Finset.sum_congr rfl (fun g _ => ?_)).trans (sum_factor N cell c edgeID portID position table w args)
  refine Eq.trans ?_ (sum_siteFactor N cell c siteID edgeID portID state
    weight merged base g x hs loc fit span get fixed table models)
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedTieFields
section
/-! # Numeric fields of the installed final incidence ties

Both half-open intervals of a tie fit the physical assignment bank. The
proof uses the ends of the allocated words, including a zero-width word at
the very end of its region. The finite row IDs determine ordering only.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open Crossing CellAddresses CellSparse
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)
    (v : {v : N.Site // cell v = c})

/-- The physical cable or port word ends within the owning cell's three allocated regions. -/
theorem physicalStart_end_le (r : Row N v.val) :
    physicalStart N cell c edgeID portID state v r + width N v.val r ≤
      guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c := by
  let aux := fun u => (state u).size
  cases r with
  | inl e =>
    change wireBase N cell c edgeID portID aux v e + N.width e.val ≤
      externalBase N cell c aux + suppliedSize N cell c
    unfold wireBase
    split
    · apply (CellSlabs.end_le_capacity _ _ _).trans
      change guessedSize N cell c ≤ guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c
      omega
    · rw [Nat.add_assoc]
      exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _
  | inr p =>
    change portBase N cell c edgeID portID aux v p + bits p.val ≤
      externalBase N cell c aux + suppliedSize N cell c
    rw [portBase,Nat.add_assoc]
    exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _

/-- The staged copy of the row ends within the site's actual allocated slab. -/
theorem stagedStart_end_le (hin : (state v.val).incoming = incoming N v.val) (r : Row N v.val) :
    siteBase N cell c siteID (fun u => (state u).size) v + (state v.val).work +
      localStart N edgeID portID v.val r + width N v.val r ≤
      guessedSize N cell c + siteSize N cell c (fun u => (state u).size) := by
  have localEnd : localStart N edgeID portID v.val r + width N v.val r ≤ incoming N v.val := by
    cases r with
    | inl e => exact wireEnd_le N edgeID portID v.val e
    | inr p => exact portEnd_le N edgeID portID v.val p
  have h := siteBase_fits N cell c siteID (fun u => (state u).size) v
  change siteBase N cell c siteID (fun u => (state u).size) v + ((state v.val).work+(state v.val).incoming) ≤ _ at h
  rw [hin] at h
  omega

/-- All numeric guard fields of one installed equality are bounded by the bank
length plus one. The extra one also covers the unit lane stride when the bank is empty. -/
theorem tie_guardBound (hin : (state v.val).incoming = incoming N v.val) (r : Row N v.val) :
    (tie N cell c siteID edgeID portID state v r).GuardBound
      (guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c + 1) := by
  have hl := stagedStart_end_le N cell c siteID edgeID portID state v hin r
  have hr := physicalStart_end_le N cell c edgeID portID state v r
  let U := guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c + 1
  change 1 ≤ U ∧ width N v.val r ≤ U ∧
    (siteBase N cell c siteID (fun u => (state u).size) v+(state v.val).work+localStart N edgeID portID v.val r ≤ U ∧
      0 ≤ U ∧ 1 ≤ U) ∧ (physicalStart N cell c edgeID portID state v r ≤ U ∧ 0 ≤ U ∧ 1 ≤ U)
  dsimp only [U]
  omega

/-- Every installed final tie satisfies the compact guard bound, in its actual public row order. -/
theorem ties_guardBound (hin : (state v.val).incoming = incoming N v.val) (r : Record)
    (hr : r ∈ ties N cell c siteID edgeID portID state v) :
    r.GuardBound (guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c + 1) := by
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp hr
  exact tie_guardBound N cell c siteID edgeID portID state v hin row

/-- The full transported fields of every final binding record satisfy the same local bound. -/
theorem ties_recordFields (hin : (state v.val).incoming = incoming N v.val) (r : Record)
    (hr : r ∈ ties N cell c siteID edgeID portID state v) :
    Packet.RecordFields r (guessedSize N cell c + siteSize N cell c (fun u => (state u).size) +
      suppliedSize N cell c + 1) := by
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp hr
  exact ⟨tie_guardBound N cell c siteID edgeID portID state v hin row,trivial⟩

/-- The transported equality has nine scalar fields regardless of its width and base addresses. -/
theorem ties_record_length (r : Record) (hr : r ∈ ties N cell c siteID edgeID portID state v) :
    (Packet.record r).length = 9 := by
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp hr
  rfl

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedMergeField
section
/-! # Signed observation products of merged physical directories

The scalar of a guarded one-copy factor is zero when its table read rejects.
Multiplication of these scalars in record order handles both unsuccessful
private reads and successful selections of a zero field entry. The combined
directory checks one public count for each actual field position. Its signed
weight times the executed power scanner is the product of the site scalars
exactly on the matching counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.MergeField

open CellSparse

open scoped Classical

variable {K : Type*} [Field K] (values : ℕ → K)

/-- The field value of all successful private reads after the local record checks. -/
noncomputable def guarded (D : Directory) (bank : ℕ → Bool) : K :=
  if ∀ r ∈ D.records, r.Valid D.boxes bank then (D.observations bank).elim 0 (fieldWeight values) else 0

private theorem observations_eq (D : Directory) (bank : ℕ → Bool) :
    (D.observations bank).elim 0 (fieldWeight values) =
      (D.occurrences.map (fun o => (o.factor.observe bank o.offset o.copy).elim 0 (fieldEntry values))).prod := by
  have h := OAI.Computability.BorderVNP.Packing.BottomRepeat.mapM_product D.occurrences (fun o => o.factor.observe bank o.offset o.copy) (fieldEntry values)
  exact (congrArg ((D.observations bank).elim 0) (funext (fieldWeight_eq_prod values))).trans h

private theorem guarded_product {A : Type*} (sites : List A) (ok : A → Prop) [DecidablePred ok] (f : A → K) :
    (if ∀ i ∈ sites, ok i then (sites.map f).prod else 0) =
    (sites.map (fun i => if ok i then f i else 0)).prod := by
  induction sites with
  | nil => simp
  | cons i sites ih =>
    by_cases hi : ok i
    · simp only [List.forall_mem_cons,hi,true_and,List.map_cons,List.prod_cons,ite_true,←ih]
      split <;> simp
    · simp [hi]

/-- Physical concatenation multiplies all local values in the actual stable order,
including rejection and zero-weight choices. Every local row sees the common box table. -/
theorem guarded_merge {A : Type*} (sites : List A) (boxes : A → List (List Factor))
    (rows : A → List Record) (reports : List (List ℕ)) (bank : ℕ → Bool) :
    guarded values (Directory.mergeSites sites boxes rows reports) bank =
    (sites.map (fun i => guarded values ⟨sites.flatMap boxes,rows i,[]⟩ bank)).prod := by
  let merged := sites.flatMap boxes
  let localDir := fun i => (⟨merged,rows i,[]⟩ : Directory)
  let ok := fun i => ∀ r ∈ rows i, r.Valid merged bank
  let f := fun i => ((localDir i).observations bank).elim 0 (fieldWeight values)
  have valid : (∀ r ∈ (Directory.mergeSites sites boxes rows reports).records,
      r.Valid (Directory.mergeSites sites boxes rows reports).boxes bank) ↔ ∀ i ∈ sites, ok i := by
    simp only [Directory.mergeSites,List.forall_mem_flatMap,ok,merged]
  have product : ((Directory.mergeSites sites boxes rows reports).observations bank).elim 0 (fieldWeight values) =
      (sites.map f).prod := by
    rw [observations_eq values,Directory.mergeSites_occurrences]
    let score := fun o : Occurrence => (o.factor.observe bank o.offset o.copy).elim 0 (fieldEntry values)
    have split (is : List A) :
        ((is.flatMap (fun i => (localDir i).occurrences)).map score).prod = (is.map f).prod := by
      induction is with
      | nil => rfl
      | cons i is ih =>
        simp only [List.flatMap_cons,List.map_append,List.prod_append,List.map_cons,List.prod_cons,ih]
        exact congrArg (· * _) (observations_eq values (localDir i) bank).symm
    exact split sites
  unfold guarded
  rw [if_congr valid product rfl]
  let _ : DecidablePred ok := fun i => List.decidableBAll (Record.Valid merged bank) (rows i)
  exact guarded_product sites ok f

/-- Report words match the actual aggregate read. A rejected table read needs no report choice. -/
def Matches (D : Directory) (bank : ℕ → Bool) : Prop :=
  ∀ obs, D.observations bank = some obs → countsValid bank D.reportedCounts obs

variable [Fintype K]

/-- Actual checker output times the finite-field power scanner on the reported bit lists. -/
noncomputable def checked (D : Directory) (bank : ℕ → Bool) (v : Fin D.reportedCounts.length → K) : K :=
  let counts := fun i : Fin D.reportedCounts.length => D.reportedCounts[i].map bank
  (D.weight bank : K) * FieldStack.productPaths (FieldPowers.program v) FieldPowers.factor (fun _ => 1)
    (1+∑ i, (2*(counts i).length+2)) (.visit (Fin.last _)) counts

/-- The exact count gate between the executed scanner and the unrestricted signed factor product. -/
theorem checked_eq (D : Directory) (bank : ℕ → Bool) (v : Fin D.reportedCounts.length → K) :
    checked D bank v = if Matches D bank then guarded (FieldPowers.entry v) D bank else 0 := by
  unfold checked
  rw [FieldPowers.cell_weight]
  unfold Matches guarded
  cases he : D.observations bank with
  | none => simp
  | some obs =>
    by_cases hg : ∀ r ∈ D.records, r.Valid D.boxes bank
    · by_cases hc : countsValid bank D.reportedCounts obs
      · simp [hc,fieldWeight]
      · simp [hc]
    · simp [hg]

/-- The common counts filter a product of individual site field factors. -/
theorem checked_merge {A : Type*} (sites : List A) (boxes : A → List (List Factor))
    (rows : A → List Record) (reports : List (List ℕ)) (bank : ℕ → Bool) (v : Fin reports.length → K) :
    let D := Directory.mergeSites sites boxes rows reports
    checked D bank v = if Matches D bank then
      (sites.map (fun i => guarded (FieldPowers.entry v) ⟨sites.flatMap boxes,rows i,[]⟩ bank)).prod else 0 := by
  dsimp only
  exact (checked_eq (Directory.mergeSites sites boxes rows reports) bank v).trans
    (if_congr Iff.rfl (guarded_merge (FieldPowers.entry v) sites boxes rows reports bank) rfl)

end Packing.Inherited.MergeField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSubdivisionSlices
section
/-! # Exact incidence intervals at a retained site of a wire subdivision

A former source reads hop zero; a destination reads the last hop. When a
subdivided loop returns to its source, the old table's single word comes from
hop zero. Equality relays test all adjacent hops separately. Exterior ports
keep their original attachments. One whole-word interval per nonempty input
binds the old sparse tape to the corresponding new physical lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing Placement
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (route : N.WireRoutes) (v : N.Site)
local notation "G" => N.subdivide route

/-- Source-first endpoint choice of the subdivided local table, including self-loops. -/
noncomputable def endpoint (e : Incident N v) : Incident G (.inl v) :=
  if h : N.src e.val = v then ⟨⟨e.val,0⟩,Or.inl (congrArg Sum.inl h)⟩
  else ⟨⟨e.val,Fin.last _⟩,Or.inr (by simp [Network.subdivide,e.property.resolve_left h])⟩

omit [Fintype P] in
/-- The subdivided table always reads a word of exactly the old width. -/
@[simp] theorem endpoint_width (e : Incident N v) : (G).width (endpoint N route v e).val = N.width e.val := by
  unfold endpoint
  split <;> rfl

/-- An exterior port keeps its old name and attaches to the retained source site. -/
def attached (p : Attached N v) : Attached G (.inl v) := ⟨p.val,congrArg Sum.inl p.property⟩

/-- The actual new incident word used by the prior site table. -/
noncomputable def nextRow : Row N v → Row G (.inl v) :=
  Sum.map (endpoint N route v) (attached N route v)

variable (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide route).Edge ↪ Fin n) (portID : P ↪ Fin np)

/-- One physical copy from a chosen endpoint word into its old site-local input slot. -/
noncomputable def slice (r : Row N v) : Slice :=
  ⟨localStart N oldID portID v r,localStart G newID portID (.inl v) (nextRow N route v r),width N v r⟩

/-- The public rows are emitted in source ID order. Empty old words consume no records. -/
noncomputable def cuts : List Slice :=
  ((ordered N oldID portID v).filter fun r => decide (0 < width N v r)).map (slice N route v oldID newID portID)

/-- The location of each old input bit in the newly presented incidence array. -/
noncomputable def nextLane : InputLane N v → InputLane G (.inl v)
  | .inl ⟨e,j⟩ => .inl ⟨endpoint N route v e,Fin.cast (endpoint_width N route v e).symm j⟩
  | .inr ⟨p,j⟩ => .inr ⟨attached N route v p,j⟩

/-- Project the subdivided incidence vector onto the old source-first table input. -/
noncomputable def read : Fin (incoming N v) → Fin (incoming G (.inl v)) :=
  sourceOrder G newID portID (.inl v) ∘ nextLane N route v ∘ (sourceOrder N oldID portID v).symm

theorem limits (r : Row N v) :
    (slice N route v oldID newID portID r).oldStart+width N v r ≤ incoming N v ∧
    (slice N route v oldID newID portID r).newStart+width N v r ≤ incoming G (.inl v) := by
  cases r with
  | inl e =>
    refine ⟨wireEnd_le N oldID portID v e,?_⟩
    change wireStart G newID portID (.inl v) (endpoint N route v e) + N.width e.val ≤ _
    rw [←endpoint_width N route v e]
    exact wireEnd_le G newID portID (.inl v) (endpoint N route v e)
  | inr p =>
    exact ⟨portEnd_le N oldID portID v p,portEnd_le G newID portID (.inl v) (attached N route v p)⟩

private theorem lane (r : Row N v) (j : Fin (width N v r)) :
    ∃ k : Fin (incoming N v), k.val = (slice N route v oldID newID portID r).oldStart+j.val ∧
      (read N route v oldID newID portID k).val = (slice N route v oldID newID portID r).newStart+j.val := by
  cases r with
  | inl e =>
    refine ⟨sourceOrder N oldID portID v (.inl ⟨e,j⟩),wireOrdinal N oldID portID v e j,?_⟩
    simp only [read,Function.comp_apply,Equiv.symm_apply_apply,nextLane]
    exact wireOrdinal G newID portID (.inl v) (endpoint N route v e) _
  | inr p =>
    refine ⟨sourceOrder N oldID portID v (.inr ⟨p,j⟩),portOrdinal N oldID portID v p j,?_⟩
    simp only [read,Function.comp_apply,Equiv.symm_apply_apply,nextLane]
    exact portOrdinal G newID portID (.inl v) (attached N route v p) j

private theorem has_cut (r : Row N v) (positive : 0 < width N v r) :
    slice N route v oldID newID portID r ∈ cuts N route v oldID newID portID := by
  apply List.mem_map.mpr ⟨r,?_,rfl⟩
  apply List.mem_filter.mpr
  exact ⟨by simp [ordered],decide_eq_true positive⟩

/-- The sparse whole-word rows cover exactly the canonical reading of every old bit. -/
theorem covers : Covers (incoming N v) (incoming G (.inl v)) (cuts N route v oldID newID portID)
    (read N route v oldID newID portID) := by
  refine { oldFit := ?old, newFit := ?new, agrees := ?agrees, covers := ?covers }
  case old =>
    rintro p hp
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
    exact (limits N route v oldID newID portID r).1
  case new =>
    rintro p hp
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
    exact (limits N route v oldID newID portID r).2
  case agrees =>
    rintro p hp
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
    intro j
    obtain ⟨k,ho,hn⟩ := lane N route v oldID newID portID r j
    exact (congrArg (fun t => (read N route v oldID newID portID t).val) (Fin.ext ho).symm).trans hn
  case covers =>
    intro k
    obtain ⟨a,rfl⟩ := (sourceOrder N oldID portID v).surjective k
    rcases a with ⟨e,j⟩ | ⟨p,j⟩
    · exact ⟨_,has_cut N route v oldID newID portID (.inl e) (Nat.zero_lt_of_lt j.isLt),j,
        (wireOrdinal N oldID portID v e j).symm⟩
    · exact ⟨_,has_cut N route v oldID newID portID (.inr p) (Nat.zero_lt_of_lt j.isLt),j,
        (portOrdinal N oldID portID v p j).symm⟩

/-- One record per nonempty old incidence, independent of each represented word's width. -/
theorem cuts_count : (cuts N route v oldID newID portID).length ≤
    Fintype.card (Incident N v)+Fintype.card (Attached N v) := by
  simp only [cuts,List.length_map]
  exact (List.length_filter_le ..).trans_eq (by simp [ordered,Row])

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedPlacementWork
section


/-! # The canonical complete staging tape for an arbitrary original work tape

Each original site keeps every private choice. Its additional incoming slots
have one legal filling, computed from the independently supplied cable ends
and external ports. The sparse final ties recognize exactly these complete
tapes. This gives a pointwise correspondence before contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open Crossing CellAddresses CellSparse

open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)
    (hs : ∀ v, (state v).incoming = incoming N v)

/-- Actual original work choices of all fine sites assigned to one cell. -/
abbrev Work := ∀ v : {v : N.Site // cell v = c}, Fin (state v.val).work → Bool

variable (g : Fin (guessedSize N cell c) → Bool) (x : Fin (suppliedSize N cell c) → Bool)


/-- Insert the complete actual incident words into the physical staging tape. -/
noncomputable def install (w : Work N cell c state) : Fin (siteSize N cell c (sizes N state)) → Bool :=
  (siteWords N cell c siteID (sizes N state)).symm fun v =>
    Fin.append (w v) (canonical N cell c edgeID portID v g x ∘ Fin.cast (hs v.val))

/-- The intrinsic work portion of each complete slab. -/
noncomputable def extract (a : Fin (siteSize N cell c (sizes N state)) → Bool) : Work N cell c state :=
  fun v j => siteWords N cell c siteID (sizes N state) a v (Fin.castAdd (state v.val).incoming j)

/-- The site at its real staging interval reads its old work followed by the actual incoming words. -/
theorem read_install (w : Work N cell c state) (v : {v : N.Site // cell v = c}) :
    siteWords N cell c siteID (sizes N state) (install N cell c siteID edgeID portID state hs g x w) v =
    Fin.append (w v) (canonical N cell c edgeID portID v g x ∘ Fin.cast (hs v.val)) :=
  congrFun ((siteWords N cell c siteID (sizes N state)).apply_symm_apply _) v

/-- No old private choice is lost when the forced incidence bits are inserted. -/
theorem extract_install (w : Work N cell c state) :
    extract N cell c siteID state (install N cell c siteID edgeID portID state hs g x w) = w := by
  funext v j
  unfold extract
  rw [read_install,Fin.append_left]

/-- The final equality records recognize exactly the image of the installation map. -/
theorem install_iff (boxes : List (List Factor)) (a : Fin (siteSize N cell c (sizes N state)) → Bool) :
    (∀ v : {v : N.Site // cell v = c}, ∀ r ∈ ties N cell c siteID edgeID portID state v,
      r.Valid boxes (lookup (bank N cell c (sizes N state) g a x))) ↔
    install N cell c siteID edgeID portID state hs g x (extract N cell c siteID state a) = a := by
  constructor
  · intro checks
    apply (siteWords N cell c siteID (sizes N state)).injective
    funext v
    rw [read_install]
    apply funext
    refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · exact Fin.append_left _ _ j
    · rw [Fin.append_right]
      have h := (ties_valid N cell c siteID edgeID portID state v (hs v.val) g a x boxes).mp (checks v)
      exact (congrFun h (Fin.cast (hs v.val) j)).symm
  · intro eq v
    apply (ties_valid N cell c siteID edgeID portID state v (hs v.val) g a x boxes).mpr
    funext j
    unfold staged
    rw [←eq,read_install,Fin.append_right]
    rfl

variable {R : Type*} [CommSemiring R] (weight : N.Site → List (Bool × Option ℕ) → R)
    (merged : List (List Factor)) (base : N.Site → ℕ)
    (loc : ∀ v, (state v).Local) (fit : ∀ v r, r ∈ (state v).rows → r.BoxRefFits (state v).boxes.length)
    (span : ∀ v : {v : N.Site // cell v = c}, base v.val + (state v.val).boxes.length ≤ merged.length)
    (get : ∀ v : {v : N.Site // cell v = c}, ∀ j < (state v.val).boxes.length,
      merged.getD (base v.val+j) [] = (state v.val).boxes.getD j [])
    (fixed : ∀ v : {v : N.Site // cell v = c}, ∀ o ∈ (state v.val).directory.occurrences,
      o.factor.shift (siteBase N cell c siteID (sizes N state) v) = o.factor)

include loc fit span get fixed in
/-- On each installed tape, the physically placed program has the field contribution of
this exact earlier work tape, with neither its sign nor its selected entries discarded. -/
theorem siteFactor_install (w : Work N cell c state) (v : {v : N.Site // cell v = c}) :
    siteFactor N cell c siteID edgeID portID state weight merged base g x v
      (install N cell c siteID edgeID portID state hs g x w) =
    ((state v.val).observe (Inherited.bits (w v) (canonical N cell c edgeID portID v g x ∘ Fin.cast (hs v.val)))).elim 0 (weight v.val) := by
  rw [siteFactor_eq N cell c siteID edgeID portID state weight merged base g x hs loc fit span get fixed,read_install]
  unfold slabValue
  rw [show (fun j => Fin.append (w v) (canonical N cell c edgeID portID v g x ∘ Fin.cast (hs v.val))
    (Fin.natAdd (state v.val).work j)) = canonical N cell c edgeID portID v g x ∘ Fin.cast (hs v.val) from
    funext (Fin.append_right _ _)]
  rw [ite_eq_left rfl]
  rfl

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedMergeRows
section


/-! # Merged site rows on the actual value stack with report operands

The cell's report words may follow the full guessed and supplied bank. All
staged incidence ties stay inside the preceding physical region. The site's
guarded observations read only its finite slab. Consequently appending these
operand bits preserves every local contribution before the count scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open CellSparse CellAddresses Crossing
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
    (portID : P ↪ Fin np) (state : N.Site → Site)

noncomputable abbrev off (v : {v : N.Site // cell v = c}) := siteBase N cell c siteID (sizes N state) v
noncomputable abbrev capacity := externalBase N cell c (sizes N state) + suppliedSize N cell c

/-- A live site's contribution to the final merged row list. -/
noncomputable def siteRows (base : N.Site → ℕ) (v : {v : N.Site // cell v = c}) : List Record :=
  (state v.val).placedRows (off N cell c siteID state v) (base v.val) ++ ties N cell c siteID edgeID portID state v

theorem off_fits (v : {v : N.Site // cell v = c}) :
    off N cell c siteID state v+(state v.val).size ≤ capacity N cell c state :=
  (siteBase_fits N cell c siteID (sizes N state) v).trans (Nat.le_add_right _ _)

private theorem source_fits (v : {v : N.Site // cell v = c}) (r : Row N v.val) :
    physicalStart N cell c edgeID portID state v r + width N v.val r ≤ capacity N cell c state := by
  rcases r with e|p
  · change wireBase N cell c edgeID portID (sizes N state) v e + N.width e.val ≤ _
    unfold wireBase
    split
    · exact (CellSlabs.end_le_capacity _ _ _).trans
        ((Nat.le_add_right (guessedSize N cell c) (siteSize N cell c (sizes N state))).trans (Nat.le_add_right _ _))
    · rw [Nat.add_assoc]
      exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _
  · change portBase N cell c edgeID portID (sizes N state) v p + bits p.val ≤ _
    rw [portBase,Nat.add_assoc]
    exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _

private theorem local_fits (v : N.Site) (r : Row N v) :
    localStart N edgeID portID v r + width N v r ≤ incoming N v := by
  rcases r with e|p
  · exact wireEnd_le N edgeID portID v e
  · exact portEnd_le N edgeID portID v p

variable (hs : ∀ v, (state v).incoming = incoming N v)
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c (sizes N state)) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool)

noncomputable abbrev region := bank N cell c (sizes N state) g a x

theorem read_prefix (tail : List Bool) (j : ℕ) (hj : j < capacity N cell c state) :
    lookup (region N cell c state g a x ++ tail) j = lookup (region N cell c state g a x) j := by
  have h : j < (region N cell c state g a x).length := by
    simpa only [region,bank,List.length_append,List.length_ofFn,capacity,externalBase,Nat.add_assoc] using hj
  simp only [lookup,List.head?_drop,List.getElem?_append_left h]

include hs in
theorem tie_read (v : {v : N.Site // cell v = c}) (r : Row N v.val) (boxes : List (List Factor)) (tail : List Bool) :
    (tie N cell c siteID edgeID portID state v r).Valid boxes (lookup (region N cell c state g a x ++ tail)) ↔
    (tie N cell c siteID edgeID portID state v r).Valid boxes (lookup (region N cell c state g a x)) := by
  change (∀ i < 1, ∀ j < _, _ = _) ↔ (∀ i < 1, ∀ j < _, _ = _)
  apply forall_congr'; intro i
  apply imp_congr_right; intro _
  apply forall_congr'; intro j
  apply imp_congr_right; intro hj
  have endS := off_fits N cell c siteID state v
  have hsize := hs v.val
  have endI := local_fits N edgeID portID v.val r
  have endP := source_fits N cell c edgeID portID state v r
  change off N cell c siteID state v+((state v.val).work+(state v.val).incoming) ≤ _ at endS
  have h₁ : off N cell c siteID state v+(state v.val).work+localStart N edgeID portID v.val r+j <
      capacity N cell c state := by omega
  have h₂ : physicalStart N cell c edgeID portID state v r+j < capacity N cell c state := by omega
  simp only [Port.atBit,Nat.mul_zero,Nat.add_zero,Nat.mul_one,
    read_prefix N cell c state g a x tail _ h₁,read_prefix N cell c state g a x tail _ h₂]

theorem rows_observations (merged : List (List Factor)) (base : N.Site → ℕ)
    (v : {v : N.Site // cell v = c}) (bankBits : ℕ → Bool) :
    (⟨merged,siteRows N cell c siteID edgeID portID state base v,[]⟩ : Directory).observations bankBits =
    ((state v.val).placedDirectory merged (off N cell c siteID state v) (base v.val)).observations bankBits := by
  unfold Directory.observations
  congr 1
  have none (xs : List (Row N v.val)) : xs.flatMap (fun _ => ([] : List Occurrence)) = [] := by
    induction xs <;> simp_all
  simp only [Directory.occurrences,siteRows,List.flatMap_append,ties,List.flatMap_map,tie,none,List.append_nil,Site.placedDirectory]

variable {K : Type*} [Field K] (values : ℕ → K) (merged : List (List Factor)) (base : N.Site → ℕ)
    (loc : ∀ v, (state v).Local) (fit : ∀ v r, r ∈ (state v).rows → r.BoxRefFits (state v).boxes.length)
    (span : ∀ v : {v : N.Site // cell v = c}, base v.val + (state v.val).boxes.length ≤ merged.length)
    (get : ∀ v : {v : N.Site // cell v = c}, ∀ j < (state v.val).boxes.length,
      merged.getD (base v.val+j) [] = (state v.val).boxes.getD j [])
    (fixed : ∀ v : {v : N.Site // cell v = c}, ∀ o ∈ (state v.val).directory.occurrences,
      o.factor.shift (off N cell c siteID state v) = o.factor)

include hs loc fit span get fixed in
/-- The local row list of a merged cell on its stack with arbitrary trailing reports
evaluates to the same signed site contribution as the true physical bank. -/
theorem guarded_siteRows (v : {v : N.Site // cell v = c}) (tail : List Bool) :
    MergeField.guarded values ⟨merged,siteRows N cell c siteID edgeID portID state base v,[]⟩
        (lookup (region N cell c state g a x ++ tail)) =
    siteFactor N cell c siteID edgeID portID state (fun _ => fieldWeight values) merged base g x v a := by
  let s := state v.val
  let off := off N cell c siteID state v
  let pre := region N cell c state g a x
  let after := lookup (pre++tail)
  let before := lookup pre
  let bindings := ties N cell c siteID edgeID portID state v
  have ht : (∀ r ∈ bindings, r.Valid merged after) ↔ ∀ r ∈ bindings, r.Valid merged before := by
    simp only [bindings,ties,List.forall_mem_map]
    apply forall_congr'; intro r
    exact imp_congr_right fun _ => tie_read N cell c siteID edgeID portID state hs g a x v r merged tail
  have ho : s.placedObserve merged off (base v.val) after = s.placedObserve merged off (base v.val) before := by
    rw [s.placed_observe merged off (base v.val) (fit _) (span v) (get v) (fixed v) after,
        s.placed_observe merged off (base v.val) (fit _) (span v) (get v) (fixed v) before]
    apply loc v.val
    intro j hj
    exact read_prefix N cell c state g a x tail _ ((Nat.add_lt_add_left hj off).trans_le (off_fits N cell c siteID state v))
  have hrows : (∀ r ∈ siteRows N cell c siteID edgeID portID state base v, r.Valid merged after) ↔
      (∀ r ∈ s.placedRows off (base v.val), r.Valid merged after) ∧ ∀ r ∈ bindings, r.Valid merged after :=
    List.forall_mem_append
  unfold MergeField.guarded
  rw [rows_observations N cell c siteID edgeID portID state merged base v after]
  by_cases hb : ∀ r ∈ bindings, r.Valid merged before
  · have hb' := ht.mpr hb
    have he : (∀ r ∈ siteRows N cell c siteID edgeID portID state base v, r.Valid merged after) ↔
        ∀ r ∈ s.placedRows off (base v.val), r.Valid merged after := hrows.trans (and_iff_left hb')
    unfold siteFactor
    rw [ite_eq_left hb,←ho]
    unfold Site.placedObserve
    dsimp only [Site.placedDirectory]
    by_cases hr : ∀ r ∈ s.placedRows off (base v.val), r.Valid merged after
    · rw [ite_eq_left (he.mpr hr),ite_eq_left hr]
    · rw [ite_eq_right (mt he.mp hr),ite_eq_right hr]; rfl
  · have hn := mt ht.mp hb
    unfold siteFactor
    rw [ite_eq_right hb,ite_eq_right (fun h => hn (hrows.mp h).2)]

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0018a
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepCoupling
section
/-! # Chronological choices of the signed pre-cell evaluation

Expose the actual states at the route, owned-group and bottom-report boundaries.
The geometry circuit's interpreter admits a free-input opcode in its static code.
On the physical table with zero free inputs its successful trace draws no bits.
A single such trace suffices to recover the public prefix of every joint return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally


variable {dim b h K sym w : ℕ}
variable (id : TableEntry dim b h K sym → ℕ)
variable (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

abbrev ownerProgram := TeamRows.ownedGroups dim b h K sym
abbrev groupProgram := scheduleGroups dim (selectorWidth dim K h)

/-- Native profile, geometric placements, row checks and physical routing directory. -/
def schedule (dim K h : ℕ) : Code := beforeRoute epochPlacement (scheduleGroups dim (selectorWidth dim K h))

/-- Post-scatter banks and report control records prepared from actual incoming bits. -/
def controls : Code := .block [Padding.verify,HostScatter.program,Packing.BundleDirectory.program,CellControlRows.program]

/-- Assemble the actual compact cell tasks from the published report and host-cell banks. -/
def arguments : Code := .block [FragmentRows.program,FragmentBucket.program,TypedTaskBuilder.program,CellPacket.Supplement.Batch.entry,
  SparseExterior.prepare,TypedBatch.entry]

/-- Task-record construction and the supplemental writes before typed serialization. -/
def beforeTyped : Code := .block [FragmentRows.program,FragmentBucket.program,TypedTaskBuilder.program,CellPacket.Supplement.Batch.entry,
  SparseExterior.prepare]

/-- The producer and serializer touch exactly the same event sequence as the compact
argument stage in the actual signed evaluator. -/
theorem arguments_split {s m es t mt} :
    Runs pub mac arguments s m es t mt ↔ Runs pub mac (.seq beforeTyped TypedBatch.entry) s m es t mt :=
  Runs.block_append_iff (a := [FragmentRows.program,FragmentBucket.program,TypedTaskBuilder.program,CellPacket.Supplement.Batch.entry,
  SparseExterior.prepare])
    (b := [TypedBatch.entry]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

noncomputable abbrev prepared := prepareExpansion epochPlacement (groupProgram (dim := dim) (K := K) (h := h))
  (signedInputs id (ownerProgram (dim := dim) (b := b) (h := h) (K := K) (sym := sym)))

abbrev following {c : Code} {s : Bank w} {m : Memory w}
    (p : Returns c pub mac s m) (d : Code) := Returns d pub mac p.val.2.1 p.val.2.2

/-- One real return at each cut of the evaluation before the private calls. Each
later stage begins in the exact register bank and memory produced by its predecessor. -/
structure Visits (s : Bank w) (m : Memory w) where
  /-- Fitted profile and concrete emitted public tables. -/
  profile : Returns (schedule dim K h) pub mac s m
  /-- Complete four-pass routing return. -/
  routing : following pub mac profile route
  /-- Installed constant words and cube recipe tables. -/
  constants : following pub mac routing (CubeConstants.install id)
  /-- Owned packet and singleton scans. -/
  owned : following pub mac constants (TeamRows.ownedGroups dim b h K sym)
  /-- Zero tail checks, host copies and emitted cell controls. -/
  controls : following pub mac owned SignedPrep.controls
  /-- Actual bottom report choices. -/
  reports : following pub mac controls DiagonalTallyCellReports.prepareCellReports
  /-- Serialized arguments to the private cell dispatcher. -/
  arguments : following pub mac reports SignedPrep.arguments

theorem input_iff (owned : Code) {s m es t mt} :
    Runs pub mac (signedInputs id owned) s m es t mt ↔
      Runs pub mac (.seq (CubeConstants.install id) (.seq owned (.seq controls
        (.seq DiagonalTallyCellReports.prepareCellReports arguments)))) s m es t mt := by
  let a := [Padding.verify,HostScatter.program,Packing.BundleDirectory.program,CellControlRows.program]
  let l := [DiagonalTallyCellReports.prepareCellReports,FragmentRows.program,FragmentBucket.program,TypedTaskBuilder.program,
    CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]
  change Runs pub mac (.seq _ (.seq owned (.block (a++l)))) _ _ _ _ _ ↔
    Runs pub mac (.seq _ (.seq owned (.seq (.block a) (.block l)))) _ _ _ _ _
  simp only [Runs.seq_iff, Runs.block_append_iff (a := a) (b := l) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)]

theorem cut {c : Code} {s m} (p q : Returns c pub mac s m) {l l' : List (TeamRAM.Event w)}
    (e : p.val.1 ++ l = q.val.1 ++ l') : p=q ∧ l=l' := by
  obtain ⟨ev,st,mm⟩ := p.property.eq_of_shared_events q.property e
  exact ⟨Subtype.ext (Prod.ext ev (Prod.ext st mm)),List.append_cancel_left (ev ▸ e)⟩

/-- The five physical phases after routing, up to the completed private call arguments. -/
noncomputable def inputVisitsEquiv (owned : Code) (s : Bank w) (m : Memory w) :
    (Σ c : Returns (CubeConstants.install id) pub mac s m,
      Σ o : following pub mac c owned, Σ d : following pub mac o controls,
      Σ f : following pub mac d DiagonalTallyCellReports.prepareCellReports, following pub mac f arguments) ≃
      Returns (signedInputs id owned) pub mac s m := by
  let go (v : Σ c : Returns (CubeConstants.install id) pub mac s m,
      Σ o : following pub mac c owned, Σ d : following pub mac o controls,
      Σ f : following pub mac d DiagonalTallyCellReports.prepareCellReports, following pub mac f arguments) :
      Returns (signedInputs id owned) pub mac s m :=
    ⟨(v.1.val.1 ++ (v.2.1.val.1 ++ (v.2.2.1.val.1 ++ (v.2.2.2.1.val.1 ++ v.2.2.2.2.val.1))),v.2.2.2.2.val.2),
      (input_iff id pub mac owned).mpr (v.1.property.seq (v.2.1.property.seq
        (v.2.2.1.property.seq (v.2.2.2.1.property.seq v.2.2.2.2.property))))⟩
  refine Equiv.ofBijective go ⟨?_,?_⟩
  · rintro ⟨c,o,d,f,a⟩ ⟨c',o',d',f',a'⟩ eq
    have vals := congrArg Subtype.val eq
    change (c.val.1 ++ (o.val.1 ++ (d.val.1 ++ (f.val.1 ++ a.val.1))),a.val.2) =
      (c'.val.1 ++ (o'.val.1 ++ (d'.val.1 ++ (f'.val.1 ++ a'.val.1))),a'.val.2) at vals
    obtain ⟨head,last⟩ := Prod.mk.inj vals
    obtain ⟨rfl,head⟩ := cut pub mac c c' head
    obtain ⟨rfl,head⟩ := cut pub mac o o' head
    obtain ⟨rfl,head⟩ := cut pub mac d d' head
    obtain ⟨rfl,head⟩ := cut pub mac f f' head
    obtain rfl : a=a' := Subtype.ext (Prod.ext head last)
    rfl
  · rintro ⟨⟨es,z,mz⟩,run⟩
    obtain ⟨_,_,_,_,rfl,rc,rest⟩ := Runs.seq_iff.mp ((input_iff id pub mac owned).mp run)
    obtain ⟨_,_,_,_,rfl,ro,rest⟩ := Runs.seq_iff.mp rest
    obtain ⟨_,_,_,_,rfl,rd,rest⟩ := Runs.seq_iff.mp rest
    obtain ⟨_,_,_,_,rfl,rf,ra⟩ := Runs.seq_iff.mp rest
    exact ⟨⟨⟨(_,_,_),rc⟩,⟨(_,_,_),ro⟩,⟨(_,_,_),rd⟩,⟨(_,_,_),rf⟩,⟨(_,_,_),ra⟩⟩,rfl⟩

/-- The input constructor appends the five concrete traces in visitation order. -/
theorem inputVisitsEquiv_val (owned : Code) {s m}
    (c : Returns (CubeConstants.install id) pub mac s m)
    (o : following pub mac c owned) (d : following pub mac o controls)
    (f : following pub mac d DiagonalTallyCellReports.prepareCellReports) (a : following pub mac f arguments) :
    (inputVisitsEquiv id pub mac owned s m ⟨c,o,d,f,a⟩).val =
      (c.val.1 ++ (o.val.1 ++ (d.val.1 ++ (f.val.1 ++ a.val.1))),a.val.2) := rfl

theorem preparation_iff {s m es t mt} : Runs pub mac (prepared id) s m es t mt ↔
    Runs pub mac (.seq (schedule dim K h) (.seq route (signedInputs id (TeamRows.ownedGroups dim b h K sym)))) s m es t mt :=
  Runs.block_append_iff (a := [epochPlacement,Packing.Directory.ISA.program,scheduleGroups dim (selectorWidth dim K h)])
    (b := [route,signedInputs id (TeamRows.ownedGroups dim b h K sym)]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

/-- Every successful native preparation gives one chronological sequence of physical
stage returns, including its exact final bank and memory. This also covers early
rejection in any individual stage. -/
noncomputable def visitsEquiv (s : Bank w) (m : Memory w) :
    Visits id pub mac s m ≃ Returns (prepared id) pub mac s m := by
  let go (v : Visits id pub mac s m) : Returns (prepared id) pub mac s m :=
    ⟨(v.profile.val.1 ++ (v.routing.val.1 ++ (v.constants.val.1 ++ (v.owned.val.1 ++
      (v.controls.val.1 ++ (v.reports.val.1 ++ v.arguments.val.1))))),v.arguments.val.2),
      (preparation_iff id pub mac).mpr (v.profile.property.seq (v.routing.property.seq
        ((input_iff id pub mac _).mpr (v.constants.property.seq (v.owned.property.seq
          (v.controls.property.seq (v.reports.property.seq v.arguments.property)))))))⟩
  refine Equiv.ofBijective go ⟨?_,?_⟩
  · rintro ⟨p,r,c,o,d,f,a⟩ ⟨p',r',c',o',d',f',a'⟩ eq
    have vals := congrArg Subtype.val eq
    change (p.val.1++(r.val.1++(c.val.1++(o.val.1++(d.val.1++(f.val.1++a.val.1))))),a.val.2) =
      (p'.val.1++(r'.val.1++(c'.val.1++(o'.val.1++(d'.val.1++(f'.val.1++a'.val.1))))),a'.val.2) at vals
    obtain ⟨head,last⟩ := Prod.mk.inj vals
    obtain ⟨rfl,head⟩ := cut pub mac p p' head
    obtain ⟨rfl,head⟩ := cut pub mac r r' head
    obtain ⟨rfl,head⟩ := cut pub mac c c' head
    obtain ⟨rfl,head⟩ := cut pub mac o o' head
    obtain ⟨rfl,head⟩ := cut pub mac d d' head
    obtain ⟨rfl,head⟩ := cut pub mac f f' head
    obtain rfl : a=a' := Subtype.ext (Prod.ext head last)
    rfl
  · rintro ⟨⟨es,z,mz⟩,run⟩
    obtain ⟨_,_,_,_,rfl,rp,rest⟩ := Runs.seq_iff.mp ((preparation_iff id pub mac).mp run)
    obtain ⟨_,_,_,_,rfl,rr,inputs⟩ := Runs.seq_iff.mp rest
    obtain ⟨_,_,_,_,rfl,rc,rest⟩ := Runs.seq_iff.mp ((input_iff id pub mac _).mp inputs)
    obtain ⟨_,_,_,_,rfl,ro,rest⟩ := Runs.seq_iff.mp rest
    obtain ⟨_,_,_,_,rfl,rd,rest⟩ := Runs.seq_iff.mp rest
    obtain ⟨_,_,_,_,rfl,rf,ra⟩ := Runs.seq_iff.mp rest
    exact ⟨⟨⟨(_,_,_),rp⟩,⟨(_,_,_),rr⟩,⟨(_,_,_),rc⟩,⟨(_,_,_),ro⟩,
      ⟨(_,_,_),rd⟩,⟨(_,_,_),rf⟩,⟨(_,_,_),ra⟩⟩,rfl⟩

/-- Concatenation of the seven real event streams and exact final state. -/
theorem visitsEquiv_val {s m} (v : Visits id pub mac s m) :
    (visitsEquiv id pub mac s m v).val =
    (v.profile.val.1 ++ (v.routing.val.1 ++ (v.constants.val.1 ++ (v.owned.val.1 ++
      (v.controls.val.1 ++ (v.reports.val.1 ++ v.arguments.val.1))))),v.arguments.val.2) := rfl

/-- The joint cut exposes the real register bank and complete RAM passed to the private cells. -/
theorem visitsEquiv_outState {s m} (v : Visits id pub mac s m) :
    (visitsEquiv id pub mac s m v).val.2 = v.arguments.val.2 := rfl

/-- Each of the seven native stages is charged on its own true event stream. -/
theorem cost {s m} (v : Visits id pub mac s m) :
    traceCost (visitsEquiv id pub mac s m v).val.1 =
      traceCost v.profile.val.1 + (traceCost v.routing.val.1 + (traceCost v.constants.val.1 +
        (traceCost v.owned.val.1 + (traceCost v.controls.val.1 +
          (traceCost v.reports.val.1 + traceCost v.arguments.val.1))))) := by
  simp only [visitsEquiv_val,Transmission.cost_append]

/-- The three disjoint choice streams following the public profile. -/
structure Tapes where
  /-- Choice bits read by the co-located transfers during routing. -/
  transfer : List Bool
  /-- Choice bits read while scanning the team’s owned packets and singleton slots. -/
  owned : List Bool
  /-- Choice bits read by the bottom report producer. -/
  report : List Bool
  deriving DecidableEq

/-- Bits read by co-located transfers, private packet/singleton slots, and bottom reports. -/
def tapes {s m} (v : Visits id pub mac s m) : Tapes :=
  ⟨v.routing.val.1.flatMap TeamRAM.Event.choices,v.owned.val.1.flatMap TeamRAM.Event.choices,
    v.reports.val.1.flatMap TeamRAM.Event.choices⟩

/-- An actual ordinary return on an empty private tape is the unique return
from that state, even when the interpreter contains dormant choice opcodes. -/
theorem return_eq_of_empty {c : Code} {s m} (native : c.nativeOnly=true) (p r : Returns c pub mac s m)
    (noBits : p.val.1.flatMap TeamRAM.Event.choices=[]) : p=r := by
  have same := DiagonalResidueRAM.unique_returns (c.program_tag_native native) p.property r.property
    (tail := r.val.1.flatMap TeamRAM.Event.choices) (tail' := []) (by simp [noBits])
  exact Subtype.ext (Prod.ext same.1 (Prod.ext same.2.1 same.2.2))

theorem schedule_native (n K h : ℕ) : (schedule n K h).nativeOnly=true := by
  simp only [schedule,beforeRoute,Code.block,Code.nativeOnly,groups_native,
      show epochPlacement.nativeOnly=true by decide,show Packing.Directory.ISA.program.nativeOnly=true by decide,Bool.and_self]

/-- The complete private stream of the returned preparation, after stripping its
unique public prefix and all deterministic state construction. -/
theorem choices {s m} (p : Returns (schedule dim K h) pub mac s m)
    (empty : p.val.1.flatMap TeamRAM.Event.choices=[]) (v : Visits id pub mac s m) :
    (visitsEquiv id pub mac s m v).val.1.flatMap TeamRAM.Event.choices =
    (tapes id pub mac v).transfer ++ ((tapes id pub mac v).owned ++ (tapes id pub mac v).report) := by
  have peq := return_eq_of_empty pub mac (schedule_native ..) p v.profile empty
  have const : v.constants.val.1.flatMap TeamRAM.Event.choices=[] :=
    List.flatMap_eq_nil_iff.mpr fun e he => (v.constants.property.unsigned_events (CubeConstants.install_unsigned id).1 e he).1
  have first : v.profile.val.1.flatMap TeamRAM.Event.choices=[] := peq ▸ empty
  simp only [visitsEquiv_val,List.flatMap_append,first,const,Pins.noChoices v.controls.property (by decide),
    Pins.noChoices v.arguments.property (by decide),List.append_nil,List.nil_append,tapes]

/-- At fixed physical inputs and substituted pins, two passing triples of stage
choices give distinct complete native preparations. -/
theorem tapes_injective {s m} (p : Returns (schedule dim K h) pub mac s m)
    (empty : p.val.1.flatMap TeamRAM.Event.choices=[]) :
    Function.Injective (tapes id pub mac (s := s) (m := m)) := by
  intro a b eq
  let e := visitsEquiv id pub mac s m
  have same : (e a).val.1.flatMap TeamRAM.Event.choices = (e b).val.1.flatMap TeamRAM.Event.choices := by
    let flat (x : Tapes) := x.transfer ++ (x.owned ++ x.report)
    exact (choices id pub mac p empty a).trans ((congrArg flat eq).trans (choices id pub mac p empty b).symm)
  have ends := DiagonalResidueRAM.unique_returns ((prepared id).program_tag_native (signedPrepare_nativeOnly id))
    (e a).property (e b).property (tail := []) (tail' := []) (congrArg (· ++ []) same)
  exact e.injective (Subtype.ext (Prod.ext ends.1 (Prod.ext ends.2.1 ends.2.2)))

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepReportTail
section
/-! # Physically prepared report assignments before private cell dispatch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyCellReports BorderVNP.Cube

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- All real local continuations from the just-returned owned-group state. -/
abbrev LocalTail (s : Bank w) (m : Memory w) :=
  Σ d : Returns controls pub mac s m,
    Σ r : Returns prepareCellReports pub mac d.val.2.1 d.val.2.2, Returns arguments pub mac r.val.2.1 r.val.2.2

theorem deterministic_eq {c : Code} {s m} (det : c.deterministic=true)
    (x y : Returns c pub mac s m) : x=y := by
  obtain ⟨ev,reg,mem⟩ := x.property.unique_of_deterministic det y.property
  exact Subtype.ext (Prod.ext ev (Prod.ext reg mem))

/-- Reindex the real continuation by the per-cell physical report assignments. A
report is retained precisely when the actual compact task serializer returns at
its own post-report state. Every such state and every chronological bit is kept. -/
noncomputable def checkedReportTailEquiv {s : Bank w} {m : Memory w} (d : Returns controls pub mac s m)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub d.val.2.2 cs q description) :
    let report := assignedReportReturnEquiv seed mac d.val.2.1
    LocalTail pub mac s m ≃ {rows : ReportAssignments cs //
      Nonempty (Returns arguments pub mac (report rows).val.2.1 (report rows).val.2.2)} := by
  intro report
  let localAt (y : Returns controls pub mac s m) :=
    Σ r : Returns prepareCellReports pub mac y.val.2.1 y.val.2.2, Returns arguments pub mac r.val.2.1 r.val.2.2
  let once : localAt d ≃ LocalTail pub mac s m := Equiv.ofBijective (Sigma.mk d) ⟨
    fun _ _ e => eq_of_heq (Sigma.mk.inj e).2,
    fun ⟨d',t⟩ => by
      obtain rfl := deterministic_eq pub mac (by decide) d d'
      exact ⟨t,rfl⟩⟩
  let chooseArgs : (Σ rows : ReportAssignments cs, Returns arguments pub mac (report rows).val.2.1 (report rows).val.2.2) ≃
      {rows : ReportAssignments cs // Nonempty (Returns arguments pub mac (report rows).val.2.1 (report rows).val.2.2)} :=
    { toFun x := ⟨x.1,⟨x.2⟩⟩
      invFun x := ⟨x.val,x.property.some⟩
      left_inv := fun ⟨r,a⟩ => congrArg (Sigma.mk r) (deterministic_eq pub mac (by decide) _ a)
      right_inv _ := rfl }
  exact once.symm.trans ((Equiv.sigmaCongrLeft' report.symm).trans chooseArgs)

/-- If the concrete post-report task buffers fit for every assignment, its physical
argument run closes the acceptance condition. This map retains every report once. -/
noncomputable def allReportTailEquiv {s : Bank w} {m : Memory w} (d : Returns controls pub mac s m)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub d.val.2.2 cs q description)
    (fitted : ∀ rows : ReportAssignments cs, let r := assignedReportReturnEquiv seed mac d.val.2.1 rows
      Nonempty (Returns arguments pub mac r.val.2.1 r.val.2.2)) :
    LocalTail pub mac s m ≃ ReportAssignments cs :=
  (checkedReportTailEquiv pub mac d seed).trans (Equiv.subtypeUnivEquiv fitted)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepPublic
section
/-! # Recovering the public profile from every native signed preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally GeometryFrameEncoding

variable {w dim K h : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}

theorem groups_deterministic (n bits : ℕ) : (scheduleGroups n bits).deterministic=true := by
  simp only [scheduleGroups,Code.block,Code.deterministic,CubeHeaderInstall.install_deterministic,
    show LabelIndex.directoryProgram.deterministic=true by decide,show NativeIntervals.prepare.deterministic=true by decide,
    show CubePowers.install.deterministic=true by decide,show HeaderDecode.program.deterministic=true by decide,
    show CubeLengths.minimum.deterministic=true by decide,show GroupWeights.checkedSchedule.deterministic=true by decide,
    show CellBanks.install.deterministic=true by decide,show PairDirectory.directory.deterministic=true by decide,
    show Transmission.DataWriter.program.deterministic=true by decide,show SharedRows.program.deterministic=true by decide,
    Bool.and_self]

/-- The concrete geometry evaluator runs before any routing operation. The rest
of the public schedule introduces no choices, including all its validation branches. -/
theorem schedule_geometry (p : Returns (schedule dim K h) pub mac s m) :
    ∃ e : Returns GeometryAdvice.reconstruct pub mac s m,
      p.val.1.flatMap TeamRAM.Event.choices=e.val.1.flatMap TeamRAM.Event.choices := by
  have first : Runs pub mac (.seq (.seq GeometryAdvice.reconstruct PrivatePlacement.program)
    (.seq Packing.Directory.ISA.program (scheduleGroups dim (selectorWidth dim K h)))) s m
    p.val.1 p.val.2.1 p.val.2.2 := p.property
  obtain ⟨_,_,es,fs,eq,epoch,rest⟩ := Runs.seq_iff.mp first
  obtain ⟨_,_,a,d,ea,geom,place⟩ := Runs.seq_iff.mp epoch
  have no := Pins.noChoices rest (by
    simp only [Code.deterministic,show Packing.Directory.ISA.program.deterministic=true by decide,
      groups_deterministic,Bool.and_self])
  exact ⟨⟨(_,_,_),geom⟩,by simp only [eq,ea,List.flatMap_append,no,Pins.noChoices place (by decide),List.append_nil]⟩

variable {u o b : ℕ} (f : BroadcastFrame) (a : GeometryAdvice.Stripe) (L : Pins.Layout)
    (P : Pins.ProcessorFields L) (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val)
    (layout : GeometryOutput.Placement pub l base start a.dense src t)
    (physical : GeometryAdvice.PhysicalInput pub m f a L P l base start src t x)

include fit space layout physical in
/-- A returned native public schedule forces its *actual* selected profile to be valid
and consumes zero private bits. The interpreter's free-input instruction is dormant
because the actual physical table has `Fin 0` free inputs. -/
theorem schedule_profile (p : Returns (schedule dim K h) pub mac s m) :
    GeometryOutput.validBit t (Sum.elim x Fin.elim0)=true ∧ p.val.1.flatMap TeamRAM.Event.choices=[] := by
  obtain ⟨g,ge⟩ := schedule_geometry p
  have valid : GeometryOutput.validBit t (Sum.elim x Fin.elim0)=true := by
    cases v : GeometryOutput.validBit t (Sum.elim x Fin.elim0) with
    | false => exact (GeometryAdvice.reconstruct_invalid pub mac s m f a L P l base start src t x
        fit space layout physical v g.property).elim
    | true => rfl
  obtain ⟨es,z,mz,r,_cost,bits,_image⟩ := GeometryAdvice.reconstruct_runs pub mac s m f a L P l base start src t x
    fit space layout physical valid
  let e : Returns GeometryAdvice.reconstruct pub mac s m := ⟨(es,z,mz),r⟩
  have eq := return_eq_of_empty pub mac (by decide) e g bits
  exact ⟨valid,ge.trans ((congrArg (fun p : Returns GeometryAdvice.reconstruct pub mac s m =>
    p.val.1.flatMap TeamRAM.Event.choices) eq).symm.trans bits)⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankProfileBirthCharges
section
/-! # Cumulative costs of the intrinsic origin and terminal programs

Every compressed terminal hook is charged to its own live sewn edge at
that terminal. The origin and terminal work areas have the exact fixed-profile
shape and do not introduce any private factor visit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
  Inherited InheritedBank BankPacket BankJoint BankSite BankCharges CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (a : S)

noncomputable abbrev L := (output e p bin perm positive first q).layout

variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (binName : S → ℕ)

private noncomputable abbrev fields := raw e p bin perm positive first q a siteID edgeID portID

/-- The entire origin directory has precisely its static template and
the selected auxiliary rectangular capacity. -/
theorem origin_charges :
    let s := originSite e p bin perm positive first q a siteID edgeID portID
    let j := blocks p.layout bin perm m a
    s.staticNodes = staticLoad e first (.inl ()) ∧ s.expandedLoad = volume e j (q a).val (.inl ()) := by
  intro s j
  let x := originWords e (fields e p bin perm positive first q a siteID edgeID portID)
  have hrows : s.rows = (format e first (.inl ())).2.map (RecordCode.read x) ++ [] := by
    simp [s,originSite,Site.rows,format,x,fields,emitted,BankJoint.rows]
    rfl
  have h := s.birth_metrics e (fun _ => 0) first (.inl ()) x [] j (q a).val rfl hrows (by simp) trivial
  refine ⟨by simpa using h.1,?_⟩
  have hw : s.work = volume e j (q a).val (.inl ()) := rfl
  rw [← hw]
  simpa only [bankUses,Nat.add_zero] using h.2

/-- The terminal's actual compact hook rows each fit a distinct gather wire
charged at this exact newly inserted terminal. -/
theorem terminal_hooks_le (t : Fin D × Bool) :
    let site := seedSite e p bin perm positive first q a (.inr (.inl t))
    (hookRows e p bin perm positive first q a siteID edgeID portID binName t).length ≤
      tieRows (L e p bin perm positive first q) (gathered e p bin perm positive first q site) site := by
  intro site
  rw [hookRows_length]
  let G := L e p bin perm positive first q
  let Old := {z : p.layout.Edge // bin z = some (perm t.1 a)}
  let E := {c : G.Edge // gathered e p bin perm positive first q site c ∧ (G.src c = site ∨ G.dst c = site)}
  let side (z : Old) := decide (positive z.val = t.2)
  let edge (z : Old) := seedHook e p bin perm a t.1 z (side z)
  have dst (z : Old) : G.dst (edge z) = site := by
    apply (hook_fields e p bin perm positive first q binName a t.1 z (side z)).2.1.trans
    have he : (if side z then positive z.val else !(positive z.val)) = t.2 := by
      cases hp : positive z.val <;> cases ht : t.2 <;> simp [side,hp,ht]
    rw [he]
    rfl
  let f (z : Old) : E := ⟨edge z,trivial,Or.inr (dst z)⟩
  let recover : G.Edge → Option p.layout.Edge :=
    Sum.elim (Sum.elim (fun z => some z.val.1) (fun z => some z.val.1)) (fun _ => none)
  have back (z : Old) : recover (f z).val = some z.val := by
    change recover (seedHook e p bin perm a t.1 z (side z)) = _
    cases side z <;> rfl
  have inj : Function.Injective f := fun x y h =>
    Subtype.ext (Option.some.inj ((back x).symm.trans ((congrArg (fun z : E => recover z.val) h).trans (back y))))
  exact (Fintype.card_le_of_injective f inj).trans (Nat.le_add_right _ _)

/-- Exact costs of the terminal program before relocation. Every additional
word and guard comes from the actual stable cable-ordered hook row list. -/
theorem terminal_charges (t : Fin D × Bool) :
    let s := terminalSite e p bin perm positive first q a siteID edgeID portID binName t
    let rows := hookRows e p bin perm positive first q a siteID edgeID portID binName t
    let v : TemplateSite e := .inr (.inl t)
    s.staticNodes = staticLoad e first v + 1034*rows.length ∧
      s.expandedLoad = volume e (blocks p.layout bin perm m a) (q a).val v := by
  intro s rows v
  let x := terminalWords e (fields e p bin perm positive first q a siteID edgeID portID) t
  have hrows : s.rows = (format e first v).2.map (RecordCode.read x) ++ rows := by
    simp [s,terminalSite,Site.rows,format,x,fields,emitted,BankJoint.rows,v,rows]
    rfl
  have he : ∀ r ∈ rows, ∃ n w a b, r = .equal n w a b := by
    intro r hr
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨_,_,_,_,rfl⟩
  have h := s.birth_metrics e (fun _ => 0) first v x rows (blocks p.layout bin perm m a) (q a).val
    rfl hrows he trivial
  refine ⟨h.1,?_⟩
  have hw : s.work = volume e (blocks p.layout bin perm m a) (q a).val v := rfl
  rw [← hw]
  simpa only [v,bankUses,Nat.add_zero] using h.2

/-- The actual born terminal fits the cumulative static and expanded charges
propagated in the selected physical history. -/
theorem terminal_within (t : Fin D × Bool) (prior payload : p.layout.Site → ℕ) :
    let s := terminalSite e p bin perm positive first q a siteID edgeID portID binName t
    let site := seedSite e p bin perm positive first q a (.inr (.inl t))
    s.staticNodes ≤ nextPrior e p bin perm positive first q prior site ∧
      s.expandedLoad ≤ nextPayload e p bin perm positive first q payload site := by
  obtain ⟨hs,hv⟩ := terminal_charges e p bin perm positive first q a siteID edgeID portID binName t
  refine ⟨hs.le.trans (Nat.add_le_add_left (Nat.mul_le_mul (by decide : 1034 ≤ 1100) ?_) _),hv.le⟩
  exact terminal_hooks_le e p bin perm positive first q a siteID edgeID portID binName t

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankRoundSites
section
/-! # The site programs installed by a complete selected crossing round

Each retained site's next cut list comes in the public pass's actual order.
All newly inserted origin, terminal and paid sites use their intrinsic physical
programs. The exact programs satisfy the cumulative physical load recurrence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
  InheritedBank InheritedProfile CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

noncomputable abbrev L := (output e p bin perm positive first q).layout

variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- The actual persistent programs at all sites of the chosen physical output.
Retained interval lists may be supplied in the stable public sort order. -/
noncomputable def roundSites : (L e p bin perm positive first q).Site → Site
  | .inl v => (old v).retain (incoming (L e p bin perm positive first q) (.inl v)) (cuts v)
  | .inr ⟨a,.inl _⟩ => originSite e p bin perm positive first q a siteID edgeID portID
  | .inr ⟨a,.inr (.inl t)⟩ => terminalSite e p bin perm positive first q a siteID edgeID portID binName t
  | .inr ⟨a,.inr (.inr ⟨i,v⟩)⟩ => PaidSite.physical e p bin perm positive first q a i v edgeID portID position

noncomputable abbrev installed := roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts

/-- Each stored program's current input area has the exact physical size of
its incident cable and external port words. -/
theorem roundSites_incoming (v : (L e p bin perm positive first q).Site) :
    (installed e p bin perm positive first q binName position siteID edgeID portID old cuts v).incoming =
      incoming (L e p bin perm positive first q) v := by
  rcases v with v | ⟨a,(_ | _ | ⟨i,v⟩)⟩ <;> rfl

set_option maxRecDepth 3000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full syntax and expanded work/visit count of every installed program
fit the cumulative fields on this physical layout. Only the length of the
stable cut list enters the size bound. -/
theorem roundSites_charged (prior payload : p.layout.Site → ℕ)
    (hin : ∀ v, (old v).incoming = incoming p.layout v)
    (hold : ∀ v, (old v).staticNodes ≤ prior v ∧ (old v).expandedLoad ≤ payload v)
    (hlen : ∀ v, (cuts v).length = tieRows (L e p bin perm positive first q)
      (gathered e p bin perm positive first q (.inl v)) (.inl v))
    (v : (L e p bin perm positive first q).Site) :
    let s := installed e p bin perm positive first q binName position siteID edgeID portID old cuts v
    s.staticNodes ≤ nextPrior e p bin perm positive first q prior v ∧
      s.expandedLoad ≤ nextPayload e p bin perm positive first q payload v := by
  change SiteShape e p S at v
  rcases v with v | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · dsimp only [installed,roundSites,nextPrior,Sum.elim_inl,nextPayload]
    rw [(old v).staticNodes_retain,(old v).expandedLoad_retain,hlen v,hin v,incoming_eq_widths p.layout v]
    exact ⟨Nat.add_le_add (hold v).1 (Nat.mul_le_mul_right _ (by decide)),Nat.add_le_add_right (hold v).2 _⟩
  · obtain ⟨hs,hv⟩ := origin_charges e p bin perm positive first q a siteID edgeID portID
    exact ⟨hs.le.trans (Nat.le_add_right _ _),hv.le⟩
  · exact terminal_within e p bin perm positive first q a siteID edgeID portID binName t prior payload
  · have h := PaidSite.born_charges e position first i v (blocks p.layout bin perm m a) (q a).val
      (incoming (L e p bin perm positive first q) (.inr ⟨a,.inr (.inr ⟨i,v⟩)⟩))
      (PaidSite.starts e p bin perm positive first q a i v edgeID portID)
    exact ⟨h.1.le.trans (Nat.le_add_right _ _),h.2.le⟩

/-- Every ordering of the canonical emitted cut list has the required physical
length, without any gate assumption concerning the classical cable enumeration. -/
theorem cuts_length_of_perm {oldE : ℕ} (oldID : p.layout.Edge ↪ Fin oldE)
    (sorted : ∀ v, (cuts v).Perm (layerCuts e p bin perm binName positive first q v oldID edgeID portID)) (v : p.layout.Site) :
    (cuts v).length = tieRows (L e p bin perm positive first q)
      (gathered e p bin perm positive first q (.inl v)) (.inl v) :=
  (sorted v).length_eq.trans (layerCuts_length portID e p bin perm binName positive first q v oldID edgeID)

/-- For an actual region, the retained and fresh sparse programs have the
fixed-factor resource bound of the selected crossing's physical records. -/
theorem roundSites_load_le (ex : Bool) (prior payload : p.layout.Site → ℕ)
    (hin : ∀ v, (old v).incoming = incoming p.layout v)
    (hold : ∀ v, (old v).staticNodes ≤ prior v ∧ (old v).expandedLoad ≤ payload v)
    (hlen : ∀ v, (cuts v).length = tieRows (L e p bin perm positive first q)
      (gathered e p bin perm positive first q (.inl v)) (.inl v))
    (test : (L e p bin perm positive first q).Site → Prop) :
    let N := L e p bin perm positive first q
    let site := installed e p bin perm positive first q binName position siteID edgeID portID old cuts
    localRecords N ex (fun v => (site v).staticNodes) (fun v => (site v).expandedLoad) test ≤
      loadMultiplier e * localRecords N ex (Sum.elim prior (fun _ => 0))
        (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)) test := by
  intro N site
  refine le_trans ?_ (output_load_le e p bin perm positive first q ex prior payload test)
  unfold localRecords
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro v _
  have ⟨hs,hp⟩ := roundSites_charged e p bin perm positive first q binName position siteID edgeID portID
    old cuts prior payload hin hold hlen v
  by_cases ht : test v
  · simp only [ht,ite_true]
    cases ex
    · exact Nat.add_le_add_right hs _
    · exact Nat.add_le_add hs (Nat.add_le_add_left hp 1)
  · simp only [ht,ite_false,le_refl]

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedBankRoundSchema
section


/-! # Local box references and selector widths throughout a physical round

Retaining a history adds only equalities. The origin and terminal use fixed
selector widths with the actual histogram alphabet. A new paid box references
its single local table at ordinal zero. These facts supply the preconditions of
the final merged directory and its private profile checker.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse Crossing Shortening Shortening.CombiningStep Shortening.StaticRows
  BankPacket BankJoint InheritedProfile
open scoped Classical


/-- Every stored reference names an existing site-local box, and every profile
has a selector width admitted by the private compiler. -/
def Site.Schema (s : Site) : Prop :=
  ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length ∧ r.ProfileWidthOK

private theorem refs_of_empty (boxes : List (List Factor)) (rs : List Record)
    (empty : Directory.resolvedRows boxes rs = []) (r : Record) (hr : r ∈ rs) :
    r.BoxRefFits boxes.length := by
  cases r with
  | box i b c st =>
    have hm : (⟨b,c,st,boxes.getD i []⟩ : BoxBlock) ∈ Directory.resolvedRows boxes rs :=
      List.mem_filterMap.mpr ⟨_,hr,rfl⟩
    rw [empty] at hm
    cases hm
  | _ => exact trivial

/-- The inherited cut list consists solely of equalities, so local references
and profile widths keep their certified bounds. -/
theorem Site.schema_retain (s : Site) (hs : s.Schema) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).Schema := by
  intro r hr
  rw [s.retain_rows,List.mem_append] at hr
  rcases hr with hr | hr
  · exact hs r hr
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨trivial,trivial⟩

/-- A public box prefix and an absolute bit base keep every stored row well
formed in the larger merged directory. -/
theorem Site.schema_placed (s : Site) (hs : s.Schema) (off base total : ℕ)
    (span : base+s.boxes.length ≤ total) (r : Record) (hr : r ∈ s.placedRows off base) :
    r.BoxRefFits total ∧ r.ProfileWidthOK := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hb,hw⟩ := hs t ht
  have h1 : (t.shift off).BoxRefFits s.boxes.length := by cases t <;> exact hb
  have h2 : (t.shift off).ProfileWidthOK := (t.profileWidthOK_shift off).mpr hw
  refine ⟨Record.rebaseBox_refFits _ h1 span,?_⟩
  cases t <;> exact h2

namespace PaidSite

/-- The born paid box points to its sole one-copy table. All its other rows are
physical wire ties, for every multiplicity, including zero. -/
theorem born_schema {n : ℕ} (w : Fin n → ℕ) (c input : ℕ) (starts : Fin n → ℕ) (f : Factor) :
    (born w c input starts f).Schema := by
  intro r hr
  change r ∈ (born w c input starts f).directory.records at hr
  rw [directory] at hr
  change r ∈ (Paid.rows w).map (RecordCode.read (PaidBinding.fields w c 0 0 (source w c starts))) at hr
  rw [Paid.read_rows,PaidBox.decode,List.map_append,List.mem_append] at hr
  rcases hr with hr | hr
  · rw [List.mem_append] at hr
    rcases hr with hr | hr
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      exact ⟨trivial,trivial⟩
    · simp only [List.map_cons,List.map_nil,List.mem_singleton] at hr
      subst r
      exact ⟨by change 0 < 1; decide,trivial⟩
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨trivial,trivial⟩

end PaidSite

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)


variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- The actual successor programs of every old or new site have valid box
ordinals and profile widths whenever the inherited programs do. -/
theorem roundSites_schema (ho : ∀ v, (old v).Schema) (v : (L e p bin perm positive first q).Site) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts v).Schema := by
  change SiteShape e p S at v
  rcases v with oldV | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · exact (old oldV).schema_retain (ho _) _ _
  · let s := originSite e p bin perm positive first q a siteID edgeID portID
    let x := originWords e (InheritedProfile.raw e p bin perm positive first q a siteID edgeID portID)
    have hr : s.rows = (origin m first).map (RecordCode.read x) := by
      simp [s,originSite,Site.rows,emitted,BankJoint.rows,x]; rfl
    intro r h
    change r ∈ s.rows at h
    rw [hr] at h
    exact ⟨refs_of_empty [] _ (OAI.Computability.BorderVNP.Packing.BankCharges.origin_blocks x first []) _ h,origin_read_widthOK m x first r h⟩
  · let s := terminalSite e p bin perm positive first q a siteID edgeID portID binName t
    let x := terminalWords e (InheritedProfile.raw e p bin perm positive first q a siteID edgeID portID) t
    let tail := hookRows e p bin perm positive first q a siteID edgeID portID binName t
    have hr : s.rows = (terminal m).map (RecordCode.read x) ++ tail := by
      simp [s,terminalSite,Site.rows,emitted,BankJoint.rows,x,tail]; rfl
    intro r h
    change r ∈ s.rows at h
    rw [hr,List.mem_append] at h
    rcases h with h | h
    · exact ⟨refs_of_empty [] _ (OAI.Computability.BorderVNP.Packing.BankCharges.terminal_blocks x []) _ h,terminal_read_widthOK m x r h⟩
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
      exact ⟨trivial,trivial⟩
  · exact PaidSite.born_schema _ _ _ _ _

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0011
section


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedDeliveredPrefix
section
/-! # The raw prefix observed at an actual unvalidated receiver view -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRowSources

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {a q blocks K h : ℕ} {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
variable {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- The common raw prefix of a genuinely transmitted row is resident in either
directed owner view at the actual current cursor. Only the advertised frame and
the fixed prefix width are used, so this also applies to malformed cut lengths
and to prefixes which the selector reader will reject. -/
theorem SharedWriters.raw_prefix (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) (p : Symbols q) (high : Bool)
    (power : ℕ) (m : Memory w) :
    let u := if high then group p.val.2 else group p.val.1
    let l := TeamRowPrepare.Layout.ofShared g u.val
    let k := key (oriented p high)
    let width := rowSelectorBits a q blocks K h decl.1 (Sym2.mk p.val.1 p.val.2)
    let raw := (f.receivedRows g group p).take width
    (∀ j ∈ source l power a, m j = (H u).history.val.2.2 j) →
      raw.length = 2*blocks*(q.choose 2)^a*Tally.selectorWidth a K h ∧
      Resident (source l power a) m (l.view k) raw := by
  intro u l k width raw previous
  let base := if high then g.view p.val.2 p.val.1 else g.view p.val.1 p.val.2
  obtain ⟨_,_,size,lower,upper⟩ := writer.declaredRows frame p
  have resident : Resident (pairRegion g) (H u).history.val.2.2 base (f.receivedRows g group p) := by
    cases high
    · exact lower
    · exact upper
  have ptr : l.view k = base := by
    rw [TeamRowPrepare.Layout.ofShared_view,frame.groups,(key_digits (oriented p high)).1,(key_digits (oriented p high)).2]
    cases high <;> rfl
  have region : Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d)) = pairRegion g := by
    simp only [l,TeamRowPrepare.Layout.ofShared,pairRegion,pow_two]
  have widthFit : width ≤ (f.receivedRows g group p).length := size ▸ Nat.le_add_right ..
  have spelling : raw.length = width := by simp only [raw,List.length_take,Nat.min_eq_left widthFit]
  have lifted : Resident (source l power a) (H u).history.val.2.2 (l.view k) (f.receivedRows g group p) :=
    resident_views (region ▸ ptr ▸ resident)
  refine ⟨spelling.trans ?_,?_⟩
  · rw [show width = _ from Physical.Owned.strict_rowSelectorBits K h decl.1 p]
    simp [Tally.selectorWidth,VPVNP.MotifWidths.selectorBits,Selector]
  · simpa only [rawChunk,List.drop_zero,Nat.add_zero,raw] using
      ((lifted.congr previous).chunk 0 width (Nat.zero_le _))

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenSort
section
/-! # The marked bundle sort in the signed joint geometry return

The signed emitter first publishes routing and private placement views, then
the 37 task controls. Its remaining geometry can place further words before
and after the two marked bundle banks. The positions and six original words
of each retained header are identified from that one physical profile and the
actual placement and receiving-cell memory images.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP VPVNP.BurstRAM VPVNP.VerifierNetwork RoutingISA GeometryFrameEncoding ParseBatchSort
open Packing BottomReports BundleSort RoutingOutputs Crossing CellAddresses CellAddressCircuit
open CellAddressPhysical CellPacketGeometry Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport

variable {S Z : Type*} [Fintype S] [Fintype Z] {s edges n d k w W J A b q o D : ℕ}
variable (banks : CellBanks.Layout) (F : Fields s edges n banks.cells d k w (S ⊕ Bool)) (hk : k ≤ w)
variable (old : Fin J → Fin s) (ports : Fin A → Fin n) (desc gap : ℕ) (shape : Fin J → Shape)
variable (valid : Frame (S ⊕ Bool) Unit) (first : Frame (S ⊕ Bool) (Fin q × Fin w))
variable (rest : Frame (S ⊕ Bool) (Outputs o w)) (sewn : Frame Z S)
variable (primary : Fin 28 → Fin (2^w)) (extra : Fin 9 → Fin (2^w)) (input : Z → Bool)
variable (origin : ℕ) (profile : Memory W) (width : w ≤ W)
include width

/-- A word-addressed portion of the signed profile output contains the two
sort banks of the six original bundle scalars, after all 37 controls and
the preceding geometry words. The routing image is from the same output. -/
theorem profile_headerBanks :
    let headers := withHeaderBanks banks F b old desc gap shape valid rest
    let suffix := GeometryOutput.prepend first headers
    let emit := controlEmitter F hk old ports (withControls extra suffix) sewn primary
    let dest := controlsBase origin edges banks.cells J A+37+q
    let x := (withSewnFields sewn).eval input
    let up := geometryHeaders F old desc (bankConfig banks gap valid) shape
    (∀ i, readings profile (origin+i.val)=value (fun j => emit.eval input (i,j))) →
      Image F old ports x origin (readings profile) ∧
      ∀ i : Fin (2^b+2^b), readings profile (dest+i.val)=value (fun j => (geometry (source banks.cells b up)).eval x (.inl (i,j))) := by
  intro headers suffix emit dest x up words
  obtain ⟨image,_,_⟩ := profile_controls F hk old ports (withControls extra suffix) sewn primary input origin profile width words
  obtain ⟨_,_,tail⟩ := sparse_argument_controls F hk old ports suffix sewn primary extra input origin profile width words
  refine ⟨image,fun i => ?_⟩
  have raw := tail (Fin.natAdd q (i.castAdd o))
  simpa only [suffix,headers,withHeaderBanks,GeometryOutput.prepend_rest,GeometryOutput.prepend_first,
    Fin.val_natAdd,Fin.val_castAdd,headerBanks,Frame.select_eval,Nat.add_assoc,dest,up,x] using raw

variable {P : Type} [Fintype P] {bits : P → ℕ} {N M : Network D P bits}
variable (retain : Retains N M) (cell : M.Site → Fin banks.cells) (aux : M.Site → ℕ)
variable (siteID : M.Site ↪ Fin s) (edgeID : M.Edge ↪ Fin edges) (portID : P ↪ Fin n)
variable (original : Fin J → N.Site) (live : Fin A → P)

/-- The actual signed profile output, native private-prefix image, and native
cell-bank directory determine the marker ranks and the ordered six-word header
groups. The absolute header slot fits by the real cell's reserved input width. -/
theorem profile_header_sections (frame : ℕ) (placed mid : ℕ → ℕ)
    (rect : banks.cells+6*J+banks.cells ≤ 2^b) (keysFit : banks.cells < 2^k)
    (positionsFit : 2^b ≤ 2^w) (fitBanks : banks.Fits w)
    (descFit : desc < 2^w) (scanFit : 2^Nat.clog 2 J*desc < 2^w) (copies : ∀ i, (shape i).copies < 2^w)
    (stride : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^w)
    (codes : ∀ c, (F.cells c).val=c.val)
    (room : ∀ c, guessedSize M cell c+siteSize M cell c aux+suppliedSize M cell c < 2^w) :
    let x := (withSewnFields sewn).eval input
    let host := fun i => retain.site (original i)
    let old := siteID ∘ host
    let l := privateLayout frame origin edges banks.cells J desc gap
    let after := banks.written mid banks.cells
    let hs := fun i => geometryHeader retain siteID F (x:=x) l after banks.dest original i
      (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
    let headers := withHeaderBanks banks F b old desc gap shape valid rest
    let suffix := GeometryOutput.prepend first headers
    let emit := controlEmitter F hk old (portID ∘ live) (withControls extra suffix) sewn primary
    let dest := controlsBase origin edges banks.cells J A+37+q
    CellAddressPhysical.Represents M cell aux siteID edgeID portID F x →
    l.Image (readings profile) J placed → l.Fits w (readings profile) →
    (∀ i : Fin J, mid (l.raw+2*i.val)=placed (l.raw+2*i.val) ∧ mid (l.raw+2*i.val+1)=placed (l.raw+2*i.val+1)) →
    (l.raw+2*J ≤ banks.dest ∨ banks.dest+2*banks.cells ≤ l.raw) →
    (∀ c : Fin banks.cells, readings profile (l.supplied+c.val)+gap+
      PrivatePlacement.prefixCounts (l.owner (readings profile)) desc J c.val ≤ banks.stride) →
    (∀ i, readings profile (origin+i.val)=value (fun j => emit.eval input (i,j))) →
      SectionSpec rect (cell ∘ host) hs (readings profile) dest := by
  intro x host old l after hs headers suffix emit dest net place fit keep apart capacity words
  obtain ⟨image,sort⟩ := profile_headerBanks banks F hk old (portID ∘ live) desc gap shape valid first rest sewn
    primary extra input origin profile width words
  apply SectionSpec.of_cellBanks retain banks cell aux siteID edgeID portID F net codes room frame origin desc gap original
    live valid shape (readings profile) placed mid (readings profile) dest rect keysFit positionsFit
    (fun c => bankConfig_fits banks fitBanks gap (by have h := capacity c; omega) c) descFit scanFit copies stride image place fit keep apart _ sort
  intro i
  exact bankHeader_fits banks l fitBanks (readings profile) placed mid fit rfl place keep apart capacity i _ _ _ _ _

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAllocatedCube
section
/-! # Using the ordered global reservations for the native lookup and cube suffix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyAllocation

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit

/-- Concrete selected-ID producer frame. The previously generated physical triples and
fixed recipes are read in place, while the two generated output arrays use the fresh arena. -/
def AfterTasks.packetFrame (a : AfterTasks) (count triples recipes zeroAddr oneAddr vertices : ℕ) : Frame :=
  ⟨count,triples,recipes,a.lookupRefs,a.lookupRows,zeroAddr,oneAddr,a.bound.cubeWidth,vertices⟩

/-- The generated lookup data and result words fit and have the ordering needed by the actual
lookup instructions. They also end below all persistent packed cell metadata. -/
theorem AfterTasks.lookup_separated (a : AfterTasks) {count : ℕ} (hv : count ≤ a.bound.vertices) :
    a.lookupRows+2*count ≤ a.lookupRefs ∧ a.lookupRefs+count*a.bound.cubeWidth ≤ a.ids ∧
    a.ids+count<a.packed ∧ a.packed<a.refs ∧ a.refs<a.descriptors ∧ a.descriptors<a.fresh := by
  have mul := Nat.mul_le_mul_right a.bound.cubeWidth hv
  simp only [lookupRows,lookupRefs,ids,packed,refs,descriptors,fresh]
  omega

/-- Every actual row and reference produced by the compiled cube lookup is within
the allocated finite table. The argument uses the real selected vertices and the
physical packet-relative addresses encoded by their recipes. -/
theorem AfterTasks.packetFits {w n b h K s : ℕ} (a : AfterTasks) (count triples recipes zeroAddr oneAddr dir : ℕ)
    (m : ℕ → ℕ) (vs : Fin count → Visit n b h K s) (countBound : count ≤ a.bound.vertices)
    (frameBelow : dir+85 ≤ a.start) (tripleBelow : triples+3*a.bound.vertices ≤ a.start)
    (recipeBelow : recipes+Fintype.card (Selector n K h)*Fintype.card (Vertex (n+1))*a.bound.cubeWidth ≤ a.start)
    (slices : Fintype.card (Selector n K h)*Fintype.card (Vertex (n+1))<2^w) (room : a.fresh<2^w)
    (hr : (a.packetFrame count triples recipes zeroAddr oneAddr (Fintype.card (Vertex (n+1)))).recipeAt m n b h K s)
    (ht : ∀ i, (vs i).tripleAt m (triples+3*i.val))
    (old : ∀ i, ∀ r∈recipe (vs i).selector (vs i).vertex b s, r.address (vs i).base zeroAddr oneAddr<a.start) :
    (a.packetFrame count triples recipes zeroAddr oneAddr (Fintype.card (Vertex (n+1)))).Fits m w dir := by
  let V := Fintype.card (Vertex (n+1))
  let S := Fintype.card (Selector n K h)
  let f := a.packetFrame count triples recipes zeroAddr oneAddr V
  change f.Fits m w dir
  obtain ⟨sep,out,idEnd,packEnd,refEnd,descEnd⟩ := a.lookup_separated countBound
  have rowBound (i : Fin count) : m (triples+3*i.val+1)*V+m (triples+3*i.val+2)<S*V := by
    obtain ⟨_,hu,hv⟩ := ht i
    rw [hu,hv]
    have su := (selectorOrder n K h (vs i).selector).isLt
    have vv := (vertexOrder _ (vs i).vertex).isLt
    change _<S at su
    change _<V at vv
    have prod := Nat.mul_le_mul_right V (Nat.succ_le_of_lt su)
    rw [Nat.succ_mul] at prod
    omega
  refine ⟨frameBelow,?_,?_,sep,?_,?_,?_⟩
  · change triples+3*count ≤ a.start
    omega
  · intro i hi j hj
    let row := m (triples+3*i+1)*V+m (triples+3*i+2)
    have hrow : row<S*V := rowBound ⟨i,hi⟩
    have mul := Nat.mul_le_mul_right a.bound.cubeWidth (Nat.succ_le_of_lt hrow)
    rw [Nat.succ_mul] at mul
    change j<a.bound.cubeWidth at hj
    change recipes+row*a.bound.cubeWidth+j<a.start
    change recipes+S*V*a.bound.cubeWidth ≤ a.start at recipeBelow
    omega
  · change a.lookupRefs+count*a.bound.cubeWidth<2^w
    omega
  · intro k hk
    change k<count*f.width at hk
    have pos : 0<f.width := by
      by_contra! bad
      have eq : f.width=0 := by omega
      simp [eq] at hk
    let i : Fin count := ⟨k/f.width,(Nat.div_lt_iff_lt_mul pos).mpr hk⟩
    have j := Nat.mod_lt k pos
    have decomp : i.val*f.width+k%f.width=k := Nat.div_add_mod' _ _
    rw [← decomp,(vs i).generatedRef f m i.val hr (ht i) j]
    apply lt_trans (old i _ (List.getElem_mem ..))
    change a.lookupRows<2^w
    omega
  · intro i hi
    exact (rowBound ⟨i,hi⟩).trans slices

/-- Concrete cube suffix shares the descriptor base with the true earlier cell operands. -/
def AfterTasks.suffixFrame (a : AfterTasks) (prior count zeroAddr parameters : ℕ) :
    DiagonalTallyCubeSuffix.Frame := ⟨prior,count,a.descriptors,a.ids,zeroAddr,parameters⟩

/-- The real suffix has space for every emitted row and cannot touch the selected ID bank. -/
theorem AfterTasks.suffix_room (a : AfterTasks) {prior count : ℕ}
    (hp : prior ≤ a.bound.cells*a.bound.gadgets+a.bound.uses) (hc : count ≤ a.bound.vertices)
    (zeroAddr parameters : ℕ) :
    let f := a.suffixFrame prior count zeroAddr parameters
    f.start+5*count<a.fresh ∧ f.ids+count<f.start := by
  intro f
  obtain ⟨_,_,ids,p,r,_⟩ := a.lookup_separated hc
  change a.descriptors+5*prior+5*count<a.fresh ∧ a.ids+count<a.descriptors+5*prior
  rw [AfterTasks.fresh,Bounds.operands]
  omega

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportReadExtent
section
/-! # Locating every word probed by an emitted cell operand -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA DiagonalTallyRAM DiagonalTallyMaterialize DiagonalTallyOperandArray TallySidecar

/-- A concrete word in one of the actual successive native write ranges. -/
def writtenWord (ws : List ReportWrite) (a : ℕ) :=
  ∃ w∈ws, w.address ≤ a ∧ a<w.address+w.data.length

private theorem writtenWord_mem {xs ys : List ReportWrite} {a : ℕ} (h : writtenWord xs a)
    (subset : ∀ x∈xs,x∈ys) : writtenWord ys a := by
  obtain ⟨x,hx,lo,hi⟩ := h
  exact ⟨x,subset x hx,lo,hi⟩

/-- Splitting a physical operand stream retains the starting pointer of the second part. -/
theorem reads_append (p a : ℕ) (xs ys : List Operand) :
    operandReads p (xs++ys) a ↔ operandReads p xs a ∨ operandReads (p+5*xs.length) ys a := by
  induction xs generalizing p with
  | nil => simp [operandReads]
  | cons o os ih =>
    simp only [List.cons_append,operandReads,ih,List.length_cons,Nat.mul_succ]
    rw [show p+(5*os.length+5)=p+5+5*os.length by omega]
    simp only [or_assoc]

theorem reads_ofFn {n : ℕ} (p a : ℕ) (os : Fin n → Operand) (read : operandReads p (List.ofFn os) a) :
    ∃ i, operandReads (p+5*i.val) [os i] a := by
  induction n generalizing p with
  | zero => simp [operandReads] at read
  | succ n ih =>
    rw [List.ofFn_succ,← List.singleton_append,reads_append] at read
    rcases read with head|tail
    · exact ⟨0,by simpa using head⟩
    · obtain ⟨i,hi⟩ := ih (p+5) (fun i => os i.succ) (by simpa using tail)
      exact ⟨i.succ,by simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hi⟩

private theorem descriptor_word (f : DiagonalTallyOperandArray.Frame) (k : Kind) {a : ℕ} (lo : f.descriptors ≤ a)
    (hi : a<f.descriptors+5*f.nrows k) : writtenWord (operandWrites f k) a :=
  ⟨⟨f.descriptors,List.ofFn fun i : Fin (5*f.nrows k) => f.field k i.val⟩,
    by simp [operandWrites],lo,by simpa using hi⟩

private theorem reference_word (f : DiagonalTallyOperandArray.Frame) (k : Kind) {a : ℕ} (lo : f.refs ≤ a)
    (hi : a<f.refs+f.nrefs k) : writtenWord (operandWrites f k) a :=
  ⟨⟨f.refs,List.ofFn fun i : Fin (f.nrefs k) => f.refValue k i.val⟩,
    by simp [operandWrites],lo,by simpa using hi⟩

private theorem count_reads {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (a : ℕ)
    (read : operandReads q.descriptors (List.ofFn fun g => (c.countFrame q).countRow g (c.counts g)) a) :
    writtenWord (operandWrites (c.countFrame q) .count) a ∨ a=l.zeroAddr ∨
      c.external+c.supplied ≤ a ∧ a<c.external+c.supplied+l.gadgets*l.countWidth := by
  obtain ⟨g,hg⟩ := reads_ofFn _ _ _ read
  have gi := g.isLt
  change g.val<l.gadgets at gi
  have endG := Nat.mul_le_mul_right l.countWidth gi
  rw [Nat.succ_mul] at endG
  simp only [operandReads,Frame.countRow,Frame.countDigits,List.length_reverse,List.length_ofFn,
    List.mem_reverse,List.mem_ofFn,or_false,ReportCell.countFrame] at hg
  rcases hg with d|z|z|r|⟨p,⟨j,rfl⟩,rfl⟩
  · left
    apply descriptor_word _ .count
    · change q.descriptors ≤ a; omega
    · change a<q.descriptors+5*l.gadgets; omega
  · exact .inr (.inl z)
  · exact .inr (.inl z)
  · left
    apply reference_word _ .count
    · change q.refs ≤ a; omega
    · change a<q.refs+l.gadgets*l.countWidth; omega
  · right; right
    have ji := j.isLt
    change c.external+c.supplied ≤ c.external+c.supplied+g.val*l.countWidth+j.val ∧
      c.external+c.supplied+g.val*l.countWidth+j.val<c.external+c.supplied+l.gadgets*l.countWidth
    omega

private theorem unary_reads (l : ReportLayout) (b : ReportBundle) (q : LocalReportCursor) (a : ℕ)
    (read : operandReads q.descriptors (List.ofFn (b.operand q.toReportCursor q.external)) a) :
    writtenWord (b.writes l q) a ∨ q.external ≤ a ∧ a<q.external+b.useCount := by
  obtain ⟨i,h⟩ := reads_ofFn _ _ _ read
  have hi := i.isLt
  have hb : 0<b.header.copies := by
    by_contra! bad
    have z : b.header.copies=0 := by omega
    simp [ReportBundle.useCount,z] at hi
  have j : i.val/b.header.copies<b.positions.length := (Nat.div_lt_iff_lt_mul hb).mpr hi
  simp only [operandReads,ReportBundle.operand,unaryOperand,List.length_cons,List.length_nil,
    List.mem_singleton,exists_eq_left,or_false,Nat.zero_add] at h
  let f := b.frame l q.toReportCursor q.external
  have sub {x : ℕ} (e : writtenWord (operandWrites f .unary) x) : writtenWord (b.writes l q) x :=
    writtenWord_mem e fun _ hx => List.mem_append_right _ hx
  have src {x : ℕ} (lo : q.packed ≤ x) (hi : x<q.packed+1+3*b.positions.length) : writtenWord (b.writes l q) x :=
    ⟨⟨q.packed,fields b.positions⟩,List.mem_append_left _ List.mem_cons_self,lo,by simpa [fields_length,Nat.add_assoc] using hi⟩
  rcases h with d|p|p|r|e
  · left; apply sub; apply descriptor_word f .unary
    · change q.descriptors ≤ a; omega
    · change a<q.descriptors+5*b.useCount; omega
  · left; exact src (by omega) (by omega)
  · left; exact src (by omega) (by omega)
  · left; apply sub; apply reference_word f .unary
    · change q.refs ≤ a; omega
    · change a<q.refs+b.useCount; omega
  · right; change q.external+i.val=a at e; omega

private theorem use_reads (l : ReportLayout) (bs : List ReportBundle) (q : LocalReportCursor) (a : ℕ)
    (read : operandReads q.descriptors (bundleOperands bs q.toReportCursor q.external) a) :
    writtenWord (bundleWrites l bs q) a ∨ q.external ≤ a ∧ a<q.external+weightedCopies bs := by
  induction bs generalizing q with
  | nil => exact False.elim read
  | cons b bs ih =>
    rw [bundleOperands,reads_append] at read
    simp only [List.length_ofFn] at read
    have amount : weightedCopies (b::bs)=b.useCount+weightedCopies bs := rfl
    rw [amount]
    rcases read with h|h
    · rcases unary_reads l b q a h with h|h
      · exact .inl (writtenWord_mem h fun _ hx => List.mem_append_left _ hx)
      · right; omega
    · rcases ih (q.advance b) h with h|h
      · exact .inl (writtenWord_mem h fun _ hx => List.mem_append_right _ hx)
      · change q.external+b.useCount ≤ a ∧ a<q.external+b.useCount+weightedCopies bs at h
        right; omega

/-- Every indirect or descriptor word read for this owned cell was actually written by
its preparation, except the separately installed constant zero. -/
theorem ReportCell.reads_covered {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (a : ℕ)
    (read : operandReads q.descriptors (c.operands q) a) : writtenWord (c.writes q) a ∨ a=l.zeroAddr := by
  have fromBits (lo : c.external+c.supplied ≤ a) (hi : a<c.external+c.supplied+c.tailWidth) :
      writtenWord (c.writes q) a :=
    ⟨⟨c.external+c.supplied,c.bits.map Bool.toNat⟩,
      List.mem_append_right _ (by simp [finalWrites]),lo,by simpa [c.bits_length] using hi⟩
  rw [operands,reads_append] at read
  rcases read with h|h
  · rcases count_reads c q a h with h|h|h
    · exact .inl (writtenWord_mem h fun _ hx => List.mem_append_left _ (List.mem_append_left _ hx))
    · exact .inr h
    · exact .inl (fromBits h.1 (by unfold tailWidth; omega))
  · simp only [List.length_ofFn] at h
    rcases use_reads l c.bundles (c.localStart q) a h with h|h
    · exact .inl (writtenWord_mem h fun _ hx => List.mem_append_left _ (List.mem_append_right _ hx))
    · change c.external+c.supplied+l.gadgets*l.countWidth ≤ a ∧
        a<c.external+c.supplied+l.gadgets*l.countWidth+weightedCopies c.bundles at h
      exact .inl (fromBits (by omega) (by simpa [tailWidth,weightedCopies,Nat.add_assoc] using h.2))

/-- Concrete coverage for the entire native input stream, enabling preservation through
the separate typed-task windows and generated cube-ID output interval. -/
theorem cell_reads_covered {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (a : ℕ)
    (read : operandReads q.descriptors (cellOperands cs q) a) : writtenWord (cellWrites cs q) a ∨ a=l.zeroAddr := by
  induction cs generalizing q with
  | nil => exact False.elim read
  | cons c cs ih =>
    rw [cellOperands,reads_append] at read
    rcases read with h|h
    · rcases c.reads_covered q a h with h|h
      · exact .inl (writtenWord_mem h fun _ hx => List.mem_append_left _ hx)
      · exact .inr h
    · rw [← c.after_descriptors] at h
      rcases ih (c.after q) h with h|h
      · exact .inl (writtenWord_mem h fun _ hx => List.mem_append_right _ hx)
      · exact .inr h

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportOperandBounds
section
/-! # Arithmetic of every emitted count and shifted-use operand -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open DiagonalTallyMaterialize DiagonalTallyRAM DiagonalTallyOperandArray

private theorem bundle_digits_end (bs : List ReportBundle) (q : ReportCursor) (external : ℕ)
    (o : Operand) (mem : o∈bundleOperands bs q external) : o.digitsAddr+o.digits.length ≤ q.refs+weightedCopies bs := by
  induction bs generalizing q external with
  | nil => simp [bundleOperands] at mem
  | cons b bs ih =>
    rw [bundleOperands,List.mem_append] at mem
    change _ ≤ q.refs+(b.useCount+weightedCopies bs)
    rcases mem with first|rest
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp first
      change q.refs+i.val+1 ≤ q.refs+(b.useCount+weightedCopies bs)
      have hi := i.isLt
      omega
    · have later := ih (q.afterBundle b) (external+b.useCount) rest
      change _ ≤ q.refs+b.useCount+weightedCopies bs at later
      omega

/-- This bound includes the empty indirect digit array of a zero-width count. -/
theorem cell_digits_end {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (o : Operand) (mem : o∈cellOperands cs q) :
    o.digitsAddr+o.digits.length ≤ (cs.foldl (fun a c => c.after a) q).refs := by
  induction cs generalizing q with
  | nil => simp [cellOperands] at mem
  | cons c cs ih =>
    rw [cellOperands,List.mem_append] at mem
    dsimp only [List.foldl_cons]
    rcases mem with first|rest
    · obtain ⟨_,next,_⟩ := cell_after_fields c q
      obtain ⟨_,last,_⟩ := cells_fold_fields cs (c.after q)
      rw [ReportCell.operands,List.mem_append] at first
      rcases first with count|use
      · obtain ⟨g,rfl⟩ := List.mem_ofFn.mp count
        have gi := g.isLt
        change g.val<l.gadgets at gi
        have mult := Nat.mul_le_mul_right l.countWidth gi
        rw [Nat.succ_mul] at mult
        simp only [Frame.countRow,Frame.countDigits,List.length_reverse,List.length_ofFn,ReportCell.countFrame]
        omega
      · have h := bundle_digits_end _ _ _ _ use
        change _ ≤ q.refs+l.gadgets*l.countWidth+weightedCopies c.bundles at h
        omega
    · exact ih (c.after q) rest

private theorem read_member {o : Operand} (p : ℕ) (os : List Operand) (mem : o∈os) (a : ℕ)
    (indirect : a=o.offsetAddr ∨ a=o.placeAddr ∨ ∃ r∈o.digits,r.1=a) : operandReads p os a := by
  induction os generalizing p with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl|hx
    · rcases indirect with h|h|h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (ih (p+5) hx)))))

/-- The actual reached words and terminal reference cursor suffice for the full physical
address bound, even when an individual reference range is empty. -/
theorem before_of_read_extent {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (limit : ℕ)
    (reads : ∀ a, operandReads q.descriptors (cellOperands cs q) a → a<limit)
    (refEnd : (cs.foldl (fun a c => c.after a) q).refs ≤ limit) :
    ∀ o∈cellOperands cs q,o.before limit := by
  intro o mem
  exact ⟨reads _ (read_member _ _ mem _ (.inl rfl)),reads _ (read_member _ _ mem _ (.inr (.inl rfl))),
    (cell_digits_end cs q o mem).trans refEnd,fun r hr => reads _ (read_member _ _ mem _ (.inr (.inr ⟨r,hr,rfl⟩)))⟩

private theorem bundle_fits (bs : List ReportBundle) (q : ReportCursor) (external w : ℕ)
    (source : ∀ b∈bs,∀ p∈b.positions,p.parameter<2^w ∧ p.place<w) :
    ∀ o∈bundleOperands bs q external,o.fits w := by
  induction bs generalizing q external with
  | nil => simp [bundleOperands]
  | cons b bs ih =>
    intro o mem
    rw [bundleOperands,List.mem_append] at mem
    rcases mem with first|rest
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp first
      have hi := source b List.mem_cons_self (b.source i) (List.getElem_mem ..)
      simp only [ReportBundle.operand,Operand.fits,unaryOperand_pair]
      refine ⟨hi.1,hi.2,?_⟩
      split
      · exact Nat.pow_lt_pow_right (by decide) hi.2
      · positivity
    · exact ih (q.afterBundle b) (external+b.useCount) (fun x hx => source x (.tail _ hx)) o rest

/-- The machine shift width and count width come from the actual one-copy records and
length controls. Each native increment fits even for an arbitrary guessed report stream. -/
theorem cell_fits {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (w : ℕ)
    (wpos : 0<w) (dim : l.parameters+l.gadgets ≤ 2^w) (width : l.countWidth ≤ w)
    (source : ∀ c∈cs,∀ b∈c.bundles,∀ p∈b.positions,p.parameter<2^w ∧ p.place<w) :
    ∀ o∈cellOperands cs q,o.fits w := by
  induction cs generalizing q with
  | nil => simp [cellOperands]
  | cons c cs ih =>
    intro o mem
    rw [cellOperands,List.mem_append] at mem
    rcases mem with first|rest
    · rw [ReportCell.operands,List.mem_append] at first
      rcases first with count|use
      · obtain ⟨g,rfl⟩ := List.mem_ofFn.mp count
        rw [Operand.fits,(c.countFrame q).count_pair g (c.counts g)]
        have gi := g.isLt
        change g.val<l.gadgets at gi
        change l.parameters+g.val<2^w ∧ 0<w ∧ VPVNP.TapeWord.value (List.ofFn (c.counts g))<2^w
        have h := VPVNP.TapeWord.value_lt (List.ofFn (c.counts g))
        rw [List.length_ofFn] at h
        exact ⟨by omega,wpos,h.trans_le (Nat.pow_le_pow_right (by decide) width)⟩
      · exact bundle_fits _ _ _ w (source c List.mem_cons_self) o use
    · exact ih (c.after q) (fun z hz => source z (.tail _ hz)) o rest

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDenseStagePayload
section
/-!
# Scalar multiplicities in a field-specialized dense crossing

The tag at a retained site is the child table at its reconstructed local
wires. Each new paid box contributes one scalar factor per selected copy,
exactly the population charged to that site's sewn payload. This bound
applies to every assignment of the local inputs of the actual tagged table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Shortening.SeedIntervals Packing PackedHistoryCircuit.Normalized
open scoped BigOperators Classical

variable {Param Gadget : Type*}

private theorem guarded_counter (ok : Prop) [Decidable ok] (g : Gadget) :
    (counters (if ok then (1 : Entry Param Gadget) else 0)).2 g ≤ 0 := by
  split <;> rfl

/-- Every copy contributes at most one occurrence of a fixed scalar
position, including when different addresses use the same position. -/
theorem gadget_product_count_le {n : ℕ} (position : Fin n → Gadget) (g : Gadget) :
    (counters (∏ i, gadget (Param := Param) (position i))).2 g ≤ n := by
  rw [counters_prod (fun i => gadget (Param := Param) (position i)) (fun _ => WithZero.coe_ne_zero),
    counters_passed,Finsupp.finsetSum_apply]
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℕ) := Finset.sum_le_sum fun i _ => by
      simp only [gadget,counters_passed,Finsupp.single_apply]
      split <;> omega
    _ = _ := by simp

/-- The two Boolean guard types have zero scalar count. Each paid tensor
box has count bounded by the number of occurrences of its selected term. -/
theorem profileTags_payloadBound {D m : ℕ} {E : Type*} [Field E] (e : PaidIdentity E D m)
    (position : e.Entry → Gadget) (j : ℕ) (p : Fin e.count → ℕ) (first : Fin D × Bool) :
    PayloadBound (profileTags (Param := Param) e position j p first) (bankUses e j p) := by
  intro v z x g
  rcases v with ⟨⟩ | u | ⟨a,v⟩
  · exact guarded_counter _ g
  · exact guarded_counter _ g
  · exact gadget_product_count_le (n := p a) _ g

namespace DenseReplay

variable {D m k d next exp : ℕ} [NeZero D] {I P B : Type} [Fintype I] [Fintype B]
    {bits : P → ℕ} {Team Param Gadget K E : Type} [Fintype Team] [Fintype Param] [Field K] [Field E]
    {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B next child) (input : ∀ i, Tracked Team Param Gadget exp (child i).pack.layout)
    (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

omit [Field K] in
/-- The unaltered old-site counter bound after parallel joining and
sorting all sparse cable IDs into the interval allocator's order. -/
theorem ordered_payloadBound (payload : ∀ i, (child i).pack.layout.Site → ℕ)
    (old : ∀ i, PayloadBound (input i).tags (payload i)) :
    PayloadBound (ordered s input).tags (fun v => payload v.1 v.2) := by
  have mergedBound : PayloadBound (merged input).tags (fun v => payload v.1 v.2) :=
    fun v _ _ g => old v.1 v.2 _ _ g
  exact mergedBound.stored (Storage.dense (raw child).layout s.slot)

set_option maxHeartbeats 600000 in
/-- For every histogram of the reference-field physical stage, each scalar
count in the actual specialized tagged output is bounded by its particular
retained payload or paid term-copy charge. Different entries may use the same scalar position. -/
theorem stageOutput_payloadBound (q : s.Index e) (payload : ∀ i, (child i).pack.layout.Site → ℕ)
    (old : ∀ i, PayloadBound (input i).tags (payload i)) :
    PayloadBound (stageOutput s input e y hy pos q).tags (s.resultPayload e q payload) := by
  have h := ordered_payloadBound s input payload old
  intro v z x g
  rcases v with v | ⟨a,v⟩
  · dsimp only [stageOutput,roundTags,seedTags,Network.sewTables,Network.cutTables,roundPieces,
      Network.bandTables,Stage.resultPayload,sewnPayload,Sum.elim_inl]
    exact h v _ _ g
  · dsimp only [stageOutput,roundTags,seedTags,Network.sewTables,seedInner,AddressPartition.parallelTables,
      Bundle.exposeTables,Stage.resultPayload,sewnPayload,Sum.elim_inr]
    apply (profileTags_payloadBound (e.specialize y hy) pos (s.matched a) (q a).val (0,false) v _ _ g).trans_eq
    rcases v with v | v | ⟨term,v⟩ <;> rfl

end DenseReplay
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsSources
section
/-! # Physical sources of finite cell packets after report guessing and task placement

The supplied boundary bits arrive before the report pass. The report code appends
its guesses at the canonical offset. The typed task builder publishes the argument
row and preserves the combined bank, original geometry and zero supplement counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket RoutingISA.CellPacket.Supplement
open CellSparse CellSparse.Packet TeamRAM

variable {Site : Type} {w : ℕ}

/-- Physical readback of the whole argument's supplied bank, including the
boundary delivered before the guess pass and the subsequently appended bits. -/
theorem source_after_tasks (l : Layout) (b : TypedTaskBuilder.Layout) (early late : List Row)
    (r : Row) (supplied : List Bool) (initial after : Memory w)
    (published : readings after=b.published (image l (early++r::late) (readings initial)))
    (width : r.canonical=supplied.length) (incoming : CompactWrite.Source initial r.base supplied)
    (sep : r.Separated l) (apart : ∀ z ∈ late, ∀ a, ¬ r.Outside l a → z.Outside l a)
    (incomingApart : ∀ i < supplied.length, ∀ z ∈ early++r::late, z.Outside l (r.base+i))
    (taskApart : ∀ i < (supplied++r.bits).length, ¬ b.outputAt (r.base+i)) :
    CompactWrite.Source after r.base (supplied++r.bits) := by
  intro i hi
  change readings after (r.base+i)=_
  rw [published,Batch.task_published_outside _ _ _ (taskApart i hi)]
  by_cases left : i < supplied.length
  · rw [List.getElem_append_left left,image_outside _ _ _ (incomingApart i left)]
    exact incoming i left
  · have len : i-supplied.length < r.bits.length := by rw [List.length_append] at hi; omega
    have right : supplied.length ≤ i := by omega
    rw [List.getElem_append_right right]
    have get := (final_readback l early late r (readings initial) sep apart).2.2.2 ⟨i-supplied.length,len⟩
    simpa only [Row.start,width,Fin.getElem_fin,show r.base+supplied.length+(i-supplied.length)=r.base+i by omega] using get

/-- The true bit width and the two zero private sidecar counters survive
publication of the compact seven-word task directory. -/
theorem counters_after_tasks (l : Layout) (b : TypedTaskBuilder.Layout) (early late : List Row)
    (r : Row) (initial after : Memory w)
    (published : readings after=b.published (image l (early++r::late) (readings initial)))
    (sep : r.Separated l) (apart : ∀ z ∈ late, ∀ a, ¬ r.Outside l a → z.Outside l a)
    (taskApart : ∀ a ∈ [l.tails+r.number,l.counters+2*r.number,l.counters+2*r.number+1], ¬ b.outputAt a) :
    readings after (l.tails+r.number)=r.bits.length ∧ readings after (l.counters+2*r.number)=0 ∧
      readings after (l.counters+2*r.number+1)=0 := by
  have eq (a : ℕ) (h : a ∈ [l.tails+r.number,l.counters+2*r.number,l.counters+2*r.number+1]) :
      readings after a=image l (early++r::late) (readings initial) a := by
    rw [published,Batch.task_published_outside _ _ _ (taskApart _ h)]
  have h := final_readback l early late r (readings initial) sep apart
  exact ⟨(eq _ (by simp)).trans h.1,(eq _ (by simp)).trans h.2.1,(eq _ (by simp)).trans h.2.2.1⟩

/-- Static source words of this owned cell, excluding its subsequently guessed
bits, the runtime counter words, and the task builder's output row. -/
def staticAt (o : Batch.Owned Site) (controls i a : ℕ) : Prop :=
  (controls+4*i ≤ a ∧ a < controls+4*i+4) ∨ a=o.layout.tail+1 ∨ a=o.layout.tail+2 ∨
  (o.placed.descriptorBase ≤ a ∧ a < o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length) ∨
  (∃ c ∈ prefixChunks o.placed, c.base ≤ a ∧ a < c.endSource) ∨
  (o.geometry ≤ a ∧ a < o.geometry+(fieldList record o.placed.rows++fieldList vector o.placed.reports).length)

/-- Geometry controls, public record list and previously delivered private boxes
present before the report pass and the seven-word task producer. -/
structure Static (o : Batch.Owned Site) (controls i : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Four words selecting supplemental source, counter, merged count and report field count. -/
  controlsAt : WordsAt m (controls+4*i) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords]
  /-- Geometry word addressed by the initial tail descriptor. -/
  tailBase : m (o.layout.tail+1)=o.geometry
  /-- Word count of the public rows and field-report metadata. -/
  tailLength : m (o.layout.tail+2)=1+(o.placed.rows.flatMap record).length+o.layout.reportWords
  /-- Public descriptors for the original private and public source chunks. -/
  descriptors : WordsAt m o.placed.descriptorBase (CellPacket.descriptors (prefixChunks o.placed))
  /-- Actual length-delimited box and natural-word contents referenced by the descriptors. -/
  boxes : ∀ c ∈ prefixChunks o.placed, c.Stored m
  /-- Public immutable sparse record and bit-major report-address lists. -/
  geometry : WordsAt m o.geometry (fieldList record o.placed.rows++fieldList vector o.placed.reports)

/-- The preparer establishes the complete pre-splice source certificate for
one genuinely owned finite cell. The old geometry supplies only immutable
fields. The seven-word task row, zero counts and scalar bits are obtained
from the two native stages' physical memory images. -/
theorem initial_after_tasks (l : Layout) (b : TypedTaskBuilder.Layout) (early late : List Row)
    (r : Row) (o : Batch.Owned Site) (controls i : ℕ) (supplied : List Bool) (initial after : Memory w)
    (published : readings after=b.published (image l (early++r::late) (readings initial)))
    (room : b.Room (image l (early++r::late) (readings initial)) w)
    (rank : i < b.before (image l (early++r::late) (readings initial)) b.cells)
    (task : let mem := image l (early++r::late) (readings initial)
      b.row mem (TypedTaskBuilder.globalCell b mem i)=TypedTaskBuilder.parameters o.typed)
    (old : Static o controls i (readings initial)) (clear : ∀ a, staticAt o controls i a →
      (∀ z ∈ early++r::late, z.Outside l a) ∧ ¬ b.outputAt a)
    (empty : o.extra=[]) (counter : o.layout.counters=l.counters+2*r.number)
    (report : o.layout.reportWords=(fieldList vector o.placed.reports).length)
    (prefixEnd : o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length=o.layout.tail)
    (mergeRoom : Batch.Room o.cell w) (typedRoom : o.typed.callRow+2 < 2^w ∧ o.typed.cell.Room w)
    (separateCount : o.layout.merged < o.layout.tail ∨ o.layout.tail+12 ≤ o.layout.merged)
    (start : o.placed.externalBase=r.base) (external : o.placed.external=supplied++r.bits)
    (width : r.canonical=supplied.length) (incoming : CompactWrite.Source initial r.base supplied)
    (sep : r.Separated l) (apart : ∀ z ∈ late, ∀ a, ¬ r.Outside l a → z.Outside l a)
    (incomingApart : ∀ j < supplied.length, ∀ z ∈ early++r::late, z.Outside l (r.base+j))
    (bank : ∀ j < (supplied++r.bits).length, ¬ b.outputAt (r.base+j))
    (countersApart : ∀ a ∈ [l.tails+r.number,l.counters+2*r.number,l.counters+2*r.number+1], ¬ b.outputAt a) :
    Batch.Initial o b.tasks controls i after := by
  have keep (a : ℕ) (ha : staticAt o controls i a) : readings after a=readings initial a := by
    rw [published,Batch.task_published_outside _ _ _ (clear a ha).2,image_outside _ _ _ (clear a ha).1]
  have counts := counters_after_tasks l b early late r initial after published sep apart countersApart
  refine ⟨TypedTaskBuilder.stored_parameters b _ room after published rank o.typed task,?_,
    (keep _ (.inr (.inl rfl))).trans old.tailBase,(keep _ (.inr (.inr (.inl rfl)))).trans old.tailLength,
    by simpa [empty,counter] using counts.2.1,by simpa [empty,counter] using counts.2.2,
    report,prefixEnd,?_,mergeRoom,typedRoom,separateCount⟩
  · intro j
    rw [keep _ (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left j.isLt _⟩)]
    exact old.controlsAt j
  · refine ⟨?_,?_,?_,?_,?_⟩
    · intro j
      rw [keep _ (.inr (.inr (.inr (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left j.isLt _⟩))))]
      exact old.descriptors j
    · intro c hc
      exact (old.boxes c hc).congr (fun a lo hi => keep a (.inr (.inr (.inr (.inr (.inl ⟨c,hc,lo,hi⟩))))))
    · intro j
      rw [keep _ (.inr (.inr (.inr (.inr (.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left j.isLt _⟩)))))]
      exact old.geometry j
    · rw [empty]; intro j; exact Fin.elim0 j
    · rw [start,external]
      exact source_after_tasks l b early late r supplied initial after published width incoming sep apart incomingApart bank

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsParameters
section
/-! # The seven finite task parameters from the sorted geometry and real report image

Report preparation changes tail lengths and supplies new bits. Original ownership,
descriptor markers, supplied-bank addresses and canonical widths survive. Thus the
task producer sees the same owned ordinal as the six-word producer and the correct
external length in the actual seven-word initializer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open RoutingISA RoutingISA.CellPacket RoutingISA.CellPacket.Supplement TeamRAM

variable {Site : Type}

/-- All local ownership ranks remain valid after the native field report pass. -/
theorem before_after_reports (l : Layout) (b : TypedTaskBuilder.Layout) (rows : List Row) (m : ℕ → ℕ)
    (owners : ∀ c < b.cells, ∀ z ∈ rows, z.Outside l (b.banks+2*c)) {c : ℕ} (hc : c ≤ b.cells) :
    b.before (image l rows m) c=b.before m c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    have own : b.owner (image l rows m) c=b.owner m c := image_outside l rows m (owners c (by omega))
    simp only [TypedTaskBuilder.Layout.before,own,ih (by omega)]

/-- The local six-word header and the subsequently produced seven-word task
refer to the same global cell, using the actual unchanged owner column. -/
theorem global_after_reports (l : Layout) (b : TypedTaskBuilder.Layout) (rows : List Row) (m : ℕ → ℕ)
    (owners : ∀ c < b.cells, ∀ z ∈ rows, z.Outside l (b.banks+2*c)) {i : ℕ} (rank : i < b.before m b.cells) :
    TypedTaskBuilder.globalCell b (image l rows m) i=TypedTaskBuilder.globalCell b m i := by
  let c := TypedTaskBuilder.globalCell b m i
  obtain ⟨size,own,position⟩ := TypedTaskBuilder.global_spec b m rank
  have same : b.owner (image l rows m) c=b.owner m c := image_outside l rows m (owners c size)
  have pos : b.before (image l rows m) c=i := (before_after_reports l b rows m owners size.le).trans position
  have result := TypedTaskBuilder.global_at b (image l rows m) size (same.trans own)
  change TypedTaskBuilder.globalCell b (image l rows m) (b.before (image l rows m) c)=c at result
  rwa [pos] at result

/-- The physical layout of one ordinary finite task before report preparation.
The sorted geometry reserves four descriptors for the supplemental splice. -/
structure TaskGeometry (b : TypedTaskBuilder.Layout) (r : Row) (o : Batch.Owned Site) (m : ℕ → ℕ) : Prop where
  /-- The descriptor range begins after its true sorted start marker. -/
  first : b.sorted+m (b.sorted+b.padded+r.number)+1=o.placed.descriptorBase
  /-- The exclusive stop marker includes the immutable prefix and four tail descriptors. -/
  past : b.sorted+m (b.sorted+b.padded+(b.stops+r.number))=o.placed.descriptorBase+3*((prefixChunks o.placed).length+4)
  /-- The physical delivered bank starts at the address emitted by the bank producer. -/
  bank : m (b.banks+2*r.number+1)=r.base
  /-- The external width emitted by the edge-offset scan counts the preexisting supplied bits. -/
  canonical : m (b.offsets+2*b.cables+r.number)=r.canonical
  /-- The placed task starts in that physical supplied bank. -/
  start : r.base=o.placed.externalBase
  /-- The reserved scratch arena of this global cell. -/
  scratch : b.scratch+b.scratchStride*r.number=o.placed.scratchBase
  /-- The retained private-burst arena of this global cell. -/
  burst : b.bursts+b.burstStride*r.number=o.placed.burstBase
  /-- Actual global three-word private-call row selected by the owned initializer. -/
  call : b.call r.number=o.callRow

/-- All seven words emitted after the real scalar report pass match the
argument of the supplemental initializer. The fourth word includes both
the canonical width and the true appended tail read from its updated bank. -/
theorem parameters_after_reports (l : Layout) (b : TypedTaskBuilder.Layout) (early late : List Row)
    (r : Row) (o : Batch.Owned Site) (supplied : List Bool) (m : ℕ → ℕ) {i : ℕ}
    (rank : i < b.before m b.cells) (number : TypedTaskBuilder.globalCell b m i=r.number)
    (owners : ∀ c < b.cells, ∀ z ∈ early++r::late, z.Outside l (b.banks+2*c))
    (geom : TaskGeometry b r o m) (tails : b.tails=l.tails) (width : r.canonical=supplied.length)
    (external : o.placed.external=supplied++r.bits) (sep : r.Separated l)
    (apart : ∀ z ∈ late, ∀ a, ¬ r.Outside l a → z.Outside l a)
    (stable : ∀ a ∈ [b.sorted+b.padded+r.number,b.sorted+b.padded+(b.stops+r.number),
        b.banks+2*r.number+1,b.offsets+2*b.cables+r.number], ∀ z ∈ early++r::late, z.Outside l a) :
    let mt := image l (early++r::late) m
    b.row mt (TypedTaskBuilder.globalCell b mt i)=TypedTaskBuilder.parameters o.typed := by
  intro mt
  rw [global_after_reports l b (early++r::late) m owners rank,number]
  have keep (a : ℕ) (h : a ∈ [b.sorted+b.padded+r.number,b.sorted+b.padded+(b.stops+r.number),
      b.banks+2*r.number+1,b.offsets+2*b.cables+r.number]) : mt a=m a := image_outside _ _ _ (stable _ h)
  have tail : mt (b.tails+r.number)=r.bits.length := tails ▸ (final_readback l early late r m sep apart).1
  have length : (o.typed.cell.chunks).length=(prefixChunks o.placed).length+4 := by
    simp [Batch.Owned.typed,Supplement.task,tailChunks]
  change [b.sorted+mt (b.sorted+b.padded+r.number)+1,b.sorted+mt (b.sorted+b.padded+(b.stops+r.number)),
    mt (b.banks+2*r.number+1),mt (b.offsets+2*b.cables+r.number)+mt (b.tails+r.number),
    b.scratch+b.scratchStride*r.number,b.bursts+b.burstStride*r.number,b.call r.number]=
    [o.placed.descriptorBase,o.placed.descriptorBase+3*o.typed.cell.chunks.length,o.placed.externalBase,
    o.placed.external.length,o.placed.scratchBase,o.placed.burstBase,o.callRow]
  rw [keep _ (by simp),keep _ (by simp),keep _ (by simp),keep _ (by simp),tail,length,geom.first,geom.past,
    geom.bank,geom.start,geom.canonical,width,external,List.length_append,geom.scratch,geom.burst,geom.call]

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsAllocation
section
/-! # Disjoint physical regions of the finite report preparer

Each owned global cell has one fixed-stride receiving bank, one tail width
and two supplement counters. These same allocated intervals supply all
chronological header reads, including when the field-report width is zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open RoutingISA DiagonalTallyAllocation

/-- Actual frame pointers of the finite preparer in the public pre-task allocation. -/
def allocatedLayout (pre : BeforeTasks) (frame control scalars digits : ℕ) : Layout :=
  ⟨frame,control,pre.six,pre.counters,pre.tailWidths,scalars,digits⟩

/-- This row lies in the receive-bank reservation for its true global cell. -/
def Row.InBank (r : Row) (banks : CellBanks.Layout) : Prop :=
  r.number < banks.cells ∧ r.base=banks.bank r.number ∧ r.canonical+r.bits.length ≤ banks.stride

variable {pre : BeforeTasks} {banks : CellBanks.Layout} {frame control scalars digits : ℕ}
local notation "alloc" => allocatedLayout pre frame control scalars digits

private theorem prefixBounds (pre : BeforeTasks) :
    pre.tailWidths=pre.start ∧ pre.tailWidths+pre.bound.cells ≤ pre.counters ∧
    pre.counters+2*pre.bound.cells ≤ pre.four ∧ pre.four+4*pre.bound.cells=pre.six ∧
    pre.six+6*pre.bound.cells ≤ pre.limit := by
  simp only [BeforeTasks.tailWidths,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.four,
    BeforeTasks.merged,BeforeTasks.six,BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges]
  exact ⟨trivial,by omega,by omega,trivial,by omega⟩

private theorem bankEnd {r : Row} (hr : r.InBank banks) :
    r.start+r.bits.length ≤ banks.bankStart+banks.cells*banks.stride := by
  obtain ⟨num,base,len⟩ := hr
  have endBank := Nat.mul_le_mul_right banks.stride (show r.number+1 ≤ banks.cells by omega)
  simp only [Nat.add_mul,Nat.one_mul] at endBank
  simp only [Row.start,base,CellBanks.Layout.bank]
  omega

/-- The counter pair, width, and guessed bits of an actual row are separated
using the single receive-bank and pre-task partition endpoints. -/
theorem row_separated_le {r : Row} (hr : r.InBank banks) (cells : banks.cells ≤ pre.bound.cells)
    (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start) : r.Separated alloc := by
  have hb := bankEnd hr
  have num := hr.1
  have ⟨ts,tc,cf,_,_⟩ := prefixBounds pre
  unfold Row.Separated
  simp only [allocatedLayout]
  refine ⟨⟨by omega,by omega⟩,?_⟩
  intro a h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h <;> right <;> omega

private theorem bankApart {r z : Row} (hr : r.InBank banks) (hz : z.InBank banks)
    (distinct : r.number ≠ z.number) : r.start+r.bits.length ≤ z.base ∨ z.start+z.bits.length ≤ r.base := by
  obtain ⟨_,rb,rf⟩ := hr
  obtain ⟨_,zb,zf⟩ := hz
  simp only [Row.start,rb,zb,CellBanks.Layout.bank]
  rcases lt_or_gt_of_ne distinct with h|h
  · have bound := Nat.mul_le_mul_right banks.stride (show r.number+1 ≤ z.number by omega)
    simp only [Nat.add_mul,Nat.one_mul] at bound
    left; omega
  · have bound := Nat.mul_le_mul_right banks.stride (show z.number+1 ≤ r.number by omega)
    simp only [Nat.add_mul,Nat.one_mul] at bound
    right; omega

/-- Specialization to an allocation of exactly the physical cell count. -/
theorem row_separated {r : Row} (hr : r.InBank banks) (cells : banks.cells=pre.bound.cells)
    (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start) : r.Separated alloc :=
  row_separated_le hr cells.le bankBefore

/-- Distinct genuine global row numbers ensure that every write of one row
lies outside every write of the other, even for adjacent counter pairs. -/
theorem row_apart_le {r z : Row} (hr : r.InBank banks) (hz : z.InBank banks)
    (cells : banks.cells ≤ pre.bound.cells) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (distinct : r.number ≠ z.number) (a : ℕ) (ha : ¬ r.Outside alloc a) : z.Outside alloc a := by
  have rEnd := bankEnd hr
  have zEnd := bankEnd hz
  have rn := hr.1
  have zn := hz.1
  have ⟨ts,tc,cf,_,_⟩ := prefixBounds pre
  have adj := bankApart hr hz distinct
  unfold Row.Outside at ha ⊢
  simp only [allocatedLayout] at ha ⊢
  have rstart : r.base ≤ r.start := Nat.le_add_right ..
  have zstart : z.base ≤ z.start := Nat.le_add_right ..
  omega

/-- Specialization to an allocation of exactly the physical cell count. -/
theorem row_apart {r z : Row} (hr : r.InBank banks) (hz : z.InBank banks)
    (cells : banks.cells=pre.bound.cells) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (distinct : r.number ≠ z.number) (a : ℕ) (ha : ¬ r.Outside alloc a) : z.Outside alloc a :=
  row_apart_le hr hz cells.le bankBefore distinct a ha

/-- Previously delivered input bits survive all row stores, including the
new report bits for the same cell. -/
theorem supplied_outside_of_banks {r z : Row} (hr : r.InBank banks) (hz : z.InBank banks)
    (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (same : r.number=z.number → r=z) {i : ℕ} (hi : i < r.canonical) : z.Outside alloc (r.base+i) := by
  have rend := bankEnd hr
  have zn := hz.1
  have ⟨ts,tc,_,_,_⟩ := prefixBounds pre
  by_cases eq : r.number=z.number
  · obtain rfl := same eq
    simp only [Row.Outside,allocatedLayout,Row.start] at *
    omega
  · have adj := bankApart hr hz eq
    simp only [Row.Outside,allocatedLayout,Row.start] at *
    omega

/-- Specialization to an allocation of exactly the physical cell count. -/
theorem supplied_outside {r z : Row} (hr : r.InBank banks) (hz : z.InBank banks)
    (cells : banks.cells=pre.bound.cells) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (same : r.number=z.number → r=z) {i : ℕ} (hi : i < r.canonical) : z.Outside alloc (r.base+i) := by
  have rend := bankEnd hr
  have zn := hz.1
  have ⟨ts,tc,_,_,_⟩ := prefixBounds pre
  by_cases eq : r.number=z.number
  · obtain rfl := same eq
    simp only [Row.Outside,allocatedLayout,Row.start] at *
    omega
  · have adj := bankApart hr hz eq
    simp only [Row.Outside,allocatedLayout,Row.start] at *
    omega

/-- The entire report and counter region precedes every word in the public
four- and six-word tables and all subsequent memory. -/
theorem beyond_four_outside_le {r : Row} (hr : r.InBank banks) (cells : banks.cells ≤ pre.bound.cells)
    (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start) {a : ℕ} (after : pre.four ≤ a) :
    r.Outside alloc a := by
  have bound := bankEnd hr
  have num := hr.1
  have ⟨ts,tc,cf,_,_⟩ := prefixBounds pre
  simp only [Row.Outside,allocatedLayout]
  omega

/-- Specialization to an allocation of exactly the physical cell count. -/
theorem beyond_four_outside {r : Row} (hr : r.InBank banks) (cells : banks.cells=pre.bound.cells)
    (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start) {a : ℕ} (after : pre.four ≤ a) :
    r.Outside alloc a :=
  beyond_four_outside_le hr cells.le bankBefore after

/-- Each occupied header and its counter and receive-bank addresses fit even
when the physical cells are a strict subset of the reserved public capacity. -/
theorem row_fits_of_allocation {w : ℕ} {r : Row} {i : ℕ} (hr : r.InBank banks)
    (cells : banks.cells ≤ pre.bound.cells) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (fit : pre.limit < 2^w) (rank : i < pre.bound.cells) (width : r.bits.length=scalars*digits) :
    r.Fits alloc w (pre.six+6*i) := by
  have rend := bankEnd hr
  have num := hr.1
  obtain ⟨ts,tc,cf,fs,stop⟩ := prefixBounds pre
  simp only [Row.Fits,allocatedLayout]
  exact ⟨by omega,by omega,by omega,by omega,width⟩

/-- Numeric row room and immutable actual headers suffice for the chronological
native inputs also when additional unused cells are reserved. -/
theorem inputs_allocated_le {w : ℕ} (rows : List Row) (m : ℕ → ℕ)
    (cells : banks.cells ≤ pre.bound.cells) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (fit : pre.limit < 2^w) (count : rows.length ≤ pre.bound.cells)
    (incoming : ∀ i : Fin rows.length, rows[i].InBank banks)
    (width : ∀ i : Fin rows.length, rows[i].bits.length=scalars*digits)
    (stored : ∀ i : Fin rows.length, rows[i].Stored (pre.six+6*i.val) m) :
    Inputs alloc w rows pre.six m := by
  apply inputs_from_stored _ _ _ _ _ stored
  · intro i
    exact row_fits_of_allocation (incoming i) cells bankBefore fit (i.isLt.trans_le count) (width i)
  · intro i j _ k
    apply beyond_four_outside_le (incoming i) cells bankBefore
    have h := (prefixBounds pre).2.2.2.1
    omega

/-- Numeric row room and immutable actual headers suffice for the entire
chronological native report input predicate. No pairwise read/write
separation condition on headers is needed. -/
theorem inputs_allocated {w : ℕ} (rows : List Row) (m : ℕ → ℕ)
    (cells : banks.cells=pre.bound.cells) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (fit : pre.limit < 2^w) (count : rows.length ≤ pre.bound.cells)
    (incoming : ∀ i : Fin rows.length, rows[i].InBank banks)
    (width : ∀ i : Fin rows.length, rows[i].bits.length=scalars*digits)
    (stored : ∀ i : Fin rows.length, rows[i].Stored (pre.six+6*i.val) m) :
    Inputs alloc w rows pre.six m :=
  inputs_allocated_le rows m cells.le bankBefore fit count incoming width stored

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorOwnedReportRows
section
/-! # Actual compact scalar-report rows of the native control publisher -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA DiagonalTallyAllocation

/-- The zero bit string fixes the public shape of one row. The report
interpreter fills these positions from its own chronological guesses. -/
noncomputable def controlRows (ctl : CellControlRows.Layout) (source : ℕ → ℕ) (scalars digits : ℕ) : List Row :=
  List.ofFn fun j : Fin (ctl.before source ctl.cells) =>
    let c := TypedTaskBuilder.globalCell ctl.toLayout source j.val
    ⟨c,source (ctl.banks+2*c+1),source (ctl.offsets+2*ctl.cables+c),List.replicate (scalars*digits) false⟩

variable {ctl : CellControlRows.Layout} {source : ℕ → ℕ} {scalars digits w : ℕ} {pre : BeforeTasks} {banks : CellBanks.Layout}
local notation "rows" => controlRows ctl source scalars digits

/-- Physical numbering, original receive base and canonical width at each
true compact index. The last three header fields remain in the same six-word row. -/
theorem controlRow_at (i : Fin (rows).length) :
    let c := TypedTaskBuilder.globalCell ctl.toLayout source i.val
    rows[i.val].number=c ∧ rows[i.val].base=source (ctl.banks+2*c+1) ∧
      rows[i.val].canonical=source (ctl.offsets+2*ctl.cables+c) ∧ rows[i.val].bits.length=scalars*digits := by
  simp only [controlRows,List.getElem_ofFn,List.length_replicate,and_self]

/-- Different compact ordinals name different globally owned cells. -/
theorem controlRow_injective : Function.Injective (fun i : Fin (rows).length => rows[i.val].number) := by
  intro i j eq
  have hi : i.val < ctl.before source ctl.cells := by simpa [controlRows] using i.isLt
  have hj : j.val < ctl.before source ctl.cells := by simpa [controlRows] using j.isLt
  change rows[i.val].number = rows[j.val].number at eq
  rw [(controlRow_at i).1,(controlRow_at j).1] at eq
  exact Fin.ext ((TypedTaskBuilder.global_spec ctl.toLayout source hi).2.2.symm.trans
    ((congrArg (ctl.before source) eq).trans (TypedTaskBuilder.global_spec ctl.toLayout source hj).2.2))

/-- All compact rows use the allocated bank of their actual global cell. -/
theorem controlRow_bank (cells : ctl.cells=banks.cells)
    (bases : ∀ c < ctl.cells, source (ctl.banks+2*c+1)=banks.bank c)
    (widths : ∀ c < ctl.cells, source (ctl.offsets+2*ctl.cables+c)+scalars*digits ≤ banks.stride)
    (i : Fin (rows).length) : rows[i.val].InBank banks := by
  have valid : i.val < ctl.before source ctl.cells := by simpa [controlRows] using i.isLt
  have c := (TypedTaskBuilder.global_spec ctl.toLayout source valid).1
  obtain ⟨number,base,canonical,length⟩ := controlRow_at i
  exact ⟨number ▸ cells ▸ c,base.trans ((bases _ c).trans (congrArg banks.bank number.symm)),
    by rw [canonical,length]; exact widths _ c⟩

/-- Complete report-start ABI at the output of the six-word controller. The
public allocation can reserve more cells than the actual directory contains. -/
theorem controlRows_start (pub : Arg → Word w) (m : Memory w)
    (same : readings m=ctl.published source) (ptr : (pub 0).val=ctl.frame)
    (six : ctl.six=pre.six) (room : ctl.Room w) (count : banks.cells ≤ pre.bound.cells)
    (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start) (top : pre.limit < 2^w)
    (cells : ctl.cells=banks.cells) (bases : ∀ c < ctl.cells, source (ctl.banks+2*c+1)=banks.bank c)
    (widths : ∀ c < ctl.cells, source (ctl.offsets+2*ctl.cables+c)+scalars*digits ≤ banks.stride)
    (seed : (allocatedLayout pre ctl.frame ctl.control scalars digits).Seed (ctl.before source ctl.cells) (readings m))
    (control : ctl.control+27 < 2^w) :
    Start pub m (allocatedLayout pre ctl.frame ctl.control scalars digits) rows := by
  have len : (rows).length=ctl.before source ctl.cells := List.length_ofFn
  have bound : (rows).length ≤ ctl.cells := len ▸ ctl.toLayout.before_le source ctl.cells
  have fit := room.frame.1
  have endRows := room.result.2
  rw [six] at endRows
  have inBank := controlRow_bank cells bases widths
  refine ⟨ptr,len ▸ seed,by change ctl.frame+92 < 2^w; omega,control,by change pre.six+6*(rows).length < 2^w; omega,?_,?_,?_⟩
  · intro i
    have valid : i.val < ctl.before source ctl.cells := i.isLt.trans_eq len
    have stored := controller_header ctl source room valid (List.replicate (scalars*digits) false)
    change rows[i.val].Stored (pre.six+6*i.val) (readings m)
    simpa only [same,allocatedLayout,controlRows,List.getElem_ofFn,six] using stored
  · intro i
    exact row_fits_of_allocation (inBank i) count bankBefore top (i.isLt.trans_le ((bound.trans cells.le).trans count)) (controlRow_at i).2.2.2
  · intro i j _ k
    apply beyond_four_outside_le (inBank i) count bankBefore
    change pre.four ≤ pre.six+6*j.val+k.val
    have e : pre.four+4*pre.bound.cells=pre.six := rfl
    omega

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedNativeDemandPacket
section
/-! # The signed physical packet for the numbered cell and cable directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Diagonal Diagonal.CellEntries BorderVNP.Cube Cube.Physical
open scoped Classical

variable {D C ne np r : ℕ} {P Team K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (bounds : dir.DestinationBounds)
    (cube : FixedCube K) (teams : Fin (r+1) ≃ Team) {d : ℕ} (hd : 0<d) {volume : ℝ} {cap : ℕ}

local notation "list" => rows N cell edge port dir old live gap
local notation "recv" => receiver N cell edge port dir old live gap bounds
local notation3 (prettyPrint := false) "cost" => fun i : Fin (list).length => (list)[i.val].width

/-- The selected packet uses physical sparse-cable order and the native ascending
cell scan. Its greedy scheduling sees exactly the certified delivery list. -/
noncomputable def packet
    (budget : PackedLabelBudget N cell recv cost volume cap (d^(cube.pred+1))) :
    PacketPlacement Team cube.pred d cube.b cube.h cube.copies N :=
  PacketPlacement.ofNativeMean teams cube.width N cell recv cost (cableOrder N cell edge)
    (List.finRange C) (List.nodup_finRange _) (by ext; simp) hd cube.block_pos budget

/-- Deterministic native team stored for every selector and every group
of the common signed packet, including groups with zero outgoing volume. -/
theorem packet_owner (budget : PackedLabelBudget N cell recv cost volume cap (d^(cube.pred+1)))
    (sel : Packet cube.pred d (blocksFor volume (cube.h*cube.b) (d^(cube.pred+1))) →
      Selector cube.pred cube.copies cube.h) (g : Fin d) :
    teams.symm ((packet N cell edge port dir old live gap bounds cube teams hd budget).team sel g) =
      greedyOwner r cube.b cube.width (meanPackedLabel N cell recv cost (List.finRange C) cube.pred d hd)
        recv cost sel g :=
  teams.symm_apply_apply _

/-- The physical scheduler writes the owner of the packet selected on this
same published geometry, for the actual passing length declaration. -/
theorem packet_owner_stored {l : GroupWeights.Layout} {tl : TeamNative.Layout}
    (teamOrder : Fin (tl.r+1) ≃ Team) (positive : 0<l.groups)
    (budget : PackedLabelBudget N cell recv cost volume cap (l.groups^(cube.pred+1)))
    (ids : Fin C ≃ Fin l.cells) {before after : ℕ → ℕ}
    (scheduled : GroupWeights.ScheduleResult l tl before after)
    (sel : Packet cube.pred l.groups (blocksFor volume (cube.h*cube.b) (l.groups^(cube.pred+1))) →
      Selector cube.pred cube.copies cube.h)
    {decl : LengthDeclaration cube.pred l.groups} (accepted : passesLengths cube.b cube.width sel decl)
    (image : GroupWeights.PhysicalImage l before (blocksFor volume (cube.h*cube.b) (l.groups^(cube.pred+1)))
      cube.b cube.copies cube.h decl (meanPackedLabel N cell recv cost (List.finRange C) cube.pred l.groups positive ∘ ids.symm)
      (ids ∘ recv) cost) (g : Fin l.groups) :
    after (tl.owners+g.val) =
      (teamOrder.symm ((packet N cell edge port dir old live gap bounds cube teamOrder positive budget).team sel g)).val :=
  PacketPlacement.ofNativeMean_owner_stored teamOrder cube.width N cell recv cost ids (cableOrder N cell edge)
    (List.finRange C) (List.nodup_finRange _) (by ext; simp) positive cube.block_pos budget scheduled sel accepted image g

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI
end
end
end
