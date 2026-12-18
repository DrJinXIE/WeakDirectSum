module
-- Split at an original section boundary. See NOTICE and audit/line-limits.md.
public import OAI.Grouped.G034First

@[expose] public section
-- CLEAN MODULE OAI.Compact.P067
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubeLabelNative
section


/-! # Reading all §8.1 labels back from the initialized native directory

The fixed program receives only the original compressed cable and delivery tables
and their allocation frame. It reconstructs the sparse index, tries every legal label,
commits the least minimizer, and writes the same codes as the mathematical label scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA RoutingISA.LabelTrial VPVNP.BurstRAM

/-- The three quantities used by the physical bin pass are exactly the old mean
and old and new incident subtotals on the assigned prefix. -/
theorem indexed_means (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (al : Allocated l)
    (lab z : ℕ) (hz : l.labels = z+1) (sep : lab+l.cells ≤ l.heads) :
    IndexedBinMeans l m ep lab z (image l m).mem := by
  intro c v p rows t b traffic
  let s := cellsBefore l.cells c.val
  let x := stage traffic z c.val
  have view := image_view l m al ep
  have old := stage_cache l m ep al (image l m) view lab z hz sep c.val c.isLt.le
  have prior (o : Fin l.cells) : o ∈ s ↔ o < c := by
    change o ∈ cellsBefore l.cells c.val ↔ o.val < c.val
    simp only [cellsBefore,Finset.mem_filter,Finset.mem_univ,true_and]
  have demand : t (p.demands+c.val) = sumWidth
      (fun i => if (deliveryAt l m i).1 = c.val then (deliveryAt l m i).2 else 0) l.deliveryCount := by
    have ah := al.heads
    have an := al.nodes
    have ad := al.data
    exact (old.inputs _ (show l.heads ≤ l.data+c.val by omega)
      (show l.data+c.val < l.cableMean by have := c.isLt; omega)).trans (view.data c.val c.isLt)
  have weights (j) := p.incident_tables l m ep t c s x v hz prior (fun o ho => old.labels o ho) demand j
  exact ⟨s,x,old.means,fun j => congrArg Prod.fst (weights j),fun j => congrArg Prod.snd (weights j)⟩

/-- Every native probe and arithmetic operation on the reachable tables is justified by
the initial public allocation and a single polynomial envelope on the input widths. -/
theorem fitted_tables (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (al : Allocated l)
    (lab z w : ℕ) (hz : l.labels = z+1) (sep : lab+l.cells ≤ l.heads)
    (addresses : l.dataMean+l.labels ≤ 2^w) (cap : wordEnvelope l.labels (inputWidth l m) < 2^w) :
    (l.trialFrame lab).Fitted w z (directoryRows l m) (image l m).mem := by
  obtain ⟨count,cab,dat,means,score⟩ := wordCaps l m ep w cap
  have ah := al.heads
  have an := al.nodes
  have ad := al.data
  have ac := al.cableMean
  have space : ChooserSpace l m lab w := ⟨addresses,by omega,cab,dat⟩
  rw [hz] at means score
  exact indexed_frame_fitted (image_view l m al ep) al ep (Or.inl sep) space hz count means score
    (indexed_means l m ep al lab z hz sep)

/-- Execute the deterministic public §8.1 chooser on the actual compressed arrays.
Every output word equals its least-minimizer code, including in empty or singleton
cell layouts. The trace bound includes index construction, every bin trial and commit,
and the cost of addressing each output. Words below both the heads and the label array
retain their original values. -/
theorem native_table_codes {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (z : ℕ) (s : Bank w) (m : Memory w) :
    let before := readings m
    let base := (pub 0).val
    let l := layout base before
    let lab := before (base+48)
    ∀ (ep : Endpoints l before), Allocated l → l.labels = z+1 → lab+l.cells ≤ l.heads →
    base+56 < l.heads → l.dataMean+l.labels ≤ 2^w →
    wordEnvelope l.labels (inputWidth l before) < 2^w →
    ∃ tr t mt, Runs pub macros directoryProgram s m tr t mt ∧ traceCost tr ≤ directoryTicks l z before ∧
      (t 1).val = l.cells ∧
      (∀ c : Fin l.cells, (mt (lab+c.val)).val = (Physical.tableCodes l before ep z c).val) ∧
      ∀ addr < lab, mt addr = m addr := by
  intro before base l lab ep al hz sep frame addresses cap
  have fit := Fits.of_envelope l before ep w (hz ▸ Nat.zero_lt_succ _) addresses cap
  have chooser := fitted_tables l before ep al lab z w hz sep addresses cap
  have ah := al.heads
  have an := al.nodes
  have ad := al.data
  have ac := al.cableMean
  have hf : base+56 < 2^w := by omega
  obtain ⟨tr,t,mt,run,cost,done,mem,_⟩ := directoryProgram_run pub macros z s m frame hf al ep fit chooser
  let rows := directoryRows l before
  let p := l.trialFrame lab
  let init := (image l before).mem
  change readings mt = p.prefix z rows init l.cells at mem
  have view := image_view l before al ep
  have last := stage_cache l before ep al _ view lab z hz sep l.cells le_rfl
  refine ⟨_,_,_,run,cost,done,?_,?_⟩
  · intro c
    change readings mt (lab+c.val) = _
    rw [mem,← stage_tables l before ep z]
    exact last.labels c c.isLt
  · intro addr h
    apply Fin.ext
    change readings mt addr = before addr
    rw [mem]
    have sepCache : p.cables+p.Z^2 ≤ p.data := by simpa only [p,Layout.trialFrame,pow_two] using ac
    rw [p.prefix_off z rows init l.cells addr]
    · exact view.input _ (by omega)
    · intro i _ eq
      have low := p.cacheAddr_lower sepCache i
      change l.cableMean ≤ p.cacheAddr i at low
      omega
    · intro j _; change addr ≠ lab+j; omega

/-- The ordinary team dispatcher fetches precisely the events of the constructed run.
Each event consumes zero guess bits, has positive sign and costs one ordinary tick. -/
theorem directory_dispatch {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m tr t mt} (r : Runs pub macros directoryProgram s m tr t mt) :
    TeamRAM.execute (directoryProgram.program.fetch pub macros) ⟨0,s⟩ m (tr.map TeamRAM.Event.choices) = some tr ∧
    traceCost tr = tr.length ∧ ∀ e ∈ tr, e.choices = [] ∧ e.sign = .plus :=
  ⟨r.execute,r.deterministic_cost directoryProgram_deterministic,r.unsigned_events (by decide)⟩

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubeGroupDirectoryWords
section


/-! # Physical group-weight inputs returned by the native cube directory

The directory computes both the winning label code and the sum of the widths
of the seven-word delivery rows for each packed cell. The group histogram
reads these two arrays at the public addresses in fields 48 and 51.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical RoutingISA RoutingISA.LabelTrial VPVNP.BurstRAM

/-- The two per-cell word arrays returned by the public label routine. -/
structure DirectoryWords (dir : LabelIndex.Layout) (before : ℕ → ℕ) (ep : LabelIndex.Endpoints dir before)
    (z labelBase : ℕ) (after : ℕ → ℕ) : Prop where
  /-- The winner of the actual sparse public scan. -/
  labels : ∀ c : Fin dir.cells, after (labelBase+c.val) = (tableCodes dir before ep z c).val
  /-- Incoming width from every actual seven-word delivery row. -/
  demands : ∀ c : Fin dir.cells, after (dir.data+c.val) = ∑ j : Fin dir.deliveryCount,
    if (LabelIndex.deliveryAt dir before j.val).1 = c.val then (LabelIndex.deliveryAt dir before j.val).2 else 0

/-- Subsequent header or schedule preparation preserves both arrays whenever its
writes avoid their addresses. -/
theorem DirectoryWords.congr {dir : LabelIndex.Layout} {before after next : ℕ → ℕ}
    {ep : LabelIndex.Endpoints dir before} {z labelBase : ℕ}
    (words : DirectoryWords dir before ep z labelBase after)
    (labels : ∀ c : Fin dir.cells, next (labelBase+c.val) = after (labelBase+c.val))
    (demands : ∀ c : Fin dir.cells, next (dir.data+c.val) = after (dir.data+c.val)) :
    DirectoryWords dir before ep z labelBase next :=
  ⟨fun c => (labels c).trans (words.labels c),fun c => (demands c).trans (words.demands c)⟩

/-- One physical execution computes all labels and incoming sums together.
The certificate counts the real initializer, scans, and winner commits. -/
theorem native_directory_words {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (z : ℕ) (s : Bank w) (m : Memory w) :
    let before := readings m
    let base := (pub 0).val
    let dir := LabelIndex.layout base before
    let labelBase := before (base+48)
    ∀ (ep : LabelIndex.Endpoints dir before), LabelIndex.Allocated dir → dir.labels = z+1 →
      labelBase+dir.cells ≤ dir.heads → base+56 < dir.heads → dir.dataMean+dir.labels ≤ 2^w →
      LabelIndex.wordEnvelope dir.labels (LabelIndex.inputWidth dir before) < 2^w →
      BoundedRun pub macros LabelIndex.directoryProgram s m (LabelIndex.directoryTicks dir z before)
        (fun state => DirectoryWords dir before ep z labelBase state.mem) := by
  intro before base dir labelBase ep allocated labels separate frame addresses envelope
  have fit := LabelIndex.Fits.of_envelope dir before ep w (labels ▸ Nat.zero_lt_succ _) addresses envelope
  have chooser := LabelIndex.fitted_tables dir before ep allocated labelBase z w labels separate addresses envelope
  have ah := allocated.heads
  have an := allocated.nodes
  have ad := allocated.data
  have ac := allocated.cableMean
  obtain ⟨tr,t,mt,run,cost,_,mem,_⟩ :=
    LabelIndex.directoryProgram_run pub macros z s m frame (by omega) allocated ep fit chooser
  let initial := LabelIndex.image dir before
  let p := dir.trialFrame labelBase
  change readings mt = p.prefix z (LabelIndex.directoryRows dir before) initial.mem dir.cells at mem
  have view := LabelIndex.image_view dir before allocated ep
  have last := stage_cache dir before ep allocated initial view labelBase z labels separate dir.cells le_rfl
  refine ⟨tr,t,mt,run,cost,?_,?_⟩
  · intro c
    change readings mt (labelBase+c.val) = _
    rw [mem,← stage_tables dir before ep z]
    exact last.labels c c.isLt
  · intro c
    change readings mt (dir.data+c.val) = _
    rw [mem]
    exact (last.inputs _ (by omega) (by have := c.isLt; omega)).trans
      ((view.data _ c.isLt).trans (LabelIndex.sumWidth_eq_fin _ _))

variable {l : Layout} {dir : LabelIndex.Layout} {before mem : ℕ → ℕ}
variable {ep : LabelIndex.Endpoints dir before} {n blocks b K h : ℕ}

/-- Product label decoded from the public chooser, using the numbering in the
group-weight layout. -/
def directoryLabel (cells : l.cells = dir.cells) (hd : 0 < l.groups)
    (ep : LabelIndex.Endpoints dir before) (n : ℕ) (c : Fin l.cells) :=
  decodeProduct n l.groups hd (tableCodes dir before ep (l.groups^(n+1)-1) (finCongr cells c))

/-- Destination group cell ordinal of a genuine seven-word row. -/
def directoryRecv (cells : l.cells = dir.cells) (ep : LabelIndex.Endpoints dir before) (j : Fin dir.deliveryCount) :
    Fin l.cells := ⟨(LabelIndex.deliveryAt dir before j.val).1,cells ▸ ep.deliveries _ j.isLt⟩

/-- Combine the actual returned directory words with the claimed row array,
its selector header, and the packet dimensions. This constructs all the
physical inputs to the native weight computation. -/
theorem DirectoryWords.toPhysicalImage (D : LengthDeclaration n l.groups)
    (hd : 0 < l.groups) (cells : l.cells = dir.cells) (demandBase : l.demands = dir.data)
    (words : DirectoryWords dir before ep (l.groups^(n+1)-1) l.labels mem)
    (axes : l.axes = n+1) (axis : l.axis = D.1.val)
    (rows : CubeLengths.StoredRows mem l.rows D.2)
    (selectors : l.selectors = 2*blocks*(l.groups.choose 2)^n *
      VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h)
    (alphabet : l.alphabet = l.groups^(n+1)) (blockCount : l.blocks = blocks) (blockWidth : l.blockWidth = h*b) :
    PhysicalImage l mem blocks b K h D (directoryLabel cells hd ep n) (directoryRecv cells ep)
      (fun j => (LabelIndex.deliveryAt dir before j.val).2) := by
  refine ⟨axes,axis,rows,selectors,alphabet,blockCount,blockWidth,?_,?_⟩
  · intro c
    have eq := words.labels (finCongr cells c)
    simpa only [directoryLabel,decodeProduct,Equiv.trans_apply,Equiv.apply_symm_apply,finCongr_apply_coe] using eq
  · intro c
    rw [demandBase]
    have eq := words.demands (finCongr cells c)
    simp only [finCongr_apply_coe] at eq
    rw [eq]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hit : (LabelIndex.deliveryAt dir before j.val).1 = c.val
    · have ok : directoryRecv cells ep j = c := Fin.ext hit
      simp [hit,ok]
    · have no : directoryRecv cells ep j ≠ c := fun e => hit (congrArg Fin.val e)
      simp [hit,no]

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubeISALocalRowFinish
section


/-! # Returning from the native local row tally

The post-tally fragment restores the vertex cursor before scanning the actual
and declared rows. The strict-row return also undoes the orientation swap
used to tally the second set of singletons.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM CubeLengths

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- The five fixed instructions restore the cursor and prepare the two-array comparison. -/
theorem finish_run (r : Bank w) (m : Memory w) (n actual claimed saved : ℕ)
    (zero : readings r 0 = 0) (one : readings r 1 = 1) (dim : readings r 5 = n)
    (left : readings r 9 = actual) (right : readings r 59 = claimed) (cursor : readings r 61 = saved)
    (fit : n+1 < 2^w) :
    BoundedRun pub mac finish r m 5 (fun z =>
      z.reg 7 = saved ∧ z.reg 56 = 0 ∧ z.reg 57 = n+1 ∧ z.reg 58 = actual ∧
        z.reg 59 = claimed ∧ z.reg 60 = 1 ∧ z.mem = readings m) := by
  apply (finish.runFixed pub mac r m (by
    simp (config := {decide := true}) [finish,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,NatState.ofWords,dim,one,fit])).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [finish,Code.block,Code.fixedEval,Code.evalNat,addressOp,
    NatState.ofWords,zero,one,dim,left,right,cursor]

/-- Return and compare every computed count. Successful runs restore the original vertex
cursor, preserve memory and characterize exactly equality with the advertised row. -/
theorem finishCompare_run (r : Bank w) (m : Memory w) (n actual claimed saved : ℕ)
    (zero : readings r 0 = 0) (one : readings r 1 = 1) (dim : readings r 5 = n)
    (left : readings r 9 = actual) (right : readings r 59 = claimed) (cursor : readings r 61 = saved)
    (fit : n+1 < 2^w) (roomA : actual+(n+1) ≤ 2^w) (roomB : claimed+(n+1) ≤ 2^w) :
    TestRun pub mac (.seq finish compare) r m (5+((n+1)*(rowBody.slots+1)+1))
      (∀ j : Fin (n+1), readings m (actual+j.val) = readings m (claimed+j.val))
      (fun z => z.mem = readings m ∧ z.reg 7 = saved) := by
  let first := (finish_run pub mac r m n actual claimed saved zero one dim left right cursor fit).asTest
    (by decide)
  apply (first.seq (b := compare) (cb := (n+1)*(rowBody.slots+1)+1) (ob := ∀ j : Fin (n+1),
    readings m (actual+j.val) = readings m (claimed+j.val))
    (Q := fun z => z.mem = readings m ∧ z.reg 7 = saved) ?_).mono le_rfl (by simp) (fun _ h => h)
  intro t mt h
  obtain ⟨h7,h56,h57,h58,h59,h60,hmem⟩ := h
  change readings mt = readings m at hmem
  apply (compare_run pub mac t mt actual claimed (n+1) h56 h57 h58 h59 h60 roomA roomB).mono le_rfl
  · rw [hmem]
  · intro z kept
    exact ⟨kept.1.trans hmem,(kept.2 7 (by decide)).trans h7⟩

/-- Restoring the strict row's ordered endpoint registers costs three copies before
the same exact comparison. The scan returns the caller's cursor and preserves memory. -/
theorem swapFinishCompare_run (r : Bank w) (m : Memory w) (n actual claimed saved : ℕ)
    (zero : readings r 0 = 0) (one : readings r 1 = 1) (dim : readings r 5 = n)
    (left : readings r 9 = actual) (right : readings r 59 = claimed) (cursor : readings r 61 = saved)
    (fit : n+1 < 2^w) (roomA : actual+(n+1) ≤ 2^w) (roomB : claimed+(n+1) ≤ 2^w) :
    TestRun pub mac (.seq SingleTally.swap (.seq finish compare)) r m (3+(5+((n+1)*(rowBody.slots+1)+1)))
      (∀ j : Fin (n+1), readings m (actual+j.val) = readings m (claimed+j.val))
      (fun z => z.mem = readings m ∧ z.reg 7 = saved) := by
  have prep : BoundedRun pub mac SingleTally.swap r m 3 (fun z => z.reg 0 = 0 ∧ z.reg 1 = 1 ∧
      z.reg 5 = n ∧ z.reg 9 = actual ∧ z.reg 59 = claimed ∧ z.reg 61 = saved ∧ z.mem = readings m) := by
    apply (SingleTally.swap.runFixed pub mac r m (by
      simp [SingleTally.swap,Code.block,Code.fixedSafe,Code.safeReadOnly])).mono le_rfl
    rintro _ rfl
    simp (config := {decide := true}) [SingleTally.swap,Code.block,Code.fixedEval,Code.evalNat,
      NatState.ofWords,zero,one,dim,left,right,cursor]
  apply ((prep.asTest (by decide)).seq (b := .seq finish compare) (cb := 5+((n+1)*(rowBody.slots+1)+1))
    (ob := ∀ j : Fin (n+1), readings m (actual+j.val) = readings m (claimed+j.val))
    (Q := fun z => z.mem = readings m ∧ z.reg 7 = saved) ?_).mono le_rfl (by simp) (fun _ h => h)
  intro t mt h
  obtain ⟨hz,ho,hd,ha,hb,hc,hmem⟩ := h
  change readings mt = readings m at hmem
  simpa only [hmem] using finishCompare_run pub mac t mt n actual claimed saved hz ho hd ha hb hc
    fit roomA roomB

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0349x0
section


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedState
section
/-! # Persistent site-local sparse histories

A site keeps its one-copy tables and earlier row blocks once. Every new layer
contributes only its interval ties. Local addresses start at zero. Each round
reserves the previous incident word area directly after the previous private
area, so a retained row continues to use exactly the same site-local integers.
A final cell gives the whole site one offset and its one-copy list one box
prefix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical

/-- A site-local private area, current incident area and persistent public row blocks.
The newest block is consed onto a shared list; older blocks are stored only once. -/
structure Site where
  /-- Size of the private and previously staged portion. -/
  work : ℕ
  /-- Number of bits in the current canonical incidence words of this site. -/
  incoming : ℕ
  /-- Opaque one-copy local tables, independent of movement and subsequent histograms. -/
  boxes : List (List Factor)
  /-- Newest-first history of concrete, site-local sparse record blocks. -/
  layers : List (List Record)

/-- Physical rows in chronological order, as expected by the factor sweep. -/
def Site.rows (s : Site) : List Record := s.layers.reverse.flatten

/-- Whole size of the intrinsic site-local bank, before final placement in a cell. -/
def Site.size (s : Site) : ℕ := s.work + s.incoming

/-- The actual unmerged site directory. Count reports are aggregated at the final cell. -/
def Site.directory (s : Site) : Directory := ⟨s.boxes,s.rows,[]⟩

/-- A compressed equality interval between two adjacent generations of the site's inputs. -/
structure Slice where
  /-- Start within the previous generation's concatenated incidence words. -/
  oldStart : ℕ
  /-- Start within the next generation's concatenated incidence words. -/
  newStart : ℕ
  /-- Number of consecutive bits tied by this single public record. -/
  width : ℕ
  deriving DecidableEq

/-- One equality row on two actual ranges in the persistent site-local bank. -/
def Slice.record (s : Site) (p : Slice) : Record :=
  .equal 1 p.width ⟨s.work+p.oldStart,0,1⟩ ⟨s.size+p.newStart,0,1⟩

/-- A retained site acquires exactly its old incidence words as private staging, and
shares all prior table and row data. -/
def Site.retain (s : Site) (newInput : ℕ) (cuts : List Slice) : Site :=
  ⟨s.size,newInput,s.boxes,(cuts.map (Slice.record s)) :: s.layers⟩

/-- Every prior row is retained once, followed by exactly one command per incoming interval. -/
theorem Site.retain_rows (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).rows = s.rows ++ cuts.map (Slice.record s) := by
  simp [Site.retain,Site.rows,List.flatten_append]

/-- New rows never create a one-copy factor visit. Earlier visits, including their
relative address, copy ordinal, sign and selected table position, retain their order. -/
theorem Site.retain_occurrences (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).directory.occurrences = s.directory.occurrences := by
  have hn : (cuts.flatMap (fun _ => ([] : List Occurrence))) = [] := by induction cuts <;> simp_all
  simp only [Site.directory,Directory.occurrences,Site.retain_rows,List.flatMap_append,List.flatMap_map,
    Slice.record,hn,List.append_nil]
  rfl

/-- The result seen by a local signed/tally table before aggregation of cell-wide
count reports. Absence denotes rejection; every successful factor observation is
retained, even a zero-valued gadget position. -/
noncomputable def Site.observe (s : Site) (bank : ℕ → Bool) : Option (List (Bool × Option ℕ)) :=
  if ∀ r ∈ s.rows, r.Valid s.boxes bank then s.directory.observations bank else none

/-- The new layer restricts only its interval equalities. All other checks and
all actual one-copy observations belong to the retained program. -/
theorem Site.observe_retain (s : Site) (n : ℕ) (cuts : List Slice) (bank : ℕ → Bool) :
    (s.retain n cuts).observe bank =
      if ∀ p ∈ cuts, (p.record s).Valid s.boxes bank then s.observe bank else none := by
  have obs : (s.retain n cuts).directory.observations bank = s.directory.observations bank := by
    unfold Directory.observations
    rw [s.retain_occurrences]
  simp only [Site.observe,Site.retain_rows,List.forall_mem_append,List.forall_mem_map,obs]
  change (if (∀ r ∈ s.rows, r.Valid s.boxes bank) ∧ (∀ p ∈ cuts, (p.record s).Valid s.boxes bank) then
      s.directory.observations bank else none) = _
  split_ifs <;> simp_all

/-- Row count grows additively along a retained history. -/
theorem Site.retain_count (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).rows.length = s.rows.length + cuts.length := by
  rw [s.retain_rows,List.length_append,List.length_map]

/-- Final absolute records use the owning cell's bit prefix and merged one-copy box ordinal. -/
def Site.placedRows (s : Site) (offset boxOffset : ℕ) : List Record :=
  s.rows.map (fun r => (r.shift offset).rebaseBox boxOffset)

/-- A retained layer compiles by one reference to its predecessor's row block plus
the current translated slice commands. No table literal is duplicated. -/
theorem Site.placedRows_retain (s : Site) (n : ℕ) (cuts : List Slice) (offset boxOffset : ℕ) :
    (s.retain n cuts).placedRows offset boxOffset = s.placedRows offset boxOffset ++
      cuts.map (fun p => (p.record s).shift offset) := by
  simp only [Site.placedRows,Site.retain_rows,List.map_append,List.map_map]
  rfl

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedStaging
section
/-! # Unique staging for an inherited interval layer

The old site can still have its own nondeterministic private choices. For each
such choice and each current physical input there is exactly one extension
to the added old incidence slots. Summing the actual sparse interpreter over
the larger bank therefore recovers its old table on the reconstructed words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical

/-- A complete site-local finite bank, extended by zero outside its allocated extent. -/
def bits {a b : ℕ} (work : Fin a → Bool) (input : Fin b → Bool) (k : ℕ) : Bool :=
  if h : k < a+b then Fin.append work input ⟨k,h⟩ else false

theorem bits_left {a b : ℕ} (work : Fin a → Bool) (input : Fin b → Bool) (i : Fin a) :
    bits work input i.val = work i := by
  rw [bits,dite_eq_left (i.isLt.trans_le (Nat.le_add_right _ _))]
  exact Fin.append_left work input i

theorem bits_right {a b : ℕ} (work : Fin a → Bool) (input : Fin b → Bool) (i : Fin b) :
    bits work input (a+i.val) = input i := by
  rw [bits,dite_eq_left (Nat.add_lt_add_left i.isLt a)]
  exact Fin.append_right work input i

/-- Evidence that the static interval list copies precisely the named old input from
the new incidence array. Many lanes can share one compressed record. -/
structure Covers (old next : ℕ) (cuts : List Slice) (read : Fin old → Fin next) : Prop where
  /-- Each clipped interval stays inside the old input. -/
  oldFit : ∀ p ∈ cuts, p.oldStart+p.width ≤ old
  /-- Each canonical source slice stays inside the new input. -/
  newFit : ∀ p ∈ cuts, p.newStart+p.width ≤ next
  /-- Every lane in the interval denotes the specified physical source. -/
  agrees : ∀ p (hp : p ∈ cuts) (i : Fin p.width),
    (read ⟨p.oldStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le (oldFit p hp)⟩).val = p.newStart+i.val
  /-- Every old lane occurs in at least one emitted row. -/
  covers : ∀ k : Fin old, ∃ p ∈ cuts, ∃ i : Fin p.width, p.oldStart+i.val = k.val

/-- The site's complete observable behavior depends only on its own finite bank.
This locality is preserved when more sparse layers are added. -/
def Site.Local (s : Site) : Prop :=
  ∀ (a b : ℕ → Bool), (∀ i < s.size, a i = b i) → s.observe a = s.observe b

private theorem tie_iff (s : Site) {n : ℕ} (p : Slice)
    (h₁ : p.oldStart+p.width ≤ s.incoming) (h₂ : p.newStart+p.width ≤ n)
    (g : Fin s.work → Bool) (old : Fin s.incoming → Bool) (new : Fin n → Bool) :
    (p.record s).Valid s.boxes (bits (Fin.append g old) new) ↔
      ∀ i : Fin p.width,
        old ⟨p.oldStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le h₁⟩ =
        new ⟨p.newStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le h₂⟩ := by
  have left (i : Fin p.width) :
      bits (Fin.append g old) new (s.work + (p.oldStart+i.val)) =
      old ⟨p.oldStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le h₁⟩ := by
    let j : Fin s.incoming := ⟨p.oldStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le h₁⟩
    exact (bits_left (Fin.append g old) new (j.natAdd s.work)).trans (Fin.append_right g old j)
  have right (i : Fin p.width) :
      bits (Fin.append g old) new (s.size + (p.newStart+i.val)) =
      new ⟨p.newStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le h₂⟩ :=
    bits_right (Fin.append g old) new ⟨p.newStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le h₂⟩
  constructor
  · intro h i
    have he := h 0 (by decide) i i.isLt
    simp only [Port.atBit,zero_mul,add_zero,mul_one,Nat.add_assoc] at he
    exact (left i).symm.trans (he.trans (right i))
  · intro h copy hcopy k hk
    let i : Fin p.width := ⟨k,hk⟩
    simpa only [Slice.record,Port.atBit,mul_zero,add_zero,mul_one,Nat.add_assoc] using
      (left i).trans ((h i).trans (right i).symm)

/-- The genuine interval checks uniquely determine all added staging bits. -/
theorem ties_iff (s : Site) {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n)
    (cover : Covers s.incoming n cuts read)
    (g : Fin s.work → Bool) (old : Fin s.incoming → Bool) (new : Fin n → Bool) :
    (∀ p ∈ cuts, (p.record s).Valid s.boxes (bits (Fin.append g old) new)) ↔ old = new ∘ read := by
  constructor
  · intro h
    funext k
    obtain ⟨p,hp,i,hk⟩ := cover.covers k
    have ht := (tie_iff s p (cover.oldFit p hp) (cover.newFit p hp) g old new).mp (h p hp) i
    let o : Fin s.incoming := ⟨p.oldStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le (cover.oldFit p hp)⟩
    have he : o = k := Fin.ext hk
    have hn : read o = ⟨p.newStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le (cover.newFit p hp)⟩ := Fin.ext (cover.agrees p hp i)
    exact (congrArg old he).symm.trans (ht.trans ((congrArg new hn).symm.trans (congrArg (new ∘ read) he)))
  · rintro rfl p hp
    apply (tie_iff s p (cover.oldFit p hp) (cover.newFit p hp) g _ new).mpr
    intro i
    exact congrArg new (Fin.ext (cover.agrees p hp i))

/-- A correctly staged site has exactly the old observation, while any incorrect
extension is rejected by the actual interval records. -/
theorem observe_layer (s : Site) (locality : s.Local) {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n)
    (cover : Covers s.incoming n cuts read) (g : Fin s.work → Bool) (old : Fin s.incoming → Bool)
    (new : Fin n → Bool) :
    (s.retain n cuts).observe (bits (Fin.append g old) new) =
      if old = new ∘ read then s.observe (bits g old) else none := by
  rw [s.observe_retain]
  have he := ties_iff s cuts read cover g old new
  by_cases h : old = new ∘ read
  · rw [ite_eq_left (he.mpr h),ite_eq_left h]
    apply locality
    intro i hi
    change i < s.work + s.incoming at hi
    rw [bits_left (Fin.append g old) new ⟨i,hi⟩,bits,dite_eq_left hi]
  · simp only [ite_eq_right (fun y => h (he.mp y)),ite_eq_right h]

/-- The older checks, observations, and new incidence equalities all remain local to the enlarged bank. -/
theorem Site.local_retain (s : Site) (loc : s.Local) {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n)
    (cover : Covers s.incoming n cuts read) : (s.retain n cuts).Local := by
  intro a b h
  have old := loc a b (fun i hi => h i (hi.trans_le (Nat.le_add_right _ _)))
  have agrees (p : Slice) (hp : p ∈ cuts) : (p.record s).Valid s.boxes a ↔ (p.record s).Valid s.boxes b := by
    change (∀ c < 1, ∀ k < p.width, a _ = a _) ↔ (∀ c < 1, ∀ k < p.width, b _ = b _)
    apply forall_congr'; intro c
    apply imp_congr_right; intro _
    apply forall_congr'; intro k
    apply imp_congr_right; intro hk
    have h₁ := (Nat.add_lt_add_left hk p.oldStart).trans_le (cover.oldFit p hp)
    have h₂ := (Nat.add_lt_add_left hk p.newStart).trans_le (cover.newFit p hp)
    simp only [Port.atBit,mul_zero,add_zero,mul_one,Nat.add_assoc]
    rw [h _ ((Nat.add_lt_add_left h₁ s.work).trans_le (Nat.le_add_right s.size n)),h _ (Nat.add_lt_add_left h₂ s.size)]
  simp only [Site.observe_retain,old]
  congr 1
  exact propext (forall_congr' fun p => forall_congr' fun hp => agrees p hp)

/-- Local table read after summing its own private choices. Signed and tagged values
can interpret the same successful observation sequence. -/
noncomputable def Site.value {R : Type*} [AddCommMonoid R] (s : Site) (weight : List (Bool × Option ℕ) → R)
    (input : Fin s.incoming → Bool) : R :=
  ∑ work : Fin s.work → Bool, (s.observe (bits work input)).elim 0 weight

/-- The physical value of a retained sparse site is exactly its former table on the
reconstructed old wires. The equality holds for all exterior assignments and arbitrary
commutative additive target values. -/
theorem value_retain {R : Type*} [AddCommMonoid R] (s : Site) (loc : s.Local) {n : ℕ}
    (cuts : List Slice) (read : Fin s.incoming → Fin n) (cover : Covers s.incoming n cuts read)
    (weight : List (Bool × Option ℕ) → R) (new : Fin n → Bool) :
    (s.retain n cuts).value weight new = s.value weight (new ∘ read) := by
  classical
  let term (work : Fin (s.work+s.incoming) → Bool) := ((s.retain n cuts).observe (bits work new)).elim 0 weight
  change (∑ work, term work) = _
  rw [← (Fin.appendEquiv (α := Bool) s.work s.incoming).sum_comp term,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  change (∑ old, ((s.retain n cuts).observe (bits (Fin.append g old) new)).elim 0 weight) = _
  simp_rw [observe_layer s loc cuts read cover]
  rw [Finset.sum_eq_single (new ∘ read)]
  · simp
  · intro old _ h; simp [h]
  · simp

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedPieces
section
/-! # Physical interval list for a retained site

Each original cable contributes its compressed bands, using the chosen
source or destination hook when cut. A loop uses the source hook once.
Each attached exterior port contributes one intact interval. Both endpoints
of a slice are stable local addresses in consecutive incidence generations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.SeedIntervals Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P A : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (binName : S → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
noncomputable abbrev G := (output e p bin perm positive first q).layout

/-- The clipped descriptor actually emitted for a charged or uncharged old cable. -/
noncomputable def priorDescriptor (z : p.layout.Edge) (b : Band D) : CutDescriptor :=
  match h : bin z with
  | none => frozenDescriptor p.layout 0 z b
  | some c => descriptor p.layout bin perm m binName (⟨z,h⟩ : {u // bin u = some c}) b

variable (v : p.layout.Site) (z : Incident p.layout v) (b : Band D)

omit [Fintype P] [Fintype S] [Field K] in
/-- The emitted interval width is exactly the live physical band width. -/
theorem priorSpan : (layout p.layout bin perm m).width (z.val,b) = (priorDescriptor (m := m) p bin perm binName z.val b).span := by
  unfold priorDescriptor
  split
  · rename_i h
    exact frozen_width p.layout bin perm m 0 z.val h b
  · rename_i c h
    exact descriptor_width p.layout bin perm m binName (⟨z.val,h⟩ : {u // bin u = some c}) b

omit [Fintype P] [Fintype S] [Field K] in
/-- Clipping preserves the public within-cable order, including empty frozen bands. -/
theorem priorOrdinal (k : Fin ((layout p.layout bin perm m).width (z.val,b))) :
    ((p.layout.bandOrder (label p.layout bin perm m) z.val b k).val).val =
      (priorDescriptor (m := m) p bin perm binName z.val b).localStart+k.val := by
  unfold priorDescriptor
  split
  · rename_i h
    cases b with
    | none => simpa [frozenDescriptor,CutDescriptor.localStart,cutOffset] using frozen_oldBit p.layout bin perm m z.val h k
    | some u =>
      have hk := k.isLt.trans_eq (frozen_width p.layout bin perm m 0 z.val h (some u))
      simp [frozenDescriptor,CutDescriptor.span,overlapWidth,cutOffset] at hk
  · rename_i c h
    exact bandOrder_eq_oldBit p.layout bin perm m binName (⟨z.val,h⟩ : {u // bin u = some c}) b k

omit [Fintype P] [Fintype S] [Field K] in
/-- The end of a clipped descriptor fits even if its band is empty. -/
theorem priorEnd :
    let row := priorDescriptor (m := m) p bin perm binName z.val b
    row.localStart+row.span ≤ p.layout.width z.val := by
  intro row
  have hw : row.width = p.layout.width z.val := by dsimp only [row,priorDescriptor]; split <;> rfl
  rw [← hw]
  simp only [CutDescriptor.localStart,CutDescriptor.span,overlapWidth,cutOffset]
  omega

variable {old next np : ℕ} (oldID : p.layout.Edge ↪ Fin old)
variable (nextID : (G e p bin perm positive first q).Edge ↪ Fin next) (portID : P ↪ Fin np)

/-- All compact equality rows of the site: one per incident cable band and one per attached port. -/
abbrev LayerRow := (Incident p.layout v × Band D) ⊕ Attached p.layout v

/-- Exterior attachments are inherited by the same old fine site. -/
def portOfOld (u : Attached p.layout v) : Attached (G e p bin perm positive first q) (.inl v) :=
  ⟨u.val,congrArg Sum.inl u.property⟩

/-- Public interval between the exact old and successor incidence arrays. -/
noncomputable def layerSlice : LayerRow p v → Slice
  | .inl (z,b) =>
    let d := priorDescriptor (m := m) p bin perm binName z.val b
    ⟨wireStart p.layout oldID portID v z + d.localStart,
      wireStart (G e p bin perm positive first q) nextID portID (.inl v)
        (oldBandWire e p bin perm positive first q v z b),d.span⟩
  | .inr u =>
    ⟨portStart p.layout oldID portID v u,portStart (G e p bin perm positive first q) nextID portID
      (.inl v) (portOfOld e p bin perm positive first q v u),bits u.val⟩

/-- The lane in the new physical array which the old tensor table reads. -/
noncomputable def laneOfOld : InputLane p.layout v → InputLane (G e p bin perm positive first q) (.inl v)
  | .inl ⟨z,k⟩ =>
    let u := (p.layout.bandIndex (label p.layout bin perm m) z.val).symm k
    .inl ⟨oldBandWire e p bin perm positive first q v z u.1,Fin.cast
      (oldBandWire_width e p bin perm positive first q v z u.1).symm u.2⟩
  | .inr ⟨u,k⟩ => .inr ⟨portOfOld e p bin perm positive first q v u,k⟩

omit [Fintype P] in
/-- The physical source selected at a specific compressed band is exactly that successor cable and lane. -/
theorem lane_band (k : Fin ((layout p.layout bin perm m).width (z.val,b))) :
    laneOfOld e p bin perm positive first q v (.inl ⟨z,(p.layout.bandOrder (label p.layout bin perm m) z.val b k).val⟩) =
      .inl ⟨oldBandWire e p bin perm positive first q v z b,
        Fin.cast (oldBandWire_width e p bin perm positive first q v z b).symm k⟩ := by
  let E := p.layout.bandIndex (label p.layout bin perm m) z.val
  let g (u : Σ b : Band D, Fin ((layout p.layout bin perm m).width (z.val,b))) :
      InputLane (G e p bin perm positive first q) (.inl v) :=
    .inl ⟨oldBandWire e p bin perm positive first q v z u.1,
      Fin.cast (oldBandWire_width e p bin perm positive first q v z u.1).symm u.2⟩
  exact congrArg g (E.symm_apply_apply ⟨b,k⟩)

/-- The physical reconstruction map between flattened incidence words. -/
noncomputable def layerRead : Fin (incoming p.layout v) → Fin (incoming (G e p bin perm positive first q) (.inl v)) :=
  (sourceOrder (G e p bin perm positive first q) nextID portID (.inl v)) ∘
    (laneOfOld e p bin perm positive first q v) ∘ (sourceOrder p.layout oldID portID v).symm

/-- The whole compressed interval table of a retained site. -/
noncomputable def layerCuts : List Slice :=
  List.ofFn fun i : Fin (Fintype.card (LayerRow p v)) =>
    layerSlice e p bin perm binName positive first q v oldID nextID portID ((Fintype.equivFin _).symm i)

/-- Every actual old-site row occurs in this table, and all table rows come from such a physical interval. -/
theorem mem_layerCuts {x : Slice} :
    x ∈ layerCuts e p bin perm binName positive first q v oldID nextID portID ↔
      ∃ r, x = layerSlice e p bin perm binName positive first q v oldID nextID portID r := by
  simp only [layerCuts,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨r,rfl⟩
    exact ⟨Fintype.equivFin _ r,by simp⟩

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedFields
section
/-! # Address and directory tags on frozen site-local packet words

The public site history marks precisely the fields to be relocated. A final
pass adds the site's absolute bit offset or its merged one-copy directory
offset to those words. Other scalar fields are copied verbatim. The tag order
is fixed by the sparse record schema, including all routes in a profile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse BankPacket Word

/-- Whether a stored public word is copied, shifted in the local bit bank, or
shifted in the merged one-copy box directory. -/
inductive Kind where | plain | bitAddress | boxID
  deriving DecidableEq

/-- Execute the relocation designated for one stored word. -/
def Kind.move (offset boxOffset : ℕ) : Kind → ℕ → ℕ
  | .plain,n => n
  | .bitAddress,n => offset+n
  | .boxID,n => boxOffset+n

def plain (xs : List ℕ) := xs.map (fun n => (Kind.plain,n))

def port (p : Port) : List (Kind × ℕ) :=
  [(.bitAddress,p.base),(.plain,p.copyStride),(.plain,p.laneStride)]

def route (r : Route) : List (Kind × ℕ) := plain [r.term,r.lanes] ++ port r.original ++ port r.compact

/-- Annotate the actual packet fields of one frozen local row. -/
def marked : Record → List (Kind × ℕ)
  | .zero n w p => plain [0,n,w] ++ port p
  | .equal n w p q => plain [1,n,w] ++ port p ++ port q
  | .box i b n d => [(.plain,2),(.boxID,i),(.bitAddress,b),(.plain,n),(.plain,d)]
  | .profile n s w h rs => plain [3,n] ++ port s ++ plain [w] ++ plain (h.length :: h) ++
      ((.plain,rs.length) :: rs.flatMap route)

private theorem plain_move (off id : ℕ) (xs : List ℕ) :
    (plain xs).map (fun w => w.1.move off id w.2) = xs := by
  simp [plain,List.map_map,Function.comp_def,Kind.move]

private theorem route_move (off id : ℕ) (r : Route) :
    (route r).map (fun w => w.1.move off id w.2) = Packet.route (r.shift off) := rfl

/-- The final address pass writes the exact canonical words of the relocated row. -/
theorem marked_move (off id : ℕ) (r : Record) :
    (marked r).map (fun w => w.1.move off id w.2) = Packet.record ((r.shift off).rebaseBox id) := by
  cases r with
  | zero | equal | box => rfl
  | profile n s w h rs =>
    simp only [marked,Record.shift,Record.rebaseBox,Packet.record,Packet.fieldList,Packet.vector,
      List.map_append,List.map_cons,plain_move,List.map_flatMap,List.flatMap_map,List.length_map]
    congr 2

/-- All stored site blocks carry their own relocation information, independent of which
final cell receives the site. -/
def Site.markedWords (s : Site) := s.rows.flatMap marked

/-- Applying the scalar relocator to the flattened history gives precisely the body's
actual tagged packet payload, in its stable observation order. -/
theorem Site.markedWords_move (s : Site) (off id : ℕ) :
    s.markedWords.map (fun w => w.1.move off id w.2) = (s.placedRows off id).flatMap Packet.record := by
  simp only [Site.markedWords,Site.placedRows,List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr
  intro r _
  exact marked_move off id r

/-- Growing the retained history preserves all prior marked words and appends only
the concrete new interval descriptors. -/
theorem Site.markedWords_retain (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).markedWords = s.markedWords ++ cuts.flatMap (marked ∘ Slice.record s) := by
  simp only [Site.markedWords,Site.retain_rows,List.flatMap_append,List.flatMap_map,Function.comp_def]

/-- Number of frozen public words added by an interval layer. -/
theorem Site.markedWords_growth (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).markedWords.length = s.markedWords.length + 9*cuts.length := by
  rw [s.markedWords_retain,List.length_append,List.length_flatMap]
  change _ + (cuts.map (fun _ => 9)).sum = _
  simp [Nat.mul_comm]

variable {I : Type*}

def rawCode (xs : List (WidthExpr I)) := xs.map (fun v => (Kind.plain,v))

def portCode (p : PortCode I) : List (Kind × WidthExpr I) :=
  [(.bitAddress,p.base),(.plain,p.copyStride),(.plain,p.laneStride)]

def routeCode (r : RouteCode I) : List (Kind × WidthExpr I) :=
  rawCode [r.term,r.lanes] ++ portCode r.original ++ portCode r.compact

/-- Tags and expressions emitted by the same circuit that creates a seed packet. -/
def markedCode : RecordCode I → List (Kind × WidthExpr I)
  | .zero n w p => rawCode [.const 0,n,w] ++ portCode p
  | .equal n w s t => rawCode [.const 1,n,w] ++ portCode s ++ portCode t
  | .box i b n d => [(.plain,.const 2),(.boxID,i),(.bitAddress,b),(.plain,n),(.plain,d)]
  | .profile n s w h rs => rawCode [.const 3,n] ++ portCode s ++ rawCode [w] ++
      rawCode (.const h.length :: h) ++ ((.plain,.const rs.length) :: rs.flatMap routeCode)

/-- The compiled seed packet's plain numeric operands are exactly the projection of
the frozen, tagged program. -/
theorem markedCode_words (r : RecordCode I) : (markedCode r).map Prod.snd = r.words := by
  cases r with
  | zero | equal | box => rfl
  | profile n s w h rs =>
    simp only [markedCode,RecordCode.words,rawCode,List.map_append,List.map_map,Function.comp_def,
      List.map_cons,List.map_nil,List.map_flatMap]
    congr 2
    simp

/-- Evaluating the annotated program produces exactly the tags of the real local record.
Thus a previously generated seed site can later be retained without reparsing a private box. -/
theorem markedCode_eval (r : RecordCode I) (x : I → ℕ) :
    (markedCode r).map (fun w => (w.1,w.2.eval x)) = marked (r.read x) := by
  cases r with
  | zero | equal | box => rfl
  | profile n s w h rs =>
    simp only [markedCode,RecordCode.read,marked,plain,rawCode,List.map_append,List.map_map,
      List.map_cons,List.map_nil,List.map_flatMap,List.flatMap_map,List.length_map,Function.comp_def,WidthExpr.eval]
    congr 2

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWordCircuit
section
/-! # Batched final relocation of frozen public site words

The two tag bits select the site's bit prefix, its merged box ordinal, or zero.
One checked binary addition writes the final ABI word. Stable named-site lookups
supply both prefixes even when many stored rows belong to the same moved site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Word ParseBatchSort VPVNP.VerifierNetwork PackedHistogram
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

/-- Fixed binary tag representation for a frozen site word. -/
def Kind.flag (k : Kind) (bit : Bool) : Bool :=
  match k, bit with
  | .bitAddress,false | .boxID,true => true
  | _,_ => false

/-- The three word inputs followed by the two relocation flags. -/
abbrev RelocInput (w : ℕ) := (Fin 3 × Fin w) ⊕ Bool

def pick {w : ℕ} (j : Fin w ⊕ Fin w) : Expr (RelocInput w) :=
  match j with
  | .inl i => .input (.inl (0,i))
  | .inr i => mux (.input (.inr false)) (.input (.inl (1,i)))
      (mux (.input (.inr true)) (.input (.inl (2,i))) (.const false))

/-- Local relocation circuit, without any inspection of the original one-copy tables. -/
noncomputable def relocFrame (w : ℕ) : Frame (RelocInput w) (Fin w) :=
  let flags := (Frame.initial (id : RelocInput w → _)).step pick
  let words := flags.select (fun i : Bool × Fin w => if i.1 then .inr i.2 else .inl i.2)
  (WidthExpr.frame w (.binary .add (.field false) (.field true))).subst words

theorem zero_value {w : ℕ} : value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa only [value,Bool.toNat_false,zero_mul,zero_add] using ih

/-- Execution returns the designated relocated word and respects leading zeroes. -/
theorem relocFrame_value (w : ℕ) (x : RelocInput w → Bool) (k : Kind) (tag : ∀ b, x (.inr b) = k.flag b)
    (fit : k.move (value (fun j => x (.inl (1,j)))) (value (fun j => x (.inl (2,j))))
      (value (fun j => x (.inl (0,j)))) < 2^w) :
    value ((relocFrame w).eval x) =
      k.move (value (fun j => x (.inl (1,j)))) (value (fun j => x (.inl (2,j))))
        (value (fun j => x (.inl (0,j)))) := by
  let initial := (Frame.initial (id : RelocInput w → _)).step pick
  let words := initial.select (fun i : Bool × Fin w => if i.1 then .inr i.2 else .inl i.2)
  let a (b : Bool) := value (fun j => words.eval x (b,j))
  let expr : WidthExpr Bool := .binary .add (.field false) (.field true)
  have hd : a true + a false = k.move (value (fun j => x (.inl (1,j)))) (value (fun j => x (.inl (2,j))))
        (value (fun j => x (.inl (0,j)))) := by
    cases k <;> simp [a,words,initial,pick,StatementCircuit.Expr.eval,mux_eval,tag,Kind.flag,Kind.move,zero_value]
  have hfits : expr.Fits w a := ⟨value_lt _,value_lt _,by change a false + a true < 2^w; rw [Nat.add_comm,hd]; exact fit⟩
  have hw : (relocFrame w).eval x = (expr.frame w).eval (words.eval x) :=
    funext fun i => Frame.subst_eval _ _ _ _
  rw [hw, expr.frame_value w _ hfits]
  exact (Nat.add_comm _ _).trans hd

/-- Relocating one word costs a quadratic number of elementary gates. -/
theorem relocFrame_size (w : ℕ) : (relocFrame w).size ≤ 400*(w+1)^2 := by
  let flags := (Frame.initial (id : RelocInput w → _)).step pick
  have hp (j : Fin w ⊕ Fin w) : (pick j).size ≤ 20 := by
    cases j <;> simp [pick,mux,StatementCircuit.Expr.size]
  have hs := Frame.step_size_le (Frame.initial (id : RelocInput w → _)) pick 20 hp
  have ha := (WidthExpr.binary .add (.field false) (.field true)).frame_size w
  simp only [Frame.initial_size,Fintype.card_sum,Fintype.card_fin,zero_add] at hs
  simp only [WidthExpr.nodes] at ha
  simp only [relocFrame,Frame.subst_size,Frame.select_size]
  nlinarith

/-- Read both true site prefixes, relocate each marked word and preserve its row position.
The two lookup circuits and the local arithmetic have explicit finite gate counts. -/
theorem exists_relocatedWords {S Q σ : Type*} [Fintype S] [Fintype Q] [Fintype σ] {k w : ℕ}
    (index : S ↪ Fin (2^k)) (owner : Q → Fin k → σ) (payload : Q → Fin w → σ) (tag : Q → Bool → σ)
    (siteOffset boxOffset : S → Fin w → σ) :
    let lookup := fun (offset : S → Fin w → σ) =>
      PackedLookup.lookup (layout S Q) index (fun s i => .input (offset s i)) (fun q j => .input (owner q j))
    ∃ f : Frame σ (Q × Fin w),
      f.size ≤ (lookup siteOffset).size + (lookup boxOffset).size + 1 + Fintype.card Q*(400*(w+1)^2) ∧
      ∀ (x : σ → Bool) (q : Q) (s : S) (kind : Kind),
        value (x ∘ owner q) = (index s).val → (∀ b, x (tag q b) = kind.flag b) →
        let moved := kind.move (value (x ∘ siteOffset s)) (value (x ∘ boxOffset s)) (value (x ∘ payload q))
        moved < 2^w → value (fun j => f.eval x (q,j)) = moved := by
  intro lookup
  let both := Crossing.parallelFrame (lookup siteOffset) (lookup boxOffset)
  let pins (q : Q) : RelocInput w → σ ⊕ ((Q × Fin w) ⊕ (Q × Fin w))
    | .inl (f,i) => ![Sum.inl (payload q i),Sum.inr (.inl (q,i)),Sum.inr (.inr (q,i))] f
    | .inr b => .inl (tag q b)
  let one (q : Q) := (relocFrame w).subst (Frame.initial (pins q))
  obtain ⟨joint,hj,he⟩ := Crossing.exists_parallelFrames one
  let result := (joint.select fun i : Q × Fin w => ⟨i.1,i.2⟩).subst both.withInput
  refine ⟨result,?_,?_⟩
  · have hl (q : Q) : (one q).size ≤ 400*(w+1)^2 := by simpa [one] using relocFrame_size w
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun q _ => hl q)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at hsum
    simp only [result,Frame.subst_size,Frame.select_size,Frame.withInput_size,both,Crossing.parallelFrame_size]
    omega
  · intro x q s kind howner htag moved hfit
    let z := (Frame.initial (pins q)).eval (both.withInput.eval x)
    have hv (offset : S → Fin w → σ) : value (fun j => (lookup offset).eval x (q,j)) = value (x ∘ offset s) :=
      PackedLookup.lookup_value _ _ _ _ _ _ _ howner
    have hs : value (fun j => z (.inl (1,j))) = value (x ∘ siteOffset s) := by
      simpa [z,pins,both] using hv siteOffset
    have hb : value (fun j => z (.inl (2,j))) = value (x ∘ boxOffset s) := by
      simpa [z,pins,both] using hv boxOffset
    have hp : value (fun j => z (.inl (0,j))) = value (x ∘ payload q) := by simp [z,pins,Function.comp_def]
    have ht (b : Bool) : z (.inr b) = kind.flag b := by simpa [z,pins] using htag b
    have hfit' : kind.move (value (fun j => z (.inl (1,j)))) (value (fun j => z (.inl (2,j))))
      (value (fun j => z (.inl (0,j)))) < 2^w := by rwa [hs,hb,hp]
    have out : (fun j => result.eval x (q,j)) = (relocFrame w).eval z := by
      funext j
      simp [result,he,one,z]
    rw [out,relocFrame_value w z kind ht hfit',hs,hb,hp]

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedPlacement
section
/-! # Guard and observation semantics of final site relocation

The final directory points each reachable box reference into the common
one-copy list and adds the site's physical bit offset to each record. A
table whose factor wires are relative to its box keeps the same observation
at the new address. Both the guard and every accepted observation are
transported on arbitrary physical banks, before taking the private sum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical

/-- Records for one site in the cell packet, with its original box table represented by a subinterval. -/
def Site.placedDirectory (s : Site) (merged : List (List Factor)) (off base : ℕ) : Directory :=
  ⟨merged,s.placedRows off base,[]⟩

/-- The observations accepted by the site's physical records before the cell combines count reports. -/
noncomputable def Site.placedObserve (s : Site) (merged : List (List Factor)) (off base : ℕ) (bank : ℕ → Bool) :
    Option (List (Bool × Option ℕ)) :=
  let d := s.placedDirectory merged off base
  if ∀ r ∈ d.records, r.Valid d.boxes bank then d.observations bank else none

private def shifted (s : Site) (off : ℕ) : Directory := ⟨s.boxes,s.rows.map (Record.shift · off),[]⟩

private theorem placed_eq (s : Site) (merged : List (List Factor)) (off base : ℕ) :
    s.placedDirectory merged off base = (shifted s off).rebaseBoxes merged base := by
  simp [Site.placedDirectory,Site.placedRows,shifted,Directory.rebaseBoxes,List.map_map,Function.comp_def]

private theorem shifted_refs (s : Site) (off : ℕ) (fit : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length) :
    ∀ r ∈ (shifted s off).records, r.BoxRefFits (shifted s off).boxes.length := by
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  have ok := fit t ht
  cases t <;> exact ok

/-- Physical guards are exactly the old record checks on the subbank at the given offset. -/
theorem Site.placed_valid (s : Site) (merged : List (List Factor)) (off base : ℕ)
    (fit : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length) (span : base+s.boxes.length ≤ merged.length) (bank : ℕ → Bool) :
    (∀ r ∈ s.placedRows off base, r.Valid merged bank) ↔ ∀ r ∈ s.rows, r.Valid s.boxes (fun j => bank (off+j)) := by
  have hr := Directory.records_valid_rebaseBoxes (shifted s off) merged base bank (shifted_refs s off fit) span
  rw [←placed_eq] at hr
  exact hr.trans (by simp only [shifted,List.forall_mem_map,Record.valid_shift])

private def atOffset (off : ℕ) (o : Occurrence) : Occurrence := {o with offset := off+o.offset}

private theorem shifted_occurrences (s : Site) (off : ℕ) :
    (shifted s off).occurrences = s.directory.occurrences.map (atOffset off) := by
  simp only [shifted,Site.directory,Directory.occurrences,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro r _
  cases r with
  | box id base copies stride =>
    simp only [Record.shift,List.map_flatMap,List.map_map,Function.comp_def,atOffset,Nat.add_assoc]
  | _ => rfl

private theorem placed_occurrences (s : Site) (merged : List (List Factor)) (off base : ℕ)
    (fit : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length)
    (get : ∀ i < s.boxes.length, merged.getD (base+i) [] = s.boxes.getD i []) :
    (s.placedDirectory merged off base).occurrences = s.directory.occurrences.map (atOffset off) := by
  rw [placed_eq,←Directory.blocks_visits,Directory.blocks_rebaseBoxes_of_getD _ _ _ (shifted_refs s off fit) get,
    Directory.blocks_visits,shifted_occurrences]

/-- Every reachable immutable factor is evaluated on its original relative wire list.
Unreferenced boxes need no shift condition. -/
theorem Site.placed_observations (s : Site) (merged : List (List Factor)) (off base : ℕ)
    (fit : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length)
    (get : ∀ i < s.boxes.length, merged.getD (base+i) [] = s.boxes.getD i [])
    (fixed : ∀ o ∈ s.directory.occurrences, o.factor.shift off = o.factor) (bank : ℕ → Bool) :
    (s.placedDirectory merged off base).observations bank = s.directory.observations (fun j => bank (off+j)) := by
  unfold Directory.observations
  rw [placed_occurrences s merged off base fit get,List.mapM_map]
  have go (xs : List Occurrence) (h : ∀ o ∈ xs, o.factor.shift off = o.factor) :
      xs.mapM (fun o => o.factor.observe bank (off+o.offset) o.copy) =
      xs.mapM (fun o => o.factor.observe (fun j => bank (off+j)) o.offset o.copy) := by
    induction xs with
    | nil => rfl
    | cons o xs ih =>
      have hr := o.factor.observe_shift off o.offset o.copy bank
      rw [h o List.mem_cons_self] at hr
      simp only [List.mapM_cons,hr,ih (fun x hx => h x (List.mem_cons_of_mem o hx))]
      rfl
  exact go _ fixed

/-- Final relocation preserves rejection, signs, gadget IDs, and their order for every bank. -/
theorem Site.placed_observe (s : Site) (merged : List (List Factor)) (off base : ℕ)
    (fit : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length) (span : base+s.boxes.length ≤ merged.length)
    (get : ∀ i < s.boxes.length, merged.getD (base+i) [] = s.boxes.getD i [])
    (fixed : ∀ o ∈ s.directory.occurrences, o.factor.shift off = o.factor) (bank : ℕ → Bool) :
    s.placedObserve merged off base bank = s.observe (fun j => bank (off+j)) := by
  unfold Site.placedObserve Site.observe
  have guards := s.placed_valid merged off base fit span bank
  change (∀ r ∈ (s.placedDirectory merged off base).records, r.Valid (s.placedDirectory merged off base).boxes bank) ↔ _ at guards
  simp only [guards,s.placed_observations merged off base fit get fixed bank]

/-- If the site's finite physical extent contains its own work and input words, summing
the placed observations over its private work gives its intrinsic table value. -/
theorem Site.placed_value {R : Type*} [AddCommMonoid R] (s : Site) (locality : s.Local)
    (merged : List (List Factor)) (off base : ℕ) (fit : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length)
    (span : base+s.boxes.length ≤ merged.length) (get : ∀ i < s.boxes.length, merged.getD (base+i) [] = s.boxes.getD i [])
    (fixed : ∀ o ∈ s.directory.occurrences, o.factor.shift off = o.factor) (weight : List (Bool × Option ℕ) → R)
    (input : Fin s.incoming → Bool) (bank : (Fin s.work → Bool) → ℕ → Bool)
    (extent : ∀ work j, j < s.size → bank work (off+j) = bits work input j) :
    (∑ work, (s.placedObserve merged off base (bank work)).elim 0 weight) = s.value weight input := by
  unfold Site.value
  apply Finset.sum_congr rfl
  intro work _
  rw [s.placed_observe merged off base fit span get fixed]
  exact congrArg (Option.elim · 0 weight) (locality _ _ (extent work))

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnFieldRuns
section
/-! # Consecutive zero and equality intervals for exterior port sewing

A partial map of old lanes to new source lanes determines a zero clamp or
an equality at every old bit. A maximal consecutive interval with constant
translation uses a single sparse record, including a contiguous interval
of unoccupied lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open scoped Classical

/-- One interval of the old incidence word, either copied with unit stride
from a new public interval or pinned to zero throughout. -/
structure Interval where
  /-- First occupied lane in the predecessor word. -/
  oldStart : ℕ
  /-- Number of consecutive old lanes represented by this descriptor. -/
  width : ℕ
  /-- First new source lane, or a zero clamp for this entire interval. -/
  source : Option ℕ

/-- The interval descriptions really cover the complete partial input map. -/
structure Covers {old next : ℕ} (runs : List Interval) (read : Fin old → Option (Fin next)) : Prop where
  oldFit : ∀ p ∈ runs, p.oldStart+p.width ≤ old
  newFit : ∀ p ∈ runs, ∀ j, p.source = some j → j+p.width ≤ next
  agrees : ∀ p ∈ runs, ∀ i < p.width, ∀ k : Fin old, k.val = p.oldStart+i →
    (read k).map Fin.val = p.source.map (·+i)
  covers : ∀ k : Fin old, ∃ p ∈ runs, ∃ i < p.width, k.val = p.oldStart+i

def start {α : Type*} [DecidableEq α] (label : ℕ → α) : ℕ → ℕ
  | 0 => 0
  | j+1 => if label (j+1) = label j then start label j else j+1

theorem start_le {α : Type*} [DecidableEq α] (label : ℕ → α) (k : ℕ) : start label k ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih => unfold start; split <;> omega

theorem start_mono {α : Type*} [DecidableEq α] (label : ℕ → α) : Monotone (start label) := by
  apply monotone_nat_of_le_succ
  intro k
  have h := start_le label k
  rw [start]
  split <;> omega

private theorem start_idem {α : Type*} [DecidableEq α] (label : ℕ → α) (k : ℕ) :
    start label (start label k) = start label k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases h : label (k+1) = label k
    · simpa only [start,h,ite_true] using ih
    · simp only [start,h,ite_false]

private theorem label_start {α : Type*} [DecidableEq α] (label : ℕ → α) (k : ℕ) :
    label k = label (start label k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases h : label (k+1) = label k
    · simpa only [start,h,ite_true] using ih
    · simp only [start,h,ite_false]

def slope {old next : ℕ} (read : Fin old → Option (Fin next)) (k : ℕ) : Option ℤ :=
  if h : k < old then (read ⟨k,h⟩).map (fun j => (j.val : ℤ)-k) else none

def runStart {old next : ℕ} (read : Fin old → Option (Fin next)) (k : Fin old) : Fin old :=
  ⟨start (slope read) k.val,(start_le _ k.val).trans_lt k.isLt⟩

def interval {old next : ℕ} (read : Fin old → Option (Fin next)) (k : Fin old) : Interval :=
  ⟨(runStart read k).val,k.val+1-(runStart read k).val,(read (runStart read k)).map Fin.val⟩

/-- Exactly the final lane of each maximal consecutive constant translation
contributes a row, in increasing order of that lane. Zero-clamped runs have a single absent translation. -/
noncomputable def intervals {old next : ℕ} (read : Fin old → Option (Fin next)) : List Interval :=
  ((Finset.univ.filter (fun k : Fin old => ∀ j : Fin old, runStart read j = runStart read k → j ≤ k)).sort).map
    (interval read)

private theorem interval_agrees {old next : ℕ} (read : Fin old → Option (Fin next)) (last : Fin old)
    (i : ℕ) (hi : i < (interval read last).width) (k : Fin old) (hk : k.val = (interval read last).oldStart+i) :
    (read k).map Fin.val = (interval read last).source.map (·+i) := by
  let l := runStart read last
  have hl : l.val ≤ last.val := start_le _ _
  change i < last.val+1-l.val at hi
  change k.val = l.val+i at hk
  have hkey : start (slope read) k.val = l.val := by
    apply le_antisymm
    · exact start_mono (slope read) (by omega : k.val ≤ last.val)
    · calc
        l.val = start (slope read) l.val := (start_idem (slope read) last.val).symm
        _ ≤ start (slope read) k.val := start_mono (slope read) (by omega : l.val ≤ k.val)
  have lab := label_start (slope read) k.val
  rw [hkey] at lab
  simp only [slope,k.isLt,l.isLt,dite_true,Fin.eta] at lab
  change (read k).map Fin.val = ((read l).map Fin.val).map (·+i)
  cases ha : read k <;> cases hb : read l <;> simp_all [Option.map_some,Option.map_none]
  omega

/-- The maximal intervals are a complete in-bounds cover of the actual
partial lane map, for all widths including zero. -/
theorem intervals_cover {old next : ℕ} (read : Fin old → Option (Fin next)) : Covers (intervals read) read := by
  have getLast (p : Interval) (hp : p ∈ intervals read) : ∃ j : Fin old, interval read j = p := by
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hp
    exact ⟨j,hj⟩
  constructor
  · intro p hp
    obtain ⟨j,rfl⟩ := getLast p hp
    have h := start_le (slope read) j.val
    have hb := j.isLt
    simp only [interval,runStart]
    omega
  · intro p hp z hz
    obtain ⟨j,rfl⟩ := getLast p hp
    let l := runStart read j
    have hl : l.val ≤ j.val := start_le _ _
    have q := interval_agrees read j (j.val-l.val) (by change j.val-l.val < j.val+1-l.val; omega)
      j (by change j.val=l.val+(j.val-l.val); omega)
    rw [hz] at q
    cases hj : read j with
    | none => simp [hj] at q
    | some a =>
      simp [hj] at q
      have ha := a.isLt
      change z+(j.val+1-l.val) ≤ next
      omega
  · intro p hp
    obtain ⟨j,rfl⟩ := getLast p hp
    exact interval_agrees read j
  · intro k
    let members := Finset.univ.filter (fun j : Fin old => runStart read j = runStart read k)
    have hk : k ∈ members := by simp [members]
    let last := members.max' ⟨k,hk⟩
    have same : runStart read last = runStart read k := (Finset.mem_filter.mp (members.max'_mem ⟨k,hk⟩)).2
    have lastMem : interval read last ∈ intervals read := by
      apply List.mem_map.mpr
      refine ⟨last,(Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩),rfl⟩
      intro j hj
      exact members.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.trans same⟩)
    have hk' : k.val ≤ last.val := members.le_max' k hk
    have hl : (runStart read last).val ≤ k.val := same ▸ start_le (slope read) k.val
    refine ⟨interval read last,lastMem,k.val-(runStart read last).val,?_,?_⟩
    · change k.val-(runStart read last).val < last.val+1-(runStart read last).val
      omega
    · exact (Nat.add_sub_of_le hl).symm

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0349x1
section


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnFieldStaging
section
/-! # Staging a terminal program's original input across exterior sewing

The predecessor's incidence word becomes part of its private bank. Maximal
live runs are tied to their actual source intervals and maximal vacant
runs are zero-pinned. These records force a unique filling at every
public input and retain every successful original observation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open CellSparse Inherited
open scoped BigOperators Classical


/-- Absolute sparse equality or zero descriptor for this interval of the old input. -/
def Interval.record (s : Site) (p : Interval) : Record :=
  match p.source with
  | none => .zero 1 p.width ⟨s.work+p.oldStart,0,1⟩
  | some j => .equal 1 p.width ⟨s.work+p.oldStart,0,1⟩ ⟨s.size+j,0,1⟩

/-- The prior program is retained and its prior input is now uniquely
staged by the physical sewn interval rows. -/
def stage (s : Site) (n : ℕ) (runs : List Interval) : Site :=
  ⟨s.size,n,s.boxes,(runs.map (Interval.record s)) :: s.layers⟩

/-- The actual records appear in old-to-new order and each interval has one descriptor. -/
theorem stage_rows (s : Site) (n : ℕ) (runs : List Interval) :
    (stage s n runs).rows = s.rows ++ runs.map (Interval.record s) := by
  simp [stage,Site.rows,List.flatten_append]

/-- Adding the staging descriptors preserves the complete ordered factor visit list. -/
theorem stage_occurrences (s : Site) (n : ℕ) (runs : List Interval) :
    (stage s n runs).directory.occurrences = s.directory.occurrences := by
  let visit (r : Record) := match r with
    | .box id base copies stride => (List.range copies).flatMap fun i =>
      (s.boxes.getD id []).map (fun f => (⟨f,base+i*stride,i⟩ : Occurrence))
    | _ => []
  have noVisits (p : Interval) : visit (Interval.record s p) = [] := by
    cases h : p.source <;> simp [visit,Interval.record,h]
  have empty : (runs.flatMap (fun _ => ([] : List Occurrence))) = [] := by induction runs <;> simp_all
  change (stage s n runs).rows.flatMap visit = s.rows.flatMap visit
  simp only [stage_rows,List.flatMap_append,List.flatMap_map,noVisits,empty,List.append_nil]

private theorem stage_observe (s : Site) (n : ℕ) (runs : List Interval) (bank : ℕ → Bool) :
    (stage s n runs).observe bank = if ∀ p ∈ runs, (p.record s).Valid s.boxes bank then s.observe bank else none := by
  have obs : (stage s n runs).directory.observations bank = s.directory.observations bank := by
    unfold Directory.observations
    rw [stage_occurrences]
  simp only [Site.observe,stage_rows,List.forall_mem_append,List.forall_mem_map,obs]
  change (if (∀ r ∈ s.rows, r.Valid s.boxes bank) ∧ (∀ p ∈ runs, (p.record s).Valid s.boxes bank) then
    s.directory.observations bank else none) = _
  split_ifs <;> simp_all

private theorem interval_valid (s : Site) (p : Interval) (bank : ℕ → Bool) :
    (p.record s).Valid s.boxes bank ↔ ∀ i < p.width, bank (s.work+(p.oldStart+i)) =
      (p.source.map (·+i)).elim false (fun j => bank (s.size+j)) := by
  cases h : p.source <;>
    simp only [Interval.record,h,Record.Valid,zeroValid,equalValid,Port.atBit,Nat.mul_zero,Nat.add_zero,
      Nat.mul_one,Nat.add_assoc,Option.map_none,Option.map_some,Option.elim_none,Option.elim_some]
  all_goals exact ⟨fun hh => hh 0 (by decide),fun hh _ _ => hh⟩

private theorem stages_iff (s : Site) {n : ℕ} (runs : List Interval) (read : Fin s.incoming → Option (Fin n))
    (cover : Covers runs read) (bank : ℕ → Bool) :
    (∀ p ∈ runs, (p.record s).Valid s.boxes bank) ↔ ∀ k : Fin s.incoming,
      bank (s.work+k.val) = (read k).elim false (fun j => bank (s.size+j.val)) := by
  have entry (k : Fin s.incoming) : ((read k).map Fin.val).elim false (fun j => bank (s.size+j)) =
      (read k).elim false (fun j => bank (s.size+j.val)) := by cases read k <;> rfl
  constructor
  · intro h k
    obtain ⟨p,hp,i,hi,hk⟩ := cover.covers k
    rw [← entry k,cover.agrees p hp i hi k hk,hk]
    exact (interval_valid s p bank).mp (h p hp) i hi
  · intro h p hp
    apply (interval_valid s p bank).mpr
    intro i hi
    let k : Fin s.incoming := ⟨p.oldStart+i,(Nat.add_lt_add_left hi _).trans_le (cover.oldFit p hp)⟩
    have eqn := (h k).trans (entry k).symm
    rw [cover.agrees p hp i hi k rfl] at eqn
    exact eqn

/-- For every raw bit assignment the new stage is local, including its
zero clamps, shared destination lanes and all older observations. -/
theorem stage_local (s : Site) (loc : s.Local) {n : ℕ} (runs : List Interval)
    (read : Fin s.incoming → Option (Fin n)) (cover : Covers runs read) : (stage s n runs).Local := by
  intro a b h
  have old := loc a b (fun j hj => h j (hj.trans_le (Nat.le_add_right _ _)))
  have test : (∀ p ∈ runs, (p.record s).Valid s.boxes a) ↔ ∀ p ∈ runs, (p.record s).Valid s.boxes b := by
    rw [stages_iff s runs read cover,stages_iff s runs read cover]
    apply forall_congr'
    intro k
    have l := h (s.work+k.val) ((Nat.add_lt_add_left k.isLt _).trans_le (Nat.le_add_right _ _))
    rw [l]
    cases hk : read k with
    | none => rfl
    | some j =>
      simp only [Option.elim_some]
      rw [h (s.size+j.val) (Nat.add_lt_add_left j.isLt _)]
  simp only [stage_observe,propext test,old]

/-- Exactly one predecessor incidence assignment retains the original observation. -/
theorem stage_observe_bits (s : Site) (loc : s.Local) {n : ℕ} (runs : List Interval)
    (read : Fin s.incoming → Option (Fin n)) (cover : Covers runs read)
    (g : Fin s.work → Bool) (old : Fin s.incoming → Bool) (new : Fin n → Bool) :
    (stage s n runs).observe (bits (Fin.append g old) new) =
      if old = fun k => (read k).elim false new then s.observe (bits g old) else none := by
  let b := bits (Fin.append g old) new
  have l (k : Fin s.incoming) : b (s.work+k.val) = old k :=
    (bits_left (Fin.append g old) new (k.natAdd s.work)).trans (Fin.append_right g old k)
  have r (j : Fin n) : b (s.size+j.val) = new j := bits_right (Fin.append g old) new j
  have test : (∀ p ∈ runs, (p.record s).Valid s.boxes b) ↔ old = fun k => (read k).elim false new := by
    rw [stages_iff s runs read cover,funext_iff]
    apply forall_congr'
    intro k
    rw [l]
    cases read k <;> simp [r]
  have same : s.observe b = s.observe (bits g old) := loc _ _ fun i hi => by
    change i < s.work+s.incoming at hi
    rw [show b i = Fin.append g old ⟨i,hi⟩ from bits_left _ _ ⟨i,hi⟩,bits,dite_eq_left hi]
  rw [stage_observe]
  change (if ∀ p ∈ runs, (p.record s).Valid s.boxes b then s.observe b else none) = _
  by_cases h : old = fun k => (read k).elim false new
  · rw [ite_eq_left (test.mpr h),ite_eq_left h,same]
  · rw [ite_eq_right (fun hv => h (test.mp hv)),ite_eq_right h]

/-- Summing the new private tapes gives the old site's exact field value at
the selected sources, with zero for every missing old input lane. -/
theorem stage_value {K : Type*} [AddCommMonoid K] (s : Site) (loc : s.Local) {n : ℕ} (runs : List Interval)
    (read : Fin s.incoming → Option (Fin n)) (cover : Covers runs read)
    (weight : List (Bool × Option ℕ) → K) (new : Fin n → Bool) :
    (stage s n runs).value weight new = s.value weight (fun k => (read k).elim false new) := by
  let term (w : Fin (s.work+s.incoming) → Bool) :=
    ((stage s n runs).observe (bits w new)).elim 0 weight
  change (∑ w, term w) = _
  rw [← (Fin.appendEquiv (α := Bool) s.work s.incoming).sum_comp term,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  change (∑ old, ((stage s n runs).observe (bits (Fin.append g old) new)).elim 0 weight) = _
  simp_rw [stage_observe_bits s loc runs read cover]
  rw [Finset.sum_eq_single (fun k => (read k).elim false new)]
  · simp
  · intro old _ h
    simp [h]
  · simp

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnFieldRunCount
section
/-! # Maximal exterior staging intervals fit any genuine interval cover

Each physical row translates one old interval with a fixed displacement
or pins the entire interval to zero. It can therefore contain the final
lane of at most one maximal run of the actual partial source map.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open scoped Classical


private theorem cover_label {old next : ℕ} {read : Fin old → Option (Fin next)} {runs : List Interval}
    (cover : Covers runs read) (p : Interval) (hp : p ∈ runs) (k : Fin old)
    (h₁ : p.oldStart ≤ k.val) (h₂ : k.val < p.oldStart+p.width) :
    slope read k.val = p.source.map (fun j => (j : ℤ)-p.oldStart) := by
  have h := cover.agrees p hp (k.val-p.oldStart) (by omega) k (Nat.add_sub_of_le h₁).symm
  change (if h : k.val < old then (read ⟨k.val,h⟩).map (fun j => (j.val : ℤ)-k.val) else none) = _
  rw [dite_eq_left k.isLt]
  cases a : read k <;> cases b : p.source <;> simp_all
  omega

theorem start_eq_of_constant {α : Type*} [DecidableEq α] (label : ℕ → α) (i j : ℕ) (hij : i ≤ j)
    (same : ∀ k, i ≤ k → k ≤ j → label k = label i) : start label j = start label i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have h : label (j+1) = label j := (same _ (by omega) le_rfl).trans (same _ hij (by omega)).symm
    rw [start,ite_eq_left h]
    exact ih fun k hl hr => same k hl (by omega)

/-- The canonical zero/equality rows never exceed the size of any physical
interval description covering the same partial source map. -/
theorem intervals_length_le {old next : ℕ} (read : Fin old → Option (Fin next)) (runs : List Interval)
    (cover : Covers runs read) : (intervals read).length ≤ runs.length := by
  let ends := Finset.univ.filter (fun k : Fin old => ∀ j : Fin old, runStart read j = runStart read k → j ≤ k)
  have existsRow (k : Fin old) : ∃ a : Fin runs.length,
      (runs.get a).oldStart ≤ k.val ∧ k.val < (runs.get a).oldStart+(runs.get a).width := by
    obtain ⟨p,hp,i,hi,hk⟩ := cover.covers k
    obtain ⟨a,ha⟩ := List.mem_iff_get.mp hp
    exact ⟨a,ha ▸ by omega⟩
  let assign (k : ↥ends) := (existsRow k.val).choose
  have bound (k : ↥ends) := (existsRow k.val).choose_spec
  have inj : Function.Injective assign := by
    intro a b h
    have ha := bound a
    have hb := bound b
    change (runs.get (assign a)).oldStart ≤ a.val.val ∧ a.val.val < (runs.get (assign a)).oldStart+(runs.get (assign a)).width at ha
    change (runs.get (assign b)).oldStart ≤ b.val.val ∧ b.val.val < (runs.get (assign b)).oldStart+(runs.get (assign b)).width at hb
    rw [h] at ha
    let row := runs.get (assign b)
    have mem : row ∈ runs := List.get_mem ..
    have same {i j : Fin old} (ij : i ≤ j) (ilo : row.oldStart ≤ i.val) (jhi : j.val < row.oldStart+row.width) :
        runStart read j = runStart read i := by
      apply Fin.ext
      apply start_eq_of_constant _ _ _ ij
      intro k hl hr
      let t : Fin old := ⟨k,hr.trans_lt j.isLt⟩
      exact (cover_label cover row mem t (by dsimp [t]; omega) (by dsimp [t]; omega)).trans
        (cover_label cover row mem i ilo (by omega)).symm
    have equal : runStart read a.val = runStart read b.val := by
      rcases le_total a.val b.val with h₁ | h₂
      · exact (same h₁ ha.1 hb.2).symm
      · exact same h₂ hb.1 ha.2
    have aMax := (Finset.mem_filter.mp a.property).2
    have bMax := (Finset.mem_filter.mp b.property).2
    exact Subtype.ext (le_antisymm (bMax a.val equal) (aMax b.val equal.symm))
  change (ends.sort.map (interval read)).length ≤ runs.length
  rw [List.length_map,Finset.length_sort,← Fintype.card_coe]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective assign inj

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentSource
section
/-! # Public interval fragments in the exterior sewing frame

The four words store the site, old start, positive width, and optional source
start. Two flags mark a live fragment and an occupied new source. Ordered
fragments are coalesced whenever the two partial translations continue.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open ParseBatchSort

/-- The enable and source-presence flags, followed by the four physical words. -/
abbrev Column (w : ℕ) := Bool ⊕ (Fin 4 × Fin w)

/-- The sparse physical rectangle with one slot for each possible fragment. -/
abbrev Pin (n w : ℕ) := Fin n × Column w

/-- A genuine fragment carries its site owner and its partial interval map. -/
structure Parsed where
  /-- Public ordinal of the site owning the predecessor interval. -/
  site : ℕ
  /-- Predecessor range and its partial translation into the new incidence word. -/
  run : Interval

/-- The scalar represented by one physical field. -/
def word {w : ℕ} (x : Column w → Bool) (k : Fin 4) : ℕ := value (fun j => x (.inr (k,j)))

/-- Decode one slot, interpreting its source word only on a sourced row. -/
def parseRow {w : ℕ} (x : Column w → Bool) : Parsed :=
  ⟨word x 0,⟨word x 1,word x 2,if x (.inl true) then some (word x 3) else none⟩⟩

/-- Enable bit of one slot of the fixed physical rectangle. -/
def active {n w : ℕ} (x : Pin n w → Bool) (i : Fin n) := x (i,.inl false)

/-- The site, old interval and optional new source stored at one physical slot. -/
def parse {n w : ℕ} (x : Pin n w → Bool) (i : Fin n) := parseRow (fun j => x (i,j))

/-- The true input list in physical order. -/
def list {n w : ℕ} (x : Pin n w → Bool) : List Parsed :=
  (List.finRange n).filterMap fun i => if active x i then some (parse x i) else none

/-- Consecutive fragments of the same site continue either a clamp or a translation. -/
def Parsed.compatible (a b : Parsed) : Prop :=
  a.site = b.site ∧ a.run.oldStart+a.run.width = b.run.oldStart ∧ a.run.source.map (·+a.run.width) = b.run.source

instance (a b : Parsed) : Decidable (a.compatible b) := by unfold Parsed.compatible; infer_instance

/-- Merge two continuing partial translations into the left-hand descriptor. -/
def Parsed.join (a b : Parsed) : Parsed := ⟨a.site,⟨a.run.oldStart,a.run.width+b.run.width,a.run.source⟩⟩

/-- Prepend a physical fragment to an already coalesced chronological list. -/
def prepend (a : Parsed) : List Parsed → List Parsed
  | [] => [a]
  | b::bs => if a.compatible b then a.join b::bs else a::b::bs

/-- The chronological list of maximal partial translations. -/
def coalesce (xs : List Parsed) : List Parsed := xs.foldr prepend []

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0337
section


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedPacketRowInverse
section
/-! # Inverting every returning native packet row into physical bit assignments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.PacketRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned VPVNP.BurstRAM DiagonalResidueRAM Tally

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s)

private theorem program_native (ms : List Mode) : (program ms).nativeOnly = true := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    exact Bool.and_eq_true_iff.mpr ⟨by cases m <;> decide,ih⟩

/-- The complete packet scan and its dispatch table contain only native instructions. -/
theorem loop_nativeOnly (n b h K s : ℕ) :
    (rowLoop (packetCandidate n) (ownedPacket n b h K s)).nativeOnly = true := by
  have prepare := (packetCandidate n).nativeOnly_of_unsigned (packetCandidate_frame n).1
  have first : (ownedPrefix n K h).nativeOnly = true := by
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨by decide,program_native _⟩,decodeOwner.nativeOnly_of_unsigned (by decide)⟩
  have tail : (scatterPacket n b h K s).nativeOnly = true := dispatch_nativeOnly _ (fun _ _ _ => program_native _)
  simp only [rowLoop,ownedPacket,Code.nativeOnly,prepare,first,tail,Bool.and_self]

/-- All fetched PCs in the complete native packet row carry the native opcode tag. -/
theorem native_tags (n b h K s : ℕ) :
    ∀ pc, (rowLoop (packetCandidate n) (ownedPacket n b h K s)).program.tag pc = .native :=
  Code.program_tag_native _ (loop_nativeOnly n b h K s)

/-- Every actual native return of this entire row recovers physical private assignments, with
the complete trace, sign, cost and final memory of that realization. All original crossing and
non-owned data agree. Two returns on the same chronological word agree in their full state. -/
theorem recover (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r₀ : Bank w) (m₀ : Memory w) (entry : D.Entry r₀ m₀)
    (prepared : D.PreparedRow src m₀) (positive : 0 < D.stride) (width : selectorWidth n K h ≤ D.stride)
    (allocation : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ 2^w)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    {es t mt} (run : Runs pub mac (rowLoop (packetCandidate n) (ownedPacket n b h K s)) r₀ m₀ es t mt) :
    ∃ x z, D.KeepsExterior x z ∧
      (∀ p, (D.body p).map Position.routed = ((D.withWords x z).body p).map Position.routed) ∧
      TraceOK es (rowChoices packetTrialValid (D.withWords x z).choices) es.length ∧
      traceCost es ≤ (∑ t : Fin (packetTrials n d blocks), (6*n+22 + if packetTrialValid t then ownedPacketCost n b h K s else 1))+1 ∧
      (D.withWords x z).At r₀ m₀ (packetTrials n d blocks) t mt := by
  let bs := es.flatMap TeamRAM.Event.choices
  obtain ⟨x,z,outside,routed,tape⟩ := D.realize_tape (ChoiceTape.extend bs)
  let E := D.withWords x z
  have start : E.Entry r₀ m₀ := ⟨entry.scan,entry.group,entry.axis,entry.dim,entry.width,entry.count,
    entry.selector,entry.crossing⟩
  obtain ⟨fs,y,my,canon,tr,cost,state⟩ := E.scatterRow_run pub mac src r₀ m₀ start
    (D.prepared_withWords m₀ prepared x z routed) positive width allocation fit
  obtain ⟨a,a',compat⟩ := ChoiceTape.compatible bs (ChoiceTape.offset D.privateWidth (packetTrials n d blocks))
  have agree := (congrArg (· ++ a) (tr.2.1.trans tape)).trans compat
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns (native_tags n b h K s) canon run agree
  exact ⟨x,z,outside,routed,tr,cost,state⟩

/-- Equal chronological private choices on two actual returns yield the same whole row path. -/
theorem unique {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r m es t mt fs y my}
    (first : Runs pub mac (rowLoop (packetCandidate n) (ownedPacket n b h K s)) r m es t mt)
    (second : Runs pub mac (rowLoop (packetCandidate n) (ownedPacket n b h K s)) r m fs y my)
    (eqn : es.flatMap TeamRAM.Event.choices = fs.flatMap TeamRAM.Event.choices) :
    es = fs ∧ t = y ∧ mt = my :=
  unique_returns (native_tags n b h K s) first second (tail := []) (tail' := []) (by simpa using eqn)

end Cube.Scatter.PacketRowData

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowDiagonal
section
/-! # Verifying the subtotal of a diagonal symbol row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Physical.Owned VPVNP.BurstRAM CubeLengths

/-- The diagonal singleton orientation computes the full physical subtotal. Comparing it
against the preserved claim returns precisely when every coordinate agrees. Every return
restores the vertex cursor and preserves all memory outside the computed row. -/
theorem diagonalTail_run {w n d blocks K h : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (a : Fin d)
    (B s base claim saved : ℕ) (select : Packet n d blocks → Selector n K h)
    (declared : Fin (n+1) → ℕ) (cfg : SingleTally.Config i a a base (blocks*(h*B)) (.ofWords r m))
    (ctr : singlePairTrials n d < 2^w) (labelFit : d^(n+1) ≤ 2^w) (dim : n+1 < 2^w)
    (baseFit : base+(n+1) ≤ 2^w)
    (fit : ∀ j : Fin (n+1), subtotals itemRow (crossCount B s select) i (Sym2.mk a a) j < 2^w)
    (clear : ∀ j : Fin (n+1), readings m (base+j.val) = 0)
    (h59 : readings r 59 = claim) (h61 : readings r 61 = saved)
    (claimWords : ∀ j : Fin (n+1), readings m (claim+j.val) = declared j)
    (outside : ∀ j : Fin (n+1), claim+j.val < base ∨ base+(n+1) ≤ claim+j.val)
    (claimFit : claim+(n+1) ≤ 2^w) :
    TestRun pub mac (.seq (SingleTally.oriented n) (.seq finish compare)) r m
      ((4+SingleTally.rowCost i a a (blocks*(h*B)))+(5+((n+1)*(rowBody.slots+1)+1)))
      (∀ j, subtotals itemRow (crossCount B s select) i (Sym2.mk a a) j = declared j)
      (fun z => z.reg 7 = saved ∧ (∀ j : Fin (n+1), z.mem (base+j.val) =
        subtotals itemRow (crossCount B s select) i (Sym2.mk a a) j) ∧
        ∀ x, x < base ∨ base+(n+1) ≤ x → z.mem x = readings m x) := by
  let count := subtotals itemRow (crossCount B s select) i (Sym2.mk a a)
  obtain ⟨es,t,mt,run,cost,rows,untouched⟩ := DeclaredRow.diagonal_run pub mac r m i a B s base select
    cfg ctr labelFit dim baseFit (fun j => by simpa only [clear,Nat.zero_add] using fit j)
  have tallied : BoundedRun pub mac (SingleTally.oriented n) r m (4+SingleTally.rowCost i a a (blocks*(h*B)))
      (fun z => (∀ j : Fin (n+1), z.mem (base+j.val) = count j) ∧
        (∀ x, x < base ∨ base+(n+1) ≤ x → z.mem x = readings m x) ∧
        ∀ k : Reg, k ∈ ([0,1,5,9,22,23,59,61] : List Reg) → z.reg k = readings r k) :=
    ⟨es,t,mt,run,cost,fun j => by simpa only [clear,Nat.zero_add,count] using rows j,untouched,
      fun k hk => congrArg Fin.val (run.keepsReg (diagonalTally_keeps n k hk))⟩
  apply ((tallied.asTest (diagonalTally_deterministic n)).seq
    (b := .seq finish compare) (cb := 5+((n+1)*(rowBody.slots+1)+1)) (ob := ∀ j, count j = declared j)
    (Q := fun z => z.reg 7 = saved ∧ (∀ j : Fin (n+1), z.mem (base+j.val) = count j) ∧
      ∀ x, x < base ∨ base+(n+1) ≤ x → z.mem x = readings m x) ?_).mono le_rfl
    (by simp only [true_and,count]) (fun _ hz => hz)
  rintro u mu ⟨actual,keepMem,regs⟩
  change ∀ j : Fin (n+1), readings mu (base+j.val) = count j at actual
  have claimed (j : Fin (n+1)) : readings mu (claim+j.val) = declared j :=
    (keepMem _ (outside j)).trans (claimWords j)
  apply (finishCompare_run pub mac u mu n base claim saved
    ((regs 0 (by decide)).trans cfg.zero) ((regs 1 (by decide)).trans cfg.one)
    ((regs 5 (by decide)).trans cfg.dim) ((regs 9 (by decide)).trans cfg.row)
    ((regs 59 (by decide)).trans h59) ((regs 61 (by decide)).trans h61) dim baseFit claimFit).mono le_rfl
  · simp only [actual,claimed]
  · rintro z ⟨mem,cursor⟩
    exact ⟨cursor,fun j => (congrFun mem _).trans (actual j),fun x hx => (congrFun mem x).trans (keepMem x hx)⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowStrict
section
/-! # Exact verification of one strict local cube row

Starting with the cleared row and the packet bank's stored selectors, the
three native traversals count the selected packet edges and both orientations
of singleton endpoints. The final comparison reads the preserved declaration
and restores the vertex cursor on every returning path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Physical.Owned VPVNP.BurstRAM CubeLengths

/-- The native strict-row traversal and comparison return exactly for an accurate
declaration. Each returned path has the true subtotal in every coordinate and
preserves all memory outside the row and the decoded selector scratch. -/
theorem strictTail_run {w n d blocks K h : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (sym : Symbols d)
    (B s base scratch bank stride claim saved : ℕ)
    (select : Packet n d blocks → Selector n K h) (declared : Fin (n+1) → ℕ)
    (ready : Owned.packetReady (blocks := blocks) i sym stride bank 0 (.ofWords r m))
    (cfg : SingleTally.Config i sym.val.1 sym.val.2 base (blocks*(h*B)) (.ofWords r m))
    (header : PacketTally.Header (readings m) (readings r 8) n K h base scratch s)
    (room : PacketTally.Rooms w n d blocks K h base scratch (readings r 8) bank stride)
    (ctr : singlePairTrials n d < 2^w) (labelFit : d^(n+1) ≤ 2^w) (dim : n+1 < 2^w)
    (packetFit : packetTrials n d blocks*(h*s) < 2^w)
    (stored : ∀ p : {p : Packet n d blocks // p.1.1 i = sym},
      SelectorRead.Stored (readings m) (bank+packetIndex p.val*stride) (select p.val))
    (fit : ∀ j : Fin (n+1), subtotals itemRow (crossCount B s select) i
      (Sym2.mk sym.val.1 sym.val.2) j < 2^w)
    (cleared : ∀ j : Fin (n+1), readings m (base+j.val) = 0)
    (h59 : readings r 59 = claim) (h61 : readings r 61 = saved)
    (claimWords : ∀ j : Fin (n+1), readings m (claim+j.val) = declared j)
    (outside : ∀ j : Fin (n+1), PacketTally.Outside n h base scratch (claim+j.val))
    (claimFit : claim+(n+1) ≤ 2^w) :
    TestRun pub mac (.seq (DeclaredRow.strict n) (.seq SingleTally.swap (.seq finish compare))) r m
      (DeclaredRow.strictCost i sym blocks B K h + (3+(5+((n+1)*(rowBody.slots+1)+1))))
      (∀ j, subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2) j = declared j)
      (fun z => z.reg 7 = saved ∧
        (∀ j : Fin (n+1), z.mem (base+j.val) =
          subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2) j) ∧
        ∀ x, PacketTally.Outside n h base scratch x → z.mem x = readings m x) := by
  let count := subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2)
  obtain ⟨es,t,mt,run,cost,rows,untouched⟩ := DeclaredRow.strict_run pub mac r m i sym B s
    base scratch bank stride select ready cfg header room ctr labelFit dim
    (fun j => by simpa only [cleared,Nat.zero_add] using packetFit)
    stored (fun j => by simpa only [cleared,Nat.zero_add] using fit j)
  have tallied : BoundedRun pub mac (DeclaredRow.strict n) r m (DeclaredRow.strictCost i sym blocks B K h)
      (fun z => (∀ j : Fin (n+1), z.mem (base+j.val) = count j) ∧
        (∀ x, PacketTally.Outside n h base scratch x → z.mem x = readings m x) ∧
        ∀ k : Reg, k ∈ ([0,1,5,9,22,23,59,61] : List Reg) → z.reg k = readings r k) :=
    ⟨es,t,mt,run,cost,fun j => by simpa only [cleared,Nat.zero_add,count] using rows j,untouched,
      fun k hk => congrArg Fin.val (run.keepsReg (strictTally_keeps n k hk))⟩
  apply ((tallied.asTest (strictTally_deterministic n)).seq
    (b := .seq SingleTally.swap (.seq finish compare)) (cb := 3+(5+((n+1)*(rowBody.slots+1)+1)))
    (ob := ∀ j, count j = declared j)
    (Q := fun z => z.reg 7 = saved ∧ (∀ j : Fin (n+1), z.mem (base+j.val) = count j) ∧
      ∀ x, PacketTally.Outside n h base scratch x → z.mem x = readings m x) ?_).mono le_rfl
    (by simp only [true_and,count]) (fun _ hz => hz)
  intro t mt ht
  obtain ⟨trueRow,keepMem,regs⟩ := ht
  change ∀ j : Fin (n+1), readings mt (base+j.val) = count j at trueRow
  have claimed (j : Fin (n+1)) : readings mt (claim+j.val) = declared j :=
    (keepMem _ (outside j)).trans (claimWords j)
  apply (swapFinishCompare_run pub mac t mt n base claim saved
    ((regs 0 (by decide)).trans cfg.zero) ((regs 1 (by decide)).trans cfg.one)
    ((regs 5 (by decide)).trans cfg.dim) ((regs 9 (by decide)).trans cfg.row)
    ((regs 59 (by decide)).trans h59) ((regs 61 (by decide)).trans h61) dim room.rowWords claimFit).mono le_rfl
  · simp only [trueRow,claimed]
  · rintro z ⟨hm,cursor⟩
    exact ⟨cursor, fun j => (congrFun hm _).trans (trueRow j),
      fun x hx => (congrFun hm x).trans (keepMem x hx)⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowChecked
section
/-! # Exact native verification of the physical declaration at every owned row

The declaration comes from the parsed common header. The packet selector
fields come from the preceding strict-side assembly. The native role reads
both, resets its subtotal on every incidence, checks each coordinate, and
preserves all shared inputs and outer cursors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Tally CubeLengths OwnedRowSetup

variable {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- Actual per-strict-role allowance, including the coordinate-row zero fill and comparison. -/
def strictTicks {d : ℕ} (n b h K s blocks : ℕ) (i : Fin (n+1)) (pair : Symbols d) : ℕ :=
  (setup n b h K s).slots+(4*(n+1)+1+
    (DeclaredRow.strictCost i pair blocks b K h+(3+(5+((n+1)*(rowBody.slots+1)+1)))))

/-- Actual per-diagonal-role allowance, including its single scalar orientation. -/
def diagonalTicks {d : ℕ} (n b h K s blocks : ℕ) (i : Fin (n+1)) (a : Fin d) : ℕ :=
  (setup n b h K s).slots+(4*(n+1)+1+
    ((4+SingleTally.rowCost i a a (blocks*(h*b)))+(5+((n+1)*(rowBody.slots+1)+1))))

private theorem claimProtected {l : OwnedRowSetup.Layout} {b h K s frame actual claimed : ℕ}
    (space : Space l w n b h K s frame actual claimed) (lo hi : Fin l.d) (j : Fin (n+1)) :
    Protected n h actual (head l n b h K s) (atPair claimed l.d n lo.val hi.val+j.val) := by
  have lim := row_before_bank space lo hi
  have bank := bank_le_head l n b h K s
  have hi := j.isLt
  exact ⟨(claimOutside space lo _ j).1,.inl (by omega)⟩

/-- A complete strict role accepts precisely its correct coordinate vector, for
the actual packet selector tuple and the decoded public table. No row totals are
assumed in the mutable scratch. -/
theorem strictChecked_run (r : Bank w) (m : Memory w) (l : OwnedRowSetup.Layout) (i : Fin (n+1)) (pair : Symbols l.d)
    (b h K s actual claimed : ℕ) (select : Packet n l.d l.blocks → Selector n K h)
    (rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ)
    (loaded : l.Loaded n (readings pub) (readings m)) (A : readings m l.header = actual)
    (D : readings m (l.header+1) = claimed) (table : StoredRows (readings m) claimed rows)
    (space : Space l w n b h K s (readings pub 0) actual claimed) (bc : l.bc = h*b)
    (labelFit : l.d^(n+1) ≤ 2^w) (packetFit : packetTrials n l.d l.blocks*(h*s) < 2^w)
    (capFit : declarationCap n l.d l.blocks b h s < 2^w)
    (stored : ∀ p : {p : Packet n l.d l.blocks // p.1.1 i = pair},
      SelectorRead.Stored (readings m) (l.bank+packetIndex p.val*bankWidth n b h K s) (select p.val))
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (axis : readings r 4 = i.val)
    (left : readings r 14 = pair.val.1.val) (right : readings r 15 = pair.val.2.val) :
    let row := Sym2.mk pair.val.1 pair.val.2
    let values := subtotals itemRow (crossCount b s select) i row
    TestRun pub mac (strictChecked n b h K s) r m (strictTicks n b h K s l.blocks i pair)
      (∀ j, values j = rows row j)
      (Return h actual (head l n b h K s) (readings r) (readings m) values) := by
  intro row values
  let hd := head l n b h K s
  let claim := atPair claimed l.d n pair.val.1.val pair.val.2.val
  have lim := row_before_bank space pair.val.1 pair.val.2
  have bank := bank_le_head l n b h K s
  have ca := space.beforeClaim
  have cb := space.beforeBank
  have endRoom := space.endRoom
  apply role_run pub mac r m l i pair.val.1 pair.val.2 b h K s actual claimed _ _ _ values
    loaded A D space h0 h1 axis left right (strictChecked_keeps n b h K s)
  intro t mt clearState same
  have cfg := clearState.cfg
  rw [bc] at cfg
  have h8 : readings t 8 = hd := clearState.descriptor
  have packet : Owned.packetReady (blocks := l.blocks) i pair (bankWidth n b h K s) l.bank 0 (.ofWords t mt) :=
    clearState.packet pair.property
  have room : PacketTally.Rooms w n l.d l.blocks K h actual (hd+8) (readings t 8) l.bank (bankWidth n b h K s) :=
    by rw [h8]; exact packetRooms space
  have header : PacketTally.Header (readings mt) (readings t 8) n K h actual (hd+8) s := by rw [h8]; exact clearState.header
  have words (j : Fin (n+1)) : readings mt (claim+j.val) = rows row j :=
    (same _ (claimProtected space _ _ j)).trans (atPair_stored table _ _ pair.property.le j)
  have store (p : {p : Packet n l.d l.blocks // p.1.1 i = pair}) :
      SelectorRead.Stored (readings mt) (l.bank+packetIndex p.val*bankWidth n b h K s) (select p.val) := by
    intro j
    have inter := packetWord_between (b := b) (s := s) p.val j
    exact (same _ ⟨.inr (by omega),.inl inter.2⟩).trans (stored p j)
  apply (strictTail_run pub mac t mt i pair b s actual (hd+8) l.bank (bankWidth n b h K s) claim
    (readings r 7) select (rows row) packet cfg header room space.frameFit.endpoints labelFit space.dimension
    packetFit store (fun j => (subtotal_le_cap select i j row).trans_lt capFit) clearState.zeros
    clearState.declared clearState.saved words (claimOutside space _ _) (by dsimp only [claim]; omega)).mono le_rfl Iff.rfl
  rintro z ⟨v,rr,out⟩
  refine ⟨v,rr,fun x hx => out x ⟨hx.1,?_⟩⟩
  rcases hx.2 with a|a
  · exact .inl (by dsimp only [hd]; omega)
  · exact .inr a

/-- The diagonal role checks one scalar orientation against its actual public
row, with exactly the same per-incidence scratch reset and restored cursors. -/
theorem diagonalChecked_run (r : Bank w) (m : Memory w) (l : OwnedRowSetup.Layout) (i : Fin (n+1)) (a : Fin l.d)
    (b h K s actual claimed : ℕ) (select : Packet n l.d l.blocks → Selector n K h)
    (rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ)
    (loaded : l.Loaded n (readings pub) (readings m)) (A : readings m l.header = actual)
    (D : readings m (l.header+1) = claimed) (table : StoredRows (readings m) claimed rows)
    (space : Space l w n b h K s (readings pub 0) actual claimed) (bc : l.bc = h*b)
    (labelFit : l.d^(n+1) ≤ 2^w) (capFit : declarationCap n l.d l.blocks b h s < 2^w)
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (axis : readings r 4 = i.val)
    (left : readings r 14 = a.val) (right : readings r 15 = a.val) :
    let row := Sym2.mk a a
    let values := subtotals itemRow (crossCount b s select) i row
    TestRun pub mac (diagonalChecked n b h K s) r m (diagonalTicks n b h K s l.blocks i a)
      (∀ j, values j = rows row j)
      (Return h actual (head l n b h K s) (readings r) (readings m) values) := by
  intro row values
  let claim := atPair claimed l.d n a.val a.val
  have lim := row_before_bank space a a
  have bank := bank_le_head l n b h K s
  have ca := space.beforeClaim
  have cb := space.beforeBank
  have endRoom := space.endRoom
  apply role_run pub mac r m l i a a b h K s actual claimed _ _ _ values loaded A D space h0 h1 axis
    left right (diagonalChecked_keeps n b h K s)
  intro t mt clearState same
  have cfg := clearState.cfg
  rw [bc] at cfg
  have words (j : Fin (n+1)) : readings mt (claim+j.val) = rows row j :=
    (same _ (claimProtected space _ _ j)).trans (atPair_stored table _ _ le_rfl j)
  apply (diagonalTail_run pub mac t mt i a b s actual claim (readings r 7) select (rows row) cfg
    space.frameFit.endpoints labelFit space.dimension (by omega)
    (fun j => (subtotal_le_cap select i j row).trans_lt capFit) clearState.zeros clearState.declared
    clearState.saved words (fun j => (claimOutside space _ _ j).1) (by dsimp only [claim]; omega)).mono le_rfl Iff.rfl
  rintro z ⟨v,rr,out⟩
  exact ⟨v,rr,fun x hx => out x hx.1⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0349x2
section


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentRuns
section
/-! # Sparse endpoint characterization of the canonical exterior sewing runs

An ordered stream of contiguous fragments represents the partial predecessor-to-source
map. Its positive maximal blocks have exactly the endpoints of the canonical lane
definition. No lane-wise gate circuit is involved in the comparison.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open scoped Classical



/-- Chronological coverage of a suffix by contiguous intervals, with all starts and ends in bounds. -/
def Partition (limit : ℕ) : ℕ → List Interval → Prop
  | k, [] => k = limit
  | k, p::tail => p.oldStart = k ∧ p.oldStart+p.width ≤ limit ∧ Partition limit (p.oldStart+p.width) tail

/-- A fragment reads consecutive source lanes or clamps its entire predecessor interval to zero. -/
def Good {old next : ℕ} (read : Fin old → Option (Fin next)) (p : Interval) : Prop :=
  ∀ i < p.width, ∀ k : Fin old, k.val = p.oldStart+i →
    (read k).map Fin.val = p.source.map (·+i)

/-- The constant translation of an interval, or the unique zero-clamp label. -/
def label (p : Interval) := p.source.map (fun u => (u : ℤ)-p.oldStart)

/-- Consecutive nonempty fragments have the same label exactly when the latter starts at the
next source lane of the former, including two adjacent zero clamps. -/
theorem label_eq_iff (p q : Interval) (atNext : q.oldStart = p.oldStart+p.width) :
    label p = label q ↔ p.source.map (·+p.width) = q.source := by
  cases hp : p.source <;> cases hq : q.source <;> simp [label,hp,hq,atNext]
  omega

variable {old next : ℕ} (read : Fin old → Option (Fin next))

private theorem lane_label {p : Interval} (good : Good read p) (k : Fin old)
    (lo : p.oldStart ≤ k.val) (hi : k.val < p.oldStart+p.width) : slope read k.val = label p := by
  have h := good (k.val-p.oldStart) (by omega) k (Nat.add_sub_of_le lo).symm
  change (if h : k.val < old then (read ⟨k.val,h⟩).map (fun j => (j.val : ℤ)-k.val) else none) =
    p.source.map (fun j => (j : ℤ)-p.oldStart)
  rw [dite_eq_left k.isLt]
  cases a : read k <;> cases b : p.source <;> simp_all
  omega

/-- Canonical ends in the suffix beginning at the supplied predecessor lane. -/
private def endsFrom (atLane : ℕ) : Finset (Fin old) :=
  Finset.univ.filter fun k => atLane ≤ k.val ∧ ∀ j : Fin old, runStart read j = runStart read k → j ≤ k

private theorem ext_interval {p q : Interval} (a : p.oldStart=q.oldStart) (b : p.width=q.width)
    (c : p.source=q.source) : p=q := by
  cases p; cases q; simp_all

private theorem canon_suffix (runs : List Interval) (atLane : ℕ) (tiles : Partition old atLane runs)
    (positive : ∀ p ∈ runs, 0 < p.width) (good : ∀ p ∈ runs, Good read p)
    (separate : runs.IsChain (fun p q => label p ≠ label q))
    (first : atLane < old → start (slope read) atLane = atLane) :
    ((endsFrom read atLane).sort.map (interval read)) = runs := by
  induction runs generalizing atLane with
  | nil =>
    have h : endsFrom read atLane = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      have low := (Finset.mem_filter.mp hk).2.1
      change atLane=old at tiles
      omega
    simp [h]
  | cons p tail ih =>
    obtain ⟨hp,cap,tiled⟩ := tiles
    subst atLane
    have pw := positive p List.mem_cons_self
    let f : Fin old := ⟨p.oldStart,by omega⟩
    let z : Fin old := ⟨p.oldStart+p.width-1,by omega⟩
    have zlo : p.oldStart ≤ z.val := by dsimp [z]; omega
    have zhi : z.val < p.oldStart+p.width := by dsimp [z]; omega
    have zend : z.val+1 = p.oldStart+p.width := by dsimp [z]; omega
    have gp := good p List.mem_cons_self
    have key (k : Fin old) (lo : p.oldStart ≤ k.val) (hi : k.val < p.oldStart+p.width) :
        runStart read k = f := by
      apply Fin.ext
      change start (slope read) k.val = p.oldStart
      apply (start_eq_of_constant (slope read) p.oldStart k.val lo ?_).trans (first f.isLt)
      intro j low high
      let u : Fin old := ⟨j,high.trans_lt k.isLt⟩
      exact (lane_label read gp u low (high.trans_lt hi)).trans
        (lane_label read gp f le_rfl (by dsimp [f]; omega)).symm
    have zk := key z zlo zhi
    have fresh (h : p.oldStart+p.width < old) : start (slope read) (p.oldStart+p.width) = p.oldStart+p.width := by
      cases tail with
      | nil => change p.oldStart+p.width = old at tiled; omega
      | cons q rs =>
        obtain ⟨atNext,qcap,_⟩ := tiled
        have qw := positive q (List.mem_cons_of_mem p List.mem_cons_self)
        have distinct := (List.isChain_cons_cons.mp separate).1
        let j : Fin old := ⟨p.oldStart+p.width,h⟩
        have right := lane_label read (good q (List.mem_cons_of_mem p List.mem_cons_self)) j
          (by change q.oldStart ≤ p.oldStart+p.width; omega)
          (by change p.oldStart+p.width < q.oldStart+q.width; omega)
        have different : slope read (z.val+1) ≠ slope read z.val := by
          rw [zend,show slope read (p.oldStart+p.width)=label q from right,lane_label read gp z zlo zhi]
          exact Ne.symm distinct
        rw [←zend,start,ite_eq_right different]
    have last (j : Fin old) (hj : runStart read j = runStart read z) : j ≤ z := by
      by_contra hn
      have large : p.oldStart+p.width ≤ j.val := by change ¬ j.val ≤ z.val at hn; omega
      have past := start_mono (slope read) large
      rw [fresh (large.trans_lt j.isLt)] at past
      have hkey : start (slope read) j.val = p.oldStart := congrArg Fin.val (hj.trans zk)
      omega
    have union : endsFrom read p.oldStart = insert z (endsFrom read (p.oldStart+p.width)) := by
      ext k
      simp only [endsFrom,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
      constructor
      · rintro ⟨low,atEnd⟩
        by_cases high : p.oldStart+p.width ≤ k.val
        · exact .inr ⟨high,atEnd⟩
        · have stop := atEnd z (zk.trans (key k low (by omega)).symm)
          exact .inl (Fin.ext (by change z.val ≤ k.val at stop; omega))
      · rintro (rfl|⟨high,atEnd⟩)
        · exact ⟨zlo,last⟩
        · exact ⟨by omega,atEnd⟩
    have sorted : (endsFrom read p.oldStart).sort = z :: (endsFrom read (p.oldStart+p.width)).sort := by
      rw [union]
      apply Finset.sort_insert
      · intro k hk
        exact zhi.le.trans (Finset.mem_filter.mp hk).2.1
      · intro hz
        exact Nat.not_le_of_lt zhi (Finset.mem_filter.mp hz).2.1
    have desc : interval read z = p := by
      have src := gp 0 pw f (by simp [f])
      rw [interval,zk]
      apply ext_interval
      · rfl
      · change z.val+1-p.oldStart = p.width; omega
      · cases H : p.source <;> simpa [H] using src
    rw [sorted,List.map_cons,desc]
    exact congrArg (p :: ·) (ih _ tiled (fun u hu => positive u (List.mem_cons_of_mem p hu))
      (fun u hu => good u (List.mem_cons_of_mem p hu)) separate.tail fresh)

/-- A positive chronological partition with different adjacent translations is exactly the
canonical ordered interval list of the actual lane map. Empty predecessors yield the empty list. -/
theorem canonical_of_partition (runs : List Interval) (tiles : Partition old 0 runs)
    (positive : ∀ p ∈ runs, 0 < p.width) (good : ∀ p ∈ runs, Good read p)
    (separate : runs.IsChain (fun p q => label p ≠ label q)) :
    runs = intervals read := by
  have e : endsFrom read 0 = Finset.univ.filter
      (fun k : Fin old => ∀ j : Fin old, runStart read j = runStart read k → j ≤ k) := by
    ext k; simp [endsFrom]
  rw [←canon_suffix read runs 0 tiles positive good separate (fun _ => rfl),e,intervals]

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentSort
section
/-! # Sorting sparse exterior fragments by site and predecessor offset

Each comparator moves a whole four-word record. The two leading bits distinguish padding
and disabled slots. Enabled zero-width records are disabled before sorting.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork ParseBatchSort ParseBatchCounts PackedHistogram
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)



variable {n w : ℕ}

abbrev bits (w : ℕ) := Fintype.card (Column w)
abbrev rankBits (w : ℕ) := (w+w)+2
abbrev totalBits (w : ℕ) := bits w + rankBits w
abbrev level (n : ℕ) := Nat.clog 2 n

def widthWord (i : Fin n) (j : Fin w) : Expr (Pin n w) := .input (i,.inr (2,j))

def enable (i : Fin n) : Expr (Pin n w) :=
  .and (.input (i,.inl false)) (.not (ParseRecords.eqWord (widthWord i) (fun _ => .const false)))

def normBit : Pin n w → Expr (Pin n w)
  | (i,.inl false) => enable i
  | q => .input q

noncomputable def normalize (n w : ℕ) : Frame (Pin n w) (Pin n w) :=
  (Frame.initial id).step normBit

private theorem norm_values (x : Pin n w → Bool) (i : Fin n) :
    let z := (normalize n w).eval x
    (active z i = true ↔ active x i = true ∧ 0 < (parse x i).run.width) ∧
      (∀ c : Column w, c ≠ .inl false → z (i,c) = x (i,c)) ∧ parse z i = parse x i := by
  intro z
  have init : (Frame.initial (id : Pin n w → _)).eval x = x := funext fun c => Frame.initial_eval id x c
  have field (c : Column w) (h : c ≠ .inl false) : z (i,c) = x (i,c) := by
    cases c with
    | inl b => cases b <;> simp_all [z,normalize,normBit,StatementCircuit.Expr.eval]
    | inr a => simp [z,normalize,normBit,init,StatementCircuit.Expr.eval]
  refine ⟨?_,field,?_⟩
  · have test := ParseRecords.eqWord_eval (widthWord (w := w) i) (fun _ => .const false) x
    change _ ↔ (parse x i).run.width = value (fun _ : Fin w => false) at test
    rw [Packing.CellAddressCircuit.zero_value] at test
    simp only [active,z,normalize,Frame.step_eval,normBit,enable,init,StatementCircuit.Expr.eval,
      Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Nat.pos_iff_ne_zero]
    exact and_congr_right fun _ => not_congr test
  · simp [parse,parseRow,word,field]

def keyBits {α : Type*} (pad dead : α) (site start : Fin w → α) : Fin (rankBits w) → α :=
  Fin.cons pad (Fin.cons dead (ParseBatchLookup.prepend site start))

def raw (i : Fin (2^level n)) (c : Column w) : Expr (Pin n w) :=
  if h : i.val < n then .input (⟨i.val,h⟩,c) else .const false

noncomputable def encode (i : Fin (2^level n)) : Fin (totalBits w) → Expr (Pin n w) :=
  ParseBatchLookup.prepend
    (keyBits (.const (decide (n ≤ i.val))) (.not (raw i (.inl false)))
      (fun j => raw i (.inr (0,j))) (fun j => raw i (.inr (1,j))))
    (fun j => raw i ((Fintype.equivFin (Column w)).symm j))

noncomputable def loaded (n w : ℕ) : Frame (Pin n w) (Pins (level n) (totalBits w)) :=
  (normalize n w).step (fun q => encode q.1 q.2)

def index (i : Fin n) : Fin (2^level n) := i.castLE (Nat.le_pow_clog (by decide) n)

/-- Sort the live sparse rectangle. All four numerical fields and the copy flag remain
attached to their original row. The enabled positive-width rows occupy its initial slots. -/
noncomputable def sortedFrame (n w : ℕ) : Frame (Pin n w) (Pin n w) :=
  (phases (level n) le_rfl (loaded n w)).select (fun q =>
    (index q.1,ParseBatchLookup.lowPin (rankBits w) (Fintype.equivFin (Column w) q.2)))

private theorem bound_prepend {α : Type*} {a l : ℕ} (P : α → Prop) (h : Fin a → α) (t : Fin l → α)
    (hh : ∀ i,P (h i)) (ht : ∀ i,P (t i)) (i : Fin (l+a)) : P (ParseBatchLookup.prepend h t i) := by
  induction a with
  | zero => exact ht i
  | succ a ih =>
    refine Fin.cases (hh 0) (fun j => ?_) i
    simpa only [ParseBatchLookup.prepend,Fin.cons_succ] using ih (fun k => h k.succ) (fun k => hh k.succ) j

private theorem encode_size (i : Fin (2^level n)) (j : Fin (totalBits w)) : (encode i j).size ≤ 2 := by
  have h (c : Column w) : (raw i c).size = 1 := by unfold raw; split <;> rfl
  apply bound_prepend (fun e : Expr (Pin n w) => e.size ≤ 2)
  · intro k
    refine Fin.cases (by decide : (1:ℕ) ≤ 2) (fun m => ?_) k
    refine Fin.cases (by change (raw i (.inl false : Column w)).size+1 ≤ 2; rw [h]) (fun a => ?_) m
    change (ParseBatchLookup.prepend (fun j => raw i (.inr (0,j))) (fun j => raw i (.inr (1,j))) a : Expr (Pin n w)).size ≤ 2
    exact bound_prepend (fun e : Expr (Pin n w) => e.size ≤ 2) _ _ (fun b => (h _).le.trans (by decide))
      (fun b => (h _).le.trans (by decide)) _
  · intro k; exact (h _).le.trans (by decide)

/-- The sort costs a linear number of rows times a polynomial in word width and
the ceiling of the binary logarithm of the number of rows, including an empty input. -/
theorem sortedFrame_size (n w : ℕ) : (sortedFrame n w).size ≤
    n*(2+4*w)*(30*w+6) + 2*(n+1)*(6*w+4)*(2) +
    (Nat.clog 2 n)^2*(2*(n+1)*(24*(6*w+4)+1)) := by
  have norms (q : Pin n w) : (normBit q).size ≤ 30*w+6 := by
    rcases q with ⟨i,b|c⟩
    · cases b
      · have h := ParseRecords.eqWord_size (widthWord (w := w) i) (fun _ => .const false) (fun _ => le_rfl) (fun _ => le_rfl)
        simp only [normBit,enable,StatementCircuit.Expr.size]; omega
      · change 1 ≤ _; omega
    · change 1 ≤ _; omega
  have hn := Frame.step_size_le (Frame.initial (id : Pin n w → _)) normBit _ norms
  have hl := Frame.step_size_le (normalize n w) (fun q : Pins (level n) (totalBits w) => encode q.1 q.2) 2
    (fun q => encode_size q.1 q.2)
  have hs := phases_size (level n) le_rfl (loaded n w)
  have hbits : totalBits w = 6*w+4 := by simp [totalBits,bits,rankBits,Column]; omega
  have hpad : 2^level n ≤ 2*(n+1) := by
    cases n with
    | zero => decide
    | succ m => exact (TeamSorting.padding_lt_twice (Nat.succ_pos m)).le.trans (by omega)
  simp only [Pin,Column,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,Frame.initial_size,
    zero_add] at hn
  change (normalize n w).size ≤ _ at hn
  simp only [Pins,Fintype.card_prod,Fintype.card_fin,hbits] at hl
  change (loaded n w).size ≤ _ at hl
  simp only [sortedFrame,Frame.select_size]
  apply hs.trans
  apply Nat.add_le_add (hl.trans (Nat.add_le_add hn (by gcongr)))
  rw [hbits]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpad)

private def rowAt (x : Pin n w → Bool) (i : Fin (2^level n)) (c : Column w) : Bool :=
  if h : i.val < n then x (⟨i.val,h⟩,c) else false

private theorem encoded (x : Pin n w → Bool) (i : Fin (2^level n)) :
    let a := rowAt ((normalize n w).eval x) i
    (fun j => (loaded n w).eval x (i,j)) =
      ParseBatchLookup.prepend (keyBits (decide (n ≤ i.val)) (!a (.inl false))
        (fun j => a (.inr (0,j))) (fun j => a (.inr (1,j)))) (a ∘ (Fintype.equivFin (Column w)).symm) := by
  intro a
  let z := (normalize n w).eval x
  let ev (e : Expr (Pin n w)) := e.eval z
  have hr (c : Column w) : ev (raw i c) = a c := by
    by_cases h : i.val < n <;> simp [ev,raw,a,rowAt,z,h,StatementCircuit.Expr.eval]
  simp only [loaded,Frame.step_eval]
  change (ev ∘ encode i) = _
  unfold encode keyBits
  rw [prepend_map,Fin.comp_cons,Fin.comp_cons,prepend_map]
  have hd : ev (.not (raw i (.inl false))) = !a (.inl false) := congrArg Bool.not (hr _)
  simp only [Function.comp_def,hr,hd]
  rfl

private theorem head_le {m : ℕ} {a b : Bool} {s t : Fin m → Bool}
    (h : value (Fin.cons a s) ≤ value (Fin.cons b t)) : a.toNat ≤ b.toNat := by
  have ht := value_lt (fun i => t i)
  cases a <;> cases b <;> simp_all [value]
  omega

private theorem strip_head {m : ℕ} {a : Bool} {s t : Fin m → Bool}
    (h : value (Fin.cons a s) ≤ value (Fin.cons a t)) : value s ≤ value t := by
  simpa only [value,Fin.cons_zero,Fin.cons_succ,Nat.add_le_add_iff_left] using h

private theorem restrict_positions {N m : ℕ} (fit : m ≤ N) (π : Equiv.Perm (Fin N))
    (initial : ∀ i j : Fin N, i ≤ j → (π j).val < m → (π i).val < m) :
    ∀ i, (π i).val < m ↔ i.val < m := by
  intro i
  constructor
  · intro h
    let f (k : Fin (i.val+1)) : Fin m := ⟨(π ⟨k.val,by have := k.isLt; have := i.isLt; omega⟩).val,
      initial _ i (by change k.val ≤ i.val; omega) h⟩
    have inj : Function.Injective f := by
      intro a b eq
      have e : π (a.castLE (Nat.succ_le_of_lt i.isLt)) = π (b.castLE (Nat.succ_le_of_lt i.isLt)) :=
        Fin.ext (congrArg (@Fin.val m) eq)
      exact Fin.castLE_injective _ (π.injective e)
    have card := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin] at card
    omega
  · intro hi
    by_contra h
    have small (k : Fin m) : (π.symm (k.castLE fit)).val < i.val := by
      by_contra! hh
      apply h
      exact initial i (π.symm (k.castLE fit)) hh (by simp)
    let f (k : Fin m) : Fin i.val := ⟨_,small k⟩
    have inj : Function.Injective f := by
      intro a b eq
      have e : π.symm (a.castLE fit) = π.symm (b.castLE fit) := Fin.ext (congrArg (@Fin.val i.val) eq)
      exact Fin.castLE_injective _ (π.symm.injective e)
    have card := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin] at card
    omega


private theorem sorted_rows (x : Pin n w → Bool) :
    let z := (normalize n w).eval x
    let y := (sortedFrame n w).eval x
    ∃ π : Equiv.Perm (Fin n), (∀ i c, y (i,c) = z (π i,c)) ∧
      Monotone (fun i : Fin n => value (Fin.cons (!active y i) (ParseBatchLookup.prepend
        (fun j => y (i,.inr (0,j))) (fun j => y (i,.inr (1,j)))))) := by
  intro z y
  let f := loaded n w
  obtain ⟨ρ,rows⟩ := phases_order f x
  let a (i : Fin (2^level n)) := rowAt z (ρ i)
  let key (i : Fin (2^level n)) := keyBits (decide (n ≤ (ρ i).val)) (!(a i (.inl false)))
    (fun j => a i (.inr (0,j))) (fun j => a i (.inr (1,j)))
  have wordAt (i : Fin (2^level n)) :
      (fun j => (phases (level n) le_rfl f).eval x (i,j)) =
        ParseBatchLookup.prepend (key i) (a i ∘ (Fintype.equivFin (Column w)).symm) :=
    (funext (rows i)).trans (encoded x (ρ i))
  have keys : Monotone (fun i => value (key i)) := by
    intro i j hij
    have h := phases_monotone f x hij
    change value _ ≤ value _ at h
    rw [wordAt,wordAt] at h
    simpa only [ordinal_of_return] using (Nat.div_le_div_right (c := 2^bits w) h)
  have fit := Nat.le_pow_clog (by decide : 1 < 2) n
  have bounds := restrict_positions fit ρ (by
    intro i j hij hj
    have h := head_le (keys hij)
    by_contra! hi
    simp only [hi,decide_true,Bool.toNat_true,not_le_of_gt hj,decide_false,Bool.toNat_false] at h
    omega)
  let π : Equiv.Perm (Fin n) :=
    { toFun := fun i => ⟨(ρ (index i)).val,(bounds _).2 i.isLt⟩
      invFun := fun i => ⟨(ρ.symm (index i)).val,(bounds _).1 (by rw [ρ.apply_symm_apply]; exact i.isLt)⟩
      left_inv := fun i => by apply Fin.ext; change (ρ.symm (ρ (index i))).val = i.val; simp [index]
      right_inv := fun i => by apply Fin.ext; change (ρ (ρ.symm (index i))).val = i.val; simp [index] }
  have real (i : Fin n) : (ρ (index i)).val < n := (bounds _).2 i.isLt
  have a_real (i : Fin n) (c) : a (index i) c = z (π i,c) := by simp only [a,rowAt,real,dite_true]; rfl
  have copy (i : Fin n) (c) : y (i,c) = z (π i,c) := by
    simp only [y,sortedFrame,Frame.select_eval]
    have h := congrFun (wordAt (index i)) (ParseBatchLookup.lowPin (rankBits w) (Fintype.equivFin _ c))
    simpa only [prepend_low,Function.comp_apply,Equiv.symm_apply_apply,a_real,f] using h
  refine ⟨π,copy,?_⟩
  intro i j hij
  have h := keys (show index i ≤ index j from hij)
  simp only [key,keyBits,not_le_of_gt (real _),decide_false,a_real] at h
  simp only [active,copy]
  exact strip_head h

private theorem prefix_count {α : Type*} (p : Fin n → Bool) (f : Fin n → α)
    (closed : ∀ i j, i ≤ j → p j = true → p i = true) (i : Fin n) :
    p i = true ↔ i.val < ((List.finRange n).filterMap (fun j => if p j then some (f j) else none)).length := by
  induction n with
  | zero => exact i.elim0
  | succ m ih =>
    by_cases h : p 0 = true
    · rw [List.finRange_succ,List.filterMap_cons]
      simp only [h,ite_true,List.filterMap_map,List.length_cons]
      refine Fin.cases (by simpa only [Fin.val_zero,h,true_iff] using Nat.succ_pos _) (fun k => ?_) i
      exact (ih (fun j => p j.succ) (fun j => f j.succ) (fun a b ab => closed _ _ (Fin.succ_le_succ_iff.mpr ab)) k).trans
        Nat.succ_lt_succ_iff.symm
    · have hn (j : Fin (m+1)) : p j ≠ true := fun hj => h (closed 0 j (Fin.zero_le j) hj)
      have hempty : (List.finRange (m+1)).filterMap (fun j => if p j then some (f j) else none) = [] :=
        List.filterMap_eq_nil_iff.mpr (fun j _ => by simp [hn j])
      rw [hempty]
      simp [hn i]

/-- The order used by the exterior interval scan. -/
def Parsed.before (a b : Parsed) : Prop :=
  a.site < b.site ∨ (a.site = b.site ∧ a.run.oldStart ≤ b.run.oldStart)

/-- Output guarantees of the physical sparse sort. The single permutation preserves every
payload bit even in disabled slots. Its enable bit also checks the original width. -/
structure Sorted (x y : Pin n w → Bool) : Prop where
  rows : ∃ π : Equiv.Perm (Fin n), ∀ i,
    (active y i = true ↔ active x (π i) = true ∧ 0 < (parse x (π i)).run.width) ∧
      (∀ c : Column w, c ≠ .inl false → y (i,c) = x (π i,c)) ∧ parse y i = parse x (π i)
  perm : (list y).Perm ((list x).filter (fun p => decide (0 < p.run.width)))
  compact : ∀ i : Fin n, active y i = true ↔ i.val < (list y).length
  ordered : (list y).Pairwise Parsed.before

/-- Actual Batcher sorting gives the positive enabled fragments in lexicographic order,
followed by the disabled tail, for every physical input and every word width. -/
theorem sortedFrame_values (x : Pin n w → Bool) : Sorted x ((sortedFrame n w).eval x) := by
  let z := (normalize n w).eval x
  let y := (sortedFrame n w).eval x
  change Sorted x y
  obtain ⟨π,copy,mono⟩ := sorted_rows x
  have act (i : Fin n) : active y i = true ↔ active x (π i) = true ∧ 0 < (parse x (π i)).run.width := by
    have he : active y i = active z (π i) := copy i _
    rw [he]
    exact (norm_values x (π i)).1
  have parsed (i : Fin n) : parse y i = parse x (π i) := by
    have he : parse y i = parse z (π i) := congrArg parseRow (funext (copy i))
    exact he.trans (norm_values x (π i)).2.2
  have closed (i j : Fin n) (hij : i ≤ j) (hj : active y j = true) : active y i = true := by
    have h := head_le (mono hij)
    change (!active y i).toNat ≤ (!active y j).toNat at h
    cases hi : active y i with
    | false => simp [hi,hj] at h
    | true => rfl
  refine ⟨⟨π,fun i => ⟨act i,fun c hc => (copy i c).trans ((norm_values x (π i)).2.1 c hc),parsed i⟩⟩,?_,
    prefix_count (active y) (parse y) closed,?_⟩
  · let source (i : Fin n) := (if active x i then some (parse x i) else none).filter (fun p => decide (0<p.run.width))
    have hv (i : Fin n) : (if active y i then some (parse y i) else none) = source (π i) := by
      by_cases ha : active x (π i) = true <;> by_cases hp : 0 < (parse x (π i)).run.width <;>
        simp [source,act,ha,hp,parsed,Option.filter]
    have perm := π.map_finRange_perm.filterMap source
    simpa only [list,List.filter_filterMap,hv,source,List.filterMap_map,Function.comp_def] using perm
  · apply List.pairwise_filterMap.mpr
    apply (List.pairwise_lt_finRange n).imp
    intro i j hij u hu v hv
    by_cases hi : active y i = true
    · by_cases hj : active y j = true
      · simp only [hi,hj,ite_true,Option.some.injEq] at hu hv
        subst u; subst v
        have h := mono hij.le
        change value (Fin.cons (!active y i) _) ≤ value (Fin.cons (!active y j) _) at h
        simp only [hi,hj,Bool.not_true] at h
        have ht := strip_head h
        have site := Nat.div_le_div_right (c := 2^w) ht
        simp only [ordinal_of_return] at site
        change (parse y i).site ≤ (parse y j).site at site
        rcases site.lt_or_eq with lt | eq
        · exact Or.inl lt
        · refine Or.inr ⟨eq,?_⟩
          simp only [ParseBatchLookup.value_prepend] at ht
          change (parse y i).site*2^w + (parse y i).run.oldStart ≤
            (parse y j).site*2^w + (parse y j).run.oldStart at ht
          rw [eq] at ht
          exact Nat.le_of_add_le_add_left ht
      · simp [hj] at hv
    · simp [hi] at hu

/-- A uniquely keyed, ordered roster of the same physical fragments is exactly the
list emitted by the sort, including the associated widths and optional source starts. -/
theorem Sorted.list_eq {x y : Pin n w → Bool} (h : Sorted x y) (roster : List Parsed)
    (same : ((list x).filter (fun p => decide (0 < p.run.width))).Perm roster)
    (ordered : roster.Pairwise Parsed.before)
    (unique : ∀ a ∈ roster, ∀ b ∈ roster, a.site = b.site → a.run.oldStart = b.run.oldStart → a = b) :
    list y = roster := by
  have perm := h.perm.trans same
  apply perm.eq_of_pairwise _ h.ordered ordered
  intro a b ha hb hab hba
  apply unique a (perm.subset ha) b hb <;> unfold Parsed.before at hab hba <;> omega

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0353x0
section


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingBanks
section
/-! # Readback of packet vertices and singleton endpoints across mixed scatter rows

A physical view records either one singleton word or all lookup inputs of a packet
vertex. The ordered symbol pair identifies the team-row iteration that supplies it.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical Physical.Owned Physical.VertexIndex HostAddress Scatter RoutingISA
open VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally
open RoutingISA.OwnedVertex (bankAt)

variable {n d blocks b h K s w : ℕ}

/-- Global assignment, packet bank and singleton reservation as seen by this team. -/
structure Data (n d blocks b h K s : ℕ) where
  /-- Chosen grouping coordinate. -/
  axis : Fin (n+1)
  /-- Absolute packet-bank base. -/
  packetBase : ℕ
  /-- Absolute singleton-bank base. -/
  singleBase : ℕ
  /-- Selector of each globally indexed packet. -/
  select : Packet n d blocks → Selector n K h
  /-- Packet demand words in the physical assignment. -/
  demand : Packet n d blocks → Ends n → Fin (h*b) → Bool
  /-- Packet supply words in the physical assignment. -/
  supply : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool
  /-- Singleton words indexed by their actual label pair and ordinal. -/
  value : Label (n+1) d × Label (n+1) d → Fin (blocks*(h*b)) → Bool

/-- A physical local input that must survive the whole native team traversal. -/
inductive View (n d blocks width : ℕ)
  | single (q : SingleSlot n d blocks width) (side : Bool)
  | vertex (p : Packet n d blocks) (v : Vertex (n+1))

variable (A : Data n d blocks b h K s)

/-- Address of a real singleton slot in the linear product-label-pair bank. -/
def Data.singleAddr (q : SingleSlot n d blocks (h*b)) :=
  A.singleBase+(code q.1.val.1*d^(n+1)+code q.1.val.2)*(blocks*(h*b))+q.2.val

/-- Address of the packet bank used by this team's vertex lookups. -/
def Data.packetAddr (p : Packet n d blocks) := bankAt A.packetBase (bankWidth n b h K s) p

/-- Native words read by a correct local view. -/
def Data.Holds (m : Memory w) : View n d blocks (h*b) → Prop
  | .single q _ => m (A.singleAddr q) = wordBit w (A.value q.1.val q.2)
  | .vertex p v => VertexAt m (A.packetAddr p) (A.select p) v (A.demand p) (A.supply p)

/-- Ordered symbol row, starting with the owned endpoint's group. -/
def View.row (axis : Fin (n+1)) : View n d blocks (h*b) → Fin d × Fin d
  | .single q side =>
    if side then (q.1.val.2 axis,q.1.val.1 axis) else (q.1.val.1 axis,q.1.val.2 axis)
  | .vertex p v =>
    if cornerBits p v axis then ((p.1.1 axis).val.2,(p.1.1 axis).val.1)
    else ((p.1.1 axis).val.1,(p.1.1 axis).val.2)

/-- The first symbol of the visiting packet row is precisely its endpoint's physical owner symbol. -/
theorem View.vertex_row_owner (axis : Fin (n+1)) (p : Packet n d blocks) (v : Vertex (n+1)) :
    ((View.vertex p v : View n d blocks (h*b)).row axis).1 = vertexLabel p v axis := by
  by_cases c : cornerBits p v axis <;> simp [View.row,vertexLabel,c]

/-- The actual per-row scatter data before a packet stage. -/
def Data.packet (pair : Symbols d) (high : Bool) (sel cross : ℕ) : PacketRowData n d blocks b h K s :=
  ⟨A.axis,pair,high,A.packetBase,bankWidth n b h K s,sel,cross,A.select,A.demand,A.supply⟩

/-- The actual singleton row data used on the diagonal or after the packet stage. -/
def Data.single (left right : Fin d) (sel cross : ℕ) : SingleRowData n d (blocks*(h*b)) :=
  ⟨A.axis,left,right,A.singleBase,sel,cross,A.value⟩

/-- The two physical reservations are disjoint on the addressed packet rectangles. -/
def Data.Separate : Prop := ∀ p : Packet n d blocks,
  A.packetAddr p+bankWidth n b h K s ≤ A.singleBase ∨
    A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ A.packetAddr p

/-- Transport a vertex's entire native lookup across agreement on its packet bank. -/
theorem Data.vertex_congr {m m' : Memory w} (p : Packet n d blocks) (v : Vertex (n+1))
    (eq : ∀ j : Fin (bankWidth n b h K s), m' (A.packetAddr p+j.val) = m (A.packetAddr p+j.val))
    (old : A.Holds m (.vertex p v)) : A.Holds m' (.vertex p v) := by
  constructor
  · intro j
    have bound : j.val < bankWidth n b h K s := by unfold bankWidth supplyBase; have := j.isLt; omega
    exact (congrArg Fin.val (eq ⟨_,bound⟩)).trans (old.selector j)
  · intro e hit j
    have range := (demandOffset_range (K := K) e j).2
    have bound : demandOffset n b h K e j < bankWidth n b h K s := by unfold bankWidth; omega
    exact (congrArg Fin.val (eq ⟨_,bound⟩)).trans (old.demand e hit j)
  · intro e hit j
    exact (congrArg Fin.val (eq ⟨_,(supplyOffset_range (b := b) (A.select p) e j).2⟩)).trans (old.supply e hit j)

/-- A singleton stage preserves all previously correct physical views, including those
in the disjoint packet reservation and those revisited from another owned endpoint. -/
theorem Data.single_keeps (sep : A.Separate) (left right : Fin d) (sel cross : ℕ)
    (m : Memory w) (x : View n d blocks (h*b)) (old : A.Holds m x) :
    A.Holds (((A.single left right sel cross).before m (singlePairTrials n d)).2) x := by
  let D := A.single left right sel cross
  cases x with
  | single q side => exact D.final_preserves_correct m q.1.val q.2 old
  | vertex p v =>
    apply A.vertex_congr p v _ old
    intro j
    apply D.final_outside
    have hj := j.isLt
    change _ < A.singleBase ∨ A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ _
    rcases sep p with small | large <;> omega

theorem singleAddr_range (q : SingleSlot n d blocks (h*b)) :
    A.singleBase ≤ A.singleAddr q ∧ A.singleAddr q < A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) := by
  let k := code q.1.val.1*d^(n+1)+code q.1.val.2
  have lt : k < d^(n+1)*d^(n+1) := by
    have he := (finProdFinEquiv (finFunctionFinEquiv q.1.val.1,finFunctionFinEquiv q.1.val.2)).isLt
    change code q.1.val.2 + d^(n+1)*code q.1.val.1 < _ at he
    simpa only [k,Nat.mul_comm,Nat.add_comm] using he
  have lim := Nat.mul_le_mul_right (blocks*(h*b)) lt
  rw [Nat.succ_mul] at lim
  have hj := q.2.isLt
  change A.singleBase ≤ A.singleBase+k*(blocks*(h*b))+q.2.val ∧ _
  change _ ∧ A.singleBase+k*(blocks*(h*b))+q.2.val < _
  omega

/-- A packet stage preserves every previously correct singleton and every previously
correct vertex, even if the two opposing symbol groups are assigned to the same team. -/
theorem Data.packet_keeps (sep : A.Separate) (hw : 0 < w) (pair : Symbols d) (high : Bool)
    (sel cross : ℕ) (m : Memory w) (x : View n d blocks (h*b)) (old : A.Holds m x) :
    A.Holds (((A.packet pair high sel cross).before m (packetTrials n d blocks)).mem) x := by
  let D := A.packet pair high sel cross
  cases x with
  | vertex p v => exact D.before_preserves_vertexAt p v m hw le_rfl old _ le_rfl
  | single q side =>
    apply D.before_invariant m (fun u => u (A.singleAddr q) = wordBit w (A.value q.1.val q.2)) old _ _ le_rfl
    intro p _ z hold
    rw [D.visit_outside p z _ ?_]
    · exact hold
    have bounds := singleAddr_range A q
    change A.singleAddr q < A.packetAddr p ∨ A.packetAddr p+bankWidth n b h K s ≤ A.singleAddr q
    rcases sep p with small | large <;> omega

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingBanksRow
section
/-! # Concrete three-pass and diagonal updates of the physical view banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical Physical.Owned Physical.VertexIndex Scatter RoutingISA VPVNP.BurstRAM Tally

variable {n d blocks b h K s w : ℕ} (A : Data n d blocks b h K s)

/-- The packet scatter, then the two singleton orientations, using each preceding
stage's actual returned selector and crossing cursors and its complete memory. -/
def Data.strictMem (pair : Symbols d) (high : Bool) (sel cross : ℕ) (m : Memory w) : Memory w :=
  let D := A.packet pair high sel cross
  let endP := D.before m (packetTrials n d blocks)
  let first := A.single pair.val.1 pair.val.2 endP.sel endP.cross
  let endA := first.before endP.mem (singlePairTrials n d)
  let second := A.single pair.val.2 pair.val.1 endP.sel endA.1
  (second.before endA.2 (singlePairTrials n d)).2

/-- Scatter update at one actual ordered endpoint view; the diagonal has only one
singleton family, and the lower and upper rows visit the two sides of each packet. -/
def Data.rowMem (left right : Fin d) (sel cross : ℕ) (m : Memory w) : Memory w :=
  if lt : left < right then A.strictMem ⟨(left,right),lt⟩ false sel cross m
  else if gt : right < left then A.strictMem ⟨(right,left),gt⟩ true sel cross m
  else ((A.single left right sel cross).before m (singlePairTrials n d)).2

/-- All three stages of a strict endpoint view retain every previously correct local input. -/
theorem Data.strict_keeps (sep : A.Separate) (hw : 0 < w) (pair : Symbols d) (high : Bool)
    (sel cross : ℕ) (m : Memory w) (x : View n d blocks (h*b)) (old : A.Holds m x) :
    A.Holds (A.strictMem pair high sel cross m) x :=
  A.single_keeps sep _ _ _ _ _ x (A.single_keeps sep _ _ _ _ _ x (A.packet_keeps sep hw pair high sel cross m x old))

/-- The memory returned by either kind of native row retains all earlier reads. -/
theorem Data.row_keeps (sep : A.Separate) (hw : 0 < w) (left right : Fin d) (sel cross : ℕ)
    (m : Memory w) (x : View n d blocks (h*b)) (old : A.Holds m x) :
    A.Holds (A.rowMem left right sel cross m) x := by
  unfold Data.rowMem
  split
  · exact A.strict_keeps sep hw _ _ _ _ _ _ old
  split
  · exact A.strict_keeps sep hw _ _ _ _ _ _ old
  · exact A.single_keeps sep _ _ _ _ _ _ old

private theorem strict_single (sep : A.Separate) (pair : Symbols d) (high : Bool) (sel cross : ℕ)
    (m : Memory w) (q : SingleSlot n d blocks (h*b)) (side : Bool)
    (hit : (q.1.val.1 A.axis = pair.val.1 ∧ q.1.val.2 A.axis = pair.val.2) ∨
      (q.1.val.1 A.axis = pair.val.2 ∧ q.1.val.2 A.axis = pair.val.1)) :
    A.Holds (A.strictMem pair high sel cross m) (.single q side) := by
  let endP := (A.packet pair high sel cross).before m (packetTrials n d blocks)
  let first := A.single pair.val.1 pair.val.2 endP.sel endP.cross
  let endA := first.before endP.mem (singlePairTrials n d)
  let second := A.single pair.val.2 pair.val.1 endP.sel endA.1
  rcases hit with ab | ba
  · apply A.single_keeps sep pair.val.2 pair.val.1 endP.sel endA.1 endA.2 (.single q side)
    exact first.final_slot endP.mem q ab.1 ab.2
  · exact second.final_slot endA.2 q ba.1 ba.2

private theorem strict_vertex (sep : A.Separate) (hw : 0 < w) (pair : Symbols d) (high : Bool) (sel cross : ℕ)
    (m : Memory w) (p : Packet n d blocks) (v : Vertex (n+1))
    (inRow : p.1.1 A.axis = pair) (own : vertexLabel p v A.axis = groupSymbol p A.axis high) :
    A.Holds (A.strictMem pair high sel cross m) (.vertex p v) := by
  let D := A.packet pair high sel cross
  exact A.single_keeps sep _ _ _ _ _ _ (A.single_keeps sep _ _ _ _ _ _
    (D.final_vertexAt m hw le_rfl p inRow v own))

/-- A complete native iteration supplies every physical view designated by its ordered
row, even when the two ends of a singleton share the chosen coordinate symbol. -/
theorem Data.row_hits (sep : A.Separate) (hw : 0 < w) (sel cross : ℕ) (m : Memory w)
    (x : View n d blocks (h*b)) : A.Holds (A.rowMem (x.row A.axis).1 (x.row A.axis).2 sel cross m) x := by
  cases x with
  | single q side =>
    let u := q.1.val.1 A.axis
    let v := q.1.val.2 A.axis
    rcases lt_trichotomy u v with lt | eq | gt
    · cases side
      · change A.Holds (A.rowMem u v _ _ _) _
        rw [Data.rowMem,dite_eq_left lt]
        exact strict_single A sep _ _ _ _ _ _ _ (Or.inl ⟨rfl,rfl⟩)
      · change A.Holds (A.rowMem v u _ _ _) _
        rw [Data.rowMem,dite_eq_right lt.not_gt,dite_eq_left lt]
        exact strict_single A sep _ _ _ _ _ _ _ (Or.inl ⟨rfl,rfl⟩)
    · have same (sd : Bool) : A.Holds (A.rowMem u u sel cross m) (.single q sd) := by
        rw [Data.rowMem,dite_eq_right (lt_irrefl _),dite_eq_right (lt_irrefl _)]
        exact (A.single u u sel cross).final_slot m q rfl eq.symm
      cases side
      · change A.Holds (A.rowMem u v _ _ _) _
        rw [← eq]; exact same _
      · change A.Holds (A.rowMem v u _ _ _) _
        rw [← eq]; exact same _
    · cases side
      · change A.Holds (A.rowMem u v _ _ _) _
        rw [Data.rowMem,dite_eq_right gt.not_gt,dite_eq_left gt]
        exact strict_single A sep _ _ _ _ _ _ _ (Or.inr ⟨rfl,rfl⟩)
      · change A.Holds (A.rowMem v u _ _ _) _
        rw [Data.rowMem,dite_eq_left gt]
        exact strict_single A sep _ _ _ _ _ _ _ (Or.inr ⟨rfl,rfl⟩)
  | vertex p v =>
    have lt : (p.1.1 A.axis).val.1 < (p.1.1 A.axis).val.2 := (p.1.1 A.axis).property
    cases bit : cornerBits p v A.axis
    · change A.Holds (A.rowMem (((View.vertex p v : View n d blocks (h*b)).row A.axis).1) _ _ _ _) _
      simp only [View.row,bit,Bool.false_eq_true,ite_false,Data.rowMem,dite_eq_left lt]
      apply strict_vertex A sep hw _ _ _ _ _ _ _ rfl
      simp [vertexLabel,bit,groupSymbol]
    · simp only [View.row,bit,ite_true,Data.rowMem,dite_eq_right lt.not_gt,dite_eq_left lt]
      apply strict_vertex A sep hw _ _ _ _ _ _ _ rfl
      simp [vertexLabel,bit,groupSymbol]

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingBanksFrame
section
/-! # Preserving scattered words through the vertex directory and row tally -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical Physical.Owned HostAddress RoutingISA VPVNP.BurstRAM DiagonalResidueRAM Tally

variable {n d blocks b h K s w : ℕ} (A : Data n d blocks b h K s)

/-- Actual words needed by the team's scattered singleton and packet banks. -/
def Data.BankWord (a : ℕ) : Prop :=
  (∃ q : SingleSlot n d blocks (h*b), a = A.singleAddr q) ∨
    ∃ p : Packet n d blocks, ∃ j : Fin (bankWidth n b h K s), a = A.packetAddr p+j.val

/-- A subsequent native memory update with the same reserved words preserves every local view. -/
theorem Data.holds_of_words {m m' : Memory w} (eq : ∀ a, A.BankWord a → m' a = m a)
    (x : View n d blocks (h*b)) (old : A.Holds m x) : A.Holds m' x := by
  cases x with
  | single q side => exact (eq _ (Or.inl ⟨q,rfl⟩)).trans old
  | vertex p v => exact A.vertex_congr p v (fun j => eq _ (Or.inr ⟨p,j,rfl⟩)) old

/-- The actual append-only vertex directory preserves every bank word below its start,
and the subsequent native row tally preserves every bank word outside its scratch and totals. -/
theorem Data.post_row_words {scatter final : Memory w} (pair : Symbols d) (high : Bool) (out base scratch : ℕ)
    (below : ∀ a, A.BankWord a → a < out)
    (away : ∀ a, A.BankWord a → PacketTally.Outside n h base scratch a)
    (tally : ∀ a, PacketTally.Outside n h base scratch a →
      readings final a = (OwnedVertex.rowImage (blocks := blocks) A.axis pair high A.packetBase
        (bankWidth n b h K s) (selectorWidth n K h) out (readings scatter) (packetTrials n d blocks)).2 a) :
    ∀ a, A.BankWord a → final a = scatter a := by
  intro a word
  apply Fin.ext
  exact (tally a (away a word)).trans
    ((OwnedVertex.rowImage_frame (blocks := blocks) A.axis pair high A.packetBase (bankWidth n b h K s)
      (selectorWidth n K h) out (readings scatter) (packetTrials n d blocks)).2 a (below a word))

/-- One physical assignment with the native reservations of its current team. -/
def Data.atTeam {Team : Type*} (pack singles : Team → ℕ) (t : Team) : Data n d blocks b h K s :=
  {A with packetBase := pack t, singleBase := singles t}

/-- Extract the two kinds of actual endpoint words from completed owned packet and
singleton views, in the address convention of the padded host. -/
theorem Data.endBanks_of_views {Team : Type*} (hw : 0 < w) (group : Fin d → Team)
    (pack singles : Team → ℕ) (mem : Team → Memory w)
    (views : ∀ t (x : View n d blocks (h*b)), group (x.row A.axis).1 = t →
      (A.atTeam pack singles t).Holds (mem t) x) :
    EndBanks A.axis group pack singles (fun t => readings (mem t))
      (fun q => A.value q.1.val q.2) A.demand K s := by
  constructor
  · intro q side t
    have own : group (((View.single q side).row A.axis).1) = t := by
      cases side <;> rfl
    have ok := views t (.single q side) own
    change mem t ((A.atTeam pack singles t).singleAddr q) = wordBit w (A.value q.1.val q.2) at ok
    exact (congrArg Fin.val ok).trans (Nat.mod_eq_of_lt
      ((A.value q.1.val q.2).toNat_le.trans_lt (one_lt_pow₀ (by decide) hw.ne')))
  · intro p v side j t
    let vertex := if side then stop v else start v
    have own := congrArg group (View.vertex_row_owner (b := b) (h := h) A.axis p vertex)
    have read := views t (.vertex p vertex) own
    exact read.demand (v,side) rfl j

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingBanksFold
section
/-! # Owned bank readback at the end of the complete native team-row traversal

For each physical view, the ordered-pair counter reaches its designated row once.
All later rows preserve the completed view, including another side of the same packet.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical HostAddress TeamRows VPVNP.BurstRAM RoutingISA Tally

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout}
  (A : Data n l.d blocks b h K s)

/-- Once the ordered-pair cursor has passed an owned view's row, its actual local
input is present. The per-row premise concerns only the genuine scatter's memory
image on its reserved addresses, permitting the vertex directory and tally writes. -/
theorem Data.fold_holds (owner : Fin l.d → ℕ) (step : Fin l.d → Fin l.d → ViewState w → ViewState w)
    (start : ViewState w) (sel cross : Fin l.d → Fin l.d → ℕ) (sep : A.Separate) (hw : 0 < w)
    (row : ∀ q : Fin (l.d*l.d), let p := pairAt l.d q
      let z := fold l owner step start q.val
      owner p.1 = l.teamID → ∀ a, A.BankWord a →
        (step p.1 p.2 z).mem a = A.rowMem p.1 p.2 (sel p.1 p.2) (cross p.1 p.2) z.mem a)
    (x : View n l.d blocks (h*b)) (owned : owner (x.row A.axis).1 = l.teamID)
    (k : ℕ) (past : (finProdFinEquiv (x.row A.axis)).val < k) (hk : k ≤ l.d*l.d) :
    A.Holds (fold l owner step start k).mem x := by
  let q := finProdFinEquiv (x.row A.axis)
  change q.val < k at past
  induction k with
  | zero => omega
  | succ k ih =>
    let pos : Fin (l.d*l.d) := ⟨k,hk⟩
    let p := finProdFinEquiv.symm pos
    have unfoldRow : fold l owner step start (k+1) =
        if owner p.1 = l.teamID then step p.1 p.2 (fold l owner step start k) else fold l owner step start k := by
      exact fold_succ l owner step start k hk
    rw [unfoldRow]
    by_cases here : q.val = k
    · have same : p = x.row A.axis := by
        have eq : pos = q := Fin.ext here.symm
        rw [show p = finProdFinEquiv.symm pos from rfl,eq,show q = finProdFinEquiv (x.row A.axis) from rfl,
          Equiv.symm_apply_apply]
      rw [same,ite_eq_left owned]
      have matchRow := row pos (by change owner p.1 = l.teamID; rw [same]; exact owned)
      change ∀ a, A.BankWord a → (step p.1 p.2 (fold l owner step start k)).mem a =
        A.rowMem p.1 p.2 (sel p.1 p.2) (cross p.1 p.2) (fold l owner step start k).mem a at matchRow
      rw [same] at matchRow
      exact A.holds_of_words matchRow x (A.row_hits sep hw _ _ _ x)
    · have old := ih (by omega) (by omega)
      by_cases visit : owner p.1 = l.teamID
      · rw [ite_eq_left visit]
        exact A.holds_of_words (row pos visit) x (A.row_keeps sep hw p.1 p.2 _ _ _ x old)
      · rw [ite_eq_right visit]
        exact old

/-- The final memories of the native team folds supply both actual endpoint banks of
the padded host, uniformly across singleton bits and packet demand words. -/
theorem Data.fold_endBanks {Team : Type*} (group : Fin l.d → Team) (number : Team → ℕ)
    (pack singles : Team → ℕ) (step : Team → Fin l.d → Fin l.d → ViewState w → ViewState w)
    (start : Team → ViewState w) (sel cross : Team → Fin l.d → Fin l.d → ℕ) (hw : 0 < w)
    (sep : ∀ t, (A.atTeam pack singles t).Separate)
    (row : ∀ t (q : Fin (l.d*l.d)), let p := pairAt l.d q
      let z := fold {l with teamID := number t} (number ∘ group) (step t) (start t) q.val
      number (group p.1) = number t → ∀ a, (A.atTeam pack singles t).BankWord a →
        (step t p.1 p.2 z).mem a = (A.atTeam pack singles t).rowMem p.1 p.2 (sel t p.1 p.2) (cross t p.1 p.2) z.mem a) :
    EndBanks A.axis group pack singles
      (fun t => readings (fold {l with teamID := number t} (number ∘ group) (step t) (start t) (l.d*l.d)).mem)
      (fun q => A.value q.1.val q.2) A.demand K s := by
  apply A.endBanks_of_views hw
  intro t x owned
  exact (A.atTeam pack singles t).fold_holds (l := {l with teamID := number t}) (number ∘ group) (step t)
    (start t) (sel t) (cross t) (sep t) hw (row t) x (congrArg number owned) _ (finProdFinEquiv (x.row A.axis)).isLt le_rfl

/-- Fold the concrete strict and diagonal store images themselves. Each returned team
memory has all the physical singleton and packet endpoint words, independently of its
initial memory and the native source cursor positions. -/
theorem Data.scatter_endBanks {Team : Type*} (group : Fin l.d → Team) (number : Team → ℕ)
    (pack singles : Team → ℕ) (start : Team → ViewState w) (sel cross : Team → Fin l.d → Fin l.d → ℕ)
    (hw : 0 < w) (sep : ∀ t, (A.atTeam pack singles t).Separate) :
    let step t g f (z : ViewState w) := {z with mem := (A.atTeam pack singles t).rowMem g f (sel t g f) (cross t g f) z.mem}
    EndBanks A.axis group pack singles
      (fun t => readings (fold {l with teamID := number t} (number ∘ group) (step t) (start t) (l.d*l.d)).mem)
      (fun q => A.value q.1.val q.2) A.demand K s := by
  intro step
  exact A.fold_endBanks (l := l) group number pack singles step start sel cross hw sep (fun _ _ _ _ _ => rfl)

/-- The native ordered-row program has a complete positive trace, with its prescribed
private choices, whose output memory contains every owned physical input. The inventory,
role runs and row-word equality are needed only at the genuine reached prefix states. -/
theorem Data.scan_views (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (strict diagonal : Code) (owner : Fin l.d → ℕ) (cost : ℕ → ℕ) (bits : ℕ → List Bool)
    (step : Fin l.d → Fin l.d → ViewState w → ViewState w) (r : Bank w) (m : Memory w)
    (fit : l.Fits w) (hf : readings pub 0 = l.frame)
    (inventory : ∀ q, let z := fold l owner step ⟨readings r 7,m⟩ q
      l.Fields (readings z.mem) ∧ ∀ g : Fin l.d, readings z.mem (l.ownerBase+g.val) = owner g)
    (role : ∀ q : Fin (l.d*l.d), let p := pairAt l.d q
      let z := fold l owner step ⟨readings r 7,m⟩ q.val
      let next := step p.1 p.2 z
      owner p.1 = l.teamID → ∀ u : Bank w, readings u 7 = z.out →
        TeamRowPrepare.ReadyRow l (readings z.mem) q.val (.ofWords u z.mem) →
        Owned.TraceRun pub mac (if p.1 = p.2 then diagonal else strict) u z.mem (bits q.val) (cost q.val)
          (fun t mt => readings t 7 = next.out ∧ mt = next.mem ∧ readings t 22 = q.val ∧ readings t 23 = l.d*l.d))
    (sel cross : Fin l.d → Fin l.d → ℕ) (sep : A.Separate) (hw : 0 < w)
    (row : ∀ q : Fin (l.d*l.d), let p := pairAt l.d q
      let z := fold l owner step ⟨readings r 7,m⟩ q.val
      owner p.1 = l.teamID → ∀ a, A.BankWord a →
        (step p.1 p.2 z).mem a = A.rowMem p.1 p.2 (sel p.1 p.2) (cross p.1 p.2) z.mem a) :
    Owned.TraceRun pub mac (scan strict diagonal) r m (choices l (wordOwner owner) bits)
      (ticks l (wordOwner owner) cost) (fun _ mt => ∀ x : View n l.d blocks (h*b),
        owner (x.row A.axis).1 = l.teamID → A.Holds mt x) := by
  apply (scan_fold pub mac strict diagonal l owner cost bits step r m fit hf inventory role).mono le_rfl
  intro _ _ post x own
  rw [post.2.1]
  exact A.fold_holds owner step _ sel cross sep hw row x own _ (finProdFinEquiv (x.row A.axis)).isLt le_rfl

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingBanksOutside
section
/-! # Survival of the literal frame and metadata outside both scatter banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Scatter Physical Physical.Owned TeamRows RoutingISA VPVNP.BurstRAM Tally

variable {n d blocks b h K s w : ℕ} (A : Data n d blocks b h K s)

/-- A metadata address outside the complete singleton allocation and every packet bank. -/
def Data.Outside (a : ℕ) : Prop :=
  (a < A.singleBase ∨ A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ a) ∧
    ∀ p : Packet n d blocks, a < A.packetAddr p ∨ A.packetAddr p+bankWidth n b h K s ≤ a

/-- The actual stores of a strict or diagonal row preserve any original metadata word
outside both reservations. This covers the group owners, width and packet tables. -/
theorem Data.row_outside (g f : Fin d) (sel cross : ℕ) (m : Memory w) (a : ℕ) (away : A.Outside a) :
    A.rowMem g f sel cross m a = m a := by
  have single (u v : Fin d) (sc cc : ℕ) (input : Memory w) :
      ((A.single u v sc cc).before input (singlePairTrials n d)).2 a = input a :=
    (A.single u v sc cc).final_outside _ _ _ away.1
  have strict (pair : Symbols d) (high : Bool) : A.strictMem pair high sel cross m a = m a := by
    let D := A.packet pair high sel cross
    have packet := D.before_invariant m (fun z => z a = m a) rfl (fun p _ state hold =>
      (D.visit_outside p state a (away.2 p)).trans hold) (packetTrials n d blocks) le_rfl
    exact (single _ _ _ _ _).trans ((single _ _ _ _ _).trans packet)
  unfold Data.rowMem
  split
  · apply strict
  split
  · apply strict
  · apply single

/-- In the chronological team fold, each preserved metadata word equals its input value,
including on every skipped row and before the first owned row. -/
theorem Data.fold_outside {l : TeamRowPrepare.Layout} (A : Data n l.d blocks b h K s)
    (owner : Fin l.d → ℕ) (step : Fin l.d → Fin l.d → ViewState w → ViewState w) (start : ViewState w)
    (sel cross : Fin l.d → Fin l.d → ℕ) (a : ℕ) (away : A.Outside a) (keep : ∀ q : Fin (l.d*l.d), let p := pairAt l.d q
      let z := fold l owner step start q.val
      owner p.1 = l.teamID → (step p.1 p.2 z).mem a = A.rowMem p.1 p.2 (sel p.1 p.2) (cross p.1 p.2) z.mem a) (k : ℕ) (hk : k ≤ l.d*l.d) :
    (fold l owner step start k).mem a = start.mem a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have old := ih (by omega)
    rw [fold_succ _ _ _ _ k hk]
    by_cases active : owner (pairAt l.d ⟨k,hk⟩).1 = l.teamID
    · rw [ite_eq_left active]; exact (keep ⟨k,hk⟩ active).trans ((A.row_outside _ _ _ _ _ _ away).trans old)
    · simpa only [ite_eq_right active] using old

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0353x2
section


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedStrictScatter
section
/-! # All three scatters at one incident side of a strict group row

The copied common words supply every routed bit in public packet order
followed by both ordered singleton families. The two oriented passes
restore the symbol registers before the vertex-directory pass.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open _root_.OAI.Computability.BorderVNP.Cube Cube.Scatter Physical Physical.Owned Cube.Tally VPVNP.BurstRAM DiagonalResidueRAM Owned

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s)

/-- Layout of one complete physical row under the installed frame and power table. -/
def layout (power header : ℕ) : OwnedRowSetup.Layout :=
  ⟨d,blocks,h*b,power,header,D.base⟩

/-- Packet scatter followed by both ordered singleton passes. -/
def strictScatter (n b h K s : ℕ) : Code := .seq (packetStage n b h K s) (doubleStage n)

/-- Data and allocation bounds for the singleton reservation and the real source words. -/
structure SingleRoom (w n d len frame bank : ℕ) : Prop where
  /-- Highest primary singleton frame operand. -/
  frameFit : frame+88 < 2^w
  /-- All product label-pair keys fit. -/
  keys : d^(n+1)*d^(n+1) ≤ 2^w
  /-- The whole singleton output interval, including its sentinel. -/
  allocation : bank+d^(n+1)*d^(n+1)*len < 2^w

/-- The full native scatter starting from the routed strict-row lists. Every
call consumes the correct private choices and the end of the crossing stream
is the actual end of the common list. -/
theorem strictScatter_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (power header bank : ℕ)
    (value : Label (n+1) d × Label (n+1) d → Fin (blocks*(h*b)) → Bool)
    (entry : Entry D.axis D.pair.val.1 D.pair.val.2 r)
    (group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val)
    (sel : r 36 = word w D.selector) (cross : r 37 = word w D.crossing)
    (stride : D.stride = bankWidth n b h K s)
    (loaded : (layout D power header).Loaded n (readings pub) (readings m))
    (fit : PacketRoom (layout D power header) w n b h K s (pub 0).val)
    (singleFit : SingleRoom w n d (blocks*(h*b)) (pub 0).val bank)
    (protect : Protected (layout D power header) n (pub 0).val src)
    (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = d^(n+1)) (bankAt : readings m ((pub 0).val+88) = bank)
    (sels : Resident src m D.selector (commonSelectors D.select D.axis D.pair))
    (crosses : Resident src m D.crossing (commonCrossings b D.axis D.pair D.select D.supply (fun z => value z.1.val z.2)))
    (packetDest : ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair → ∀ j < bankWidth n b h K s,
      OwnedVertex.bankAt D.base D.stride p+j ∉ src ∧ OwnedVertex.bankAt D.base D.stride p+j < 2^w)
    (singleDest : ∀ u v : Label (n+1) d, ∀ j < blocks*(h*b),
      let addr := singleBase bank (d^(n+1)) (blocks*(h*b)) (finFunctionFinEquiv u).val (finFunctionFinEquiv v).val+j
      addr ∉ src ∧ addr < 2^w) :
    let N := singlePairTrials n d
    let endP := D.before m (packetTrials n d blocks)
    let first := D.singletonRow D.pair.val.1 D.pair.val.2 bank endP.sel endP.cross value
    let endA := first.before endP.mem N
    let second := D.singletonRow D.pair.val.2 D.pair.val.1 bank endP.sel endA.1 value
    let endB := second.before endA.2 N
    TraceRun pub mac (strictScatter n b h K s) r m
      (rowChoices packetTrialValid D.choices ++ (rowChoices first.selected first.localBits ++
        rowChoices second.selected second.localBits))
      (packetStageCost n d blocks b h K s+(singleStageCost first+(3+(singleStageCost second+3)))) (fun t mt =>
        Keeps r t ∧ t 36 = word w endP.sel ∧ t 37 = word w endB.1 ∧ mt = endB.2 ∧
        endB.1 = D.crossing+(commonCrossings b D.axis D.pair D.select D.supply (fun z => value z.1.val z.2)).length ∧
        ∀ j ∈ src, mt j = m j) := by
  intro N endP first endA second endB
  obtain ⟨pReady,aReady,bReady,fullEnd,unchanged⟩ := D.strictRows_prepared src m bank value sels crosses packetDest singleDest
  have prefixRun := packetStage_run (layout D power header) D pub mac src r m entry group sel cross loaded fit
    rfl stride pReady
  let post (t : Bank w) (mt : Memory w) := Keeps r t ∧ t 36 = word w endP.sel ∧ t 37 = word w endB.1 ∧
    mt = endB.2 ∧ endB.1 = D.crossing+(commonCrossings b D.axis D.pair D.select D.supply (fun z => value z.1.val z.2)).length ∧
    ∀ j ∈ src, mt j = m j
  apply prefixRun.seq (Q := post)
  rintro u mu ⟨keep,h36,h37,hm⟩
  subst mu
  have source j hj := D.before_source m pReady (packetTrials n d blocks) j hj
  have load := protect.loaded loaded source
  have secondRun := doubleStage_run pub mac (layout D power header) first second src u endP.mem
    (entry.keep keep) rfl rfl rfl rfl rfl rfl h36 h37 load fit.layout protect aReady bReady frameZ frameBank
    ((congrArg Fin.val (source _ frameZ)).trans zAt) ((congrArg Fin.val (source _ frameBank)).trans bankAt)
    singleFit.frameFit singleFit.keys singleFit.allocation
  apply secondRun.mono le_rfl
  rintro t mt ⟨rest,rs,rc,mem⟩
  exact ⟨fun j hj => (rest j hj).trans (keep j hj),rs,rc,mem,fullEnd,fun j hj =>
    (congrFun mem j).trans (unchanged j hj)⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedProgram
section
/-! # Concrete programs for each incident side of a team-owned row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

/-- One incident side of a strict symbol pair. Scatter the native packets and
both singleton orientations, then append the owned vertices to the directory. -/
def strictSide (n b h K s : ℕ) : Code :=
  .seq (strictScatter n b h K s) (.seq (OwnedRowSetup.packet n b h K s) (OwnedVertex.vertexRow n))

/-- An equal-symbol row has one ordered singleton pass. -/
def diagonalSide (n : ℕ) : Code := singleStage n

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRawSingleFrame
section
/-! # Protected words through a singleton row on arbitrary routed input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical.Owned Cube.Scatter VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM Owned CellDispatch

/-- In a returning singleton row, only accepted families can write and each writes in its
real ordered-pair interval. All protected source words and low loop controls survive, even
if a crossing word read by the scatter is an arbitrary machine word. -/
theorem singleLoop_raw_frame {w n d len : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (D : SingleRowData n d len) (src : Set ℕ) (orig : Bank w) (old : Memory w)
    (ready : singleReady D.axis D.left D.right 0 (.ofWords orig old)) (width : readings orig 21 = len)
    (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings old ((pub 0).val+56) = d^(n+1)) (bankAt : readings old ((pub 0).val+88) = D.bank)
    (room : SingleRoom w n d len (pub 0).val D.bank)
    (protect : ∀ k : Fin (singlePairTrials n d), D.selected k → ∀ x ∈ src, x < D.address k ∨ D.address k+len ≤ x)
    {es t mt} (path : Runs pub mac (rowLoop (singleCandidate n) scatterSingle) orig old es t mt) :
    (∀ j : Reg, j.val < 24 → j ≠ 18 → t j = orig j) ∧ (∀ x ∈ src, mt x = old x) ∧ t 36 = orig 36 := by
  let I (r : Bank w) (m : Memory w) := (∀ j : Reg, j.val < 24 → j ≠ 18 → r j = orig j) ∧
    ∀ x ∈ src, m x = old x
  let body := Code.seq (singleCandidate n) (.seq (.ifEq 40 1 scatterSingle .nop) (.binary .add 18 18 1))
  have step {r : Bank w} {m : Memory w} {gs u mu} (inv : I r m) (lt : r 18 < r 19)
      (run : Runs pub mac body r m gs u mu) : I u mu := by
    obtain ⟨r0,r1,r10,r11,r12,r14,r15,_,r19⟩ := ready
    have low (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := congrArg Fin.val (inv.1 j hj hn)
    let k : Fin (singlePairTrials n d) := ⟨readings r 18, by
      have h19 : readings r 19 = singlePairTrials n d := (low _ (by decide) (by decide)).trans r19
      exact h19 ▸ lt⟩
    obtain ⟨_,v,mv,_,_,candidate,tail⟩ := seq_split run
    obtain ⟨_,y,my,_,_,branch,inc⟩ := seq_split tail
    obtain ⟨fu,fv,key,dst⟩ := D.fits k room.keys room.allocation
    have prepared := (singleCandidate_run pub mac r m D.axis D.left D.right k
      ((low 0 (by decide) (by decide)).trans r0) ((low 1 (by decide) (by decide)).trans r1)
      ((low 10 (by decide) (by decide)).trans r10) ((low 11 (by decide) (by decide)).trans r11)
      ((low 12 (by decide) (by decide)).trans r12) ((low 14 (by decide) (by decide)).trans r14)
      ((low 15 (by decide) (by decide)).trans r15) rfl fu fv).asTest (singleCandidate_deterministic n)
    obtain ⟨lcode,rcode,flag,preserve,sameMem⟩ := (prepared.sound candidate).2
    have v1 : readings v 1 = 1 := (preserve _ (by decide)).trans ((low _ (by decide) (by decide)).trans r1)
    have v21 : readings v 21 = len := (preserve _ (by decide)).trans ((low _ (by decide) (by decide)).trans width)
    have mb (x : ℕ) (hx : x ∈ src) : mv x = old x :=
      (Fin.ext (congrFun sameMem x)).trans (inv.2 x hx)
    have lowY (j : Reg) (hj : j.val < 24) : y j = v j :=
      branch.keepsReg ((by decide : ∀ j : Reg, j.val < 24 → (Code.ifEq 40 1 scatterSingle .nop).keeps j = true) j hj)
    have lowU (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) : u j = orig j :=
      (inc.keepsReg (by simp [Code.keeps,hn])).trans ((lowY j hj).trans ((Fin.ext (preserve j hj)).trans (inv.1 j hj hn)))
    have im : mu = my := by
      have bump : Runs pub mac (.binary .add 18 18 1) y my [tick w] (Function.update y 18 (y 18+y 1)) my :=
        Runs.localStep _ rfl rfl
      exact (inc.unique_of_deterministic (by decide) bump).2.2
    obtain ⟨_,_,chosen⟩ := eq_split branch
    refine ⟨lowU,fun x hx => im ▸ ?_⟩
    by_cases passed : v 40 = v 1
    · rw [ite_eq_left passed] at chosen
      have ok : D.selected k := by
        by_contra wrong
        have wrong' : ¬ singleTrialValid D.axis D.left D.right k := wrong
        have h40 : readings v 40 = 0 := by simpa only [NatState.ofWords,ite_eq_right wrong'] using flag
        have eqn : readings v 40 = readings v 1 := congrArg Fin.val passed
        omega
      have oldZ := (congrArg Fin.val (mb _ frameZ)).trans zAt
      have oldB := (congrArg Fin.val (mb _ frameBank)).trans bankAt
      exact (scatterSingle_raw_outside D.bank (d^(n+1)) len (D.codes k).1 (D.codes k).2
        lcode rcode v21 oldZ oldB room.frameFit key dst chosen x (protect k ok x hx)).trans (mb x hx)
    · rw [ite_eq_right passed] at chosen
      have nop : Runs pub mac .nop v mv [tick w] v mv := Runs.localStep _ rfl rfl
      exact (congrFun (chosen.unique_of_deterministic (by decide) nop).2.2 x).trans (mb x hx)
  have result := (path.while_invariant 18 19 body I step rfl ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩).1
  have k36 := (singleCandidate_frame n).2.1
  have kept : (rowLoop (singleCandidate n) scatterSingle).keeps 36 = true := by
    change ((singleCandidate n).keeps 36 && true) = true
    simpa only [Bool.and_true] using k36
  exact ⟨result.1,result.2,path.keepsReg kept⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedStrictSide
section
/-! # Full execution of an incident strict symbol row

The RAM reads the same delivered selector and crossing lists for either
incident group. It guesses that group's physical private bits, stores the
two ordered singleton families, and writes the exact three-word directory
records obtained by reading the packet bank that this execution produced.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open _root_.OAI.Computability.BorderVNP.Cube Cube.Scatter Physical Physical.Owned Cube.Tally VPVNP.BurstRAM DiagonalResidueRAM Owned

variable {w n d blocks b h K s : ℕ}

/-- Physical addresses and singleton bits for an incident strict row. -/
structure SideData (n d blocks b h : ℕ) where
  /-- Address of the consecutive public powers of the alphabet size. -/
  power : ℕ
  /-- Address of the installed secondary header. -/
  header : ℕ
  /-- Start of the separate ordered singleton banks. -/
  bank : ℕ
  /-- Current append position in the vertex directory. -/
  out : ℕ
  /-- Actual routed singleton values for both orientations. -/
  value : Label (n+1) d × Label (n+1) d → Fin (blocks*(h*b)) → Bool

variable (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)

/-- The three physical memory updates before writing the directory. -/
def scattered (m : Memory w) : Memory w :=
  let p := D.before m (packetTrials n d blocks)
  let a := D.singletonRow D.pair.val.1 D.pair.val.2 A.bank p.sel p.cross A.value
  let e := a.before p.mem (singlePairTrials n d)
  let c := D.singletonRow D.pair.val.2 D.pair.val.1 A.bank p.sel e.1 A.value
  (c.before e.2 (singlePairTrials n d)).2

/-- Number of native instructions needed for the packet and ordered singleton
scatters, both orientation swaps, and the directory traversal. -/
def sideCost : ℕ :=
  let a := D.singletonRow D.pair.val.1 D.pair.val.2 A.bank 0 0 A.value
  let c := D.singletonRow D.pair.val.2 D.pair.val.1 A.bank 0 0 A.value
  packetStageCost n d blocks b h K s + (singleStageCost a+(3+(singleStageCost c+3))) +
    vertexStageCost n d blocks b h K s

/-- All real words, operands and disjoint addressed ranges needed by the native program. -/
structure SideReady (pub : Arg → Word w) (src : Set ℕ) (r : Bank w) (m : Memory w) : Prop where
  entry : Entry D.axis D.pair.val.1 D.pair.val.2 r
  group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val
  sel : r 36 = word w D.selector
  cross : r 37 = word w D.crossing
  output : readings r 7 = A.out
  stride : D.stride = bankWidth n b h K s
  loaded : (layout D A.power A.header).Loaded n (readings pub) (readings m)
  fit : PacketRoom (layout D A.power A.header) w n b h K s (pub 0).val
  singleFit : SingleRoom w n d (blocks*(h*b)) (pub 0).val A.bank
  protect : Protected (layout D A.power A.header) n (pub 0).val src
  frameZ : (pub 0).val+56 ∈ src
  frameBank : (pub 0).val+88 ∈ src
  zAt : readings m ((pub 0).val+56) = d^(n+1)
  bankAt : readings m ((pub 0).val+88) = A.bank
  sels : Resident src m D.selector (commonSelectors D.select D.axis D.pair)
  crosses : Resident src m D.crossing (commonCrossings b D.axis D.pair D.select D.supply (fun z => A.value z.1.val z.2))
  packetDest : ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair → ∀ j < bankWidth n b h K s,
    OwnedVertex.bankAt D.base D.stride p+j ∉ src ∧ OwnedVertex.bankAt D.base D.stride p+j < 2^w
  singleDest : ∀ u v : Label (n+1) d, ∀ j < blocks*(h*b),
    let addr := singleBase A.bank (d^(n+1)) (blocks*(h*b)) (finFunctionFinEquiv u).val (finFunctionFinEquiv v).val+j
    addr ∉ src ∧ addr < 2^w
  packetsBeforeSingletons : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.bank
  singletonsBeforeDirectory : A.bank+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ A.out
  directoryRoom : A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) < 2^w

/-- Exact outer control registers, two stream cursors, dense directory append
position and the full memory, including all previous directory words. -/
structure SideResult (src : Set ℕ) (r : Bank w) (m : Memory w) (t : Bank w) (mt : Memory w) : Prop where
  keep : ∀ j, Control j → j ≠ 7 → t j = r j
  selector : t 36 = word w (D.selector+(commonSelectors D.select D.axis D.pair).length)
  crossing : t 37 = word w (D.crossing+(commonCrossings b D.axis D.pair D.select D.supply (fun z => A.value z.1.val z.2)).length)
  output : readings t 7 = A.out+(2*blocks*(d.choose 2)^n)*(3*2^n)
  image : readings mt = (OwnedVertex.rowImage (blocks := blocks) D.axis D.pair D.high D.base D.stride
    (selectorWidth n K h) A.out (readings (scattered D A m)) (packetTrials n d blocks)).2
  source : ∀ j ∈ src, j < A.out → mt j = m j
  above : ∀ j ∈ src, A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ j → mt j = m j

/-- All packet selector words survive both later singleton passes. -/
theorem scattered_stored (m : Memory w) (positive : 1 < 2^w) (stride : bankWidth n b h K s ≤ D.stride)
    (separate : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.bank) (p : Packet n d blocks) (hp : p.1.1 D.axis = D.pair) :
    SelectorRead.Stored (readings (scattered D A m)) (OwnedVertex.bankAt D.base D.stride p) (D.select p) := by
  let t := (packetRowEquiv D.axis D.pair).symm ⟨p,hp⟩
  have he : (packetRowEquiv D.axis D.pair t).val = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
  have idx := trialPacketIndex_lt D.axis D.pair t.val
  rw [trialPacketIndex_eq D.axis D.pair t,he] at idx
  have step := Nat.mul_le_mul_right D.stride idx
  change (packetIndex p+1)*D.stride ≤ _ at step
  rw [Nat.add_mul,one_mul] at step
  have width : selectorWidth n K h ≤ D.stride := by unfold bankWidth supplyBase at stride; omega
  intro j
  have below : OwnedVertex.bankAt D.base D.stride p+j.val < A.bank := by
    unfold OwnedVertex.bankAt
    have bound := j.isLt
    omega
  unfold scattered readings
  rw [SingleRowData.before_below_bank _ _ _ _ below,SingleRowData.before_below_bank _ _ _ _ below]
  exact D.final_stored m positive stride p hp j

/-- On each incident side, the native row realizes the prescribed physical
private choices and appends the records for exactly its owned half-cubes. -/
theorem strictSide_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (ready : SideReady D A pub src r m) :
    TraceRun pub mac (strictSide n b h K s) r m (rowChoices packetTrialValid D.choices) (sideCost D A)
      (SideResult D A src r m) := by
  let np := packetTrials n d blocks
  let ns := singlePairTrials n d
  let ep := D.before m np
  let a := D.singletonRow D.pair.val.1 D.pair.val.2 A.bank ep.sel ep.cross A.value
  let ea := a.before ep.mem ns
  let c := D.singletonRow D.pair.val.2 D.pair.val.1 A.bank ep.sel ea.1 A.value
  let ec := c.before ea.2 ns
  let l := layout D A.power A.header
  have start := strictScatter_run D pub mac src r m A.power A.header A.bank A.value ready.entry ready.group
    ready.sel ready.cross ready.stride ready.loaded ready.fit ready.singleFit ready.protect ready.frameZ ready.frameBank
    ready.zAt ready.bankAt ready.sels ready.crosses ready.packetDest ready.singleDest
  change TraceRun pub mac (strictScatter n b h K s) r m
    (rowChoices packetTrialValid D.choices ++ (rowChoices a.selected a.localBits ++ rowChoices c.selected c.localBits)) _ _ at start
  rw [strictChoices a D.pair.property.ne,strictChoices c D.pair.property.ne',List.append_nil,List.append_nil] at start
  have run := start.seq (Q := SideResult D A src r m) (fun u mu ⟨keep,hs,hc,hm,ending,unchanged⟩ => by
    have hu : mu = scattered D A m := hm
    have positive : 1 < 2^w := by have := ready.fit.layout.primary; omega
    have stored := scattered_stored D A m positive ready.stride.ge ready.packetsBeforeSingletons
    have bound : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.out :=
      ready.packetsBeforeSingletons.trans ((Nat.le_add_right ..).trans ready.singletonsBeforeDirectory)
    apply (vertexStage_run l D pub mac u mu A.out (ready.entry.keep keep) ((congrArg Fin.val (keep 3 (by decide))).trans ready.group)
      (ready.protect.loaded ready.loaded unchanged) ready.fit rfl ready.stride ((congrArg Fin.val (keep 7 (by decide))).trans ready.output)
      bound ready.directoryRoom (hu ▸ stored)).mono le_rfl
    rintro t mt ⟨rest,h36,h37,output,image⟩
    have low := (OwnedVertex.rowImage_frame (blocks := blocks) D.axis D.pair D.high D.base D.stride
      (selectorWidth n K h) A.out (readings mu) np).2
    have high := OwnedVertex.rowImage_above (blocks := blocks) D.axis D.pair D.high D.base D.stride
      (selectorWidth n K h) A.out (readings mu) np
    dsimp only at high
    rw [OwnedVertex.rowImage_cursor,OwnedVertex.selectedPrefix_end] at high
    exact ⟨fun j hj h7 => (rest j hj h7).trans (keep j hj),
      h36.trans (hs.trans (congrArg (word w) (D.final_cursors m).1)),
      h37.trans (hc.trans (congrArg (word w) ending)),output,hu ▸ image,
      fun j hj hlow => Fin.ext (((congrFun image j).trans (low j hlow)).trans (congrArg Fin.val (unchanged j hj))),
      fun j hj hhigh => Fin.ext (((congrFun image j).trans (high j hhigh)).trans (congrArg Fin.val (unchanged j hj)))⟩)
  have ticks : packetStageCost n d blocks b h K s +
      (singleStageCost a+(3+(singleStageCost c+3))) + vertexStageCost n l.d l.blocks b h K s = sideCost D A := rfl
  change TraceRun pub mac (strictSide n b h K s) r m (_ ++ []) (packetStageCost n d blocks b h K s +
    (singleStageCost a+(3+(singleStageCost c+3))) + vertexStageCost n l.d l.blocks b h K s) _ at run
  rwa [List.append_nil,ticks] at run

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingBanksSide
section
/-! # Actual strict-side return words below the vertex-directory append cursor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical Physical.Owned Scatter RoutingISA RoutingISA.OwnedStages
open VPVNP.BurstRAM Tally


variable {n d blocks b h K s w : ℕ} (A : Data n d blocks b h K s)

/-- Primary and secondary addresses supplied to the actual strict-side return. -/
def Data.side (power header out : ℕ) : SideData n d blocks b h :=
  ⟨power,header,A.singleBase,out,A.value⟩

theorem packet_end_le (p : Packet n d blocks) : A.packetAddr p + bankWidth n b h K s ≤
    A.packetBase+(d*d)^(n+1)*2*blocks*bankWidth n b h K s := by
  let pair := p.1.1 A.axis
  let t := (packetRowEquiv A.axis pair).symm ⟨p,rfl⟩
  have he : (packetRowEquiv A.axis pair t).val = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
  have idx := trialPacketIndex_lt A.axis pair t.val
  rw [trialPacketIndex_eq A.axis pair t,he] at idx
  have cap := Nat.mul_le_mul_right (bankWidth n b h K s) idx
  rw [Nat.succ_mul] at cap
  change A.packetBase+packetIndex p*bankWidth n b h K s+bankWidth n b h K s ≤ _
  omega

/-- A disjoint whole-bank allocation gives the separation used by all folded row proofs. -/
theorem Data.separate_of_allocated (cap : A.packetBase+(d*d)^(n+1)*2*blocks*bankWidth n b h K s ≤ A.singleBase) :
    A.Separate := fun p => Or.inl ((packet_end_le A p).trans cap)

/-- All physical input words lie below the genuine append cursor. -/
theorem Data.bankWord_lt {out : ℕ}
    (pack : A.packetBase+(d*d)^(n+1)*2*blocks*bankWidth n b h K s ≤ A.singleBase)
    (singles : A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ out) (a : ℕ) (word : A.BankWord a) : a < out := by
  rcases word with ⟨q,rfl⟩ | ⟨p,j,rfl⟩
  · exact (singleAddr_range A q).2.trans_le singles
  · exact (Nat.add_lt_add_left j.isLt _).trans_le ((packet_end_le A p).trans
      (pack.trans ((Nat.le_add_right _ _).trans singles)))

/-- The memory of an actual native strict-side return agrees on every reserved bank
word with its genuine packet and two consecutive singleton scatter updates. -/
theorem Data.strictSide_words {pub : Arg → Word w} {src : Set ℕ} {r t : Bank w} {m mt : Memory w}
    (pair : Symbols d) (high : Bool) (sel cross power header out : ℕ)
    (ready : SideReady (A.packet pair high sel cross) (A.side power header out) pub src r m)
    (result : SideResult (A.packet pair high sel cross) (A.side power header out) src r m t mt) :
    ∀ a, A.BankWord a → mt a = A.strictMem pair high sel cross m a := by
  intro a ha
  have below := A.bankWord_lt ready.packetsBeforeSingletons ready.singletonsBeforeDirectory a ha
  have keep := (OwnedVertex.rowImage_frame (blocks := blocks) A.axis pair high A.packetBase
    (bankWidth n b h K s) (selectorWidth n K h) out (readings (A.strictMem pair high sel cross m))
    (packetTrials n d blocks)).2 a below
  exact Fin.ext ((congrFun result.image a).trans keep)

/-- The real positive strict-row trace gives the reserved words, including when a
single team will execute the opposing side later in the ordered scan. -/
theorem Data.strictSide_run_words (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (pair : Symbols d) (high : Bool) (sel cross power header out : ℕ)
    (ready : SideReady (A.packet pair high sel cross) (A.side power header out) pub src r m) :
    let D := A.packet pair high sel cross
    let S := A.side power header out
    Owned.TraceRun pub mac (strictSide n b h K s) r m (Owned.rowChoices packetTrialValid D.choices) (sideCost D S)
      (fun t mt => SideResult D S src r m t mt ∧ ∀ a, A.BankWord a → mt a = A.strictMem pair high sel cross m a) := by
  intro D S
  apply (strictSide_run D S pub mac src r m ready).mono le_rfl
  intro t mt result
  exact ⟨result,A.strictSide_words pair high sel cross power header out ready result⟩

/-- The diagonal program's returned memory is exactly the one-family scatter image,
with the original selector cursor and the true updated crossing cursor. -/
theorem Data.diagonalSide_run_words (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (src : Set ℕ) (r : Bank w) (m : Memory w) (g : Fin d) (sel cross power header : ℕ)
    (entry : Entry A.axis g g r) (rs : r 36 = DiagonalResidueRAM.word w sel)
    (rc : r 37 = DiagonalResidueRAM.word w cross)
    (loaded : (⟨d,blocks,h*b,power,header,A.packetBase⟩ : OwnedRowSetup.Layout).Loaded n (readings pub) (readings m))
    (fit : (⟨d,blocks,h*b,power,header,A.packetBase⟩ : OwnedRowSetup.Layout).Fits w n (readings pub 0))
    (prepared : (A.single g g sel cross).PreparedRow src m)
    (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = d^(n+1)) (base : readings m ((pub 0).val+88) = A.singleBase)
    (room : SingleRoom w n d (blocks*(h*b)) (pub 0).val A.singleBase) :
    let D := A.single g g sel cross
    Owned.TraceRun pub mac (diagonalSide n) r m (Owned.rowChoices D.selected D.localBits) (singleStageCost D)
      (fun t mt => Keeps r t ∧ t 36 = DiagonalResidueRAM.word w sel ∧
        t 37 = DiagonalResidueRAM.word w (D.before m (singlePairTrials n d)).1 ∧ mt = A.rowMem g g sel cross m) := by
  intro D
  let layout : OwnedRowSetup.Layout := ⟨d,blocks,h*b,power,header,A.packetBase⟩
  have run := singleStage_run pub mac layout D src r m entry rs rc loaded fit prepared frameZ frameBank
    zAt base room.frameFit room.keys room.allocation
  simpa only [Data.rowMem,dite_eq_right (lt_irrefl g),diagonalSide,singleStageCost,layout,D,Data.single] using run

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedGroups
section
/-! # The concrete owned-group program in the signed evaluator

The row-role scan scatters the incident packet and singleton streams, writes
one triple per owned vertex, recomputes the declared row and checks it. The
directory's frame-46 count is obtained from its final word cursor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA

/-- A strict role scatters its half cube and both singleton orientations, appends
its owned vertex triples, then checks the freshly recomputed declaration row. -/
def strictRole (n b h K s : ℕ) : Code :=
  (OwnedStages.strictSide n b h K s).seq (LocalRow.strictChecked n b h K s)

/-- A repeated-symbol role handles its one singleton orientation and checks
its declared directional lengths. -/
def diagonalRole (n b h K s : ℕ) : Code :=
  (OwnedStages.diagonalSide n).seq (LocalRow.diagonalChecked n b h K s)

/-- Start appending three-word vertex records at the directory pointer in field 78. -/
def startVertices : Code := readFrame 7 62 63 78

/-- Convert the advanced word cursor into a vertex count and publish it in frame 46. -/
def finishVertices : Code := .block [readFrame 54 62 63 78,.binary .sub 55 7 54,
  .constant 56 3,.binary .div 55 55 56,writeFrame 55 62 63 46]

/-- Complete finite native group-stage bytecode used before emitting packet-call identifiers. -/
def ownedGroups (n b h K s : ℕ) : Code := .block [startVertices,
  scan (strictRole n b h K s) (diagonalRole n b h K s),finishVertices]

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedSelectorRows
section
/-! # Actual selector and declared words read after an owned scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.OwnedStages Physical Physical.Owned Tally Scatter VPVNP.BurstRAM

variable {w n d blocks b h K s : ℕ} {D : PacketRowData n d blocks b h K s} {A : SideData n d blocks b h}
variable {pub : Arg → Word w} {src : Set ℕ} {r t : Bank w} {m mt : Memory w}

/-- The selector bank seen by the per-role declaration verifier is the selector
tuple that the actual packet scatter consumed. All later singleton and vertex
writes have been accounted for. -/
theorem stored_after_strictSide (ready : SideReady D A pub src r m) (result : SideResult D A src r m t mt)
    (p : Packet n d blocks) (hp : p.1.1 D.axis = D.pair) :
    SelectorRead.Stored (readings mt) (OwnedVertex.bankAt D.base D.stride p) (D.select p) := by
  have positive : 1 < 2^w := by have := ready.singleFit.frameFit; omega
  have hs := scattered_stored D A m positive ready.stride.ge ready.packetsBeforeSingletons p hp
  have before : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.out := ready.packetsBeforeSingletons.trans
    ((Nat.le_add_right _ _).trans ready.singletonsBeforeDirectory)
  intro j
  let params := layout D A.power A.header
  have near := (LocalRow.packetWord_between (l := params) (b := b) (s := s) p j).2
  rw [LocalRow.head_eq] at near
  change D.base+packetIndex p*bankWidth n b h K s+j.val <
    D.base+(d*d)^(n+1)*2*blocks*bankWidth n b h K s at near
  rw [← ready.stride] at near
  have ha : OwnedVertex.bankAt D.base D.stride p+j.val < A.out := near.trans_le before
  have retained := (OwnedVertex.rowImage_frame (blocks := blocks) D.axis D.pair D.high D.base
    D.stride (selectorWidth n K h) A.out (readings (scattered D A m)) (packetTrials n d blocks)).2 _ ha
  exact ((congrFun result.image _).trans retained).trans (hs j)

/-- The actual header and every entry of the decoded declaration table are
resident in the physical input words retained by row scatters. -/
structure CheckImage {w : ℕ} (l : OwnedRowSetup.Layout) (src : Set ℕ) (n actual claimed : ℕ)
    (rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ) (m : Memory w) : Prop where
  actualAt : readings m l.header = actual
  claimedAt : readings m (l.header+1) = claimed
  table : CubeLengths.StoredRows (readings m) claimed rows
  headerWords : l.header ∈ src ∧ l.header+1 ∈ src
  rowWords : ∀ (u v : Fin l.d) (j : Fin (n+1)),
    claimed + (CubeLengths.entryOrder l.d (n+1) ((u,v),j)).val ∈ src

/-- The authentic header and physical declared row survive every stage that
keeps the designated source addresses. -/
theorem CheckImage.transfer {w n actual claimed : ℕ} {l : OwnedRowSetup.Layout} {src : Set ℕ}
    {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ} {m mt : Memory w}
    (im : CheckImage l src n actual claimed rows m) (keep : ∀ a ∈ src, mt a = m a) :
    CheckImage l src n actual claimed rows mt := by
  refine ⟨(congrArg Fin.val (keep _ im.headerWords.1)).trans im.actualAt,
    (congrArg Fin.val (keep _ im.headerWords.2)).trans im.claimedAt,?_,im.headerWords,im.rowWords⟩
  intro u v j
  exact (congrArg Fin.val (keep _ (im.rowWords u v j))).trans (im.table u v j)

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamDeclarationChecks
section
/-! # Declaration entries forced by actual returning owned-role visits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.LocalRow RoutingISA.CellDispatch Cube.Physical Cube.Physical.Owned Cube.Tally VPVNP.BurstRAM

/-- Addresses of the table, subtotal workspace, and selector bank on the team that checks the row. -/
structure CheckAddresses where
  /-- Base of the powers of the alphabet size. -/
  powers : ℕ
  /-- Secondary header. -/
  header : ℕ
  /-- Physical selector and packet bank. -/
  bank : ℕ
  /-- Temporary row of recomputed subtotals. -/
  actual : ℕ
  /-- Dense table of advertised coordinate counts. -/
  claimed : ℕ

/-- The frame operands read by the strict and diagonal role programs. -/
def CheckAddresses.layout (v : CheckAddresses) (d blocks b h : ℕ) : OwnedRowSetup.Layout :=
  ⟨d,blocks,h*b,v.powers,v.header,v.bank⟩

/-- Concrete metadata and word values at the checker entry, after the scatter. The table
contains the received declaration. The subtotal area may initially contain arbitrary words. -/
structure CheckWords {n d w : ℕ} (blocks b h K s : ℕ) (v : CheckAddresses) (pub : Arg → Word w)
    (decl : LengthDeclaration n d) (x y : Fin d) (r : Bank w) (m : Memory w) : Prop where
  /-- Frame operands and addressable powers. -/
  loaded : (v.layout d blocks b h).Loaded n (readings pub) (readings m)
  /-- Actual-row pointer. -/
  actual : readings m v.header = v.actual
  /-- Claimed-row pointer. -/
  claimed : readings m (v.header+1) = v.claimed
  /-- All claimed table words came from the declaration. -/
  table : CubeLengths.StoredRows (readings m) v.claimed decl.2
  /-- The concrete scratch and table intervals fit and have the required order. -/
  space : Space (v.layout d blocks b h) w n b h K s (readings pub 0) v.actual v.claimed
  /-- Registers carry the decoded coordinate and the actual two grouping symbols. -/
  entry : OwnedStages.Entry decl.1 x y r

/-- The second program of a genuine strict-side return validates the declared counts of its
row against the actual selector fields surviving the scatter. -/
theorem strictRole_counts {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (decl : LengthDeclaration n d) (select : Packet n d blocks → Selector n K h) (pair : Symbols d)
    {r m es t mt} (run : Runs pub mac (strictRole n b h K s) r m es t mt)
    (inputs : ∀ {gs u mu}, Runs pub mac (OwnedStages.strictSide n b h K s) r m gs u mu →
      ∃ v : CheckAddresses, CheckWords blocks b h K s v pub decl pair.val.1 pair.val.2 u mu ∧
        ∀ p : {p : Packet n d blocks // p.1.1 decl.1 = pair}, SelectorRead.Stored (readings mu)
          (v.bank+packetIndex p.val*bankWidth n b h K s) (select p.val))
    (labels : d^(n+1) ≤ 2^w) (packets : packetTrials n d blocks*(h*s) < 2^w)
    (cap : declarationCap n d blocks b h s < 2^w) :
    ∀ j, decl.2 (Sym2.mk pair.val.1 pair.val.2) j = subtotals itemRow (crossCount b s select) decl.1
      (Sym2.mk pair.val.1 pair.val.2) j := by
  obtain ⟨_,u,mu,_,_,scatter,checked⟩ := seq_split run
  obtain ⟨v,z,stored⟩ := inputs scatter
  have ok := ((strictChecked_run pub mac u mu (v.layout d blocks b h) decl.1 pair b h K s
    v.actual v.claimed select decl.2 z.loaded z.actual z.claimed z.table z.space rfl labels packets cap
    stored z.entry.zero z.entry.one z.entry.axis z.entry.left z.entry.right).sound checked).1
  exact fun j => (ok j).symm

/-- The repeated-symbol role validates its one complete singleton orientation. -/
theorem diagonalRole_counts {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (decl : LengthDeclaration n d) (select : Packet n d blocks → Selector n K h) (x : Fin d)
    {r m es t mt} (run : Runs pub mac (diagonalRole n b h K s) r m es t mt)
    (inputs : ∀ {gs u mu}, Runs pub mac (OwnedStages.diagonalSide n) r m gs u mu →
      ∃ v : CheckAddresses, CheckWords blocks b h K s v pub decl x x u mu)
    (labels : d^(n+1) ≤ 2^w) (cap : declarationCap n d blocks b h s < 2^w) :
    ∀ j, decl.2 (Sym2.mk x x) j = subtotals itemRow (crossCount b s select) decl.1 (Sym2.mk x x) j := by
  obtain ⟨_,u,mu,_,_,scatter,checked⟩ := seq_split run
  obtain ⟨v,z⟩ := inputs scatter
  have ok := ((diagonalChecked_run pub mac u mu (v.layout d blocks b h) decl.1 x b h K s
    v.actual v.claimed select decl.2 z.loaded z.actual z.claimed z.table z.space rfl labels cap
    z.entry.zero z.entry.one z.entry.axis z.entry.left z.entry.right).sound checked).1
  exact fun j => (ok j).symm

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedVertexCount
section
/-! # Publishing the owned vertex count from the actual record cursor

The native directory uses three words for each vertex. The start fragment
reads its base from frame field 78. The finish fragment measures the distance
from that base and publishes its quotient by three in field 46. Both routines
run with a unique unsigned trace of fixed length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

/-- Store the directory count in its public frame word. -/
def publishVertexCount {w : ℕ} (m : Memory w) (frame count : ℕ) : Memory w :=
  Function.update m (frame+46) (Fin.ofNat (2^w) count)

/-- The directory count can be read back at the actual frame address. -/
theorem publishVertexCount_here {w : ℕ} (m : Memory w) (frame count : ℕ) (fit : count < 2^w) :
    readings (publishVertexCount m frame count) (frame+46) = count := by
  simp [publishVertexCount,readings,Fin.ofNat,Nat.mod_eq_of_lt fit]

/-- Every word outside the directory count is preserved. -/
theorem publishVertexCount_other {w : ℕ} (m : Memory w) (frame count x : ℕ) (hx : x ≠ frame+46) :
    publishVertexCount m frame count x = m x := Function.update_of_ne hx ..

/-- The directory startup has four real opcode slots. -/
theorem startVertices_slots : startVertices.slots = 4 := rfl

/-- The two frame accesses and three arithmetic instructions occupy eleven slots. -/
theorem finishVertices_slots : finishVertices.slots = 11 := rfl

variable {w : ℕ}

private def straight : Code → Bool
  | .seq a b => straight a && straight b
  | c => c.isAtom

private theorem straight_length {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub mac c s m es t mt)
    (h : straight c = true) : es.length = c.slots := by
  induction run with
  | @atom c _ _ _ _ _ _ hc _ _ => cases c <;> simp_all [Code.isAtom,Code.slots]
  | seq _ _ ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    rw [List.length_append,Code.slots,ih a,jh b]
  | ifEq | ifLt | choose | whileDone | whileStep => contradiction

private theorem exactReturn {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} {k : ℕ} {P : Bank w → Memory w → Prop}
    (r : TraceRun pub mac c s m [] k P) (run : Runs pub mac c s m es t mt)
    (det : c.deterministic = true) (line : straight c = true) :
    TraceOK es [] c.slots ∧ traceCost es = c.slots ∧ P t mt := by
  obtain ⟨_,_,_,first,good,_,post⟩ := r
  obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic det run
  have size := straight_length first line
  exact ⟨size ▸ good,(first.deterministic_cost det).trans size,post⟩

/-- Start the owned-vertex directory by reading field 78 into the word cursor. -/
theorem startVertices_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame base : ℕ) (hf : readings pub 0 = frame)
    (fit : frame+78 < 2^w) (ptr : readings m (frame+78) = base) :
    TraceRun pub mac startVertices s m [] 4 (fun t mt => readings t 7 = base ∧ mt = m) := by
  have safe := readFrame_fixedSafe 7 78 (readings pub) (.ofWords s m) w (by simpa [hf] using fit)
  apply (traceRun_unsigned (startVertices.runFixed pub mac s m safe) (by decide)).mono le_rfl
  intro t mt eqn
  have value := congrArg (fun z : NatState => z.reg 7) eqn
  have memory := congrArg NatState.mem eqn
  simp (config := {decide := true}) [startVertices,readFrame_fixedEval,NatState.ofWords,hf,ptr] at value memory
  exact ⟨value,funext fun j => Fin.ext (congrFun memory j)⟩

/-- Every actual return of the start routine has exactly four ordinary ticks,
no choice bits, and the register and memory described by the directory frame. -/
theorem startVertices_return {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} {frame base : ℕ} {es t mt}
    (hf : readings pub 0 = frame) (fit : frame+78 < 2^w) (ptr : readings m (frame+78) = base)
    (run : Runs pub mac startVertices s m es t mt) :
    TraceOK es [] 4 ∧ traceCost es = 4 ∧ readings t 7 = base ∧ mt = m :=
  exactReturn (startVertices_run pub mac s m frame base hf fit ptr) run (by decide) (by decide)

private theorem finish_raw (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame base : ℕ) (hf : readings pub 0 = frame)
    (fit : frame+78 < 2^w) (ptr : readings m (frame+78) = base) (hlo : base ≤ readings s 7) :
    TraceRun pub mac finishVertices s m [] 11 (fun t mt => readings t 7 = readings s 7 ∧
      mt = publishVertexCount m frame ((readings s 7-base)/3)) := by
  let n := (readings s 7-base)/3
  have nf : n < 2^w := (Nat.div_le_self ..).trans_lt ((Nat.sub_le ..).trans_lt (s 7).isLt)
  have val : (Fin.ofNat (2^w) n).val = n := Nat.mod_eq_of_lt nf
  have safeR := fun z => readFrame_fixedSafe 54 78 (readings pub) z w (by simpa [hf] using fit)
  have cap46 : frame+46 < 2^w := by omega
  have c3 : 3 < 2^w := by omega
  have safe : finishVertices.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [finishVertices,Code.block,Code.fixedSafe,Code.fixedEval,
      readFrame_fixedEval,writeFrame,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,
      NatState.ofWords,hf,ptr,safeR,c3,hlo,cap46]
    omega
  apply (traceRun_unsigned (finishVertices.runFixed pub mac s m safe) (by decide)).mono le_rfl
  intro t mt eqn
  have cursor := congrArg (fun z : NatState => z.reg 7) eqn
  have memory := congrArg NatState.mem eqn
  simp (config := {decide := true}) [finishVertices,Code.block,Code.fixedEval,readFrame_fixedEval,
    writeFrame,Code.evalNat,addressOp,NatState.ofWords,hf,ptr] at cursor memory
  refine ⟨cursor,funext fun j => Fin.ext ?_⟩
  have atJ := congrFun memory j
  by_cases same : j = frame+46
  · subst j
    change (mt (frame+46)).val = (publishVertexCount m frame n (frame+46)).val
    rw [publishVertexCount,Function.update_self,val]
    simpa [n,readings] using atJ
  · simpa [readings,publishVertexCount,same] using atJ

/-- An exact number of appended vertex triples is recorded in field 46. -/
theorem finishVertices_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame base count : ℕ) (hf : readings pub 0 = frame)
    (fit : frame+78 < 2^w) (ptr : readings m (frame+78) = base)
    (cursor : readings s 7 = base+3*count) :
    TraceRun pub mac finishVertices s m [] 11 (fun t mt =>
      readings t 7 = readings s 7 ∧ mt = publishVertexCount m frame count) := by
  have lo : base ≤ readings s 7 := by omega
  have quotient : (readings s 7-base)/3 = count := by omega
  simpa only [quotient] using finish_raw pub mac s m frame base hf fit ptr lo

/-- On a complete triple boundary the published word reconstructs the final cursor,
including an empty directory. Only the count word changes. -/
theorem finish_count (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame base : ℕ) (hf : readings pub 0 = frame)
    (fit : frame+78 < 2^w) (ptr : readings m (frame+78) = base)
    (hlo : base ≤ readings s 7) (aligned : 3 ∣ readings s 7-base) :
    TraceRun pub mac finishVertices s m [] 11 (fun t mt =>
      readings t 7 = base+3*readings mt (frame+46) ∧
      mt = publishVertexCount m frame ((readings s 7-base)/3)) := by
  obtain ⟨n,hn⟩ := aligned
  have cur : readings s 7 = base+3*n := by omega
  have q : (readings s 7-base)/3 = n := by omega
  have nf : n < 2^w := by have := (s 7).isLt; change readings s 7 < 2^w at this; omega
  apply (finishVertices_run pub mac s m frame base n hf fit ptr cur).mono le_rfl
  rintro t mt ⟨h, rfl⟩
  exact ⟨by rw [publishVertexCount_here m frame n nf,h,cur], by rw [q]⟩

/-- Invert any returning finish routine on a directory of exactly `count` triples. -/
theorem finishVertices_return {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} {frame base count : ℕ} {es t mt}
    (hf : readings pub 0 = frame) (fit : frame+78 < 2^w) (ptr : readings m (frame+78) = base)
    (cursor : readings s 7 = base+3*count) (run : Runs pub mac finishVertices s m es t mt) :
    TraceOK es [] 11 ∧ traceCost es = 11 ∧ readings t 7 = readings s 7 ∧
      mt = publishVertexCount m frame count :=
  exactReturn (finishVertices_run pub mac s m frame base count hf fit ptr cursor) run (by decide) (by decide)

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0367x0
section


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRowAllocation
section
/-! # Address bounds shared by all owned views of the native team loop

The primary and secondary headers precede the packet array. The power
table and ordered shared buffers may also follow the whole vertex directory.
Every store to a packet or singleton is separated from those actual sources.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowSources

open Physical Physical.Owned Scatter RoutingISA RoutingISA.OwnedStages VPVNP.BurstRAM Tally
open Padding.Banks


variable {w n d blocks b h K s : ℕ} (A : Data n d blocks b h K s) (l : TeamRowPrepare.Layout)

/-- The primary/secondary headers, alphabet powers, and actual ordered endpoint views. -/
def source (power n : ℕ) : Set ℕ :=
  (Set.Ico (l.header+13+l.d*l.d*(n+1)) (l.header+13+2*(l.d*l.d*(n+1))+(n+1)) ∪
    Set.Ico l.ownerBase (l.ownerBase+l.d)) ∪ (
  Set.Ico l.frame (l.frame+112) ∪ Set.Ico l.header (l.header+13) ∪
    Set.Ico power (power+n+1) ∪ Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d)))

/-- Common header and address arithmetic used for either directed role of a symbol pair. -/
def rowLayout (power : ℕ) : OwnedRowSetup.Layout := ⟨d,blocks,h*b,power,l.header,A.packetBase⟩

/-- Allocation of the true physical data and all immutable inputs. Each
condition refers to one complete contiguous range, independent of any row. -/
structure Allocation (power vertexBase stop w : ℕ) : Prop where
  /-- Numeric conditions for reading the frame and iterating the local packet counters. -/
  packets : PacketRoom (rowLayout A l power) w n b h K s l.frame
  /-- The product-label key and whole singleton reservation fit in one word. -/
  singles : SingleRoom w n d (blocks*(h*b)) l.frame A.singleBase
  /-- The singleton array follows every packet rectangle. -/
  orderPackets : A.packetBase+(d*d)^(n+1)*2*blocks*bankWidth n b h K s ≤ A.singleBase
  /-- Vertex records follow every ordered singleton. -/
  orderSingles : A.singleBase+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ vertexBase
  /-- The directory sentinel is an actual machine word. -/
  endFit : stop < 2^w
  /-- The whole primary frame precedes the packet reservation. -/
  frame : l.frame+112 ≤ A.packetBase
  /-- All secondary header words precede the packet reservation. -/
  header : l.header+13 ≤ A.packetBase
  /-- Both dense declaration tables and all public totals precede the packet bank. -/
  declaration : l.header+13+2*(l.d*l.d*(n+1))+(n+1) ≤ A.packetBase
  /-- The greedy group owner array lies outside all scatter and directory writes. -/
  owners : l.ownerBase+l.d ≤ A.packetBase ∨ stop ≤ l.ownerBase
  /-- The powers lie outside the complete scatter and directory interval. -/
  powers : power+n+1 ≤ A.packetBase ∨ stop ≤ power
  /-- All ordered endpoint views lie outside the complete scatter and directory interval. -/
  views : l.viewBase+l.stride*(l.d*l.d) ≤ A.packetBase ∨ stop ≤ l.viewBase

variable {A l} {power vertexBase stop : ℕ}

/-- The setup code reads the actual header words and powers from this source. -/
theorem frame_protected : Protected (rowLayout A l power) n l.frame (source l power n) := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro j hj
    have upper : j < 112 := by simp at hj; omega
    exact Or.inr (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left upper _⟩)))
  · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left (by decide : 7 < 13) _⟩)))
  · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left (by decide : 8 < 13) _⟩)))
  · intro j hj
    exact Or.inr (Or.inl (Or.inr ⟨Nat.le_add_right ..,by change power+j < power+n+1; omega⟩))

/-- Every primary frame word is in the preserved source. -/
theorem primary {j : ℕ} (hj : j < 112) : l.frame+j ∈ source l power n :=
  Or.inr (Or.inl (Or.inl (Or.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩)))

/-- Each source address lies entirely before the packet array or beyond
the global vertex-directory sentinel, independently of the current side. -/
theorem Allocation.outside (a : Allocation A l power vertexBase stop w) {j : ℕ}
    (hj : j ∈ source l power n) : j < A.packetBase ∨ stop ≤ j := by
  rcases hj with (decl | owner) | (((frame | header) | powers) | views)
  · exact Or.inl (decl.2.trans_le a.declaration)
  · exact a.owners.elim (fun low => Or.inl (owner.2.trans_le low)) (fun hi => Or.inr (hi.trans owner.1))
  · exact Or.inl (frame.2.trans_le a.frame)
  · exact Or.inl (header.2.trans_le a.header)
  · exact a.powers.elim (fun low => Or.inl (powers.2.trans_le low)) (fun hi => Or.inr (hi.trans powers.1))
  · exact a.views.elim (fun low => Or.inl (views.2.trans_le low)) (fun hi => Or.inr (hi.trans views.1))

/-- Every physical packet write in every selected row is in its actual
allocated rectangle, outside all immutable sources. -/
theorem Allocation.packetDest (a : Allocation A l power vertexBase stop w) (space : vertexBase ≤ stop)
    (p : Packet n d blocks) {j : ℕ} (hj : j < bankWidth n b h K s) :
    A.packetAddr p+j ∉ source l power n ∧ A.packetAddr p+j < 2^w := by
  have lo : A.packetBase ≤ A.packetAddr p := Nat.le_add_right ..
  have hi := (Nat.add_lt_add_left hj (A.packetAddr p)).trans_le ((packet_end_le A p).trans a.orderPackets)
  have lim := (Nat.le_add_right _ _).trans (a.orderSingles.trans space)
  exact ⟨fun inside => (a.outside inside).elim (by omega) (by omega),(hi.trans_le lim).trans a.endFit⟩

/-- Every ordered label pair has a represented destination interval disjoint
from the immutable inputs, including pairs outside the selected direction. -/
theorem Allocation.singleDest (a : Allocation A l power vertexBase stop w) (space : vertexBase ≤ stop)
    (u v : Label (n+1) d) {j : ℕ} (hj : j < blocks*(h*b)) :
    let addr := singleBase A.singleBase (d^(n+1)) (blocks*(h*b)) (finFunctionFinEquiv u).val (finFunctionFinEquiv v).val+j
    addr ∉ source l power n ∧ addr < 2^w := by
  intro addr
  let k := (finFunctionFinEquiv u).val*d^(n+1)+(finFunctionFinEquiv v).val
  have hk : k < d^(n+1)*d^(n+1) := by
    have hi := (finProdFinEquiv (finFunctionFinEquiv u,finFunctionFinEquiv v)).isLt
    change (finFunctionFinEquiv v).val+d^(n+1)*(finFunctionFinEquiv u).val < _ at hi
    simpa only [k,Nat.mul_comm,Nat.add_comm] using hi
  have step := Nat.mul_le_mul_right (blocks*(h*b)) hk
  rw [Nat.succ_mul] at step
  change A.singleBase+k*(blocks*(h*b))+j ∉ _ ∧ A.singleBase+k*(blocks*(h*b))+j < _
  have room := a.orderSingles.trans space
  have lower := (Nat.le_add_right ..).trans a.orderPackets
  exact ⟨fun inside => (a.outside inside).elim (by omega) (by omega),by have := a.endFit; omega⟩

/-- Shared input words remain resident when the source is enlarged to include
the header and power-table fields of the current team. -/
theorem resident_views {m : Memory w} {ptr : ℕ} {xs : List Bool}
    (read : Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m ptr xs) :
    Resident (source l power n) m ptr xs :=
  ⟨read.bits,fun j hj => ⟨Or.inr (Or.inr (read.addresses j hj).1),(read.addresses j hj).2⟩⟩

end Cube.TeamRowSources

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedPreparedView
section
/-! # Deriving a native side's inputs from the actual outer row preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowSources

open Physical Physical.Owned Scatter RoutingISA RoutingISA.OwnedStages VPVNP.BurstRAM Tally DiagonalResidueRAM
open Padding.Banks

variable {w n d blocks b h K s : ℕ}

/-- Linear index of the directed view, with the owner's local group first. -/
def key (v : Fin d × Fin d) : ℕ := (finProdFinEquiv v).val

/-- The side of a strict row selected by the outer native cursor. -/
def oriented (p : Symbols d) (high : Bool) : Fin d × Fin d :=
  if high then p.val.swap else p.val

/-- Division and remainder recover both actual endpoint symbols of the native key. -/
theorem key_digits (v : Fin d × Fin d) : key v/d = v.1.val ∧ key v%d = v.2.val :=
  ⟨congrArg (fun p : Fin d × Fin d => p.1.val) (finProdFinEquiv.symm_apply_apply v),
    congrArg (fun p : Fin d × Fin d => p.2.val) (finProdFinEquiv.symm_apply_apply v)⟩

/-- Initial scalar frame image after the header, power table and declared coordinate
have been installed. The delivered row streams enter separately from the returned receiver. -/
structure Seed (A : Data n d blocks b h K s) (l : TeamRowPrepare.Layout) (power : ℕ)
    (pub : Arg → Word w) (m : Memory w) : Prop where
  /-- Actual primary frame base. -/
  frame : readings pub 0 = l.frame
  /-- Number of public symbols. -/
  alphabet : l.d = d
  /-- Decoded grouping coordinate. -/
  axis : l.axis = A.axis.val
  /-- Exact installed selector prefix for a strict pair. -/
  selectorCount : l.selectors = 2*blocks*(d.choose 2)^n*VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h
  /-- True primary, secondary and power-table inputs. -/
  loaded : (rowLayout A l power).Loaded n (readings pub) (readings m)
  /-- The number of product-label codes in the real frame. -/
  labels : readings m (l.frame+56) = d^(n+1)
  /-- Absolute singleton bank pointer in the real frame. -/
  singles : readings m (l.frame+88) = A.singleBase

variable {A : Data n d blocks b h K s} {l : TeamRowPrepare.Layout} {power vertexBase stop : ℕ}
variable {pub : Arg → Word w} {original m : Memory w}

theorem pointer {v : Word w} {k : ℕ} (eqn : v.val = k) : v = word w k :=
  Fin.ext (eqn.trans (word_val _ _ (eqn ▸ v.isLt)).symm)

/-- Transfer every loaded scalar and power across previous physical row updates. -/
theorem Seed.transfer (seed : Seed A l power pub original) (same : ∀ j ∈ source l power n, m j = original j) :
    Seed A l power pub m := by
  have fr : (pub 0).val = l.frame := seed.frame
  have hprotected : Protected (rowLayout A l power) n (pub 0).val (source l power n) := fr ▸ frame_protected
  exact ⟨seed.frame,seed.alphabet,seed.axis,seed.selectorCount,hprotected.loaded seed.loaded same,
    (congrArg Fin.val (same _ (primary (by decide)))).trans seed.labels,
    (congrArg Fin.val (same _ (primary (by decide)))).trans seed.singles⟩

/-- The native quotient, remainder, sorted symbols and owner bit are exactly the
strict row's expected calling convention, on both incident views. -/
theorem strict_entry (seed : Seed A l power pub original) (p : Symbols d) (high : Bool) (r : Bank w)
    (prepared : TeamRowPrepare.ReadyRow l (readings m) (key (oriented p high)) (.ofWords r m)) :
    Entry A.axis p.val.1 p.val.2 r ∧ readings r 3 = (if high then p.val.2 else p.val.1).val := by
  have left : key (oriented p high)/l.d = (oriented p high).1.val := by rw [seed.alphabet]; exact (key_digits _).1
  have right : key (oriented p high)%l.d = (oriented p high).2.val := by rw [seed.alphabet]; exact (key_digits _).2
  have lt : p.val.1.val < p.val.2.val := p.property
  refine ⟨⟨prepared.zero,prepared.one,prepared.axis.trans seed.axis,?_,?_⟩,?_⟩
  · apply prepared.smaller.trans
    rw [left,right]
    cases high <;> simp [oriented,Nat.min_eq_left lt.le,Nat.min_eq_right lt.le]
  · apply prepared.larger.trans
    rw [left,right]
    cases high <;> simp [oriented,Nat.max_eq_right lt.le,Nat.max_eq_left lt.le]
  · apply prepared.localGroup.trans
    rw [left]
    cases high <;> rfl

/-- For this actual directed view the crossing cursor follows its true selector prefix. -/
theorem strict_crossing (seed : Seed A l power pub original) (p : Symbols d) (high : Bool) :
    let q := key (oriented p high)
    l.crossing q = l.view q+(commonSelectors A.select A.axis p).length := by
  intro q
  have left : key (oriented p high)/l.d = (oriented p high).1.val := by rw [seed.alphabet]; exact (key_digits _).1
  have right : key (oriented p high)%l.d = (oriented p high).2.val := by rw [seed.alphabet]; exact (key_digits _).2
  have lt : p.val.1.val < p.val.2.val := p.property
  have ne : q/l.d ≠ q%l.d := by
    change key (oriented p high)/l.d ≠ key (oriented p high)%l.d
    rw [left,right]
    cases high <;> simpa [oriented] using (by first | exact lt.ne | exact lt.ne')
  rw [TeamRowPrepare.Layout.crossing,ite_eq_right ne,commonSelectors_length,strict_rowSelectorBits,seed.selectorCount]

/-- The true routed words from either directed endpoint and the actual outer
prepare return suffice for the full native strict-side execution. -/
theorem strict_ready (seed : Seed A l power pub original) (space : Allocation A l power vertexBase stop w)
    (p : Symbols d) (high : Bool) (r : Bank w) (out : ℕ) (output : readings r 7 = out)
    (before : vertexBase ≤ out) (room : out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ stop)
    (same : ∀ j ∈ source l power n, m j = original j)
    (prepared : TeamRowPrepare.ReadyRow l (readings m) (key (oriented p high)) (.ofWords r m))
    (sels : Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) original
      (l.view (key (oriented p high))) (commonSelectors A.select A.axis p))
    (crosses : Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) original
      (l.view (key (oriented p high))+(commonSelectors A.select A.axis p).length)
      (commonCrossings b A.axis p A.select A.supply (fun z => A.value z.1.val z.2))) :
    let q := key (oriented p high)
    SideReady (A.packet p high (l.view q) (l.crossing q)) (A.side power l.header out)
      pub (source l power n) r m := by
  intro q
  have current := seed.transfer same
  have lim := before.trans ((Nat.le_add_right _ _).trans room)
  obtain ⟨entry,group⟩ := strict_entry seed p high r prepared
  have hframe : (pub 0).val = l.frame := seed.frame
  refine ⟨entry,group,pointer prepared.selectorCursor,pointer prepared.crossingCursor,output,rfl,current.loaded,
    hframe ▸ space.packets,hframe ▸ space.singles,hframe ▸ frame_protected,hframe ▸ primary (by decide),hframe ▸ primary (by decide),
    hframe ▸ current.labels,hframe ▸ current.singles,(resident_views sels).congr same,?_,
    fun u _ j hj => space.packetDest lim u hj,fun u v j hj => space.singleDest lim u v hj,
    space.orderPackets,space.orderSingles.trans before,room.trans_lt space.endFit⟩
  change Resident (source l power n) m (l.crossing q) _
  rw [strict_crossing seed p high]
  exact (resident_views crosses).congr same

/-- All protected words remain usable after this strict side, whether they
precede the physical packet bank or follow the global directory. -/
theorem strict_source (space : Allocation A l power vertexBase stop w) (p : Symbols d) (high : Bool)
    {r t : Bank w} {mt : Memory w} (sel cross out : ℕ) (before : vertexBase ≤ out)
    (room : out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ stop)
    (post : SideResult (A.packet p high sel cross) (A.side power l.header out) (source l power n) r m t mt) :
    ∀ j ∈ source l power n, mt j = m j := by
  intro j hj
  rcases space.outside hj with low | high
  · have hpack := (Nat.le_add_right ..).trans space.orderPackets
    have hsing := (Nat.le_add_right ..).trans space.orderSingles
    exact post.source j hj (low.trans_le (hpack.trans (hsing.trans before)))
  · exact post.above j hj (room.trans high)

end Cube.TeamRowSources

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterArenaWordBounds
section
/-! # Word bounds for the row scan from the two allocated data bank sizes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowSources

open RoutingISA RoutingISA.OwnedStages Physical.Owned Tally

/-- Fitting the ends of the allocated packet and singleton banks also fits
the intermediate public key, digit and trial counters. The independent finite
cube selector/vertex alphabet and the power directory are bounded separately. -/
theorem bankRooms (row : OwnedRowSetup.Layout) (w n b h K s frame singleBase endAddr : ℕ)
    (alphabet : 0 < row.d) (bits : 0 < row.blocks*row.bc) (width : 0 < bankWidth n b h K s)
    (frameEnd : frame+112 ≤ row.bank) (headEnd : row.header+13 ≤ row.bank)
    (powerEnd : row.power+n+1 ≤ endAddr)
    (packetEnd : row.bank+(row.d*row.d)^(n+1)*2*row.blocks*bankWidth n b h K s ≤ singleBase)
    (singleEnd : singleBase+row.d^(n+1)*row.d^(n+1)*(row.blocks*row.bc) ≤ endAddr)
    (endFit : endAddr < 2^w) (finiteCube : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w) :
    PacketRoom row w n b h K s frame ∧ SingleRoom w n row.d (row.blocks*row.bc) frame singleBase := by
  let Z := row.d^(n+1)
  have Zpos : 0 < Z := pow_pos alphabet _
  have blockPos : 0 < row.blocks := Nat.pos_of_mul_pos_right bits
  have grow : row.d^n ≤ Z := by
    dsimp only [Z]; rw [pow_succ]; exact Nat.le_mul_of_pos_right _ alphabet
  have digit : row.d ≤ Z := by
    dsimp only [Z]; rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (pow_pos alphabet _)
  have key : Z*Z ≤ Z*Z*(row.blocks*row.bc) := Nat.le_mul_of_pos_right _ bits
  have len : row.blocks*row.bc ≤ Z*Z*(row.blocks*row.bc) := Nat.le_mul_of_pos_left _ (Nat.mul_pos Zpos Zpos)
  have keyFit : Z*Z < 2^w := key.trans_lt ((Nat.le_add_left _ singleBase).trans_lt (singleEnd.trans_lt endFit))
  have squares : row.d*row.d < 2^w := (Nat.mul_le_mul digit digit).trans_lt keyFit
  have endpoints : row.d^n*row.d^n < 2^w := (Nat.mul_le_mul grow grow).trans_lt keyFit
  have squarePos : 0 < row.d*row.d := Nat.mul_pos alphabet alphabet
  have packetCount : (row.d*row.d)^n*2*row.blocks ≤ (row.d*row.d)^(n+1)*2*row.blocks :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ squarePos))
  have cap := (Nat.le_add_left _ row.bank).trans packetEnd
  have trialBound := (packetCount.trans (Nat.le_mul_of_pos_right _ width)).trans cap
  have widthBound := (Nat.le_mul_of_pos_left (bankWidth n b h K s)
    (Nat.mul_pos (Nat.mul_pos (pow_pos squarePos _) (by decide)) blockPos)).trans cap
  have singleFit := singleEnd.trans_lt endFit
  have baseFit : singleBase < 2^w := (Nat.le_add_right _ _).trans_lt singleFit
  have bankFit : row.bank < 2^w := ((Nat.le_add_right _ _).trans packetEnd).trans_lt baseFit
  refine ⟨⟨⟨by omega,by omega,by omega,squares,endpoints,?_⟩,trialBound.trans_lt baseFit,finiteCube,
    widthBound.trans_lt baseFit,width,packetEnd.trans baseFit.le⟩,⟨by omega,keyFit.le,singleFit⟩⟩
  exact len.trans_lt ((Nat.le_add_left _ singleBase).trans_lt singleFit)

end Cube.TeamRowSources

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedPreparedDiagonal
section
/-! # Inputs of the actual diagonal team view

A diagonal role takes no shared bits. Every selected singleton value is a
private choice, stored in the real ordered label-pair rectangle. The outer
machine already supplied both identical symbols and both absolute cursors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowSources

open Physical Physical.Owned Scatter RoutingISA RoutingISA.OwnedStages VPVNP.BurstRAM Tally DiagonalResidueRAM
open Padding.Banks

variable {w n d blocks b h K s : ℕ} {A : Data n d blocks b h K s}
variable {l : TeamRowPrepare.Layout} {power vertexBase stop : ℕ} {pub : Arg → Word w} {original m : Memory w}

/-- Complete diagonal calling convention and prepared destinations from the actual outer prepare return. -/
structure DiagonalReady (A : Data n d blocks b h K s) (l : TeamRowPrepare.Layout) (power : ℕ)
    (g : Fin d) (pub : Arg → Word w) (r : Bank w) (m : Memory w) : Prop where
  /-- The grouping axis and both ordered endpoint registers. -/
  entry : Entry A.axis g g r
  /-- Actual cursor at the start of the diagonal's empty selector prefix. -/
  selector : r 36 = word w (l.view (key (g,g)))
  /-- Actual cursor at the start of the diagonal's empty crossing stream. -/
  crossing : r 37 = word w (l.crossing (key (g,g)))
  /-- Current header and alphabet powers. -/
  loaded : (rowLayout A l power).Loaded n (readings pub) (readings m)
  /-- Machine-word bounds of the common setup. -/
  fit : (rowLayout A l power).Fits w n (readings pub 0)
  /-- The genuine destination words and empty source prefix for every selected singleton. -/
  prepared : (A.single g g (l.view (key (g,g))) (l.crossing (key (g,g)))).PreparedRow (source l power n) m
  /-- Protected actual singleton frame operands. -/
  fields : (pub 0).val+56 ∈ source l power n ∧ (pub 0).val+88 ∈ source l power n
  /-- Product-label range read from the native frame. -/
  labels : readings m ((pub 0).val+56) = d^(n+1)
  /-- Absolute singleton destination base read from the native frame. -/
  bank : readings m ((pub 0).val+88) = A.singleBase
  /-- Fit of both the endpoint keys and their physical address intervals. -/
  room : SingleRoom w n d (blocks*(h*b)) (pub 0).val A.singleBase

/-- A diagonal role is prepared by the same concrete header and allocation as a strict
role. No incoming payload or table of per-row preparation certificates is necessary. -/
theorem diagonal_ready (seed : Seed A l power pub original) (space : Allocation A l power vertexBase stop w)
    (g : Fin d) (r : Bank w) (room : vertexBase ≤ stop) (same : ∀ j ∈ source l power n, m j = original j)
    (prep : TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m)) :
    DiagonalReady A l power g pub r m := by
  have current := seed.transfer same
  have fr : (pub 0).val = l.frame := seed.frame
  let q := key (g,g)
  let D := A.single g g (l.view q) (l.crossing q)
  have left : q/l.d = g.val := by rw [seed.alphabet]; exact (key_digits (g,g)).1
  have right : q%l.d = g.val := by rw [seed.alphabet]; exact (key_digits (g,g)).2
  have ready : D.PreparedRow (source l power n) m := by
    apply D.preparedRow_of_streams
    · change Resident (source l power n) m D.crossing (if g=g then [] else _)
      simp only [ite_true]
      exact Resident.nil ..
    · intro t _ j hj
      exact space.singleDest room (D.pair t).1 (D.pair t).2 hj
  have rs : (r 36).val = l.view q := prep.selectorCursor
  have rc : (r 37).val = l.crossing q := prep.crossingCursor
  refine ⟨⟨prep.zero,prep.one,prep.axis.trans seed.axis,?_,?_⟩,
    Fin.ext (rs.trans (word_val _ _ (rs ▸ (r 36).isLt)).symm),
    Fin.ext (rc.trans (word_val _ _ (rc ▸ (r 37).isLt)).symm),current.loaded,
    seed.frame ▸ space.packets.layout,ready,⟨fr ▸ primary (by decide),fr ▸ primary (by decide)⟩,
    fr ▸ current.labels,fr ▸ current.singles,fr ▸ space.singles⟩
  · apply prep.smaller.trans
    change min (q/l.d) (q%l.d) = _
    simp only [left,right,min_self]
  · apply prep.larger.trans
    change max (q/l.d) (q%l.d) = _
    simp only [left,right,max_self]

/-- The actual native diagonal role writes exactly its owned singleton words and retains all
protected frame, declared-row, owner and routed-view words for the next iteration. -/
theorem diagonal_scatter (g : Fin d) (r : Bank w) (mac : TeamOpcode.Macros w 8)
    (ready : DiagonalReady A l power g pub r m) :
    let q := key (g,g)
    let D := A.single g g (l.view q) (l.crossing q)
    Owned.TraceRun pub mac (diagonalSide n) r m (Owned.rowChoices D.selected D.localBits) (singleStageCost D)
      (fun t mt => Keeps r t ∧ t 36 = word w D.selector ∧ t 37 = word w (D.before m (singlePairTrials n d)).1 ∧
        mt = (D.before m (singlePairTrials n d)).2 ∧ ∀ j ∈ source l power n, mt j = m j) := by
  intro q D
  have run := singleStage_run pub mac (rowLayout A l power) D (source l power n) r m ready.entry
    ready.selector ready.crossing ready.loaded ready.fit ready.prepared ready.fields.1 ready.fields.2
    ready.labels ready.bank ready.room.frameFit ready.room.keys ready.room.allocation
  apply run.mono le_rfl
  rintro t mt ⟨keep,rs,rc,hm⟩
  exact ⟨keep,rs,rc,hm,fun j hj => (congrFun hm j).trans (D.before_source m ready.prepared _ j hj)⟩

end Cube.TeamRowSources

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CellTeamBitDelivery
section


/-! # Charging source bits to genuinely split physical delivery rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open scoped Classical

/-- One bit of a source field or of an emitted interval. -/
abbrev FieldBit {I : Type*} (width : I → ℕ) := (i : I) × Fin (width i)

/-- Source-bit positions inject into real receiving row offsets. A source is
allowed to span multiple rows, including two adjacent processor literals. -/
structure BitDelivery {I A C : Type*} (cell : I → C) (bits : I → ℕ) (recv : A → C) (width : A → ℕ) where
  /-- Actual target row and offset for every source-field bit. -/
  index : FieldBit bits ↪ FieldBit width
  /-- The physical recipient is the cell hosting that original source. -/
  route : ∀ x, recv (index x).1=cell x.1

private theorem bit_sum {I C : Type*} [Fintype I] (cell : I → C) (width : I → ℕ) (owner : C → ℕ) (team : ℕ) :
    assignedSum (fun x : FieldBit width => owner (cell x.1)) team (fun _ => 1) = assignedSum (owner ∘ cell) team width := by
  simp only [assignedSum,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : owner (cell i)=team <;> simp [h]

/-- Charge the team's selected source bits to the true sum of the corresponding
native delivery widths even when the physical rows split a field. -/
theorem BitDelivery.load_le {I A C : Type*} [Fintype I] [Fintype A] {cell : I → C} {bits : I → ℕ}
    {recv : A → C} {width : A → ℕ} (d : BitDelivery cell bits recv width) (owner : C → ℕ) (team : ℕ) :
    assignedSum (owner ∘ cell) team bits ≤ assignedSum (owner ∘ recv) team width := by
  rw [←bit_sum cell bits owner team,←bit_sum recv width owner team]
  exact assignedSum_subitems d.index (fun x : FieldBit bits => cell x.1) (fun x : FieldBit width => recv x.1)
    owner team (fun _ => 1) (fun _ => 1) d.route (fun _ => le_rfl)

/-- Equal-size one-copy entries at each selected cell can be charged bitwise. -/
theorem BitDelivery.ordinal_load {C A : Type*} [Fintype C] [Fintype A] {recv : A → C} {width : A → ℕ}
    (num : C → ℕ) (desc : ℕ) (d : BitDelivery (fun i : (c : C) × Fin (num c) => i.1) (fun _ => desc) recv width)
    (owner : C → ℕ) (team : ℕ) : desc*assignedSum owner team num ≤ assignedSum (owner ∘ recv) team width := by
  apply le_trans _ (d.load_le owner team)
  simp only [assignedSum,Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  by_cases h : owner c=team <;> simp [h,Nat.mul_comm]

end Cube.TeamRowClock

namespace Packing.Directory

open Cube.TeamRowClock

/-- A logical delivery row and a physical compact RAM row agree on the two fields
used in the load. The ordinal map allows the surrounding runtime to reserve
additional data rows alongside this source directory. -/
structure RowLocations {A C : Type*} (rows : List Row) (encode : C → ℕ) (recv : A → C) (width : A → ℕ) where
  /-- Where the positive-width rows occur in the installed native array. -/
  ordinal : Fin rows.length ↪ A
  /-- The first projected field is the true receiving cell number. -/
  cell : ∀ i, encode (recv (ordinal i))=(rows.get i).cell
  /-- The native stored width is precisely the compact row width. -/
  span : ∀ i, width (ordinal i)=(rows.get i).width

/-- A real compact row and offset, retaining its full processor/source coordinates. -/
abbrev Layout.RowBit (d : Layout) (pp lp : ℕ → ℕ × ℕ) :=
  FieldBit (fun i : Fin (d.directory pp lp).length => ((d.directory pp lp).get i).width)

theorem private_source {d : Layout} (pp lp : ℕ → ℕ × ℕ) (tail : 0<d.literal/2) (short : d.description≤d.literal/2)
    (x : FieldBit (fun _ : Fin d.entries => d.description)) :
    ∃ y : d.RowBit pp lp, let r := (d.directory pp lp).get y.1
      r.cell=(pp x.1).1 ∧ (r.team*d.processors+r.processor)*(d.literal/2)+
        (r.offset+y.2.val-(d.literal-d.literal/2)) = x.1.val*d.description+x.2.val := by
  obtain ⟨row,hr,j,hj,recv,_,source⟩ := d.private_delivered pp lp x.1 tail short x.2
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hr
  subst row
  exact ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,recv,source⟩

/-- The bit-addressed embedding for the actual two-piece private field format.
Distinct source bits have distinct returned row offsets by their original linear
processor-tail addresses. -/
noncomputable def Layout.privateBitDelivery {I A C : Type*} (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (cell : I → C) (entry : I ↪ Fin d.entries) (encode : C ↪ ℕ) (recv : A → C) (width : A → ℕ)
    (rows : RowLocations (d.directory pp lp) encode recv width)
    (placed : ∀ i, (pp (entry i)).1=encode (cell i)) (tail : 0<d.literal/2) (short : d.description≤d.literal/2) :
    BitDelivery cell (fun _ => d.description) recv width := by
  let get (x : FieldBit (fun _ : I => d.description)) :=
    (private_source pp lp tail short ⟨entry x.1,x.2⟩).choose
  let row (x : FieldBit (fun _ : I => d.description)) := (d.directory pp lp).get (get x).1
  let send (x : FieldBit (fun _ : I => d.description)) : FieldBit width :=
    ⟨rows.ordinal (get x).1,Fin.cast (rows.span (get x).1).symm (get x).2⟩
  have source (x : FieldBit (fun _ : I => d.description)) :
      (row x).cell=(pp (entry x.1)).1 ∧
      ((row x).team*d.processors+(row x).processor)*(d.literal/2)+
        ((row x).offset+(get x).2.val-(d.literal-d.literal/2)) = (entry x.1).val*d.description+x.2.val :=
    (private_source pp lp tail short ⟨entry x.1,x.2⟩).choose_spec
  refine ⟨⟨send,?_⟩,fun x => encode.injective ((rows.cell _).trans ((source x).1.trans (placed x.1)))⟩
  intro x y eq
  have index : (get x).1=(get y).1 := rows.ordinal.injective (congrArg Sigma.fst eq)
  have pos : (get x).2.val=(get y).2.val := congrArg (fun z : FieldBit width => z.2.val) eq
  have same : row x=row y := congrArg (d.directory pp lp).get index
  have key := (source x).2
  rw [same,pos,(source y).2] at key
  have quotient (z : FieldBit (fun _ : I => d.description)) :
      ((entry z.1).val*d.description+z.2.val)/d.description=(entry z.1).val := by
    rw [Nat.mul_comm (entry z.1).val,Nat.mul_add_div (Nat.zero_lt_of_lt z.2.isLt),Nat.div_eq_of_lt z.2.isLt,Nat.add_zero]
  have first := entry.injective (Fin.ext ((quotient y).symm.trans ((congrArg (·/d.description) key).trans (quotient x))))
  apply Sigma.ext first.symm
  apply heq_of_eq
  apply Fin.ext
  rw [first] at key
  omega

end Packing.Directory

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Compact.P084
section


-- ORIGINAL MODULE OAI.Fused.B0322x0
section


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCellTracePositive
section
/-! # Exact cardinality of field-only checker traces

The repeated field directory contains only gadget factors. Each signed factor
pass therefore pushes a literal false before the sign instruction. All
successful native residual tapes have positive sign. Hence the signed value
zero or one is their actual cardinality.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.Copied

open Crossing CellSparse CellMacro FieldDirectory

inductive PreservesSign : List Op → Prop where
  | nil : PreservesSign []
  | cons {o ops} (safe : o ≠ .sign) (tail : PreservesSign ops) : PreservesSign (o :: ops)
  | signFalse {ops} (tail : PreservesSign ops) : PreservesSign (.literal false :: .sign :: ops)

private theorem appendSafe {a b : List Op} (ha : PreservesSign a) (hb : PreservesSign b) : PreservesSign (a++b) := by
  induction ha with
  | nil => exact hb
  | cons safe _ ih => exact .cons safe ih
  | signFalse _ ih => exact .signFalse ih

private theorem flatSafe {A : Type*} (xs : List A) (f : A → List Op) (h : ∀ x ∈ xs, PreservesSign (f x)) :
    PreservesSign (xs.flatMap f) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact appendSafe (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem preserves {ops : List Op} (h : PreservesSign ops) (f : Flags) (v bs : List Bool) (sg : Bool)
    (run : (bs,sg) ∈ Compact.instructionTraces ops f v) : sg = f.minus := by
  induction h generalizing f v bs with
  | nil =>
    cases h : f.ok <;> simp [Compact.instructionTraces,budget,stream,FieldReplay.leaves,CellMacro.code,CellMacro.bank,CellMacro.negative,h] at run
    exact run.2
  | cons safe tail ih =>
    rename_i o ops
    by_cases h : o = .guess
    · subst o
      obtain ⟨bit,rest,_,hr⟩ := (Compact.guess ops f v bs sg).mp run
      exact ih _ _ _ hr
    · rw [Compact.deterministic o h] at run
      have hi := ih _ _ _ run
      cases o <;> first | exact hi | contradiction
  | signFalse tail ih =>
    rw [Compact.deterministic (.literal false) (by decide),Compact.deterministic .sign (by decide)] at run
    simpa [Op.effect] using ih _ _ _ run

def SafeStmt (s : Stmt) := ∀ e, PreservesSign (s.expand e)

theorem fixed (o : Op) (h : o ≠ .sign) : SafeStmt (.fixed o) := fun _ => .cons h .nil

theorem seq {a b : Stmt} (ha : SafeStmt a) (hb : SafeStmt b) : SafeStmt (.seq a b) :=
  fun e => appendSafe (ha e) (hb e)

theorem loop {s : Stmt} (n : NatExpr) (hs : SafeStmt s) : SafeStmt (.loop n s) :=
  fun e => flatSafe _ _ (fun i _ => hs (i::e))

theorem cond {s t : Stmt} (a b : NatExpr) (hs : SafeStmt s) (ht : SafeStmt t) : SafeStmt (.ifEq a b s t) := by
  intro e
  simp only [Stmt.expand]
  split <;> first | exact hs e | exact ht e

theorem list (xs : List Stmt) (h : ∀ s ∈ xs, SafeStmt s) : SafeStmt (sequence xs) := by
  intro e
  rw [expand_sequence]
  exact flatSafe _ _ (fun i hi => h i hi e)

private theorem emitSafe (t : Term) (depth : ℕ) : SafeStmt (t.emit depth) := by
  have flipSafe : SafeStmt flip := seq (fixed _ (by decide)) (fixed _ (by decide))
  induction t generalizing depth with
  | lit b => exact fixed _ (by intro h; cases h)
  | wire a => exact fun e => .cons (by intro h; cases h) .nil
  | paramBit a i => exact fun e => .cons (by intro h; cases h) .nil
  | not t ih => exact seq (ih depth) flipSafe
  | and a b ha hb =>
    exact seq (ha depth) (seq (hb (depth+1)) (seq (fixed _ (by decide)) (seq flipSafe (fun _ => .nil))))
  | or a b ha hb =>
    exact seq (ha depth) (seq flipSafe (seq (hb (depth+1)) (seq flipSafe (seq (fixed _ (by decide)) (fun _ => .nil)))))

theorem guardSafe (t : Term) : SafeStmt t.guard := seq (emitSafe t 0) (fixed _ (by decide))

theorem signFalseSafe : SafeStmt (Term.lit false).sign := fun _ => .signFalse .nil

theorem sweepSafe (body : FactorBody) (bs : List BoxBlock) (start : ℕ)
    (h : ∀ b ∈ bs, ∀ f ∈ b.factors, ∀ ix off copy, SafeStmt (body f ix off copy)) :
    SafeStmt (sweep body bs start) := by
  induction bs generalizing start with
  | nil => exact fun _ => .nil
  | cons b bs ih =>
    apply seq _ (ih _ (fun u hu => h u (List.mem_cons_of_mem _ hu)))
    apply loop
    apply list
    intro s hs
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
    exact h b List.mem_cons_self z.1 (List.fst_mem_of_mem_zipIdx hz) _ _ _

theorem totalsSafe (D : Directory) : SafeStmt D.countGuards := by
  apply seq (sweepSafe _ _ _ (fun _ _ f _ _ off _ => guardSafe _)) _
  apply list
  intro s hs
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hs
  apply seq (loop _ (fixed .guess (by decide))) _
  apply seq _ (loop _ (seq (fixed _ (by decide)) (seq (fixed _ (by decide)) (fixed _ (by decide)))))
  apply seq (loop _ (cond _ _ (guardSafe _) (guardSafe _))) _
  apply seq (sweepSafe _ _ _ (fun _ _ _ _ _ _ _ => loop _ (cond _ _ (guardSafe _) (guardSafe _)))) _
  exact loop _ (cond _ _ (guardSafe _) (guardSafe _))

variable {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network d P bits) {F : Type*} [Fintype F]

private theorem fieldSafe {copies w : ℕ} (sites : List N.Site) (table : N.Tables F) :
    SafeStmt (directory N sites table copies w).checkAssignment := by
  let D := directory N sites table copies w
  apply seq _ (seq _ (totalsSafe D))
  · exact seq (loop _ (loop _ (guardSafe _))) (seq (guardSafe _) (fun _ => .nil))
  · apply sweepSafe
    intro b hb f hf ix off copy
    change b ∈ [⟨0,copies,Fintype.card (Wire N),sites.map (FieldDirectory.factor N table)⟩] at hb
    obtain rfl := List.mem_singleton.mp hb
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hf
    exact seq (guardSafe _) signFalseSafe

/-- Every successfully consumed residual checker tape for the actual repeated
finite field directory has positive terminal sign. -/
theorem residual_positive {copies w : ℕ} (sites : List N.Site) (table : N.Tables F)
    (g : Fin (Copies.width N copies) → Bool) (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool)
    (tail : List Bool) (sg : Bool)
    (run : (tail,sg) ∈ Compact.assignmentTails (directory N sites table copies w) [] (List.ofFn g) (external x c)) :
    sg = false := preserves (fieldSafe N sites table []) ⟨true,false⟩ _ tail sg run

/-- The number of residual tapes is exactly the integer entry. Thus the
physical checker has no cancelling or multiplicity-bearing auxiliary choices. -/
theorem residual_card {copies w : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (y x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    let traces := Compact.assignmentTails (directory N sites table copies w) []
      (List.ofFn (guessedEquiv N copies (a,y))) (external x c)
    (traces.card : ℤ) = if y = x then (Copies.directory N sites table copies w).weight
      (Copies.bank N a x (Copies.claimBits w c)) else 0 := by
  intro traces
  rw [← residual_sum N sites table a y x c]
  change (traces.card : ℤ) = ∑ p ∈ traces, TeamTape.haltWeight true p.2
  calc (traces.card : ℤ) = ∑ _ ∈ traces, (1 : ℤ) := by simp
       _ = _ := by
         apply Finset.sum_congr rfl
         rintro ⟨tail,sg⟩ h
         rw [residual_positive N sites table _ x c tail sg h]
         rfl

end FiniteDiagonal.CellTrace.Copied

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCellTraceUnique
section
/-! # Unique returning native field-cell choices and scalar product

For every interior assignment, the returning typed validator has one genuine
private residual tape and one joint count report. The bit-major scalar burst
on this report returns exactly the product of all original local entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.Copied

open Crossing CellSparse CellMacro FieldDirectory RoutingISA RoutingISA.CompactMachine
open scoped Classical BigOperators


variable {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network d P bits) {F : Type*} [Fintype F]

/-- The charged clock of the actual typed private generator, decoder,
interpreter and burst load. -/
def FitsClock (D : Directory) (w n k : ℕ) (ext : List Bool) : Prop :=
  let ops := (withExternal ext (D.program k)).expand []
  2*(3*((CompactFrame.pack w (Packet.input D k ext)).length*w)+
    CompactPacket.generationCost 8 (Packet.bits D k) ext (D.program k) (CellPrivate.translateClock D k)+
    (2*(stream ops).length+1)+budget ops) ≤ n^25

/-- Actual membership of a prefixed returning choice tape in the fixed typed
cell macro, with the indicated terminal sign. -/
def Accepted {k : ℕ} (D : Directory) (w n : ℕ) (g : Fin k → Bool) (ext tail : List Bool) (sg : Bool) : Prop :=
  ((List.ofFn g).reverse ++ tail,TeamPrivateCall.sign (some sg)) ∈
    choices (CompactPacket.driver CellPrivate.translate 8 3) n (CompactFrame.pack w (Packet.input D k ext))

private theorem widths {copies w : ℕ} (sites : List N.Site) (table : N.Tables F) :
    (directory N sites table copies w).ProfileWidths := by
  simp [Directory.ProfileWidths,directory,Copies.directory,Record.ProfileWidthOK]

/-- Check the actual count word for every scalar ID, across all copies. -/
def CorrectReport {copies w : ℕ} (sites : List N.Site) (table : N.Tables F) (a : Fin copies → N.Assignment)
    (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) : Prop :=
  countsValid (Copies.bank N a x (Copies.claimBits w c)) (Copies.directory N sites table copies w).reportedCounts
    ((Copies.ids N sites table a x).map fun j => (false,some j))

private theorem entry {copies w : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    (Copies.directory N sites table copies w).weight (Copies.bank N a x (Copies.claimBits w c)) =
      if CorrectReport N sites table a x c then 1 else 0 := by
  let D := Copies.directory N sites table copies w
  let b := Copies.bank N a x (Copies.claimBits w c)
  have hr : ∀ r ∈ D.records, r.Valid D.boxes b := by simp [D,Copies.directory,Record.Valid]
  rw [Directory.weight,Copies.observations]
  change (if (∀ r ∈ D.records, r.Valid D.boxes b) ∧ CorrectReport N sites table a x c then _ else 0) = _
  simp only [and_iff_right hr,(idFacts _).2,Bool.false_eq_true,ite_false]

/-- A complete per-report classification of the true physical native outcomes.
An aligned wire prefix and correct report have a single returning tape, with
positive sign. Every other prefix/report pair has no returning tape. -/
theorem classify {copies width w n : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (y x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin width → Bool)
    (hw : 0 < w) (time : FitsClock (directory N sites table copies width) w n (Copies.width N copies) (external x c)) :
    let D := directory N sites table copies width
    let g := guessedEquiv N copies (a,y)
    let ext := external x c
    if y = x ∧ CorrectReport N sites table a x c then
      ∃! p : List Bool × Bool, Accepted D w n g ext p.1 p.2 ∧ p.2 = false
    else ∀ tail sg, ¬ Accepted D w n g ext tail sg := by
  intro D g ext
  let T := Compact.assignmentTails D [] (List.ofFn g) ext
  have iffMem (p : List Bool × Bool) : Accepted D w n g ext p.1 p.2 ↔ p ∈ T :=
    Compact.typed_native_assignment D _ ext hw (widths N sites table) time g p.1 p.2
  have count := residual_card N sites table a y x c
  change (T.card : ℤ) = _ at count
  rw [entry] at count
  split
  · rename_i good
    rw [ite_eq_left good.1,ite_eq_left good.2] at count
    have one : T.card = 1 := by exact_mod_cast count
    obtain ⟨p,hp⟩ := Finset.card_eq_one.mp one
    have hmem : p ∈ T := hp ▸ Finset.mem_singleton_self _
    refine ⟨p,⟨(iffMem p).mpr hmem,residual_positive N sites table g x c p.1 p.2 hmem⟩,?_⟩
    intro u hu
    simpa only [hp,Finset.mem_singleton] using (iffMem u).mp hu.1
  · rename_i bad
    have empty : T = ∅ := by
      apply Finset.card_eq_zero.mp
      by_cases hy : y = x
      · rw [ite_eq_left hy,ite_eq_right (fun h => bad ⟨hy,h⟩)] at count
        exact_mod_cast count
      · rw [ite_eq_right hy] at count
        exact_mod_cast count
    intro tail sg ha
    have h := (iffMem (tail,sg)).mp ha
    simp [empty] at h

/-- For each fixed true wire assignment there is precisely one joint count
report and one genuine auxiliary native tape. The scalar macro reads the
same report bits and returns the original product on every actual fetched event. -/
theorem unique_native {copies width w n : ℕ} [Field F] (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (hw : 0 < w) (fits : copies*sites.length < 2^width)
    (time : ∀ c : Fin (Fintype.card F) → Fin width → Bool,
      FitsClock (directory N sites table copies width) w n (Copies.width N copies) (external x c)) :
    let D := directory N sites table copies width
    let g := guessedEquiv N copies (a,x)
    ∃! pair : (Fin (Fintype.card F) → Fin width → Bool) × List Bool,
      Accepted D w n g (external x pair.1) pair.2 false ∧
      ∀ (ev : TeamRAM.Event w) fuel, 2*((2*Fintype.card F+1)*width+2) ≤ fuel →
        ev.old = CompactFrame.pack w (reportBits pair.1) →
        ∀ z : F, FieldProcessor.returned (Burst.macroFor (Fintype.equivFin F).symm)
          (terminalOutput Burst.result) fuel ev = some z ↔
          ev.choices = [] ∧ z = ∏ i : Fin copies, (sites.map (N.read table (a i) (x i))).prod := by
  intro D g
  obtain ⟨c,hc,uc⟩ := unique_report_native N sites table a x hw fits
  have good : CorrectReport N sites table a x c := hc.1
  have cl := classify N sites table a x x c hw (time c)
  rw [ite_eq_left (And.intro rfl good)] at cl
  obtain ⟨⟨tail,sg⟩,ht,ut⟩ := cl
  obtain rfl : sg = false := ht.2
  refine ⟨(c,tail),⟨ht.1,hc.2⟩,?_⟩
  rintro ⟨c',tail'⟩ h
  have good' : CorrectReport N sites table a x c' := by
    by_contra hn
    have absent := classify N sites table a x x c' hw (time c')
    rw [ite_eq_right (fun hg => hn hg.2)] at absent
    exact absent tail' false h.1
  have ce : c' = c := uc c' ⟨good',h.2⟩
  subst c'
  exact congrArg (fun p : List Bool × Bool => (c,p.1)) (ut (tail',false) ⟨h.1,rfl⟩)

end FiniteDiagonal.CellTrace.Copied

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteDiagonalCellTraceUnsigned
section


/-! # Positive native auxiliary tapes for arbitrary unsigned sparse directories

Truth-table guards, unary tests, field gadget factors, repeated equalities and
profile constraints all preserve the sign of individual traces. This applies
to packed bottom boxes with zero padding and to inherited public guards.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace

open CellSparse CellMacro Copied


/-- A stored factor has no signed entry table. -/
abbrev UnsignedFactor := Factor.SignFree

/-- Every stored factor in the directory preserves the sign of a passing trace. -/
abbrev UnsignedDirectory := Directory.SignFree

private theorem profileSafe (copies : ℕ) (selector : CellSparse.Port) (w : ℕ) (hist : List ℕ) (routes : List Route) :
    SafeStmt (profileRow copies selector w hist routes) := by
  apply seq (loop _ (fixed .guess (by decide))) _
  apply seq _ (loop _ (seq (fixed _ (by decide)) (seq (fixed _ (by decide)) (fixed _ (by decide)))))
  apply seq (loop _ (guardSafe _)) _
  apply seq
  · apply list
    intro s hs
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hs
    exact seq (seq (loop _ (cond _ _ (guardSafe _) (guardSafe _)))
      (loop _ (loop _ (cond _ _ (guardSafe _) (guardSafe _))))) (guardSafe _)
  · apply list
    intro s hs
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hs
    exact seq (guardSafe _) (loop _ (loop _ (loop _ (guardSafe _))))

private theorem recordSafe (boxes : List (List Factor)) (r : Record) : SafeStmt (recordGuard boxes r) := by
  cases r with
  | zero | equal => exact loop _ (loop _ (guardSafe _))
  | box => exact guardSafe _
  | profile c s w h rs => exact profileSafe c s w h rs

private theorem safeFields (D : Directory) (h : UnsignedDirectory D) : SafeStmt D.checkAssignment := by
  apply seq _ (seq _ (totalsSafe D))
  · apply list
    intro s hs
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hs
    exact recordSafe _ _
  · apply sweepSafe
    intro b hb f hf ix off copy
    obtain ⟨r,hr,hb'⟩ := List.mem_filterMap.mp hb
    cases r with
    | zero | equal | profile => contradiction
    | box id base count stride =>
      obtain rfl := Option.some.inj hb'
      change f ∈ D.boxes.getD id [] at hf
      rw [List.getD_eq_getElem?_getD] at hf
      cases pick : D.boxes[id]? with
      | none => simp [pick] at hf
      | some box =>
        simp only [pick,Option.getD_some] at hf
        have safe := h box (List.mem_of_getElem? pick) f hf
        cases f with
        | sign => exact safe.elim
        | truth | gadget | unary => exact seq (guardSafe _) signFalseSafe

/-- No signed auxiliary cancellation is possible in the real bytecode traces
of an unsigned sparse field directory, including all profile and subtotal rows. -/
theorem unsigned_positive (D : Directory) (h : UnsignedDirectory D) (e : List ℕ) (wires ext tail : List Bool) (sg : Bool)
    (run : (tail,sg) ∈ Compact.assignmentTails D e wires ext) : sg = false :=
  preserves (safeFields D h e) ⟨true,false⟩ _ _ _ run

/-- Exact unsigned native tape count at a fixed initial wire assignment. -/
theorem unsigned_card (D : Directory) (h : UnsignedDirectory D) (e : List ℕ) (wires ext : List Bool) :
    ((Compact.assignmentTails D e wires ext).card : ℤ) = D.weight (lookup (wires ++ ext)) := by
  rw [← Compact.assignmentTails_sum D e wires ext]
  let T := Compact.assignmentTails D e wires ext
  change (T.card : ℤ) = ∑ p ∈ T, TeamTape.haltWeight true p.2
  calc (T.card : ℤ) = ∑ _ ∈ T, (1 : ℤ) := by simp
       _ = _ := by
         apply Finset.sum_congr rfl
         rintro ⟨tail,sg⟩ ht
         rw [unsigned_positive D h e wires ext tail sg ht]
         rfl

end FiniteDiagonal.CellTrace

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CellTeamExteriorCharge
section


/-! # The total exterior-bank width of the cells on one native team

Only crossing cables and attached ports enter the canonical supplied bank.
A crossing cable contributes its width to each owned endpoint. Each directed
label bin has its actual rounded slot capacity. Port fields form a subset of
the scheduled deliveries, so their true widths use the same checked team limit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical Crossing Packing.CellAddresses
open HostScatter (ends_le_raw twoEnds)

open scoped Classical

private theorem fiber_eq {I : Type*} [Fintype I] (p : I → Prop) [DecidablePred p] (size : I → ℕ) :
    (∑ i : {i // p i}, size i.val) = ∑ i, if p i then size i else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun _ => by simp) _).symm

private theorem assigned_add {I : Type*} [Fintype I] (owner : I → ℕ) (team : ℕ) (x y : I → ℕ) :
    assignedSum owner team (fun i => x i+y i)=assignedSum owner team x + assignedSum owner team y := by
  unfold assignedSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

private theorem assigned_congr {I : Type*} [Fintype I] (owner : I → ℕ) (team : ℕ) (x y : I → ℕ)
    (eq : ∀ i, x i=y i) : assignedSum owner team x=assignedSum owner team y := by rw [funext eq]

/-- Split every owned cell's actual bank into its two endpoint roles and its supplied ports. -/
theorem supplied_eq {z : ℕ} {P : Type*} {C : Type} [Fintype P] [Fintype C] {bits : P → ℕ}
    (N : Network z P bits) (cell : N.Site → C) (owner : C → ℕ) (team : ℕ) :
    assignedSum owner team (fun c => suppliedSize N cell c) =
      assignedSum (owner ∘ crossSrc N cell) team (crossWidth N cell) +
      assignedSum (owner ∘ crossDst N cell) team (crossWidth N cell) +
      assignedSum (owner ∘ cell ∘ N.attach) team bits := by
  classical
  let src := crossSrc N cell
  let dst := crossDst N cell
  let w := crossWidth N cell
  let port := cell ∘ N.attach
  let S (c : C) := ∑ e : {e // src e=c}, w e.val
  let T (c : C) := ∑ e : {e // dst e=c}, w e.val
  let B (c : C) := ∑ p : {p // port p=c}, bits p.val
  have per (c : C) : suppliedSize N cell c = S c+T c+B c := by
    rw [suppliedSize,Fintype.sum_sum_type]
    apply congrArg (·+B c)
    change (∑ e : {e // src e=c ∨ dst e=c}, w e.val) = _+_
    dsimp only [S,T]
    rw [fiber_eq,fiber_eq,fiber_eq,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    have diff : src e ≠ dst e := e.property
    by_cases hs : src e=c <;> by_cases hd : dst e=c <;> simp_all
  rw [assigned_congr owner team _ _ per,assigned_add,assigned_add]
  exact congrArg₂ Nat.add (congrArg₂ Nat.add (assignedSum_fibers src owner team w) (assignedSum_fibers dst owner team w))
    (assignedSum_fibers port owner team bits)

theorem incidence {n d m : ℕ} (S : ℕ) (axis : Fin (n+1))
    (pair : Fin m → Label (n+1) d × Label (n+1) d) (w : Fin m → ℕ) (owner : Fin d → ℕ) (team : ℕ)
    (cap : ∀ p, load pair w p ≤ S) :
    assignedSum (fun e => owner ((pair e).1 axis)) team w + assignedSum (fun e => owner ((pair e).2 axis)) team w ≤
      2 * ownedRaw owner team S axis := by
  classical
  let left (e : Fin m) := (pair e).1 axis
  let right (e : Fin m) := (pair e).2 axis
  change assignedSum (owner ∘ left) team w + assignedSum (owner ∘ right) team w ≤ _
  rw [← assignedSum_fibers left owner team w,← assignedSum_fibers right owner team w,← assigned_add,
    assignedSum,ownedRaw,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  by_cases yes : owner u=team
  · simp only [yes,ite_true,fiber_eq,← Finset.sum_add_distrib]
    apply le_trans _ (ends_le_raw axis u pair w S cap)
    apply Finset.sum_le_sum
    intro e _
    by_cases hl : (pair e).1 axis = u <;> by_cases hr : (pair e).2 axis = u <;>
      simp [left,right,twoEnds,hl,hr]
    omega
  · simp [yes]

variable {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
variable {n blocks b K h : ℕ} {D : LengthDeclaration n g.groups}
variable {A : Type*} [Fintype A] {label : Fin g.cells → Label (n+1) g.groups}
variable {recv : A → Fin g.cells} {incoming : A → ℕ}

/-- Canonical supplied words over all assigned cells fit the per-team exterior
bound, directly from the actual checked loads, packed bin capacities and real
port-delivery intervals. -/
theorem supplied_le {z m : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network z P bits) (cell : N.Site → Fin g.cells) (ord : N.CrossingEdge cell ≃ Fin m)
    (result : GroupWeights.ScheduleResult g teams orig mem)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (X : ℕ) (pass : TeamNative.unscale (mem (teams.totals+team.val)) ≤ (X:ℚ)/256)
    (capacity : ∀ pair, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) pair ≤ blocks*(h*b))
    (portDelivery : BitDelivery (cell ∘ N.attach) bits recv incoming) :
    let owner := fun u : Fin g.groups => mem (teams.owners+u.val)
    assignedSum (fun c => owner (label c D.1)) team.val (fun c => suppliedSize N cell c) ≤ 2*(1000000*X/256)+X := by
  intro owner
  let who (c : Fin g.cells) := owner (label c D.1)
  let pair := cablePair ord (crossSrc N cell) (crossDst N cell) label
  let w := crossWidth N cell
  have edge (ft : Fintype (N.CrossingEdge cell)) (endPoint : N.CrossingEdge cell → Fin g.cells) :
      @assignedSum (N.CrossingEdge cell) ft (who ∘ endPoint) team.val w = assignedSum (who ∘ endPoint ∘ ord.symm) team.val (w ∘ ord.symm) := by
    let : Fintype (N.CrossingEdge cell) := ft
    exact (ord.symm.sum_comp (fun e => if who (endPoint e)=team.val then w e else 0)).symm
  have inc := incidence (blocks*(h*b)) D.1 pair (w ∘ ord.symm) owner team.val capacity
  change assignedSum who team.val (fun c => suppliedSize N cell c) ≤ _
  rw [supplied_eq]
  rw [edge _ (crossSrc N cell),edge _ (crossDst N cell)]
  have ⟨del,raw⟩ := assigned_input_bounds result image team X pass
  exact Nat.add_le_add (inc.trans (Nat.mul_le_mul_left 2 raw))
    ((portDelivery.load_le who team.val).trans del)

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0365
section


-- SOURCE OAI.Computability.BorderVNP.CellTeamReportCharge
section
/-! # The sizes of the true supplemental cell reports in Section 11

There is one equality record per listed position in a delivered bottom-bundle
description and one padding row. Repetition enters the use-bit bank through
actual original power occurrences. Each count bit already has its own public
address word in the geometry packet.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Cube.TeamRowClock RoutingISA CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open Packing.BottomReports
open scoped Classical

/-- The exact ordered list of supplemental records produced by the original-bundle
loop. Each successive bundle reads the updated private-use cursor. -/
def bindingRows : List ReportBundle → LocalReportCursor → List Record
  | [],_ => []
  | b::bs,q => b.rows q ++ bindingRows bs (q.advance b)

/-- The native row writer emits nine public words per actual listed position and
six for the one bundle padding row, with no repetition of that row stream. -/
theorem binding_words (bs : List ReportBundle) (q : LocalReportCursor) :
    ((bindingRows bs q).flatMap record).length = (bs.map fun b => 9*b.positions.length+6).sum := by
  induction bs generalizing q with
  | nil => rfl
  | cons b bs ih =>
    rw [bindingRows,List.flatMap_append,List.length_append,ih,List.map_cons,List.sum_cons]
    congr 1
    rw [ReportBundle.rows,List.flatMap_append,List.length_append,Writer.Frame.rows_words_length]
    rfl

/-- Reading a genuine sidecar controls its marked position count even if a bundle
has zero expanded copies. -/
theorem ReportBundle.Input.marked_le {w desc p : ℕ} {l : ReportLayout} {b : ReportBundle}
    {q : LocalReportCursor} {m : ℕ → ℕ} (data : b.Input (w:=w) l q p desc m) :
    b.positions.length ≤ desc := by
  have room := data.descriptionRoom
  rw [TallySidecar.bits_length] at room
  by_cases h : l.fieldWidth = 0
  · have f := data.values b.positions.length (by simp [TallySidecar.fields])
    rw [h] at f
    omega
  · have hc := Nat.le_mul_of_pos_left (1+3*b.positions.length) (show 0 < l.fieldWidth by omega)
    omega

/-- The supplemental word count can be charged to the original delivered string
once per bottom bundle. The bound also covers an empty marked-position list. -/
theorem binding_words_le {w desc : ℕ} (l : ReportLayout) (bs : List ReportBundle)
    (q : LocalReportCursor) (p : ℕ) (m : ℕ → ℕ) (input : bundleInputs w l desc bs q p m) :
    ((bindingRows bs q).flatMap record).length ≤ 9*(desc+1)*bs.length := by
  rw [binding_words]
  induction bs generalizing q p m with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨h,rest⟩ := input
    have bound := h.marked_le
    have tail := ih _ _ _ rest
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.mul_succ (9*(desc+1))]
    exact Nat.add_le_add (by omega : 9*b.positions.length+6 ≤ 9*(desc+1)) tail |>.trans_eq (Nat.add_comm ..)

/-- The genuine one-copy count vectors' digit addresses are already public
words in the cell packet, independently of its other records and hidden boxes. -/
theorem count_digits_le_public {Site : Type} (p : Placed Site) :
    (p.reports.map List.length).sum ≤ (p.parts.flatMap Part.publicBuffer).length := by
  have bound (rs : List (List ℕ)) : (rs.map List.length).sum ≤ (fieldList vector rs).length := by
    induction rs with
    | nil => simp [fieldList]
    | cons r rs ih =>
      simp only [fieldList,List.flatMap_cons,List.length_cons,List.length_append,vector,List.map_cons,List.sum_cons] at ih ⊢
      omega
  have h := bound p.reports
  simp only [Placed.parts,plan,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,Part.publicBuffer,
    List.length_append,List.length_cons,List.length_nil,List.append_nil]
  omega

/-- True report-use bits of a group of bundles, indexed by their physical bundle
ordinal and the position/copy ordinal consumed by its native writer. -/
abbrev UsePositions (bs : List ReportBundle) := (j : Fin bs.length) × Fin bs[j.val].useCount

/-- Counting these actual occurrence indices gives exactly the allocated use-bit width. -/
theorem use_card (bs : List ReportBundle) :
    Fintype.card (UsePositions bs) = (bs.map ReportBundle.useCount).sum := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,←List.sum_ofFn]
  rw [List.ofFn_getElem_eq_map bs ReportBundle.useCount]

/-- A distinct original power slot pays each checked per-copy use bit. This
bound includes all batches, parameters and binary places in their original order. -/
theorem owned_use_le {C T H B : ℕ} (owner : Fin C → ℕ) (team : ℕ) (bs : Fin C → List ReportBundle)
    (original : ((c : {c : Fin C // owner c=team}) × UsePositions (bs c.val)) ↪
      Diagonal.CellEntries.PowerSlot (Fin T) (Fin H) B) :
    assignedSum owner team (fun c => ((bs c).map ReportBundle.useCount).sum) ≤ T*(H*B) := by
  have card := Fintype.card_le_of_injective original original.injective
  rw [Fintype.card_sigma] at card
  simp only [use_card,Diagonal.CellEntries.PowerSlot,Fintype.card_prod,Fintype.card_fin] at card
  change ∑ c : Fin C, (if owner c=team then ((bs c).map ReportBundle.useCount).sum else 0) ≤ _
  rw [←Finset.sum_filter,Finset.sum_subtype (p:=fun c => owner c=team) _ (fun _ => by simp) _]
  exact card

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReports
section
/-! # Preparing scalar report tails at the owned cells of a finite field team

The geometry packet carries the bit-major subtotal address vectors. This
stage fills their chronological bit values in the supplied cell bank, publishes
the real tail lengths and clears the two supplemental-record counters. The
subsequent typed task builder and packet splice use these physical words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open RoutingISA DiagonalResidueRAM DiagonalTallyCellReports

namespace Reports

/-- The six-word owned-cell header table and its physical count come from
the control-row producer. Control words 27 and 22 hold the scalar alphabet
size and common count width. Words 14 and 7 point to the counters and tails. -/
def setup : Code := .block [
  readFrame 2 60 61 92, readControl 0 17, readFrame 1 60 61 90,
  .constant 60 6, .binary .mul 1 1 60, .binary .add 1 0 1,
  readControl 10 27, readControl 11 22, readControl 13 14, readControl 14 7]

/-- Read the owned global cell ordinal, physical supplied base and canonical
length. Advance the row cursor past the remaining three fields. -/
def beginCell : Code := .block [
  .constant 63 1, consume 0 7, consume 0 22, consume 0 4,
  .constant 60 3, .binary .add 0 0 60, .binary .add 22 22 4,
  .binary .mul 18 10 11]

/-- Publish the exact number of supplied scalar bits and both zero counters
for the supplement splice. There are no weighted-unary operands in this stage. -/
def publish : Code := .block [
  .binary .add 60 14 7, .store 60 18,
  .constant 61 2, .binary .mul 60 7 61, .binary .add 60 13 60,
  .constant 61 0, .store 60 61, .binary .add 60 60 63, .store 60 61]

/-- A fresh binary guess at every bit-major scalar position. -/
def cell : Code := .block [beginCell,publish,guessReports]

/-- The corresponding concrete address vectors in the geometry's report
metadata. Each list is the little-endian word for one scalar. -/
def fields (base scalars digits : ℕ) : List (List ℕ) :=
  List.ofFn fun v : Fin scalars => List.ofFn fun i : Fin digits => base + (finProdFinEquiv (i,v)).val

/-- The actual scalar address in a single geometry report word. -/
theorem fields_at (base scalars digits : ℕ) (v : Fin scalars) (i : Fin digits) :
    ((fields base scalars digits)[v.val]'(by simp [fields]))[i.val]'(by simp [fields]) =
      base + i.val*scalars + v.val := by
  simp [fields,Nat.mul_comm]
  omega

end Reports

/-- Parameter-free report preparation over the actual owned six-word rows.
The scalar count and digit width come from the public frame. -/
def prepareReports : Code := .seq Reports.setup (.whileLt 0 1 Reports.cell)

end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsRun
section
/-! # Native register and memory transitions of finite scalar report preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyCellReports
open TeamRAM

/-- Public pointers and uniform field alphabet/word width for this team. -/
structure Layout where
  /-- Address of the team frame. -/
  frame : ℕ
  /-- Pointer stored in frame word 92. -/
  control : ℕ
  /-- Beginning of the compact six-word owned-cell directory. -/
  headers : ℕ
  /-- Beginning of the two-word supplemental counters per global cell. -/
  counters : ℕ
  /-- Table of appended bit lengths by global cell ordinal. -/
  tails : ℕ
  /-- Number of scalar labels in the fixed finite field alphabet. -/
  scalars : ℕ
  /-- Number of little-endian bits reported per scalar. -/
  digits : ℕ

/-- The setup reads these actual frame words, including the true owned count
published before report preparation. -/
def Layout.Seed (l : Layout) (owned : ℕ) (m : ℕ → ℕ) : Prop :=
  m (l.frame+92)=l.control ∧ m (l.frame+90)=owned ∧ m (l.control+17)=l.headers ∧
  m (l.control+27)=l.scalars ∧ m (l.control+22)=l.digits ∧ m (l.control+14)=l.counters ∧
  m (l.control+7)=l.tails

/-- Registers retained across all subsequent cells and report guesses. -/
def Layout.Loaded (l : Layout) (r : Reg → ℕ) : Prop :=
  r 10=l.scalars ∧ r 11=l.digits ∧ r 13=l.counters ∧ r 14=l.tails

/-- Physical setup of the row loop. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (owned : ℕ) (ptr : (pub 0).val=l.frame) (seed : l.Seed owned (readings m))
    (frame : l.frame+92 < 2^w) (control : l.control+27 < 2^w) (room : l.headers+6*owned < 2^w) :
    ∃ es t, Runs pub mac setup s m es t m ∧ TraceOK es [] es.length ∧ traceCost es ≤ setup.slots ∧
      l.Loaded (readings t) ∧ (t 0).val=l.headers ∧ (t 1).val=l.headers+6*owned := by
  obtain ⟨hc,ho,hh,hs,hd,hct,ht⟩ := seed
  simp only [readings] at hc ho hh hs hd hct ht
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [setup,readControl,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,addressOp,readings,ptr,hc,ho,hh]
    omega
  obtain ⟨es,t,run,cost,st⟩ := setup.runReadOnly pub mac m s safe
  have quiet := run.unsigned_events (by decide : setup.unsigned=true)
  have trace : TraceOK es [] es.length :=
    ⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (quiet e he).1,fun e he => (quiet e he).2⟩
  refine ⟨es,t,run,trace,cost,?_⟩
  change l.Loaded (readings t) ∧ readings t 0=_ ∧ readings t 1=_
  rw [st]
  simp (config := {decide := true}) [setup,readControl,readFrame,Code.block,Code.evalNat,Function.update,
    addressOp,readings,ptr,hc,ho,hh,hs,hd,hct,ht,Layout.Loaded,Nat.mul_comm 6]

/-- The three header fields read by this stage and the bits chosen at this row. -/
structure Row where
  /-- Global cell ordinal in the current compact header. -/
  number : ℕ
  /-- Physical beginning of this cell’s supplied bit array. -/
  base : ℕ
  /-- Length of the already delivered boundary before the reports. -/
  canonical : ℕ
  /-- Actual fresh report bits in chronological order. -/
  bits : List Bool

/-- Start of the actual reported-bit interval in the supplied bank. -/
def Row.start (r : Row) := r.base+r.canonical

/-- Only the first three words of the six-word public header are read. -/
def Row.Stored (r : Row) (p : ℕ) (m : ℕ → ℕ) : Prop := m p=r.number ∧ m (p+1)=r.base ∧ m (p+2)=r.canonical

/-- All scratch arithmetic and addressed words of a single row are in the machine range. -/
def Row.Fits (r : Row) (l : Layout) (w p : ℕ) : Prop :=
  p+6 < 2^w ∧ r.start+r.bits.length < 2^w ∧ l.counters+2*r.number+1 < 2^w ∧
  l.tails+r.number < 2^w ∧ r.bits.length=l.scalars*l.digits

/-- Exact values stored before the fresh scalar bits. -/
def Row.counters (r : Row) (l : Layout) (m : ℕ → ℕ) :=
  Function.update (Function.update (Function.update m (l.tails+r.number) r.bits.length)
    (l.counters+2*r.number) 0) (l.counters+2*r.number+1) 0

/-- Full output image for one owned cell. -/
def Row.image (r : Row) (l : Layout) (m : ℕ → ℕ) :=
  Packing.BottomReports.Writer.write (r.counters l m) r.start (r.bits.map Bool.toNat)

/-- Native evaluation of the whole deterministic header and counter fragment. -/
private theorem prefix_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (r : Row) (p : ℕ) (ptr : (s 0).val=p) (loaded : l.Loaded (readings s))
    (stored : r.Stored p (readings m)) (fit : r.Fits l w p) :
    let headCode := Code.seq beginCell publish
    ∃ es t mt, Runs pub mac headCode s m es t mt ∧ TraceOK es [] headCode.slots ∧ traceCost es=headCode.slots ∧
      readings mt=r.counters l (readings m) ∧ (t 0).val=p+6 ∧ (t 18).val=r.bits.length ∧ (t 22).val=r.start := by
  intro headCode
  let z := NatState.ofWords s m
  obtain ⟨hf,hd,hc,ht⟩ := loaded
  obtain ⟨hn,hb,hs⟩ := stored
  obtain ⟨ph,space,counter,tail,length⟩ := fit
  change z.reg 0=p at ptr
  change z.reg 10=l.scalars at hf
  change z.reg 11=l.digits at hd
  change z.reg 13=l.counters at hc
  change z.reg 14=l.tails at ht
  change z.mem p=r.number at hn
  change z.mem (p+1)=r.base at hb
  change z.mem (p+2)=r.canonical at hs
  dsimp only [Row.start] at space
  have wpos : w ≠ 0 := by rintro rfl; simp at ph
  have safe : headCode.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [headCode,beginCell,publish,consume,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,Function.update,ptr,hf,hd,hc,ht,hn,hb,hs,
      Nat.add_assoc,Nat.mul_comm r.number 2]
    omega
  obtain ⟨es,t,mt,run,_,state⟩ := headCode.runFixed pub mac s m safe
  change NatState.ofWords t mt=headCode.fixedEval (readings pub) z at state
  have trace : TraceOK es [] headCode.slots := by
    obtain ⟨rfl,_,_⟩ := run.unique_of_deterministic (by decide) (effect_runs pub mac false s m headCode (by decide))
    simp [headCode,beginCell,publish,consume,Code.block,effect,TraceOK,tick,Code.slots]
  refine ⟨es,t,mt,run,trace,(plain_return headCode (by decide) run).1.trans trace.1,?_⟩
  change (NatState.ofWords t mt).mem=_ ∧ (NatState.ofWords t mt).reg 0=_ ∧ (NatState.ofWords t mt).reg 18=_ ∧
    (NatState.ofWords t mt).reg 22=_
  rw [state]
  simp (config := {decide := true}) [headCode,beginCell,publish,consume,Code.block,Code.fixedEval,Code.evalNat,addressOp,
    Function.update,ptr,hf,hd,hc,ht,hn,hb,hs,Nat.add_assoc,Nat.mul_comm r.number 2,Row.start,Row.counters,length]
  rfl

/-- Every prescribed chronological report stream is an actual native run at
its physical tail address; the only nondeterministic events are those bits. -/
theorem cell_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (r : Row) (p : ℕ) (ptr : (s 0).val=p) (loaded : l.Loaded (readings s))
    (stored : r.Stored p (readings m)) (fit : r.Fits l w p) :
    ∃ es t mt, Runs pub mac cell s m es t mt ∧ TraceOK es r.bits (beginCell.slots+publish.slots+6*r.bits.length+6) ∧
      traceCost es=beginCell.slots+publish.slots+6*r.bits.length+6 ∧ readings mt=r.image l (readings m) ∧
      (t 0).val=p+6 ∧ (t 1).val=(s 1).val ∧ l.Loaded (readings t) := by
  obtain ⟨es,u,mu,rp,tp,cp,mem,pos,num,start⟩ := prefix_run pub mac s m l r p ptr loaded stored fit
  obtain ⟨ts,t,rg,tg,kept⟩ := guessReports_runs pub mac u mu r.start r.bits start num fit.2.1
  have rc : Runs pub mac cell s m (es++ts) t (putBits mu r.start r.bits) := by
    change Runs pub mac (.seq beginCell (.seq publish guessReports)) _ _ _ _ _
    cases rp with
    | seq first second => simpa only [List.append_assoc] using Runs.seq first (Runs.seq second rg)
    | atom h => cases h
  have trace := tp.append tg
  have hk (j : Reg) (h : cell.keeps j=true) : readings t j=readings s j := congrArg Fin.val (rc.keepsReg h)
  refine ⟨_,_,_,rc,?_,?_,?_,(congrArg Fin.val (kept 0 (by decide))).trans pos,hk 1 (by decide),?_⟩
  · simpa only [Code.slots,Nat.add_assoc,List.nil_append] using trace
  · have plain := (plain_return cell (by decide) rc).1
    rw [plain,trace.1]
    simp [Code.slots,Nat.add_assoc]
  · rw [guessed_readings mu r.start r.bits (by have := fit.1; omega)]
    rw [mem]
    rfl
  · exact ⟨(hk 10 (by decide)).trans loaded.1,(hk 11 (by decide)).trans loaded.2.1,
      (hk 13 (by decide)).trans loaded.2.2.1,(hk 14 (by decide)).trans loaded.2.2.2⟩

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCellTraceSite
section
/-! # Actual typed scalar reports on local packed site banks

Append the bit-major scalar report after the site's guessed and supplied
words. Locality preserves its complete guard/observation result, including
the physical padded slabs and grouped ties in a born bottom box. Summing the
real typed checker tails against the native scalar product recovers the
original packed field value.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.PackedSite

open Crossing CellSparse FieldDirectory Packing.Inherited VPVNP RAMSerialization
open scoped Classical BigOperators





variable (s : Site) {F : Type*} [Fintype F]

/-- Exact bit-major report metadata on top of the original physical inherited site. -/
def directory (scalars digits : ℕ) : Directory :=
  {s.directory with reportedCounts := FiniteEvaluator.Reports.fields s.size scalars digits}

/-- Supplied old lanes followed by the actual scalar report bits. -/
def external {digits : ℕ} (x : Fin s.incoming → Bool) (c : Fin (Fintype.card F) → Fin digits → Bool) :=
  List.ofFn x ++ Copied.reportBits c

/-- The original packed site sees the same actual bank on all of its allocated addresses. -/
theorem observation {digits : ℕ} (locality : s.Local) (g : Fin s.work → Bool) (x : Fin s.incoming → Bool)
    (c : Fin (Fintype.card F) → Fin digits → Bool) :
    s.observe (lookup (List.ofFn g ++ external s x c)) = s.observe (bits g x) := by
  apply locality
  intro i hi
  by_cases left : i < s.work
  · exact (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.lookupPrefix g _ ⟨i,left⟩).trans (bits_left g x ⟨i,left⟩).symm
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt left)
    have hj : j < s.incoming := by change s.work+j < s.work+s.incoming at hi; omega
    rw [OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.lookupSuffix]
    exact (OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.lookupPrefix x _ ⟨j,hj⟩).trans (bits_right g x ⟨j,hj⟩).symm

/-- Each genuine report row reads its advertised scalar digit after the original entire bank. -/
theorem report_read {digits : ℕ} (g : Fin s.work → Bool) (x : Fin s.incoming → Bool)
    (c : Fin (Fintype.card F) → Fin digits → Bool) (v : Fin (Fintype.card F)) (i : Fin digits) :
    lookup (List.ofFn g ++ external s x c) (s.size+(finProdFinEquiv (i,v)).val) = c v i := by
  rw [Site.size,Nat.add_assoc,OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.lookupSuffix,external,OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.lookupSuffix,OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied.reportBits_eq]
  simp only [lookup,List.head?_drop,List.getElem?_ofFn,dite_eq_left (finProdFinEquiv (i,v)).isLt,
    Fin.eta,Option.getD_some]
  exact congrArg (fun p : Fin digits × Fin (Fintype.card F) => c p.2 p.1) (finProdFinEquiv.symm_apply_apply (i,v))

private theorem word_digits (b : ℕ → Bool) (xs : List ℕ) : word b xs = FieldPowers.digits (xs.map b) := by
  induction xs with
  | nil => rfl
  | cons i is ih => cases e : b i <;> simp [word,FieldPowers.digits,e,ih]

/-- The fixed field alphabet contains every selected ID, and each little-endian
report word gives its true number of occurrences in this local observation. -/
def ValidReport {digits : ℕ} (obs : List (Bool × Option ℕ)) (c : Fin (Fintype.card F) → Fin digits → Bool) : Prop :=
  (∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F) ∧
    ∀ j : Fin (Fintype.card F), (obs.filterMap Prod.snd).count j.val = FieldPowers.digits (List.ofFn (c j))

private theorem counts {digits : ℕ} (obs : List (Bool × Option ℕ)) (g : Fin s.work → Bool)
    (x : Fin s.incoming → Bool) (c : Fin (Fintype.card F) → Fin digits → Bool) :
    countsValid (lookup (List.ofFn g ++ external s x c)) (directory s (Fintype.card F) digits).reportedCounts obs ↔
      ValidReport obs c := by
  let rows := FiniteEvaluator.Reports.fields s.size (Fintype.card F) digits
  have hlen : rows.length=Fintype.card F := by simp [rows,FiniteEvaluator.Reports.fields]
  have hd (j : Fin rows.length) :
      word (lookup (List.ofFn g ++ external s x c)) rows[j] = FieldPowers.digits (List.ofFn (c (Fin.cast hlen j))) := by
    have row : rows[j] = List.ofFn fun i : Fin digits => s.size+(finProdFinEquiv (i,Fin.cast hlen j)).val := by
      change (List.ofFn fun v : Fin (Fintype.card F) => List.ofFn fun i : Fin digits =>
        s.size+(finProdFinEquiv (i,v)).val)[j.val] = _
      rw [List.getElem_ofFn]
      rfl
    rw [row,word_digits,List.map_ofFn]
    congr 2
    funext i
    exact report_read s g x c (Fin.cast hlen j) i
  change countsValid _ rows obs ↔ _
  unfold countsValid ValidReport
  constructor
  · rintro ⟨range,mul⟩
    refine ⟨by simpa only [hlen] using range,fun j => ?_⟩
    exact (mul (Fin.cast hlen.symm j)).trans (hd (Fin.cast hlen.symm j))
  · rintro ⟨range,mul⟩
    refine ⟨by simpa only [hlen] using range,fun j => ?_⟩
    exact (mul (Fin.cast hlen j)).trans (hd j).symm

private theorem raw (scalars digits : ℕ) (b : ℕ → Bool) :
    (directory s scalars digits).weight b = (s.observe b).elim 0 (fun obs =>
      if countsValid b (directory s scalars digits).reportedCounts obs then
        if (obs.map Prod.fst).foldl Bool.xor false then -1 else 1 else 0) := by
  have eq : (directory s scalars digits).observations b=s.directory.observations b := rfl
  unfold Directory.weight Site.observe
  rw [eq]
  by_cases pass : ∀ r ∈ s.rows, r.Valid s.boxes b
  · have hp : ∀ r ∈ (directory s scalars digits).records, r.Valid (directory s scalars digits).boxes b := pass
    cases o : s.directory.observations b <;> simp only [ite_eq_left pass,and_iff_right hp,Option.elim_none,Option.elim_some]
  · have hp : ¬(∀ r ∈ (directory s scalars digits).records, r.Valid (directory s scalars digits).boxes b) := pass
    cases o : s.directory.observations b <;> simp [pass,hp]

/-- The physical sparse directory returns its original site's sign precisely
on the correct scalar count report. A rejected packed site returns zero. -/
theorem entry {digits : ℕ} (locality : s.Local) (g : Fin s.work → Bool) (x : Fin s.incoming → Bool)
    (c : Fin (Fintype.card F) → Fin digits → Bool) :
    (directory s (Fintype.card F) digits).weight (lookup (List.ofFn g ++ external s x c)) =
      (s.observe (bits g x)).elim 0 (fun obs => if ValidReport obs c then
        if (obs.map Prod.fst).foldl Bool.xor false then -1 else 1 else 0) := by
  rw [raw,observation s locality]
  cases h : s.observe (bits g x) <;> simp only [Option.elim_none,Option.elim_some,counts]

/-- There is one binary field report even when some original factors have
no scalar ID, or an ID representing the zero element. -/
theorem uniqueReport {digits : ℕ} (obs : List (Bool × Option ℕ))
    (range : ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F)
    (fit : (obs.filterMap Prod.snd).length < 2^digits) :
    ∃! c : Fin (Fintype.card F) → Fin digits → Bool, ValidReport obs c := by
  let n (j : Fin (Fintype.card F)) : Fin (2^digits) :=
    ⟨(obs.filterMap Prod.snd).count j.val,(List.count_le_length ..).trans_lt fit⟩
  refine ⟨fun j => wordBits digits (n j),⟨range,fun j => by simp [bitDigits,n]⟩,?_⟩
  intro c hc
  funext j
  apply (wordBits digits).symm.injective
  apply Fin.ext
  simpa only [bitDigits,n,Equiv.symm_apply_apply] using (hc.2 j).symm

/-- On a fixed packed bank, summing the true residual checker paths and the
bit-major scalar scanner over report choices recovers the packed field output. -/
theorem residual_field {digits : ℕ} [Field F] (locality : s.Local) (g : Fin s.work → Bool) (x : Fin s.incoming → Bool)
    (range : ∀ obs, s.observe (bits g x)=some obs → ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F)
    (fit : ∀ obs, s.observe (bits g x)=some obs → (obs.filterMap Prod.snd).length < 2^digits) :
    (∑ c : Fin (Fintype.card F) → Fin digits → Bool,
      ((∑ p ∈ Compact.assignmentTails (directory s (Fintype.card F) digits) [] (List.ofFn g) (external s x c),
        TeamTape.haltWeight true p.2 : ℤ) : F) *
        ∏ v, (Fintype.equivFin F).symm v ^ FieldPowers.digits (List.ofFn (c v))) =
      (s.observe (bits g x)).elim 0 (fieldWeight (FieldPowers.entry (Fintype.equivFin F).symm)) := by
  simp only [Compact.assignmentTails_sum,entry s locality]
  cases ho : s.observe (bits g x) with
  | none => simp
  | some obs =>
    simp only [Option.elim_some]
    obtain ⟨c,hc,uc⟩ := uniqueReport (F := F) obs (range obs ho) (fit obs ho)
    rw [Finset.sum_eq_single c]
    · rw [ite_eq_left hc,fieldWeight,OAI.Computability.BorderVNP.FieldPowers.prod_counted (Fintype.equivFin F).symm _ (range obs ho)]
      simp only [← hc.2]
      split <;> simp
    · intro b _ hb
      simp [ite_eq_right (fun h => hb (uc b h))]
    · simp

/-- The sum over all original private assignments equals the true inherited
site table on this supplied word. -/
theorem site_field {digits : ℕ} [Field F] (locality : s.Local) (x : Fin s.incoming → Bool)
    (range : ∀ (g : Fin s.work → Bool) obs, s.observe (bits g x)=some obs → ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F)
    (fit : ∀ (g : Fin s.work → Bool) obs, s.observe (bits g x)=some obs → (obs.filterMap Prod.snd).length < 2^digits) :
    (∑ g : Fin s.work → Bool, ∑ c : Fin (Fintype.card F) → Fin digits → Bool,
      ((∑ p ∈ Compact.assignmentTails (directory s (Fintype.card F) digits) [] (List.ofFn g) (external s x c),
        TeamTape.haltWeight true p.2 : ℤ) : F) *
        ∏ v, (Fintype.equivFin F).symm v ^ FieldPowers.digits (List.ofFn (c v))) =
      s.value (fieldWeight (FieldPowers.entry (Fintype.equivFin F).symm)) x :=
  Finset.sum_congr rfl fun g _ => residual_field s locality g x (range g) (fit g)

end FiniteDiagonal.CellTrace.PackedSite

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedCovers
section
/-! # Exact coverage by the inherited sparse layer

The real interval starts stay inside both generations of incidence words,
every emitted lane reads its specified physical successor, and every old
input bit belongs to a row. This discharges the coverage premise of the
unique-staging calculation for the concrete combining operation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.SeedIntervals Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (binName : S → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (v : p.layout.Site)
noncomputable abbrev inheritedLayout := (output e p bin perm positive first q).layout
variable {old next np : ℕ} (oldID : p.layout.Edge ↪ Fin old) (nextID : (inheritedLayout e p bin perm positive first q).Edge ↪ Fin next) (portID : P ↪ Fin np)
local notation3 "G₀" => inheritedLayout e p bin perm positive first q
local notation3 "rows₀" => layerSlice e p bin perm binName positive first q v oldID nextID portID
local notation3 "cuts₀" => layerCuts e p bin perm binName positive first q v oldID nextID portID
local notation3 "read₀" => layerRead e p bin perm positive first q v oldID nextID portID
local notation3 "old₀" => sourceOrder p.layout oldID portID v
local notation3 "new₀" => sourceOrder G₀ nextID portID (.inl v)
local notation3 "d₀" => priorDescriptor (m := m) p bin perm binName

private theorem row_limits (r : LayerRow p v) :
    (rows₀ r).oldStart + (rows₀ r).width ≤ incoming p.layout v ∧
      (rows₀ r).newStart + (rows₀ r).width ≤ incoming G₀ (.inl v) := by
  rcases r with ⟨z,b⟩ | u
  · let z' := oldBandWire e p bin perm positive first q v z b
    have h := priorEnd (m := m) p bin perm binName v z b
    have ho := wireEnd_le p.layout oldID portID v z
    have hn := wireEnd_le G₀ nextID portID (.inl v) z'
    have hw : (G₀).width z'.val = (d₀ z.val b).span :=
      (oldBandWire_width e p bin perm positive first q v z b).trans (priorSpan (m := m) p bin perm binName v z b)
    change wireStart p.layout oldID portID v z + (d₀ z.val b).localStart + (d₀ z.val b).span ≤ _ ∧
      wireStart G₀ nextID portID (.inl v) z' + (d₀ z.val b).span ≤ _
    refine ⟨?_, hw ▸ hn⟩
    exact (Nat.add_assoc _ _ _).le.trans ((Nat.add_le_add_left h _).trans ho)
  · exact ⟨portEnd_le p.layout oldID portID v u,portEnd_le G₀ nextID portID (.inl v)
      (portOfOld e p bin perm positive first q v u)⟩

private theorem band_ordinal (z : Incident p.layout v) (b : Band D)
    (k : Fin ((layout p.layout bin perm m).width (z.val,b))) :
    let kOld := old₀ (.inl ⟨z,(p.layout.bandOrder (label p.layout bin perm m) z.val b k).val⟩)
    kOld.val = (rows₀ (.inl (z,b))).oldStart+k.val ∧
      (read₀ kOld).val = (rows₀ (.inl (z,b))).newStart+k.val := by
  intro kOld
  constructor
  · rw [show kOld.val = _ from wireOrdinal p.layout oldID portID v z _,priorOrdinal (m := m) p bin perm binName]
    exact (Nat.add_assoc _ _ _).symm
  · change (new₀ (laneOfOld e p bin perm positive first q v ((old₀).symm (old₀ _)))).val = _
    rw [Equiv.symm_apply_apply,lane_band]
    exact wireOrdinal G₀ nextID portID (.inl v) (oldBandWire e p bin perm positive first q v z b)
      (Fin.cast (oldBandWire_width e p bin perm positive first q v z b).symm k)

private theorem row_lane (r : LayerRow p v) (i : Fin ((rows₀ r).width)) :
    ∃ k : Fin (incoming p.layout v), k.val = (rows₀ r).oldStart+i.val ∧
      (read₀ k).val = (rows₀ r).newStart+i.val := by
  rcases r with ⟨z,b⟩ | u
  · let j := Fin.cast (priorSpan (m := m) p bin perm binName v z b).symm i
    exact ⟨_,band_ordinal e p bin perm binName positive first q v oldID nextID portID z b j⟩
  · let k := old₀ (.inr ⟨u,i⟩)
    refine ⟨k,portOrdinal p.layout oldID portID v u i,?_⟩
    change (new₀ (laneOfOld e p bin perm positive first q v ((old₀).symm (old₀ (.inr ⟨u,i⟩))))).val = _
    rw [Equiv.symm_apply_apply]
    exact portOrdinal G₀ nextID portID (.inl v) (portOfOld e p bin perm positive first q v u) i

/-- The genuine sparse intervals of this retained site cover exactly its named old
incidence lanes in the two virtual address arrays, for every histogram branch. -/
theorem layer_covers : Covers (incoming p.layout v) (incoming G₀ (.inl v)) cuts₀ read₀ := by
  have hm {x : Slice} : x ∈ cuts₀ ↔ ∃ r, x = rows₀ r :=
    mem_layerCuts e p bin perm binName positive first q v oldID nextID portID
  have lim := row_limits e p bin perm binName positive first q v oldID nextID portID
  have hold : ∀ s ∈ cuts₀, s.oldStart+s.width ≤ incoming p.layout v := by
    intro s hs
    obtain ⟨r,rfl⟩ := hm.mp hs
    exact (lim r).1
  have hnew : ∀ s ∈ cuts₀, s.newStart+s.width ≤ incoming G₀ (.inl v) := by
    intro s hs
    obtain ⟨r,rfl⟩ := hm.mp hs
    exact (lim r).2
  refine ⟨hold,hnew,?_,?_⟩
  · intro s hs i
    obtain ⟨r,rfl⟩ := (hm.mp hs)
    obtain ⟨k,hk,hn⟩ := row_lane e p bin perm binName positive first q v oldID nextID portID r i
    exact (congrArg (fun x => (read₀ x).val) (Fin.ext hk).symm).trans hn
  · intro k
    obtain ⟨(⟨z,i⟩ | ⟨u,i⟩),rfl⟩ := (old₀).surjective k
    · obtain ⟨⟨b,j⟩,rfl⟩ := (p.layout.bandIndex (label p.layout bin perm m) z.val).surjective i
      let r : LayerRow p v := .inl (z,b)
      refine ⟨rows₀ r,hm.mpr ⟨r,rfl⟩,Fin.cast (priorSpan (m := m) p bin perm binName v z b) j,?_⟩
      exact (band_ordinal e p bin perm binName positive first q v oldID nextID portID z b j).1.symm
    · let r : LayerRow p v := .inr u
      exact ⟨rows₀ r,hm.mpr ⟨r,rfl⟩,i,(portOrdinal p.layout oldID portID v u i).symm⟩

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedRowNames
section
/-! # Stable public names of inherited incidence rows

Each old cable reserves two endpoint rows per band. A loop uses only its source
row. Ports use their unique attached site. A site's ordered history block is
obtained by restricting this single rectangular public order to that site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.CombiningStep
open scoped Classical

/-- Sparse slots reserved for the clipped endpoint rows and the attached port rows. -/
abbrev Row (old D np : ℕ) := ((Fin old × Band D) × Bool) ⊕ Fin np

variable {D m old np : ℕ} {K : Type*} {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (edgeID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (v : p.layout.Site)

/-- Name one site's intervals in the public rectangle; loops select the source column. -/
noncomputable def name : LayerRow p v ↪ Row old D np where
  toFun
    | .inl (z,b) => .inl ((edgeID z.val,b),decide (p.layout.src z.val = v))
    | .inr u => .inr (portID u.val)
  inj' := by
    rintro (⟨z,b⟩|u) (⟨z',b'⟩|u') h
    · simp only [Sum.inl.injEq,Prod.mk.injEq] at h
      obtain ⟨⟨h₁,rfl⟩,_⟩ := h
      obtain rfl := Subtype.ext (edgeID.injective h₁)
      rfl
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (Subtype.ext (portID.injective (Sum.inr.inj h)))

/-- Integer indexing of the entire fixed rectangle, independent of all labels and widths. -/
noncomputable def order : Row old D np ≃ Fin (Fintype.card (Row old D np)) := Fintype.equivFin _

variable [Fintype P]

/-- Increasing order of this site's actual sparse source names. -/
noncomputable def index : Fin (Fintype.card (LayerRow p v)) ≃ LayerRow p v :=
  let r := (name p edgeID portID v).trans order.toEmbedding
  letI := LinearOrder.lift' r r.injective
  (Fintype.orderIsoFinOfCardEq _ rfl).toEquiv

/-- Comparing local indices is precisely comparing their public rectangle names. -/
theorem index_lt (i j : Fin (Fintype.card (LayerRow p v))) :
    order (name p edgeID portID v (index p edgeID portID v i)) <
      order (name p edgeID portID v (index p edgeID portID v j)) ↔ i < j := by
  let r := (name p edgeID portID v).trans order.toEmbedding
  let _ := LinearOrder.lift' r r.injective
  exact (Fintype.orderIsoFinOfCardEq (LayerRow p v) rfl).lt_iff_lt

variable [NeZero D] [Field K] (e : PaidIdentity K D m) {S : Type} [Fintype S]
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (binName : S → ℕ)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {next : ℕ} (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next)

local notation3 "sl" => layerSlice e p bin perm binName positive first q v edgeID nextID portID

/-- Actual emitted list of clipped rows for a retained site's history block. -/
noncomputable def orderedCuts : List Slice := List.ofFn (sl ∘ index p edgeID portID v)

/-- Sorting the rows of a site by public names preserves their exact multiplicities. -/
theorem ordered_perm : (orderedCuts p edgeID portID v e bin perm binName positive first q nextID).Perm
    (layerCuts e p bin perm binName positive first q v edgeID nextID portID) := by
  let a := Fintype.equivFin (LayerRow p v)
  let σ := (index p edgeID portID v).trans a
  have h := Equiv.Perm.ofFn_comp_perm σ (sl ∘ a.symm)
  simpa [orderedCuts,layerCuts,σ,a,Function.comp_def] using h

/-- Coverage of the old incidence words is independent of the order of the sparse ties. -/
theorem covers_perm {n m : ℕ} {read : Fin n → Fin m} {a b : List Slice}
    (p : a.Perm b) (h : Covers n m b read) : Covers n m a read where
  oldFit r hr := h.oldFit r (p.mem_iff.mp hr)
  newFit r hr := h.newFit r (p.mem_iff.mp hr)
  agrees r hr i := h.agrees r (p.mem_iff.mp hr) i
  covers k := by
    obtain ⟨r,hr,i,hi⟩ := h.covers k
    exact ⟨r,p.mem_iff.mpr hr,i,hi⟩

/-- Stable public execution realizes the same physical lane reconstruction as the geometric cut. -/
theorem ordered_covers : Covers (incoming p.layout v) (incoming (output e p bin perm positive first q).layout (.inl v))
    (orderedCuts p edgeID portID v e bin perm binName positive first q nextID)
    (layerRead e p bin perm positive first q v edgeID nextID portID) :=
  covers_perm (ordered_perm p edgeID portID v e bin perm binName positive first q nextID)
    (layer_covers e p bin perm binName positive first q v edgeID nextID portID)

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedLayerFilter
section
/-! # Stable filtering of the inherited-layer rectangle at a real site

The static source rectangle enumerates all candidate edge-side and port slots.
Selecting exactly the names incident at a site yields the precise chronological
order used in its installed program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m old np : ℕ} {K : Type*} {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable (edgeID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (v : p.layout.Site)

/-- Reading all live names in ascending rectangular ordinal produces exactly the
ordered local row list, including all zero-width real bands. -/
theorem filtered_names (keep : Row old D np → Bool)
    (real : ∀ r, keep r = true ↔ ∃ a, name p edgeID portID v a = r) :
    ((List.finRange (Fintype.card (Row old D np))).filter (fun i => keep (order.symm i))).map order.symm =
      List.ofFn (fun i => name p edgeID portID v (index p edgeID portID v i)) := by
  let M := Fintype.card (Row old D np)
  let n := Fintype.card (LayerRow p v)
  let ids := fun i : Fin n => order (name p edgeID portID v (index p edgeID portID v i))
  let left := (List.finRange M).filter fun i => keep (order.symm i)
  have mono : StrictMono ids := fun i j h => (index_lt p edgeID portID v i j).2 h
  have mem (i : Fin M) : i ∈ left ↔ i ∈ List.ofFn ids := by
    simp only [left,List.mem_filter,List.mem_finRange,true_and,real,List.mem_ofFn]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨(index p edgeID portID v).symm a,by
        simp only [ids,Equiv.apply_symm_apply,ha]⟩
    · rintro ⟨a,ha⟩
      exact ⟨index p edgeID portID v a,by rw [←ha]; simp [ids]⟩
  have dup : (List.ofFn ids).Nodup := List.nodup_ofFn.mpr mono.injective
  have perm := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) dup).mpr mem
  have sortedFin : (List.finRange M).Pairwise (· ≤ ·) :=
    List.ofFn_id M ▸ (monotone_id : Monotone (id : Fin M → Fin M)).sortedLE_ofFn.pairwise
  have eqn : left = List.ofFn ids := perm.eq_of_pairwise' (sortedFin.filter _) mono.monotone.sortedLE_ofFn.pairwise
  change left.map order.symm = _
  rw [eqn,List.map_ofFn]
  simp only [ids,Function.comp_def,Equiv.symm_apply_apply]
  rfl

variable [NeZero D] [Field K] (e : PaidIdentity K D m) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (binName : A → ℕ)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {next : ℕ} (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next)

/-- If each surviving physical row decodes its own slice, the dense section reads
exactly the entire layer of the site's private retained program. -/
theorem filtered_cuts (keep : Row old D np → Bool)
    (real : ∀ r, keep r = true ↔ ∃ a, name p edgeID portID v a = r) (read : Row old D np → Slice)
    (correct : ∀ a, read (name p edgeID portID v a) = layerSlice e p bin perm binName positive first q v edgeID nextID portID a) :
    (((List.finRange (Fintype.card (Row old D np))).filter (fun i => keep (order.symm i))).map order.symm).map read =
      orderedCuts p edgeID portID v e bin perm binName positive first q nextID := by
  rw [filtered_names p edgeID portID v keep real,List.map_ofFn]
  simp only [Function.comp_def,correct,orderedCuts]

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedLayerCircuit
section
/-! # Public source fields of every inherited equality row

Two static successor hook candidates and the retained candidate are available
at known slots. The live hook flag chooses which address to read. The old
source and destination pointer comparison suppresses the second row of a loop.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows CellAddressCircuit
open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

open scoped Classical

/-- Six numeric operands needed by an inherited equality command. -/
inductive Arg where | work | extent | oldBase | clip | newBase | width
  deriving DecidableEq

instance : Fintype Arg := ⟨{.work,.extent,.oldBase,.clip,.newBase,.width},by intro x; cases x <;> simp⟩

/-- A public row carries its enable bit, the owning site pointer, and six scalar operands. -/
abbrev Column (d w : ℕ) := Unit ⊕ (Fin d ⊕ (Arg × Fin w))

variable {D m old np seeds d w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Pointers to the actual preceding and successor sparse circuit fields. -/
structure Fields (σ : Type*) where
  /-- Presence of an old cable row, including live cables of width zero. -/
  occupied : Fin old → σ
  /-- Static occupancy of the exterior argument directory. -/
  portUsed : Fin np → Bool
  /-- Presence of each sewn successor row. -/
  successor : Fin (edgeCapacity e old seeds) → σ
  /-- Old source, destination and attachment names. -/
  pointer : End old np → Fin d → σ
  /-- Old canonical incidence starts, from the singleton-cell view pass. -/
  oldView : End old np → Fin w → σ
  /-- New canonical incidence starts, from the successor view pass. -/
  newView : End (edgeCapacity e old seeds) np → Fin w → σ
  /-- Actual clipped old starts and spans from the band cutting circuit. -/
  cut : Fin old × Band D → CutCircuit.Result → Fin w → σ
  /-- Current exterior word widths, unchanged by the cut pass. -/
  portWidth : Fin np → Fin w → σ
  /-- Lookup of the owning site's old private work prefix. -/
  work : End old np → Fin w → σ
  /-- Lookup of the owning site's full old extent (work plus old incoming). -/
  extent : End old np → Fin w → σ

/-- Select source or destination of an old endpoint row. -/
def edgeEnd {M n : ℕ} (r : Fin M) (side : Bool) : End M n :=
  .inl (if side then .inl r else .inr r)

/-- The endpoint supplying a public row's pointer and old local address. -/
def endpoint : Row old D np → End old np
  | .inl ((r,_),side) => edgeEnd r side
  | .inr p => .inr p

variable {σ : Type*} [Fintype σ] (F : Fields (old := old) (np := np) (seeds := seeds) (d := d) (w := w) e σ)

def chosen (r : Fin old) (b : Band D) : Expr σ :=
  .input (F.successor (bandCandidate e seeds 0 r b))

def distinctEnds (r : Fin old) : Expr σ :=
  .not (OAI.Computability.BorderVNP.ParseRecords.eqWord (fun j => .input (F.pointer (.inl (.inl r)) j)) (fun j => .input (F.pointer (.inl (.inr r)) j)))

def enabled : Row old D np → Expr σ
  | .inr p => .const (F.portUsed p)
  | .inl ((r,_),true) => .input (F.occupied r)
  | .inl ((r,_),false) => .and (.input (F.occupied r)) (distinctEnds e F r)

def next (r : Fin old) (b : Band D) (side : Bool) (j : Fin w) : Expr σ :=
  mux (chosen e F r b) (.input (F.newView (edgeEnd (bandCandidate e seeds (if side then 0 else 1) r b) true) j))
    (.input (F.newView (edgeEnd (bandCandidate e seeds 2 r b) side) j))

def operand (row : Row old D np) (j : Fin w) : Arg → Expr σ
  | .work => .input (F.work (endpoint row) j)
  | .extent => .input (F.extent (endpoint row) j)
  | .oldBase => .input (F.oldView (endpoint row) j)
  | .clip => row.elim (fun u => .input (F.cut u.1 .start j)) (fun _ => .const false)
  | .newBase => row.elim (fun u => next e F u.1.1 u.1.2 u.2 j) (fun p => .input (F.newView (.inr p) j))
  | .width => row.elim (fun u => .input (F.cut u.1 .span j)) (fun p => .input (F.portWidth p j))

def expression : Row old D np × Column d w → Expr σ
  | (r,.inl ()) => enabled e F r
  | (r,.inr (.inl j)) => .input (F.pointer (endpoint r) j)
  | (r,.inr (.inr (a,j))) => operand e F r j a

/-- A single fixed sparse pass supplying the fields of every possible old endpoint/port tie. -/
noncomputable def source : Frame σ (Row old D np × Column d w) := (Frame.initial id).step (expression e F)

/-- Gate bound of the source/retained mux pass, allowing arbitrary endpoint and width word sizes. -/
theorem source_size : (source e F).size ≤ Fintype.card (Row old D np) * (1+d+6*w)*(30*d+16) := by
  have he (r : Fin old) : (distinctEnds e F r).size ≤ 30*d+4 := by
    have h := OAI.Computability.BorderVNP.ParseRecords.eqWord_size (fun j => (StatementCircuit.Expr.input (F.pointer (.inl (.inl r)) j)))
      (fun j => (StatementCircuit.Expr.input (F.pointer (.inl (.inr r)) j))) (fun _ => le_rfl) (fun _ => le_rfl)
    simp only [distinctEnds,StatementCircuit.Expr.size]
    omega
  have bound (i : Row old D np × Column d w) : (expression e F i).size ≤ 30*d+16 := by
    rcases i with ⟨row,col⟩
    rcases row with ⟨⟨r,b⟩,side⟩ | p
    all_goals rcases col with u | j | ⟨a,j⟩
    all_goals try cases u
    all_goals try first | cases side <;> cases a | cases side | cases a
    all_goals simp only [expression,enabled,operand,Sum.elim_inl,Sum.elim_inr,next,
      mux,chosen,StatementCircuit.Expr.size]
    all_goals first | omega | exact (by have := he r; omega)
  have h := Frame.step_size_le (Frame.initial (id : σ → σ)) (expression e F) (30*d+16) bound
  have hA : Fintype.card Arg = 6 := by decide
  simpa [source,Fintype.card_prod,Fintype.card_sum,hA,Nat.add_assoc] using h

/-- The source flag reads old row presence and suppresses precisely the duplicated destination of a loop. -/
theorem source_live (x : σ → Bool) (r : Fin old) (b : Band D) (side : Bool) :
    (source e F).eval x (.inl ((r,b),side),.inl ()) = true ↔ x (F.occupied r) = true ∧
    (side = true ∨ value (x ∘ F.pointer (.inl (.inl r))) ≠ value (x ∘ F.pointer (.inl (.inr r)))) := by
  cases side
  · simp only [source,Frame.step_eval,expression,enabled,distinctEnds,StatementCircuit.Expr.eval,
      Bool.and_eq_true,Bool.not_eq_true',Bool.false_eq_true,false_or]
    have h := OAI.Computability.BorderVNP.ParseRecords.eqWord_eval (fun j => StatementCircuit.Expr.input (F.pointer (.inl (.inl r)) j))
      (fun j => StatementCircuit.Expr.input (F.pointer (.inl (.inr r)) j)) ((Frame.initial id).eval x)
    simp only [wordValue,StatementCircuit.Expr.eval,Frame.initial_eval,id_eq] at *
    rw [Bool.eq_false_iff]
    exact and_congr_right' (not_congr h)
  · simp [source,expression,enabled,StatementCircuit.Expr.eval]

/-- Exterior row presence comes directly from the fixed argument layout. -/
theorem source_port_live (x : σ → Bool) (p : Fin np) :
    (source e F).eval x (.inr p,.inl ()) = F.portUsed p := by
  simp [source,expression,enabled,StatementCircuit.Expr.eval]

/-- The stored owner is the actual pointer of this endpoint or argument. -/
theorem source_owner (x : σ → Bool) (r : Row old D np) (j : Fin d) :
    (source e F).eval x (r,.inr (.inl j)) = x (F.pointer (endpoint r) j) := by
  simp [source,expression,StatementCircuit.Expr.eval]

/-- Values selected from the previously computed old and new physical directory columns. -/
def argValue (x : σ → Bool) (row : Row old D np) : Arg → ℕ
  | .work => value (x ∘ F.work (endpoint row))
  | .extent => value (x ∘ F.extent (endpoint row))
  | .oldBase => value (x ∘ F.oldView (endpoint row))
  | .clip => row.elim (fun u => value (x ∘ F.cut u.1 .start)) (fun _ => 0)
  | .newBase => row.elim (fun u =>
      if x (F.successor (bandCandidate e seeds 0 u.1.1 u.1.2)) then
        value (x ∘ F.newView (edgeEnd (bandCandidate e seeds (if u.2 then 0 else 1) u.1.1 u.1.2) true))
      else value (x ∘ F.newView (edgeEnd (bandCandidate e seeds 2 u.1.1 u.1.2) u.2)))
    (fun p => value (x ∘ F.newView (.inr p)))
  | .width => row.elim (fun u => value (x ∘ F.cut u.1 .span)) (fun p => value (x ∘ F.portWidth p))



/-- Each returned field has its prescribed scalar value on every actual assignment. -/
theorem source_value (x : σ → Bool) (row : Row old D np) (a : Arg) :
    value (fun j => (source e F).eval x (row,.inr (.inr (a,j)))) = argValue e F x row a := by
  cases row with
  | inl u =>
    cases hx : x (F.successor (bandCandidate e seeds 0 u.1.1 u.1.2)) <;> cases a <;>
      simp [source,expression,operand,argValue,chosen,next,mux_eval,StatementCircuit.Expr.eval,hx,Function.comp_def]
  | inr p => cases a <;>
      simp [source,expression,operand,argValue,StatementCircuit.Expr.eval,Function.comp_def,zero_value]

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedLayerInputs
section
/-! # Reading old and successor incidence data for a shortening epoch

Two address scans and two batched site lookups are shared by every inherited
endpoint row. The band table is the public clipped-interval circuit. No query
inspects any one-copy private factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows CellAddressCircuit
open ParseBatchSort VPVNP.VerifierNetwork PackedHistogram
open scoped Classical

variable {D m s old np seeds C C' d d' k k' w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {σ : Type*} [Fintype σ]

/-- All previously computed incidence and extent columns shared in this sparse pass. -/
abbrev Table (σ : Type*) (s old np seeds w : ℕ) :=
  σ ⊕ ((CellAddressViews.View s old np s × Fin w) ⊕
    ((CellAddressViews.View (siteCapacity e s seeds) (edgeCapacity e old seeds) np (siteCapacity e s seeds) × Fin w) ⊕
     (((Fin old × Band D) × CutCircuit.Result × Fin w) ⊕ ((End old np × Fin w) ⊕ (End old np × Fin w)))))

variable (oldF : CellAddressCircuit.Fields s old np C d k w σ)
variable (newF : CellAddressCircuit.Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ)

/-- One batched lookup for all cable ends and ports, using the stable old site-name table. -/
noncomputable def prefixFrame (field : Fin s → Fin w → σ) : Frame σ (End old np × Fin w) :=
  PackedLookup.lookup (layout (Fin s) (End old np)) oldF.sites (fun v j => .input (field v j))
    (fun u j => .input (oldF.ptr u j))

/-- Exact extent or private width of the site named by a real endpoint. -/
theorem prefix_value (field : Fin s → Fin w → σ) (x : σ → Bool) (v : Fin s) (u : End old np)
    (h : value (x ∘ oldF.ptr u) = (oldF.sites v).val) :
    value (fun j => (prefixFrame oldF field).eval x (u,j)) = value (x ∘ field v) :=
  PackedLookup.lookup_value _ _ _ _ x u v h

/-- Preserve the upstream raw pins, and compute the singleton-cell starts and both site prefixes. -/
noncomputable def table : Frame σ (Table e σ s old np seeds w) :=
  (parallelFrame (Views.frame oldF) (parallelFrame (Views.frame newF)
    (parallelFrame cut (parallelFrame (prefixFrame oldF work) (prefixFrame oldF extent))))).withInput

/-- Size is additive in the actual two scans, two lookups and the one clip pass. -/
theorem table_size : (table e oldF newF cut work extent).size =
    (Views.frame oldF).size + ((Views.frame newF).size + (cut.size + ((prefixFrame oldF work).size +
      (prefixFrame oldF extent).size))) := by simp [table]

variable (occupied : Fin old → σ) (portUsed : Fin np → Bool) (successor : Fin (edgeCapacity e old seeds) → σ)

/-- Concrete wire names in the joined old/new address and clipped-interval table. -/
def tableFields : Fields (old := old) (np := np) (seeds := seeds) (d := d) (w := w) e (Table e σ s old np seeds w) where
  occupied i := .inl (occupied i)
  portUsed := portUsed
  successor i := .inl (successor i)
  pointer u j := .inl (oldF.ptr u j)
  oldView u j := .inr (.inl (.inl u,j))
  newView u j := .inr (.inr (.inl (.inl u,j)))
  cut r a j := .inr (.inr (.inr (.inl (r,a,j))))
  portWidth p j := .inl (oldF.portWidth p j)
  work u j := .inr (.inr (.inr (.inr (.inl (u,j)))))
  extent u j := .inr (.inr (.inr (.inr (.inr (u,j)))))

/-- Executable inherited operand frame assembled on the same branch's old and sewn directories. -/
noncomputable def inputs : Frame σ (Row old D np × Column d w) :=
  (source e (tableFields e oldF occupied portUsed successor)).subst (table e oldF newF cut work extent)

/-- The public two-epoch reader charges every shared lookup and scan once. -/
theorem inputs_size : (inputs e oldF newF cut work extent occupied portUsed successor).size ≤
    (table e oldF newF cut work extent).size + Fintype.card (Row old D np)*(1+d+6*w)*(30*d+16) := by
  simpa only [inputs,Frame.subst_size] using Nat.add_le_add_left
    (source_size e (tableFields e oldF occupied portUsed successor)) (table e oldF newF cut work extent).size

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedLayerEmit
section
/-! # Freezing the nine scalar words of an inherited sparse tie

The row is emitted with site-local addresses. Its two address positions are
tagged for the eventual cell prefix. Other positions carry their final values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open CellSparse ParseBatchSort VPVNP.VerifierNetwork Word
open scoped Classical

/-- Static relocation tags of an inherited record in the physical packet ABI. -/
def kind : Fin 9 → Kind := ![.plain,.plain,.plain,.bitAddress,.plain,.plain,.bitAddress,.plain,.plain]

def add (a b : WidthExpr Arg) := WidthExpr.binary .add a b

/-- Scalar expression of each field of the compact one-copy interval command. -/
def field : Fin 9 → WidthExpr Arg :=
  ![.const 1,.const 1,.field .width,add (.field .work) (add (.field .oldBase) (.field .clip)),
    .const 0,.const 1,add (.field .extent) (.field .newBase),.const 0,.const 1]

/-- A local absolute-address tie read from the actual public operands. -/
def command (x : Arg → ℕ) : Record :=
  .equal 1 (x .width) ⟨x .work+(x .oldBase+x .clip),0,1⟩ ⟨x .extent+x .newBase,0,1⟩

/-- The nine emitted fields and their tags are exactly the annotated canonical record. -/
theorem fields_command (x : Arg → ℕ) :
    List.ofFn (fun i => (kind i,(field i).eval x)) = marked (command x) := rfl

private theorem field_nodes (i : Fin 9) : (field i).nodes ≤ 5 := by fin_cases i <;> decide

/-- A single local arithmetic pass adds the old and successor starts to their actual
staging prefixes. It preserves the computed owner and enable bit. -/
theorem emit {R σ : Type*} [Fintype R] [Fintype σ] (d w : ℕ)
    (src : Frame σ (R × Column d w)) :
    ∃ f : Frame σ (R × (Unit ⊕ (Fin d ⊕ Fin 9 × Fin w))),
      f.size ≤ src.size + 1 + Fintype.card R * (4500*(w+1)^2) ∧
      (∀ x r, f.eval x (r,.inl ()) = src.eval x (r,.inl ())) ∧
      (∀ x r j, f.eval x (r,.inr (.inl j)) = src.eval x (r,.inr (.inl j))) ∧
      ∀ (x : σ → Bool) (r : R),
        let vals := fun a => value (fun j => src.eval x (r,.inr (.inr (a,j))))
        1 < 2^w → vals .work + (vals .oldBase + vals .clip) < 2^w →
        vals .extent + vals .newBase < 2^w →
        List.ofFn (fun i => (kind i,value (fun j => f.eval x (r,.inr (.inr (i,j)))))) = marked (command vals) := by
  let leaf (q : R × Fin 9) : Frame (R × Column d w) (Fin w) :=
    ((field q.2).frame w).subst (Frame.initial fun i : Arg × Fin w => (q.1,.inr (.inr i)))
  obtain ⟨joint,hsize,eval⟩ := Crossing.exists_parallelFrames leaf
  let names (q : R × (Unit ⊕ (Fin d ⊕ Fin 9 × Fin w))) :
      (R × Column d w) ⊕ (Σ _ : R × Fin 9, Fin w) :=
    match q.2 with
    | .inl () => .inl (q.1,.inl ())
    | .inr (.inl j) => .inl (q.1,.inr (.inl j))
    | .inr (.inr (i,j)) => .inr ⟨(q.1,i),j⟩
  let result := (joint.withInput.select names).subst src
  refine ⟨result,?_,?_,?_,?_⟩
  · have bound (q : R × Fin 9) : (leaf q).size ≤ 500*(w+1)^2 := by
      have h := ((field q.2).frame_size w).trans (Nat.mul_le_mul_right _ (field_nodes q.2))
      simpa [leaf,← Nat.mul_assoc] using h
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun q _ => bound q)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul] at hs
    simp only [result,Frame.subst_size,Frame.select_size,Frame.withInput_size]
    calc
      _ ≤ src.size + (1 + Fintype.card R*9*(500*(w+1)^2)) := Nat.add_le_add_left
        (hsize.trans (Nat.add_le_add_left hs 1)) _
      _ = _ := by ring
  · intro x r; simp [result,names]
  · intro x r j; simp [result,names]
  · intro x r vals one oldRoom newRoom
    have wordRoom (a : Arg) : vals a < 2^w := value_lt _
    have mid : vals .oldBase + vals .clip < 2^w := by omega
    have fit (i : Fin 9) : (field i).Fits w vals := by
      fin_cases i <;> first
        | exact one
        | exact Nat.two_pow_pos _
        | exact wordRoom _
        | exact ⟨wordRoom .work,⟨wordRoom .oldBase,wordRoom .clip,mid⟩,oldRoom⟩
        | exact ⟨wordRoom _,wordRoom _,newRoom⟩
    have hword (i : Fin 9) : value (fun j => result.eval x (r,.inr (.inr (i,j)))) = (field i).eval vals := by
      let z := fun u : Arg × Fin w => src.eval x (r,.inr (.inr u))
      have hfun : (fun j => result.eval x (r,.inr (.inr (i,j)))) = ((field i).frame w).eval z := by
        funext j
        simp only [result,Frame.subst_eval,Frame.select_eval,names,Frame.withInput_eval_inr,eval,leaf]
        congr 1
        funext u
        simp [z]
      rw [hfun]
      exact (field i).frame_value w z (fit i)
    simpa only [hword] using fields_command vals

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedEndpointViews
section
/-! # Site-incidence scans before persistent work widths are known

Singleton-cell scans use only endpoint names and live widths. Their output
therefore computes the new incoming sizes from which the actual stage widths
are subsequently formed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical CellAddressViews
open ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork


open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- The physical endpoint pins, including zero-width holes. All site staging and
placement columns are ignored by this virtual scan. -/
structure EndpointData (x : σ → Bool) : Prop where
  /-- The named source of a present cable. -/
  src : ∀ z, value (x ∘ F.ptr (.inl (.inl (edgeID z)))) = (F.sites (siteID (N.src z))).val
  /-- The named destination of a present cable. -/
  dst : ∀ z, value (x ∘ F.ptr (.inl (.inr (edgeID z)))) = (F.sites (siteID (N.dst z))).val
  /-- The site to which an exterior port is attached. -/
  attach : ∀ p, value (x ∘ F.ptr (.inr (portID p))) = (F.sites (siteID (N.attach p))).val
  /-- Cable word width. -/
  edge : ∀ z, value (x ∘ F.edgeWidth (edgeID z)) = N.width z
  /-- Exterior argument width. -/
  port : ∀ p, value (x ∘ F.portWidth (portID p)) = bits p
  /-- Unoccupied old cable slots contribute no lanes. -/
  edgeHole : ∀ i, i ∉ Set.range edgeID → value (x ∘ F.edgeWidth i) = 0
  /-- Unoccupied exterior port slots contribute no lanes. -/
  portHole : ∀ i, i ∉ Set.range portID → value (x ∘ F.portWidth i) = 0

omit [Fintype σ] in
/-- A complete physical directory supplies every field consumed by the virtual scan. -/
theorem EndpointData.of_rep {cell : N.Site → Fin C} {aux : N.Site → ℕ} {x : σ → Bool}
    (h : Represents N cell aux siteID edgeID portID F x) : EndpointData N F siteID edgeID portID x :=
  ⟨h.src,h.dst,h.attach,h.edge,h.port,h.edgeHole,h.portHole⟩

variable {x : σ → Bool} (h : EndpointData N F siteID edgeID portID x)

include h in
theorem virtual_rep : Represents N siteID (fun _ => 0) siteID edgeID portID (fields F) (literals.eval x) := by
  constructor
  · intro v
    simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using value_encode (F.sites (siteID v))
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.src e
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.dst e
  · intro p; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.attach p
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.edge e
  · intro _; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using Packing.CellAddressCircuit.zero_value w
  · intro p; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.port p
  · intro i hi; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.edgeHole i hi
  · intro i _; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using Packing.CellAddressCircuit.zero_value w
  · intro i hi; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.portHole i hi

variable [Fintype P] (fit : ∀ v, incoming N v < 2^w)
include h fit

/-- Read the exact beginning of any incident word, selecting the source for a loop. -/
theorem incident_value (v : N.Site) (z : Incident N v) :
    value (fun j => (Views.frame F).eval x (.inl (Layer.edgeEnd (edgeID z.val) (decide (N.src z.val = v))),j)) =
    wireStart N edgeID portID v z := by
  obtain ⟨z,hz⟩ := z
  have hv := virtual_rep N F siteID edgeID portID h
  by_cases hs : N.src z = v
  · subst v
    simp only [decide_true,Layer.edgeEnd,ite_true,Views.frame,Frame.subst_eval]
    exact (CellAddressViews.source_value N siteID (fun _ => 0) siteID edgeID portID (fields F) hv
      (capacity N siteID fit) z).trans (wire_relabel N siteID edgeID portID _ _)
  · have hd := hz.resolve_left hs
    subst v
    simp only [hs,decide_false,Layer.edgeEnd,Views.frame,Frame.subst_eval]
    exact (CellAddressViews.dest_value N siteID (fun _ => 0) siteID edgeID portID (fields F) hv
      (capacity N siteID fit) z).trans (wire_relabel N siteID edgeID portID _ _)

/-- Every exterior port can be read directly from the endpoint directory. -/
theorem attached_value (v : N.Site) (p : Attached N v) :
    value (fun j => (Views.frame F).eval x (.inl (.inr (portID p.val)),j)) = portStart N edgeID portID v p := by
  obtain ⟨p,rfl⟩ := p
  simp only [Views.frame,Frame.subst_eval]
  exact (CellAddressViews.port_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (virtual_rep N F siteID edgeID portID h) (capacity N siteID fit) p).trans (port_relabel N siteID edgeID portID _ _)

/-- The exact incoming width is available before any per-site auxiliary width has been installed. -/
theorem input_size (v : N.Site) :
    value (fun j => (Views.frame F).eval x (.inr (.inr (2,siteID v)),j)) = incoming N v := by
  have hv := CellAddressViews.marker_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (virtual_rep N F siteID edgeID portID h) (capacity N siteID fit) (siteID v) 2
  simpa [Views.frame,incoming,siteSize,guessed_relabel,supplied_relabel] using hv

end Packing.Inherited.Views

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnTileFragments
section
/-! # Six typed public fragment slots per original team and tile

The static descriptors use the original grouped port, the true free port,
or the named end of the unique sewn exterior cable. The physical site
number and both local word starts are read from dynamic addressed columns.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.Tile

open Diagonal.ExternalSew Diagonal.ExternalSew.TileRuns Diagonal.ExternalSew.GridHosts
open CellAddressCircuit Inherited ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {R r field link g V groups copies old : ℕ}

/-- Row-major sparse rectangle, with the six probes varying fastest. -/
def ordinal (R V : ℕ) : (Fin (R+1) × Fin V × Fin 6) ≃ Fin (6*(R+1)*V) :=
  ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv).trans (finCongr (by ring))

/-- Parameter-only fragment operands, with both directory coordinates bounded. -/
structure Item (p m n : ℕ) where
  /-- The previous grouped port whose input contains this interval. -/
  port : Fin p
  /-- First lane of this interval within the previous grouped port. -/
  offset : ℕ
  /-- Number of consecutive lanes in the interval. -/
  span : ℕ
  /-- New port or cable end supplying the interval, when it has a source. -/
  endpoint : Option (End m n)
  /-- First lane within the new supplying port or cable end. -/
  displacement : ℕ

/-- A genuine tile interval in the row-major physical schema. A low cable
endpoint selects the source and a high endpoint selects the destination. -/
def item (count : groups*copies=R+1) (u : Fin (R+1)) (tile : Fin V) (old : ℕ)
    (hg : 0<g) (small : g≤link) (room : r*(2*field+R*link)≤V*g)
    (a : Run R r field link g u tile.val) : Item (groups*V) (old+4*(R+1)*V) ((R+1)*V) :=
  let group := teamBlocks groups copies count u
  let dst := match a.kind with
    | .zero => none
    | .free => some (.inr (finProdFinEquiv (u,tile)))
    | .cable side c => some (Layer.edgeEnd (FourSlot.pieceOrdinal old V hg small (by omega) room c) (!side))
  ⟨finProdFinEquiv (group.1,tile),group.2.val*g+a.first,a.width,dst,(match a.kind with | .free => a.first | _ => 0)⟩

/-- Recover the numerical metadata of the published `copyRows` schema. -/
def Item.target {p m n : ℕ} (a : Item p m n) : Target :=
  match a.endpoint with
  | none => .zero
  | some (.inl (.inl e)) => .wire false e.val
  | some (.inl (.inr e)) => .wire true e.val
  | some (.inr port) => .port port.val

theorem item_metadata (count : groups*copies=R+1) (u : Fin (R+1)) (tile : Fin V) (old : ℕ)
    (hg : 0<g) (small : g≤link) (room : r*(2*field+R*link)≤V*g)
    (a : Run R r field link g u tile.val) :
    let b := item count u tile old hg small room a
    copyRow u tile copies old hg small room a =
      ⟨b.port.val,u.val%copies,b.offset,b.span,b.target,b.displacement⟩ := by
  intro b
  have parts := teamBlocks_coordinates groups copies count u
  have first := congrArg Prod.fst parts
  have second := congrArg Prod.snd parts
  change ((teamBlocks groups copies count) u).1.val = _ at first
  change ((teamBlocks groups copies count) u).2.val = _ at second
  cases h : a.kind with
  | zero | «free» =>
    simp [b,item,copyRow,h,Item.target,finProdFinEquiv_apply_val,first,second,Nat.mul_comm,Nat.add_comm]
  | cable side c =>
    cases side <;> simp [b,item,copyRow,h,Item.target,Layer.edgeEnd,finProdFinEquiv_apply_val,first,second,Nat.mul_comm,Nat.add_comm]

/-- The exact interval installed at one reserved public address. -/
noncomputable def slot (count : groups*copies=R+1) (old : ℕ) (hg : 0<g) (small : g≤link)
    (room : r*(2*field+R*link)≤V*g) (i : Fin (6*(R+1)*V)) :
    Option (Item (groups*V) (old+4*(R+1)*V) ((R+1)*V)) :=
  let a := (ordinal R V).symm i
  ((runs (r:=r) (w:=field) a.1 a.2.1.val hg small)[a.2.2.val]?).map (item count a.1 a.2.1 old hg small room)

/-- Each of the six fixed probes reads exactly the corresponding `copyRows` entry. -/
theorem slot_metadata (count : groups*copies=R+1) (old : ℕ) (hg : 0<g) (small : g≤link)
    (room : r*(2*field+R*link)≤V*g) (u : Fin (R+1)) (v : Fin V) (j : Fin 6) :
    (slot count old hg small room (ordinal R V (u,v,j))).map (fun b =>
      CopyRow.mk b.port.val (u.val%copies) b.offset b.span b.target b.displacement) =
      (copyRows u v copies old hg small room)[j.val]? := by
  unfold slot
  rw [Equiv.symm_apply_apply]
  simp only [copyRows,List.getElem?_map,Option.map_map]
  have h : (fun b => CopyRow.mk b.port.val (u.val%copies) b.offset b.span b.target b.displacement) ∘
      item count u v old hg small room = copyRow u v copies old hg small room := by
    funext a
    exact (item_metadata count u v old hg small room a).symm
  rw [h]

/-- Physical input wires for the old port owner and start, and the new
endpoint start. All three banks use most-significant-first words. -/
structure Inputs (σ : Type*) (p m n w : ℕ) where
  /-- Public bits of the original host site number for each old port. -/
  owner : Fin p → Fin w → σ
  /-- Public bits of the within-site base address of each old port. -/
  oldStart : Fin p → Fin w → σ
  /-- Public bits of the new within-site base address of each cable end or port. -/
  newStart : End m n → Fin w → σ

variable {σ : Type*} {p m n w slots : ℕ} [Fintype σ] (f : Inputs σ p m n w)

/-- The actual source site and interval obtained from the addressed bit columns. -/
def Inputs.parsed (x : σ → Bool) (a : Item p m n) : Parsed :=
  ⟨value (x ∘ f.owner a.port),⟨value (x ∘ f.oldStart a.port)+a.offset,a.span,
    a.endpoint.map fun e => value (x ∘ f.newStart e)+a.displacement⟩⟩

/-- The interval widths and both addressed starts are representable in the public word. -/
def Inputs.Fits (x : σ → Bool) (a : Item p m n) : Prop :=
  value (x ∘ f.oldStart a.port)+a.offset < 2^w ∧ a.span < 2^w ∧
    ∀ e, a.endpoint=some e → value (x ∘ f.newStart e)+a.displacement < 2^w

def lit (v : ℕ) (j : Fin w) : Expr σ := .const (v.testBit (w-1-j.val))

def plus (v : Fin w → σ) (a : ℕ) := addWord (fun j => .input (v j)) (lit a)

def scalar (a : Item p m n) (k : Fin 4) : Fin w → Expr σ :=
  ![(fun j => .input (f.owner a.port j)),plus (f.oldStart a.port) a.offset,lit a.span,
    (match a.endpoint with | none => lit 0 | some e => plus (f.newStart e) a.displacement)] k

def expr (rows : Fin slots → Option (Item p m n)) : Pin slots w → Expr σ
  | (i,c) => match rows i with
    | none => .const false
    | some a => match c with
      | .inl false => .const (decide (0<a.span))
      | .inl true => .const a.endpoint.isSome
      | .inr (k,j) => scalar f a k j

/-- Actual shared Boolean circuit. Each scalar is a selection or one
ordinary word addition with a static lane offset. -/
noncomputable def frame (rows : Fin slots → Option (Item p m n)) : Frame σ (Pin slots w) :=
  (Frame.initial id).step (expr f rows)

private theorem eval_expr (rows : Fin slots → Option (Item p m n)) (x : σ → Bool) (i : Pin slots w) :
    (frame f rows).eval x i = (expr f rows i).eval x := by
  have h : (Frame.initial (id : σ → σ)).eval x = x := funext (Frame.initial_eval id x)
  simp only [frame,Frame.step_eval,h]

omit [Fintype σ] in
private theorem plus_size (v : Fin w → σ) (a : ℕ) (j : Fin w) : (plus v a j).size ≤ 16*w+22 :=
  sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) _

/-- All probes cost linearly in the number of rows and quadratically in
the word width, including every inactive slot. -/
theorem frame_size (rows : Fin slots → Option (Item p m n)) :
    (frame f rows).size ≤ slots*(2+4*w)*(16*w+22) := by
  have each (i : Pin slots w) : (expr f rows i).size ≤ 16*w+22 := by
    obtain ⟨r,b|⟨k,j⟩⟩ := i
    · cases h : rows r <;> cases b <;> simp [expr,h,StatementCircuit.Expr.size]
    · cases h : rows r with
      | none => simp [expr,h,StatementCircuit.Expr.size]
      | some a =>
        simp only [expr,h]
        fin_cases k <;> try first | exact plus_size .. | (change 1≤16*w+22; omega)
        change ((match a.endpoint with | none => lit 0 | some e => plus (f.newStart e) a.displacement) j).size ≤ _
        cases a.endpoint <;> first | exact plus_size .. | (change 1≤16*w+22; omega)
  simpa only [frame,Frame.initial_size,zero_add,Pin,Column,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_sum] using Frame.step_size_le (Frame.initial (id : σ → σ)) (expr f rows) _ each

/-- The active flag is precisely a present interval of positive width. -/
theorem active_iff (rows : Fin slots → Option (Item p m n)) (x : σ → Bool) (i : Fin slots) :
    active ((frame f rows).eval x) i = true ↔ ∃ a, rows i=some a ∧ 0<a.span := by
  cases h : rows i <;> simp [active,eval_expr,expr,h,StatementCircuit.Expr.eval]

omit [Fintype σ] in
private theorem lit_value (x : σ → Bool) (a : ℕ) (fit : a<2^w) : wordValue x (lit (w:=w) a) = a :=
  (ParseRecords.bigValue_testBit w a).trans (Nat.mod_eq_of_lt fit)

omit [Fintype σ] in
private theorem plus_value (x : σ → Bool) (v : Fin w → σ) (a : ℕ) (fit : value (x ∘ v)+a<2^w) :
    wordValue x (plus v a) = value (x ∘ v)+a := by
  have constant := lit_value x a ((Nat.le_add_left _ _).trans_lt fit)
  have sum := addWord_value x (fun j => .input (v j)) (lit a) (by rw [constant]; exact fit)
  change wordValue x (addWord _ _) = wordValue x (fun j => .input (v j)) + a
  simpa only [constant] using sum

/-- For every true address the four emitted words give the actual source
site and the two within-site intervals. -/
theorem parse_eq (rows : Fin slots → Option (Item p m n)) (x : σ → Bool) {i : Fin slots} {a : Item p m n}
    (row : rows i = some a) (fit : f.Fits x a) : parse ((frame f rows).eval x) i = f.parsed x a := by
  have field (j : Fin 4) : word (fun c => (frame f rows).eval x (i,c)) j = wordValue x (scalar f a j) := by
    simp [word,eval_expr,expr,row,wordValue]
  have fst := plus_value x (f.oldStart a.port) a.offset fit.1
  have width := lit_value (w:=w) x a.span fit.2.1
  have owner : word (fun c => (frame f rows).eval x (i,c)) 0 = value (x ∘ f.owner a.port) := (field 0).trans rfl
  have off : word (fun c => (frame f rows).eval x (i,c)) 1 = value (x ∘ f.oldStart a.port)+a.offset :=
    (field 1).trans fst
  have span : word (fun c => (frame f rows).eval x (i,c)) 2 = a.span := (field 2).trans width
  have flag : (frame f rows).eval x (i,.inl true) = a.endpoint.isSome := by simp [eval_expr,expr,row,StatementCircuit.Expr.eval]
  simp only [parse,parseRow,owner,off,span,flag,Inputs.parsed]
  cases ht : a.endpoint with
  | none => rfl
  | some e =>
    have src := plus_value x (f.newStart e) a.displacement (fit.2.2 e ht)
    have last := field 3
    change _ = wordValue x (match a.endpoint with | none => lit 0 | some e => plus (f.newStart e) a.displacement) at last
    rw [ht] at last
    simp only [last,src,Option.isSome_some,ite_true,Option.map_some]

end Packing.SewnField.Fragment.Tile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenTapeCarry
section
/-! # Carrying immutable public record fields across a parallel child merge

Only the owner key of a live frozen row changes when its child is placed in the
larger public site rectangle. One batched lookup per child translates these
keys. Every enable, tag and payload bit is forwarded without an arithmetic
gate, regardless of its field width or the private factor table behind it.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Shortening.PublicParallel PackedHistogram ParseBatchSort VPVNP.VerifierNetwork Crossing
open scoped Classical

/-- One enable and one owner word per row, with independently named immutable payload pins. -/
abbrev Pins (Row Payload : Type*) (d : ℕ) := (Row × (Unit ⊕ Fin d)) ⊕ Payload

variable {Row Payload : Type*} [Fintype Row] [Fintype Payload] {copies V d d' : ℕ}
variable (oldCode : Fin V ↪ Fin (2^d)) (newCode : Fin (copies*V) ↪ Fin (2^d'))
abbrev Source := Fin copies × Pins Row Payload d

noncomputable def lookup (i : Fin copies) :
    Frame (Source (Row := Row) (Payload := Payload) (copies := copies) (d := d)) (Row × Fin d') :=
  PackedLookup.lookup (layout (Fin V) Row) oldCode (fun v => fixed (newCode (flat i v)))
    (fun r j => .input (i,.inl (r,.inr j)))

/-- The degree and the row-padding cost of a single fixed owner translation. -/
def lookupCost (slots queries d d' : ℕ) : ℕ :=
  let b := Nat.clog 2 (slots+queries)
  2^b * ((d+1+d') + ((d'+b)+1+d) + b^2*(24*((d'+b)+1+d)+1) +
    d'*(60*d+16*d'+33) + b^2*(24*(d'+b)+1))

private theorem lookup_size (i : Fin copies) :
    (lookup (Row := Row) (Payload := Payload) oldCode newCode i).size ≤ lookupCost V (Fintype.card Row) d d' := by
  have h := PackedHistogram.queries_size (layout (Fin V) Row)
    (fun v => fixed (σ := Source (Row := Row) (Payload := Payload) (copies := copies) (d := d)) (oldCode v))
    (fun v => fixed (newCode (flat i v))) (fun r j => .input (i,.inl (r,.inr j)))
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [lookup,PackedLookup.lookup,lookupCost,Fintype.card_fin,Nat.mul_one] using h

/-- Contract of the public parallel transfer, including raw payload bits and the exact
site rectangle of every live child record. -/
structure Carries (f : Frame (Fin copies × Pins Row Payload d) (Fin copies × Pins Row Payload d')) : Prop where
  /-- Presence is the original child's computed presence, including live zero-width rows. -/
  active : ∀ x i r, f.eval x (i,.inl (r,.inl ())) = x (i,.inl (r,.inl ()))
  /-- The immutable history payload is preserved bit-for-bit. -/
  payload : ∀ x i z, f.eval x (i,.inr z) = x (i,.inr z)
  /-- A live row naming an old site now names the public parallel copy of the same site. -/
  owner : ∀ x i r (v : Fin V), value (fun j => x (i,.inl (r,.inr j))) = (oldCode v).val →
    value (fun j => f.eval x (i,.inl (r,.inr j))) = (newCode (flat i v)).val

/-- One fixed pass for all child arrays. The explicit cost depends on the public row and
site rectangles and word widths and is independent of the private one-copy data. -/
theorem exists_carry :
    ∃ f : Frame (Fin copies × Pins Row Payload d) (Fin copies × Pins Row Payload d'),
      f.size ≤ 1 + copies * lookupCost V (Fintype.card Row) d d' ∧ Carries oldCode newCode f := by
  obtain ⟨all,hsize,heval⟩ := exists_parallelFrames (lookup (Row := Row) (Payload := Payload) oldCode newCode)
  let pick (z : Fin copies × Pins Row Payload d') : Source (Row := Row) (Payload := Payload) (copies := copies) (d := d) ⊕
      (Σ _ : Fin copies, Row × Fin d') :=
    match z.2 with
    | .inl (r,.inl ()) => .inl (z.1,.inl (r,.inl ()))
    | .inl (r,.inr j) => .inr ⟨z.1,r,j⟩
    | .inr payload => .inl (z.1,.inr payload)
  let f := all.withInput.select pick
  refine ⟨f,?_,⟨?_,?_,?_⟩⟩
  · have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => lookup_size (Row := Row) (Payload := Payload) oldCode newCode i
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hs
    simpa only [f,Frame.select_size,Frame.withInput_size] using hsize.trans (Nat.add_le_add_left hs 1)
  · intro x i r; simp [f,pick]
  · intro x i z; simp [f,pick]
  · intro x i r v hr
    simp only [f,Frame.select_eval,pick,Frame.withInput_eval_inr,heval]
    let request := fun (a : Row) (j : Fin d) => (BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.input (i,Sum.inl (a,Sum.inr j)) : VPVNP.VerifierNetwork.Expr (Fin copies × Pins Row Payload d))
    have h := PackedLookup.lookup_value (layout (Fin V) Row) oldCode
      (fun u => fixed (newCode (flat i u))) request x r v hr
    exact h.trans (fixed_value _ _)

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenTapeRows
section
/-! # Stable record order in the parallel frozen history tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Shortening.PublicParallel ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {R B : Type*}

/-- Static field layout of a list of public records. The stored scalar width
belongs to the producing stage, and need not equal the later owner-key width. -/
structure Schema (R B : Type*) where
  /-- Source order in which this rectangle contributes to each site's row list. -/
  rows : List R
  /-- Each scalar has a fixed relocation role. -/
  tags : R → List Kind
  /-- Bit width at the stage at which the fields were frozen. -/
  width : R → ℕ
  /-- Actual immutable field bits inside the payload part of the pin array. -/
  pin : ∀ r, Fin (tags r).length → Fin (width r) → B

variable {d d' : ℕ} (S : Schema R B)

/-- The scalar and relocation tag actually stored for every field of this record. -/
def Schema.read (x : Pins R B d → Bool) (r : R) : List (Kind × ℕ) :=
  List.ofFn fun i : Fin (S.tags r).length => ((S.tags r)[i],value fun j => x (.inr (S.pin r i j)))

/-- Public owner word of a frozen row. -/
def owner (x : Pins R B d → Bool) (r : R) : ℕ := value fun j => x (.inl (r,.inr j))

/-- Extract the complete list of records tagged by one site, keeping every scalar of each row. -/
def Schema.atSite (x : Pins R B d → Bool) (key : ℕ) : List (List (Kind × ℕ)) :=
  S.rows.filterMap fun r => if x (.inl (r,.inl ())) ∧ owner x r = key then some (S.read x r) else none

/-- All live records belong to an actual named site, and each site's fields are
exactly its chronological sparse directory. -/
structure Schema.Image {V : Type*} (x : Pins R B d → Bool) (id : V ↪ ℕ) (states : V → Site) : Prop where
  /-- Every enabled row has an attained site owner. -/
  owners : ∀ r ∈ S.rows, x (.inl (r,.inl ())) = true → ∃ v, owner x r = id v
  /-- Complete canonical tagged rows, in their physical execution order. -/
  records : ∀ v, S.atSite x (id v) = (states v).rows.map marked

variable {copies V : ℕ} [Fintype R] [Fintype B]
variable (oldCode : Fin V ↪ Fin (2^d)) (newCode : Fin (copies*V) ↪ Fin (2^d'))
variable (f : Frame (Fin copies × Pins R B d) (Fin copies × Pins R B d'))
variable (carry : Carries oldCode newCode f) (x : Fin copies × Pins R B d → Bool)
variable (live : ∀ i r, r ∈ S.rows → x (i,.inl (r,.inl ())) = true → ∃ v, owner (fun z => x (i,z)) r = (oldCode v).val)

include carry in
private theorem read_carry (i : Fin copies) (r : R) :
    S.read (fun z => f.eval x (i,z)) r = S.read (fun z => x (i,z)) r := by
  simp only [Schema.read,carry.payload]

include carry live in
private theorem piece (j i : Fin copies) (v : Fin V) :
    S.atSite (fun z => f.eval x (j,z)) (newCode (flat i v)).val =
      if j=i then S.atSite (fun z => x (j,z)) (oldCode v).val else [] := by
  have equal (u : Fin V) : (newCode (flat j u)).val = (newCode (flat i v)).val ↔ j=i ∧ u=v := by
    simp only [Fin.val_inj,newCode.injective.eq_iff,flat,finProdFinEquiv.injective.eq_iff,Prod.mk.injEq]
  by_cases hi : j=i
  · subst i
    rw [ite_eq_left rfl,Schema.atSite,Schema.atSite]
    apply List.filterMap_congr
    intro r hr
    rw [carry.active,read_carry S oldCode newCode f carry]
    by_cases active : x (j,.inl (r,.inl ())) = true
    · obtain ⟨u,hu⟩ := live j r hr active
      have hv := carry.owner x j r u hu
      change owner (fun z => f.eval x (j,z)) r = _ at hv
      simp only [active,true_and,hu,hv,equal,Fin.val_inj,oldCode.injective.eq_iff]
    · simp [active]
  · rw [ite_eq_right hi,Schema.atSite,List.filterMap_eq_nil_iff]
    intro r hr
    rw [carry.active]
    by_cases active : x (j,.inl (r,.inl ())) = true
    · obtain ⟨u,hu⟩ := live j r hr active
      have hv := carry.owner x j r u hu
      change owner (fun z => f.eval x (j,z)) r = _ at hv
      simp [active,hv,equal,hi]
    · simp [active]

theorem flat_single {A T : Type*} [DecidableEq A] (L : List A) (v : A) (g : A → List T)
    (h : L.Nodup) :
    (L.flatMap fun i => if i=v then g i else []) = if v ∈ L then g v else [] := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp h
    by_cases ha : a=v
    · subst a; simp [ih nd,absent]
    · simp [ha,Ne.symm ha,ih nd]

include carry live in
/-- On a retained site, the global parallel tape contains exactly the one old child's
complete row list. The other child rectangles contribute no fields. -/
theorem parallel_rows (i : Fin copies) (v : Fin V) :
    (List.finRange copies).flatMap (fun j => S.atSite (fun z => f.eval x (j,z)) (newCode (flat i v)).val) =
    S.atSite (fun z => x (i,z)) (oldCode v).val := by
  simp_rw [piece S oldCode newCode f carry x live _ i v]
  simpa using flat_single (List.finRange copies) i (fun j => S.atSite (fun z => x (j,z)) (oldCode v).val)
    (List.nodup_finRange _)

include carry live in
/-- Fresh seed or relay names outside the retained rectangle have no inherited records. -/
theorem fresh_rows (key : ℕ) (fresh : ∀ i v, (newCode (flat i v)).val ≠ key) :
    (List.finRange copies).flatMap (fun j => S.atSite (fun z => f.eval x (j,z)) key) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro j _
  rw [Schema.atSite,List.filterMap_eq_nil_iff]
  intro r hr
  rw [carry.active]
  by_cases active : x (j,.inl (r,.inl ())) = true
  · obtain ⟨u,hu⟩ := live j r hr active
    have hv := carry.owner x j r u hu
    change owner (fun z => f.eval x (j,z)) r = _ at hv
    simp [active,hv,fresh]
  · simp [active]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenTapeAssembly
section
/-! # Parallel child rectangles and chronological appends on the actual pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open ParseBatchSort VPVNP.VerifierNetwork Crossing
open scoped Classical

variable {R B R' B' σ : Type*} {d k : ℕ} (S : Schema R B) (T : Schema R' B')

/-- Parallel physical array. Old records and field-bit references keep their original
within-child order, and each child receives its own disjoint rectangle. -/
def Schema.parallel (k : ℕ) : Schema (Fin k × R) (Fin k × B) where
  rows := (List.finRange k).flatMap fun i => S.rows.map (i,·)
  tags z := S.tags z.2
  width z := S.width z.2
  pin z j u := (z.1,S.pin z.2 j u)

/-- Renaming between the parallel public rectangle's pins and the individual child arrays. -/
def parallelPin : Pins (Fin k × R) (Fin k × B) d → Fin k × Pins R B d
  | .inl (⟨i,r⟩,z) => (i,.inl (r,z))
  | .inr ⟨i,b⟩ => (i,.inr b)

/-- Restricting the parallel array to one owner is the concatenation of the
corresponding restrictions of its child rectangles, in chronological order. -/
theorem Schema.parallel_at (x : Fin k × Pins R B d → Bool) (key : ℕ) :
    (S.parallel k).atSite (x ∘ parallelPin) key =
      (List.finRange k).flatMap fun i => S.atSite (fun z => x (i,z)) key := by
  simp only [Schema.parallel,Schema.atSite,List.filterMap_flatMap,List.filterMap_map,Schema.read,owner,
    parallelPin,Function.comp_def]
  rfl

/-- Concatenate two physical row blocks. The first block's observation order
precedes the second, even when both contribute to a single site. -/
def Schema.append : Schema (R ⊕ R') (B ⊕ B') where
  rows := S.rows.map Sum.inl ++ T.rows.map Sum.inr
  tags := Sum.elim S.tags T.tags
  width := Sum.elim S.width T.width
  pin
    | .inl r,j,u => .inl (S.pin r j u)
    | .inr r,j,u => .inr (T.pin r j u)

/-- The chronological splice is a fixed relabeling of pins. -/
def appendPin : Pins (R ⊕ R') (B ⊕ B') d → Pins R B d ⊕ Pins R' B' d
  | .inl (.inl r,z) => .inl (.inl (r,z))
  | .inl (.inr r,z) => .inr (.inl (r,z))
  | .inr (.inl b) => .inl (.inr b)
  | .inr (.inr b) => .inr (.inr b)

/-- Source order at one site after the splice, including the row boundaries. -/
theorem Schema.append_at (x : Pins R B d → Bool) (y : Pins R' B' d → Bool) (key : ℕ) :
    (S.append T).atSite (Sum.elim x y ∘ appendPin) key = S.atSite x key ++ T.atSite y key := by
  simp only [Schema.append,Schema.atSite,List.filterMap_append,List.filterMap_map,Function.comp_def,
    Schema.read,owner,appendPin,Sum.elim_inl,Sum.elim_inr]
  rfl

variable [Fintype R] [Fintype B] [Fintype R'] [Fintype B'] [Fintype σ]

/-- Put a carried child pin array into the concrete parallel tape without a gate. -/
noncomputable def parallelFramePins (f : Frame σ (Fin k × Pins R B d)) : Frame σ (Pins (Fin k × R) (Fin k × B) d) :=
  f.select parallelPin

/-- Combine the physical emitters for two successive immutable blocks. -/
noncomputable def appendFrame (f : Frame σ (Pins R B d)) (g : Frame σ (Pins R' B' d)) :
    Frame σ (Pins (R ⊕ R') (B ⊕ B') d) := (parallelFrame f g).select appendPin

/-- No gate rewrites an existing row while assembling the two output blocks. -/
theorem appendFrame_size (f : Frame σ (Pins R B d)) (g : Frame σ (Pins R' B' d)) :
    (appendFrame f g).size = f.size+g.size := by simp [appendFrame]

/-- The executable chronological append gives exactly the two semantic row lists. -/
theorem appendFrame_at (f : Frame σ (Pins R B d)) (g : Frame σ (Pins R' B' d)) (x : σ → Bool) (key : ℕ) :
    (S.append T).atSite ((appendFrame f g).eval x) key = S.atSite (f.eval x) key ++ T.atSite (g.eval x) key := by
  have eval : (appendFrame f g).eval x = Sum.elim (f.eval x) (g.eval x) ∘ appendPin := by
    funext z
    rcases z with ⟨(r|r),j⟩ | (b|b) <;> simp [appendFrame,appendPin]
  rw [eval,S.append_at]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0355x0
section


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorNativeArena
section
/-! # Numeric room and source preservation for real compressed cell windows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM FragmentBucket Diagonal.ExternalSew.Fragments

/-- The length-only fragment allocation makes every sorted descriptor, live
bit, report and output cursor fit. The compact cell extent can be bounded
using the binary gap encoding independently of the global number of cells. -/
theorem room_from_arena {w : ℕ} (a : FragmentArena.Layout) (c first tb outLen : ℕ)
    (ss : List Span) (tail : List Bool) (cell : c<a.cells) (rows : first+ss.length≤a.capacity)
    (sources : ∀ r ∈ ss, r.source+r.bits.length≤a.start) (reports : tb+tail.length≤a.start)
    (extent : outLen≤a.stride) (fits : a.limit≤2^w) :
    Room w (a.triples+3*first) tb (a.external+c*a.stride) outLen ss tail := by
  have prod := Nat.mul_le_mul_right a.stride (Nat.succ_le_of_lt cell)
  rw [Nat.succ_mul] at prod
  have scale := Nat.mul_le_mul_left 3 rows
  rw [Nat.mul_add] at scale
  have endTable : a.triples+3*first+3*ss.length≤a.external := by
    dsimp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors]; omega
  have low : a.start≤a.external := by
    dsimp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors,FragmentArena.Layout.triples,
      FragmentArena.Layout.pairs,FragmentArena.Layout.quads]; omega
  have endDst : a.external+c*a.stride+outLen<a.limit := by
    dsimp only [FragmentArena.Layout.limit,FragmentArena.Layout.counts]; omega
  have output := endDst.trans_le fits
  refine ⟨by omega,fun r hr => ?_,by omega,output,Or.inl (by omega),fun r hr => Or.inl ?_,Or.inl (by omega)⟩
  · have := sources r hr; omega
  · have := sources r hr; omega

/-- Every live and report bit preceding the bucket's three writable arrays
survives the full native count, prefix and scatter program. -/
theorem stored_from_initial {w : ℕ} {l : FragmentBucket.Layout} {tag : Fin l.rows → Fin l.cells}
    {before : NatState} {s : Bank w} {m : Memory w} (q : Fin l.rows → Quad) (data : ℕ → ℕ → Bool)
    (c : Fin l.cells) (qs : List Quad) (enumeration : List.ofFn q=qs) (owner : ∀ i, (tag i).val=(q i).cell)
    (result : Result l tag (fun i => FragmentRows.fieldValue (q i)) before (.ofWords s m))
    (reads : ∀ r ∈ spans qs data c.val, ∀ j : Fin r.bits.length, before.mem (r.source+j.val)=r.bits[j].toNat)
    (tb : ℕ) (tail : List Bool) (report : ∀ i : Fin tail.length, before.mem (tb+i.val)=tail[i].toNat)
    (bankEnd : ℕ) (banks : ∀ r ∈ spans qs data c.val, r.source+r.bits.length≤bankEnd) (reportEnd : tb+tail.length≤bankEnd)
    (separation : bankEnd≤l.pairs ∧ bankEnd≤l.triples ∧ bankEnd≤l.cursors) :
    Stored m (l.triples+3*start tag c.val) tb (spans qs data c.val) tail := by
  have keep (j : ℕ) (hj : j<bankEnd) : (m j).val=before.mem j :=
    result.other j (Or.inl (hj.trans_le separation.1)) (Or.inl (hj.trans_le separation.2.1))
      (Or.inl (hj.trans_le separation.2.2))
  apply stored_from_bucket q data c qs enumeration owner result _ tb tail
  · intro i hi
    rw [keep _ (by omega)]
    exact report ⟨i,hi⟩
  · intro r hr i hi
    have := banks r hr
    rw [keep _ (by omega)]
    exact reads r hr ⟨i,hi⟩

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAFragmentControlRoom
section
/-! # Machine word bounds for the fragment writer's control table -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace RoutingISA.FragmentArena

/-- Each fragment control fits the machine word when the complete allocation
does. A positive cell count provides a reserved window of at least one stride. -/
theorem Layout.controls_fit (l : Layout) {w : ℕ} (old : ℕ → ℕ) (room : l.limit < 2^w)
    (cells : 0 < l.cells) (oldFit : ∀ j < 37, old j < 2^w) (j : ℕ) (hj : j < 37) :
    l.controls old j < 2^w := by
  have stride := Nat.le_mul_of_pos_left l.stride cells
  simp only [limit, counts, external, cursors, triples, pairs, quads] at room
  unfold controls
  split <;> first
    | exact oldFit j hj
    | omega
    | simp only [counts, external, cursors, triples, pairs, quads]
      omega

end RoutingISA.FragmentArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketSupplementalProducerRows
section
/-! # Both supplemental input tables name the same actual owned cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement.Batch

open VPVNP.BurstRAM TypedTaskBuilder CellSparse


variable {Site : Type} {w : ℕ} (l : CellControlRows.Layout)

/-- Four physical control scalars at the global cell number, together with the
address of the last four descriptor triples read from the sorted section markers. -/
def cellLayout (mem : ℕ → ℕ) (c : ℕ) : Supplement.Layout :=
  ⟨l.sorted+mem (l.sorted+l.padded+(l.stops+c))-12,l.supplemental+l.stride*c,
    l.counters+2*c,l.merged+c,l.reportWords⟩

/-- Select the cell in true compact owner order and use the physical sorted geometry,
external bit pointer, scratch and burst bases of the actual seven-word producer. -/
noncomputable def produced (mem : ℕ → ℕ) (p : ℕ → Placed Site) (geom : ℕ → ℕ)
    (extra : ℕ → List Record) (j : ℕ) : Owned Site :=
  let c := globalCell l.toLayout mem j
  ⟨l.atCell mem p c,cellLayout l mem c,geom c,extra c,l.call c⟩

private theorem before_eq (orig next : ℕ → ℕ) (owners : ∀ c < l.cells, l.owner next c = l.owner orig c)
    (k : ℕ) (hk : k ≤ l.cells) : l.before next k = l.before orig k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [TypedTaskBuilder.Layout.before,TypedTaskBuilder.Layout.before,ih (by omega),owners k (by omega)]

/-- Native owner compaction at two different stages returns the same original cell
when the two stages read the same ownership words. -/
theorem same_global (orig next : ℕ → ℕ) (owners : ∀ c < l.cells, l.owner next c = l.owner orig c)
    {j : ℕ} (hj : j < l.before next l.cells) :
    globalCell l.toLayout next j = globalCell l.toLayout orig j := by
  let c := globalCell l.toLayout next j
  obtain ⟨hc,ho,rank⟩ := global_spec l.toLayout next hj
  have own : l.owner orig c=l.team := (owners c hc).symm.trans ho
  have idx : l.before orig c=j := (before_eq l orig next owners c hc.le).symm.trans rank
  exact (idx ▸ global_at l.toLayout orig hc own).symm

set_option maxRecDepth 3000 in
/-- The real compact control table and later seven-word task producer supply both
initial rows of the supplemental scanner. Only the intervening sidecar's preservation
of physical owner/control cells and numeric separation of the task-writer destinations
are needed. The placement's reserved descriptor prefix ends at the computed tail. -/
theorem producer_rows (orig next : ℕ → ℕ) (m : Memory w) (p : ℕ → Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List Record) (controlFit : l.Room w) (taskFit : l.toLayout.Room next w)
    (physical : readings m = l.toLayout.published next)
    (owners : ∀ c < l.cells, l.owner next c = l.owner orig c)
    (held : ∀ j < l.before orig l.cells, ∀ k < 4, next (l.four+4*j+k) = l.published orig (l.four+4*j+k))
    (apart : ∀ j < l.before next l.cells, ∀ k < 4, ¬ l.outputAt (l.four+4*j+k))
    {j : ℕ} (hj : j < l.before next l.cells) :
    let c := globalCell l.toLayout next j
    let o := produced l next p geom extra j
    next (l.sorted+l.padded+c) < next (l.sorted+l.padded+(l.stops+c)) →
    next (l.sorted+l.padded+(l.stops+c))-next (l.sorted+l.padded+c)-1 = 3*((p c).parts.length+3) →
    next (l.offsets+2*l.cables+c)+next (l.tails+c) = (p c).external.length →
    o.typed.Stored m l.tasks j ∧
      WordsAt (readings m) (l.four+4*j) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords] ∧
      o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length = o.layout.tail := by
  intro c o order span wires
  have row := augmented_stored l.toLayout next p (cellLayout l next) geom extra taskFit m physical hj order span wires
  have oldRank := hj.trans_eq (before_eq l orig next owners l.cells le_rfl)
  have ctrl := (CellControlRows.published_rows l orig controlFit oldRank).2
  have same := same_global l orig next owners hj
  rw [←same] at ctrl
  refine ⟨row,?_,?_⟩
  · change WordsAt (readings m) (l.four+4*j) (l.rowFour c)
    intro k
    have lt : k.val < 4 := k.isLt
    let a := l.four+4*j+k.val
    have clear := apart j hj k.val lt
    have frame : a ≠ l.frame+90 := fun eq => clear (.inr (.inr eq))
    rw [physical,TypedTaskBuilder.Layout.published,Function.update_of_ne frame,
      l.toLayout.image_outside next l.cells le_rfl a clear,held j oldRank k.val lt]
    exact ctrl k
  · let q := l.atCell next p c
    have chunks := supplemented_length q (cellLayout l next c) (geom c) (extra c)
    change (prefixChunks q++tailChunks (cellLayout l next c) q (geom c) (extra c)).length = (p c).parts.length+3 at chunks
    rw [List.length_append,show (tailChunks (cellLayout l next c) q (geom c) (extra c)).length = 4 from rfl] at chunks
    rw [CellPacket.descriptors_length]
    change l.sorted+next (l.sorted+l.padded+c)+1+3*(prefixChunks q).length = l.sorted+next (l.sorted+l.padded+(l.stops+c))-12
    omega

end RoutingISA.CellPacket.Supplement.Batch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryGateBudget
section
/-! # Gate charges of both public sparse word and descriptor sorts

The complete assembler has near-linear cost in the number of live public words,
chunk slots and site records, up to the logarithmic word and sorting widths.
The bounds do not depend on private body lengths, multiplicities or field values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open VPVNP.VerifierNetwork PackedHistogram ParseBatchSort Packing.Word
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

namespace LiveWords



/-- Gate overhead of one batched histogram, including its padding and return sort. -/
def histogramBudget (s C k w : ℕ) :=
  let b := Nat.clog 2 (s+C)
  2^b * ((k+1+w) + ((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) +
    w*(60*k+16*w+33) + b^2*(24*(w+b)+1))

private theorem counts_size {E : Type*} [Fintype E] {s C k w : ℕ} (n : Fin s → ℕ) :
    (counts s C k w E n).size ≤ histogramBudget s C k w := by
  have h := queries_size (layout (Fin s) (Fin C)) (fun j i => (StatementCircuit.Expr.input (.inl (j,i)) : Expr (Input s k w E)))
    (fun j => scalar w (n j)) (fun c => scalar k c.val) 1 le_rfl
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [counts,histogramBudget,Fintype.card_fin,mul_one] using h

/-- The upstream geometry gates run once, both weighted cell counts use sparse
histograms, and all public word and owner pins are emitted with one gate per bit. -/
theorem frame_size {σ E : Type*} [Fintype σ] [Fintype E] {s C k w N M : ℕ}
    (up : Frame σ (Input s k w E)) (boxes rows : Fin s → ℕ)
    (data : Fin N → Owner s C × Atom E C) (chunk : Fin M → Owner s C) :
    (frame up boxes rows data chunk).size ≤ up.size + 2*histogramBudget s C k w +
      N*(k+w) + M*k + Fintype.card E*w + 1 := by
  have hb := counts_size (E := E) (C := C) (k := k) (w := w) boxes
  have hr := counts_size (E := E) (C := C) (k := k) (w := w) rows
  have h (i : Schema.Pins N M k w E) : (emit data chunk i).size ≤ 1 := by
    rcases i with ⟨i,j|j⟩ | ⟨i,j⟩ | ⟨e,j⟩ | u
    · cases h : (data i).1 <;> simp [emit,ownerBit,h,scalar,PackedHistogram.fixed,StatementCircuit.Expr.size]
    · cases h : (data i).2 <;> simp [emit,atomBit,h,scalar,PackedHistogram.fixed,StatementCircuit.Expr.size]
    · cases h : chunk i <;> simp [emit,ownerBit,h,scalar,PackedHistogram.fixed,StatementCircuit.Expr.size]
    · rfl
    · rfl
  have st := Frame.step_size_le (prepare boxes rows C k w E) (emit data chunk) 1 h
  simp only [prepare,Frame.withInput_size,Crossing.parallelFrame_size,Schema.Pins,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,mul_one] at st
  simp only [frame,Frame.subst_size]
  exact (Nat.add_le_add_left st _).trans (by omega)

end LiveWords

namespace Schema



/-- Inserting real markers and padding, expanding owner keys over triples and
retaining the operand bank all cost one gate per emitted input bit. -/
theorem source_size {σ E : Type*} [Fintype σ] [Fintype E] {N M k w : ℕ} (C p d : ℕ)
    (upstream : Frame σ (Pins N M k w E)) :
    (source C p d upstream).size ≤ upstream.size + 2^p*(k+w) + 2^d*k + Fintype.card E*w+1 := by
  have h (i : Columns p d k w E) : (field C N M p d k w E i).size ≤ 1 := by
    rcases i with ⟨i,j|j⟩ | ⟨i,j⟩ | ⟨e,j⟩ | u
    · cases he : Markers.row C N i.val <;> simp [field,keyPin,he,StatementCircuit.Expr.size]
    · cases he : Markers.row C N i.val <;> simp [field,valuePin,he,StatementCircuit.Expr.size]
    · cases he : Markers.row C (coords M).length i.val <;> simp [field,keyPin,he,StatementCircuit.Expr.size]
    · rfl
    · rfl
  have h := Frame.step_size_le upstream (field C N M p d k w E) 1 h
  simp only [Columns,Stable.Input,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,
    mul_one] at h
  exact h.trans_eq (by omega)

/-- The inclusive span uses a subtraction and an addition. Other descriptor
fields use fewer expression nodes, even for a private box. -/
theorem expression_nodes_le {C N M p : ℕ} {E : Type*} (d : ℕ) (fit : C+N+C ≤ 2^p)
    (dest H : ℕ) (ref : Fin M → Reference N E) (i : Fin (2^d)) :
    (expression C d fit dest H ref i).nodes ≤ 5 := by
  unfold expression
  cases Markers.row C (coords M).length i.val with
  | data z =>
    let r := (coords M)[z.val]
    change ((ref r.1).fields fit dest H r.2).nodes ≤ 5
    rcases r with ⟨t,j⟩
    cases he : ref t <;> fin_cases j <;> norm_num [Reference.fields,publicDescriptor,privateDescriptor,
      addressExpr,extentExpr,WidthExpr.nodes]
  | _ => exact (by decide : 1 ≤ 5)

/-- Full sorter and three-word descriptor arithmetic after the sparse live word
pins. Both Batcher circuits retain the same upstream frame by fanout. -/
theorem joint_budget {σ E : Type*} [Fintype σ] [Fintype E] {C N M k w p d : ℕ}
    (upstream : Frame σ (Pins N M k w E)) (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (ref : Fin M → Reference N E) :
    (joint (source C p d upstream) (expression C d fit dest H ref)).size ≤
      upstream.size + 2^p*(k+w) + 2^d*k + Fintype.card E*w + 1 +
      (sortedFrame p k w).size + (sortedFrame d k w).size + 1 + 5*2^d*(100*(w+1)^2) := by
  have h := joint_size (source C p d upstream) (expression C d fit dest H ref)
  have hs := source_size C p d upstream
  have hn := Finset.sum_le_sum (s := Finset.univ) (fun i _ => expression_nodes_le d fit dest H ref i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hn
  change (∑ i, (expression C d fit dest H ref i).nodes) ≤ 2^d*5 at hn
  rw [Nat.mul_comm (2^d) 5] at hn
  exact h.trans (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ hn))

end Schema
end CellPacketGeometry

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryLiveTemplate
section
/-! # Fixed source pins for all actual public site-word records

One slot per row-code word is selected from the shared record emitter. Its local
count prefix is omitted. Cell headers use the genuine dynamic box and row counts,
and the report vectors retain their fixed list lengths and actual numeric addresses.
Private box bodies contribute no source word and no geometry gate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open CellSparse Packet Packing.BankPacket Packing.Word

variable {E I Orig : Type} {s C : ℕ}
variable {α β γ δ η : Type*}

/-- The static types of the cell's public operand fields. -/
structure Template (E I Orig : Type) (s C : ℕ) where
  /-- Box tags and fixed one-copy crossing metadata, in per-site order. -/
  boxes : Fin s → List (Source.Box Orig)
  /-- Each typed per-site record has a fixed number of scalar arithmetic operands. -/
  format : Fin s → List (RecordCode I)
  /-- Source operand containing this cell's number of private assignment bits. -/
  privateWires : Fin C → E
  /-- Fixed list shapes of the reported gadget subtotals and their address operands. -/
  reports : Fin C → List (List E)

/-- Output word of the shared sparse site-record emitter. -/
abbrev Template.RowPin (T : Template E I Orig s C) := Σ i : Fin s, Fin (tape (T.format i)).length

/-- Numeric fields in the public word table after adjoining the shared row outputs. -/
abbrev Template.Fields (T : Template E I Orig s C) := E ⊕ T.RowPin

/-- The typed sparse directory on the branch determined by the input operand values. -/
def Template.directory (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (args : E → ℕ) (fields : Fin s → I → ℕ) : SiteWords.Directory (Fin s) Orig C where
  sites := List.finRange s
  owner := owner
  boxes := T.boxes
  rows i := (T.format i).map (RecordCode.read (fields i))
  privateWires c := args (T.privateWires c)
  reports c := (T.reports c).map (List.map args)

/-- Interpretation of both kinds of upstream word pin. -/
def Template.arguments (T : Template E I Orig s C) (args : E → ℕ) (fields : Fin s → I → ℕ) :
    T.Fields → ℕ :=
  Sum.elim args fun z => ((tape (T.format z.1))[z.2.val]).eval (fields z.1)

def reportAtoms (T : Template E I Orig s C) (c : Fin C) : List (Atom T.Fields C) :=
  .literal (T.reports c).length :: (T.reports c).flatMap (fun v =>
    .literal v.length :: v.map (fun e => .field (.inl e)))

def rowAtoms (T : Template E I Orig s C) (i : Fin s) : List (Atom T.Fields C) :=
  ((List.finRange (tape (T.format i)).length).drop 1).map (fun j => .field (.inr ⟨i,j⟩))

def group (xs : List α) (owner : α → β) (values : α → List γ) : List (β × γ) :=
  xs.flatMap fun i => (values i).map (Prod.mk (owner i))

/-- Fixed array of geometry pins before adding the cell markers. Input-dependent
labels and operands change values but never change the array length or order. -/
def Template.atoms (T : Template E I Orig s C) : List (Owner s C × Atom T.Fields C) :=
  group (List.finRange C) Sum.inr (fun c => [.field (.inl (T.privateWires c)),.boxes c]) ++
  group (List.finRange s) Sum.inl (fun i => (SiteWords.boxWords (T.boxes i)).map Atom.literal) ++
  group (List.finRange C) Sum.inr (fun c => [.rows c]) ++
  group (List.finRange s) Sum.inl (rowAtoms T) ++ group (List.finRange C) Sum.inr (reportAtoms T)

private theorem group_values (xs : List α) (owner : α → β) (values : α → List γ)
    (f : β → δ) (g : γ → η) : (group xs owner values).map (Prod.map f g) =
      group xs (f ∘ owner) (fun i => (values i).map g) := by
  simp [group,List.map_flatMap,List.map_map,Function.comp_def]

/-- The batched site histogram is the length of the actual stable cell list. -/
theorem merged_length {A : Type*} (owner : Fin s → Fin C) (boxes : Fin s → List A) (c : Fin C) :
    total owner (fun i => (boxes i).length) c = ((SiteWords.owned c owner (List.finRange s)).flatMap boxes).length := by
  have h := Packing.BankBoxOrdinal.table_length (fun i => (owner i).val) boxes c.val
  rw [Packing.BankBoxOrdinal.table_eq_filtered] at h
  simpa only [total,SiteWords.owned,Fin.val_inj] using h.symm

/-- Evaluating every fixed public source word gives the exact typed global sparse
stream, including the dynamic merged list counts. -/
theorem Template.atoms_eval (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (args : E → ℕ) (fields : Fin s → I → ℕ) :
    let eval := Atom.eval owner (fun i => (T.boxes i).length) (fun i => (T.format i).length)
      (T.arguments args fields)
    T.atoms.map (Prod.map (Sum.elim owner id) eval) = (T.directory owner args fields).words := by
  intro eval
  let D := T.directory owner args fields
  have hboxes (c) : total owner (fun i => (T.boxes i).length) c = (D.cellBoxes c).length :=
    merged_length owner T.boxes c
  have hrows (c) : total owner (fun i => (T.format i).length) c = (D.cellRecords c).length := by
    simpa [D,Template.directory,SiteWords.Directory.cellRecords] using
      merged_length owner (fun i => (T.format i).map (RecordCode.read (fields i))) c
  have hr (i : Fin s) : (rowAtoms T i).map eval = (D.rows i).flatMap Packet.record := by
    let xs := tape (T.format i)
    have idx : (List.finRange xs.length).map (fun j => xs[j.val].eval (fields i)) = xs.map (WidthExpr.eval (fields i)) := by
      simpa only [List.map_map,List.get_eq_getElem,Function.comp_def] using
        congrArg (List.map (WidthExpr.eval (fields i))) (List.map_get_finRange xs)
    have tail := congrArg (List.drop 1) ((idx.trans (tape_eval (fields i) (T.format i))))
    simpa only [rowAtoms,List.map_map,List.map_drop,Function.comp_def,eval,Atom.eval,arguments,Sum.elim_inr,
      Packet.fieldList,List.drop_succ_cons,List.drop_zero,D,Template.directory,xs] using tail
  have ht (c : Fin C) : (reportAtoms T c).map eval = Packet.fieldList Packet.vector (D.reports c) := by
    simp [reportAtoms,eval,Atom.eval,arguments,D,Template.directory,Packet.fieldList,Packet.vector,
      List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
  have head (c : Fin C) : ([.field (.inl (T.privateWires c)),.boxes c] : List (Atom T.Fields C)).map eval =
      [D.privateWires c,(D.cellBoxes c).length] := by simp [eval,Atom.eval,arguments,D,directory,hboxes c]
  have count (c : Fin C) : ([.rows c] : List (Atom T.Fields C)).map eval = [(D.cellRecords c).length] := by
    simp only [List.map_cons,List.map_nil,eval,Atom.eval,hrows]
  have box (i : Fin s) : ((SiteWords.boxWords (T.boxes i)).map Atom.literal).map eval =
      SiteWords.boxWords (T.boxes i) := by simp [eval,List.map_map,Function.comp_def,Atom.eval]
  change _ = D.words
  simp only [atoms,List.map_append,group_values,head,box,count,hr,ht]
  rfl

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryLiveFrame
section
/-! # The record and scalar pin frame for the native sparse packet initializer

The public row tape is generated from its shared arithmetic record-code frame.
A second shared stage computes the two owner histograms. The circuit and its
output pin numbering are fixed before the owner and operand values are supplied.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open VPVNP.VerifierNetwork Packing.BankPacket Packing.Word ParseBatchSort
open CellSparse CellSparse.Packet

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C k w M : ℕ}

/-- Input frame containing the actual site labels, local scalar operands, validation
bit, and the geometry fields used by each typed site record emitter. -/
abbrev Base (s k w : ℕ) (E I : Type) := Input s k w E ⊕ (Fin s × I × Fin w)

private def rowSelect (T : Template E I Orig s C) :
    Input s k w T.Fields → Base s k w E I ⊕ (T.RowPin × Fin w)
  | .inl a => .inl (.inl (.inl a))
  | .inr (.inl (.inl e,j)) => .inl (.inl (.inr (.inl (e,j))))
  | .inr (.inl (.inr z,j)) => .inr (z,j)
  | .inr (.inr u) => .inl (.inl (.inr (.inr u)))

/-- Generate all tagged record words in parallel, including their physical base and
stride operands. All owner pins, scalar fields and the validity wire survive. -/
theorem Template.emitRows (T : Template E I Orig s C) (up : Frame σ (Base s k w E I)) :
    ∃ f : Frame σ (Input s k w T.Fields),
      f.size ≤ up.size + 1 + (∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes)*(100*(w+1)^2) ∧
      ∀ x, let g := up.eval x
        let args := fun e => value fun j => g (.inl (.inr (.inl (e,j))))
        let fields := fun i a => value fun j => g (.inr (i,a,j))
        (∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (fields z.1)) →
        (∀ i j, f.eval x (.inl (i,j)) = g (.inl (.inl (i,j)))) ∧
        (∀ e, value (fun j => f.eval x (.inr (.inl (e,j)))) = T.arguments args fields e) ∧
        f.eval x (.inr (.inr ())) = g (.inl (.inr (.inr ()))) := by
  classical
  let selector := Frame.initial (Sum.inr : Fin s × I × Fin w → Base s k w E I)
  obtain ⟨words,size,eval⟩ := exists_tapeFrame T.format w selector
  let f := (words.withInput.select (rowSelect T)).subst up
  refine ⟨f,?_,?_⟩
  · simpa [f,selector,Frame.subst_size,Nat.add_assoc] using Nat.add_le_add_left size up.size
  · intro x g args fields fit
    refine ⟨fun i j => ?_,fun e => ?_,?_⟩
    · simp [f,g,rowSelect]
    · cases e with
      | inl e => simp [f,g,args,rowSelect,Template.arguments]
      | inr z =>
        have hfields : (fun i => value (fun j => selector.eval g (z.1,i,j))) = fields z.1 := by
          funext i; simp [selector,fields]
        have he := eval g z (hfields.symm ▸ fit z)
        rw [hfields,←tape_eval] at he
        simpa [f,g,rowSelect,Template.arguments,List.getElem?_eq_getElem z.2.isLt] using he
    · simp [f,g,rowSelect]

/-- One fixed live geometry frame for every runtime site assignment and fitted set
of operands. It exposes the genuine public stream, chunk owner keys, all site slot
operands and the original profile validity result. -/
theorem Template.exists_liveFrame (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (chunk : Fin M → Owner s C) :
    ∃ f : Frame σ (Schema.Pins T.atoms.length M k w T.Fields),
      f.size ≤ up.size + 1 + (∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes)*(100*(w+1)^2) +
        2*histogramBudget s C k w + T.atoms.length*(k+w) + M*k + Fintype.card T.Fields*w + 1 ∧
      ∀ x (owner : Fin s → Fin C), let g := up.eval x
        let args := fun e => value fun j => g (.inl (.inr (.inl (e,j))))
        let fields := fun i a => value fun j => g (.inr (i,a,j))
        let D := T.directory owner args fields
        (∀ i, value (fun j => g (.inl (.inl (i,j)))) = (owner i).val) → C < 2^k →
        (∀ c, (D.cellBoxes c).length < 2^w) → (∀ c, (D.cellRecords c).length < 2^w) →
        (∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (fields z.1)) →
        (∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2 = .literal n → n < 2^w) →
        (∀ i : Fin T.atoms.length, (D.words[i.val]?).map (fun t => (t.1.val,t.2)) =
          some (value (fun j => f.eval x (.inl (i,.inl j))),value (fun j => f.eval x (.inl (i,.inr j))))) ∧
        (∀ i, value (fun j => f.eval x (.inr (.inl (i,j)))) = ((chunk i).elim owner id).val) ∧
        (∀ e, value (fun j => f.eval x (.inr (.inr (.inl (e,j))))) = T.arguments args fields e) ∧
        f.eval x (.inr (.inr (.inr ()))) = g (.inl (.inr (.inr ()))) := by
  classical
  obtain ⟨pre,ps,rows⟩ := T.emitRows up
  let boxes := fun i => (T.boxes i).length
  let num := fun i => (T.format i).length
  let data := fun i : Fin T.atoms.length => T.atoms[i.val]
  let f := frame pre boxes num data chunk
  refine ⟨f,?_,?_⟩
  · have h := frame_size pre boxes num data chunk
    dsimp only [f]
    omega
  intro x owner g args fields D keys small bf rf fit lit
  obtain ⟨prKeys,prArgs,valid⟩ := rows x fit
  have key (i) : value (fun j => pre.eval x (.inl (i,j))) = (owner i).val :=
    (congrArg value (funext (prKeys i))).trans (keys i)
  have boxesFit (c) : total owner boxes c < 2^w := by
    rw [show total owner boxes c = (D.cellBoxes c).length from merged_length ..]; exact bf c
  have rowsFit (c) : total owner num c < 2^w := by
    have eqn := merged_length owner (fun i => (T.format i).map (RecordCode.read (fields i))) c
    simp only [List.length_map] at eqn
    exact eqn.trans_lt (rf c)
  obtain ⟨hk,hw,hr,kept⟩ := frame_values pre boxes num data chunk x owner key small boxesFit rowsFit lit
  have stream := T.atoms_eval owner args fields
  have args' : (fun e => value (fun j => pre.eval x (.inr (.inl (e,j))))) = T.arguments args fields := funext prArgs
  refine ⟨fun i => ?_,hr,fun e => ?_,?_⟩
  · have eqn := congrArg (fun ls : List (Fin C × ℕ) => ls[i.val]?) stream
    rw [List.getElem?_map,List.getElem?_eq_getElem i.isLt, Option.map_some] at eqn
    change (D.words[i.val]?).map _ = _
    rw [← eqn, Option.map_some,hk,hw,args']
    rfl
  · exact (congrArg value (funext fun j => kept (.inl (e,j)))).trans (prArgs e)
  · exact (kept (.inr ())).trans valid

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalReportFrame
section
/-! # Computing the scalar packet addresses of the actual gadget count bits

A shared cell-address frame already produces the two end markers of interest.
The added gates retain the private-region end and add each fixed bit ordinal
to the total-region end. The output order is gadget-major and then bit-major.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FinalReports

open Crossing CellAddresses CellAddressViews CellAddressPhysical CellAddressCircuit ParseBatchSort
open VPVNP.VerifierNetwork CellPacketGeometry.LiveWords DiagonalTallyCellReports
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

/-- Per-cell private count and every scalar used by a gadget report word. -/
abbrev Pin (C g digits : ℕ) := Fin C ⊕ (Fin C × Fin g × Fin digits)

/-- Fixed gadget and bit ordinals encoded into the report portion of the template. -/
def countPins {C g digits : ℕ} (c : Fin C) : List (List (Pin C g digits)) :=
  List.ofFn fun i : Fin g => List.ofFn fun j : Fin digits => .inr (c,i,j)

variable {s m n C g digits w : ℕ}

def marker (c : Fin C) (i : Fin 3) (j : Fin w) : Expr (View s m n C × Fin w) :=
  .input (.inr (.inr (i,c)),j)

noncomputable def constant (v : ℕ) (j : Fin w) : Expr (View s m n C × Fin w) :=
  .const ((ParseBatchCounts.numberWords w).symm ⟨v % 2^w,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ j)

noncomputable def emit (ij : Pin C g digits × Fin w) : Expr (View s m n C × Fin w) :=
  match ij.1 with
  | .inl c => marker c 1 ij.2
  | .inr (c,i,j) => addWord (marker c 2) (constant (i.val*digits+j.val)) ij.2

/-- A single Boolean step on the already shared owner/address outputs. -/
noncomputable def frame {σ : Type*} [Fintype σ] (base : Frame σ (View s m n C × Fin w)) :
    Frame σ (Pin C g digits × Fin w) := base.step emit

/-- The added gates are linear in the count-field list length and quadratic
in the arithmetic word width. The shared address program is charged once. -/
theorem frame_size {σ : Type*} [Fintype σ] (base : Frame σ (View s m n C × Fin w)) :
    (frame (g := g) (digits := digits) base).size ≤
      base.size + (C+C*g*digits)*w*(100*(w+1)) := by
  have h (ij : Pin C g digits × Fin w) : (emit (s := s) (m := m) (n := n) ij).size ≤ 100*(w+1) := by
    rcases ij with ⟨c|⟨c,i,j⟩,a⟩
    · change 1 ≤ _; omega
    · have t := sumWord_size_le false (marker (s := s) (m := m) (n := n) c 2) (constant (i.val*digits+j.val)) 1
        (fun _ => le_refl 1) (fun _ => le_refl 1) a
      exact t.trans (by omega)
  have bound := Frame.step_size_le base emit _ h
  simpa only [frame,Pin,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Nat.mul_assoc] using bound

private theorem constant_value (x : View s m n C × Fin w → Bool) (v : ℕ) (hv : v < 2^w) :
    wordValue x (constant v) = v := by
  exact (ParseBatchCounts.value_encode (w := w) ⟨v % 2^w,Nat.mod_lt _ (Nat.two_pow_pos _)⟩).trans (Nat.mod_eq_of_lt hv)

variable {D d k : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
  (portID : P ↪ Fin n) {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
  {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
  (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include h fit

/-- The compiled private-count column is the actual number of guessed bits. -/
theorem private_value (c : Fin C) :
    value (fun j => (frame (g := g) (digits := digits) (CellAddressViews.frame F)).eval x (.inl c,j)) =
      guessedSize N cell c + siteSize N cell c aux := by
  simpa only [frame,Frame.step_eval,emit,marker,StatementCircuit.Expr.eval,ite_false,Nat.add_zero,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide] using
    marker_value N cell aux siteID edgeID portID F h fit c 1

/-- The compiled bit-address column selects the exact supplied count bit of
this gadget at this cell. -/
theorem address_value (c : Fin C) (i : Fin g) (j : Fin digits)
    (room : guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c + i.val*digits+j.val < 2^w) :
    value (fun a => (frame (CellAddressViews.frame F)).eval x (.inr (c,i,j),a)) =
      guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c + i.val*digits+j.val := by
  let z := (CellAddressViews.frame F).eval x
  have base : wordValue z (marker c 2) = guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c := by
    simpa only [wordValue,marker,StatementCircuit.Expr.eval,ite_false,ite_true,
      show (2 : Fin 3) ≠ 0 by decide] using marker_value N cell aux siteID edgeID portID F h fit c 2
  have fixed := constant_value z (i.val*digits+j.val) (by omega)
  simp only [frame,Frame.step_eval,emit]
  change wordValue z (addWord (marker c 2) (constant (i.val*digits+j.val))) = _
  rw [addWord_value z _ _ (by rw [base,fixed]; omega),base,fixed]
  omega

/-- The nested lists of operands delivered by the actual shared word frame
are exactly the canonical report bank of the typed cell. -/
theorem countPins_value (c : Fin C)
    (room : guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c + g*digits ≤ 2^w) :
    (countPins (g := g) (digits := digits) c).map (List.map fun key =>
        value fun j => (frame (CellAddressViews.frame F)).eval x (key,j)) =
      countFields (guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c) g digits := by
  simp only [countPins,countFields,List.map_ofFn,Function.comp_def]
  congr 1
  funext i
  congr 1
  funext j
  apply address_value N cell aux siteID edgeID portID F h fit
  have hcap := Nat.mul_le_mul_right digits (show i.val+1 ≤ g from i.isLt)
  rw [Nat.add_mul,Nat.one_mul] at hcap
  have hj := j.isLt
  omega

end Packing.FinalReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryNative
section
/-! # Physical geometry reconstruction for the typed packet source layout

One evaluation from the striped geometry tape constructs both arrays. Each cell's
natural words and its chunk table have actual absolute RAM addresses obtained from
its two fixed marker pairs. The validity input and accepted trace are the original
geometry frame's, and the cost counts both sorts and every addressed output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open PackedHistogram ParseBatchSort Packing.Word VPVNP.VerifierNetwork GeometryFrameEncoding
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryAdvice RoutingISA.CellPacket

variable {σ E S Orig : Type} [Fintype σ] [Fintype E] {C p d k w u M : ℕ}

/-- Rank, source data, descriptor data, and lengths of the geometry output in one
team's true RAM. All word fields include their actual current owner key. -/
structure Buffers (D : SiteWords.Directory S Orig C) (fit : C+D.words.length+C ≤ 2^p)
    (space : C+(coords M).length+C ≤ 2^d) (dest H : ℕ) (refs : Fin M → Reference D.words.length E)
    (own : Fin M → Fin C) (arg : E → ℕ) (mem : ℕ → ℕ) (π : Equiv.Perm (Fin (2^p))) : Prop where
  /-- The forward permutation preserves stable source order. -/
  sorted : Monotone fun i => 2*Markers.key (fun z : Fin D.words.length => D.words[z.val].1)
    (Markers.row C D.words.length (π i).val)*2^p+(π i).val
  /-- Inverse positions used by the private chunk address encoder. -/
  positions : ∀ i, mem (dest+(2^p+i.val)) = (π.symm i).val
  /-- The sorted natural-word stream before private strings are inserted. -/
  publicWords : ∀ c, let range := sectionRange mem dest (Markers.start fit c) (Markers.stop fit c)
    let words := (CellSparse.Packet.Source.plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c)
      (D.reports c)).flatMap CellSparse.Packet.Source.Part.publicBuffer
    range.2 = words.length ∧ WordsAt mem range.1 words
  /-- Actual ordered three-word chunk records; the final reservations are present. -/
  chunks : ∀ c, let range := sectionRange mem (descriptorBank dest p) (Markers.start space c) (Markers.stop space c)
    let selected := ((List.finRange M).filter fun i => decide (own i=c)).map refs
    let rows := selected.flatMap (Reference.values fit dest H (Sum.elim arg (fun j => (π.symm j).val)))
    range.2 = 3*selected.length ∧ WordsAt mem range.1 rows

omit [Fintype E] in
theorem values_length {N : ℕ} (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (op : E ⊕ Fin (2^p) → ℕ) (xs : List (Reference N E)) :
    (xs.flatMap (Reference.values fit dest H op)).length = 3*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Reference.values]; omega

set_option maxRecDepth 5000 in
/-- Execute the shared public frame with the concrete marker and descriptor wiring.
The source hypotheses refer only to the individual upstream geometry pins. In
particular the team starts without either completed packet-source RAM array. -/
theorem execute_buffers (D : SiteWords.Directory S Orig C) (fit : C+D.words.length+C ≤ 2^p)
    (space : C+(coords M).length+C ≤ 2^d) (H : ℕ) (refs : Fin M → Reference D.words.length E)
    (own : Fin M → Fin C) (upstream : Frame σ (Pins D.words.length M k w E)) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : RoutingISA.Bank w) (m : Memory w) (f : BroadcastFrame)
    (a : Stripe) (L : RoutingISA.Pins.Layout) (P : RoutingISA.Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (frameFits : f.Fits w (pub 0).val) (stripeFits : a.Fits f w (pub 0).val)
    (keysFit : C < 2^k) (sourceFit : l.dest+2^p < 2^w) (hd : 2^d ≤ 2^w)
    (header : H < 2^w) (one : 1 < 2^w) :
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let srcFrame := source C p d upstream
    let expressions := expression C d fit l.dest H refs
    let t := compile (joint srcFrame expressions) pins
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub m f a L P l base start src t x →
    upstream.eval input (.inr (.inr (.inr ()))) = true →
    (∀ i : Fin D.words.length, value (fun j => upstream.eval input (.inl (i,.inl j))) = D.words[i.val].1.val) →
    (∀ i : Fin D.words.length, value (fun j => upstream.eval input (.inl (i,.inr j))) = D.words[i.val].2) →
    (∀ i : Fin M, value (fun j => upstream.eval input (.inr (.inl (i,j)))) = (own i).val) →
    ∃ es z mz, ∃ π : Equiv.Perm (Fin (2^p)),
      Runs pub mac reconstruct s m es z mz ∧
      traceCost es ≤ GeometryAdviceRate.ticks t.size u (Total p d) w w ∧
      Buffers D fit space l.dest H refs own
        (fun e => value fun j => upstream.eval input (.inr (.inr (.inl (e,j))))) (readings mz) π ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  intro input srcFrame expressions t layout physical accepted pw words pr
  let up := srcFrame.eval input
  let raw := fun i => up (.inl i)
  let owner := fun i : Fin D.words.length => D.words[i.val].1
  let down := fun q : Fin (coords M).length => own ((coords M)[q.val]).1
  let arg := fun e => value (fun j => upstream.eval input (.inr (.inr (.inl (e,j)))))
  obtain ⟨pkey,pword,dkey,rest⟩ := source_values (p := p) (d := d) upstream input owner own keysFit pw pr
  have hp : 2^p ≤ 2^w := by omega
  have valid : up (.inr (.inr (.inr ()))) = true := (rest _).trans accepted
  have safe (π : Equiv.Perm (Fin (2^p))) (i : Fin (2^d)) := expression_fits fit l.dest H refs up π i sourceFit header one
  obtain ⟨es,z,mz,π,run,ticks,rank,pos,pu,de,unique⟩ := execute_directory srcFrame expressions
    pub mac s m f a L P l base start src pins x frameFits stripeFits hp hd layout physical valid safe
  have pk : Stable.key raw = fun i => Markers.key owner (Markers.row C D.words.length i.val) := funext pkey
  have pv : Stable.weight raw = fun i => Markers.word (fun j : Fin D.words.length => D.words[j.val].2)
      (Markers.row C D.words.length i.val) := funext fun i => (pword i).trans
        (congrArg (fun g => Markers.word g (Markers.row C D.words.length i.val)) (funext words))
  have dk : (fun i : Fin (2^d) => value fun j => up (.inr (.inl (i,j)))) =
      fun i => Markers.key down (Markers.row C (coords M).length i.val) := funext dkey
  change Monotone (fun i => 2*Stable.key raw (π i)*2^p+(π i).val) at rank
  rw [pk] at rank
  have op : operands up π = Sum.elim arg (fun j => (π.symm j).val) := by
    funext e
    cases e with
    | inl a => exact congrArg value (funext fun j => rest (.inl (a,j)))
    | inr j => rfl
  refine ⟨es,z,mz,π,run,ticks,⟨rank,pos,?_,?_⟩,unique⟩
  · intro c
    have same : Stable.key raw (Markers.start fit c) = Stable.key raw (Markers.stop fit c) := by rw [pk]; simp [Markers.key]
    obtain ⟨size,stored⟩ := pu _ _ same
    change WordsAt (readings mz) _ ((inside (Stable.key raw) _ _).map (Stable.weight raw)) at stored
    change _ = (inside (Stable.key raw) _ _).length at size
    rw [pk,pv,publicArray] at stored
    rw [pk] at size
    have len := congrArg List.length (publicArray D fit c)
    simp only [List.length_map] at len
    exact ⟨size.trans len,stored⟩
  · intro c
    let K := fun i : Fin (2^d) => value (fun j => up (.inr (.inl (i,j))))
    let A := Markers.start space c
    let B := Markers.stop space c
    change K = _ at dk
    have same : K A = K B := by rw [dk]; simp [A,B,Markers.key]
    obtain ⟨size,stored⟩ := de A B same
    change WordsAt (readings mz) _ ((inside K A B).map (fun i => (expressions i).eval (operands up π))) at stored
    change _ = (inside K A B).length at size
    rw [dk,op] at stored
    have selected := descriptorSection fit space l.dest H own refs c (Sum.elim arg (fun j => (π.symm j).val))
    rw [selected] at stored
    rw [dk] at size
    have len := congrArg List.length selected
    simp only [List.length_map,values_length] at len
    exact ⟨by simpa only [List.length_map] using size.trans len,stored⟩

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryReferences
section
/-! # Global descriptor ordinals of the sparse cell packet

The two word ordinals of each public chunk come from its typed public span. Private
boxes name their original delivery operand. Stable filtering recovers the actual
canonical schedule and the three reserved descriptors in every cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
open CellSparse.Packet.Source (Part Box boxPart plan)
open BorderVNP.CellPacketGeometry


variable {C : ℕ} {S Orig E : Type}

/-- First and last raw public ordinal of a typed span. -/
def Span.reference {raw : List (Fin C × ℕ)} {c : Fin C} {pos size : ℕ}
    (sp : Span raw c pos size) : Reference raw.length E :=
  .words sp.first.ordinal sp.last.ordinal

/-- Row-major reference for the box at one actual site and box index. -/
def Directory.boxReference (D : Directory S Orig C) (pin : Orig → E)
    (i : Fin D.sites.length) (j : Fin (D.boxes D.sites[i.val]).length) : Reference D.words.length E :=
  match h : (D.boxes D.sites[i.val])[j.val] with
  | .inl fs => (D.boxSpan i j fs h).reference
  | .inr a => .site (pin a)

/-- Descriptor source rows for one site's boxes, before any cell selection. -/
def Directory.siteReferences (D : Directory S Orig C) (pin : Orig → E) (i : Fin D.sites.length) :=
  List.ofFn (D.boxReference pin i)

/-- The complete second-sort source directory, including the reserved descriptor
triples following the static final chunk of each cell. -/
def Directory.referenceRows (D : Directory S Orig C) (pin : Orig → E) :
    List (Fin C × Reference D.words.length E) :=
  (List.ofFn fun c : Fin C => (c,(D.headerSpan c).reference)) ++
    (List.ofFn fun i : Fin D.sites.length =>
      (D.siteReferences pin i).map (Prod.mk (D.owner D.sites[i.val]))).flatten ++
    (List.ofFn fun c : Fin C => [(c,(D.tailSpan c).reference),(c,.blank),(c,.blank),(c,.blank)]).flatten

private def keep {α : Type*} (c : Fin C) (xs : List (Fin C × α)) : List α :=
  (xs.filter fun x => decide (x.1 = c)).map Prod.snd

private theorem keep_tag {α : Type*} (c a : Fin C) (xs : List α) :
    keep c (xs.map (Prod.mk a)) = if a = c then xs else [] := by
  induction xs with
  | nil => simp [keep]
  | cons x xs ih =>
    by_cases h : a=c <;> simp [keep,h] at ih ⊢
    exact ih

private theorem keep_append {α : Type*} (c : Fin C) (xs ys : List (Fin C × α)) :
    keep c (xs++ys) = keep c xs ++ keep c ys := by simp [keep]

private theorem keep_groups {α β : Type*} (c : Fin C) (xs : List β) (f : β → List (Fin C × α)) :
    keep c (xs.flatMap f) = xs.flatMap (fun i => keep c (f i)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,keep_append,ih]

private theorem flat_ofFn {α : Type*} {n : ℕ} (f : Fin n → List α) :
    (List.ofFn f).flatten = (List.finRange n).flatMap f := by
  simp only [List.flatMap_def,List.finRange,List.map_ofFn,Function.comp_def]

private theorem singleton_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn (fun i => [f i])).flatten = List.ofFn f := by
  rw [flat_ofFn,← List.map_eq_flatMap]
  simp only [List.finRange,List.map_ofFn,Function.comp_def]

private theorem by_cell {α : Type*} (c : Fin C) (f : Fin C → List α) :
    keep c ((List.ofFn fun a : Fin C => (f a).map (Prod.mk a)).flatten) = f c := by
  rw [flat_ofFn,keep_groups]
  simp only [keep_tag]
  have h : ∀ xs : List (Fin C), xs.flatMap (fun a => if a=c then f a else []) =
      (owned c id xs).flatMap f := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a xs ih => by_cases eq : a=c <;> simp [owned,eq] at ih ⊢ <;> exact ih
  rw [h]
  rw [filter_one _ _ (List.nodup_finRange C)]
  simp

/-- Native-order references of one cell, before its three local scan reservations. -/
def Directory.cellReferences (D : Directory S Orig C) (pin : Orig → E) (c : Fin C) :
    List (Reference D.words.length E) :=
  (D.headerSpan c).reference ::
    (List.ofFn fun i : Fin D.sites.length =>
      if D.owner D.sites[i.val] = c then D.siteReferences pin i else []).flatten ++
    [(D.tailSpan c).reference]

/-- Stable filtering by the evaluated owner leaves the native schedule followed
by exactly three all-zero descriptors. -/
theorem Directory.filter_referenceRows (D : Directory S Orig C) (pin : Orig → E) (c : Fin C) :
    ((D.referenceRows pin).filter (fun x => decide (x.1=c))).map Prod.snd =
      D.cellReferences pin c ++ [.blank,.blank,.blank] := by
  change keep c _ = _
  simp only [Directory.referenceRows,keep_append]
  have head := by_cell c (fun a => [(D.headerSpan a).reference (E := E)])
  have tail := by_cell c (fun a => [(D.tailSpan a).reference (E := E),.blank,.blank,.blank])
  simp only [List.map_cons,List.map_nil,singleton_ofFn] at head
  simp only [List.map_cons,List.map_nil] at tail
  rw [head,tail]
  simp only [flat_ofFn,keep_groups,keep_tag,
    Directory.cellReferences,List.cons_append,List.nil_append,List.append_assoc]

private theorem concatenate {N : ℕ} {owner : Fin N → Fin C} {c : Fin C}
    {arg : E → ℕ} {slot : Orig → ℕ} {n : ℕ} (pos : ℕ → ℕ)
    (ps : Fin n → List (Source.Part Orig)) (rs : Fin n → List (Reference N E))
    (step : ∀ i : Fin n, ∀ {p r}, Links owner c arg slot (pos (i.val+1)) p r →
      Links owner c arg slot (pos i.val) (ps i ++ p) (rs i ++ r))
    {p r} (last : Links owner c arg slot (pos n) p r) :
    Links owner c arg slot (pos 0) ((List.ofFn ps).flatten ++ p) ((List.ofFn rs).flatten ++ r) := by
  induction n generalizing pos with
  | zero => simpa using last
  | succ n ih =>
    have s := ih (fun t => pos (t+1)) (fun i => ps i.succ) (fun i => rs i.succ)
      (fun i => step i.succ) last
    simpa only [List.ofFn_succ,List.flatten_cons,List.append_assoc,Fin.val_zero] using step 0 s

private def Directory.sitePos (D : Directory S Orig C) (c : Fin C) (i : ℕ) :=
  (select c (D.headers ++ siteRows D.owner (fun s => boxWords (D.boxes s)) (D.sites.take i))).length

private theorem sitePos_succ (D : Directory S Orig C) (c : Fin C) (i : Fin D.sites.length) :
    D.sitePos c (i.val+1) = D.sitePos c i.val +
      (if D.owner D.sites[i.val] = c then boxWords (D.boxes D.sites[i.val]) else []).length := by
  unfold Directory.sitePos
  rw [List.take_succ_eq_append_getElem i.isLt]
  simp only [siteRows,List.flatMap_append,List.flatMap_singleton,select_append,select_tag,
    List.length_append,Nat.add_assoc]

private theorem boxWords_succ (xs : List (Box Orig)) (i : Fin xs.length) :
    boxWords (xs.take (i.val+1)) = boxWords (xs.take i.val) ++ (boxPart xs[i.val]).publicBuffer := by
  have h := congrArg (boxWords (Orig := Orig)) (List.take_succ_eq_append_getElem i.isLt)
  simpa only [boxWords,List.map_append,List.map_cons,List.map_nil,List.flatMap_append,List.flatMap_singleton] using h

private theorem link_site (D : Directory S Orig C) (pin : Orig → E) (arg : E → ℕ)
    (slot : Orig → ℕ) (addr : ∀ a, arg (pin a) = slot a) (c : Fin C) (i : Fin D.sites.length)
    {ps rs} (next : Links (fun z => D.words[z.val].1) c arg slot (D.sitePos c (i.val+1)) ps rs) :
    Links (fun z => D.words[z.val].1) c arg slot (D.sitePos c i.val)
      ((if D.owner D.sites[i.val]=c then (D.boxes D.sites[i.val]).map boxPart else []) ++ ps)
      ((if D.owner D.sites[i.val]=c then D.siteReferences pin i else []) ++ rs) := by
  rw [sitePos_succ] at next
  split_ifs with h
  · subst c
    let c := D.owner D.sites[i.val]
    let boxes := D.boxes D.sites[i.val]
    let pos := fun j => D.sitePos c i.val + (boxWords (boxes.take j)).length
    have last : Links (fun z => D.words[z.val].1) c arg slot (pos boxes.length) ps rs := by
      simpa [pos,boxes,c] using next
    have step (j : Fin boxes.length) {p r}
        (rest : Links (fun z => D.words[z.val].1) c arg slot (pos (j.val+1)) p r) :
        Links (fun z => D.words[z.val].1) c arg slot (pos j.val)
          ([boxPart boxes[j.val]] ++ p) ([D.boxReference pin i j] ++ r) := by
      have advance : pos (j.val+1) = pos j.val + (boxPart boxes[j.val]).publicBuffer.length := by
        simp only [pos,boxWords_succ boxes j,List.length_append,Nat.add_assoc]
      rw [advance] at rest
      cases hb : boxes[j.val] with
      | inr a =>
        rw [hb] at rest
        have br : D.boxReference pin i j = .site (pin a) := by
          unfold Directory.boxReference
          split <;> rename_i e <;> rw [show (D.boxes D.sites[i.val])[j.val] = .inr a from hb] at e <;> cases e
          rfl
        simpa [br,boxPart,Part.publicBuffer] using
          (Links.site a (pin a) (addr a) (by simpa [boxPart,Part.publicBuffer] using rest) :
            Links _ c arg slot (pos j.val) (.original a :: p) (.site (pin a) :: r))
      | inl fs =>
        rw [hb] at rest
        let sp := D.boxSpan i j fs hb
        have prior : (select c (D.headers ++ siteRows D.owner (fun s => boxWords (D.boxes s))
            (D.sites.take i.val) ++ tag c (boxWords (boxes.take j.val)))).length = pos j.val := by
          simp [pos,Directory.sitePos,Nat.add_assoc]
        have br : D.boxReference pin i j = sp.reference := by
          unfold Directory.boxReference
          split <;> rename_i e <;> rw [show (D.boxes D.sites[i.val])[j.val] = .inl fs from hb] at e <;> cases e
          rfl
        simp only [br,boxPart,List.singleton_append]
        exact prior ▸ Links.of_span sp (by simp [fieldList])
          (by rw [prior]; simpa [boxPart,Part.publicBuffer] using rest)
    have all := concatenate pos (fun j : Fin boxes.length => [boxPart boxes[j.val]])
      (fun j => [D.boxReference pin i j]) (fun j => step j) last
    simp only [singleton_ofFn,List.ofFn_getElem_eq_map] at all
    simpa [pos,boxes,boxWords,Directory.siteReferences] using all
  · simpa [h] using next

/-- Every selected reference is linked to its true native part, with the local
word offset advanced by exactly the number of public words of earlier boxes. -/
theorem Directory.links_cellReferences (D : Directory S Orig C) (pin : Orig → E) (arg : E → ℕ)
    (slot : Orig → ℕ) (addr : ∀ a, arg (pin a) = slot a) (c : Fin C) :
    Links (fun z => D.words[z.val].1) c arg slot 0
      (plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c))
      (D.cellReferences pin c) := by
  let ps := fun i : Fin D.sites.length =>
    if D.owner D.sites[i.val]=c then (D.boxes D.sites[i.val]).map boxPart else []
  let rs := fun i : Fin D.sites.length =>
    if D.owner D.sites[i.val]=c then D.siteReferences pin i else []
  have merge (sites : List S) : sites.flatMap (fun s =>
      if D.owner s = c then (D.boxes s).map boxPart else []) =
      ((owned c D.owner sites).flatMap D.boxes).map boxPart := by
    induction sites with
    | nil => rfl
    | cons s sites ih => by_cases eq : D.owner s = c <;> simp [owned,eq] at ih ⊢ <;> exact ih
  have hps : (List.ofFn ps).flatten = (D.cellBoxes c).map boxPart := by
    rw [flat_ofFn]
    have eqn := congrArg (fun ys : List S => ys.flatMap (fun s =>
      if D.owner s=c then (D.boxes s).map boxPart else [])) (List.map_get_finRange D.sites)
    apply Eq.trans _ (merge D.sites)
    simpa only [ps,List.flatMap_map,Function.comp_def,List.get_eq_getElem] using eqn
  have ht : D.sitePos c D.sites.length = D.tailStart c := by simp [Directory.sitePos,Directory.tailStart,Directory.boxRows]
  have hh : D.sitePos c 0 = 2 := by simp [Directory.sitePos,Directory.headers,select_cells,siteRows]
  let tail := fieldList record (D.cellRecords c) ++ fieldList vector (D.reports c)
  have tailLinks : Links (fun z => D.words[z.val].1) c arg slot (D.sitePos c D.sites.length)
      [.publicWords tail] [(D.tailSpan c).reference] := by
    rw [ht]
    exact Links.of_span (D.tailSpan c) (by simp [fieldList]) (.nil _)
  have boxes := concatenate (D.sitePos c) ps rs (fun i => link_site D pin arg slot addr c i) tailLinks
  rw [hh,hps] at boxes
  exact Links.of_span (xs := [D.privateWires c,(D.cellBoxes c).length]) (D.headerSpan c) (by simp) boxes

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryLiveOwners
section
/-! # Fixed origin tags of the second sort's sparse chunk rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open CellSparse Packet

variable {E I Orig Q : Type} {s C : ℕ}

/-- Descriptor origin tags: all cell headers, one per original or paid site box,
then the four tail reservations per cell. These are pinned before the site
owners are evaluated. -/
def Template.chunkLabels (T : Template E I Orig s C) : List (Owner s C) :=
  (List.finRange C).map Sum.inr ++
    (List.finRange s).flatMap (fun i => List.replicate (T.boxes i).length (.inl i)) ++
    (List.finRange C).flatMap (fun c => List.replicate 4 (.inr c))

theorem referenceOwners (D : SiteWords.Directory I Orig C) (pin : Orig → Q) :
    (D.referenceRows pin).map Prod.fst = List.finRange C ++
      D.sites.flatMap (fun i => List.replicate (D.boxes i).length (D.owner i)) ++
      (List.finRange C).flatMap (fun c => List.replicate 4 c) := by
  have hs (i : Fin D.sites.length) : ((D.siteReferences pin i).map (Prod.mk (D.owner D.sites[i.val]))).map Prod.fst =
      List.replicate (D.boxes D.sites[i.val]).length (D.owner D.sites[i.val]) := by
    simp [SiteWords.Directory.siteReferences,Function.comp_def]
  have sites : (List.ofFn (fun i : Fin D.sites.length => List.replicate (D.boxes D.sites[i.val]).length
      (D.owner D.sites[i.val]))).flatten =
      D.sites.flatMap (fun i => List.replicate (D.boxes i).length (D.owner i)) := by
    rw [List.flatMap_def]
    exact congrArg List.flatten (List.ofFn_getElem_eq_map D.sites fun i => List.replicate (D.boxes i).length (D.owner i))
  simp only [SiteWords.Directory.referenceRows,List.map_append,List.map_flatten,List.map_ofFn,Function.comp_def,
    hs,sites]
  simp only [List.ofFn_eq_map,←List.flatMap_def]
  change (List.finRange C).map id ++ _ ++ _ = _
  rw [List.map_id]
  rfl

/-- The actual evaluated labels are exactly the cell-owner column of the concrete
canonical reference table, including the three initially blank descriptors. -/
theorem Template.chunkLabels_eval (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (args : E → ℕ) (fields : Fin s → I → ℕ) (pin : Orig → Q) :
    T.chunkLabels.map (Sum.elim owner id) =
      ((T.directory owner args fields).referenceRows pin).map Prod.fst := by
  rw [referenceOwners]
  simp [Template.chunkLabels,Template.directory,List.map_flatMap,List.map_map,Function.comp_def]

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryReserved
section
/-! # Physical source arrays before the supplemental record prepass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open CellSparse CellSparse.Packet
open CellSparse.Packet.Source (boxPart plan chunks)
open RoutingISA.CellPacket

variable {C p d H dest : ℕ} {S Orig E : Type} {D : SiteWords.Directory S Orig C}
variable {pin : Orig → E} {arg : E → ℕ} {slot : Orig → ℕ} {mem : ℕ → ℕ}
variable {fit : C+D.words.length+C ≤ 2^p} {space : C+(coords (D.referenceRows pin).length).length+C ≤ 2^d}
variable {π : Equiv.Perm (Fin (2^p))}

theorem selected_eq (D : SiteWords.Directory S Orig C) (pin : Orig → E) (c : Fin C) :
    ((List.finRange (D.referenceRows pin).length).filter
      (fun i => decide (((D.referenceRows pin).get i).1 = c))).map (fun i => ((D.referenceRows pin).get i).2) =
    D.cellReferences pin c ++ [.blank,.blank,.blank] := by
  have eqn := congrArg (fun ys : List (Fin C × Reference D.words.length E) =>
    (ys.filter (fun r => decide (r.1=c))).map Prod.snd) (List.map_get_finRange (D.referenceRows pin))
  refine Eq.trans ?_ (D.filter_referenceRows pin c)
  simpa only [List.filter_map,List.map_map,Function.comp_def] using eqn

private theorem links_length {N : ℕ} {owner : Fin N → Fin C} {c : Fin C} {pos : ℕ}
    {ps : List (Source.Part Orig)} {rs : List (Reference N E)} (h : Links owner c arg slot pos ps rs) :
    rs.length = ps.length := by
  induction h with
  | nil => rfl
  | words _ _ _ _ _ _ _ _ ih | site _ _ _ _ ih => simp only [List.length_cons,ih]

/-- The physical descriptor interval contains the native chunks of this cell and
three all-zero reservations at the addresses read from its two marker banks. -/
theorem Buffers.reserved
    (h : Buffers D fit space dest H (fun i => ((D.referenceRows pin).get i).2)
      (fun i => ((D.referenceRows pin).get i).1) arg mem π)
    (addr : ∀ a, arg (pin a) = slot a) (fs : Orig → List Factor) (c : Fin C) :
    let pub := sectionRange mem dest (Markers.start fit c) (Markers.stop fit c)
    let tab := sectionRange mem (descriptorBank dest p) (Markers.start space c) (Markers.stop space c)
    let parts := plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)
    tab.2 = 3*(parts.length+3) ∧
      WordsAt mem tab.1 (descriptors (Source.chunks slot H fs pub.1 parts) ++ List.replicate 9 0) := by
  intro pub tab parts
  obtain ⟨length,stored⟩ := h.chunks c
  rw [selected_eq] at length stored
  have link := D.links_cellReferences pin arg slot addr c
  have base : pub.1 = dest+(π.symm (Markers.start fit c)).val+1 := by simp [pub,sectionRange,h.positions]
  refine ⟨by simpa only [List.length_append,links_length link,List.length_cons,List.length_nil] using length,?_⟩
  have desc := link.descriptors fit dest H fs π h.sorted
  simp only [Nat.add_zero,← base] at desc
  have blanks : ([0,0,0] ++ ([0,0,0] ++ ([0,0,0] ++ [])) : List ℕ) = List.replicate 9 0 := by decide
  simpa only [List.flatMap_append,desc,List.flatMap_cons,Reference.values_blank,List.flatMap_nil,blanks] using stored

/-- Initial header and box parts, before the combined record and report section. -/
def prefixParts (D : SiteWords.Directory S Orig C) (c : Fin C) : List (Source.Part Orig) :=
  .publicWords [D.privateWires c,(D.cellBoxes c).length] :: (D.cellBoxes c).map boxPart

private theorem chunks_append (fs : Orig → List Factor) (pre post : List (Source.Part Orig)) (base : ℕ) :
    chunks slot H fs base (pre++post) = chunks slot H fs base pre ++
      chunks slot H fs (base+(pre.flatMap Source.Part.publicBuffer).length) post := by
  induction pre generalizing base with
  | nil => simp [chunks]
  | cons x pre ih =>
    cases x <;> simp [chunks,Source.Part.publicBuffer,ih,Nat.add_assoc]

/-- The last ordinary descriptor, the three unused triples, and the record and
report data are all at the addresses used by the subsequent native prepass. -/
theorem Buffers.reserved_split
    (h : Buffers D fit space dest H (fun i => ((D.referenceRows pin).get i).2)
      (fun i => ((D.referenceRows pin).get i).1) arg mem π)
    (addr : ∀ a, arg (pin a) = slot a) (fs : Orig → List Factor) (c : Fin C) :
    let pub := sectionRange mem dest (Markers.start fit c) (Markers.stop fit c)
    let tab := sectionRange mem (descriptorBank dest p) (Markers.start space c) (Markers.stop space c)
    let pre := prefixParts D c
    let tailBase := pub.1+(pre.flatMap Source.Part.publicBuffer).length
    let rows := (D.cellRecords c).flatMap record
    let reports := fieldList vector (D.reports c)
    WordsAt mem tab.1 (descriptors (Source.chunks slot H fs pub.1 pre) ++
      [0,tailBase,1+rows.length+reports.length] ++ List.replicate 9 0) ∧
      mem tailBase = (D.cellRecords c).length ∧ WordsAt mem (tailBase+1) rows ∧
      WordsAt mem (tailBase+1+rows.length) reports := by
  intro pub tab pre tailBase rows reports
  have plan_eq : plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c) =
      pre ++ [.publicWords (fieldList record (D.cellRecords c) ++ reports)] := rfl
  have stored := (h.reserved addr fs c).2
  rw [plan_eq,chunks_append] at stored
  have data := (h.publicWords c).2
  rw [plan_eq] at data
  simp only [List.flatMap_append,List.flatMap_singleton,Source.Part.publicBuffer] at data
  have head := data.right
  have bytes : WordsAt mem tailBase ([(D.cellRecords c).length] ++ (rows++reports)) := head
  refine ⟨?_,?_,bytes.right.left,bytes.right.right⟩
  · simpa only [tailBase,rows,descriptors,List.flatMap_append,Source.chunks,List.flatMap_singleton,Chunk.descriptor,
      fieldList,List.length_append,List.length_cons,Nat.add_comm 1] using stored
  · simpa only [Nat.add_zero,List.getElem_cons_zero] using bytes.left ⟨0,by simp⟩

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P087
section


-- ORIGINAL MODULE OAI.Fused.B0361ba
section


-- SOURCE OAI.Computability.BorderVNP.PackedOldDirectory
section
/-! # Producing the old-cable part of the successor directory

The incoming site pointers and charge/orientation bits are read at stable cable IDs.
Spans and inverse-seed numbers are computed in batches from the physical inputs. Together
they form the actual source of the old-band, hook and residual serializers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows
open VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

/-- Relabel only the actual cables before allocating their intervals in public row order. -/
noncomputable def densePack {D M : ℕ} {P R : Type*} {bits : P → ℕ} (p : Pack D P bits R)
    (slot : p.layout.Edge ↪ Fin M) : Pack D P bits R :=
  ⟨Names.denseLayout p.layout slot, Names.tables p.layout (Names.denseRank p.layout slot).toEmbedding
    (fun i => p.layout.src ((Names.denseRank p.layout slot).symm i)) p.2⟩

/-- Bit pins copied from the old site/edge table. Padding sites only enter virtual rows. -/
structure Columns (σ : Type*) (M D w : ℕ) where
  /-- True precisely when a sparse old ID carries a cable. -/
  occupied : Fin M → σ
  /-- Orientation of the old cable in the selected bin. -/
  positive : Fin M → σ
  /-- Stable names of its source and target sites. -/
  endpoint : Fin M → Bool → Fin w → σ
  /-- Stable destination site of a virtual slot. -/
  padding : Serializer.Row M D → Fin w → σ

private abbrev Stage (σ : Type*) (M D w : ℕ) :=
  σ ⊕ (((Fin M × Band D) × CutCircuit.Result × Fin w) ⊕ (Fin M × Fin D × Fin w))

private def select {σ : Type*} {M D k w : ℕ} [NeZero D] (p : PublicPopulation.Pins (Fin M) σ k w)
    (col : Columns σ M D w) (z : Serializer.Row M D × Serializer.DirectoryInput w) : Stage σ M D w :=
  let r := z.1
  match z.2 with
  | .inl .occupied => .inl (col.occupied r.1)
  | .inl .charged => .inl (p.active r.1)
  | .inl .positive => .inl (col.positive r.1)
  | .inr (.oldSrc,j) => .inl (col.endpoint r.1 true j)
  | .inr (.oldDst,j) => .inl (col.endpoint r.1 false j)
  | .inr (.pad,j) => .inl (col.padding r j)
  | .inr (.span,j) => .inr (.inl ((r.1,r.2.1),.span,j))
  | .inr (.seed,j) => .inr (.inr (r.1,r.2.1.elim 0 Prod.fst,j))

private theorem span_eq {D m M : ℕ} [NeZero D] {K : Type*} {P : Type*} {bits : P → ℕ}
    (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin M) {A : Type} (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (names : A → ℕ) (c : p.layout.Edge) (b : Band D) :
    (CutCircuit.liveDescriptor p.layout slot bin perm m names c b).span =
      (layout (densePack p slot).layout (CutCircuit.denseBin p.layout slot bin) perm m).width
        (Names.denseSlot p.layout slot c,b) := by
  cases hb : bin c with
  | none =>
    rw [CutCircuit.live_frozen p.layout slot bin perm m names c hb b]
    apply Eq.symm
    apply frozen_width
    simpa only [CutCircuit.denseBin,Function.comp_apply,Equiv.symm_apply_apply] using hb
  | some a =>
    rw [CutCircuit.live_charged p.layout slot bin perm m names c a hb b]
    exact (descriptor_width _ _ _ _ _ _ _).symm

/-- Assemble every row required by the old-band serializer on the same physical dense pack.
The frame is selected before the old layout, its table entries, bins and orientations. -/
theorem old_directory_frames {D m : ℕ} [NeZero D] {K : Type*} [Field K]
    (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ C E : ℕ, ∀ (nSites M nSeeds k w : ℕ) {A : Type} {σ : Type*} [Fintype A] [Fintype σ]
      (p : PublicPopulation.Pins (Fin M) σ k w) (col : Columns σ M D w) (code : A ↪ Fin (2^k))
      (seed : A ≃ Fin nSeeds) (perm : Fin D → Equiv.Perm A), nSeeds ≤ 2^w →
      ∃ f : Frame σ (Serializer.Row M D × Serializer.DirectoryInput w),
        f.size ≤ (PublicPopulation.offsets p).size +
          PoolCircuit.scatterCost (Fintype.card A) M D C E k w +
          M*Fintype.card (Band D)*(48*w) + 1 + M*Fintype.card (Band D)*(3300*(w+1)^2) +
          (1 + D * (2*(Fintype.card A+M+1)*PublicPopulation.laneCost
            (Nat.clog 2 (Fintype.card A+M)) k w)) ∧
        ∀ {P : Type*} {bits : P → ℕ} (pack : Pack D P bits K) (bin : pack.layout.Edge → Option A)
          (positive : pack.layout.Edge → Bool) (oldSite : pack.layout.Site ↪ Fin nSites)
          (slot : pack.layout.Edge ↪ Fin M) (x : σ → Bool)
          (dummy : Fin (edgeCapacity e M nSeeds) → SiteShape e (densePack pack slot) A),
          PublicPopulation.Represents p pack.layout bin slot code x →
          (∀ a, count pack.layout bin a < 2^w) →
          (∀ c, value (x ∘ p.width (slot c)) = pack.layout.width c) →
          (∀ u, x (col.occupied u) = true ↔ u ∈ Set.range slot) →
          (∀ c, x (col.positive (slot c)) = positive c) →
          (∀ c, value (x ∘ col.endpoint (slot c) true) = (oldSite (pack.layout.src c)).val ∧
            value (x ∘ col.endpoint (slot c) false) = (oldSite (pack.layout.dst c)).val) →
          (∀ r, value (x ∘ col.padding r) = (siteRows e (densePack pack slot) oldSite seed.toEmbedding
            (dummy (Names.rowSlot (bandCandidate e nSeeds r.2.2 r.1 r.2.1)))).val) →
          ∀ r, Serializer.DirectoryRepresents e (densePack pack slot)
            (CutCircuit.denseBin pack.layout slot bin) perm (positive ∘ (Names.denseSlot pack.layout slot).symm)
            oldSite (CutCircuit.denseRows pack.layout slot) seed.toEmbedding dummy r
            (fun t => f.eval x (r,.inl t)) (fun t => value (fun j => f.eval x (r,.inr (t,j)))) := by
  obtain ⟨C,E,sc⟩ := CutCircuit.live_cut_frames D m hm
  refine ⟨C,E,fun nSites M nSeeds k w A σ _ _ p col code seed perm hn => ?_⟩
  obtain ⟨cuts,hc,ec⟩ := sc M k w p code perm
  obtain ⟨inv,hi,ei⟩ := PoolCircuit.inverse_seed_frames D k w p code
    (fun a => (seed a).castLE hn) perm
  let raw := parallelFrame (Frame.initial (id : σ → σ)) (parallelFrame cuts inv)
  let out := raw.select (select p col)
  refine ⟨out,?_,?_⟩
  · simp only [out,Frame.select_size,raw,parallelFrame_size,Frame.initial_size,zero_add]
    exact Nat.add_le_add hc (by simpa only [Fintype.card_fin] using hi)
  · intro P bits pack bin positive oldSite slot x dummy hx fit widths occupied orient endpoints pad r
    let L := (densePack pack slot).layout
    let f := CutCircuit.denseBin pack.layout slot bin
    let old := CutCircuit.denseRows pack.layout slot
    let q := Names.denseSlot pack.layout slot
    have hrow (c : pack.layout.Edge) : old (q c) = slot c := by simp [old,q,CutCircuit.denseRows]
    have hbin (c : pack.layout.Edge) : f (q c) = bin c := by simp [f,q,CutCircuit.denseBin]
    constructor
    · simp only [out,Frame.select_eval,select,raw,parallelFrame_eval_inl,Frame.initial_eval,id_eq,occupied]
      constructor
      · rintro ⟨c,h⟩
        exact ⟨q c,(hrow c).trans h⟩
      · rintro ⟨z,h⟩
        obtain ⟨c,rfl⟩ := q.surjective z
        exact ⟨c,(hrow c).symm.trans h⟩
    · intro z hz
      obtain ⟨c,rfl⟩ := q.surjective z
      have h := (hrow c).symm.trans hz
      simp only [out,Frame.select_eval,select,raw,parallelFrame_eval_inl,Frame.initial_eval,id_eq,← h]
      exact ⟨(hx.active c).trans (congrArg Option.isSome (hbin c).symm),
        (orient c).trans (congrArg positive (q.symm_apply_apply c).symm)⟩
    · intro z hz
      obtain ⟨c,rfl⟩ := q.surjective z
      have h := (hrow c).symm.trans hz
      simp only [out,Frame.select_eval,select,raw,parallelFrame_eval_inl,parallelFrame_eval_inr,
        Frame.initial_eval,id_eq,← h]
      have hsrc : L.src (q c) = pack.layout.src c := Names.src_slot _ _ _ c
      have hdst : L.dst (q c) = pack.layout.dst c := Names.dst_slot _ _ _ c
      refine ⟨(endpoints c).1.trans (congrArg (fun z => (oldSite z).val) hsrc.symm),
        (endpoints c).2.trans (congrArg (fun z => (oldSite z).val) hdst.symm),?_⟩
      exact (ec pack.layout bin slot x hx fit widths c r.2.1 .span).trans
        ((span_eq pack slot bin perm _ c r.2.1).trans (Serializer.emittedSpan_eq _ _ _ _ _ _).symm)
    · simpa only [out,Frame.select_eval,select,raw,parallelFrame_eval_inl,Frame.initial_eval,id_eq,Function.comp_def] using pad r
    · intro z hz d hband a ha
      obtain ⟨c,rfl⟩ := q.surjective z
      have h := (hrow c).symm.trans hz
      have key := hx.address c a ((hbin c).symm.trans ha)
      simpa only [out,Frame.select_eval,select,raw,parallelFrame_eval_inr,← h,hband,
        Option.elim_some,Fin.val_castLE,Equiv.toEmbedding_apply] using ei x (slot c) a key d

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankInheritedDense
section
/-! # Inherited site words in public sparse and dense cable order

The old private table uses its own cable addresses. Relabeling a cable in the
public array or compacting the occupied rows pulls back each original bit
with its original lane ordinal. Virtual rows have no lanes and introduce no
extra input or observation. The same formula holds for tagged and field tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals DirectoryCircuit
open Diagonal.CellEntries
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
  (rows : N.Edge ↪ Fin M) (dummy : Fin M → N.Site)

/-- Pull the site-local input words on a public cable array back to the live
old incidents and their actual bit indices. No virtual array entry is read. -/
noncomputable def liveWords (v : N.Site)
    (w : ∀ z : Incident (Names.layout N rows dummy) v, Fin ((Names.layout N rows dummy).width z.val) → Bool)
    (z : Incident N v) (k : Fin (N.width z.val)) : Bool :=
  w ⟨Names.slot N rows z.val, z.property.imp (fun h => (Names.src_slot N rows dummy z.val).trans h)
    (fun h => (Names.dst_slot N rows dummy z.val).trans h)⟩
    (Fin.cast (Names.width_slot N rows dummy z.val).symm k)

/-- Exact old row of a named physical array, pointwise before any private contraction. -/
theorem named_table {R : Type*} (t : N.Tables R) (v : N.Site)
    (w : ∀ z : Incident (Names.layout N rows dummy) v, Fin ((Names.layout N rows dummy).width z.val) → Bool)
    (port : ∀ u : {u : P // N.attach u = v}, Fin (bits u.val) → Bool) :
    Names.tables N rows dummy t v w port = t v (liveWords N rows dummy v w) port := rfl

/-- Unoccupied virtual rows contribute no bit to any old site. -/
theorem no_virtual_input (r : Fin M) (hr : r ∉ Set.range rows) :
    IsEmpty (Fin ((Names.layout N rows dummy).width (Names.rowSlot r))) := by
  rw [(Names.unused_row N rows dummy r hr).2.2]
  infer_instance

variable {K : Type*} [Field K] {m : ℕ} [NeZero D] (e : PaidIdentity K D m) (p : Pack D P bits K)
    (slot : p.layout.Edge ↪ Fin M) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool)

noncomputable abbrev dense := densePack p slot
noncomputable abbrev which := CutCircuit.denseBin p.layout slot bin
noncomputable abbrev orient := positive ∘ (Names.denseSlot p.layout slot).symm

variable (q : Counts e (dense p slot) (which p slot bin) perm)

noncomputable abbrev next := output e (dense p slot) (which p slot bin) perm (orient p slot positive) first q

/-- The reconstructed input of the original site after the actual dense-save,
band split, cut and simultaneous profile insertion. -/
noncomputable def denseOldWords (y : (next e p slot bin perm positive first q).layout.Assignment)
    (v : p.layout.Site) : ∀ z : Incident p.layout v, Fin (p.layout.width z.val) → Bool :=
  liveWords p.layout (Names.denseRank p.layout slot).toEmbedding
    (fun k => p.layout.src ((Names.denseRank p.layout slot).symm k)) v
    (oldWireWords e (dense p slot) (which p slot bin) perm (orient p slot positive) first q y v)

/-- The dense successor reads the original field table once at these old words
and at the original external port words, on every assignment. -/
theorem dense_old_read (y : (next e p slot bin perm positive first q).layout.Assignment)
    (x : Ports bits) (v : p.layout.Site) :
    let out := next e p slot bin perm positive first q
    out.layout.read out.table y x (.inl v) =
      p.table v (denseOldWords e p slot bin perm positive first q y v) (oldPortWords p x v) :=
  old_table_read e (dense p slot) (which p slot bin) perm (orient p slot positive) first q y x v

/-- Arbitrary original tagged rows survive dense-save and the actual tagged
combining round with their old internal and external input ordinals. -/
theorem dense_tagged_read {Param Gadget : Type*} (tags : p.layout.Tables (Entry Param Gadget))
    (position : e.Entry → Gadget) (y : (next e p slot bin perm positive first q).layout.Assignment)
    (x : Ports bits) (v : p.layout.Site) :
    let src : Pack D P bits (Entry Param Gadget) := densePack ⟨p.layout,tags⟩ slot
    let out := roundTags src (which p slot bin) perm e position (orient p slot positive) first q
    out.layout.read out.table y x (.inl v) =
      tags v (denseOldWords e p slot bin perm positive first q y v) (oldPortWords p x v) :=
  old_tagged_read e (dense p slot) (which p slot bin) perm (orient p slot positive) first q
    (densePack (⟨p.layout,tags⟩ : Pack D P bits (Entry Param Gadget)) slot).table position y x v

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoundProfiles
section
/-! # Matched-size and guessed-histogram words for a physical combining round

The same population used to cut the cables supplies the block number for every seed.
All other words come from the fixed guessed bits. The Boolean count checks and the tensor
summands therefore use exactly the same profile, including at seeds with zero blocks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open VPVNP.VerifierNetwork ParseBatchSort BankCircuit
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- All input words of the paid-bank computation, evaluated on the real profile bits. -/
theorem histogram_frames (hm : 0 < m) :
    ∃ C E : ℕ, ∀ (M k w : ℕ) {A : Type} {σ : Type*} [Fintype A] [Fintype σ]
      (p : PublicPopulation.Pins (Fin M) σ k w) (code : A ↪ Fin (2^k)) (perm : Fin D → Equiv.Perm A)
      (guess : A → Fin e.count → Fin w → σ),
      ∃ f : Frame σ (A × Option (Fin e.count) × Fin w),
        f.size ≤ (PublicPopulation.frame p code).size + 2 + Fintype.card A * (C*(w+1)^E) ∧
        ∀ {P : Type*} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option A)
          (slot : N.Edge ↪ Fin M) (x : σ → Bool),
          PublicPopulation.Represents p N bin slot code x → (∀ a, count N bin a < 2^w) →
          let j := blocks (Names.denseLayout N slot) (CutCircuit.denseBin N slot bin) perm m
          (∀ a, value (fun i => f.eval x (a,none,i)) = j a) ∧
          (∀ a t i, f.eval x (a,some t,i) = x (guess a t i)) := by
  obtain ⟨C,E,hdir⟩ := PoolCircuit.directory_frames D m hm
  refine ⟨C,E,fun M k w A σ _ _ p code perm guess => ?_⟩
  obtain ⟨dir,hs,he⟩ := hdir w perm
  let pop := PublicPopulation.frame p code
  let result := parallelFrame (Frame.initial (id : σ → σ)) (dir.subst pop)
  let read (z : A × Option (Fin e.count) × Fin w) : σ ⊕ (A × PoolCircuit.LocalWord D × Fin w) :=
    z.2.1.elim (.inr (z.1,.inl 2,z.2.2)) (fun t => .inl (guess z.1 t z.2.2))
  refine ⟨result.select read,?_,?_⟩
  · simp only [Frame.select_size,result,parallelFrame_size,Frame.initial_size,zero_add,Frame.subst_size]
    exact (Nat.add_le_add_left hs _).trans_eq (by dsimp [pop]; omega)
  · intro P bits N bin slot x hx fit j
    let L := Names.denseLayout N slot
    let labels := CutCircuit.denseBin N slot bin
    have hp := PublicPopulation.frame_count p L labels (CutCircuit.denseRows N slot) code x
      (CutCircuit.dense_represents N slot bin p code x hx)
      (fun a => (CutCircuit.dense_count N slot bin a).trans_lt (fit a))
    constructor
    · intro a
      simpa [read,result,Frame.subst_eval,PoolCircuit.localWord,j,L,labels] using
        he L labels (pop.eval x) hp a (.inl 2)
    · intro a t i
      simp [read,result]

/-- A fixed multiplier bounds the word widths of every seed-bank cable at an accepted profile. -/
noncomputable def widthMultiplier : ℕ := 1 + ∑ u : TemplateEdge e, (BankCircuit.operand e u).2

/-- Every seed profile has at most as many blocks as the total incoming width of one of its bins. -/
theorem blocks_le_count {P : Type*} {bits : P → ℕ} (N : Network D P bits) {A : Type}
    (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (a : A) :
    blocks N bin perm m a ≤ count N bin (perm 0 a) := by
  let f := fun i : Fin D => count N bin (perm i a) / D
  have hmin : Epoch.leastCount f ≤ f 0 := Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ 0))
  exact (Nat.div_le_self _ _).trans (hmin.trans (Nat.div_le_self _ _))

/-- The physical cable widths of the successor fit a word if the fixed bank multiplier times
each input population fits. This bound is independent of the history's actual histogram. -/
theorem physical_width_fits {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm) {nSites nEdges nSeeds w : ℕ}
    (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
    (room : ∀ a, widthMultiplier e * count p.layout bin a < 2^w) (a : A) (u : TemplateEdge e) :
    BankCircuit.physical e p bin perm positive first q oldSite old seed a u .width < 2^w := by
  let j := blocks p.layout bin perm m a
  have hterm (t : Fin e.count) : (q a).val t ≤ j :=
    (Finset.single_le_sum (f := (q a).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans_eq
      (profileCounts_total e _ q a)
  let mul := (BankCircuit.operand e u).2
  have hm : mul ≤ widthMultiplier e :=
    (Finset.single_le_sum (f := fun z => (BankCircuit.operand e z).2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ u)).trans (Nat.le_add_left _ _)
  have hwidth : BankCircuit.physical e p bin perm positive first q oldSite old seed a u .width ≤ mul*j := by
    rw [← BankCircuit.read_physical e p bin perm positive first q oldSite old seed a u .width]
    rcases u with u | ⟨t,v⟩ | ⟨t,z⟩
    · exact (Nat.mul_comm _ _).le
    · exact (Nat.mul_le_mul_right _ (hterm t)).trans_eq (Nat.mul_comm _ _)
    · exact (Nat.mul_le_mul_right _ (hterm t)).trans_eq (Nat.mul_comm _ _)
  exact hwidth.trans_lt ((Nat.mul_le_mul hm (blocks_le_count p.layout bin perm a)).trans_lt (room _))

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTaggedHistoryDense
section
/-! # Saving an adaptive physical step in stable public row order

The directory stores only live cable rows, ordered by their public
addresses. A row permutation carries its charge and midpoint with it.
The tensor, total charged length and the full vector of tile populations
are consequently preserved before preparing the next round.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PlacedPack

open Crossing Cover Epoch Packing CombiningStep
open scoped BigOperators Classical

variable {D d r : ℕ} {P I : Type} [Fintype I] {bits : P → ℕ} {K : Type*}
    (p : PlacedPack D P bits K I d) (number : p.pack.layout.Edge ↪ Fin r)

/-- Save the placed pack in the same live row order used by the public
directory, retaining the host site, charge and midpoint of each real cable. -/
noncomputable def dense : PlacedPack D P bits K I d where
  pack := DirectoryCircuit.densePack p.pack number
  site := p.site
  charged := p.charged ∘ (Names.denseSlot p.pack.layout number).symm
  midpoint := p.midpoint ∘ (Names.denseSlot p.pack.layout number).symm

/-- Every external tensor entry survives the actual dense save. -/
theorem dense_tensor [CommSemiring K] (x : Ports bits) :
    (p.dense number).pack.tensor x = p.pack.tensor x :=
  Names.value_denseLayout p.pack.layout number p.pack.table x

/-- Original endpoint coordinates at the stable live row. -/
theorem dense_endpoints (c : p.pack.layout.Edge) :
    (p.dense number).pack.layout.src (Names.denseSlot p.pack.layout number c) = p.pack.layout.src c ∧
    (p.dense number).pack.layout.dst (Names.denseSlot p.pack.layout number c) = p.pack.layout.dst c :=
  ⟨Names.src_slot p.pack.layout _ _ c, Names.dst_slot p.pack.layout _ _ c⟩

/-- The dense row keeps the original integral bit width. -/
theorem dense_width (c : p.pack.layout.Edge) :
    (p.dense number).pack.layout.width (Names.denseSlot p.pack.layout number c) = p.pack.layout.width c :=
  Names.width_slot p.pack.layout _ _ c

/-- The physical charge and chosen midpoint are carried at the saved row. -/
theorem dense_marks (c : p.pack.layout.Edge) :
    (p.dense number).charged (Names.denseSlot p.pack.layout number c) = p.charged c ∧
    (p.dense number).midpoint (Names.denseSlot p.pack.layout number c) = p.midpoint c := by
  exact ⟨congrArg p.charged ((Names.denseSlot p.pack.layout number).symm_apply_apply c),
    congrArg p.midpoint ((Names.denseSlot p.pack.layout number).symm_apply_apply c)⟩

/-- The charged length on the quotient host is preserved cable by cable. -/
theorem dense_length : (p.dense number).length = p.length := by
  unfold length chargedLength
  refine (Fintype.sum_equiv (Names.denseSlot p.pack.layout number) _ _ fun c => ?_).symm
  rw [(p.dense_marks number c).1, p.dense_width number c,
    (p.dense_endpoints number c).1, (p.dense_endpoints number c).2]
  rfl

/-- The positive-length and charged test with the actual chosen midpoint
selects exactly the old cable at each tile. -/
theorem dense_occupies (t : I → Deck (d+1)) (c : p.pack.layout.Edge) :
    (p.dense number).occupies t (Names.denseSlot p.pack.layout number c) ↔ p.occupies t c := by
  unfold occupies
  rw [(p.dense_marks number c).1, (p.dense_endpoints number c).1,
    (p.dense_endpoints number c).2, (p.dense_marks number c).2]
  rfl

/-- Each tile retains its exact integral population of positive-length
charged widths, including all boundary midpoint choices. -/
theorem dense_population (t : I → Deck (d+1)) :
    testedWidth (p.dense number).pack.layout.width ((p.dense number).occupies t) =
      testedWidth p.pack.layout.width (p.occupies t) := by
  unfold testedWidth
  refine (Fintype.sum_equiv (Names.denseSlot p.pack.layout number) _ _ fun c => ?_).symm
  rw [p.dense_occupies number t c, p.dense_width number c]

/-- The physical concentration read by the next round is identical. -/
theorem dense_concentration : (p.dense number).concentration = p.concentration := by
  unfold concentration
  simp_rw [p.dense_population number]

end Shortening.PlacedPack

namespace Shortening.Adaptive.Program

open Crossing

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    (e : PaidIdentity K D m)
    (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (step : ∀ (i : Fin b) (c : Fin k → Prepared good i.val),
      PlacedStep m (B i) (depth (i.val+1)) (fun j => (c j).val))
    (size : ∀ (i : Fin b) (c : Fin k → Prepared good i.val), (step i c).Index e → ℕ)
    (number : ∀ (i : Fin b) (c : Fin k → Prepared good i.val) (q : (step i c).Index e),
      ((step i c).result e q).pack.layout.Edge ↪ Fin (size i c q))
    (closed : ∀ (i : Fin b) (c : Fin k → Prepared good i.val) (q : (step i c).Index e),
      good (i.val+1) (((step i c).result e q).dense (number i c q)))

/-- The actual successor is the densely saved output, using the live row
numbers derived at this histogram. Geometric closure only specifies the
admissible prepared states for the following step. -/
noncomputable def ofDenseClosed : Program (B := B) e (fun n (p : Prepared good n) => p.val) where
  step := step
  advance i c q := ⟨((step i c).result e q).dense (number i c q), closed i c q⟩
  tensor i c q x := ((step i c).result e q).dense_tensor (number i c q) x
  length i c q := ((step i c).result e q).dense_length (number i c q)
  concentration i c q := ((step i c).result e q).dense_concentration (number i c q)

/-- The saved successor of this concrete program supplies its tagged
history adapter at every node and histogram. -/
noncomputable def denseClosedStorage :
    Diagonal.CellEntries.ProgramStorage (ofDenseClosed e good step size number closed) :=
  fun i c q => Diagonal.CellEntries.Storage.dense ((step i c).result e q).pack.layout (number i c q)

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedHistoryDenseStep
section


/-! # A physical combining step on the stable public cable order

Before choosing blocks the public machine orders the disjoint input cables
by their sparse row IDs. Its actual placed crossing therefore acts on this
reindexed input. A different order can choose different cable ends for a
given histogram. Tensor preservation uses the exact crossing identity on the
reindexed input itself.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Packing Shortening CombiningStep
open scoped Classical

variable {D k d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {B : Type} [Fintype B] {m : ℕ}

/-- All disjoint child cable names before stable sorting. -/
noncomputable abbrev raw (child : Fin k → PlacedPack D P bits K I d) :=
  parallelPacks fun i => (child i).pack

/-- Physical source for a shortening node after the input names are sorted.
The endpoint lifts belong to the slots actually selected in this order. -/
structure Stage (m : ℕ) (B : Type) [Fintype B] (d' : ℕ) (child : Fin k → PlacedPack D P bits K I d) where
  /-- Number of public input cable rows, including padding. -/
  rowCount : ℕ
  /-- Stable occupied row of each disjoint input cable. -/
  slot : (raw child).layout.Edge ↪ Fin rowCount
  /-- Measured bin name of an original cable after the chosen motions. -/
  bin : (raw child).layout.Edge → Option ((I → Deck (d'+1)) × B)
  /-- Direction permutation of the seed bins. -/
  perm : Fin D → Equiv.Perm ((I → Deck (d'+1)) × B)
  /-- Sign orientation of every old cable. -/
  positive : (raw child).layout.Edge → Bool
  /-- The canonical placement and lifts on the actual sorted interval decomposition. -/
  placed : Placement (m := m) (DirectoryCircuit.densePack (raw child) slot)
    (CutCircuit.denseBin (raw child).layout slot bin) perm I (SurfaceHost I (d'+1))

namespace Stage

variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m B d' child) (e : PaidIdentity K D m)

/-- Input actually presented to the interval allocator. -/
noncomputable abbrev input := DirectoryCircuit.densePack (raw child) s.slot

/-- The measured label read by each real cable in stable order. -/
noncomputable abbrev label := CutCircuit.denseBin (raw child).layout s.slot s.bin

/-- Source orientation at the sorted row. -/
noncomputable abbrev orient := s.positive ∘ (Names.denseSlot (raw child).layout s.slot).symm

/-- The count of full blocks at each seed in the true, sorted input layout. -/
noncomputable abbrev matched := SeedIntervals.blocks s.input.layout s.label s.perm m

omit [Field K] in
/-- Count words do not change under the stable reordering of the input cables. -/
theorem matched_eq (a : (I → Deck (d'+1)) × B) :
    s.matched a = SeedIntervals.blocks (raw child).layout s.bin s.perm m a := by
  unfold matched SeedIntervals.blocks
  simp only [input,label,DirectoryCircuit.densePack,CutCircuit.dense_count]

/-- Actual attained histograms on the sorted physical network. -/
abbrev Index := Counts e s.input s.label s.perm

/-- This successor uses the real old-band, hook, bank and residual rows
produced by the public serializer. -/
noncomputable def result (q : s.Index e) : PlacedPack D (Fin k × P) (fun z => bits z.2) K I d' where
  pack := CombiningStep.output e s.input s.label s.perm s.orient (0,false) q
  site := s.placed.postSites s.input s.label s.perm e s.orient q
  charged := postMask s.input s.label s.perm e s.orient q
  midpoint := s.placed.outputMidpoint s.input s.label s.perm e s.orient q

set_option maxHeartbeats 1200000 in
/-- All histogram successors together equal the original disjoint input tensor.
The first equality is a permutation of input wires and the second is the
sewn crossing identity for the publicly ordered allocator. -/
theorem tensor_sum (x : Ports (fun z : Fin k × P => bits z.2)) :
    (raw child).tensor x = ∑ q : s.Index e, (s.result e q).pack.tensor x := by
  apply (Names.value_denseLayout (raw child).layout s.slot (raw child).table x).symm.trans
  apply (exact_sum e s.input s.label s.perm s.orient (0,false) x).trans
  apply Finset.sum_congr _ (fun _ _ => rfl)
  exact congrArg (@Finset.univ (s.Index e)) (Subsingleton.elim _ _)

/-- The per-profile charged length is measured on this very output. -/
theorem result_length (q : s.Index e) :
    (s.result e q).length = s.placed.result e s.input s.label s.perm s.orient q := rfl

/-- The per-profile midpoint population is measured on this very output. -/
theorem result_concentration (q : s.Index e) :
    (s.result e q).concentration = s.placed.outputConcentration s.input s.label s.perm e s.orient q := rfl

end Stage
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0361a
section


-- SOURCE OAI.Computability.BorderVNP.PackedBankSiteOperands
section
/-! # The profile packet operands at their sewn cable addresses

The physical words in a seed packet are the matched count, histogram, site
staging offset and canonical cable bases in its owning cell. The geometry's
endpoint choices give the source spoke at the origin, and the destination
spoke and source feeder at every terminal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankSite

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell CellSparse BankCircuit BankJoint
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

variable (a : S)

/-- The fine site of one inserted template node in the sewn layout. -/
def seedSite (v : TemplateSite e) : (G e p bin perm positive first q).Site := .inr ⟨a,v⟩

variable {C : Type} (cell : (G e p bin perm positive first q).Site → C)
variable (aux : (G e p bin perm positive first q).Site → ℕ)
variable {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (boxID : TemplateSite e → ℕ)

/-- The actual raw operand vector at this seed, using its assigned merged box IDs. -/
noncomputable def physicalRaw : Raw e → ℕ
  | .inl i => i.elim (J p bin perm (m := m) a) (q a).val
  | .inr ⟨v,none⟩ =>
    let G := G e p bin perm positive first q
    let u : G.Site := .inr ⟨a,v⟩
    CellAddresses.siteBase G cell (cell u) siteID aux ⟨u,rfl⟩
  | .inr ⟨v,some none⟩ => boxID v
  | .inr ⟨v,some (some b)⟩ => (reference e v b).elim 0 fun z =>
    let G := G e p bin perm positive first q
    cableBase G cell aux edgeID portID (.inr (.inr ⟨a,z.1⟩)) z.2

variable (W : CellBanks (G e p bin perm positive first q) cell aux)

noncomputable abbrev raw := physicalRaw e p bin perm positive first q a cell aux siteID edgeID portID boxID

/-- The address of a strided block lane in a packed cable is its contiguous physical offset. -/
theorem lane_add (base : ℕ) {c w : ℕ} (i : Fin c) (k : Fin w) :
    (⟨base,w,1⟩ : Port).atBit i k = base + (finProdFinEquiv (i,k)).val := by
  simp [Port.atBit,Nat.mul_comm,Nat.add_comm]
  omega

/-- The origin spoke read from the returned raw packet is the true physical selector of its sewn assignment. -/
theorem origin_spoke (t : Fin D × Bool) :
    let v := seedSite e p bin perm positive first q a (.inl ())
    let x := originWords e (raw e p bin perm positive first q a cell aux siteID edgeID portID boxID)
    selector (A := e.count) (j := J p bin perm (m := m) a) (W.read v) (BankPacket.physicalPort m x (.inl t)) =
      selectors e p bin perm positive first q a (W.wires edgeID portID v) t := by
  intro v x
  funext i k
  apply congrArg finTwoEquiv.symm
  let G := G e p bin perm positive first q
  let u : G.Edge := .inr (.inr ⟨a,.inl t⟩)
  change W.read v ((⟨cableBase G cell aux edgeID portID u true,Nat.clog 2 e.count,1⟩ : Port).atBit i k) = _
  rw [lane_add]
  exact cable_read G cell aux W edgeID portID u true (finProdFinEquiv (i,k))

/-- The selected destination end of a spoke carries the actual terminal's selector blocks. -/
theorem terminal_spoke (t : Fin D × Bool) :
    let v := seedSite e p bin perm positive first q a (.inr (.inl t))
    let x := terminalWords e (raw e p bin perm positive first q a cell aux siteID edgeID portID boxID) t
    selector (A := e.count) (j := J p bin perm (m := m) a) (W.read v)
        (BankPacket.physicalPort m x (.inr (.inl ()))) =
      selectors e p bin perm positive first q a (W.wires edgeID portID v) t := by
  intro v x
  funext i k
  apply congrArg finTwoEquiv.symm
  let G := G e p bin perm positive first q
  let u : G.Edge := .inr (.inr ⟨a,.inl t⟩)
  change W.read v ((⟨cableBase G cell aux edgeID portID u false,Nat.clog 2 e.count,1⟩ : Port).atBit i k) = _
  rw [lane_add]
  exact cable_read G cell aux W edgeID portID u false (finProdFinEquiv (i,k))

/-- The physical feeder starts at the terminal and has the source template's
copy order even when its count vanishes. -/
theorem terminal_feeders (t : Fin D × Bool) :
    let v := seedSite e p bin perm positive first q a (.inr (.inl t))
    let x := terminalWords e (raw e p bin perm positive first q a cell aux siteID edgeID portID boxID) t
    feeders (b := m) (q a).val (W.read v) (fun u => BankPacket.physicalPort m x (.inr (.inr (.inr u)))) =
      feederBlocks e p bin perm positive first q a (W.wires edgeID portID v) t := by
  intro v x
  funext f i k
  let G := G e p bin perm positive first q
  let u : G.Edge := .inr (.inr ⟨a,.inr (.inl (f,t))⟩)
  change W.read v ((⟨cableBase G cell aux edgeID portID u true,m,1⟩ : Port).atBit i k) = _
  rw [lane_add]
  exact cable_read G cell aux W edgeID portID u true (finProdFinEquiv (i,k))

end Packing.BankSite

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankMergeCharges
section
/-! # Static and expanded charges for the merged crossing-bank directory

The new site fragments share the cell's final table order. Their public guard
counts depend only on the fixed profile and gadget shapes. A paid site has
one resolved box block whose factor is visited once for every paid copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open CellSparse BankPacket Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical



variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Exact static guard charge of a site's frozen record tape. -/
noncomputable def guardNodes (first : Fin D × Bool) (v : TemplateSite e) : ℕ :=
  Directory.recordNodes ((format e first v).2.map (RecordCode.read (fun _ => 0)))

/-- All operands that vary with the history or the relocation leave the public
guard size fixed, including the profile's selector width. -/
theorem emitted_recordNodes (first : Fin D × Bool) (v : TemplateSite e) (x : (format e first v).1 → ℕ) :
    Directory.recordNodes ((format e first v).2.map (RecordCode.read x)) = guardNodes e first v := by
  rcases v with _ | _ | ⟨i,v⟩ <;>
    simp [guardNodes,Directory.recordNodes,format,origin,terminal,Paid.rows,ordered,BankPacket.zero,ties,Paid.tie,
      Record.guardMassBound,RecordCode.read,Word.WidthExpr.eval,List.map_ofFn,Function.comp_def]

/-- Exact charge for the one-copy table entry stored at each seed site. -/
theorem emitted_tableNodes (position : e.Entry → ℕ) (v : TemplateSite e) :
    Directory.tableNodes (metadata e position v) = stored e v := by
  rcases v with _ | _ | ⟨i,v⟩ <;> simp [Directory.tableNodes,metadata,stored,paid_staticMass]

/-- One-copy factor sweep size at the paid sites; origin and terminal profiles
have no private factor sweeps. -/
noncomputable def sweepNodes : TemplateSite e → ℕ
  | .inl _ | .inr (.inl _) => 0
  | .inr (.inr ⟨i,v⟩) =>
    5 + 10000*((PaidBox.arity e i v+1)*(2^(PaidBox.arity e i v)+1))

private def resolve (boxes : List (List Factor)) : Record → Option BoxBlock
  | .box id base copies stride => some ⟨base,copies,stride,boxes.getD id []⟩
  | _ => none

private theorem skip_ofFn {n : ℕ} {α β : Type*} (f : α → Option β) (g : Fin n → α)
    (h : ∀ i, f (g i) = none) : (List.ofFn g).filterMap f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b hb
  obtain ⟨a,ha,he⟩ := List.mem_filterMap.mp hb
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  rw [h i] at he
  cases he

theorem origin_blocks {A : ℕ} (x : SiteInput D A → ℕ) (first : Fin D × Bool)
    (boxes : List (List Factor)) :
    Directory.resolvedRows boxes ((origin m first).map (RecordCode.read x)) = [] := by
  change (_ : List Record).filterMap (resolve boxes) = _
  simp [origin,ordered,zero,ties,List.map_ofFn,Function.comp_def,RecordCode.read,resolve]
  rintro r (⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩) <;> rfl

theorem terminal_blocks {A : ℕ} (x : SiteInput D A → ℕ) (boxes : List (List Factor)) :
    Directory.resolvedRows boxes ((terminal m).map (RecordCode.read x)) = [] := by
  change (_ : List Record).filterMap (resolve boxes) = _
  simp [terminal,ordered,zero,ties,List.map_ofFn,Function.comp_def,RecordCode.read,resolve]
  rintro r (⟨_,rfl⟩ | rfl | ⟨_,rfl⟩) <;> rfl

/-- Resolution of the sole public paid-box reference in the full cell's
directory; the bundle ties and lane equalities introduce no other block. -/
theorem paid_blocks {n : ℕ} (w : Fin n → ℕ) (x : Paid.Input n (∑ r,w r) → ℕ)
    (boxes : List (List Factor)) :
    Directory.resolvedRows boxes ((Paid.rows w).map (RecordCode.read x)) =
      [⟨x (.inl ()) + x (.inr (.inr (.inl (some none)))), x (.inr (.inr (.inl none))),
        ∑ r,w r, boxes.getD (x (.inr (.inl ()))) []⟩] := by
  change (_ : List Record).filterMap (resolve boxes) = _
  simp [Paid.read_rows,PaidBox.decode,Paid.withBoxID,Record.shift,resolve,List.map_ofFn,Function.comp_def]
  rw [skip_ofFn _ _ (fun _ => rfl),skip_ofFn _ _ (fun _ => rfl)]
  rfl

/-- The runtime operands name the site's own one-copy table in the merged list.
At paid sites they also carry the multiplicity of the selected histogram. -/
def ResolvedOperands (position : e.Entry → ℕ) (first : Fin D × Bool) (boxes : List (List Factor))
    (h : Fin e.count → ℕ) : (v : TemplateSite e) → ((format e first v).1 → ℕ) → Prop
  | .inl _, _ | .inr (.inl _), _ => True
  | .inr (.inr ⟨i,v⟩), x =>
    boxes.getD (x (.inr (.inl ()))) [] = [PaidBox.tableFactor e position i v] ∧
      x (.inr (.inr (.inl none))) = h i

/-- Static resolved sweep cost and expanded traversal count of the actual site
rows, as used in the merged cell compiler. -/
theorem emitted_blocks (position : e.Entry → ℕ) (first : Fin D × Bool) (boxes : List (List Factor))
    (j : ℕ) (h : Fin e.count → ℕ) (v : TemplateSite e) (x : (format e first v).1 → ℕ)
    (hx : ResolvedOperands e position first boxes h v x) :
    let bs := Directory.resolvedRows boxes ((format e first v).2.map (RecordCode.read x))
    Directory.blockNodes bs = sweepNodes e v ∧
      (bs.map fun b => b.copies*b.factors.length).sum = bankUses e j h v := by
  rcases v with _ | _ | ⟨i,v⟩
  · dsimp only [format]
    rw [origin_blocks (m := m) (A := e.count) x first boxes]
    exact ⟨rfl,rfl⟩
  · dsimp only [format]
    rw [terminal_blocks (m := m) (D := D) (A := e.count) x boxes]
    exact ⟨rfl,rfl⟩
  · obtain ⟨hid,hcount⟩ := hx
    dsimp only [format]
    rw [paid_blocks (PaidBox.widths (e.net i) v) x boxes,hid,hcount]
    simp [Directory.blockNodes,sweepNodes,bankUses,paid_staticMass]

open CellSparse.Packet.Source ParseBatchSort BankBoxOrdinal

/-- The stable public box-number scan establishes the lookup and count conditions
for the installed paid packet in a cell containing both inherited and paid boxes. -/
theorem ordinal_resolvedOperands {Site : Type} {s k w : ℕ}
    (position : e.Entry → ℕ) (first : Fin D × Bool) (h : Fin e.count → ℕ)
    (i : Fin e.count) (v : (e.net i).Site) (r : Fin s)
    (x : BankBoxOrdinal.Input s k w → Bool) (owner : Fin s → ℕ)
    (boxes : Fin s → List (Box Site)) (fs : Site → List Factor)
    (ho : ∀ a, ownerWord x a = owner a) (hc : ∀ a, countWord x a = (boxes a).length)
    (room : ∀ c, (table owner boxes c).length < 2^w)
    (atSite : boxes r = [.inl [PaidBox.tableFactor e position i v]]) (off : ℕ)
    (physical : Fin (Fintype.card (PaidBox.Bundle (e.net i) v)) → ℕ) :
    let id := value (fun b => (frame s k w).eval x (r,b))
    let merged := resolved owner boxes fs (owner r)
    ResolvedOperands e position first merged h (.inr (.inr ⟨i,v⟩))
      (PaidBinding.fields (PaidBox.widths (e.net i) v) (h i) off id physical) := by
  dsimp only [ResolvedOperands]
  refine ⟨?_,rfl⟩
  let j : Fin (boxes r).length := ⟨0,by simp [atSite]⟩
  have hj : (boxes r).get j = .inl [PaidBox.tableFactor e position i v] := by
    change (boxes r)[0]'j.isLt = _
    simp only [atSite,List.getElem_cons_zero]
  have he := resolved_getD x owner boxes ho hc room fs r j
  simpa only [j,Nat.add_zero,hj,factors,Sum.elim_inl,id_eq,PaidBinding.fields,
    Sum.elim_inr] using he

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- Static sums of the actual resolved rows and stored tables on a tested set
of physical sites. The constants depend only on the paid identity's template. -/
theorem merged_static_tile_le (position : e.Entry → ℕ)
    (x : ∀ (_ : A) (v : TemplateSite e), (format e first v).1 → ℕ)
    (tables : A → TemplateSite e → List (List Factor))
    (hx : ∀ a v, ResolvedOperands e position first (tables a v) (q a).val v (x a v))
    (prior payload : (L e p bin perm positive first q).Site → ℕ)
    (test : (L e p bin perm positive first q).Site → Prop) :
    let rows := fun (z : Σ _ : A, TemplateSite e) =>
      (format e first z.2).2.map (RecordCode.read (x z.1 z.2))
    let mass := localRecords (L e p bin perm positive first q) false prior payload test
    let tested := fun (cost : (Σ _ : A, TemplateSite e) → ℕ) =>
      testedWidth (Sum.elim (fun _ : p.layout.Site => 0) cost) test
    tested (fun z => Directory.recordNodes (rows z)) ≤ (∑ v, guardNodes e first v) * mass ∧
      tested (fun z => Directory.blockNodes (Directory.resolvedRows (tables z.1 z.2) (rows z))) ≤
        (∑ v, sweepNodes e v) * mass ∧
      tested (fun z => Directory.tableNodes (metadata e position z.2)) ≤ (∑ v, stored e v) * mass := by
  intro rows mass tested
  have hg (z : Σ _ : A, TemplateSite e) : Directory.recordNodes (rows z) = guardNodes e first z.2 :=
    emitted_recordNodes e first _ _
  have hs (z : Σ _ : A, TemplateSite e) :
      Directory.blockNodes (Directory.resolvedRows (tables z.1 z.2) (rows z)) = sweepNodes e z.2 :=
    (emitted_blocks e position first _ 0 (q z.1).val _ _ (hx z.1 z.2)).1
  have ht (z : Σ _ : A, TemplateSite e) : Directory.tableNodes (metadata e position z.2) = stored e z.2 :=
    emitted_tableNodes e position _
  rw [funext hg, funext hs, funext ht]
  exact ⟨static_tile_le e p bin perm positive first q _ false prior payload test,
    static_tile_le e p bin perm positive first q _ false prior payload test,
    static_tile_le e p bin perm positive first q _ false prior payload test⟩

/-- The expanded paid visits are counted once per actual copy at its own
site, and fit directly in the local payload charge of the physical output. -/
theorem merged_visits_tile_le (position : e.Entry → ℕ)
    (x : ∀ (_ : A) (v : TemplateSite e), (format e first v).1 → ℕ)
    (tables : A → TemplateSite e → List (List Factor))
    (hx : ∀ a v, ResolvedOperands e position first (tables a v) (q a).val v (x a v))
    (prior payload : p.layout.Site → ℕ) (test : (L e p bin perm positive first q).Site → Prop) :
    let j := SeedIntervals.blocks p.layout bin perm m
    let visits := fun (z : Σ _ : A, TemplateSite e) =>
      ((Directory.resolvedRows (tables z.1 z.2)
        ((format e first z.2).2.map (RecordCode.read (x z.1 z.2)))).map fun b => b.copies*b.factors.length).sum
    let uses := fun (z : Σ _ : A, TemplateSite e) => bankUses e (j z.1) (q z.1).val z.2
    testedWidth (Sum.elim (fun _ : p.layout.Site => 0) visits) test ≤
      localRecords (L e p bin perm positive first q) true (Sum.elim prior (fun _ => 0)) (Sum.elim payload uses) test := by
  intro j visits uses
  have hu : visits = uses := funext fun z => (emitted_blocks e position first _ (j z.1) _ _ _ (hx z.1 z.2)).2
  rw [hu]
  have h : testedWidth (Sum.elim (fun _ : p.layout.Site => 0) uses) test ≤
      testedWidth (fun v => boxCost true (Sum.elim prior (fun _ => 0) v) (Sum.elim payload uses v)) test := by
    apply Finset.sum_le_sum
    intro v _
    by_cases ht : test v
    · simp only [ht,ite_true]
      rcases v with old | seed <;> simp [boxCost,recordCost]
    · simp only [ht,ite_false,le_refl]
  exact h.trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))

end Packing.BankCharges

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankEmitBound
section
/-! # Word-width sufficiency for the complete packet emitter

A fixed static coefficient bounds every intermediate address expression, including
relocation of canonical ports. The physical local-record cap controls the count
headers even for a zero-width selector. Together with the actual cell address
bound this removes individual word-fit premises from the packet theorem.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Word Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals
open ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

def coefficient {I : Type*} : WidthExpr I → ℕ
  | .const n => n + 1
  | .field _ => 1
  | .binary _ a b => coefficient a + coefficient b

private theorem op_bound (op : Op) (a b : ℕ) : op.apply a b ≤ a+b := by
  cases op <;> simp [Op.apply]
  omega

private theorem eval_bound {I : Type*} (e : WidthExpr I) (x : I → ℕ) (B : ℕ) (h : ∀ i, x i ≤ B) :
    e.eval x ≤ coefficient e * (B+1) := by
  induction e with
  | field i => simpa only [WidthExpr.eval,coefficient,one_mul] using (h i).trans (Nat.le_succ B)
  | const n =>
    exact (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos B))
  | binary op a b ia ib =>
    exact (op_bound _ _ _).trans ((Nat.add_le_add ia ib).trans_eq (Nat.add_mul _ _ _).symm)

private theorem fits_bound {I : Type*} (e : WidthExpr I) (x : I → ℕ) (B w : ℕ) (h : ∀ i, x i ≤ B)
    (room : coefficient e * (B+1) < 2^w) : e.Fits w x := by
  induction e with
  | field i => exact (eval_bound (.field i) x B h).trans_lt room
  | const n => exact (eval_bound (.const n) x B h).trans_lt room
  | binary op a b ia ib =>
    change (coefficient a + coefficient b)*(B+1) < 2^w at room
    rw [Nat.add_mul] at room
    exact ⟨ia (by omega),ib (by omega),(eval_bound (.binary op a b) x B h).trans_lt
      (by simpa only [coefficient,Nat.add_mul] using room)⟩

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- Static coefficient sufficient for all intermediate addresses of every seed site. -/
noncomputable def addressCoefficient : ℕ := 1 + ∑ z : Output e first, coefficient (expr e first z)

/-- Simultaneous output width sufficiency from one bound on the prepared public values. -/
theorem fits_all {w B : ℕ} (raw : Raw e → ℕ) (h : ∀ r, word e raw r ≤ B)
    (room : addressCoefficient e first * (B+1) < 2^w) (z : Output e first) :
    (expr e first z).Fits w (fun i => word e raw (pin e z.1 i)) := by
  have hz : coefficient (expr e first z) ≤ addressCoefficient e first :=
    (Finset.single_le_sum (f := fun t => coefficient (expr e first t)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ z)).trans (Nat.le_add_left _ _)
  exact fits_bound _ _ B w (fun _ => h _) ((Nat.mul_le_mul_right _ hz).trans_lt room)

/-- A genuine physical branch supplies all the arithmetic fit obligations, with
location fields bounded by the cell's actual finite bank and directory sizes. -/
theorem fits_physical [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (q : Counts e p bin perm) {T : Type*} (hm : 0 < m)
    (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : ∀ t, localRecords (output e p bin perm positive first q).layout true
      (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
      (fun v => tile v = t) ≤ M)
    (s : S) {w addressMax : ℕ} (raw : Raw e → ℕ)
    (counts : ∀ i, raw (.inl i) = i.elim (blocks p.layout bin perm m s) (q s).val)
    (loc : ∀ z, raw (.inr z) ≤ addressMax)
    (room : addressCoefficient e first * (max (BankCharges.bound e * M) addressMax + 1) < 2^w) :
    Fits e w raw ∧ ∀ z : Output e first, (expr e first z).Fits w (fun i => word e raw (pin e z.1 i)) := by
  let j := blocks p.layout bin perm m s
  let p' := (q s).val
  let B := max (BankCharges.bound e * M) addressMax
  have hcounts : (fun i => raw (.inl i)) = (fun i => i.elim j p') := funext counts
  obtain ⟨hh,hb⟩ := BankCharges.header_le_of_tile_cap e p bin perm positive first q hm tile prior payload M cap s
  have hhead : ∀ r, word e raw r ≤ B := by
    intro r
    rcases r with h | ⟨a,v,h⟩ | z
    · change BankCircuit.headerWord m (fun i => raw (.inl i)) h ≤ B
      rw [hcounts]
      exact (hh h).trans (le_max_left _ _)
    · change PaidBox.header (PaidBox.widths (e.net a) v) (raw (.inl (some a))) h ≤ B
      rw [counts]; exact (hb a v h).trans (le_max_left _ _)
    · exact (loc z).trans (le_max_right _ _)
  have hpos : 0 < addressCoefficient e first := by unfold addressCoefficient; omega
  have hsmall : B < 2^w := (Nat.le_succ B).trans_lt ((Nat.le_mul_of_pos_left _ hpos).trans_lt room)
  refine ⟨⟨?_, fun u => (hhead (.inr (.inl u))).trans_lt hsmall⟩,fits_all e first raw hhead room⟩
  rw [hcounts]
  have site (v : TemplateSite e) : BankCharges.volume e j p' v ≤ B :=
    (Nat.le_add_left _ _).trans ((BankCharges.site_le e p bin perm positive first q tile prior payload M cap s v).trans
      (le_max_left _ _))
  exact BankCircuit.headerFits_of_capacity m w j p' (profileCounts_total e _ q s)
    ((site (.inl ())).trans_lt hsmall) ((site (.inr (.inl first))).trans_lt hsmall)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPipeline
section
/-! # End-to-end packet stage on the public geometry directory

The preceding public passes expose the checked count fields and successor
directory. This stage resolves the actual shared/supplied word starts, computes
merged box numbers from the per-site box counts, and emits every tagged sparse
seed-site packet. The earlier gates and the branch-validity wire are shared.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening.StaticRows CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) {S : Type*} [Fintype S]
variable {n u C d k w : ℕ} (seed : S ↪ Fin n) (oldSites oldEdges : ℕ)
variable {τ σ : Type*} [Fintype τ] [Fintype σ]
variable (F : Fields (siteCapacity e oldSites n) (edgeCapacity e oldEdges n) u C d k w τ)
variable (boxCount : Fin (siteCapacity e oldSites n) → Fin w → τ)

def boxPins (i : BankBoxOrdinal.Input (siteCapacity e oldSites n) k w) : τ :=
  i.2.elim (F.owner i.1) (boxCount i.1)

/-- Exclusive owner-bucket box prefix on the actual successor directory, with the
same site cells as the physical wire/staging address pass. -/
noncomputable def directoryIDs : Frame τ (Fin (siteCapacity e oldSites n) × Fin w) :=
  (BankBoxOrdinal.frame _ _ _).subst (Frame.initial (boxPins e oldSites oldEdges F boxCount))

set_option maxHeartbeats 1000000 in
/-- The first box of a site is exactly the box selected by its merged directory ID.
This also covers inherited sites with several entries and sites contributing an empty list. -/
theorem directory_get {α : Type*} (x : τ → Bool) (boxes : Fin (siteCapacity e oldSites n) → List α)
    (hcount : ∀ v, value (x ∘ boxCount v) = (boxes v).length)
    (room : ∀ c, (BankBoxOrdinal.table (fun v => value (x ∘ F.owner v)) boxes c).length < 2^w)
    (v : Fin (siteCapacity e oldSites n)) (j : Fin (boxes v).length) (default : α) :
    (BankBoxOrdinal.table (fun v => value (x ∘ F.owner v)) boxes (value (x ∘ F.owner v))).getD
      (value (fun b => (directoryIDs e oldSites oldEdges F boxCount).eval x (v,b))+j.val) default =
      (boxes v).get j := by
  let z := (Frame.initial (boxPins e oldSites oldEdges F boxCount)).eval x
  have ho (v) : BankBoxOrdinal.ownerWord z v = value (x ∘ F.owner v) := by
    simp [BankBoxOrdinal.ownerWord,z,boxPins,Function.comp_def]
  have hc (v) : BankBoxOrdinal.countWord z v = (boxes v).length := by
    simpa [BankBoxOrdinal.countWord,z,boxPins,Function.comp_def] using hcount v
  have hv : (fun b => (directoryIDs e oldSites oldEdges F boxCount).eval x (v,b)) =
      (fun b => (BankBoxOrdinal.frame (siteCapacity e oldSites n) k w).eval z (v,b)) :=
    funext fun b => Frame.subst_eval _ _ x (v,b)
  rw [hv]
  exact BankBoxOrdinal.frame_getD z _ boxes ho hc room v j default

variable (countPin : S × Option (Fin e.count) × Fin w → τ)

/-- Actual raw word values at all installed locations on the successor's public bits. -/
noncomputable def directoryRaw (x : τ → Bool) (s : S) : Raw e → ℕ :=
  rawWord e seed oldSites oldEdges (Frame.initial countPin) (CellAddressViews.frame F)
    (directoryIDs e oldSites oldEdges F boxCount) x s

/-- Complete fixed seed-site packet stage, including the branch-validity return wire.
The polynomial bounds of the cell address, box scan and packet arithmetic phases are
charged once in addition to the previous public directory frame. -/
theorem pipeline (first : Fin D × Bool) (prior : Frame σ τ) (valid : τ) :
    ∃ f : Frame σ ((S × Output e first × Fin w) ⊕ Unit),
      f.size ≤ prior.size + (CellAddressViews.frame F).size +
        (2+2*(siteCapacity e oldSites n+1)*BankBoxOrdinal.laneCost (Nat.clog 2 (siteCapacity e oldSites n)) k w) +
        4 + Fintype.card S * ((BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2)) ∧
      (∀ x, f.eval x (.inr ()) = prior.eval x valid) ∧
      ∀ x s, let raw := directoryRaw e seed oldSites oldEdges F boxCount countPin (prior.eval x) s
        Fits e w raw → ∀ z : Output e first, (expr e first z).Fits w (fun i => word e raw (pin e z.1 i)) →
          value (fun j => f.eval x (.inl (s,z,j))) =
          (CellSparse.Packet.fieldList CellSparse.Packet.record (emitted e first raw z.1))[z.2.val]?.getD 0 := by
  obtain ⟨pack,hsize,hpacket⟩ := installed_packets e seed oldSites oldEdges (Frame.initial countPin)
    (CellAddressViews.frame F) (directoryIDs e oldSites oldEdges F boxCount) first
  let flag : Frame τ Unit := Frame.initial (fun _ => valid)
  let full := (Crossing.parallelFrame pack flag).subst prior
  refine ⟨full,?_,fun x => by simp [full,flag],?_⟩
  · have hs := BankBoxOrdinal.frame_size (siteCapacity e oldSites n) k w
    simp only [Frame.initial_size,zero_add,directoryIDs,Frame.subst_size] at hsize
    simp only [full,flag,Frame.subst_size,Crossing.parallelFrame_size,Frame.initial_size,add_zero]
    omega
  · intro x s raw hfit z hword
    have h := hpacket (prior.eval x) s hfit z hword
    simp only [full,Frame.subst_eval,Crossing.parallelFrame_eval_inl]
    dsimp only [raw,directoryRaw]
    exact h

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankLocationBounds
section
/-! # Bounds on every installed physical address

A local wire start never exceeds the cell's complete canonical, auxiliary
and supplied slab length, including zero-width wires. A merged box prefix
never exceeds the total number of box entries in that cell. These bounds
apply to every location pin consumed by the public packet program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep ParseBatchSort VPVNP.VerifierNetwork
open CellAddressCircuit CellAddressPhysical CellAddresses
open scoped Classical

private theorem start_le {A : Type*} [Fintype A] (row : A ↪ ℕ) (width : A → ℕ) (a : A) :
    CellSlabs.start row width a ≤ ∑ t, width t :=
  (Nat.le_add_right _ _).trans (CellSlabs.end_le_capacity row width a)

/-- Upper bound on a site's local start of a physical cable, even when the cable is empty. -/
theorem wireBase_le {D k p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (edgeID : N.Edge ↪ Fin k) (portID : P ↪ Fin p)
    (aux : N.Site → ℕ) (v : {v : N.Site // cell v = c})
    (z : {z : N.Edge // N.src z = v.val ∨ N.dst z = v.val}) :
    wireBase N cell c edgeID portID aux v z ≤ guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c := by
  unfold wireBase
  split
  · apply (start_le _ _ _).trans
    change guessedSize N cell c ≤ _
    omega
  · exact Nat.add_le_add_left (start_le _ _ _) _

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

noncomputable abbrev N := (output e p bin perm positive first q).layout

variable {n s k u C d h w : ℕ} (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k)
variable (seed : S ↪ Fin n) (portID : P ↪ Fin u)
variable (cell : (N e p bin perm positive first q).Site → Fin C)
variable (aux : (N e p bin perm positive first q).Site → ℕ)
variable {τ : Type*} [Fintype τ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w τ)
variable (boxCount : Fin (siteCapacity e s n) → Fin w → τ)
variable (countPin : S × Option (Fin e.count) × Fin w → τ)
variable {x : τ → Bool} (rep : Represents (N e p bin perm positive first q) cell aux
  (siteRows e p oldSite seed) (outputRows e p bin perm positive first q oldEdge seed) portID F x)

include rep in
set_option maxHeartbeats 600000 in
/-- All non-count packet pins are bounded by the maximum of the actual local bit
capacity and the actual number of merged boxes. No positivity of an individual
site or wire width is needed. -/
theorem raw_location_le (U : ℕ) (hw : U < 2^w)
    (cells : ∀ c, let L := N e p bin perm positive first q
      guessedSize L cell c + siteSize L cell c aux + suppliedSize L cell c ≤ U)
    (boxes : ∀ owner, (∑ i : Fin (siteCapacity e s n),
      if value (x ∘ F.owner i) = owner then value (x ∘ boxCount i) else 0) ≤ U)
    (a : S) (z : Σ v : TemplateSite e, Location e v) :
    directoryRaw e seed s k F boxCount countPin x a (.inr z) ≤ U := by
  let L := N e p bin perm positive first q
  let ids := directoryIDs e s k F boxCount
  let counts := Frame.initial countPin
  have fit c := (cells c).trans_lt hw
  have he (r : Raw e) :
      directoryRaw e seed s k F boxCount countPin x a r =
      value (fun j => (install e seed s k counts (CellAddressViews.frame F) ids).eval x (a,r,j)) :=
    (install_value e seed s k counts _ ids x a r).symm
  rcases z with ⟨v,(_ | _ | r)⟩
  · rw [he,installed_site_value e p bin perm positive first q oldSite oldEdge seed portID cell aux F counts ids rep fit]
    let t : L.Site := .inr ⟨a,v⟩
    have hs := siteBase_fits L cell (cell t) (siteRows e p oldSite seed) aux ⟨t,rfl⟩
    have hc := cells (cell t)
    dsimp only at hc
    exact ((Nat.le_add_right _ _).trans hs).trans ((Nat.le_add_right _ _).trans hc)
  · let i := siteSlot e s (seed a) v
    let raw (b : BankBoxOrdinal.Input (siteCapacity e s n) h w) : Bool :=
      b.2.elim (x ∘ F.owner b.1) (x ∘ boxCount b.1)
    have ho (j) : BankBoxOrdinal.ownerWord raw j = value (x ∘ F.owner j) := rfl
    have hc (j) : BankBoxOrdinal.countWord raw j = value (x ∘ boxCount j) := rfl
    have hroom c : (∑ j, if BankBoxOrdinal.ownerWord raw j = c then BankBoxOrdinal.countWord raw j else 0) < 2^w := (boxes c).trans_lt hw
    have hi : value (fun b => ids.eval x (i,b)) = value (fun b => (BankBoxOrdinal.frame _ _ _).eval raw (i,b)) := by
      apply congrArg value
      funext b
      rw [show ids.eval x (i,b) = _ from Frame.subst_eval _ _ _ _]
      congr 1
      funext j
      cases j with
      | mk j tag => cases tag <;> simp [raw,Function.comp_def] <;> rfl
    change value (fun b => ids.eval x (i,b)) ≤ U
    rw [hi,BankBoxOrdinal.frame_value raw hroom]
    refine (Finset.sum_le_sum (s := Finset.univ) (f := fun j =>
      if BankBoxOrdinal.ownerWord raw j = BankBoxOrdinal.ownerWord raw i ∧ j < i then BankBoxOrdinal.countWord raw j else 0)
      (g := fun j => if BankBoxOrdinal.ownerWord raw j = BankBoxOrdinal.ownerWord raw i then BankBoxOrdinal.countWord raw j else 0)
      (fun j _ => by split_ifs <;> omega)).trans (boxes _)
  · cases hr : reference e v r with
    | none =>
      change rawWord e seed s k counts (CellAddressViews.frame F) ids x a (.inr ⟨v,some (some r)⟩) ≤ U
      simp [rawWord,hr]
    | some z =>
      rcases z with ⟨u,side⟩
      rw [he,installed_endpoint_value e p bin perm positive first q oldSite oldEdge seed portID cell aux F counts ids rep fit a v r u side hr]
      cases side <;> exact (wireBase_le L cell _ _ _ aux _ _).trans (cells _)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankVerified
section
/-! # Verified physical seed-bank packet stage

The Boolean circuit is chosen before the current pack, the input bits, the
histogram branch, or the local table contents. Every represented branch of
the real combining step produces the expected tagged words under a common
tile bound. All address arithmetic is discharged by a single binary-width
inequality.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals
open CellAddressCircuit CellAddressPhysical CellAddresses ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- One explicit binary width covering both table-addressing and expression evaluation. -/
noncomputable def packetWidth (M U : ℕ) : ℕ :=
  Nat.clog 2 (addressCoefficient e first * (max (BankCharges.bound e * M) U + 1) + 1)

/-- The chosen width includes the carry bit even at exact powers of two. -/
theorem packetWidth_room (M U : ℕ) :
    addressCoefficient e first * (max (BankCharges.bound e * M) U + 1) < 2^(packetWidth e first M U) :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide : 1 < 2) _)

/-- The same program verifies all physical inputs, emitting the exact flat records at
every origin, terminal, and repeated paid-table site. A cell layout includes only
the represented internal wires, supplied ports, and actual staged site slots.
The box lists may contain private one-copy tables. Only their counts enter the
public prefix scan. -/
theorem physical_pipeline [NeZero D] (hm : 0 < m) {S : Type} [Fintype S]
    {n s k u C d h w : ℕ} (seed : S ↪ Fin n) {τ σ : Type*} [Fintype τ] [Fintype σ]
    (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w τ)
    (boxCount : Fin (siteCapacity e s n) → Fin w → τ) (countPin : S × Option (Fin e.count) × Fin w → τ)
    (prior : Frame σ τ) (valid : τ) :
    ∃ f : Frame σ ((S × Output e first × Fin w) ⊕ Unit),
      f.size ≤ prior.size + (CellAddressViews.frame F).size +
        (2+2*(siteCapacity e s n+1)*BankBoxOrdinal.laneCost (Nat.clog 2 (siteCapacity e s n)) h w) +
        4 + Fintype.card S * ((BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2)) ∧
      (∀ x, f.eval x (.inr ()) = prior.eval x valid) ∧
      ∀ {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
        (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool)
        (q : Counts e p bin perm) (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k)
        (portID : P ↪ Fin u) (x : σ → Bool),
        let L := (output e p bin perm positive first q).layout
        let publicBits := prior.eval x
        ∀ (cell : L.Site → Fin C) (aux : L.Site → ℕ) (oldHist oldPayload : p.layout.Site → ℕ)
          (M U : ℕ) {α : Type*} (boxes : Fin (siteCapacity e s n) → List α),
          Represents L cell aux (siteRows e p oldSite seed) (outputRows e p bin perm positive first q oldEdge seed)
            portID F publicBits →
          (∀ a i, value (fun j => publicBits (countPin (a,i,j))) = i.elim (blocks p.layout bin perm m a) (q a).val) →
          (∀ v, value (publicBits ∘ boxCount v) = (boxes v).length) →
          (∀ c, (BankBoxOrdinal.table (fun v => value (publicBits ∘ F.owner v)) boxes c).length ≤ U) →
          (∀ c, guessedSize L cell c + siteSize L cell c aux + suppliedSize L cell c ≤ U) →
          (∀ c, localRecords L true (Sum.elim oldHist (fun _ => 0))
            (Sum.elim oldPayload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
            (fun v => cell v = c) ≤ M) →
          addressCoefficient e first * (max (BankCharges.bound e * M) U + 1) < 2^w →
          ∀ a (z : Output e first),
            value (fun j => f.eval x (.inl (a,z,j))) =
              (CellSparse.Packet.fieldList CellSparse.Packet.record (emitted e first
                (directoryRaw e seed s k F boxCount countPin publicBits a) z.1))[z.2.val]?.getD 0 := by
  obtain ⟨f,hsize,hvalid,hwords⟩ := pipeline e seed s k F boxCount countPin first prior valid
  refine ⟨f,hsize,hvalid,?_⟩
  intro P _ bits p bin perm positive q oldSite oldEdge portID x L publicBits cell aux oldHist oldPayload
    M U α boxes hrep hcount hbox htotal hcell hcap hroom a z
  let raw := directoryRaw e seed s k F boxCount countPin publicBits a
  have hpos : 0 < addressCoefficient e first := by unfold addressCoefficient; omega
  have hU : U < 2^w := (le_max_right (BankCharges.bound e*M) U).trans_lt
    ((Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_left _ hpos) |>.trans hroom)
  have hboxsum c : (∑ v, if value (publicBits ∘ F.owner v) = c then value (publicBits ∘ boxCount v) else 0) ≤ U := by
    simpa only [hbox,BankBoxOrdinal.table_length] using htotal c
  have hloc := raw_location_le e p bin perm positive first q oldSite oldEdge seed portID cell aux F boxCount countPin
    hrep U hU hcell hboxsum a
  have counts (i : Option (Fin e.count)) : raw (.inl i) = i.elim (blocks p.layout bin perm m a) (q a).val := by
    simpa [raw,directoryRaw,rawWord] using hcount a i
  obtain ⟨hf,hz⟩ := fits_physical e first p bin perm positive q hm cell oldHist oldPayload M hcap a raw counts hloc hroom
  exact hwords x a hf z (hz z)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryBankFields
section
/-! # A shared operand type for the sparse records of heterogeneous seed sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Word.WidthExpr

variable {I J : Type*}

/-- Connect a site's local operand name to the corresponding common field. -/
def rewire (f : I → J) : WidthExpr I → WidthExpr J
  | .const n => .const n
  | .field i => .field (f i)
  | .binary op a b => .binary op (a.rewire f) (b.rewire f)

/-- Rewiring evaluates the very same arithmetic expression on the selected fields. -/
theorem rewire_eval (f : I → J) (x : J → ℕ) (a : WidthExpr I) :
    (a.rewire f).eval x = a.eval (x ∘ f) := by induction a <;> simp [rewire,eval, *]

/-- Rewiring adds zero arithmetic nodes to the expression. -/
theorem rewire_nodes (f : I → J) (a : WidthExpr I) : (a.rewire f).nodes = a.nodes := by
  induction a <;> simp [rewire,nodes, *]

/-- Every intermediate word has the same fit condition after pin selection. -/
theorem rewire_fits (f : I → J) (x : J → ℕ) (w : ℕ) (a : WidthExpr I) :
    (a.rewire f).Fits w x ↔ a.Fits w (x ∘ f) := by induction a <;> simp [rewire,Fits,rewire_eval, *]

end Packing.Word.WidthExpr

namespace Packing.BankPacket

open Word Inherited CellSparse


variable {I J : Type*}

/-- Select the three common port fields of a local record. -/
def PortCode.rewire (f : I → J) (p : PortCode I) : PortCode J :=
  ⟨p.base.rewire f,p.copyStride.rewire f,p.laneStride.rewire f⟩

/-- Select the common field names of both sides of a compact profile route. -/
def RouteCode.rewire (f : I → J) (r : RouteCode I) : RouteCode J :=
  ⟨r.term.rewire f,r.lanes.rewire f,r.original.rewire f,r.compact.rewire f⟩

/-- All record constructors and packet lengths are preserved by the common wiring. -/
def RecordCode.rewire (f : I → J) : RecordCode I → RecordCode J
  | .zero n w p => .zero (n.rewire f) (w.rewire f) (p.rewire f)
  | .equal n w p q => .equal (n.rewire f) (w.rewire f) (p.rewire f) (q.rewire f)
  | .box i b n d => .box (i.rewire f) (b.rewire f) (n.rewire f) (d.rewire f)
  | .profile n p w h rs => .profile (n.rewire f) (p.rewire f) (w.rewire f)
      (h.map (WidthExpr.rewire f)) (rs.map (RouteCode.rewire f))

private theorem port_read (f : I → J) (x : J → ℕ) (p : PortCode I) :
    (p.rewire f).read x = p.read (x ∘ f) := by simp [PortCode.rewire,PortCode.read,WidthExpr.rewire_eval]

private theorem route_read (f : I → J) (x : J → ℕ) (r : RouteCode I) :
    (r.rewire f).read x = r.read (x ∘ f) := by simp [RouteCode.rewire,RouteCode.read,port_read,WidthExpr.rewire_eval]

/-- The site's typed record uses the same real numerical operands on every branch. -/
theorem RecordCode.rewire_read (f : I → J) (x : J → ℕ) (r : RecordCode I) :
    (r.rewire f).read x = r.read (x ∘ f) := by
  cases r <;> simp [RecordCode.rewire,RecordCode.read,WidthExpr.rewire_eval,port_read,route_read,
    List.map_map,Function.comp_def]

private theorem port_words (f : I → J) (p : PortCode I) :
    portWords (p.rewire f) = (portWords p).map (WidthExpr.rewire f) := rfl

private theorem route_words (f : I → J) (r : RouteCode I) :
    routeWords (r.rewire f) = (routeWords r).map (WidthExpr.rewire f) := rfl

/-- The tagged packet expressions use the same word ordinal before and after wiring. -/
theorem RecordCode.rewire_words (f : I → J) (r : RecordCode I) :
    (r.rewire f).words = r.words.map (WidthExpr.rewire f) := by
  cases r with
  | zero | equal | box => rfl
  | profile n p w h rs =>
    simp [RecordCode.rewire,RecordCode.words,List.flatMap_map,List.map_flatMap,port_words,route_words,WidthExpr.rewire]

/-- Counts and each indexed word of the entire physical record stream survive the wiring. -/
theorem tape_rewire (f : I → J) (rs : List (RecordCode I)) :
    tape (rs.map (RecordCode.rewire f)) = (tape rs).map (WidthExpr.rewire f) := by
  simp only [tape,List.length_map,List.map_cons,WidthExpr.rewire,List.flatMap_map,List.map_flatMap]
  congr 1
  exact List.flatMap_congr fun r _ => r.rewire_words f

end Packing.BankPacket

namespace Packing.BankJoint

open BankPacket Crossing Shortening.StaticRows CellSparse Word
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- Fixed record formats in a common operand type for all origin, terminal and
paid sites of a seed. The actual input pin map is the physical bank's own map. -/
noncomputable def commonRows (v : TemplateSite e) : List (RecordCode (Prepared e)) :=
  (rows e first v).map (RecordCode.rewire (pin e v))

/-- Reading common fields produces the real bank's origin, terminal, or paid records. -/
theorem commonRows_read (raw : Raw e → ℕ) (v : TemplateSite e) :
    (commonRows e first v).map (RecordCode.read (word e raw)) = emitted e first raw v := by
  simp [commonRows,emitted,List.map_map,Function.comp_def,RecordCode.rewire_read]

/-- The true bank output ordinal is also the ordinal in the common geometry format. -/
theorem commonRows_tape (v : TemplateSite e) :
    tape (commonRows e first v) = (tape (rows e first v)).map (WidthExpr.rewire (pin e v)) :=
  tape_rewire ..

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryBankPlaced
section
/-! # Compiling the final placement of a frozen heterogeneous bank row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open Word Inherited CellSparse



variable {I : Type*}

/-- The final offsets move the first bit of the port and preserve its internal layout. -/
def PortCode.placed (off : WidthExpr I) (p : PortCode I) : PortCode I :=
  {p with base := .binary .add off p.base}

/-- Both ends of each compact route live in the site's final bit bank. -/
def RouteCode.placed (off : WidthExpr I) (r : RouteCode I) : RouteCode I :=
  {r with original := r.original.placed off,compact := r.compact.placed off}

/-- Shift the cell-local bit addresses and the merged box ID of a frozen record. -/
def RecordCode.placed (off idx : WidthExpr I) : RecordCode I → RecordCode I
  | .zero n w p => .zero n w (p.placed off)
  | .equal n w p q => .equal n w (p.placed off) (q.placed off)
  | .box i b n d => .box (.binary .add idx i) (.binary .add off b) n d
  | .profile n p w h rs => .profile n (p.placed off) w h (rs.map (RouteCode.placed off))

private theorem port_placed (x : I → ℕ) (off : WidthExpr I) (p : PortCode I) :
    (p.placed off).read x = (p.read x).shift (off.eval x) := rfl

private theorem route_placed (x : I → ℕ) (off : WidthExpr I) (r : RouteCode I) :
    (r.placed off).read x = (r.read x).shift (off.eval x) := rfl

/-- Compiling the final placement is exactly the semantic relocation of the frozen row. -/
theorem RecordCode.placed_read (x : I → ℕ) (off idx : WidthExpr I) (r : RecordCode I) :
    (r.placed off idx).read x = ((r.read x).shift (off.eval x)).rebaseBox (idx.eval x) := by
  cases r with
  | zero | equal | box => rfl
  | profile n p w h rs => simp [placed,read,Record.shift,Record.rebaseBox,List.map_map,Function.comp_def,port_placed,route_placed]

/-- Each scalar of the marked public history incurs at most one addition at final placement. -/
def movedWordExpr (off idx : WidthExpr I) : Kind × WidthExpr I → WidthExpr I
  | (.plain,a) => a
  | (.bitAddress,a) => .binary .add off a
  | (.boxID,a) => .binary .add idx a

/-- The scalar address tags are precisely those used by the true physical relocation pass. -/
theorem RecordCode.placed_words (off idx : WidthExpr I) (r : RecordCode I) :
    (r.placed off idx).words = (markedCode r).map (movedWordExpr off idx) := by
  cases r with
  | zero | equal | box => rfl
  | profile n p w h rs =>
    have raw (xs : List (WidthExpr I)) : (rawCode xs).map (movedWordExpr off idx) = xs := by
      simp [rawCode,List.map_map,Function.comp_def,movedWordExpr]
    have port (z : PortCode I) : (portCode z).map (movedWordExpr off idx) = portWords (z.placed off) := rfl
    have route (z : RouteCode I) : (routeCode z).map (movedWordExpr off idx) = routeWords (z.placed off) := rfl
    simp [placed,words,markedCode,List.map_flatMap,List.flatMap_map,raw,port,route,movedWordExpr]

/-- Only the checked bit and directory prefix words and their resulting sum must fit. -/
theorem moved_fits (x : I → ℕ) (w : ℕ) (off idx : WidthExpr I) (k : Kind) (v : WidthExpr I)
    (a : off.Fits w x) (b : idx.Fits w x) (c : v.Fits w x)
    (total : k.move (off.eval x) (idx.eval x) (v.eval x) < 2^w) :
    (movedWordExpr off idx (k,v)).Fits w x := by
  cases k with
  | plain => exact c
  | bitAddress => exact ⟨a,c,total⟩
  | boxID => exact ⟨b,c,total⟩

/-- The output gate charge grows by at most two nodes per serialized word
when both final offsets come directly from shared source fields. -/
theorem moved_nodes (off idx : I) (k : Kind) (v : WidthExpr I) :
    (movedWordExpr (.field off) (.field idx) (k,v)).nodes ≤ v.nodes+2 := by
  cases k <;> simp [movedWordExpr,WidthExpr.nodes] <;> omega

end Packing.BankPacket

namespace Packing.BankJoint

open BankPacket Crossing Shortening.StaticRows CellSparse Word

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- Operand names for frozen paid sites, together with their two final offsets. -/
abbrev PlacedFields := Bool ⊕ Prepared e

/-- Final sparse record template for a newly born or later retained seed site. -/
noncomputable def placedRowsCode (v : TemplateSite e) : List (RecordCode (PlacedFields e)) :=
  (commonRows e first v).map fun r => (r.rewire Sum.inr).placed (.field (.inl false)) (.field (.inl true))

/-- The only extra operands at final placement are the site's bit and box prefix.
Every origin, terminal and paid record uses its stored one-copy birth fields. -/
theorem placedRowsCode_read (birth : Raw e → ℕ) (off idx : ℕ) (v : TemplateSite e) :
    let x := Sum.elim (fun b => if b then idx else off) (word e birth)
    (placedRowsCode e first v).map (RecordCode.read x) =
      (emitted e first birth v).map fun r => (r.shift off).rebaseBox idx := by
  intro x
  rw [← commonRows_read e first birth v]
  simp [placedRowsCode,List.map_map,Function.comp_def,RecordCode.placed_read,RecordCode.rewire_read,
    WidthExpr.eval,x]

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ShortenDenseCatalog
section


/-!
# Successor catalog for interval allocation in the public dense order

The merged cables are reindexed by their stable public slots before intervals
are allocated. The actual profile inserted on these selected endpoints has
the finite canonical site catalog and preserves the same short-radius cap.
The proof tracks retained sites through their original whole-pack motion
and installed sites through the local projection of their own seed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Framed Packing PackMotions CombiningStep
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D m d k n : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (s : Stage m B.Bin d child)
    (ω : Fin k → Hecke.PackSample (lattice 1) elliptic (Cube D) (d+1) n)

theorem projection_levelCast {I : Type} {a l : ℕ} (hl : a = l) (x : HyperbolicHost I) :
    levelCast hl (productProjection a x) = productProjection l x := by cases hl; rfl

/-- The dense directory preserves the actual positions of old sites. Thus each
retained site uses its original word number, even when its incident cables
have different sorted ordinals in the merged pack. -/
noncomputable def densePublicPlacement (sitesMem : ∀ i v, Catalog.relative (d+2*n) ((child i).site v) ∈ S)
    (hold : s.placed.old = movedOld (fun i => (child i).pack) ω (childSites child))
    (hchart : s.placed.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart)
    (hproject : s.placed.project = fun a => tileProject a.1) :
    Catalog.PublicPlacement (publicPattern (fun t : B.types => t.val.radius) B.chart n) S
      s.input s.label s.perm d s.placed := by
  let r := fun t : B.types => t.val.radius
  choose lifts hlifts hmem using fun i => exists_catalog_site_lifts (d+2*n) S ((child i).site) (sitesMem i)
  have hl (i) (v : (child i).pack.layout.Site) : productProjection ((d+1)+2*n) (lifts i v) = childSites child i v := by
    change _ = levelCast (Nat.add_right_comm d (2*n) 1) ((child i).site v)
    rw [←hlifts i v,projection_levelCast]
  exact {
    copyMotion := fun v => publicMoveCode r B.chart n ((ω v.1).1,(ω v.1).2.1)
    oldLift := fun v => lifts v.1 v.2
    oldDeck := fun v => deckRep (ω v.1).2.2
    oldType := fun v => hmem v.1 v.2
    moved := fun v => by
      rw [hold]
      change sampleMove (ω v.1) (childSites child v.1 v.2) = _
      rw [←hl,publicMoveCode_perm,publicMoveCode_matrix]
      exact sampleMove_projection (ω v.1) (lifts v.1 v.2)
    code := seedCode r B.chart n
    chartEq := fun a => hchart ▸ (publicPattern_chart r B.chart a).symm
    deck := fun a => deckRep a.1
    projects := fun a z => by rw [hproject]; rfl }

/-- Each output profile in the publicly ordered interval allocation has all
its relative sites in the same finite successor catalog and all its charged
cables within the common cap. The tracked output center is its true quotient
midpoint on this very sewn network. -/
theorem dense_result_catalog (e : PaidIdentity K D m)
    (sitesMem : ∀ i v, Catalog.relative (d+2*n) ((child i).site v) ∈ S)
    (hold : s.placed.old = movedOld (fun i => (child i).pack) ω (childSites child))
    (hchart : s.placed.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart)
    (hproject : s.placed.project = fun a => tileProject a.1) {ν : ℝ} (hν : ν ≤ 4)
    (fits : s.placed.fits s.input s.label s.perm s.orient h ν) (q : s.Index e) :
    Catalog.PlacedAt (B.successorSites n e) h (s.result e q) := by
  let r := fun t : B.types => t.val.radius
  let pat := publicPattern r B.chart n
  let pub := B.densePublicPlacement child s ω sitesMem hold hchart hproject
  have sites := Catalog.actual_sites e s.input s.label s.perm s.orient d pat S s.placed q
    pub.copyMotion pub.oldLift pub.oldDeck pub.oldType pub.moved pub.code pub.chartEq pub.deck pub.projects
  have short (c : s.input.layout.Edge) (hc : (s.label c).isSome = true) :
      dist (s.placed.old (s.input.layout.src c)) (s.placed.old (s.input.layout.dst c)) ≤ 2*h := by
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hc
    rw [s.placed.bin_length c a ha]
    exact mul_le_mul_of_nonneg_left (fits.1 a).2 (by norm_num)
  have bound := preserved_wire_cap e s.input s.label s.perm s.orient s.placed hν fits short q
  refine ⟨sites,bound,?_⟩
  intro c _
  let out := s.result e q
  exact (surfaceMidpoint_dist (out.site (out.pack.layout.src c)) (out.site (out.pack.layout.dst c))).1.le

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ShortenDenseMeasurements
section


/-!
# The measured shortening rows for the publicly sorted input

Reordering the disjoint input preserves its full bin count vector and
charged length. The record and motion estimates therefore use the same
input mean, while the output length and midpoint population are evaluated
on the actual stable-order partition and its newly fitted hooks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Packing Shortening CombiningStep Epoch SeedIntervals Finset
open scoped Classical

variable {D m k d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}

/-- Input measurements on the physical union sorted by public cable rows. -/
structure Measurements (s : Stage m B d' child) (hk : 0 < k) (h ν u v : ℝ) where
  /-- The same expected bin population as before reindexing. -/
  mean : ((I → Deck (d'+1)) × B) → ℝ
  /-- Source midpoint attached to each sorted cable. -/
  oldMid : s.input.layout.Edge → SurfaceHost I (d'+1)
  /-- Address attached to each sorted cable. -/
  addr : s.input.layout.Edge → ((I → Deck (d'+1)) × B)
  /-- Total length of the measured, moved, reordered input. -/
  keeps : s.placed.input s.input s.label s.perm = ∑ i, (child i).length
  /-- Actual endpoint hooks in the stable-order allocation fit their own charts. -/
  fits : s.placed.fits s.input s.label s.perm s.orient h ν
  /-- Each sorted address and midpoint describe the actual moved input cable. -/
  midpoint : ∀ c a, s.label c = some a → addr c = a ∧ a.1 = productTileName d' (oldMid c) ∧
    dist (oldMid c) (s.placed.old (s.input.layout.src c)) ≤
      dist (s.placed.old (s.input.layout.src c)) (s.placed.old (s.input.layout.dst c))/2
  /-- Every seed retains its own midpoint tile under the direction permutations. -/
  center : ∀ a, (s.perm 0 a).1 = productTileName d' (s.placed.project a (s.placed.chart a).center)
  /-- Coverage by the actual sampled mean before matching. -/
  half : (s.placed.input s.input s.label s.perm / k) / 2 ≤
    matchedLength s.perm (fun a => 2*(s.placed.chart a).radius) mean
  /-- Tile-normalized Euclidean norm of that mean. -/
  norm : Real.sqrt (Fintype.card (I → Deck (d'+1))) * Real.sqrt (binEnergy mean) ≤
    u * (s.placed.input s.input s.label s.perm / k)
  /-- Equation (6.2) for the very same samples on the sorted bin counts. -/
  deviation : Real.sqrt (Fintype.card (I → Deck (d'+1))) *
    Real.sqrt (binEnergy fun a => count s.input.layout s.label a / k - mean a) ≤
      v * PlacedStep.childMaximum child hk / Real.sqrt k

variable (s : Stage m B d' child) (r : PlacedStep m B d' child)

omit [Field K] in
set_option maxHeartbeats 1200000 in
/-- Transport only the input measurements. The fit for the actual dense
allocation is supplied by its independently rebuilt canonical placement. -/
theorem measurements_dense {hk : 0 < k} {h ν u v : ℝ}
    (M : PlacedStep.Measurements r hk h ν u v) (hbin : s.bin = r.bin) (hperm : s.perm = r.perm)
    (hold : s.placed.old = r.placed.old) (hchart : s.placed.chart = r.placed.chart)
    (hproject : s.placed.project = r.placed.project) (fit : s.placed.fits s.input s.label s.perm s.orient h ν) :
    Nonempty (Measurements s hk h ν u v) := by
  let ep := Names.denseSlot (raw child).layout s.slot
  let moved : PlacedPack D (Fin k × P) (fun z => bits z.2) K I d' :=
    ⟨raw child,r.placed.old,fun c => (r.bin c).isSome,M.oldMid⟩
  have len : s.placed.input s.input s.label s.perm = r.placed.input (raw child) r.bin r.perm := by
    unfold Placement.input
    rw [hold]
    change chargedLength (DirectoryCircuit.densePack (raw child) s.slot).layout r.placed.old
      (fun c => (s.bin (ep.symm c)).isSome) = _
    rw [hbin]
    exact moved.dense_length s.slot
  have src (x : (raw child).layout.Edge) : s.input.layout.src (ep x) = (raw child).layout.src x :=
    Names.src_slot _ _ _ x
  have dst (x : (raw child).layout.Edge) : s.input.layout.dst (ep x) = (raw child).layout.dst x :=
    Names.dst_slot _ _ _ x
  refine ⟨{
    mean := M.mean
    oldMid := M.oldMid ∘ ep.symm
    addr := M.addr ∘ ep.symm
    keeps := len.trans (r.input_length M.keeps)
    fits := fit
    midpoint := ?_
    center := ?_
    half := ?_
    norm := ?_
    deviation := ?_ }⟩
  · intro c a hc
    obtain ⟨x,rfl⟩ := ep.surjective c
    have htag : r.bin x = some a := by
      change s.bin (ep.symm (ep x)) = some a at hc
      simpa only [Equiv.symm_apply_apply,hbin] using hc
    change M.addr (ep.symm (ep x)) = a ∧ a.1 = productTileName d' (M.oldMid (ep.symm (ep x))) ∧
      dist (M.oldMid (ep.symm (ep x))) (s.placed.old (s.input.layout.src (ep x))) ≤
        dist (s.placed.old (s.input.layout.src (ep x))) (s.placed.old (s.input.layout.dst (ep x)))/2
    rw [ep.symm_apply_apply,src,dst,hold]
    exact M.midpoint x a htag
  · simpa only [hperm,hproject,hchart] using M.center
  · simpa only [len,hperm,hchart] using M.half
  · simpa only [len] using M.norm
  · change Real.sqrt _ * Real.sqrt (binEnergy fun a =>
      count (Names.denseLayout (raw child).layout s.slot) (CutCircuit.denseBin _ s.slot s.bin) a / k - M.mean a) ≤ _
    simp only [CutCircuit.dense_count,hbin]
    exact M.deviation

/-- Both physical rows, with a single coefficient per prepared bin and motion
catalog, valid for every chosen stable row order and attained histogram. -/
theorem measured_rows (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ (B : Type) [Fintype B] (u v : ℝ), 0 ≤ u → 0 ≤ v →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k d d' : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K I d) (s : Stage m B d' child), Measurements s hk h ν u v →
      ∀ V : ℝ, (Fintype.card (I → Deck (d'+1)) : ℝ) ≤ V → ∀ q : s.Index e,
      let W := (∑ i, (child i).length) / k
      let X := PlacedStep.childMaximum child hk
      (s.result e q).length / k ≤ max 0 (1-(ν/2)/2)*W + C*(Real.sqrt k)⁻¹*X + C*V ∧
      (s.result e q).concentration / k ≤ C*(W+(Real.sqrt k)⁻¹*X) := by
  obtain ⟨ν,hν,h,hh,uniform⟩ := physical_rows (I := I) e hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro B _ u v hu hv
  obtain ⟨C,hC,bound⟩ := uniform (B := B) u v hu hv
  refine ⟨C,hC,?_⟩
  intro k d d' hk P bits child s M V hv q W X
  let z : Fin k := ⟨0,hk⟩
  have hX : 0 ≤ PlacedStep.childMaximum child hk := by
    unfold PlacedStep.childMaximum
    exact (PlacedPack.nonneg (child z)).2.trans
      (Finset.le_sup' (s := (Finset.univ : Finset (Fin k))) (fun i => (child i).concentration) (mem_univ z))
  have h := bound d' k hk s.input s.label s.perm s.orient s.placed M.fits M.oldMid M.addr M.midpoint M.center
    M.mean _ V hX hv M.half M.norm M.deviation q
  rw [M.keeps] at h
  exact h

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI
end
end
