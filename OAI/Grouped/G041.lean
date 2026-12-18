module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G034
public import OAI.Grouped.G018
public import OAI.Grouped.G027
public import OAI.Grouped.G035
public import OAI.Compact.P044
public import OAI.Grouped.G032
public import OAI.Grouped.G030
public import OAI.Fused.B0358
public import OAI.Grouped.G009
public import OAI.Grouped.G021
public import OAI.Grouped.G006
public import OAI.Fused.B0320x1
public import OAI.Grouped.G039
public import OAI.Fused.B0357
public import OAI.Grouped.G026
public import OAI.Compact.P051
public import OAI.Grouped.G033
public import OAI.Grouped.G016
public import OAI.Grouped.G012
public import OAI.Grouped.G001
public import OAI.Grouped.G036
public import OAI.Fused.B0364
public import OAI.Grouped.G037
public import OAI.Fused.B0342x0
public import OAI.Grouped.G023
public import OAI.Compact.P015
public import OAI.Grouped.G008
public import OAI.Grouped.G011

@[expose] public section

-- CLEAN MODULE OAI.Compact.P070
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubeDirectedIntervalNative
section


/-! # From the native label chooser to the physical directed cable intervals

The input is the original RAM frame and the two sparse geometry arrays. The label pass
preserves these arrays. Its output labels and the preserved geometry jointly describe
the rows needed by the directed interval scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open Physical Crossing MeanChoice RoutingISA VPVNP.BurstRAM

private theorem cable_unchanged {t : LabelIndex.Layout} {before after : ℕ → ℕ} {lab : ℕ}
    (keep : ∀ a < lab, after a = before a) (low : t.cables + t.cableCount * 3 ≤ lab)
    {i : ℕ} (hi : i < t.cableCount) :
    LabelIndex.cableAt t after i = LabelIndex.cableAt t before i := by
  dsimp only [LabelIndex.cableAt]
  rw [keep _ (by omega), keep _ (by omega), keep _ (by omega)]

private theorem delivery_unchanged {t : LabelIndex.Layout} {before after : ℕ → ℕ} {lab : ℕ}
    (keep : ∀ a < lab, after a = before a) (low : t.deliveries + t.deliveryCount * 7 ≤ lab)
    {i : ℕ} (hi : i < t.deliveryCount) :
    LabelIndex.deliveryAt t after i = LabelIndex.deliveryAt t before i := by
  dsimp only [LabelIndex.deliveryAt]
  rw [keep _ (by omega), keep _ (by omega)]

private theorem traffic_unchanged (t : LabelIndex.Layout) (before after : ℕ → ℕ)
    (ep : LabelIndex.Endpoints t before) (ep' : LabelIndex.Endpoints t after)
    (hc : ∀ i : Fin t.cableCount, LabelIndex.cableAt t after i = LabelIndex.cableAt t before i)
    (hd : ∀ i : Fin t.deliveryCount, LabelIndex.deliveryAt t after i = LabelIndex.deliveryAt t before i) :
    LabelIndex.fromTables t after ep' = LabelIndex.fromTables t before ep := by
  funext r
  cases r with
  | inl i =>
    dsimp only [LabelIndex.fromTables, LabelIndex.Cable.traffic]
    congr 1
    · exact Fin.ext (congrArg LabelIndex.Cable.src (hc i))
    · exact Fin.ext (congrArg LabelIndex.Cable.dst (hc i))
    · exact congrArg LabelIndex.liveWidth (hc i)
  | inr i =>
    dsimp only [LabelIndex.fromTables]
    congr 1
    · exact Fin.ext (congrArg Prod.fst (hd i))
    · exact congrArg Prod.snd (hd i)

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {C : Type} [Fintype C] [DecidableEq C]
variable {A : Type*} [Fintype A]

/-- Execute the actual label program. Its output codes describe the physical intervals on
the post-run memory, where the sparse cable and delivery columns retain their input values. -/
theorem native_chooser_rows (N : Network D P bits) (cell : N.Site → C) (recv : A → C)
    (dataWidth : A → ℕ) {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (n d : ℕ) (hd : 0 < d) (s : Bank w) (m : Memory w) :
    let before := readings m
    let base := (pub 0).val
    let t := LabelIndex.layout base before
    let lab := before (base+48)
    let l := chooserLayout t base lab (before (base+57)) (before (base+58))
    ∀ (ep : LabelIndex.Endpoints t before) (cells : C ≃ Fin t.cells)
      (edges : N.CrossingEdge cell ↪ Fin t.cableCount) (data : A ↪ Fin t.deliveryCount)
      (hz : d^(n+1) = t.labels),
      RowPlacement (networkRows N cell recv dataWidth) (LabelIndex.fromTables t before ep)
        cells (edges.sumMap data) →
      LabelIndex.Allocated t → t.cables+t.cableCount*3 ≤ lab → t.deliveries+t.deliveryCount*7 ≤ lab →
      lab+t.cells ≤ t.heads → base+56 < t.heads → t.dataMean+t.labels ≤ 2^w →
      LabelIndex.wordEnvelope t.labels (LabelIndex.inputWidth t before) < 2^w →
      ∃ tr out mt, Runs pub macros LabelIndex.directoryProgram s m tr out mt ∧
        traceCost tr ≤ LabelIndex.directoryTicks t (d^(n+1)-1) before ∧
        (∀ a < lab, mt a = m a) ∧
        (∀ c : Fin t.cells, (mt (lab+c.val)).val = (tableCodes t before ep (d^(n+1)-1) c).val) ∧
        ∃ (ord : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)))
          (row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin l.count),
          (∀ e, row (ord e) = edges e) ∧ PhysicalRows N cell l (readings mt) ord row
            (cells.toEmbedding.trans Fin.valEmbedding)
            (meanPackedLabel N cell recv dataWidth ((List.finRange t.cells).map cells.symm) n d hd)
            (productCode n d t.labels hz) := by
  intro before base t lab l ep cells edges data hz place al cab dat sep frame addresses cap
  let z := d^(n+1)-1
  have positive := pow_pos hd (n+1)
  have alphabet : t.labels = z+1 := by dsimp [z]; omega
  obtain ⟨tr,out,mt,run,cost,_,codes,off⟩ :=
    LabelIndex.native_table_codes pub macros z s m ep al alphabet sep frame addresses cap
  have keep (a : ℕ) (ha : a < lab) : readings mt a = before a := congrArg Fin.val (off a ha)
  have hc {i : ℕ} (hi : i < t.cableCount) := cable_unchanged keep cab hi
  have hd' {i : ℕ} (hi : i < t.deliveryCount) := delivery_unchanged keep dat hi
  have post : LabelIndex.Endpoints t (readings mt) :=
    ⟨fun i hi => hc hi ▸ ep.cables i hi, fun i hi => hd' hi ▸ ep.deliveries i hi⟩
  have same := traffic_unchanged t before (readings mt) ep post
    (fun i => hc i.isLt) (fun i => hd' i.isLt)
  have placed : RowPlacement (networkRows N cell recv dataWidth) (LabelIndex.fromTables t (readings mt) post)
      cells (edges.sumMap data) := same ▸ place
  have codes' (c : C) : readings mt (lab+(cells c).val) =
      (tableCodes t (readings mt) post z (cells c)).val := by
    unfold tableCodes
    rw [same]
    exact codes (cells c)
  exact ⟨tr,out,mt,run,cost,off,codes,physicalRows_of_chooser N cell recv dataWidth t
    (readings mt) post cells edges data hd hz placed base lab (before (base+57)) (before (base+58)) codes'⟩


/-- Address and width bounds for the interval pass follow from the incoming cable endpoints,
the assigned label range, and the public ordering of the scratch intervals. -/
theorem chooser_interval_fits (t : LabelIndex.Layout) (before after : ℕ → ℕ)
    (base lab widths ordinals w : ℕ) (ep : LabelIndex.Endpoints t before)
    (keep : ∀ a < lab, after a = before a)
    (codes : ∀ i : Fin t.cells, after (lab+i.val) < t.labels) (positive : 0 < t.labels)
    (cab : t.cables + t.cableCount*3 ≤ lab) (frame : base+58 < lab)
    (lo : lab+t.cells ≤ widths) (sep : widths+t.labels^2 ≤ ordinals)
    (space : ordinals+t.cableCount ≤ 2^w)
    (cap : LabelIndex.wordEnvelope t.labels (LabelIndex.inputWidth t before) < 2^w) :
    (chooserLayout t base lab widths ordinals).Fits w after := by
  let l := chooserLayout t base lab widths ordinals
  have sq := (LabelIndex.wordCaps t before ep w cap).1
  have cols (i : ℕ) (hi : i < t.cableCount) :
      l.src after i = (LabelIndex.cableAt t before i).src ∧
      l.dst after i = (LabelIndex.cableAt t before i).dst ∧
      l.width after i = (LabelIndex.cableAt t before i).width := by
    have c := cable_unchanged keep cab hi
    simpa only [l,chooserLayout,Layout.src,Layout.dst,Layout.width,LabelIndex.cableAt,Nat.mul_comm 3]
      using And.intro (congrArg LabelIndex.Cable.src c)
        (And.intro (congrArg LabelIndex.Cable.dst c) (congrArg LabelIndex.Cable.width c))
  have names (i : ℕ) (hi : i < t.cableCount) :
      l.src after i < t.cells ∧ l.dst after i < t.cells := by
    rw [(cols i hi).1, (cols i hi).2.1]
    exact ep.cables i hi
  change l.Fits w after
  refine ⟨?_,?_,?_,?_,?_,?_,space,?_,?_,?_⟩
  · change base+58 < 2^w; omega
  · change t.cableCount < 2^w; omega
  · change t.labels^2 < 2^w; omega
  · change t.cables+3*t.cableCount ≤ 2^w; omega
  · intro i hi c hc
    change lab+c < 2^w ∧ after (lab+c) < t.labels
    have hn := names i hi
    have hc' : c < t.cells := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hc; omega
    exact ⟨by omega,codes ⟨c,hc'⟩⟩
  · change widths+t.labels^2 ≤ 2^w; omega
  · intro k hk i hi
    change k < t.labels^2 at hk
    change widths+k ≠ ordinals+i; omega
  · intro i hi a ha
    change i < t.cableCount at hi
    have hn := names i hi
    change a ∈ [t.cables+3*i,t.cables+3*i+1,t.cables+3*i+2,lab+l.src after i,lab+l.dst after i] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    change ¬(widths ≤ a ∧ a < widths+t.labels^2) ∧ ¬(ordinals ≤ a ∧ a < ordinals+t.cableCount)
    omega
  · intro i hi k
    have scaled := (LabelIndex.wordCaps t before ep w cap).2.1
    have cableWidth := (Nat.le_mul_of_pos_right _ (pow_pos positive 2)).trans_lt scaled
    let f (j : ℕ) := if l.src after j ≠ l.dst after j ∧ l.key after j = k then l.width after j else 0
    have le := LabelIndex.sumWidth_le (f := f) (g := LabelIndex.Cable.width ∘ LabelIndex.cableAt t before)
      hi (fun j hj => by dsimp [f]; split <;> simp [(cols j hj).2.2])
    apply lt_of_le_of_lt _ (le.trans_lt cableWidth)
    rw [LabelIndex.sumWidth_eq_fin,Fin.sum_univ_eq_sum_range]
    rfl


/-- Execute the chooser and the interval scan consecutively on the original RAM input.
Every final directed width and every positive-width cable's start is the corresponding
physical load or prefix. The final memory still supplies the physical endpoint and
product-label columns, so the same numbering can be used by the host's scatter pass. -/
theorem native_chooser_intervals (N : Network D P bits) (cell : N.Site → C) (recv : A → C)
    (dataWidth : A → ℕ) {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (n d : ℕ) (hd : 0 < d) (s : Bank w) (m : Memory w) :
    let before := readings m
    let base := (pub 0).val
    let t := LabelIndex.layout base before
    let lab := before (base+48)
    let l := chooserLayout t base lab (before (base+57)) (before (base+58))
    ∀ (ep : LabelIndex.Endpoints t before) (cells : C ≃ Fin t.cells)
      (edges : N.CrossingEdge cell ↪ Fin t.cableCount) (data : A ↪ Fin t.deliveryCount)
      (hz : d^(n+1) = t.labels),
      RowPlacement (networkRows N cell recv dataWidth) (LabelIndex.fromTables t before ep)
        cells (edges.sumMap data) →
      LabelIndex.Allocated t → t.cables+t.cableCount*3 ≤ lab → t.deliveries+t.deliveryCount*7 ≤ lab →
      lab+t.cells ≤ t.heads → base+58 < lab → t.dataMean+t.labels ≤ 2^w →
      LabelIndex.wordEnvelope t.labels (LabelIndex.inputWidth t before) < 2^w →
      lab+t.cells ≤ l.widths → l.widths+t.labels^2 ≤ l.ordinals → l.ordinals+t.cableCount ≤ 2^w →
      let label := meanPackedLabel N cell recv dataWidth ((List.finRange t.cells).map cells.symm) n d hd
      let enc := productCode n d t.labels hz
      ∃ tr out mf, Runs pub macros (.seq LabelIndex.directoryProgram prepare) s m tr out mf ∧
        traceCost tr ≤ LabelIndex.directoryTicks t (d^(n+1)-1) before +
          (setup.slots + (4*t.labels^2+2) + (2+t.cableCount*(cableStep.slots+1))) ∧
        (∀ a < lab, readings mf a = before a) ∧
        ∃ (ord : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)))
          (row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin l.count),
          (∀ e, row (ord e) = edges e) ∧ PhysicalRows N cell l (readings mf) ord row
            (cells.toEmbedding.trans Fin.valEmbedding) label enc ∧
          (∀ u, readings mf (l.widths+pairCode enc u) =
            load (cablePair ord (crossSrc N cell) (crossDst N cell) label) (crossWidth N cell ∘ ord.symm) u) ∧
          ∀ e, 0 < crossWidth N cell e → readings mf (l.ordinals+(edges e).val) =
            intervalStart (cablePair ord (crossSrc N cell) (crossDst N cell) label)
              (crossWidth N cell ∘ ord.symm) (ord e) := by
  intro before base t lab l ep cells edges data hz place al cab dat labels frame addresses cap lo sep space label enc
  have frame' : base+56 < t.heads := by omega
  obtain ⟨tr,out,mt,run,cost,off,codes,ord,row,aligned,physical⟩ :=
    native_chooser_rows N cell recv dataWidth pub macros n d hd s m ep cells edges data hz
      place al cab dat labels frame' addresses cap
  have keep (a : ℕ) (ha : a < lab) : readings mt a = before a := congrArg Fin.val (off a ha)
  have positive : 0 < t.labels := hz ▸ pow_pos hd (n+1)
  have bounds (i : Fin t.cells) : readings mt (lab+i.val) < t.labels := by
    change (mt (lab+i.val)).val < t.labels
    rw [codes i]
    exact (tableCodes t before ep (d^(n+1)-1) i).isLt.trans_le (by omega)
  have fit := chooser_interval_fits t before (readings mt) base lab l.widths l.ordinals w
    ep keep bounds positive cab frame lo sep space cap
  have field (j : ℕ) (hj : j ≤ 58) := keep (base+j) (by omega)
  have fields : l.Fields (readings mt) :=
    ⟨field 6 (by decide),field 7 (by decide),field 48 (by decide),field 56 (by decide),
      field 57 (by decide),field 58 le_rfl⟩
  obtain ⟨fs,u,mf,run',cost',_,img⟩ := run_prepare pub macros l out mt fit rfl fields
  have image : l.Image (readings mt) l.count (readings mf) := img
  have retain (a : ℕ) (ha : a < lab+t.cells) : readings mf a = readings mt a :=
    image.outside _ (by omega) (by omega)
  have cols (i : Fin l.count) : l.src (readings mf) i = l.src (readings mt) i ∧
      l.dst (readings mf) i = l.dst (readings mt) i ∧ l.width (readings mf) i = l.width (readings mt) i := by
    have hi : i.val < t.cableCount := i.isLt
    exact ⟨retain _ (show t.cables+3*i.val < lab+t.cells by omega),
      retain _ (show t.cables+3*i.val+1 < lab+t.cells by omega),
      retain _ (show t.cables+3*i.val+2 < lab+t.cells by omega)⟩
  have finalRows : PhysicalRows N cell l (readings mf) ord row (cells.toEmbedding.trans Fin.valEmbedding)
      label enc := by
    constructor
    · intro i
      rw [(cols (row i)).1,(cols (row i)).2.1,(cols (row i)).2.2]
      exact physical.cable i
    · intro c
      exact (retain _ (Nat.add_lt_add_left (cells c).isLt lab)).trans (physical.labels c)
    · intro i hi
      rw [(cols i).1,(cols i).2.1,(cols i).2.2]
      exact physical.holes i hi
  refine ⟨tr++fs,u,mf,run.seq run', (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cost cost'),
    fun a ha => (retain a (by omega)).trans (keep a ha),ord,row,aligned,finalRows,
    physical.image_load image,?_⟩
  intro e he
  have width : 0 < crossWidth N cell (ord.symm (ord e)) := by rwa [ord.symm_apply_apply]
  rw [← aligned e]
  exact physical.image_intervalStart image (ord e) width

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubeISALocalRowLabelPrefix
section


/-! # Memory below the public label and interval tables

The label chooser reads the sparse rows of the incoming frame. The interval
pass then uses the chosen labels and updates the two higher scratch arrays.
Their joint tick bound and untouched prefix apply without choosing a physical
enumeration of the sparse rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube VPVNP.BurstRAM

/-- Bounds on the input frame, compressed endpoints and allocated scratch for
the public label and directed-interval passes. -/
structure LabelPrefixFits (base w : ℕ) (before : ℕ → ℕ) : Prop where
  /-- All sparse endpoint names lie in the public cell range. -/
  endpoints : LabelIndex.Endpoints (LabelIndex.layout base before) before
  /-- The chooser tables occupy their required disjoint spans. -/
  allocated : LabelIndex.Allocated (LabelIndex.layout base before)
  /-- There is at least one possible label. -/
  positive : 0 < (LabelIndex.layout base before).labels
  /-- Compressed cables are below the chooser's output. -/
  cables : let t := LabelIndex.layout base before
    t.cables+t.cableCount*3 ≤ before (base+48)
  /-- All frame fields read by either pass precede the chooser's output. -/
  frame : base+58 < before (base+48)
  /-- The output label vector precedes the chooser's incidence heads. -/
  heads : let t := LabelIndex.layout base before
    before (base+48)+t.cells ≤ t.heads
  /-- The last chooser subtotal fits shared memory. -/
  means : let t := LabelIndex.layout base before
    t.dataMean+t.labels ≤ 2^w
  /-- All chooser arithmetic on the incoming row widths fits a word. -/
  envelope : let t := LabelIndex.layout base before
    LabelIndex.wordEnvelope t.labels (LabelIndex.inputWidth t before) < 2^w
  /-- The directed width table is above the chooser's output. -/
  widths : before (base+48)+(LabelIndex.layout base before).cells ≤ before (base+57)
  /-- Every ordered-pair width precedes the cable prefix array. -/
  ordinals : before (base+57)+(LabelIndex.layout base before).labels^2 ≤ before (base+58)
  /-- Every cable prefix fits shared memory. -/
  space : before (base+58)+(LabelIndex.layout base before).cableCount ≤ 2^w

/-- Combined tick bound on the original sparse frame. -/
def labelPrefixCost (base : ℕ) (before : ℕ → ℕ) : ℕ :=
  let t := LabelIndex.layout base before
  LabelIndex.directoryTicks t (t.labels-1) before +
    (NativeIntervals.setup.slots + (4*t.labels^2+2) + (2+t.cableCount*(NativeIntervals.cableStep.slots+1)))

/-- Run both public passes on the incoming frame. Every memory word below the
actual label pointer has its original reading in the returned state. -/
theorem labelPrefix_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (fit : LabelPrefixFits (pub 0).val w (readings m)) :
    BoundedRun pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) s m
      (labelPrefixCost (pub 0).val (readings m))
      (fun st => ∀ a < readings m ((pub 0).val+48), st.mem a = readings m a) := by
  let base := (pub 0).val
  let before := readings m
  let t := LabelIndex.layout base before
  let lab := before (base+48)
  let l := NativeIntervals.chooserLayout t base lab (before (base+57)) (before (base+58))
  have positive : 0 < t.labels := fit.positive
  have frame : base+58 < lab := fit.frame
  have heads : lab+t.cells ≤ t.heads := fit.heads
  have hz : t.labels = (t.labels-1)+1 := by omega
  obtain ⟨tr,u,mid,run,clock,_,codes,off⟩ := LabelIndex.native_table_codes pub mac (t.labels-1) s m
    fit.endpoints fit.allocated hz heads (show base+56 < t.heads by omega) fit.means fit.envelope
  have keep (a : ℕ) (ha : a < lab) : readings mid a = before a := congrArg Fin.val (off a ha)
  have bound (i : Fin t.cells) : readings mid (lab+i.val) < t.labels := by
    change (mid (lab+i.val)).val < t.labels
    rw [codes i]
    exact (Physical.tableCodes t before fit.endpoints (t.labels-1) i).isLt.trans_le (by omega)
  have room := NativeIntervals.chooser_interval_fits t before (readings mid) base lab l.widths l.ordinals w
    fit.endpoints keep bound positive fit.cables frame fit.widths fit.ordinals fit.space fit.envelope
  have field (j : ℕ) (hj : j ≤ 58) := keep (base+j) (by omega)
  have fields : l.Fields (readings mid) :=
    ⟨field 6 (by decide),field 7 (by decide),field 48 (by decide),field 56 (by decide),
      field 57 (by decide),field 58 le_rfl⟩
  obtain ⟨fs,v,last,run',clock',_,img⟩ := NativeIntervals.run_prepare pub mac l u mid room rfl fields
  have finalImage : l.Image (readings mid) l.count (readings last) := img
  refine ⟨_,v,last,run.seq run',(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add clock clock'),?_⟩
  intro a ha
  have h : a < lab := ha
  have widths : lab+t.cells ≤ l.widths := fit.widths
  have ordinals : l.widths+t.labels^2 ≤ l.ordinals := fit.ordinals
  exact (finalImage.outside a (by omega) (by omega)).trans (keep a h)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0380x1
section


-- SOURCE OAI.Computability.BorderVNP.CubeTeamDeclarationEntries
section
/-! # Constructing declaration-check evidence from the actual stage returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.OwnedStages RoutingISA.CellDispatch Physical Physical.Owned Cube.Tally Cube.Scatter VPVNP.BurstRAM

variable {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The raw group program itself supplies its chronological history of ordered visits.
The initial vertex-pointer load and the outer cursor setup both preserve memory. -/
theorem ownedGroups_history {l : TeamRowPrepare.Layout} {resident : Memory w → Prop}
    (F : ScanFrame l (strictRole n b h K s) (diagonalRole n b h K s) resident pub mac)
    (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    {r : Bank w} {m : Memory w} {es t mt} (initial : resident m)
    (run : Runs pub mac (ownedGroups n b h K s) r m es t mt) :
    ∃ a rows gs u mu, ReturnedRows pub mac l (strictRole n b h K s) (diagonalRole n b h K s)
      0 a m rows gs u mu := by
  obtain ⟨_,v,mv,_,_,start,tail⟩ := seq_split run
  obtain ⟨_,u,mu,_,_,scanRun,_⟩ := seq_split tail
  have room : l.frame+78 < 2^w := by have h := fit.frameFit; omega
  obtain ⟨_,_,_,same⟩ := startVertices_return frame room rfl start
  subst mv
  obtain ⟨_,a,rows,gs,_,_,hist,_,_,_⟩ := scan_decode F fit frame initial scanRun
  exact ⟨a,rows,gs,u,mu,hist⟩

/-- Inverting a strict scatter supplies the checker's addressed metadata, sorted endpoint
registers and the very selector prefixes that it subsequently validates. This argument
uses the return on its actual private tape and accepts arbitrary values of the public claim. -/
theorem strict_check_words (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)
    (actual claimed : ℕ) (rows : Sym2 (Fin d) → Fin (n+1) → ℕ)
    {src : Set ℕ} {r m es u mu} (ready : SideReady D A pub src r m)
    (input : CheckImage (layout D A.power A.header) src n actual claimed rows m)
    (space : LocalRow.Space (layout D A.power A.header) w n b h K s (readings pub 0) actual claimed)
    (directorySep : ∀ x ∈ src, x < A.out ∨ A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ x)
    (scatter : Runs pub mac (strictSide n b h K s) r m es u mu) :
    ∃ v : CheckAddresses, CheckWords blocks b h K s v pub (D.axis,rows) D.pair.val.1 D.pair.val.2 u mu ∧
      ∀ p : {p : Packet n d blocks // p.1.1 D.axis = D.pair}, SelectorRead.Stored (readings mu)
        (v.bank+packetIndex p.val*bankWidth n b h K s) (D.select p.val) := by
  obtain ⟨x,z,exterior,_,_,_,result⟩ := strictSide_recover D A pub mac src r m ready scatter
  let E := D.withWords x z
  have streams := crossing_exterior D A x z exterior
  have entry : SideReady E A pub src r m := {ready with crosses := streams ▸ ready.crosses}
  have keep (a : ℕ) (ha : a ∈ src) : mu a = m a := by
    rcases directorySep a ha with low | high
    · exact result.source a ha low
    · exact result.above a ha high
  have im := input.transfer keep
  let v : CheckAddresses := ⟨A.power,A.header,D.base,actual,claimed⟩
  have retain (j : Reg) (hj : Control j) (h7 : j ≠ 7) : readings u j = readings r j :=
    congrArg Fin.val (result.keep j hj h7)
  refine ⟨v,⟨ready.protect.loaded ready.loaded keep,im.actualAt,im.claimedAt,im.table,space,?_⟩,?_⟩
  · exact ⟨(retain _ (by decide) (by decide)).trans ready.entry.zero,
      (retain _ (by decide) (by decide)).trans ready.entry.one,(retain _ (by decide) (by decide)).trans ready.entry.axis,
      (retain _ (by decide) (by decide)).trans ready.entry.left,(retain _ (by decide) (by decide)).trans ready.entry.right⟩
  · intro p
    simpa only [v,E,PacketRowData.withWords,OwnedVertex.bankAt,ready.stride] using
      stored_after_strictSide entry result p.val p.property

/-- Inverting the scalar scatter retains the advertised diagonal row independently of the
private singleton bits. The local declaration checker thus receives the actual table. -/
theorem diagonal_check_words (v : CheckAddresses) (decl : LengthDeclaration n d) (x : Fin d)
    (D : SingleRowData n d (blocks*(h*b))) (axis : D.axis = decl.1) (left : D.left = x) (right : D.right = x)
    {src : Set ℕ} {r m es u mu} (en : Entry D.axis D.left D.right r)
    (sel : r 36 = DiagonalResidueRAM.word w D.selector) (cross : r 37 = DiagonalResidueRAM.word w D.crossing)
    (loaded : (v.layout d blocks b h).Loaded n (readings pub) (readings m))
    (protection : Protected (v.layout d blocks b h) n (pub 0).val src)
    (space : LocalRow.Space (v.layout d blocks b h) w n b h K s (readings pub 0) v.actual v.claimed)
    (input : CheckImage (v.layout d blocks b h) src n v.actual v.claimed decl.2 m)
    (prepared : D.PreparedRow src m) (fZ : (pub 0).val+56 ∈ src) (fB : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = d^(n+1)) (bankAt : readings m ((pub 0).val+88) = D.bank)
    (room : SingleRoom w n d (blocks*(h*b)) (pub 0).val D.bank)
    (scatter : Runs pub mac (diagonalSide n) r m es u mu) : CheckWords blocks b h K s v pub decl x x u mu := by
  let E := D.withTape (ChoiceTape.extend (es.flatMap TeamRAM.Event.choices))
  obtain ⟨_,_,kept,_,_,out⟩ := singleStage_recover pub mac (v.layout d blocks b h) D src r m en sel cross
    loaded space.frameFit prepared fZ fB zAt bankAt room.frameFit room.keys room.allocation scatter
  have eprep : E.PreparedRow src m := D.prepared_withTape _ m prepared
  have keep (j : ℕ) (hj : j ∈ src) : mu j = m j := (congrFun out j).trans (E.before_source m eprep _ j hj)
  have im := input.transfer keep
  refine ⟨protection.loaded loaded keep,im.actualAt,im.claimedAt,im.table,space,?_⟩
  simpa only [axis,left,right] using en.keep kept

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamRawSideSpace
section
/-! # Physical source and destination geometry of an unvalidated strict row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.CellDispatch RoutingISA.OwnedStages RoutingISA.OwnedVertex
open Physical Physical.Owned Tally Scatter VPVNP.BurstRAM DiagonalResidueRAM

/-- All source and destination geometry needed by a returning strict side. These
bounds do not constrain the advertised cut counts or the actual crossing-stream values. -/
structure RawSideSpace {w n d : ℕ} (blocks b h K s : ℕ) (v : CheckAddresses)
    (single out : ℕ) (i : Fin (n+1)) (pair : Symbols d) (pub : Arg → Word w) (src : Set ℕ) : Prop where
  /-- Physical frame and mixed-radix packet bounds. -/
  packet : PacketRoom (v.layout d blocks b h) w n b h K s (pub 0).val
  /-- Ordered singleton-family allocation. -/
  singleton : SingleRoom w n d (blocks*(h*b)) (pub 0).val single
  /-- Input metadata survives writes to the row banks. -/
  frame : Protected (v.layout d blocks b h) n (pub 0).val src
  /-- The actual singleton key count and bank pointer are source words. -/
  fields : (pub 0).val+56 ∈ src ∧ (pub 0).val+88 ∈ src
  /-- Every selected packet rectangle misses all protected inputs. -/
  packetSource : ∀ p : Packet n d blocks, p.1.1 i = pair → ∀ x ∈ src,
    x < bankAt v.bank (bankWidth n b h K s) p ∨ bankAt v.bank (bankWidth n b h K s) p+bankWidth n b h K s ≤ x
  /-- Every singleton destination lies outside the protected source words. -/
  singleSource : ∀ u z : Label (n+1) d, ∀ j < blocks*(h*b),
    singleBase single (d^(n+1)) (blocks*(h*b)) (finFunctionFinEquiv u).val (finFunctionFinEquiv z).val+j ∉ src
  /-- All singleton destinations start after the packet bank. -/
  beforeSingle : v.bank+(d*d)^(n+1)*2*blocks*bankWidth n b h K s ≤ single
  /-- The vertex directory starts after the packet bank. -/
  beforeVertex : v.bank+(d*d)^(n+1)*2*blocks*bankWidth n b h K s ≤ out
  /-- The terminal directory cursor fits the machine word. -/
  directory : out+(2*blocks*(d.choose 2)^n)*(3*2^n) < 2^w
  /-- The vertex directory is separated from all protected source words. -/
  source : ∀ x ∈ src, x < out ∨ out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ x
  /-- Scratch for the following row checker is physically allocated. -/
  checker : LocalRow.Space (v.layout d blocks b h) w n b h K s (readings pub 0) v.actual v.claimed

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubeScatterCheckedPayload
section


/-! # Decoding the routed shared payload from actual public and owned-row checks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {a q blocks K h b s : ℕ}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- The physical prefix readback identifies one selector tuple for all teams. Their actual
row and public-minimum returns force its declaration, pin every auxiliary total and make
these very received RAM words decode to a unique common payload. -/
theorem SharedWriters.decode_checked (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (select : Packet a q blocks → Selector a K h)
    (readback : ∀ p : Symbols q, (f.receivedRows g group p).take
      (rowSelectorBits a q blocks K h decl.1 (Sym2.mk p.val.1 p.val.2)) = commonSelectors select decl.1 p)
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    (scans : CheckedScans group pub mac decl select b s)
    (labels : q^(a+1) ≤ 2^w) (packets : Cube.Physical.Owned.packetTrials a q blocks*(h*s) < 2^w)
    (cap : declarationCap a q blocks b h s < 2^w)
    {p : Arg → Word w} {mc : TeamOpcode.Macros w 8} {reg : Bank w} {m : Memory w} {es t' mt}
    (minRun : Runs p mc CubeLengths.publicMinimum reg m es t' mt)
    (fit : CubeLengths.Fits w (readings p) (readings m))
    (shape : (CubeLengths.layout (readings p) (readings m)).entries = q*q*(a+1))
    (dim : (CubeLengths.layout (readings p) (readings m)).coordinates = a+1)
    (index : (CubeLengths.layout (readings p) (readings m)).chosen = decl.1.val)
    (table : CubeLengths.StoredRows (readings m) (CubeLengths.layout (readings p) (readings m)).claimed decl.2) :
    (∃! x : DeclaredShared blocks b h K s decl, sharedWords decl x = f.receivedRows g group) ∧
      ∀ j : Fin (a+1), readings m ((CubeLengths.layout (readings p) (readings m)).totals+j.val) = ∑ row, decl.2 row j := by
  obtain ⟨passing,totals⟩ := scans.passes labels packets cap minRun fit shape dim index table
  refine ⟨writer.decode_received frame ?_ ?_,totals⟩
  · intro sym
    rw [readback,commonSelectors_decode]
    rfl
  · intro other prefixes
    exact (commonSelectors_injective decl.1 (fun sym => (prefixes sym).symm.trans (readback sym))) ▸ passing

/-- Payload recovery using the two adjacent programs in the actual signed scheduling table.
The header decoder's stores provide the totals before the native minimum test. -/
theorem SharedWriters.decode_scheduled (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (select : Packet a q blocks → Selector a K h)
    (readback : ∀ sym : Symbols q, (f.receivedRows g group sym).take
      (rowSelectorBits a q blocks K h decl.1 (Sym2.mk sym.val.1 sym.val.2)) = commonSelectors select decl.1 sym)
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    (scans : CheckedScans group pub mac decl select b s) (labels : q^(a+1) ≤ 2^w)
    (packets : Cube.Physical.Owned.packetTrials a q blocks*(h*s) < 2^w) (cap : declarationCap a q blocks b h s < 2^w)
    (dyn : HeaderDecode.Layout) {p : Arg → Word w} {mc : TeamOpcode.Macros w 8}
    {reg : Bank w} {m : Memory w} {es u mu fs t' mt}
    (decode : Runs p mc HeaderDecode.program reg m es u mu) (minimum : Runs p mc CubeLengths.minimum u mu fs t' mt)
    (fits : HeaderDecode.Fits dyn w) (atFrame : HeaderDecode.AtFrame dyn (readings p) (readings m))
    (primary : readings p 0+63 < 2^w) (header : dyn.header+12 < 2^w) (totalsRoom : dyn.totals+dyn.a ≤ 2^w)
    (separate : dyn.dense+dyn.entries ≤ dyn.totals ∨ dyn.totals+dyn.a ≤ dyn.dense)
    (sumRoom : dyn.d*dyn.d*dyn.cap < 2^w) (radix : dyn.d = q) (axes : dyn.a = a+1) :
    let l := CubeLengths.layout (readings p) (readings mu)
    CubeLengths.Fits w (readings p) (readings mu) → l.claimed = dyn.dense → l.totals = dyn.totals →
      l.coordinates = dyn.a → l.chosen = decl.1.val → CubeLengths.StoredRows (readings mu) l.claimed decl.2 →
      (∃! x : DeclaredShared blocks b h K s decl, sharedWords decl x = f.receivedRows g group) ∧
        ∀ j : Fin (a+1), readings mu (l.totals+j.val) = ∑ row, decl.2 row j := by
  intro l fit dense target dim index table
  obtain ⟨least,totals⟩ := scheduledMinimum_return decl dyn decode minimum fits atFrame primary header
    totalsRoom separate sumRoom radix axes fit dense target dim index table
  have pass := (rows_and_minimum_iff group b s select decl).mp
    ⟨fun _ _ _ => scans.row_counts labels packets cap _,least⟩
  refine ⟨writer.decode_received frame ?_ ?_,totals⟩
  · intro sym
    rw [readback,commonSelectors_decode]
    rfl
  · intro other prefixes
    exact (commonSelectors_injective decl.1 (fun sym => (prefixes sym).symm.trans (readback sym))) ▸ pass

end TeamContraction

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubeTeamRawStrictReturn
section


/-! # Reading a canonical declaration row from its real strict-side execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.CellDispatch RoutingISA.OwnedStages RoutingISA.OwnedVertex
open Physical Physical.Owned Tally Scatter VPVNP.BurstRAM DiagonalResidueRAM

/-- Every real strict-side return observes its own selector words in the incoming prefix.
Both singleton passes and the vertex writer leave precisely those selector fields available
to the subsequent checker, regardless of the incoming crossing words. -/
theorem rawStrict_return {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (v : CheckAddresses) (decl : LengthDeclaration n d) (pair : Symbols d) (high : Bool)
    (single sel out : ℕ) (src : Set ℕ) (raw : List Bool) {r : Bank w} {m : Memory w} {es t mt}
    (entry : Entry decl.1 pair.val.1 pair.val.2 r) (group : readings r 3 = (if high then pair.val.2 else pair.val.1).val)
    (selAt : r 36 = word w sel) (outAt : readings r 7 = out)
    (loaded : (v.layout d blocks b h).Loaded n (readings pub) (readings m))
    (image : CheckImage (v.layout d blocks b h) src n v.actual v.claimed decl.2 m)
    (zAt : readings m ((pub 0).val+56) = d^(n+1)) (singleAt : readings m ((pub 0).val+88) = single)
    (space : RawSideSpace blocks b h K s v single out decl.1 pair pub src)
    (len : raw.length = 2*blocks*(d.choose 2)^n*selectorWidth n K h) (bits : Resident src m sel raw)
    (run : Runs pub mac (strictSide n b h K s) r m es t mt) :
    CheckWords blocks b h K s v pub decl pair.val.1 pair.val.2 t mt ∧
      (∀ x ∈ src, mt x = m x) ∧ (∀ j, Control j → j ≠ 7 → t j = r j) ∧
      t 36 = word w (sel+raw.length) ∧ readings t 7 = out+(2*blocks*(d.choose 2)^n)*(3*2^n) ∧
      ∃ S : Packet n d blocks → Selector n K h, raw = commonSelectors S decl.1 pair ∧
        ∀ p : {p : Packet n d blocks // p.1.1 decl.1 = pair}, SelectorRead.Stored (readings mt)
          (v.bank+packetIndex p.val*bankWidth n b h K s) (S p.val) := by
  obtain ⟨_,y,my,_,_,scatter,vertices⟩ := seq_split run
  obtain ⟨_,u,mu,_,_,pack,doubled⟩ := seq_split scatter
  let L := v.layout d blocks b h
  obtain ⟨control1,sel1,source1,S,observed,stored⟩ := rawPacketStage_return pub mac L src decl.1 pair high
    sel raw r m entry group selAt loaded space.packet space.packetSource len bits pack
  -- Only geometry and the recovered selectors are used by the singleton/vertex suffix.
  let D : PacketRowData n d blocks b h K s := ⟨decl.1,pair,high,v.bank,bankWidth n b h K s,sel,0,S,
    fun _ _ _ => false,fun _ _ _ => false⟩
  let A : SideData n d blocks b h := ⟨v.powers,v.header,single,out,fun _ _ => false⟩
  have room : RawTailRoom D A pub src := ⟨rfl,space.packet,space.singleton,space.frame,space.fields,
    space.singleSource,space.beforeSingle,space.beforeVertex,space.directory,space.source⟩
  have z := (congrArg Fin.val (source1 _ space.fields.1)).trans zAt
  have bank := (congrArg Fin.val (source1 _ space.fields.2)).trans singleAt
  obtain ⟨control2,sel2,cursor,source2,final⟩ := rawTail_return D A src (entry.keep control1)
    ((congrArg Fin.val (control1 _ (by decide))).trans group) ((congrArg Fin.val (control1 _ (by decide))).trans outAt)
    (space.frame.loaded loaded source1) z bank room stored doubled vertices
  have keep (j : Reg) (hj : Control j) (h7 : j ≠ 7) := (control2 j hj h7).trans (control1 j hj)
  have old (x : ℕ) (hx : x ∈ src) := (source2 x hx).trans (source1 x hx)
  have im := image.transfer old
  have k (j : Reg) (hj : Control j) (h7 : j ≠ 7) := congrArg Fin.val (keep j hj h7)
  refine ⟨⟨space.frame.loaded loaded old,im.actualAt,im.claimedAt,im.table,space.checker,?_⟩,old,keep,
    sel2.trans sel1,cursor,S,observed,fun p => final p.val p.property⟩
  exact ⟨(k _ (by decide) (by decide)).trans entry.zero,(k _ (by decide) (by decide)).trans entry.one,
    (k _ (by decide) (by decide)).trans entry.axis,(k _ (by decide) (by decide)).trans entry.left,
    (k _ (by decide) (by decide)).trans entry.right⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0392x3
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockLocalRoles
section
/-! # The native clock of arbitrary local row returns

A different team may reject its own row. The local bound follows from
the actual scatter trace and this row's checked words alone.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube BorderVNP.Cube.Tally Physical Physical.Owned Scatter TeamRows TeamRowClock
open Padding.Banks TeamRowSources RoutingISA.Owned RoutingISA.OwnedStages VPVNP.BurstRAM DiagonalResidueRAM

variable {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

theorem returning_test_cost {c : Code} {regs m es t mt} {ticks : ℕ} {ok : Prop} {P : NatState → Prop}
    (checked : TestRun pub mac c regs m ticks ok P) (det : c.deterministic=true)
    (run : Runs pub mac c regs m es t mt) : traceCost es ≤ ticks := by
  obtain ⟨fs,u,mu,other,bound,_⟩ := checked.complete (checked.sound run).1
  rw [(run.unique_of_deterministic det other).1]
  exact bound

/-- Arbitrary returned strict role, including both differently owned
endpoint views. No assumption is made on any unvisited declaration row. -/
theorem strictRole_return_cost (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)
    {r m es t mt} {src : Set ℕ} (ready : SideReady D A pub src r m) (actual claimed : ℕ)
    (rows : Sym2 (Fin d) → Fin (n+1) → ℕ)
    (input : CheckImage (OwnedStages.layout D A.power A.header) src n actual claimed rows m)
    (space : LocalRow.Space (OwnedStages.layout D A.power A.header) w n b h K s (readings pub 0) actual claimed)
    (labels : d^(n+1) ≤ 2^w) (packets : packetTrials n d blocks*(h*s) < 2^w)
    (cap : declarationCap n d blocks b h s < 2^w)
    (separate : ∀ x ∈ src, x<A.out ∨ A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ x)
    (run : Runs pub mac (strictRole n b h K s) r m es t mt) :
    traceCost es ≤ physicalRoleTicks blocks b h K s D.axis
      (TeamRowSources.oriented D.pair D.high).1 (TeamRowSources.oriented D.pair D.high).2 := by
  obtain ⟨gs,u,mu,hs,rfl,side,check⟩ := CellDispatch.seq_split run
  obtain ⟨_,_,_,_,_,sideCap,_⟩ := strictSide_recover D A pub mac src r m ready side
  obtain ⟨v,z,stored⟩ := strict_check_words D A actual claimed rows ready input space separate side
  have test := LocalRow.strictChecked_run pub mac u mu (v.layout d blocks b h) D.axis D.pair b h K s
    v.actual v.claimed D.select rows z.loaded z.actual z.claimed z.table z.space rfl labels packets cap
    stored z.entry.zero z.entry.one z.entry.axis z.entry.left z.entry.right
  have cost := returning_test_cost test (LocalRow.strictChecked_deterministic ..) check
  rw [strictRole_ticks D A]
  exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add sideCap cost)

/-- Returning repeated-symbol role, using only the actual singleton bank
and the checker's own computed subtotals. -/
theorem diagonalRole_return_cost {l : TeamRowPrepare.Layout} (A : Padding.Banks.Data n l.d blocks b h K s)
    (power actual claimed : ℕ) (rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ) (g : Fin l.d) {r m es t mt}
    (ready : DiagonalReady A l power g pub r m)
    (protection : OwnedStages.Protected (rowLayout A l power) n (pub 0).val (source l power n))
    (input : CheckImage (rowLayout A l power) (source l power n) n actual claimed rows m)
    (space : LocalRow.Space (rowLayout A l power) w n b h K s (readings pub 0) actual claimed)
    (labels : l.d^(n+1) ≤ 2^w) (cap : declarationCap n l.d blocks b h s < 2^w)
    (run : Runs pub mac (diagonalRole n b h K s) r m es t mt) :
    traceCost es ≤ physicalRoleTicks blocks b h K s A.axis g g := by
  let key := TeamRowSources.key (g,g)
  let D := A.single g g (l.view key) (l.crossing key)
  let L := rowLayout A l power
  obtain ⟨gs,u,mu,hs,rfl,stage,checker⟩ := CellDispatch.seq_split run
  have hist := singleStage_recover pub mac L D (source l power n) r m
    ready.entry ready.selector ready.crossing ready.loaded ready.fit ready.prepared ready.fields.1 ready.fields.2
    ready.labels ready.bank ready.room.frameFit ready.room.keys ready.room.allocation stage
  let recovered := D.withTape (ChoiceTape.extend (gs.flatMap TeamRAM.Event.choices))
  have after : mu=(recovered.before m (singlePairTrials n l.d)).2 := hist.2.2.2.2.2
  have prepared := D.prepared_withTape (ChoiceTape.extend (gs.flatMap TeamRAM.Event.choices)) m ready.prepared
  have same x (hx : x ∈ source l power n) : mu x=m x :=
    (congrFun after x).trans (recovered.before_source m prepared _ x hx)
  have im := input.transfer same
  have en := ready.entry.keep hist.2.2.1
  have test := LocalRow.diagonalChecked_run pub mac u mu L A.axis g b h K s actual claimed A.select rows
    (protection.loaded ready.loaded same) im.actualAt im.claimedAt im.table space rfl labels cap
    en.zero en.one en.axis en.left en.right
  have cost := returning_test_cost test (LocalRow.diagonalChecked_deterministic ..) checker
  have eq := TeamRows.physicalCostAt_diagonal l A rfl g (l.view key) (l.crossing key)
  rw [TeamRows.physicalCostAt_key l blocks b h K s A.axis rfl (g,g)] at eq
  rw [eq]
  exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hist.2.1 cost)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockRowFold
section
/-! # Local clocks on the chronological owned-row history

The physical owner word and the two symbols determine which callback runs
at each ordinal. Each claimed row is read only on its own visited side.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube BorderVNP.Cube.TeamRows TeamRowPrepare VPVNP.BurstRAM Finset

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {l : TeamRowPrepare.Layout}

def rowBudget (l : TeamRowPrepare.Layout) (owner cost : ℕ → ℕ) (q : ℕ) :=
  TeamRowPrepare.prepare.slots+5+if owner (q/l.d)=l.teamID then cost q else 0

/-- Fold a measured local visit on the actual intermediate states and owner
words. The reachable-state predicate can track the live vertex cursor and
the exact source addresses for the next role. -/
theorem rows_traceCost {strict diagonal : Code} {q s m rows es t mt}
    (history : ReturnedRows pub mac l strict diagonal q s m rows es t mt)
    (owner cost : ℕ → ℕ) (I : ℕ → Word w → Memory w → Prop)
    (entry : I q (s 7) m)
    (skip : ∀ j < l.d*l.d, ∀ k mem, I j k mem → owner (j/l.d) ≠ l.teamID → I (j+1) k mem)
    (words : ∀ j < l.d*l.d, ∀ k mem, I j k mem → readings mem (l.ownerBase+j/l.d)=owner (j/l.d))
    (visitCost : ∀ j < l.d*l.d, ∀ u mu ys v mv, I j (u 7) mu → owner (j/l.d)=l.teamID →
      ReadyRow l (readings mu) j (.ofWords u mu) →
      Runs pub mac (if j/l.d=j%l.d then diagonal else strict) u mu ys v mv →
      traceCost ys ≤ cost j ∧ I (j+1) (v 7) mv) :
    traceCost es ≤ (∑ j ∈ Ico q (l.d*l.d),rowBudget l owner cost j)+1 := by
  induction history with
  | done => simp only [Ico_self,sum_empty,zero_add]; rfl
  | @row q s m ps ys a bs b mt c rs gs t mz more prep ready visit bump rest ih =>
    have control : a 7 = s 7 := prep.keepsReg prepare_keeps
    have after : c 7 = b 7 := bump.keepsReg (by decide)
    have entered : I q (a 7) m := control ▸ entry
    have word := words q more _ _ entered
    have role :
        traceCost ys ≤ (if owner (q/l.d)=l.teamID then cost q else 0) ∧ I (q+1) (b 7) mt := by
      cases visit with
      | skip miss =>
        have off : owner (q/l.d) ≠ l.teamID := word ▸ miss
        exact ⟨by simp [off,traceCost,VPVNP.RAMBuckets.cost],skip q more _ _ entered off⟩
      | offDiagonal on diff run =>
        have owned : owner (q/l.d) = l.teamID := word ▸ on
        rw [ite_eq_left owned]
        exact visitCost q more a m _ _ _ entered owned ready (by rwa [ite_eq_right diff])
      | onDiagonal on same run =>
        have owned : owner (q/l.d) = l.teamID := word ▸ on
        rw [ite_eq_left owned]
        exact visitCost q more a m _ _ _ entered owned ready (by rwa [ite_eq_left same])
    have tail := ih (after ▸ role.2)
    have cp := prep.cost_le_slots (by decide)
    have cb : traceCost bs ≤ 2 := bump.cost_le_slots (by decide)
    rw [sum_eq_sum_Ico_succ_bot more]
    dsimp only [rowBudget] at tail ⊢
    have tickCost {x : List (TeamRAM.Event w)} : traceCost (tick w::x)=1+traceCost x := rfl
    rw [tickCost,Transmission.cost_append,Transmission.cost_append,Transmission.cost_append,tickCost,tickCost]
    omega

/-- Charge all four portions of a returning owned-group program, even when
other teams' declaration rows have yet to be checked. -/
theorem ownedHistory_traceCost {n b h K sym : ℕ} {r m es t mt} (owner cost : ℕ → ℕ)
    (H : OwnedReturnTrace pub mac l n b h K sym r m es t mt)
    (I : ℕ → Word w → Memory w → Prop) (entry : I 0 (H.scanStart 7) m)
    (skip : ∀ j < l.d*l.d, ∀ k mem, I j k mem → owner (j/l.d) ≠ l.teamID → I (j+1) k mem)
    (words : ∀ j < l.d*l.d, ∀ k mem, I j k mem → readings mem (l.ownerBase+j/l.d)=owner (j/l.d))
    (visitCost : ∀ j < l.d*l.d, ∀ u mu ys v mv, I j (u 7) mu → owner (j/l.d)=l.teamID →
      ReadyRow l (readings mu) j (.ofWords u mu) →
      Runs pub mac (if j/l.d=j%l.d then diagonalRole n b h K sym else strictRole n b h K sym) u mu ys v mv →
      traceCost ys ≤ cost j ∧ I (j+1) (v 7) mv) :
    traceCost es ≤ 4+(TeamRows.ticks l owner cost+11) := by
  have start : traceCost H.startEvents ≤ 4 := H.start.cost_le_slots (by decide)
  have init := H.setup.cost_le_slots (by decide)
  have endCost : traceCost H.finishEvents ≤ 11 := H.finish.cost_le_slots (by decide)
  have rows := rows_traceCost H.history owner cost I entry skip words visitCost
  rw [H.chronology,Transmission.cost_append,Transmission.cost_append,Transmission.cost_append]
  rw [Nat.Ico_zero_eq_range] at rows
  unfold TeamRows.ticks
  dsimp only [rowBudget] at rows
  omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0006
section


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingOperands
section
/-! # The padding verifier's operands in the actual primary and secondary headers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA RoutingISA.CubeHeaderInstall VPVNP.BurstRAM DiagonalResidueRAM Tally

/-- Native allocations whose pointers are read from the literal primary extension. -/
structure Pointers where
  /-- The base-d powers array. -/
  powers : ℕ
  /-- One owner number per grouping symbol. -/
  owners : ℕ
  /-- One occupied width per directed pair. -/
  widths : ℕ
  /-- Three native address fields per directed pair. -/
  triples : ℕ
  /-- First word of the complete singleton reservation. -/
  singles : ℕ

/-- Padding and host-scatter extension fields shared by the actual 81-word decoder. -/
def Pointers.operand (P : Pointers) (n d b h K s : ℕ) : ℕ → Option ℕ
  | 56 => some (d^(n+1)) | 57 => some P.widths | 62 => some P.powers | 77 => some P.owners
  | 88 => some P.singles | 91 => some P.triples | 93 => some (bankWidth n b h K s)
  | 94 => some (selectorWidth n K h) | _ => none

/-- Decode any of these eight real scalar words through both overlays in the supplied
literal stream. This lemma also applies when another frame builder spells the same words. -/
theorem Pointers.resident_at {w : ℕ} (P : Pointers) (pub : Arg → Word w) (m : Memory w)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h K s : ℕ)
    {field v : ℕ}
    (installed : ∀ j : Fin 81, 31+j.val=field → m ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j)
    (literal : ∀ j : Fin 81, ∀ v, P.operand n d b h K s (31+j.val) = some v → (old j).val = v)
    (chosen : P.operand n d b h K s field = some v) :
    readings m ((pub 0).val+field) = v := by
  have active : field ∈ [56,57,62,77,88,91,93,94] := by unfold operand at chosen; split at chosen <;> simp_all
  have bounds : 31 ≤ field ∧ field ≤ 111 := by simp at active; omega
  let j : Fin 81 := ⟨field-31,by omega⟩
  have e : j.val+31 = field := by dsimp [j]; omega
  have raw := installed j (by omega)
  unfold jointFields at raw
  rw [GeometryAdvice.Allocation.fields_other _ _ _ _ _ _ _ _ j (by simp [e] at active ⊢; omega),
    pinFields_other _ _ _ _ _ _ _ _ j (by simp [e] at active ⊢; omega)] at raw
  have addr : (pub 0).val+31+j.val = (pub 0).val+field := by omega
  rw [addr] at raw
  exact (congrArg Fin.val raw).trans (literal j v (by simpa only [Nat.add_comm 31,e] using chosen))

/-- Read from a complete freshly installed extension. -/
theorem Pointers.resident {w : ℕ} (P : Pointers) (pub : Arg → Word w) (m : Memory w)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h K s : ℕ)
    (installed : ∀ j : Fin 81, m ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j)
    (literal : ∀ j : Fin 81, ∀ v, P.operand n d b h K s (31+j.val) = some v → (old j).val = v)
    {field v : ℕ} (chosen : P.operand n d b h K s field = some v) :
    readings m ((pub 0).val+field) = v :=
  Pointers.resident_at P pub m old fresh profile gates outputs width off ell d n blocks b h K s (fun j _ => installed j) literal chosen

/-- The dynamic declaration decoder preserves its static block-count and packet pointer,
including when either packet rectangle is empty. -/
theorem secondary_banks (stat : CubeHeaderInstall.Inputs) (n bits broadcast : ℕ) (old : ℕ → ℕ) :
    let final := (stat.decoder broadcast).finalImage (stat.image n bits old)
    final (stat.header+7) = stat.blocks ∧ final (stat.header+8) = stat.packetBase := by
  intro final
  have preserve (j : ℕ) (lo : 7 ≤ j) (hi : j ≤ 8) :
      final (stat.header+j) = stat.value n bits j := by
    change (stat.decoder broadcast).finalImage _ _ = _
    rw [HeaderDecode.Layout.finalOutside _ _ (by change _ ≠ stat.header+5; omega)
      (Or.inl (by change _ < stat.header+13+stat.entries; omega))
      (Or.inl (by change _ < stat.header+13+2*stat.entries; omega))]
    simp [Inputs.image,show stat.header+j < stat.header+13 by omega]
  exact ⟨preserve 7 le_rfl (by decide),preserve 8 (by decide) le_rfl⟩

/-- Read the selected coordinate divisor from the actual image of the native powers install. -/
theorem installed_power {n d base : ℕ} (old : ℕ → ℕ) (i : Fin (n+1)) :
    CubePowers.image d base (n+1) old (base+i.val) = d^i.val := by simp [CubePowers.image,i.isLt]

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingPublished
section
/-! # Recovering the native padding layout from the literal and computed frame words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA RoutingISA.CubeHeaderInstall VPVNP.BurstRAM Tally

/-- Inputs of the geometry allocation used by the genuine joint extension. -/
structure Bootstrap (w : ℕ) where
  /-- Base of the geometry allocation. -/
  fresh : ℕ
  /-- Encoded profile length. -/
  profile : ℕ
  /-- Number of emitted geometry gates. -/
  gates : ℕ
  /-- Number of gathered geometry outputs. -/
  outputs : ℕ
  /-- Encoding width of a geometry word. -/
  width : ℕ
  /-- Geometry stream offset and length. -/
  off : ℕ
  /-- Length of the geometry stream. -/
  ell : ℕ
  /-- Caller-supplied extension before the geometry and cube scalar overlays. -/
  old : Fin 81 → Word w

variable {w n d blocks b h K s : ℕ}

/-- The actual secondary header allocated by the geometry program. -/
def Bootstrap.stat (B : Bootstrap w) (d n blocks b h s : ℕ) :=
  geometryInputs B.fresh B.profile B.gates B.outputs B.width w d n blocks b h s

/-- The actual literal array decoded by the primary extension routine. -/
def Bootstrap.extension (B : Bootstrap w) (d n blocks b h s : ℕ) :=
  jointFields B.old B.fresh B.profile B.gates B.outputs B.width B.off B.ell d n blocks b h s

/-- Native table and bank layout in terms of the scalar geometry and placed allocations. -/
def Pointers.layout (P : Pointers) (frame team packet : ℕ) (axis : Fin (n+1)) (d blocks b h K s : ℕ) : Layout :=
  ⟨frame,d,d^(n+1),d^axis.val,P.owners,P.widths,P.triples,P.singles,packet,blocks,h*b,
    bankWidth n b h K s,selectorWidth n K h,team⟩

/-- Primary extension slots read by the padding routine. -/
def fixedFields : List ℕ := [56,57,59,61,62,63,77,88,91,93,94]

/-- Concrete readouts of the ordinary boot, joint literal array, decoded declaration and power install.
They may be transported to a later memory by agreement at their displayed addresses. -/
structure Published (P : Pointers) (B : Bootstrap w) (pub : Arg → Word w) (m : Memory w)
    (team : ℕ) (axis : Fin (n+1)) (d blocks b h K s : ℕ) : Prop where
  /-- The team number at primary word zero. -/
  core : readings m (readings pub 0) = team
  /-- The eleven literal words read by the verifier survive to its entry. -/
  extended : ∀ j : Fin 81, 31+j.val ∈ fixedFields → m ((pub 0).val+31+j.val) = B.extension d n blocks b h s j
  /-- The eight designated literal words in the caller's physical arena extension. -/
  literal : ∀ j : Fin 81, ∀ v, P.operand n d b h K s (31+j.val) = some v → (B.old j).val = v
  /-- Actual chosen coordinate in the returned dynamic declaration. -/
  axisWord : readings m ((B.stat d n blocks b h s).header+5) = axis.val
  /-- The two secondary words in the image returned by `prepare_after_geometry`. -/
  secondary : ∃ broadcast old, ∀ j ∈ [7,8],
    let stat := B.stat d n blocks b h s
    readings m (stat.header+j) = (stat.decoder broadcast).finalImage (stat.image n (selectorWidth n K h) old) (stat.header+j)
  /-- The selected power-table word from the complete native powers install. -/
  power : ∃ old, readings m (P.powers+axis.val) = CubePowers.image d P.powers (n+1) old (P.powers+axis.val)

/-- The numeric room supplied by the two genuine startup passes, including both loop bounds. -/
structure Bootstrap.Room (B : Bootstrap w) (P : Pointers) (pub : Arg → Word w) (d n blocks b h K s : ℕ) : Prop where
  /-- Verified secondary header allocation and primary frame extent. -/
  install : (B.stat d n blocks b h s).Fits w n (selectorWidth n K h) (readings pub 0)
  /-- Word for the geometry profile length. -/
  profile : B.profile < 2^w
  /-- Word for the actual block width. -/
  block : h*b < 2^w
  /-- Extent of the powers installation. -/
  powers : P.powers+(n+1) ≤ 2^w
  /-- The runtime pair counter including its last value. -/
  square : d^(n+1)*d^(n+1) < 2^w

/-- Reading the actual prepared frame gives precisely the physical layout, and all
addresses used by the fixed setup are representable. -/
theorem Published.decode {P : Pointers} {B : Bootstrap w} {pub : Arg → Word w} {m : Memory w}
    {team : ℕ} {axis : Fin (n+1)} (words : Published P B pub m team axis d blocks b h K s)
    (room : B.Room P pub d n blocks b h K s) :
    let stat := B.stat d n blocks b h s
    Layout.fromFrame (readings pub 0) (readings m) =
      P.layout (readings pub 0) team stat.packetBase axis d blocks b h K s ∧
    HeaderFits w (readings pub 0) (readings m) := by
  intro stat
  have take (f v : ℕ) (hh : P.operand n d b h K s f = some v) :=
    P.resident_at pub m B.old B.fresh B.profile B.gates B.outputs B.width B.off B.ell d n blocks b h K s
      (fun j eq => words.extended j (by rw [eq]; unfold Pointers.operand at hh; split at hh <;> simp_all [fixedFields]))
      words.literal hh
  have z := take 56 _ rfl
  have wi := take 57 _ rfl
  have po := take 62 _ rfl
  have ow := take 77 _ rfl
  have si := take 88 _ rfl
  have tr := take 91 _ rfl
  have bw := take 93 _ rfl
  have sw := take 94 _ rfl
  have scalar (k v : ℕ) (hk : k ∈ fixedFields)
      (chosen : CubeHeaderInstall.operand stat.header d (n+1) (h*b) blocks B.profile
        (Physical.declarationCap n d blocks b h s) k = some v) (fit : v < 2^w) :
      readings m ((pub 0).val+k) = v :=
    resident_operand_at pub m B.old B.fresh B.profile B.gates B.outputs B.width B.off B.ell d n blocks b h s
      (fun j eq => words.extended j (eq ▸ hk)) chosen fit
  have hd : readings m (readings pub 0+59) = d := by
    apply scalar 59 d (by decide) rfl
    have hs : d*d < 2^w := room.install.square
    by_cases zero : d=0
    · simp [zero]
    · exact (Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero zero)).trans_lt hs
  have head : readings m (readings pub 0+63) = stat.header := by
    apply scalar 63 stat.header (by decide) rfl
    have room' : stat.header+13+2*stat.entries+stat.a < 2^w := room.install.bank
    omega
  have block := scalar 61 (h*b) (by decide) rfl room.block
  obtain ⟨origin,old,store⟩ := words.secondary
  obtain ⟨hb,hp⟩ := secondary_banks stat n (selectorWidth n K h) origin old
  have blocksAt : readings m (stat.header+7) = blocks := (store 7 (by simp)).trans hb
  have packetAt : readings m (stat.header+8) = stat.packetBase := (store 8 (by simp)).trans hp
  obtain ⟨initial,pe⟩ := words.power
  have power : readings m (P.powers+axis.val) = d^axis.val := pe.trans (installed_power initial axis)
  change readings m (readings pub 0+61) = h*b at block
  have zz : readings m (readings pub 0+56) = d^(n+1) := z
  have pw : readings m (readings pub 0+62) = P.powers := po
  refine ⟨?_,?_⟩
  · dsimp only [Layout.fromFrame,Pointers.layout]
    rw [hd,zz,head,words.axisWord,pw,power,show readings m (readings pub 0+77)=P.owners from ow,
      show readings m (readings pub 0+57)=P.widths from wi,show readings m (readings pub 0+91)=P.triples from tr,
      show readings m (readings pub 0+88)=P.singles from si,blocksAt,packetAt,block,
      show readings m (readings pub 0+93)=bankWidth n b h K s from bw,
      show readings m (readings pub 0+94)=selectorWidth n K h from sw,words.core]
  · refine ⟨by have := room.install.primary; omega,?_,?_,by rw [zz]; exact room.square⟩
    · rw [head]; have bound := room.install.bank
      change stat.header+13+2*stat.entries+stat.a < 2^w at bound
      omega
    · rw [pw,head,words.axisWord]; exact (Nat.add_lt_add_left axis.isLt _).trans_le room.powers

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingPublishedStages
section
/-! # Transporting the real boot, dynamic header, and powers images to the padding scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA RoutingISA.CubeHeaderInstall VPVNP.BurstRAM Tally
open TeamContraction.JointHeader TeamContraction.ProcessorSlots

variable {w n d blocks b h K s : ℕ}

/-- The actual boot state and the two native installation results give the published
frame at the verifier. Only primary words, three secondary header cells, and the
one selected divisor must survive the subsequent native stages. -/
theorem Published.of_native_fields {D : ℕ} {L : Pins.Layout} {F : Pins.ProcessorFields L}
    {broadcast : BroadcastFrame} {advice : AdviceLayout} {ref : ReferencePacket w D}
    {pub : Arg → Word w} {bits : List Bool} {registers : Bank w} {afterBoot : Memory w}
    (booted : BootHeaderState F broadcast advice ref pub bits registers afterBoot)
    (P : Pointers) (B : Bootstrap w) (team : ℕ) (axis : Fin (n+1))
    (pins : ref.extension = B.extension d n blocks b h s)
    (literal : ∀ j : Fin 81, ∀ v, P.operand n d b h K s (31+j.val) = some v → (B.old j).val = v)
    (publicTeam : readings pub 1 = team)
    (prior : ℕ → ℕ) (dynamic powers final : Memory w) (powerInput : ℕ → ℕ)
    (returnedHeader : readings dynamic = ((B.stat d n blocks b h s).decoder broadcast.dst).finalImage
      ((B.stat d n blocks b h s).image n (selectorWidth n K h) prior))
    (returnedAxis : readings dynamic ((B.stat d n blocks b h s).header+5) = axis.val)
    (returnedPowers : readings powers = CubePowers.image d P.powers (n+1) powerInput)
    (primaryKept : ∀ k, k=0 ∨ k ∈ fixedFields → final (readings pub 0+k) = afterBoot (readings pub 0+k))
    (headerKept : ∀ j ∈ [5,7,8], final ((B.stat d n blocks b h s).header+j) =
      dynamic ((B.stat d n blocks b h s).header+j))
    (powerKept : final (P.powers+axis.val) = powers (P.powers+axis.val)) :
    Published P B pub final team axis d blocks b h K s := by
  constructor
  · have boot := booted.core (0 : Fin 31)
    have same := primaryKept 0 (Or.inl rfl)
    change final (readings pub 0 + 0) = afterBoot (readings pub 0 + 0) at same
    change afterBoot (readings pub 0+0) = pub 1 at boot
    exact (congrArg Fin.val ((by simpa only [Nat.add_zero] using same.trans boot : final (readings pub 0) = pub 1))).trans publicTeam
  · intro j hj
    have retain := primaryKept (31+j.val) (Or.inr hj)
    exact (by simpa only [Nat.add_assoc,readings] using retain : final ((pub 0).val+31+j.val) = afterBoot ((pub 0).val+31+j.val)).trans
      ((booted.extension j).trans (congrFun pins j))
  · exact literal
  · exact (congrArg Fin.val (headerKept 5 (by simp))).trans returnedAxis
  · refine ⟨broadcast.dst,prior,?_⟩
    intro j hj
    exact (congrArg Fin.val (headerKept j (by simp_all))).trans (congrFun returnedHeader _)
  · exact ⟨powerInput,(congrArg Fin.val powerKept).trans (congrFun returnedPowers _)⟩

/-- A complete unchanged primary frame supplies the fixed fields as a special case. -/
theorem Published.of_native {D : ℕ} {L : Pins.Layout} {F : Pins.ProcessorFields L}
    {broadcast : BroadcastFrame} {advice : AdviceLayout} {ref : ReferencePacket w D}
    {pub : Arg → Word w} {bits : List Bool} {registers : Bank w} {afterBoot : Memory w}
    (booted : BootHeaderState F broadcast advice ref pub bits registers afterBoot)
    (P : Pointers) (B : Bootstrap w) (team : ℕ) (axis : Fin (n+1))
    (pins : ref.extension = B.extension d n blocks b h s)
    (literal : ∀ j : Fin 81, ∀ v, P.operand n d b h K s (31+j.val) = some v → (B.old j).val = v)
    (publicTeam : readings pub 1 = team)
    (prior : ℕ → ℕ) (dynamic powers final : Memory w) (powerInput : ℕ → ℕ)
    (returnedHeader : readings dynamic = ((B.stat d n blocks b h s).decoder broadcast.dst).finalImage
      ((B.stat d n blocks b h s).image n (selectorWidth n K h) prior))
    (returnedAxis : readings dynamic ((B.stat d n blocks b h s).header+5) = axis.val)
    (returnedPowers : readings powers = CubePowers.image d P.powers (n+1) powerInput)
    (primaryKept : ∀ k < 112, final (readings pub 0+k) = afterBoot (readings pub 0+k))
    (headerKept : ∀ j ∈ [5,7,8], final ((B.stat d n blocks b h s).header+j) =
      dynamic ((B.stat d n blocks b h s).header+j))
    (powerKept : final (P.powers+axis.val) = powers (P.powers+axis.val)) :
    Published P B pub final team axis d blocks b h K s :=
  of_native_fields booted P B team axis pins literal publicTeam prior dynamic powers final powerInput
    returnedHeader returnedAxis returnedPowers (fun k hk => primaryKept k (by
      rcases hk with rfl | h
      · decide
      · simp [fixedFields] at h
        omega)) headerKept powerKept

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingArenaRoom
section
/-! # Padding guard allocations in the complete cube routing arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA CubeArena VPVNP.BurstRAM Tally

/-- The five pointers used by the padding verifier in the shared cube arena. -/
def arenaPointers (L : CubeArena.Layout) : Pointers :=
  ⟨L.powerBase,L.ownerBase,L.widthBase,L.pairDirectory,L.singleBank⟩

theorem public_bounds (L : CubeArena.Layout) :
    L.widthBase+L.alphabet^2 ≤ L.stop ∧ L.powerBase+(L.n+1) ≤ L.stop ∧
    L.ownerBase+L.header.d ≤ L.stop ∧ L.pairDirectory+3*L.alphabet^2 ≤ L.stop ∧
    L.vertexBase ≤ L.stop := by
  have e : L.records ≤ L.stop := by
    unfold CubeArena.Layout.stop CubeArena.Layout.cellBank CubeArena.Layout.pairBase TableLayout.reserveEnd
    omega
  unfold CubeArena.Layout.records CubeArena.Layout.hostDirectory CubeArena.Layout.pairDirectory
    CubeArena.Layout.ownerBase CubeArena.Layout.teamTotals CubeArena.Layout.groupWeights
    CubeArena.Layout.powerBase CubeArena.Layout.ordinalBase at *
  have hv : L.vertexBase ≤ L.widthBase := by
    unfold CubeArena.Layout.widthBase CubeArena.Layout.dataMean CubeArena.Layout.cableMean
      CubeArena.Layout.demands CubeArena.Layout.nodes CubeArena.Layout.heads CubeArena.Layout.publicBase
    omega
  omega

/-- One bound on the actual arena's high-water address gives all physical array and
arithmetic extents for the native padding verifier. -/
theorem physicalRoom_of_arena {w : ℕ} (L : CubeArena.Layout) (frame team : ℕ)
    (axis : Fin (L.n+1)) (hd : 0 < L.header.d) (fit : L.stop < 2^w) :
    PhysicalRoom ((arenaPointers L).layout frame team L.header.packetBase axis L.header.d L.header.blocks L.b L.h L.K L.s)
      w L.n L.header.d L.header.blocks L.b L.h L.K L.s := by
  obtain ⟨widths,_,owners,triples,vertices⟩ := public_bounds L
  have hZ : 0 < L.alphabet := pow_pos hd _
  have pos : 0 < L.alphabet^2 := pow_pos hZ _
  have stride := Nat.le_mul_of_pos_left (L.header.blocks*(L.h*L.b)) pos
  have singles : L.singleBank+L.alphabet^2*(L.header.blocks*(L.h*L.b)) ≤ L.stop := vertices
  have packet : L.packetEnd ≤ L.stop :=
    (show L.packetEnd ≤ L.singleBank from by unfold CubeArena.Layout.singleBank; omega).trans
      (L.separated.2.1.trans vertices)
  have widthEnd := widths.trans_lt fit
  constructor
  · change L.header.d^(L.n+1)*L.header.d^(L.n+1) < 2^w
    change L.alphabet*L.alphabet < _
    rw [← pow_two]
    omega
  · omega
  · exact owners.trans fit.le
  · simpa only [arenaPointers,Pointers.layout,Layout.count,← pow_two,CubeArena.Layout.alphabet] using widths.trans fit.le
  · simpa only [arenaPointers,Pointers.layout,Layout.count,← pow_two,CubeArena.Layout.alphabet] using triples.trans fit.le
  · simpa only [arenaPointers,Pointers.layout,← pow_two,CubeArena.Layout.alphabet] using singles.trans fit.le
  · exact packet.trans fit.le

/-- The installed secondary header and a fitted cube arena also bound the selected
power-table address and the outer-loop count. -/
theorem bootstrapRoom_of_arena {w : ℕ} (L : CubeArena.Layout) (B : Bootstrap w) (pub : Arg → Word w)
    (axis : Fin (L.n+1)) (hd : 0 < L.header.d) (fit : L.stop < 2^w)
    (header : L.header = B.stat L.header.d L.n L.header.blocks L.b L.h L.s)
    (installed : L.header.Fits w L.n (selectorWidth L.n L.K L.h) (readings pub 0))
    (profile : B.profile < 2^w) (bc : L.h*L.b < 2^w) :
    B.Room (arenaPointers L) pub L.header.d L.n L.header.blocks L.b L.h L.K L.s := by
  have room := physicalRoom_of_arena L 0 0 axis hd fit
  exact ⟨header ▸ installed,profile,bc,(public_bounds L).2.1.trans fit.le,room.pairs⟩

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingTableReadback
section
/-! # Native greedy, directed interval and packet-directory readout for padding -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open HostAddress Crossing Physical NativeIntervals PairDirectory VPVNP.MotifBase Tally


variable {n blocks b h K s : ℕ}

/-- Words retained from the three actual native producers when the padding verifier
starts. Only the addressed owner and data words are needed. -/
structure TableReadback (P : Pointers) (d n : ℕ) (final : ℕ → ℕ) (teams : TeamNative.Layout)
    (scheduled : ℕ → ℕ) (interval : NativeIntervals.Layout) (widths : ℕ → ℕ)
    (pair : PairDirectory.Layout) (table : ℕ → ℕ) : Prop where
  /-- The greedy owner words. -/
  owner : ∀ g : Fin d, final (P.owners+g.val) = scheduled (teams.owners+g.val)
  /-- The occupied-width array written by the native crossing interval scan. -/
  width : ∀ key < d^(n+1)*d^(n+1), final (P.widths+key) = widths (interval.widths+key)
  /-- The three-word array filled by the native packet directory. -/
  fields : ∀ key < d^(n+1)*d^(n+1), ∀ f < 3, final (P.triples+3*key+f) = table (pair.table+3*key+f)

/-- The full physical header follows from the actual greedy scheduler for the passing
declaration, the directed-width readout, and the actual native three-word directory image. -/
theorem TableReadback.header {P : Pointers} {weights : GroupWeights.Layout} {teams : TeamNative.Layout}
    {orig scheduled final widths table origTable : ℕ → ℕ} {interval : NativeIntervals.Layout}
    {pair : PairDirectory.Layout} (words : TableReadback P weights.groups n final teams scheduled interval widths pair table)
    (result : GroupWeights.ScheduleResult weights teams orig scheduled)
    {decl : LengthDeclaration n weights.groups} (select : Packet n weights.groups blocks → Selector n K h)
    (pass : passesLengths b s select decl) (label : Fin weights.cells → Label (n+1) weights.groups)
    {X : Type*} [Fintype X] (recv : X → Fin weights.cells) (dataWidth : X → ℕ)
    (image : GroupWeights.PhysicalImage weights orig blocks b K h decl label recv dataWidth)
    (tableImage : PairDirectory.Image pair origTable pair.count table)
    (shape : pair.d = weights.groups ∧ pair.axes = n+1 ∧ pair.blocks = blocks)
    (team : Fin (teams.r+1)) (frame packetBase : ℕ) :
    TailHeader decl.1 (greedyOwner teams.r b s label recv dataWidth select) Fin.valEmbedding team
      (P.layout frame team.val packetBase decl.1 weights.groups blocks b h K s)
      final (fun k => widths (interval.widths+k)) blocks b h K s := by
  refine ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,rfl,?_,fun k hk => words.width k hk,?_⟩
  · intro g
    exact (words.owner g).trans (greedyOwner_stored result select pass label recv dataWidth image g)
  · intro u v
    let k := code u*weights.groups^(n+1)+code v
    have key : k < weights.groups^(n+1)*weights.groups^(n+1) := by
      have bound := (finProdFinEquiv (finFunctionFinEquiv u,finFunctionFinEquiv v)).isLt
      change code v + weights.groups^(n+1)*code u < _ at bound
      simpa only [k,Nat.mul_comm,Nat.add_comm] using bound
    have z : pair.Z = weights.groups^(n+1) := by simp [PairDirectory.Layout.Z,shape.1,shape.2.1]
    have lt (x : Label (n+1) weights.groups) : code x < pair.Z := z ▸ (finFunctionFinEquiv x).isLt
    obtain ⟨kind,first,vertex⟩ := tableImage.lookup (code u) (code v) (lt u) (lt v)
    simp only [z,shape.1,shape.2.1,shape.2.2] at kind first vertex
    have zero := words.fields k key 0 (by decide)
    simp only [Nat.add_zero] at zero
    exact ⟨zero.trans kind,
      (words.fields k key 1 (by decide)).trans first,(words.fields k key 2 (by decide)).trans vertex⟩

/-- Every used width from the final native square table satisfies the actual physical
slot cap, including all pairs whose interval is empty. -/
theorem occupied_le {D m d : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    {N : Network D P bits} {cell : N.Site → Cell} {interval : NativeIntervals.Layout}
    {before dir : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin interval.count}
    {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {hz : d^(n+1) = interval.alphabet}
    (rows : PhysicalRows N cell interval before ord row cells label (productCode n d interval.alphabet hz))
    (image : interval.Image before interval.count dir)
    (cap : ∀ p, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) p ≤ blocks*(h*b))
    (key : ℕ) (hk : key < d^(n+1)*d^(n+1)) : dir (interval.widths+key) ≤ blocks*(h*b) := by
  obtain ⟨u,v,rfl⟩ := key_surj hk
  have codeEq : pairCode (productCode n d interval.alphabet hz) (u,v) = code u*d^(n+1)+code v := by
    change (finFunctionFinEquiv u).val*interval.alphabet+(finFunctionFinEquiv v).val = _
    rw [← hz]; rfl
  rw [← codeEq,rows.image_load image (u,v)]
  exact cap _

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterRawPayload
section
/-! # Recovering the common payload from raw received prefixes and native returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {a q blocks K h b s : ℕ}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- The actual lower-owner visits identify all selector words. Their declaration checkers and
native column/minimum instructions then force a unique interpretation of the raw deliveries,
including all rows with two groups on one team. No selector tuple is an input. -/
theorem SharedWriters.decode_raw_scheduled (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    (scans : RawScans group pub mac decl (fun sym => (f.receivedRows g group sym).take
      (rowSelectorBits a q blocks K h decl.1 (Sym2.mk sym.val.1 sym.val.2))) blocks b h K s) (labels : q^(a+1) ≤ 2^w)
    (packets : Cube.Physical.Owned.packetTrials a q blocks*(h*s) < 2^w) (cap : declarationCap a q blocks b h s < 2^w)
    (dyn : HeaderDecode.Layout) {p : Arg → Word w} {mc : TeamOpcode.Macros w 8}
    {reg : Bank w} {m : Memory w} {es u mu fs t' mt}
    (decode : Runs p mc HeaderDecode.program reg m es u mu) (minimum : Runs p mc CubeLengths.minimum u mu fs t' mt)
    (fits : HeaderDecode.Fits dyn w) (atFrame : HeaderDecode.AtFrame dyn (readings p) (readings m))
    (primary : readings p 0+63 < 2^w) (header : dyn.header+12 < 2^w) (totalsRoom : dyn.totals+dyn.a ≤ 2^w)
    (separate : dyn.dense+dyn.entries ≤ dyn.totals ∨ dyn.totals+dyn.a ≤ dyn.dense)
    (sumRoom : dyn.d*dyn.d*dyn.cap < 2^w) (radix : dyn.d = q) (axes : dyn.a = a+1) :
    let l := CubeLengths.layout (readings p) (readings mu)
    CubeLengths.Fits w (readings p) (readings mu) → l.claimed = dyn.dense → l.totals = dyn.totals →
      l.coordinates = dyn.a → l.chosen = decl.1.val → CubeLengths.StoredRows (readings mu) l.claimed decl.2 →
      (∃! x : DeclaredShared blocks b h K s decl, sharedWords decl x = f.receivedRows g group) ∧
        ∀ j : Fin (a+1), readings mu (l.totals+j.val) = ∑ row, decl.2 row j := by
  obtain ⟨select,⟨words,⟨checked⟩⟩,_⟩ := scans.recover
  exact writer.decode_scheduled frame select words checked labels packets cap dyn decode minimum fits atFrame
    primary header totalsRoom separate sumRoom radix axes

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowImage
section
/-! # Row setup words from the actual power-table and public-header returns

The program installs powers first and then writes the secondary header, its
decoded coordinate, the dense row words and the column totals. All these
writes have known addresses in the concrete cube arena.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally CubeHeaderInstall

/-- The shared-memory image of the actual secondary-header write and declaration decoding. -/
def headerImage (stat : Inputs) (n width saved : ℕ) (old : ℕ → ℕ) : ℕ → ℕ :=
  (stat.decoder saved).finalImage (stat.image n width old)

/-- Every address before the header or from the packet bank onward survives
both header phases. -/
theorem headerImage_outside (stat : Inputs) (n width saved : ℕ) (old : ℕ → ℕ)
    (x : ℕ) (outside : x < stat.header ∨ stat.packetBase ≤ x) :
    headerImage stat n width saved old x = old x := by
  let l := stat.decoder saved
  have cnt : l.entries = stat.entries := rfl
  have endBank : stat.packetBase = stat.header+13+2*stat.entries+stat.a := rfl
  have high : stat.header+13 ≤ stat.packetBase := by omega
  have dense : l.dense = stat.header+13+stat.entries := rfl
  have sums : l.totals = stat.header+13+2*stat.entries := rfl
  have ah : l.a = stat.a := rfl
  change l.finalImage _ x = old x
  rw [l.finalOutside _ (by change x ≠ stat.header+5; omega) (by omega) (by omega)]
  simp [Inputs.image,show ¬(stat.header ≤ x ∧ x < stat.header+13) by omega]

/-- Static secondary fields other than the decoded grouping coordinate retain
the exact contents written by the native initializer. -/
theorem headerImage_field (stat : Inputs) (n width saved : ℕ) (old : ℕ → ℕ)
    (k : ℕ) (hk : k < 13) (hk5 : k ≠ 5) :
    headerImage stat n width saved old (stat.header+k) = stat.value n width k := by
  let l := stat.decoder saved
  change l.finalImage _ _ = _
  rw [l.finalOutside _ (by change stat.header+k ≠ stat.header+5; omega)
    (.inl (by change stat.header+k < stat.header+13+stat.entries; omega))
    (.inl (by change stat.header+k < stat.header+13+2*stat.entries; omega))]
  simp [Inputs.image,hk]

/-- Compose the exact native power installation and the header return in their
actual order in the fixed public scheduling program. -/
def powerHeaderImage (a : CubeArena.Layout) (saved : ℕ) (old : ℕ → ℕ) :=
  headerImage a.header a.n (selectorWidth a.n a.K a.h) saved
    (CubePowers.image a.header.d a.powerBase (a.n+1) old)

/-- Every primary frame read, secondary header word and positional divisor of
local row setup is supplied by the two real installed images. The primary
metadata comes from the pinned physical frame before the power program. -/
theorem loaded_of_powerHeader (a : CubeArena.Layout) (pub : Arg → ℕ) (saved : ℕ) (old : ℕ → ℕ)
    (stat : a.header.Loaded pub old) (axes : a.header.a = a.n+1)
    (bc : frameField pub old 61 = a.h*a.b) (p62 : frameField pub old 62 = a.powerBase)
    (before : pub 0+112 ≤ a.header.header) :
    let l := rowLayout a.header a.b a.h a.powerBase
    let m := powerHeaderImage a saved old
    l.Loaded a.n pub m ∧ m a.header.header = a.header.header+13 ∧
      m (a.header.header+1) = a.header.header+13+a.header.entries := by
  intro l m
  let pw := CubePowers.image a.header.d a.powerBase (a.n+1) old
  have sep := arenaExtents a
  have ep : a.header.packetBase ≤ a.powerBase := by
    have := sep.1
    have := sep.2.1
    change a.packetEnd+8+a.h ≤ a.powerBase at this
    omega
  have hp : a.header.header+13 ≤ a.header.packetBase := by unfold Inputs.packetBase; omega
  have primary (k : ℕ) (hk : k < 112) : frameField pub m k = frameField pub old k := by
    change headerImage a.header a.n (selectorWidth a.n a.K a.h) saved pw (pub 0+k) = old (pub 0+k)
    rw [headerImage_outside _ _ _ _ _ _ (.inl (by omega))]
    simp only [pw,CubePowers.image,ite_eq_right (show ¬(a.powerBase ≤ pub 0+k ∧ pub 0+k-a.powerBase < a.n+1) by omega)]
  have field (k : ℕ) (hk : k < 13) (hk5 : k ≠ 5) :
      m (a.header.header+k) = a.header.value a.n (selectorWidth a.n a.K a.h) k :=
    headerImage_field _ _ _ _ _ _ hk hk5
  have power (j : ℕ) (hj : j ≤ a.n) : m (a.powerBase+j) = a.header.d^j := by
    change headerImage a.header a.n (selectorWidth a.n a.K a.h) saved pw (a.powerBase+j) = _
    rw [headerImage_outside _ _ _ _ _ _ (.inr (by omega))]
    simp [pw,CubePowers.image,hj]
  exact ⟨⟨(primary 59 (by decide)).trans stat.d,(primary 60 (by decide)).trans (stat.a.trans axes),
    (primary 61 (by decide)).trans bc,(primary 62 (by decide)).trans p62,
    (primary 63 (by decide)).trans stat.header,field 7 (by decide) (by decide),
    field 8 (by decide) (by decide),power⟩,field 0 (by decide) (by decide),field 1 (by decide) (by decide)⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowPublicBoot
section
/-! # Real public power-table and declaration execution supplying the row checkers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader

/-- The three consecutive native components of the public scheduling assembly
responsible for powers, static secondary fields, and the compact declaration. -/
def publicBoot (n selectorBits : ℕ) : Code := .seq CubePowers.install (prepare n selectorBits)

/-- The real power and declaration programs, starting from the addressed
primary metadata and the common broadcast. Their return directly satisfies
the physical row setup ABI and supplies the true advertised row words. -/
theorem publicBoot_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (a : CubeArena.Layout) (saved : ℕ)
    (geometry : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (decl : Broadcast a.n a.header.d a.header.cap) :
    let raw := padded (TeamContraction.JointHeader.spelling (geometry++DeclarationBits.spelling decl) claims) pad
    let stat := a.header
    let dyn := stat.decoder saved
    let layout := rowLayout stat a.b a.h a.powerBase
    let width := selectorWidth a.n a.K a.h
    stat.Loaded (readings pub) (readings m) → stat.a = a.n+1 → stat.profile = geometry.length →
      frameField (readings pub) (readings m) 61 = a.h*a.b → frameField (readings pub) (readings m) 62 = a.powerBase →
      frameField (readings pub) (readings m) 25 = saved → FlatAt m saved raw →
      (pub 0).val+112 ≤ stat.header → saved+raw.length ≤ stat.header → 0 < stat.d →
      a.stop < 2^w → stat.d^(a.n+1) < 2^w → stat.Fits w a.n width (pub 0).val →
      HeaderDecode.Fits dyn w → stat.d*stat.d*stat.cap < 2^w →
      TestRun pub mac (publicBoot a.n width) r m
        ((16+5*(a.n+1))+(stat.cost a.n width+(HeaderDecode.cost dyn + HeaderTotals.cost (a.n+1) (stat.d*stat.d))))
        (readCode (a.n+1) decl.1 < a.n+1 ∧ ∀ pair j, readCode (stat.cap+1) (decl.2 pair j) < stat.cap+1)
        (fun z => z.mem = powerHeaderImage a saved (readings m) ∧
          layout.Loaded a.n (readings pub) z.mem ∧ z.mem stat.header = stat.header+13 ∧
          z.mem (stat.header+1) = stat.header+13+stat.entries ∧ z.mem (stat.header+5) = readCode (a.n+1) decl.1 ∧
          CubeLengths.StoredRows z.mem dyn.dense (fun pair j => readCode _ (decl.2 pair j)) ∧
          ∀ j : Fin (a.n+1), z.mem (dyn.totals+j.val) = ∑ pair, readCode _ (decl.2 pair j)) := by
  intro raw stat dyn layout width loaded axes profile bc powerPtr savedPtr copy before endCopy alphabet endRoom labels fit room sumRoom
  let pw := CubePowers.image stat.d a.powerBase (a.n+1) (readings m)
  have ex := arenaExtents a
  have away : stat.header+13 ≤ a.powerBase := by
    have ep : a.packetEnd+8+a.h ≤ a.powerBase := ex.2.1
    have sb : stat.header+13 ≤ stat.packetBase := by dsimp [stat,Inputs.packetBase]; omega
    have := ex.1
    change stat.packetBase ≤ a.packetEnd at this
    omega
  have powerRoom := ex.2.2.trans_lt endRoom
  have pri (k : ℕ) (hk : k < 112) : frameField (readings pub) pw k = frameField (readings pub) (readings m) k := by
    change pw ((pub 0).val+k) = _
    simp [pw,CubePowers.image,frameField,readings,show ¬a.powerBase ≤ (pub 0).val+k by omega]
  have state : stat.Loaded (readings pub) pw :=
    ⟨(pri 63 (by decide)).trans loaded.header,(pri 59 (by decide)).trans loaded.d,
     (pri 60 (by decide)).trans loaded.a,(pri 109 (by decide)).trans loaded.blocks,
     (pri 110 (by decide)).trans loaded.profile,(pri 111 (by decide)).trans loaded.cap⟩
  have powers := CubePowers.install_run pub mac r m stat.d (a.n+1) a.powerBase loaded.d
    (loaded.a.trans axes) powerPtr alphabet (by change (pub 0).val+62 < 2^w; have := fit.primary; omega) powerRoom labels
  apply ((powers.asTest (by decide)).seq (fun t mt eq => ?_)).mono le_rfl (by simp only [true_and]; exact Iff.rfl) (fun _ h => h)
  change readings mt = pw at eq
  have statLoaded : stat.Loaded (readings pub) (readings mt) := eq ▸ state
  have start : frameField (readings pub) (readings mt) 25 = saved := eq ▸ ((pri 25 (by decide)).trans savedPtr)
  have ini := install_run pub mac t mt stat statLoaded fit
  apply ((ini.asTest (install_deterministic ..)).seq (fun u mu image => ?_)).mono le_rfl (by simp only [true_and]; exact Iff.rfl) (fun _ h => h)
  change readings mu = stat.image a.n width (readings mt) at image
  have frame : HeaderDecode.AtFrame dyn (readings pub) (readings mu) :=
    image ▸ stat.decoder_at a.n width saved (readings pub) (readings mt) statLoaded start before
  have actual : FlatAt mu saved raw := by
    intro j
    apply Fin.ext
    change readings mu (saved+j.val) = _
    rw [image,eq]
    have early : saved+j.val < stat.header := by have := j.isLt; omega
    simp only [Inputs.image,ite_eq_right (show ¬(stat.header ≤ saved+j.val ∧ saved+j.val < stat.header+13) by omega)]
    rw [show pw (saved+j.val) = readings m (saved+j.val) from by
      simp [pw,CubePowers.image,show ¬a.powerBase ≤ saved+j.val by omega]]
    exact congrArg Fin.val (copy j)
  have dynEq : DeclarationBits.layout a.n stat.d stat.cap stat.header (saved+1+geometry.length)
      dyn.dense dyn.totals = dyn := by
    simp [DeclarationBits.layout,dyn,Inputs.decoder,axes,profile]
  have hw : 0 < w := by by_contra! hz; have h := room.small; simp [Nat.eq_zero_of_le_zero hz] at h
  have hHead : stat.header+12 < 2^w := by
    have hb := fit.bank
    change stat.header+13+2*stat.entries+stat.a < _ at hb
    omega
  have roomTotals : dyn.totals+(a.n+1) ≤ 2^w := by rw [← axes]; exact fit.bank.le
  have disjoint : dyn.dense+dyn.entries ≤ dyn.totals := by
    change stat.header+13+stat.entries+stat.entries ≤ stat.header+13+2*stat.entries
    omega
  have dhead : dyn.header+5 < dyn.totals := by
    change stat.header+5 < stat.header+13+2*stat.entries
    omega
  have good := DeclarationBits.program_from_copy decl geometry claims pad stat.header saved dyn.dense dyn.totals
    pub mac u mu actual hw (dynEq ▸ room) (dynEq ▸ frame) (by have := fit.primary; omega)
    hHead roomTotals (.inl (dynEq ▸ disjoint)) (.inl dhead) sumRoom
  rw [dynEq] at good
  apply good.mono le_rfl Iff.rfl
  rintro z ⟨out,coord,rows,sums⟩
  have exMem : z.mem = powerHeaderImage a saved (readings m) := by
    rw [out,image,eq]
    rfl
  obtain ⟨operands,h0,h1⟩ := loaded_of_powerHeader a (readings pub) saved (readings m) loaded axes bc powerPtr before
  exact ⟨exMem,exMem ▸ operands,exMem ▸ h0,exMem ▸ h1,coord,rows,sums⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedArenaSetup
section
/-! # Constructing the owned traversal input from actual native arena words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources BorderVNP.Cube.TeamRows
open BorderVNP.Cube.Scatter CubeHeaderInstall

/-- All physically read metadata at a particular team, after scheduling and
delivery. The mutable row scratch has no prescribed contents. -/
structure Layout.ScannerWords (a : Layout) (frame team axis : ℕ)
    (owner : Fin a.header.d → ℕ) (pub : Arg → ℕ) (m : ℕ → ℕ)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) : Prop where
  frameBase : pub 0 = frame
  setup : (LocalRow.rowLayout a.header a.b a.h a.powerBase).Loaded a.n pub m
  actual : m a.header.header = a.header.header+13
  claimed : m (a.header.header+1) = a.header.header+13+a.header.entries
  table : CubeLengths.StoredRows m (a.header.header+13+a.header.entries) rows
  teamID : m frame = team
  labelCount : m (frame+56) = a.alphabet
  ownersBase : m (frame+77) = a.ownerBase
  triples : m (frame+78) = a.vertexBase
  views : m (frame+85) = a.pairBase
  spacing : m (frame+86) = a.pairStride
  singleBase : m (frame+88) = a.singleBank
  chosen : m (a.header.header+5) = axis
  selectorCount : m (a.header.header+6) = a.rowSelectorBits
  owners : ∀ g : Fin a.header.d, m (a.ownerBase+g.val) = owner g

/-- The two oriented receiving intervals needed by a fixed team. Their bits
are the received selector and crossing parts of the honest physical row. -/
def Layout.HasViews (a : Layout) {w : ℕ} (frame team : ℕ)
    (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s) (owner : Fin a.header.d → ℕ) (m : Memory w) : Prop :=
  let l := a.scanner frame team A.axis.val a.rowSelectorBits
  ∀ p : Symbols a.header.d, ∀ high : Bool, owner (oriented p high).1 = team →
    let q := key (oriented p high)
    let sel := commonSelectors A.select A.axis p
    let banks := Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))
    Resident banks m (l.view q) sel ∧
      Resident banks m (l.view q+sel.length) (commonCrossings a.b A.axis p A.select A.supply (fun q => A.value q.1.val q.2))

/-- Genuine machine word readbacks and delivered views furnish the whole native
owned traversal input at once. Its resource, scratch, directory-capacity, local
row and protected-address requirements follow from the one concrete arena. -/
theorem Layout.physicalSetup_of_words (a : Layout) {w : ℕ} (frame team : ℕ)
    (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s) (owner : Fin a.header.d → ℕ)
    (pub : Arg → Word w) (m : Memory w)
    (packet : A.packetBase = a.header.packetBase) (single : A.singleBase = a.singleBank)
    (axis : A.axis = Physical.chosen a.b a.s A.select)
    (axes : a.header.a = a.n+1) (alphabet : 0 < a.header.d)
    (payload : 0 < a.header.blocks*(a.h*a.b)) (positive : 0 < bankWidth a.n a.b a.h a.K a.s)
    (primary : frame+112 ≤ a.header.header) (stopFit : a.stop < 2^w)
    (fixedFit : LocalRow.templateLimit a.n a.b a.h a.K a.s < 2^w)
    (capFit : declarationCap a.n a.header.d a.header.blocks a.b a.h a.s < 2^w)
    (words : a.ScannerWords frame team A.axis.val owner (readings pub) (readings m) (subtotals itemRow (crossCount a.b a.s A.select) A.axis))
    (streams : a.HasViews frame team A owner m) :
    let l := a.scanner frame team A.axis.val a.rowSelectorBits
    PhysicalSetup (l := l) A owner a.powerBase a.vertexBase a.publicBase
      (a.header.header+13) (a.header.header+13+a.header.entries)
      (subtotals itemRow (crossCount a.b a.s A.select) A.axis) pub m := by
  intro l
  let row := TeamRowSources.rowLayout A l a.powerBase
  have eqLayout : row = LocalRow.rowLayout a.header a.b a.h a.powerBase :=
    a.rowLayout_eq frame team A.axis.val a.rowSelectorBits A packet
  have hblocks : 0 < a.header.blocks := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at payload
  have sp := LocalRow.space_of_arena a w frame axes alphabet hblocks (by omega) stopFit fixedFit positive
  have hdr : LocalRow.head row a.n a.b a.h a.K a.s = a.packetEnd := by
    rw [eqLayout,LocalRow.head_eq]
    rfl
  have sc := sp.1
  have finiteCube : max (Fintype.card (Selector a.n a.K a.h)) (2^(a.n+1)) < 2^w := by
    have edges : Fintype.card (Edge (a.n+1)) < 2^w := sc.edges
    simp [Edge,Vertex] at edges
    have lv : 2^(a.n+1) ≤ 2^(a.n+1)*(a.n+1) := Nat.le_mul_of_pos_right _ (by omega)
    exact max_lt sc.count (lv.trans_lt edges)
  have seed : Seed A l a.powerBase pub m :=
    ⟨words.frameBase,rfl,rfl,a.rowSelectorBits_eq,(by change row.Loaded a.n _ _; rw [eqLayout]; exact words.setup),words.labelCount,single ▸ words.singleBase⟩
  have ff : l.Fields (readings m) := by
    have fr := words.frameBase
    have sd := words.setup.d
    have sh := words.setup.header
    change readings m (readings pub 0+59) = a.header.d at sd
    change readings m (readings pub 0+63) = a.header.header at sh
    rw [fr] at sd sh
    exact ⟨words.teamID,sd,sh,words.ownersBase,words.views,words.spacing,words.chosen,words.selectorCount⟩
  have auth : passesLengths a.b a.s A.select (A.axis,subtotals itemRow (crossCount a.b a.s A.select) A.axis) := by
    apply (passesLengths_iff ..).mpr
    rw [axis]
  refine ⟨seed,a.scanner_allocation frame team A.axis.val a.rowSelectorBits w A packet single primary axes
    alphabet payload positive stopFit finiteCube,a.scanner_fits w frame team A.axis.val primary stopFit sc.frameFit.square,
    ff,words.triples,words.owners,a.scanner_capacity frame team A.axis.val a.rowSelectorBits (wordOwner owner),
    a.checkImage frame team A.axis.val a.rowSelectorBits A m _ axes words.actual words.claimed words.table,
    auth,?_,sp.2.1.le,sp.2.2,capFit,?_,?_,fun p high own => (streams p high own).1,
    fun p high own => (streams p high own).2⟩
  · change LocalRow.Space row w a.n a.b a.h a.K a.s (readings pub 0) _ _
    rw [words.frameBase,eqLayout]
    exact sc
  · change LocalRow.head row a.n a.b a.h a.K a.s+8+a.h ≤ A.singleBase
    rw [hdr,single]
    rfl
  · intro x hx
    change LocalRow.Protected a.n a.h (a.header.header+13) (LocalRow.head row a.n a.b a.h a.K a.s) x
    rw [hdr]
    exact a.scanner_checker_protected frame team A.axis.val a.rowSelectorBits primary axes alphabet hx

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterSharedArenaLayout
section
/-! # The actual shared interval emitter's ABI and word capacity -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall CubeLengths

/-- Shared interval writer layout, directly from the native cube allocation,
the selected coordinate, and the number of preceding data records. -/
def Layout.sharedRows (a : Layout) (frame axis dataCount : ℕ) : SharedRows.Layout :=
  ⟨frame,a.header.d,a.n+1,axis,a.header.header,a.header.header+13+a.header.entries,
    a.rowSelectorBits,a.ownerBase,a.pairBase,a.pairStride,a.records,dataCount⟩

/-- The group scanner addresses exactly the directed views that this writer emits. -/
theorem Layout.shared_scanner (a : Layout) (frame team axis dataCount : ℕ) :
    TeamRowPrepare.Layout.ofShared (a.sharedRows frame axis dataCount) team =
      a.scanner frame team axis a.rowSelectorBits := rfl

/-- The record array extends over both the data prefix and the triangular symbol-pair suffix. -/
private theorem records_end (a : Layout) : a.records+7*a.maxRows ≤ a.pairBase := by
  unfold Layout.pairBase TableLayout.reserveEnd; omega

/-- A bounded physically decoded declaration and the allocated high-water word
supply all size, disjointness and word-arithmetic obligations of the seven-column writer. -/
theorem Layout.shared_fits (a : Layout) (w frame dataCount : ℕ) (axis : Fin (a.n+1))
    (mem : ℕ → ℕ) (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ)
    (table : StoredRows mem (a.header.header+13+a.header.entries) rows)
    (cap : ∀ p j, rows p j ≤ a.header.cap)
    (low : frame+112 ≤ a.header.header) (axes : a.header.a = a.n+1)
    (space : dataCount+a.header.d.choose 2 ≤ a.maxRows) (fit : a.stop < 2^w) :
    (a.sharedRows frame axis.val dataCount).Fits w mem := by
  let l := a.sharedRows frame axis.val dataCount
  have dec : a.header.header+13+a.header.entries+a.header.d^2*(a.n+1) ≤ a.header.packetBase := by
    simp only [Inputs.packetBase,Inputs.entries,axes,pow_two]; omega
  have pkt : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right _ _
  obtain ⟨scratch,single,_,vp,pair,stop⟩ := a.separated
  have vpub : a.vertexBase ≤ a.publicBase := Nat.le_add_right _ _
  obtain ⟨power,own,_⟩ := a.source_order
  have dir : a.ownerBase+a.header.d ≤ a.records := by
    unfold Layout.records Layout.hostDirectory Layout.pairDirectory; omega
  have rend := records_end a
  have plen := a.orderedViews_before_tables
  have positive : 0 < a.pairStride := by unfold Layout.pairStride; omega
  have square : a.header.d^2 < 2^w :=
    (Nat.le_mul_of_pos_left (a.header.d^2) positive).trans_lt ((Nat.le_add_left _ _).trans_lt (plen.trans_lt fit))
  have groupFit : a.header.d < 2^w := by
    rcases Nat.eq_zero_or_pos a.header.d with zero|pos
    · rw [zero]; positivity
    · rw [pow_two] at square
      exact (Nat.le_mul_of_pos_right _ pos).trans_lt square
  have ps : a.pairBase ≤ a.stop := (Nat.le_add_right _ _).trans plen
  have count := Nat.mul_le_mul_left 7 space
  have idx (t : ℕ) (ht : t < a.header.d) (s : ℕ) (hs : s < t) :
      (s*a.header.d+t)*(a.n+1)+axis.val < a.header.d^2*(a.n+1) := by
    let x : Fin a.header.d := ⟨s,hs.trans ht⟩
    let y : Fin a.header.d := ⟨t,ht⟩
    simpa only [entryOrder_val,x,y,pow_two] using (entryOrder a.header.d (a.n+1) ((x,y),axis)).isLt
  refine ⟨⟨?_,?_⟩,groupFit,axis.isLt,square,?_,?_,?_,plen.trans fit.le,?_,?_,?_⟩
  · change frame+86 < 2^w; omega
  · change a.header.header+6 < 2^w; omega
  · change a.header.header+13+a.header.entries+a.header.d^2*(a.n+1) ≤ _; omega
  · change a.ownerBase+a.header.d ≤ _; omega
  · intro t ht s hs
    let x : Fin a.header.d := ⟨s,hs.trans ht⟩
    let y : Fin a.header.d := ⟨t,ht⟩
    have row := table x y axis
    rw [entryOrder_val,ite_eq_left (show x ≤ y from hs.le),← Nat.add_assoc] at row
    change a.rowSelectorBits+mem (a.header.header+13+a.header.entries+(s*a.header.d+t)*(a.n+1)+axis.val) ≤ a.pairStride
    rw [row]
    have declared := cap (Sym2.mk x y) axis
    unfold Layout.pairStride Layout.rowSelectorBits
    omega
  · change dataCount+a.header.d.choose 2 < 2^w; omega
  · change a.records+7*(dataCount+a.header.d.choose 2) ≤ 2^w; omega
  · intro t ht s hs j hj
    have key := idx t ht s hs
    have src : j ∈ [a.ownerBase+s,a.ownerBase+t,
        a.header.header+13+a.header.entries+(s*a.header.d+t)*(a.n+1)+axis.val,frame+13] := hj
    apply Or.inl
    change j < a.records+7*dataCount
    simp only [List.mem_cons,List.not_mem_nil,or_false] at src
    change t < a.header.d at ht
    rcases src with rfl|rfl|rfl|rfl <;> omega

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterSharedArenaFields
section
/-! # Inputs of the native shared writer in the actual data writer's output RAM -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.TeamContraction
open Transmission DiagonalResidueRAM


/-- The scheduled team and declaration metadata survive all preceding directory
writes. The data writer publishes its real row count at frame 13 and retains the
physical record pointer at frame 12. These are precisely the shared emitter's fields. -/
theorem Layout.shared_fields (a : Layout) {w : ℕ} (pub : Arg → Word w)
    (team axis : ℕ) (owner : Fin a.header.d → ℕ) (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ)
    (m₀ m₁ m₂ : Memory w) (cells : CellBanks.Layout) (pairs : PairDirectory.Layout)
    (seed : a.ScannerWords (pub 0).val team axis owner (readings pub) (readings m₀) rows)
    (cellWords : readings m₁ = cells.written (readings m₀) cells.cells)
    (pairWords : PairDirectory.Image pairs (readings m₁) pairs.count (readings m₂))
    (frameLow : (pub 0).val+112 ≤ a.header.header)
    (cellDir : cells.dest = a.hostDirectory) (pairDir : pairs.table = a.pairDirectory) :
    let data := DataWriter.layout (readings pub) (readings m₂)
    data.output = a.records → data.count < 2^w →
      (a.sharedRows (pub 0).val axis data.count).Fields (readings (DataWriter.publish data pub m₂)) := by
  intro data output count
  let frame := (pub 0).val
  let m := DataWriter.publish data pub m₂
  have header : a.header.header+13 ≤ a.header.packetBase := by unfold CubeHeaderInstall.Inputs.packetBase; omega
  have packetHigh : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right _ _
  have vert : a.vertexBase ≤ a.publicBase := Nat.le_add_right _ _
  obtain ⟨scratch,single,_,_,_,_⟩ := a.separated
  obtain ⟨power,owners,_⟩ := a.source_order
  have ownerDir : a.ownerBase+a.header.d = a.pairDirectory := rfl
  have high : a.header.header+13 ≤ a.pairDirectory := by omega
  have recs : a.pairDirectory ≤ a.records := by unfold Layout.records Layout.hostDirectory; omega
  have lower (j : ℕ) (hj : j < a.pairDirectory) (other : j ≠ frame+13) : readings m j = readings m₀ j :=
    public_image_word a (readings m₀) pub cells pairs data m₁ m₂ cellWords pairWords cellDir pairDir output j hj other
  have primary (i : ℕ) (hi : i < 112) (ne : i ≠ 13) : readings m (frame+i) = readings m₀ (frame+i) := by
    apply lower _ _ (by omega)
    change frame+112 ≤ _ at frameLow; omega
  have secondary (i : ℕ) (hi : i < 13) : readings m (a.header.header+i) = readings m₀ (a.header.header+i) := by
    change frame+112 ≤ _ at frameLow
    exact lower _ (by omega) (by omega)
  have base : readings m (frame+12) = a.records := by
    have eq : m (frame+12) = m₂ (frame+12) := by
      unfold m DataWriter.publish
      rw [Function.update_of_ne (show frame+12 ≠ frame+13 by omega)]
      apply Packing.Directory.ISA.putWords_outside
      apply Or.inl
      rw [output]; change frame+112 ≤ _ at frameLow; omega
    exact (congrArg Fin.val eq).trans output
  have num : readings m (frame+13) = data.count := by
    change (m (frame+13)).val = _
    dsimp only [m,DataWriter.publish,frame]
    rw [Function.update_self]; exact word_val _ _ count
  refine ⟨⟨base,num⟩,⟨?_,?_⟩,?_,?_,⟨?_,?_⟩,⟨?_,?_,?_⟩⟩
  · exact (primary 59 (by decide) (by decide)).trans seed.setup.d
  · exact (primary 60 (by decide) (by decide)).trans seed.setup.axes
  · exact (primary 63 (by decide) (by decide)).trans seed.setup.header
  · exact (primary 77 (by decide) (by decide)).trans seed.ownersBase
  · exact (primary 85 (by decide) (by decide)).trans seed.views
  · exact (primary 86 (by decide) (by decide)).trans seed.spacing
  · exact (secondary 1 (by decide)).trans seed.claimed
  · exact (secondary 5 (by decide)).trans seed.chosen
  · exact (secondary 6 (by decide)).trans seed.selectorCount

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0015
section


-- SOURCE OAI.Computability.BorderVNP.CubeRouteScheduledWriters
section
/-! # The two descriptor writers reached by the actual signed schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open BorderVNP.Cube RoutingISA.Transmission VPVNP.BurstRAM

/-- The native schedule preceding the two transmission writers, through the installation of the pair directory. -/
def beforeWriters (n bits : ℕ) : List Code := [LabelIndex.directoryProgram, NativeIntervals.prepare, CubePowers.install,
  CubeHeaderInstall.install n bits, HeaderDecode.program, CubeLengths.minimum, GroupWeights.checkedSchedule,
  CellBanks.install, PairDirectory.directory]

variable {w n bits : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}

/-- A decomposition of the actual signed schedule at the two writer entry states. -/
structure WriterHistory (n bits : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w)
    (es : List (TeamRAM.Event w)) (t : Bank w) (mt : Memory w) where
  /-- Registers on entering the data-demand writer. -/
  dataRegs : Bank w
  /-- RAM after installation of the receiving-cell and label-pair directories. -/
  dataInput : Memory w
  /-- Registers after publishing the data prefix. -/
  sharedRegs : Bank w
  /-- RAM containing the seven-word data records before appending shared rows. -/
  sharedInput : Memory w
  /-- Events through the final pair-directory installation. -/
  prefixTrace : List (TeamRAM.Event w)
  /-- Events that lower and publish the data-demand prefix. -/
  dataTrace : List (TeamRAM.Event w)
  /-- Events that append the strict-pair records and publish the total count. -/
  sharedTrace : List (TeamRAM.Event w)
  prefixRun : Runs pub mac (.block (beforeWriters n bits)) r m prefixTrace dataRegs dataInput
  dataRun : Runs pub mac DataWriter.program dataRegs dataInput dataTrace sharedRegs sharedInput
  sharedRun : Runs pub mac SharedRows.program sharedRegs sharedInput sharedTrace t mt
  chronological : es = prefixTrace ++ (dataTrace ++ sharedTrace)

/-- Any real return of the entire scheduling program decomposes at these actual boundaries. -/
theorem scheduleGroups_writerHistory (run : Runs pub mac (scheduleGroups n bits) r m es t mt) :
    Nonempty (WriterHistory n bits pub mac r m es t mt) := by
  change Runs pub mac (.block ((beforeWriters n bits) ++ [DataWriter.program,SharedRows.program])) r m es t mt at run
  obtain ⟨u,mu,fs,gs,et,prefixRun,tail⟩ := Runs.seq_iff.mp
    ((Runs.block_append_iff (List.cons_ne_nil _ _ : beforeWriters n bits ≠ []) (by decide : [DataWriter.program,SharedRows.program] ≠ [])).mp run)
  obtain ⟨v,mv,ds,ss,ts,dataRun,sharedRun⟩ := Runs.seq_iff.mp tail
  exact ⟨⟨u,mu,v,mv,fs,ds,ss,prefixRun,dataRun,sharedRun,ts ▸ et⟩⟩

/-- Conversely these native returns give the return of the entire public schedule with its exact trace. -/
theorem WriterHistory.runs (H : WriterHistory n bits pub mac r m es t mt) : Runs pub mac (scheduleGroups n bits) r m es t mt := by
  rw [H.chronological]
  apply (Runs.block_append_iff (List.cons_ne_nil _ _ : beforeWriters n bits ≠ []) (by decide : [DataWriter.program,SharedRows.program] ≠ [])).mpr
  exact H.prefixRun.seq (H.dataRun.seq H.sharedRun)

/-- The native data compiler's address and width constraints on its genuine input image. -/
structure DataReady (pub : Arg → Word w) (m : Memory w) : Prop where
  frame : (pub 0).val+72 < 2^w
  teams : 0 < (DataWriter.layout (readings pub) (readings m)).pins.teams
  stride : (DataWriter.layout (readings pub) (readings m)).pins.stride < 2^w
  output : let d := DataWriter.layout (readings pub) (readings m)
           d.output+d.count*7 < 2^w
  separate : DataWriter.Separate (DataWriter.layout (readings pub) (readings m)) (readings m)
  rows : let d := DataWriter.layout (readings pub) (readings m)
         ∀ i < d.count, DataWriter.RowFits w d (readings m) i

/-- The actual compiler return is the complete seven-word record prefix, plus its published row count. -/
theorem WriterHistory.dataImage (H : WriterHistory n bits pub mac r m es t mt) (ok : DataReady pub H.dataInput) :
    H.sharedInput = DataWriter.publish (DataWriter.layout (readings pub) (readings H.dataInput)) pub H.dataInput := by
  obtain ⟨_,_,run,_⟩ := DataWriter.program_runs pub mac H.dataRegs H.dataInput ok.frame ok.teams ok.stride ok.output ok.separate ok.rows
  exact (H.dataRun.unique_of_deterministic (by decide) run).2.2

/-- The real completed schedule contains the shared suffix written directly after the populated data prefix. -/
theorem WriterHistory.emitted (H : WriterHistory n bits pub mac r m es t mt) (ok : DataReady pub H.dataInput)
    (g : SharedRows.Layout) (base : (pub 0).val = g.frame)
    (fit : g.Fits w (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings H.dataInput)) pub H.dataInput)))
    (fields : g.Fields (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings H.dataInput)) pub H.dataInput))) :
    g.Emitted (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings H.dataInput)) pub H.dataInput)) (readings mt) := by
  have eqn := H.dataImage ok
  rw [← eqn] at fit fields ⊢
  exact (((SharedRows.run_program pub mac g H.sharedRegs H.sharedInput fit base fields).asTest (by decide)).sound H.sharedRun).2

/-- The matching forward construction. The inputs are measured at the real return of the prefix;
both descriptor writers then run with no additional choices. -/
theorem scheduleGroups_complete_writers {u : Bank w} {mu : Memory w} {ps : List (TeamRAM.Event w)}
    (prefixRun : Runs pub mac (.block (beforeWriters n bits)) r m ps u mu) (ok : DataReady pub mu)
    (g : SharedRows.Layout) (base : (pub 0).val = g.frame)
    (fit : g.Fits w (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings mu)) pub mu)))
    (fields : g.Fields (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings mu)) pub mu))) :
    ∃ es t mt, Runs pub mac (scheduleGroups n bits) r m es t mt ∧
      g.Emitted (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings mu)) pub mu)) (readings mt) := by
  obtain ⟨ds,v,rd,_⟩ := DataWriter.program_runs pub mac u mu ok.frame ok.teams ok.stride ok.output ok.separate ok.rows
  obtain ⟨ss,t,mt,rs,_,image⟩ := SharedRows.run_program pub mac g v _ fit base fields
  exact ⟨_,t,mt,(WriterHistory.mk u mu v _ ps ds ss prefixRun rd rs rfl).runs,image⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteNativePlacement
section
/-! # Native descriptor placement in the physical pair-before-cell allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM RoutingISA.Transmission BorderVNP.Cube BorderVNP.TeamContraction
open Packing.Directory BorderVNP.Cube.Physical

variable {w R n bits q a blocks K h : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}

/-- All seven descriptor words fit. The team number and width are original machine words;
the new source and destination addresses have already been checked by the data writer. -/
theorem DataReady.record_fitted {m : Memory w} (ok : DataReady pub m) (i : ℕ)
    (hi : i < (DataWriter.layout (readings pub) (readings m)).count) (raw : Row)
    (atRow : DataWriter.demandAt (readings m) ((DataWriter.layout (readings pub) (readings m)).input+i*7) = raw) :
    ∀ x ∈ DataWriter.record (DataWriter.layout (readings pub) (readings m)) (readings m) raw, x < 2^w := by
  let d := DataWriter.layout (readings pub) (readings m)
  have fit := ok.rows i hi
  have dest := fit.destination
  have src := fit.source
  have lt (z : ℕ) : readings m z < 2^w := (m z).isLt
  have one : 1 < 2^w := by have := ok.frame; omega
  subst raw
  intro x hx
  simp only [DataWriter.record,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one
  · exact lt _
  · exact lt _
  · exact lt _
  · exact src
  · omega
  · exact dest

/-- The decoded populated demand prefix and true receiving bank of each record at the actual data-writer entry. -/
structure DemandInput (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → Fin (R+1)) (pub : Arg → Word w) (m : Memory w) : Prop where
  ready : DataReady pub m
  records : (DataWriter.layout (readings pub) (readings m)).output = ar.records
  count : (D.directory pp lp).length = (DataWriter.layout (readings pub) (readings m)).count
  raw : ∀ i : Fin (D.directory pp lp).length, DataWriter.demandAt (readings m)
    ((DataWriter.layout (readings pub) (readings m)).input+i.val*7) = (D.directory pp lp)[i.val]
  cells : ∀ i : Fin (D.directory pp lp).length, let emit := DataWriter.layout (readings pub) (readings m)
    let c := (D.directory pp lp)[i.val].cell
    readings m (emit.owners+c*2) = (owner c).val ∧ readings m (emit.owners+c*2+1) = ar.cellBank+c*ar.cellStride

variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {owner : ℕ → Fin (R+1)} {g : SharedRows.Layout} {decl : LengthDeclaration a q}
variable {group : Fin q → Fin (R+1)} {frame : ℕ}
local notation "items" => D.directory pp lp
local notation "count" => g.dataCount+g.groups.choose 2
local notation "table" => ar.table frame (g.dataCount+g.groups.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner blocks K h decl group

/-- The actual seven-word writers determine both the common scheduler records and
the full cell placement read later by the evaluator's routing pass. -/
theorem WriterHistory.placed (H : WriterHistory n bits pub mac r m es t mt)
    (demand : DemandInput ar D pp lp owner pub H.dataInput)
    (base : (pub 0).val = frame) (gFrame : g.frame = frame) (gRecords : g.records = ar.records)
    (gCount : g.dataCount = (items).length) (gBanks : g.banks = ar.pairBase)
    (gStride : g.stride = ar.pairStride) (gGroups : g.groups = ar.header.d)
    (enough : 2 < ar.teams) (frameLow : frame+31 ≤ ar.records) (countFit : count ≤ ar.maxRows) (arenaFit : ar.stop < 2^w)
    (fields : g.Fields (readings H.sharedInput)) (fitted : g.Fits w (readings H.sharedInput))
    (symbols : SymbolFrame g (readings H.sharedInput) blocks K h decl group)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (width : I → ℕ)
    (placement : BankPlacement D pp lp I cell id width) (bound : D.DestinationBounds)
    (cellRoom : ∀ c, DataSlabs.size cell width c ≤ ar.cellStride)
    (procs : D.processors = (DataWriter.layout (readings pub) (readings H.dataInput)).pins.processors)
    (literal : D.literal = (DataWriter.layout (readings pub) (readings H.dataInput)).pins.literal)
    (inputLow : let p := (DataWriter.layout (readings pub) (readings H.dataInput)).pins; p.processors*p.stride ≤ ar.pairBase)
    (subLow : let p := (DataWriter.layout (readings pub) (readings H.dataInput)).pins; p.ibase+p.count ≤ ar.pairBase) :
    let emit := DataWriter.layout (readings pub) (readings H.dataInput)
    g.Emitted (readings H.sharedInput) (readings mt) ∧ (table).recordsMatch row (readings mt) ∧
      WrittenPlacement table row mt pub D pp lp (fun c => (owner c).val) ar.cellBank ar.cellStride emit.pins := by
  intro emit
  have im := H.dataImage demand.ready
  have shared := (((SharedRows.run_program pub mac g H.sharedRegs H.sharedInput fitted (base.trans gFrame.symm) fields).asTest
    (by decide)).sound H.sharedRun).2
  refine ⟨shared,?_⟩
  rw [im] at shared fitted symbols
  have fr := gFrame.trans base.symm
  have output := gRecords.trans demand.records.symm
  have sched : (table).records = emit.output := demand.records.symm
  have prefixCount := gCount.trans demand.count
  have sep : (pub 0).val+13 < emit.output := by rw [base,demand.records]; omega
  have recFit (i : Fin (items).length) := demand.ready.record_fitted i.val (demand.count ▸ i.isLt) (items)[i.val] (demand.raw i)
  have allocated := ar.table_allocated enough frameLow countFit arenaFit
  have bounds := ar.bank_bounds frame count w emit.pins countFit inputLow subLow arenaFit.le
  have pairLow : ar.pairBase ≤ ar.cellBank := (Nat.le_add_right ..).trans bounds.1
  have pairFit : g.banks+g.stride*g.groups^2 ≤ 2^w := by
    rw [gBanks,gStride,gGroups]
    exact bounds.1.trans ((Nat.le_add_right ..).trans bounds.2.1)
  have hw : 0 < w := by
    by_contra! zero
    have hz := Nat.eq_zero_of_le_zero zero
    have high := demand.ready.frame
    have tiny : 2^w = 1 := by simp [hz]
    omega
  constructor
  · exact RouteRecords.recordsMatch_of_writers (D.directory pp lp) owner blocks K h decl group table g emit pub H.dataInput (readings mt) shared symbols fr output sched
      prefixCount demand.count rfl (.inl sep) demand.raw recFit (fun i => (demand.cells i).1)
  · apply WrittenPlacement.of_disjoint_writers pub allocated.1 emit g shared fitted fr output sched prefixCount D pp lp
      (fun c => (owner c).val) ar.cellBank ar.cellStride demand.count rfl (.inl sep) demand.raw recFit demand.cells
      placement bound cellRoom hw procs literal (inputLow.trans pairLow) (subLow.trans pairLow) (allocated.2.trans pairLow)
    · exact Or.inr (by simpa only [gBanks,gStride,gGroups] using bounds.1)
    · exact bounds.2.1
    · exact gBanks.symm ▸ bounds.2.2
    · exact pairFit

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteCommonDemands
section
/-! # The native compact directory depends only on the actually placed private and live words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- The same injected private entries and live ports, with the same cell assignment
and widths, give one ordered directory on all physical processor memories. -/
theorem BankPlacement.directory_eq {d : Layout} {pp lp pp' lp' : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {C : ℕ} {cell : A → Fin C} {id : A ↪ ℕ} {width : A → ℕ}
    (left : BankPlacement d pp lp A cell id width) (right : BankPlacement d pp' lp' A cell id width)
    (keys : ∀ k, left.key k=right.key k) (bound : d.DestinationBounds) : d.directory pp lp = d.directory pp' lp' := by
  apply d.directory_congr_keys pp lp pp' lp' bound
  intro k
  rw [left.entry,right.entry,keys]

end Packing.Directory

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Transmission

/-- A physical data input may be indexed by the canonical common list of populated demands. -/
theorem DemandInput.congr_directory {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp pp' lp' : ℕ → ℕ × ℕ}
    {R w : ℕ} {owner : ℕ → Fin (R+1)} {pub : Arg → Word w} {m : Memory w}
    (h : DemandInput a D pp lp owner pub m) (eq : D.directory pp lp = D.directory pp' lp') :
    DemandInput a D pp' lp' owner pub m := by
  refine ⟨h.ready,h.records,eq ▸ h.count,?_,?_⟩
  · exact transfer eq (fun i row => DataWriter.demandAt (readings m)
      ((DataWriter.layout (readings pub) (readings m)).input+i*7)=row) h.raw
  · let emit := DataWriter.layout (readings pub) (readings m)
    exact transfer eq (fun _ row => readings m (emit.owners+row.cell*2)=(owner row.cell).val ∧
      readings m (emit.owners+row.cell*2+1)=a.cellBank+row.cell*a.cellStride) h.cells
where
  transfer {l r : List Packing.Directory.Row} (same : l = r) (P : ℕ → Packing.Directory.Row → Prop)
      (rows : ∀ i : Fin l.length, P i.val l[i.val]) : ∀ i : Fin r.length, P i.val r[i.val] := by subst r; exact rows

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRoutePackedDemands
section
/-! # One ordered compacted demand list from the actual private and live geometry on every team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA
open scoped Classical

/-- Genuine geometry images of the same packed network yield one common list of data demands.
The selected memories and the locations of their placement tables may vary by team. Only
positive-width records contribute to the physical list. -/
theorem packed_exterior_directory {K s m n C d k b W : ℕ} {T : Type*} (ref : T) {P : Type*} [Fintype P] {bits : P → ℕ}
    {σ : Type*} [Fintype σ] (D : Directory.Layout) (N : Network K P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : T → Fields s m n C d k b σ) (x : T → σ → Bool)
    (net : ∀ u, Represents N cell aux siteID edgeID portID (F u) (x u))
    (ids : ∀ u c, ((F u).cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (original : Fin D.entries → N.Site) (live : (Fin D.teams × Fin D.sites) ↪ P)
    (width : ∀ t, bits (live t)=D.block) (bounds : D.DestinationBounds)
    (head origin : T → ℕ) (gap : ℕ) (before after : T → ℕ → ℕ)
    (geometry : ∀ u, Image (F u) (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) (x u) (origin u) (before u))
    (placed : ∀ u, (privateLayout (head u) (origin u) m C D.entries D.description gap).Image (before u) D.entries (after u))
    (room : ∀ u, (privateLayout (head u) (origin u) m C D.entries D.description gap).Fits W (before u)) :
    let pp := fun u => Directory.ISA.placement (after u) (bases (origin u) m C D.entries).privatePairs
    let lp := fun u => Directory.ISA.placement (after u) (bases (origin u) m C D.entries).livePairs
    ∀ u, D.directory (pp u) (lp u) = D.directory (pp ref) (lp ref) := by
  intro pp lp u
  let place (t : T) := (geometry t).networkPlacement N cell aux siteID edgeID portID
    (F t) (net t) (ids t) fit D original live width (head t) (origin t) gap (before t) (after t) (placed t) (room t)
  exact (place u).directory_eq (place ref) (fun _ => rfl) bounds

/-- Reading the canonical directory from team zero. -/
theorem packed_common_directory {R K s m n C d k b W : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {σ : Type*} [Fintype σ] (D : Directory.Layout) (N : Network K P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fin (R+1) → Fields s m n C d k b σ) (x : Fin (R+1) → σ → Bool)
    (net : ∀ u, Represents N cell aux siteID edgeID portID (F u) (x u))
    (ids : ∀ u c, ((F u).cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (original : Fin D.entries → N.Site) (live : (Fin D.teams × Fin D.sites) ↪ P)
    (width : ∀ t, bits (live t)=D.block) (bounds : D.DestinationBounds)
    (head origin : Fin (R+1) → ℕ) (gap : ℕ) (before after : Fin (R+1) → ℕ → ℕ)
    (geometry : ∀ u, Image (F u) (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) (x u) (origin u) (before u))
    (placed : ∀ u, (privateLayout (head u) (origin u) m C D.entries D.description gap).Image (before u) D.entries (after u))
    (room : ∀ u, (privateLayout (head u) (origin u) m C D.entries D.description gap).Fits W (before u)) :
    let pp := fun u => Directory.ISA.placement (after u) (bases (origin u) m C D.entries).privatePairs
    let lp := fun u => Directory.ISA.placement (after u) (bases (origin u) m C D.entries).livePairs
    ∀ u, D.directory (pp u) (lp u) = D.directory (pp 0) (lp 0) :=
  packed_exterior_directory 0 D N cell aux siteID edgeID portID F x net ids fit original live width bounds
    head origin gap before after geometry placed room

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDemandFreeOwner
section
/-! # A real free lane reads its own emitting directory's receiver -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Packing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission BorderVNP.Cube VPVNP.BurstRAM

variable {D R r K link V g m n C w entries desc : ℕ} (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
    (hg : 0<g) (room : r*(2*K+R*link)≤V*g) (pp lp : ℕ → ℕ × ℕ)
local notation3 (prettyPrint := false) "dir" => freeDirectory R r K link V g entries desc

private theorem free_source_row (z : FreePort R r K) :
    let a := freeLane hg room z
    ∃ i : Fin ((dir).directory pp lp).length, ((dir).directory pp lp)[i.val].cell=
      (lp (a.1.1.val*V+a.1.2.val)).1 := by
  have row (u : Fin (R+1)) (p : Fin r) (f : Fin 2) (j : Fin K) :
      let a := freeLane hg room (fromField u p f j)
      ∃ i : Fin ((dir).directory pp lp).length, ((dir).directory pp lp)[i.val].cell=
        (lp (a.1.1.val*V+a.1.2.val)).1 := by
    obtain ⟨r,mem,_,_,_,_,_,_,same,_⟩ := freeLane_delivered hg room entries desc pp lp u p f j
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp mem
    exact ⟨i,by simpa only [List.get_eq_getElem] using (congrArg Directory.Row.cell hi).trans same⟩
  rcases z with ⟨u,p,j|j⟩
  · exact row u p 0 j
  · exact row u p 1 j

/-- The physical descriptor writer's actual owner word agrees with its routing destination
at every live literal or private input lane, including cells that have just one such lane. -/
theorem free_owner_on_writer {ar : CubeArena.Layout} {pub : Arg → Word w} {mem : Memory w} {owner : ℕ → Fin (R+1)}
    (demand : DemandInput ar dir pp lp owner pub mem) (placement : LivePlacement N cell edgeID portID lp)
    (z : FreePort R r K) :
    let c := cell (N.attach (freeLane hg room z).1)
    readings mem ((DataWriter.layout (readings pub) (readings mem)).owners+2*c.val)=(owner c.val).val := by
  intro c
  obtain ⟨i,h⟩ := free_source_row hg room pp lp z (entries:=entries) (desc:=desc)
  have atCell : ((dir).directory pp lp)[i.val].cell=c.val :=
    h.trans (congrArg Prod.fst (placement (freeLane hg room z).1))
  simpa only [atCell,Nat.mul_comm 2] using (demand.cells i).1

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingArenaFields
section
/-! # Reading the actual joint cube arena's eight padding literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA RoutingISA.CubeArena VPVNP.BurstRAM Tally


/-- The padding verifier is a projection of the full native arena's literal field encoder. -/
theorem arena_operand (L : CubeArena.Layout) {j v : ℕ}
    (field : (arenaPointers L).operand L.n L.header.d L.b L.h L.K L.s j = some v) : L.operand j = some v := by
  unfold Pointers.operand at field
  split at field <;> simp_all [CubeArena.Layout.operand,arenaPointers,CubeArena.Layout.alphabet]

/-- The actual length-only 81-word cube extension spells every padding operand exactly,
using one whole-arena room bound and the fixed packet stride bound. -/
theorem arena_literal {w : ℕ} (L : CubeArena.Layout) (old : Fin 81 → Word w)
    (fit : L.stop < 2^w) (bankFit : bankWidth L.n L.b L.h L.K L.s < 2^w)
    (j : Fin 81) (v : ℕ) (field : (arenaPointers L).operand L.n L.header.d L.b L.h L.K L.s (31+j.val) = some v) :
    (L.extension old j).val = v := by
  obtain ⟨widths,powers,owners,triples,vertices⟩ := public_bounds L
  have singles := L.separated.2.1.trans vertices
  have Z : L.alphabet ≤ L.alphabet^2 := by
    by_cases zero : L.alphabet=0
    · simp [zero]
    · rw [pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero zero)
  have range : v < 2^w := by
    unfold Pointers.operand at field
    split at field <;> simp only [Option.some.injEq,reduceCtorEq] at field
    all_goals subst v
    all_goals first
      | exact bankFit
      | exact (show selectorWidth L.n L.K L.h ≤ bankWidth L.n L.b L.h L.K L.s from by unfold bankWidth supplyBase; omega).trans_lt bankFit
      | change L.alphabet < _; omega
      | dsimp only [arenaPointers]; omega
  simp [CubeArena.Layout.extension,arena_operand L field,TeamTapeInputEmit.word,Nat.mod_eq_of_lt range]

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingMetadata
section
/-! # Preserving the actual width, owner and three-word directory images

The native scheduler writes its weights, team totals and owners after the width
array. Cell-bank setup writes at or above the host directory. The three packet
fields sit between the owner array and that directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA Tally

/-- Exactly the three ranges read by the metadata stages of the native padding guard. -/
def Pointers.Metadata (P : Pointers) (n d a : ℕ) : Prop :=
  (P.owners ≤ a ∧ a < P.owners+d) ∨
  (P.widths ≤ a ∧ a < P.widths+d^(n+1)*d^(n+1)) ∨
  (P.triples ≤ a ∧ a < P.triples+3*(d^(n+1)*d^(n+1)))

/-- Transfer the three actual native producer readouts through an arbitrary later pass
that leaves these addresses intact. -/
theorem TableReadback.transfer {P : Pointers} {d n : ℕ} {before after sched widths triples : ℕ → ℕ}
    {teams : TeamNative.Layout} {interval : NativeIntervals.Layout} {pair : PairDirectory.Layout}
    (initial : TableReadback P d n before teams sched interval widths pair triples)
    (preserved : ∀ a, P.Metadata n d a → after a = before a) :
    TableReadback P d n after teams sched interval widths pair triples := by
  constructor
  · intro g
    exact (preserved _ (Or.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left g.isLt _⟩)).trans (initial.owner g)
  · intro k hk
    exact (preserved _ (Or.inr (Or.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left hk _⟩))).trans (initial.width k hk)
  · intro k hk f hf
    exact (preserved _ (Or.inr (Or.inr ⟨by omega,by omega⟩))).trans (initial.fields k hk f hf)

/-- Every addressed padding metadata word precedes the true transmission directory
and lies outside both packet and singleton output reservations. -/
theorem arena_metadata_range (L : CubeArena.Layout) (a : ℕ)
    (hit : (arenaPointers L).Metadata L.n L.header.d a) :
    L.vertexBase ≤ a ∧ a < L.records := by
  have cut : L.vertexBase ≤ L.widthBase := by
    unfold CubeArena.Layout.widthBase CubeArena.Layout.dataMean CubeArena.Layout.cableMean
      CubeArena.Layout.demands CubeArena.Layout.nodes CubeArena.Layout.heads CubeArena.Layout.publicBase
    omega
  rcases hit with h | h | h
  all_goals
    dsimp only [arenaPointers,CubeArena.Layout.records,CubeArena.Layout.hostDirectory,CubeArena.Layout.pairDirectory,
      CubeArena.Layout.ownerBase,CubeArena.Layout.teamTotals,CubeArena.Layout.groupWeights,
      CubeArena.Layout.powerBase,CubeArena.Layout.ordinalBase,CubeArena.Layout.alphabet] at h ⊢
    simp only [pow_two] at h ⊢
    omega

/-- After real group-weight scheduling, cell-bank installation and packet-directory
construction, all three original readouts coexist at the actual arena addresses. -/
theorem tableReadback_after_pair (L : CubeArena.Layout) {weights : GroupWeights.Layout} {teams : TeamNative.Layout}
    {interval : NativeIntervals.Layout} {pair : PairDirectory.Layout} {cellBanks : CellBanks.Layout}
    {before scheduled directed table : ℕ → ℕ} (count : ℕ)
    (aligned : weights.groups = L.header.d ∧ weights.weights = L.groupWeights ∧ teams.totals = L.teamTotals ∧
      teams.owners = L.ownerBase ∧ interval.widths = L.widthBase ∧ cellBanks.dest = L.hostDirectory ∧ pair.table = L.pairDirectory)
    (widthsKept : ∀ k < L.alphabet^2, before (L.widthBase+k) = directed (interval.widths+k))
    (schedule : GroupWeights.ScheduleResult weights teams before scheduled)
    (image : PairDirectory.Image pair (cellBanks.written scheduled count) pair.count table) :
    TableReadback (arenaPointers L) L.header.d L.n table teams scheduled interval directed pair table := by
  obtain ⟨groups,ws,totals,os,_,cs,ps⟩ := aligned
  have widthsEnd : L.widthBase+L.alphabet^2 ≤ L.groupWeights := by
    unfold CubeArena.Layout.groupWeights CubeArena.Layout.powerBase CubeArena.Layout.ordinalBase; omega
  have mid : L.groupWeights ≤ L.teamTotals ∧ L.teamTotals ≤ L.ownerBase := by
    dsimp only [CubeArena.Layout.teamTotals,CubeArena.Layout.ownerBase]; omega
  have oh : L.ownerBase+L.header.d ≤ L.pairDirectory := le_rfl
  have ph : L.pairDirectory ≤ L.hostDirectory := Nat.le_add_right ..
  have kept (a : ℕ) (low : a < L.pairDirectory) : table a = scheduled a :=
    (image.outside a (Or.inl (ps ▸ low))).trans
      (cellBanks.written_outside scheduled count a (Or.inl (cs ▸ low.trans_le ph)))
  constructor
  · intro g
    change table (L.ownerBase+g.val) = _
    rw [os]
    exact kept _ ((Nat.add_lt_add_left g.isLt _).trans_le oh)
  · intro k hk
    change table (L.widthBase+k) = _
    change k < L.alphabet*L.alphabet at hk
    rw [← pow_two] at hk
    have low := (Nat.add_lt_add_left hk L.widthBase).trans_le widthsEnd
    rw [kept _ (low.trans_le (mid.1.trans (mid.2.trans ((Nat.le_add_right _ _).trans oh))))]
    apply (schedule.other _ ?_ ?_ ?_).trans (widthsKept k hk)
    · intro u _; rw [ws]; omega
    · intro j; rw [totals]; omega
    · intro u _; rw [os]; omega
  · intro k _ f _
    rw [ps]; rfl

/-- Between the native directed-interval return and the greedy scheduler, the powers
install and both declaration stages leave all occupied-width words intact. -/
theorem widths_after_prepare (L : CubeArena.Layout) (directed : ℕ → ℕ) (broadcast k : ℕ)
    (hk : k < L.alphabet^2) :
    (L.header.decoder broadcast).finalImage
      (L.header.image L.n (selectorWidth L.n L.K L.h)
        (CubePowers.image L.header.d L.powerBase (L.n+1) directed)) (L.widthBase+k) = directed (L.widthBase+k) := by
  have start : L.header.packetBase ≤ L.widthBase := by
    have packet : L.header.packetBase ≤ L.packetEnd := Nat.le_add_right ..
    have single : L.packetEnd ≤ L.singleBank := by unfold CubeArena.Layout.singleBank; omega
    have pub : L.vertexBase ≤ L.widthBase := by
      unfold CubeArena.Layout.widthBase CubeArena.Layout.dataMean CubeArena.Layout.cableMean
        CubeArena.Layout.demands CubeArena.Layout.nodes CubeArena.Layout.heads CubeArena.Layout.publicBase
      omega
    exact packet.trans (single.trans (L.separated.2.1.trans pub))
  change L.header.header+13+2*L.header.entries+L.header.a ≤ L.widthBase at start
  rw [HeaderDecode.Layout.finalOutside _ _ (by change _ ≠ L.header.header+5; omega)
    (Or.inr (by change L.header.header+13+L.header.entries+(L.header.decoder broadcast).entries ≤ _;
                 have eq : (L.header.decoder broadcast).entries=L.header.entries := rfl; rw [eq]; omega))
    (Or.inr (by change L.header.header+13+2*L.header.entries+L.header.a ≤ _; omega))]
  have upper : L.widthBase+k < L.powerBase := by unfold CubeArena.Layout.powerBase CubeArena.Layout.ordinalBase; omega
  simp [CubeHeaderInstall.Inputs.image,CubePowers.image,show ¬L.widthBase+k < L.header.header+13 by omega,upper.not_ge]

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeArenaPreserveGroups
section
/-! # Public words surviving the complete native grouping schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube

/-- All public group tables start after the secondary header, packet and vertex banks. -/
theorem Layout.group_order (a : Layout) :
    a.header.header ≤ a.publicBase ∧ a.publicBase ≤ a.heads ∧ a.publicBase ≤ a.cableMean ∧
    a.publicBase ≤ a.dataMean ∧ a.publicBase ≤ a.widthBase ∧ a.publicBase ≤ a.ordinalBase ∧
    a.publicBase ≤ a.powerBase ∧ a.powerBase+(a.n+1) ≤ a.groupWeights ∧
    a.groupWeights ≤ a.teamTotals ∧ a.teamTotals ≤ a.ownerBase ∧
    a.ownerBase ≤ a.pairDirectory ∧ a.pairDirectory ≤ a.hostDirectory ∧ a.hostDirectory ≤ a.records := by
  dsimp only [Layout.publicBase,Layout.vertexBase,Layout.singleBank,Layout.packetEnd,
    CubeHeaderInstall.bankStop,CubeHeaderInstall.Inputs.packetBase,Layout.heads,Layout.nodes,Layout.demands,
    Layout.cableMean,Layout.dataMean,Layout.widthBase,Layout.ordinalBase,Layout.powerBase,Layout.groupWeights,
    Layout.teamTotals,Layout.ownerBase,Layout.pairDirectory,Layout.hostDirectory,Layout.records]
  omega

/-- Label initialization and every assignment preserve the whole region below
the label output, including both the raw demand directory and pin array. -/
theorem label_before (L : Layout) (l : LabelIndex.Layout) (p : LabelTrial.Frame)
    (before : ℕ → ℕ) (z c : ℕ) (rows : ℕ → List LabelTrial.Incident)
    (alloc : LabelIndex.Allocated l) (endpoints : LabelIndex.Endpoints l before)
    (heads : l.heads=L.heads) (labels : p.labels=L.publicBase) (bins : p.cables=L.cableMean ∧ p.data=L.dataMean)
    {x : ℕ} (hx : x < L.publicBase) :
    p.prefix z rows (LabelIndex.image l before).mem c x = before x := by
  obtain ⟨_,hh,hc,hd,_⟩ := L.group_order
  rw [p.prefix_off z rows _ c x]
  · exact (LabelIndex.image_view l before alloc endpoints).input x (heads ▸ hx.trans_le hh)
  · intro i _ eq
    unfold LabelTrial.Frame.cacheAddr at eq
    split at eq <;> omega
  · intro j _; rw [labels]; omega

/-- The directed-interval pass, positional powers, static declaration, dynamic
declaration and read-only minimum check all preserve the old low input. -/
theorem declaration_before (L : Layout) {l : NativeIntervals.Layout} {old directed : ℕ → ℕ}
    (image : l.Image old l.count directed) (wi : l.widths=L.widthBase) (oi : l.ordinals=L.ordinalBase)
    (bits broadcast : ℕ) {x : ℕ} (hx : x < L.header.header) :
    (L.header.decoder broadcast).finalImage (L.header.image L.n bits
      (CubePowers.image L.header.d L.powerBase (L.n+1) directed)) x = old x := by
  obtain ⟨low,_,_,_,hw,ho,hp,_⟩ := L.group_order
  rw [(L.header.decoder broadcast).finalOutside]
  · simp only [CubeHeaderInstall.Inputs.image,ite_eq_right (show ¬(L.header.header ≤ x ∧ x < L.header.header+13) by omega),
      CubePowers.image,ite_eq_right (show ¬(L.powerBase ≤ x ∧ x - L.powerBase < L.n+1) by omega)]
    apply image.outside <;> omega
  · change x ≠ L.header.header+5; omega
  · left; change x < L.header.header+13+L.header.entries; omega
  · left; change x < L.header.header+13+2*L.header.entries; omega

/-- Greedy scheduling, the two-word cell-bank installer and the pair-directory
traversal retain all earlier arrays, including the complete power table. -/
theorem scheduled_before (L : Layout) {g : GroupWeights.Layout} {team : TeamNative.Layout}
    {c : CellBanks.Layout} {p : PairDirectory.Layout} {old scheduled table : ℕ → ℕ}
    (weights : GroupWeights.ScheduleResult g team old scheduled)
    (pairs : PairDirectory.Image p (c.written scheduled c.cells) p.count table)
    (fields : g.weights=L.groupWeights ∧ team.totals=L.teamTotals ∧ team.owners=L.ownerBase ∧
      c.dest=L.hostDirectory ∧ p.table=L.pairDirectory) {x : ℕ} (hx : x < L.groupWeights) :
    table x = old x := by
  obtain ⟨_,_,_,_,_,_,_,_,tot,own,pair,cell,_⟩ := L.group_order
  obtain ⟨ws,ts,os,cs,ps⟩ := fields
  rw [pairs.outside x (.inl (by omega)),c.written_outside scheduled c.cells x (.inl (by omega))]
  exact weights.other x (fun _ _ => by omega) (fun _ => by omega) (fun _ _ => by omega)

/-- A word below the secondary header survives every native stage from
entry of the label chooser through the published pair directory, immediately
before the transmission data writer. -/
theorem before_data (L : Layout) (lab : LabelIndex.Layout) (choice : LabelTrial.Frame)
    (orig : ℕ → ℕ) (z : ℕ) (rows : ℕ → List LabelTrial.Incident)
    (alloc : LabelIndex.Allocated lab) (endpoints : LabelIndex.Endpoints lab orig)
    (heads : lab.heads=L.heads) (labels : choice.labels=L.publicBase)
    (bins : choice.cables=L.cableMean ∧ choice.data=L.dataMean)
    {interval : NativeIntervals.Layout} {directed : ℕ → ℕ}
    (image : interval.Image (choice.prefix z rows (LabelIndex.image lab orig).mem lab.cells) interval.count directed)
    (wi : interval.widths=L.widthBase) (oi : interval.ordinals=L.ordinalBase) (bits broadcast : ℕ)
    {g : GroupWeights.Layout} {team : TeamNative.Layout} {c : CellBanks.Layout} {p : PairDirectory.Layout}
    {scheduled table : ℕ → ℕ}
    (weights : GroupWeights.ScheduleResult g team ((L.header.decoder broadcast).finalImage
      (L.header.image L.n bits (CubePowers.image L.header.d L.powerBase (L.n+1) directed))) scheduled)
    (pairs : PairDirectory.Image p (c.written scheduled c.cells) p.count table)
    (fields : g.weights=L.groupWeights ∧ team.totals=L.teamTotals ∧ team.owners=L.ownerBase ∧
      c.dest=L.hostDirectory ∧ p.table=L.pairDirectory) {x : ℕ} (hx : x < L.header.header) :
    table x = orig x := by
  obtain ⟨low,_,_,_,_,_,power,group,_⟩ := L.group_order
  rw [scheduled_before L weights pairs fields (by omega),declaration_before L image wi oi bits broadcast hx]
  exact label_before L lab choice orig z lab.cells rows alloc endpoints heads labels bins (hx.trans_le low)

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteDataLayouts
section
/-! # Physical layouts of the two directories preceding the data writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube VPVNP.BurstRAM

/-- Cell receiving addresses, using the actual declared coordinate and its positional divisor. -/
def Layout.cellWriter (a : Layout) (frame controls : ℕ) (axis : Fin (a.n+1)) : CellBanks.Layout :=
  ⟨frame,a.cells,a.header.d,a.publicBase,a.ownerBase,a.hostDirectory,a.cellBank,a.cellStride,
    a.powerBase,a.header.header,controls,axis.val,a.header.d^axis.val⟩

/-- Three words per ordered pair of product labels in the public pair directory. -/
def Layout.pairWriter (a : Layout) (frame : ℕ) : PairDirectory.Layout :=
  ⟨frame,a.header.header,a.header.d,a.n+1,a.header.blocks,a.pairDirectory⟩

/-- Address ordering around the two native output directories. -/
theorem Layout.writer_order (a : Layout) :
    a.header.header+13 ≤ a.publicBase ∧ a.publicBase+a.cells ≤ a.groupWeights ∧
    a.groupWeights ≤ a.ownerBase ∧ a.ownerBase+a.header.d = a.pairDirectory ∧
    a.pairDirectory+3*a.alphabet^2 = a.hostDirectory ∧ a.hostDirectory+2*a.cells = a.records ∧
    a.records+7*a.maxRows ≤ a.pairBase ∧ a.pairBase ≤ a.stop := by
  obtain ⟨_,heads,_,_,_,_,power,_,_,_,_,_⟩ := a.group_order
  have hp : a.header.packetBase ≤ a.publicBase := by
    dsimp only [Layout.publicBase,Layout.vertexBase,Layout.singleBank,Layout.packetEnd,CubeHeaderInstall.bankStop]
    omega
  dsimp only [CubeHeaderInstall.Inputs.packetBase] at hp
  refine ⟨by omega,?_,?_,rfl,rfl,rfl,?_,?_⟩
  · dsimp only [Layout.groupWeights,Layout.powerBase,Layout.ordinalBase,Layout.widthBase,Layout.dataMean,
      Layout.cableMean,Layout.demands,Layout.nodes,Layout.heads]; omega
  · dsimp only [Layout.ownerBase,Layout.teamTotals]; omega
  · dsimp only [Layout.pairBase,TableLayout.reserveEnd]; omega
  · dsimp only [Layout.stop,Layout.cellBank]; omega

/-- All field arithmetic of the cell-bank installer fits into the one physical arena. -/
theorem Layout.cellWriter_fits (a : Layout) (frame controls : ℕ) (axis : Fin (a.n+1)) {w : ℕ}
    (positive : 0 < a.header.d) (low : frame+112 ≤ a.header.header)
    (ctl : controls+10 < a.header.header) (room : a.stop < 2^w) :
    (a.cellWriter frame controls axis).Fits w := by
  obtain ⟨hh,lab,gw,own,pair,host,rec,stop⟩ := a.writer_order
  have hp : a.powerBase+(a.n+1) = a.groupWeights := rfl
  have ha := axis.isLt
  constructor <;> dsimp only [cellWriter] <;> first | exact positive | exact pow_pos positive _ | exact room | omega

/-- The same allocator also covers unscaled pair ranks, binary vertex numbers, and
all scaled packet ordinals, even if no physical blocks are required. -/
theorem Layout.pairWriter_fits (a : Layout) (frame : ℕ) {w : ℕ}
    (two : 2 ≤ a.header.d) (bank : 0 < Cube.Tally.bankWidth a.n a.b a.h a.K a.s)
    (low : frame+112 ≤ a.header.header) (room : a.stop < 2^w) : (a.pairWriter frame).Fits w := by
  obtain ⟨hh,lab,gw,own,pair,host,rec,stop⟩ := a.writer_order
  have group : a.powerBase+(a.n+1) = a.groupWeights := rfl
  have positive : 0 < a.header.d := by omega
  have sym : a.header.d ≤ a.alphabet := by
    exact (pow_one a.header.d ▸ Nat.pow_le_pow_right positive (by omega : 1 ≤ a.n+1))
  have binary : 2^(a.n+1) ≤ a.alphabet := Nat.pow_le_pow_left two _
  have alph : 0 < a.alphabet := pow_pos positive _
  have small := Nat.le_mul_of_pos_right a.alphabet alph
  have square := Nat.mul_le_mul sym sym
  have pkt : a.packetEnd ≤ a.publicBase := by
    dsimp only [Layout.publicBase,Layout.vertexBase,Layout.singleBank]; omega
  have used := Nat.le_mul_of_pos_right ((a.alphabet*a.alphabet)*2*a.header.blocks) bank
  have exactEnd : a.packetEnd = a.header.packetBase + (a.alphabet*a.alphabet)*2*a.header.blocks*
      Cube.Tally.bankWidth a.n a.b a.h a.K a.s := by simp [Layout.packetEnd,CubeHeaderInstall.bankStop,mul_pow,Layout.alphabet]
  have count : (a.pairWriter frame).count = a.alphabet*a.alphabet := rfl
  rw [pow_two] at pair
  refine ⟨positive,?_,?_,?_,?_,?_,?_,?_⟩
  · change a.n+1 < _; omega
  · change a.header.d*a.header.d < _; omega
  · change 2^(a.n+1) < _; omega
  · change 2*((a.pairWriter frame).count)*(a.header.blocks+1) < _
    rw [count,Nat.mul_add,Nat.mul_one,Nat.mul_comm 2 (a.alphabet*a.alphabet)]
    omega
  · change a.pairDirectory+3*((a.pairWriter frame).count) < _
    rw [count]; omega
  · change frame+91 < _; omega
  · change a.header.header+7 < _; omega

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteDemandEntry
section
/-! # Reading the raw packed demands and the assigned cell banks at the native data-writer entry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Transmission CubeArena Packing.Directory
open DiagonalResidueRAM (word_val)

variable {w R : ℕ} {pub : Arg → Word w} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}

private theorem populated_positive (i : Fin (D.directory pp lp).length) : 0 < (D.directory pp lp)[i.val].width := by
  obtain ⟨_,_,_,h⟩ := (D.mem_directory_iff pp lp _).mp (List.getElem_mem i.isLt)
  exact h

/-- The selected raw demand's receiving cell is in the physical allocation, including
when its position resulted from splitting a field at a processor boundary. -/
theorem BankPlacement.populated_cell_lt {I : Type*} [Fintype I] {C : ℕ} {cell : I → Fin C}
    {id : I ↪ ℕ} {width : I → ℕ} (place : Packing.Directory.BankPlacement D pp lp I cell id width)
    (bound : D.DestinationBounds) (i : Fin (D.directory pp lp).length) :
    (D.directory pp lp)[i.val].cell < C := by
  let b : D.PopulatedBit pp lp := ⟨i,⟨0,populated_positive i⟩⟩
  let x := D.rawBit pp lp b
  let k := D.destinationKey pp lp bound x
  have col := (D.destinationKey_placement pp lp bound x).1
  change (D.row pp lp x.1).cell = (D.keyPlacement pp lp k.1).1 at col
  rw [place.entry] at col
  rw [D.populatedRow pp lp i]
  exact col ▸ (cell (place.key k.1)).isLt

/-- The word-level data writer decodes a physical pin frame without changing any of its dimensions. -/
theorem dataWriter_pins {L : Pins.Layout} {pub : Arg → ℕ} {m : ℕ → ℕ} (h : Pins.Frame L pub m) :
    (DataWriter.layout pub m).pins = L := by
  rcases L with ⟨t,T,p,l,k,w,I,H,S⟩
  simp only [DataWriter.layout,h.team,h.teams,h.processors,h.literal,h.link,h.width,h.ibase,h.hbase,h.starbase]

private theorem demand_congr (m v : ℕ → ℕ) (a : ℕ) (h : ∀ j < 7, m (a+j)=v (a+j)) :
    DataWriter.demandAt m a = DataWriter.demandAt v a := by
  unfold DataWriter.demandAt
  congr 1 <;> first | exact h 0 (by decide) | exact h 1 (by decide) | exact h 2 (by decide) |
    exact h 3 (by decide) | exact h 4 (by decide) | exact h 5 (by decide) | exact h 6 (by decide)

/-- At the actual post-group memory, reading the previously published seven-word directory
and the two-word cell assignments gives all numeric conditions of the native data writer.
The common arena sentinel and the physical packed-cell bounds cover every generated address. -/
theorem DemandInput.of_publication (ar : CubeArena.Layout) (L : Pins.Layout)
    (slotted entry : Memory w) (base : ℕ) (owner : ℕ → Fin (R+1))
    (pinFrame : Pins.Frame L (readings pub) (readings slotted))
    (pointers : readings slotted ((pub 0).val+8) = base ∧ readings slotted ((pub 0).val+12) = ar.records ∧
      readings slotted ((pub 0).val+72) = ar.hostDirectory)
    (keep : ∀ x < ar.header.header, readings entry x =
      readings (Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)) x)
    (host : ∀ c < ar.cells, readings entry (ar.hostDirectory+c*2) = (owner c).val ∧
      readings entry (ar.hostDirectory+c*2+1) = ar.cellBank+c*ar.cellStride)
    (low : (pub 0).val+112 ≤ base) (endRaw : base+(D.directory pp lp).length*7 ≤ ar.header.header)
    (sameTeams : D.teams = L.teams) (fields : 0 < D.fields)
    (tails : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (rows : (D.directory pp lp).length ≤ ar.maxRows) (room : ar.stop < 2^w)
    (teams : 0 < L.teams) (processors : D.processors = L.processors) (literal : D.literal = L.literal)
    (input : L.processors*L.stride ≤ ar.pairBase) (substitute : L.ibase+L.count ≤ ar.pairBase)
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (place : Packing.Directory.BankPlacement D pp lp I cell id width) (bound : D.DestinationBounds)
    (fitBank : ∀ c, DataSlabs.size cell width c ≤ ar.cellStride) :
    DemandInput ar D pp lp owner pub entry ∧ (DataWriter.layout (readings pub) (readings entry)).pins=L := by
  let items := D.directory pp lp
  let d := DataWriter.layout (readings pub) (readings entry)
  let f := (pub 0).val
  let published := Packing.Directory.ISA.publish slotted f base items
  have frame (j : ℕ) (hj : j < 112) (ne : j ≠ 9) : readings entry (f+j) = readings slotted (f+j) := by
    rw [keep _ (by dsimp only [f]; omega)]
    exact congrArg Fin.val (show published (f+j) = slotted (f+j) by
      dsimp only [published]; rw [Packing.Directory.ISA.publish,Function.update_of_ne (by omega : f+j ≠ f+9),
        Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl (by dsimp only [f]; omega))])
  have fld (j : ℕ) (hj : j < 112) (ne : j ≠ 9) : frameField (readings pub) (readings entry) j =
      frameField (readings pub) (readings slotted) j := frame j hj ne
  have pins : d.pins = L := by
    apply dataWriter_pins
    constructor <;> first | exact (fld _ (by decide) (by decide)).trans pinFrame.team |
      exact (fld _ (by decide) (by decide)).trans pinFrame.teams | exact (fld _ (by decide) (by decide)).trans pinFrame.processors |
      exact (fld _ (by decide) (by decide)).trans pinFrame.literal | exact (fld _ (by decide) (by decide)).trans pinFrame.link |
      exact (fld _ (by decide) (by decide)).trans pinFrame.ibase | exact (fld _ (by decide) (by decide)).trans pinFrame.hbase |
      exact (fld _ (by decide) (by decide)).trans pinFrame.width | exact (fld _ (by decide) (by decide)).trans pinFrame.starbase
  obtain ⟨head,lab,gw,own,pair,hostDir,rec,stop⟩ := ar.writer_order
  have len : items.length < 2^w := by change base+items.length*7 ≤ _ at endRaw; omega
  have ct : d.count = items.length := by
    change readings entry (f+9) = items.length
    rw [keep _ (by dsimp only [f]; omega)]
    exact (congrArg Fin.val (Packing.Directory.ISA.publish_read slotted f base items (by dsimp only [f]; omega)).1).trans
      (word_val _ _ len)
  have src : d.input = base := (frame 8 (by decide) (by decide)).trans pointers.1
  have dst : d.output = ar.records := (frame 12 (by decide) (by decide)).trans pointers.2.1
  have ownBase : d.owners = ar.hostDirectory := (frame 72 (by decide) (by decide)).trans pointers.2.2
  have fitted (i : Fin items.length) := D.populated_words_fit_of_slabs pp lp bound fields tails
    (W:=w) (by rw [sameTeams,← pinFrame.teams]; exact (slotted _).isLt.le)
    (by rw [processors,← pinFrame.processors]; exact (slotted _).isLt.le)
    (by have := bound.fields; omega)
    (by rw [literal,← pinFrame.literal]; exact (slotted _).isLt)
    (fun k => by rw [place.entry]; have := (cell (place.key k)).isLt; omega)
    (fun k => by
      rw [place.entry,← place.width_eq k]
      have h := (DataSlabs.base_end_le cell id width (place.key k)).trans (fitBank _)
      have pos := Nat.zero_lt_of_lt (cell (place.key k)).isLt
      have scale := Nat.le_mul_of_pos_left ar.cellStride pos
      change ar.cellBank+ar.cells*ar.cellStride < _ at room
      exact h.trans (by omega)) i
  have atRow (i : Fin items.length) : DataWriter.demandAt (readings entry) (d.input+i.val*7) = items[i.val] := by
    rw [src]
    apply (demand_congr (readings entry) (readings published) _ ?_).trans
      (DataWriter.demandAt_published slotted f base items (by dsimp only [f]; omega) i (fitted i))
    intro j hj
    apply keep
    change base+items.length*7 ≤ _ at endRaw
    have := i.isLt; omega
  have ownerRead (i : Fin items.length) := host items[i.val].cell (BankPlacement.populated_cell_lt place bound i)
  have cellFit (i : Fin items.length) : items[i.val].cell < ar.cells := BankPlacement.populated_cell_lt place bound i
  change base+items.length*7 ≤ ar.header.header at endRaw
  have prefit : 0 < L.processors := processors ▸ bound.processors
  have strideFit : L.stride < 2^w :=
    ((Nat.le_mul_of_pos_left _ prefit).trans (input.trans stop)).trans_lt room
  refine ⟨⟨?_,dst,ct.symm,atRow,fun i => ?_⟩,pins⟩
  · constructor
    · omega
    · change 0 < d.pins.teams; rwa [pins]
    · change d.pins.stride < _; rwa [pins]
    · change d.output+d.count*7 < _; rw [dst,ct]; change items.length ≤ _ at rows; omega
    · constructor
      · left; rw [src,ct,dst]; omega
      · intro i hi
        let j : Fin items.length := ⟨i,ct ▸ hi⟩
        change d.owners+(DataWriter.demandAt _ _).cell*2+2 ≤ d.output ∨ _
        rw [atRow j,ownBase,dst]; left; have := cellFit j; omega
    · change ∀ i < d.count, DataWriter.RowFits w d (readings entry) i
      intro i hi
      let j : Fin items.length := ⟨i,ct ▸ hi⟩
      have hr := atRow j
      have positive := populated_positive (D:=D) (pp:=pp) (lp:=lp) j
      have limit := place.deliveredAt_lt bound ar.cellBank ar.cellStride fitBank ⟨j,⟨0,positive⟩⟩
      change ar.cellBank+items[j.val].cell*ar.cellStride+items[j.val].slot+0 < ar.stop at limit
      constructor
      · rw [src]; have := j.isLt; change i < items.length at this; omega
      · rw [hr,ownBase]; have := cellFit j; omega
      · change readings entry (d.owners+(DataWriter.demandAt _ _).cell*2+1)+(DataWriter.demandAt _ _).slot < _
        rw [hr,ownBase,(ownerRead j).2]; omega
      · rw [hr,pins]
        exact (D.source_below pp lp (List.getElem_mem j.isLt) bound.processors positive L processors literal
          ar.pairBase input substitute).trans_le (stop.trans room.le)
  · change readings entry (d.owners+_*2) = _ ∧ readings entry (d.owners+_*2+1) = _
    rw [ownBase]; exact ownerRead i

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeArenaPreservePadding
section
/-! # The actual padding verifier's field and table reads after native owned-group execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM Transmission Evaluator BorderVNP.Cube BorderVNP.Cube.Tally
open BorderVNP.Cube.Padding BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources

/-- Padding metadata lies above the *end* of the vertex output directory. -/
theorem Layout.padding_range (L : Layout) {a : ℕ} (hit : (arenaPointers L).Metadata L.n L.header.d a) :
    L.publicBase ≤ a ∧ a < L.records := by
  obtain ⟨_,_,_,_,wi,_,power,g,t,o,p,_⟩ := L.group_order
  constructor
  · rcases hit with h | h | h
    all_goals dsimp only [arenaPointers] at h; omega
  · exact (arena_metadata_range L _ hit).2

/-- The immutable lookup installer writes at and above the end of the entire cube arena. -/
theorem Layout.constants_before (L : Layout) (f : DiagonalTallyPacketEmit.Frame)
    (id : TableEntry L.n L.b L.h L.K L.s → ℕ) (m : ℕ → ℕ) {x : ℕ} (hx : x < L.stop) :
    CubeConstants.image (CubeConstants.inArena f L.stop L.n L.b L.h L.K L.s)
      (CubeConstants.idBase L.stop L.n L.b L.h L.K L.s) id m x = m x := by
  apply CubeConstants.image_outside
  · exact hx.ne
  · change x ≠ L.stop+1; omega
  · left; change x < L.stop+2; omega
  · left; unfold CubeConstants.idBase; omega

/-- One physical word across all stages following the public pair-directory
writer. The route lower-region equality comes from `route_before_records`;
the owned return is the native traversal's checked output, including its actual
vertex-count publication. -/
theorem Layout.padding_word {w : ℕ} (L : Layout) (pub : Arg → Word w) (emit : DataWriter.Layout)
    {g : SharedRows.Layout} {m preRoute postRoute installed final : Memory w}
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) (readings preRoute))
    (primary : g.frame = (pub 0).val) (records : g.records=emit.output) (arena : emit.output=L.records)
    (routed : ∀ x < L.records, postRoute x = preRoute x)
    (f : DiagonalTallyPacketEmit.Frame) (id : TableEntry L.n L.b L.h L.K L.s → ℕ)
    (written : readings installed = CubeConstants.image (CubeConstants.inArena f L.stop L.n L.b L.h L.K L.s)
      (CubeConstants.idBase L.stop L.n L.b L.h L.K L.s) id (readings postRoute))
    {scanner : TeamRowPrepare.Layout} {blocks : ℕ}
    {A : Data L.n scanner.d blocks L.b L.h L.K L.s} {owner : Fin scanner.d → ℕ}
    (returned : FiniteEvaluator.CubeTriple.Readback A owner L.powerBase L.vertexBase L.publicBase installed final)
    {x : ℕ} (below : x < L.records) (count : x ≠ (pub 0).val+13)
    (keep : (x ∈ source scanner L.powerBase L.n ∧ x ≠ scanner.frame+46) ∨ L.publicBase ≤ x) :
    final x = m x := by
  have own : final x = installed x := keep.elim (fun h => returned.sourceWords _ h.1 h.2) (returned.above x)
  have endAt : L.records ≤ L.stop := by
    unfold Layout.stop Layout.cellBank Layout.pairBase TableLayout.reserveEnd; omega
  apply own.trans
  apply Fin.ext
  change readings installed x = readings m x
  rw [written,L.constants_before f id (readings postRoute) (below.trans_le endAt)]
  exact (congrArg Fin.val (routed x below)).trans
    (emitted_before_records emit pub m shared primary records x (arena ▸ below) count)

/-- All eight literal operands and the three primary header controls are
in the protected input portion of the actual owned-row scan. -/
theorem primary_padding_read {scanner : TeamRowPrepare.Layout} {power n k : ℕ}
    (hk : k = 0 ∨ k ∈ fixedFields) :
    scanner.frame+k ∈ source scanner power n ∧ scanner.frame+k ≠ scanner.frame+46 ∧
    scanner.frame+k ≠ scanner.frame+13 := by
  have bounds : k < 112 ∧ k ≠ 46 ∧ k ≠ 13 := by
    rcases hk with rfl | h
    · decide
    · simp [fixedFields] at h
      omega
  exact ⟨primary bounds.1,by omega,by omega⟩

/-- The three metadata arrays written by genuine native producers survive
the routing, cube constants and the entire owned traversal in the actual
memory that enters `Padding.verify`. -/
theorem Layout.padding_tables {w : ℕ} (L : Layout) (pub : Arg → Word w) (emit : DataWriter.Layout)
    {g : SharedRows.Layout} {m preRoute postRoute installed final : Memory w}
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) (readings preRoute))
    (primary : g.frame=(pub 0).val) (records : g.records=emit.output) (arena : emit.output=L.records)
    (routed : ∀ x < L.records, postRoute x = preRoute x)
    (f : DiagonalTallyPacketEmit.Frame) (id : TableEntry L.n L.b L.h L.K L.s → ℕ)
    (written : readings installed = CubeConstants.image (CubeConstants.inArena f L.stop L.n L.b L.h L.K L.s)
      (CubeConstants.idBase L.stop L.n L.b L.h L.K L.s) id (readings postRoute))
    {scanner : TeamRowPrepare.Layout} {blocks : ℕ}
    {A : Data L.n scanner.d blocks L.b L.h L.K L.s} {owner : Fin scanner.d → ℕ}
    (returned : FiniteEvaluator.CubeTriple.Readback A owner L.powerBase L.vertexBase L.publicBase installed final)
    {team : TeamNative.Layout} {interval : NativeIntervals.Layout} {pair : PairDirectory.Layout}
    {scheduled widths table : ℕ → ℕ}
    (metadata : TableReadback (arenaPointers L) L.header.d L.n (readings m) team scheduled interval widths pair table)
    (low : (pub 0).val+112 ≤ L.header.header) :
    TableReadback (arenaPointers L) L.header.d L.n (readings final) team scheduled interval widths pair table := by
  apply metadata.transfer
  intro x hit
  obtain ⟨hi,lo⟩ := L.padding_range hit
  have hx : (pub 0).val+112 ≤ x := low.trans (L.group_order.1.trans hi)
  exact congrArg Fin.val (L.padding_word pub emit shared primary records arena routed f id written returned
    lo (by omega) (Or.inr hi))

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubeISALocalRowPinnedBoot
section


/-! # Resident cube pins and copied declaration through public placement

The private placement changes slots and counters. Publishing the delivery rows also
changes primary word nine. The team identifier, broadcast pointer, extended frame,
and physical copy of the common header survive these writes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader TeamContraction.ProcessorSlots
open PackedHistoryCircuit

/-- Physical words needed from the original pin loader and common broadcast. -/
structure BootPins {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (ext : Fin 81 → Word w) (bits : List Bool) (m : Memory w) : Prop where
  /-- The executing team's identifier. -/
  team : frameField (readings pub) (readings m) 0 = f.team
  /-- The common number of physical teams, used by group assignment. -/
  teams : frameField (readings pub) (readings m) 1 = f.teams
  /-- Address of the common broadcast copy. -/
  saved : frameField (readings pub) (readings m) 25 = f.dst
  /-- All extended words, with their original unsigned spelling. -/
  extension : ∀ j : Fin 81, m ((pub 0).val+31+j.val) = ext j
  /-- Every bit of the actual common header. -/
  copy : FlatAt m f.dst bits

variable {w : ℕ} {pub : Arg → Word w} {f : BroadcastFrame} {ext : Fin 81 → Word w}
variable {bits : List Bool} {m : Memory w}

/-- The real branch input already contains the chosen pins and common copy. -/
theorem BootPins.ofProfile {D : ℕ} {L : Pins.Layout} {F : Pins.ProcessorFields L}
    {A : AdviceLayout} {rp : ReferencePacket w D} (p : ProfileOperands F f A rp pub bits m)
    (pins : rp.extension = ext) : BootPins pub f ext bits m :=
  ⟨p.frame.broadcast.1,p.frame.broadcast.2.1,p.frame.broadcast.2.2.2.2.2.2,fun j => (p.extension j).trans (congrFun pins j),p.header⟩

/-- The original boot state can be transported across writes outside its actual reads. -/
theorem BootPins.congr {m' : Memory w} (pins : BootPins pub f ext bits m)
    (fields : ∀ k ∈ [0,1,25], m' ((pub 0).val+k) = m ((pub 0).val+k))
    (extended : ∀ j : Fin 81, m' ((pub 0).val+31+j.val) = m ((pub 0).val+31+j.val))
    (copied : ∀ j : Fin bits.length, m' (f.dst+j.val) = m (f.dst+j.val)) : BootPins pub f ext bits m' :=
  ⟨(congrArg Fin.val (fields 0 (by simp))).trans pins.team,
    (congrArg Fin.val (fields 1 (by simp))).trans pins.teams,
    (congrArg Fin.val (fields 25 (by simp))).trans pins.saved,
    fun j => (extended j).trans (pins.extension j),fun j => (copied j).trans (pins.copy j)⟩

/-- Transport through a pass writing only above a common cutoff. -/
theorem BootPins.below {m' : Memory w} (pins : BootPins pub f ext bits m) {limit : ℕ}
    (frame : (pub 0).val+112 ≤ limit) (stream : f.dst+bits.length ≤ limit)
    (keep : ∀ a < limit, readings m' a = readings m a) : BootPins pub f ext bits m' := by
  apply pins.congr
  · intro k hk
    simp at hk
    exact Fin.ext (keep _ (by omega))
  · intro j
    exact Fin.ext (keep _ (by have := j.isLt; omega))
  · intro j
    exact Fin.ext (keep _ (by have := j.isLt; omega))

/-- The successful guarded geometry interpreter preserves the full pin vector and copied bits. -/
theorem BootPins.geometry {o fresh dest clock : ℕ} {output : Fin o → ℕ} {bank after : Bank w}
    {trace : List (TeamRAM.Event w)} {mac : TeamOpcode.Macros w 8} {result : Memory w}
    (pins : BootPins pub f ext bits m) (run : GeometryReturn pub mac bank m fresh dest clock output trace after result)
    (frame : (pub 0).val+112 ≤ fresh) (stream : f.dst+bits.length ≤ fresh) : BootPins pub f ext bits result :=
  pins.below frame stream fun a h => congrArg Fin.val (run.preserved a h)

/-- Private-slot placement and the compacting delivery writer preserve the joint boot
operands, including the common-header bits beyond the primary frame. -/
theorem BootPins.placedDirectory {m' : Memory w} (pins : BootPins pub f ext bits m)
    (origin cableCount cells entries desc gap deliveries : ℕ) (rows : List Packing.Directory.Row)
    (place : (Packing.RoutingOutputs.privateLayout (pub 0).val origin cableCount cells entries desc gap).Image
      (readings m) entries (readings m'))
    (frame : (pub 0).val+112 ≤ origin) (stream : f.dst+bits.length ≤ origin)
    (before : (pub 0).val+112 ≤ deliveries) (copied : f.dst+bits.length ≤ deliveries)
    (apart : (pub 0).val+9 < f.dst ∨ f.dst+bits.length ≤ (pub 0).val+9) :
    BootPins pub f ext bits (Packing.Directory.ISA.publish m' (pub 0).val deliveries rows) := by
  have low (a : ℕ) (h : a < origin) : readings m' a = readings m a :=
    Packing.RoutingOutputs.private_before_ends place a (by dsimp [Packing.RoutingOutputs.bases]; omega)
  have prev := pins.below frame stream low
  apply prev.congr
  · intro k hk
    simp at hk
    exact Packing.CableTriples.published_outside m' _ _ _ _ (by omega) (.inl (by omega))
  · intro j
    exact Packing.CableTriples.published_outside m' _ _ _ _ (by omega) (.inl (by have := j.isLt; omega))
  · intro j
    have := j.isLt
    exact Packing.CableTriples.published_outside m' _ _ _ _ (by omega) (.inl (by omega))

/-- Decode any native arena operand from its actual joint extension. Geometry and the
secondary-header bootstrap override disjoint fields in the same 81-word literal. -/
theorem BootPins.arenaOperand (a : CubeArena.Layout) (old : Fin 81 → Word w)
    (fresh profile gates outputs width off ell : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits m)
    {k value : ℕ} (field : a.operand k = some value) (fit : value < 2^w) :
    frameField (readings pub) (readings m) k = value := by
  have clean : 31 ≤ k ∧ k ≤ 111 ∧ k ∉ [96,97,98,99,100,101,104,105,106,107,108] ∧
      k ∉ [59,60,61,63,109,110,111] := by
    unfold CubeArena.Layout.operand at field
    split at field <;> simp_all
  let j : Fin 81 := ⟨k-31,by omega⟩
  have shift : j.val+31 = k := by dsimp [j]; omega
  have addr : (pub 0).val+31+j.val = (pub 0).val+k := by omega
  have h := pins.extension j
  unfold jointFields at h
  rw [GeometryAdvice.Allocation.fields_other _ _ _ _ _ _ _ _ j (shift ▸ clean.2.2.1),
      pinFields_other _ _ _ _ _ _ _ _ j (shift ▸ clean.2.2.2),addr] at h
  have lit : (a.extension old j).val = value := by
    simp only [CubeArena.Layout.extension,Nat.add_comm 31 j.val,shift,field,Option.elim_some]
    exact Nat.mod_eq_of_lt fit
  exact (congrArg Fin.val h).trans lit


/-- The team budget scalar in primary word 31 comes from the original reference
packet. All three overlays preserve that first extension word. -/
theorem BootPins.budgetWord (a : CubeArena.Layout) (old : Fin 81 → Word w)
    (fresh profile gates outputs width off ell : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits m) :
    frameField (readings pub) (readings m) 31 = (old 0).val := by
  have resident := pins.extension 0
  unfold jointFields at resident
  rw [GeometryAdvice.Allocation.fields_other _ _ _ _ _ _ _ _ 0 (by decide),
    pinFields_other _ _ _ _ _ _ _ _ 0 (by decide),a.extension_other old 0 rfl] at resident
  exact congrArg Fin.val resident

/-- All resident fields and the copied stream below the header survive native power
installation, the secondary header stores, compact decoding and column totals. -/
theorem BootPins.powerHeader {m' : Memory w} (a : CubeArena.Layout) (pins : BootPins pub f ext bits m)
    (image : readings m' = powerHeaderImage a f.dst (readings m))
    (frame : (pub 0).val+112 ≤ a.header.header) (stream : f.dst+bits.length ≤ a.header.header) :
    BootPins pub f ext bits m' := by
  have ex := arenaExtents a
  have low : a.header.header ≤ a.header.packetBase := by unfold Inputs.packetBase; omega
  have p : a.packetEnd+8+a.h ≤ a.powerBase := ex.2.1
  apply pins.below frame stream
  intro addr haddr
  rw [image]
  unfold powerHeaderImage
  rw [headerImage_outside _ _ _ _ _ _ (.inl haddr)]
  simp [CubePowers.image,show ¬a.powerBase ≤ addr by have := ex.1; omega]

/-- Exact row operands, dense claims, and directional totals resulting from a successful
power-table and declaration run, relative to its actual starting memory. -/
def DecodedRows (a : CubeArena.Layout) (pub : Arg → ℕ) (saved : ℕ)
    (decl : Broadcast a.n a.header.d a.header.cap) (before : ℕ → ℕ) (z : NatState) : Prop :=
  let stat := a.header
  let dyn := stat.decoder saved
  z.mem = powerHeaderImage a saved before ∧ (rowLayout stat a.b a.h a.powerBase).Loaded a.n pub z.mem ∧
    z.mem stat.header = stat.header+13 ∧ z.mem (stat.header+1) = stat.header+13+stat.entries ∧
    z.mem (stat.header+5) = readCode (a.n+1) decl.1 ∧
    CubeLengths.StoredRows z.mem dyn.dense (fun pair j => readCode _ (decl.2 pair j)) ∧
    ∀ j : Fin (a.n+1), z.mem (dyn.totals+j.val) = ∑ pair, readCode _ (decl.2 pair j)

/-- Native clock for the powers, static header, compact decoder and aggregation. -/
def publicBootCost (a : CubeArena.Layout) (saved : ℕ) :=
  (16+5*(a.n+1))+(a.header.cost a.n (selectorWidth a.n a.K a.h)+
    (HeaderDecode.cost (a.header.decoder saved) + HeaderTotals.cost (a.n+1) (a.header.d*a.header.d)))

/-- Binary coordinate and row-field checks on a possibly malformed declaration. -/
def declarationInRange {n d cap : ℕ} (decl : Broadcast n d cap) : Prop :=
  readCode (n+1) decl.1 < n+1 ∧ ∀ pair j, readCode (cap+1) (decl.2 pair j) < cap+1

/-- Recover the public boot's frame and broadcast from the actual overlaid literal,
including the separately allocated power pointer in field 62. -/
theorem publicBoot_pinned (a : CubeArena.Layout) (old : Fin 81 → Word w)
    (fresh gates outputs width off ell : ℕ) (mac : TeamOpcode.Macros w 8) (r : Bank w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap) :
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    BootPins pub f (jointFields (a.extension old) fresh G.length gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw m →
    a.header = physical → (pub 0).val+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
    0 < a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
    TestRun pub mac (publicBoot a.n (selectorWidth a.n a.K a.h)) r m (publicBootCost a f.dst)
      (declarationInRange decl) (DecodedRows a (readings pub) f.dst decl (readings m)) := by
  intro raw physical pins eq frame stream alphabet blocks stride endRoom
  have axes : a.header.a = a.n+1 := congrArg Inputs.a eq
  have prof : a.header.profile = G.length := congrArg Inputs.profile eq
  have fit := staticFits_of_arena a w (pub 0).val frame alphabet stride endRoom
  have room := decoderFits_of_copy a.header w a.n (selectorWidth a.n a.K a.h) (pub 0).val f.dst
    G claims pad decl axes prof stream fit
  obtain ⟨block,labels⟩ := bootScalars_of_arena a w alphabet blocks endRoom
  have sumRoom := columnSum_room a w endRoom
  have geoFit : physical.Fits w a.n (selectorWidth a.n a.K a.h) (pub 0).val := eq ▸ fit
  have plen : G.length ≤ raw.length := by
    simp only [raw,TeamContraction.JointHeader.padded,TeamContraction.JointHeader.spelling,List.length_append,List.length_cons,List.length_replicate]; omega
  have bank : a.header.header < 2^w := by
    have b := fit.bank
    unfold Inputs.packetBase at b
    omega
  obtain ⟨loaded,bc⟩ := resident_inputs pub m (a.extension old) fresh G.length gates outputs width off ell
    a.header.d a.n a.header.blocks a.b a.h a.s pins.extension geoFit (by omega) block
  have powerFit : a.powerBase < 2^w := by have := (arenaExtents a).2.2; omega
  exact publicBoot_run pub mac r m a f.dst G claims pad decl (eq ▸ loaded) axes prof bc
    (pins.arenaOperand a old fresh G.length gates outputs width off ell rfl powerFit)
    pins.saved pins.copy frame stream alphabet endRoom labels fit room sumRoom

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0014b
section


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowLabelBoot
section
/-! # The native label, interval, powers and declaration prefix on the pinned cube

The memory entering the powers pass is the actual deterministic return of the
first two programs. Its low words still spell the copied broadcast and the
cube's physical scalar and address operands.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader


/-- The secondary header and its dense claims precede the public label scratch. -/
theorem header_le_publicBase (a : CubeArena.Layout) : a.header.header ≤ a.publicBase := by
  have bank : a.header.header ≤ a.header.packetBase := by unfold Inputs.packetBase; omega
  have endBank := (arenaExtents a).1
  have single : a.packetEnd+8+a.h = a.singleBank := rfl
  have bounds := a.separated
  omega

/-- Every returning label-and-interval trace preserves the low memory. In
particular the actual geometric cell count in frame word eleven survives. -/
theorem labelPrefix_preserved {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    {r out : Bank w} {m result : Memory w} {es : List (TeamRAM.Event w)}
    (fit : LabelPrefixFits (pub 0).val w (readings m))
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) r m es out result) :
    (∀ x < readings m ((pub 0).val+48), readings result x = readings m x) ∧
      readings result ((pub 0).val+11) = readings m ((pub 0).val+11) := by
  obtain ⟨_,_,_,actual,_,keep⟩ := labelPrefix_run pub mac r m fit
  obtain ⟨_,rfl,rfl⟩ := run.unique_of_deterministic (by decide) actual
  have start := fit.frame
  exact ⟨keep,keep _ (by omega)⟩

/-- Execute the label and directed-width programs and continue with the actual
power table and dense declaration. Every successful path sees the same selected
label memory and every rejected declaration has no such continuation. -/
theorem labelBoot_pinned {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ)
    (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap) :
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s
    let labelPass : Code := .seq LabelIndex.directoryProgram NativeIntervals.prepare
    let labelTicks := labelPrefixCost (pub 0).val (readings m)
    BootPins pub f ext raw m → a.header = physical →
    (pub 0).val+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
    0 < a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
    LabelPrefixFits (pub 0).val w (readings m) →
    ∃ tr mid selected, Runs pub mac labelPass r m tr mid selected ∧ traceCost tr ≤ labelTicks ∧
      (∀ x < a.publicBase, readings selected x = readings m x) ∧ BootPins pub f ext raw selected ∧
      TestRun pub mac (.block [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
        install a.n (selectorWidth a.n a.K a.h),HeaderDecode.program]) r m
        (labelTicks+publicBootCost a f.dst) (declarationInRange decl)
        (DecodedRows a (readings pub) f.dst decl (readings selected)) := by
  intro raw physical ext labelPass labelTicks pins eq frame stream alphabet blocks stride high fit
  have bounds := a.separated
  have pubRoom : a.publicBase < 2^w := by omega
  have lab : readings m ((pub 0).val+48) = a.publicBase :=
    pins.arenaOperand a old fresh G.length gates outputs width off ell rfl pubRoom
  obtain ⟨es,t,mt,prefixRun,clock,kept⟩ := labelPrefix_run pub mac r m fit
  have low (x : ℕ) (hx : x < a.publicBase) : readings mt x = readings m x := kept x (lab ▸ hx)
  have start := header_le_publicBase a
  have middle := pins.below (frame.trans start) (stream.trans start) low
  have boot := publicBoot_pinned a old fresh gates outputs width off ell mac t G claims pad decl
    middle eq frame stream alphabet blocks stride high
  refine ⟨es,t,mt,prefixRun,clock,low,middle,⟨?_,?_⟩⟩
  · intro valid
    obtain ⟨fs,u,mu,execute,ticks,rows⟩ := boot.complete valid
    exact ⟨es++fs,u,mu,seq_assoc.mpr (prefixRun.seq execute),
      (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add clock ticks),rows⟩
  · intro fs u mu execute
    have joined : Runs pub mac (.seq labelPass (publicBoot a.n (selectorWidth a.n a.K a.h))) r m fs u mu :=
      seq_assoc.mp execute
    cases joined with
    | atom ha _ _ => cases ha
    | seq rp rb =>
      obtain ⟨_,rfl,rfl⟩ := rp.unique_of_deterministic (show labelPass.deterministic=true by decide) prefixRun
      exact boot.sound rb

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowBootMinimum
section
/-! # Native least-coordinate check on the physical public declaration

The six secondary words read by the minimum program come from the actual
powers and header image. Its comparisons use the column sums of the received
words, with strict inequality for every earlier coordinate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally CubeHeaderInstall

/-- Every claimed count on any returning range check fits the public cap. -/
theorem declarationInRange.row_le {n d cap : ℕ} {decl : Broadcast n d cap}
    (test : declarationInRange decl) (p : Sym2 (Fin d)) (j : Fin (n+1)) :
    readCode (cap+1) (decl.2 p j) ≤ cap := Nat.le_of_lt_succ (test.2 p j)

/-- The claimed coordinate equals the first minimizer of the actual declared column sums. -/
def declaredMinimum {n d cap : ℕ} (decl : Broadcast n d cap) : Prop :=
  readCode (n+1) decl.1 = (firstMinimum (fun j => ∑ p, readCode (cap+1) (decl.2 p j))).val

/-- Clock of the native least-coordinate verifier for a cube of dimension `n+1`. -/
def minimumCost (n : ℕ) :=
  CubeLengths.minSetup.slots+CubeLengths.pivot.slots+(n+1)*(CubeLengths.minBody.slots+1)+2

/-- All six words addressed by the minimum verifier, including the raw chosen coordinate. -/
theorem DecodedRows.minimumLayout (a : CubeArena.Layout) (p : Arg → ℕ) (saved : ℕ)
    (decl : Broadcast a.n a.header.d a.header.cap) (before : ℕ → ℕ) (z : NatState)
    (decoded : DecodedRows a p saved decl before z) (axes : a.header.a = a.n+1) :
    CubeLengths.layout p z.mem =
      ⟨a.header.header+13,a.header.header+13+a.header.entries,a.header.entries,
       a.header.header+13+2*a.header.entries,a.n+1,readCode (a.n+1) decl.1⟩ := by
  obtain ⟨image,loaded,actual,claimed,index,_⟩ := decoded
  have entry (j : ℕ) (hj : j < 13) (hk : j ≠ 5) :
      z.mem (a.header.header+j) = a.header.value a.n (selectorWidth a.n a.K a.h) j := by
    rw [image,powerHeaderImage,headerImage_field _ _ _ _ _ _ hj hk]
  have header : frameField p z.mem 63 = a.header.header := loaded.header
  simp only [CubeLengths.layout,header,Nat.add_zero]
  rw [actual,claimed,entry 2 (by decide) (by decide),
    entry 3 (by decide) (by decide),entry 4 (by decide) (by decide),index]
  simp only [Inputs.value,axes]

/-- The sixth instruction of public scheduling tests precisely the claimed first
minimum, preserving the entire decoded declaration and all addresses. -/
theorem DecodedRows.minimum_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (a : CubeArena.Layout) (saved : ℕ) (decl : Broadcast a.n a.header.d a.header.cap)
    (before : ℕ → ℕ) (r : Bank w) (m : Memory w)
    (decoded : DecodedRows a (readings pub) saved decl before (.ofWords r m))
    (axes : a.header.a = a.n+1) (primary : (pub 0).val+112 ≤ a.header.header) (room : a.stop < 2^w) :
    TestRun pub mac CubeLengths.minimum r m (minimumCost a.n) (declaredMinimum decl)
      (CubeLengths.Kept (readings r) (readings m)) := by
  let l := CubeLengths.layout (readings pub) (readings m)
  have fields : l = _ := decoded.minimumLayout a (readings pub) saved decl before _ axes
  have dim : l.coordinates = a.n+1 := congrArg CubeLengths.Layout.coordinates fields
  have sums : l.totals = (a.header.decoder saved).totals := congrArg CubeLengths.Layout.totals fields
  have choose : l.chosen = readCode (a.n+1) decl.1 := congrArg CubeLengths.Layout.chosen fields
  have bank := (arenaExtents a).1
  have tail := (arenaExtents a).2.1
  have stop := (arenaExtents a).2.2
  change a.packetEnd+8+a.h ≤ a.powerBase at tail
  change a.header.header+13+2*a.header.entries+a.header.a ≤ a.packetEnd at bank
  have head : frameField (readings pub) (readings m) 63 = a.header.header := decoded.2.1.header
  have fit : CubeLengths.Fits w (readings pub) (readings m) := by
    refine ⟨by change (pub 0).val+63 < _; omega,by rw [head]; omega,?_,?_,?_⟩
    · change l.actual+l.entries ≤ _
      rw [fields]; dsimp only; omega
    · change l.claimed+l.entries ≤ _
      rw [fields]; dsimp only; omega
    · change l.totals+l.coordinates ≤ _
      rw [fields]; dsimp only; omega
  have actual : (fun j : Fin (a.n+1) => readings m (l.totals+j.val)) =
      fun j => ∑ p, readCode (a.header.cap+1) (decl.2 p j) := by
    funext j
    rw [sums]
    exact decoded.2.2.2.2.2.2 j
  apply (CubeLengths.minimum_run (mac := mac) r m fit).mono
  · change _+l.coordinates*_+2 ≤ _
    rw [dim]
    exact le_rfl
  · change CubeLengths.Least l _ ↔ _
    rw [CubeLengths.least_iff_first _ _ dim,choose,actual]
    rfl
  · exact fun _ h => h

/-- Both native public tests succeed on the canonical coordinate and local rows of
every physical selector tuple. -/
theorem broadcast_passes_minimum {n d blocks h K : ℕ} (b s : ℕ)
    (select : Packet n d blocks → Selector n K h) :
    declarationInRange (broadcast b s select) ∧ declaredMinimum (broadcast b s select) := by
  let decl := broadcast b s select
  have checked : passesBroadcast b s select decl := (passesBroadcast_iff b s select decl).mpr rfl
  obtain ⟨i,code,correct⟩ := checked
  let D : LengthDeclaration n d := (i,fun p j => readCode _ (decl.2 p j))
  have rows : passesLengths b s select D := correct
  have bounds (p : Sym2 (Fin d)) (j : Fin (n+1)) : D.2 p j ≤ declarationCap n d blocks b h s :=
    (declared_entry_le b s select D rows p j).trans (cutWidth_le_cap b s select j)
  exact ⟨⟨code.trans_lt i.isLt,fun p j => Nat.lt_succ_of_le (bounds p j)⟩,code.trans (congrArg Fin.val rows.2)⟩

/-- Append the minimum instruction at its real block boundary. Both tests reflect
exactly the raw fields, and the returned memory still has the complete decoded row image. -/
theorem append_minimum {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (a : CubeArena.Layout) (saved : ℕ) (decl : Broadcast a.n a.header.d a.header.cap)
    (before : ℕ → ℕ) (r : Bank w) (m : Memory w) (front : List Code) (cost : ℕ) (valid : Prop)
    (started : TestRun pub mac (.block front) r m cost valid (DecodedRows a (readings pub) saved decl before))
    (nonempty : front ≠ []) (axes : a.header.a = a.n+1) (primary : (pub 0).val+112 ≤ a.header.header)
    (room : a.stop < 2^w) :
    TestRun pub mac (.block (front++[CubeLengths.minimum])) r m (cost+minimumCost a.n)
      (valid ∧ declaredMinimum decl) (DecodedRows a (readings pub) saved decl before) := by
  have run := started.seq (b := CubeLengths.minimum) (cb := minimumCost a.n) (ob := declaredMinimum decl)
    (Q := DecodedRows a (readings pub) saved decl before) (fun t mt d => by
      apply (d.minimum_run pub mac a saved decl before t mt axes primary room).mono le_rfl Iff.rfl
      intro z kept
      change DecodedRows a (readings pub) saved decl before ⟨z.reg,z.mem⟩
      rw [kept.1]
      exact d)
  refine ⟨?_,fun h => run.sound ((Runs.block_append_iff nonempty (List.cons_ne_nil _ _)).mp h)⟩
  intro good
  obtain ⟨es,t,mt,path,clock,h⟩ := run.complete good
  exact ⟨es,t,mt,(Runs.block_append_iff nonempty (List.cons_ne_nil _ _)).mpr path,clock,h⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowGroupLayout
section
/-! # Public histogram and assignment arrays in the physical cube arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Tally

/-- Read the histogram on the physical product labels, incoming demands, and decoded dense rows. -/
def weightLayout (a : CubeArena.Layout) (frame axis : ℕ) : GroupWeights.Layout :=
  ⟨frame,a.header.header,a.header.d,a.n+1,axis,a.header.header+13+a.header.entries,
    a.header.volume a.n (selectorWidth a.n a.K a.h),a.groupWeights,a.cells,a.publicBase,
    a.demands,a.powerBase,a.alphabet,a.h*a.b,a.header.blocks⟩

/-- The group histogram, team totals, and ownership table share the length-only arena. -/
def teamLayout (a : CubeArena.Layout) (r : ℕ) : TeamNative.Layout :=
  ⟨r,a.header.d,a.groupWeights,a.teamTotals,a.ownerBase⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowLabelArena
section
/-! # The label and interval passes in the pinned cube arena

The incoming sparse tables determine the actual cable, delivery and cell counts.
The arena supplies the remaining nine words of the chooser and interval frame
through the jointly overlaid processor literal. A single high-water bound covers
all of these words and both scratch spans.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube VPVNP.BurstRAM CubeHeaderInstall

/-- The chooser's contiguous scratch chain ends below the power table. -/
theorem label_arena_order (a : CubeArena.Layout) :
    a.header.header ≤ a.publicBase ∧ a.publicBase ≤ a.heads ∧ a.heads ≤ a.nodes ∧
    a.nodes ≤ a.demands ∧ a.demands ≤ a.cableMean ∧ a.cableMean ≤ a.dataMean ∧
    a.dataMean ≤ a.widthBase ∧ a.alphabet ≤ a.widthBase ∧ a.widthBase ≤ a.ordinalBase ∧
    a.ordinalBase ≤ a.powerBase := by
  have first := (arenaExtents a).1
  unfold Inputs.packetBase at first
  dsimp only [CubeArena.Layout.publicBase,CubeArena.Layout.vertexBase,CubeArena.Layout.singleBank,
    CubeArena.Layout.heads,CubeArena.Layout.nodes,CubeArena.Layout.demands,CubeArena.Layout.cableMean,
    CubeArena.Layout.dataMean,CubeArena.Layout.widthBase,CubeArena.Layout.ordinalBase,CubeArena.Layout.powerBase]
  omega

/-- Recover the chooser and directed-interval room from the physical pin vector
and the counts in the published sparse frame. The only content-dependent bounds
are on the incoming sparse row names and their total encoded width. -/
theorem BootPins.labelPrefixFits {w : ℕ} {pub : Arg → Word w} {f : BroadcastFrame}
    {bits : List Bool} {m : Memory w} (a : CubeArena.Layout) (old : Fin 81 → Word w)
    (fresh profile gates outputs width off ell : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits m) :
    let base := (pub 0).val
    let before := readings m
    let t := LabelIndex.layout base before
    LabelIndex.Endpoints t before → t.cableCount = a.cables → t.cells = a.cells →
    t.cables+t.cableCount*3 ≤ a.publicBase → t.deliveries+t.deliveryCount*7 ≤ a.publicBase →
    base+58 < a.header.header → 0 < a.header.d → a.stop < 2^w →
    LabelIndex.wordEnvelope a.alphabet (LabelIndex.inputWidth t before) < 2^w →
    LabelPrefixFits base w before := by
  intro base before t ep count cells cab del frame positive top env
  obtain ⟨header,labels,heads,nodes,demand,cable,data,alphabet,widths,ordinals⟩ := label_arena_order a
  have endPower := (arenaExtents a).2.2
  have field (k v : ℕ) (eq : a.operand k = some v) (le : v ≤ a.powerBase) : before (base+k) = v :=
    pins.arenaOperand a old fresh profile gates outputs width off ell eq (by omega)
  have p48 := field 48 _ (show a.operand 48 = some a.publicBase from rfl) (by omega)
  have p49 : t.heads = a.heads := field 49 _ rfl (by omega)
  have p50 : t.nodes = a.nodes := field 50 _ rfl (by omega)
  have p51 : t.data = a.demands := field 51 _ rfl (by omega)
  have p52 : t.cableMean = a.cableMean := field 52 _ rfl (by omega)
  have p53 : t.dataMean = a.dataMean := field 53 _ rfl (by omega)
  have p56 : t.labels = a.alphabet := field 56 _ rfl (by omega)
  have p57 : before (base+57) = a.widthBase := field 57 _ rfl (by omega)
  have p58 : before (base+58) = a.ordinalBase := field 58 _ rfl (by omega)
  have alloc : LabelIndex.Allocated t := by
    refine ⟨by omega,by omega,?_,?_,?_,?_⟩
    · rw [p49,cells,p50]; rfl
    · rw [p50,count,p51,Nat.mul_comm a.cables 8]; rfl
    · rw [p51,cells,p52]; rfl
    · rw [p52,p56,p53,← pow_two]; rfl
  refine ⟨ep,alloc,p56 ▸ pow_pos positive _,?_,?_,?_,?_,by change LabelIndex.wordEnvelope t.labels _ < _; rwa [p56],?_,?_,?_⟩
  · rwa [p48]
  · rw [p48]; omega
  · change before (base+48)+t.cells ≤ t.heads
    rw [p48,cells,p49]; rfl
  · change t.dataMean+t.labels ≤ 2^w
    rw [p53,p56]; exact (show a.widthBase ≤ 2^w by omega)
  · change before (base+48)+t.cells ≤ before (base+57)
    rw [p48,p57,cells]; exact (show a.heads ≤ a.widthBase by omega)
  · change before (base+57)+t.labels^2 ≤ before (base+58)
    rw [p57,p56,p58]; rfl
  · change before (base+58)+t.cableCount ≤ 2^w
    rw [p58,count]; exact (show a.powerBase ≤ 2^w by omega)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowGroupRoom
section
/-! # Address and word bounds of the native histogram and team assignment

The histogram writes above both its claimed-row input and the data returned by
the label chooser. Each team's total and each group's owner occupy their own
intervals above the histogram. The aggregate scaled load bounds all histogram
words before the allocator runs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube Finset

private theorem groupIntervals (a : CubeArena.Layout) :
    a.header.packetBase ≤ a.publicBase ∧ a.publicBase+a.cells ≤ a.demands ∧
    a.demands+a.cells ≤ a.powerBase ∧ 2*a.alphabet ≤ a.powerBase ∧ a.pairDirectory ≤ a.stop := by
  have header := (arenaExtents a).1
  have ⟨raw,single,vertex,_,_,_⟩ := a.separated
  have twice := Nat.le_self_pow (by decide : 2 ≠ 0) a.alphabet
  refine ⟨by omega,?_,?_,?_,?_⟩
  · unfold CubeArena.Layout.demands CubeArena.Layout.nodes CubeArena.Layout.heads
    omega
  · unfold CubeArena.Layout.powerBase CubeArena.Layout.ordinalBase CubeArena.Layout.widthBase
      CubeArena.Layout.dataMean CubeArena.Layout.cableMean
    omega
  · unfold CubeArena.Layout.powerBase CubeArena.Layout.ordinalBase CubeArena.Layout.widthBase
    omega
  · unfold CubeArena.Layout.stop CubeArena.Layout.cellBank CubeArena.Layout.pairBase TableLayout.reserveEnd
      CubeArena.Layout.records CubeArena.Layout.hostDirectory
    omega

private theorem groupPointers (a : CubeArena.Layout) :
    a.powerBase+(a.n+1) = a.groupWeights ∧ a.groupWeights+a.header.d = a.teamTotals ∧
    a.teamTotals+a.teams = a.ownerBase ∧ a.ownerBase+a.header.d = a.pairDirectory :=
  ⟨rfl,rfl,rfl,rfl⟩

private theorem row_before_public (a : CubeArena.Layout) (frame axis s t : ℕ)
    (axes : a.header.a = a.n+1) (valid : axis < a.n+1) (hs : s < a.header.d) (ht : t < a.header.d) :
    (weightLayout a frame axis).rowAddr s t < a.publicBase := by
  have minLt := (min_le_left s t).trans_lt hs
  have maxLt := max_lt hs ht
  have row : min s t*a.header.d+max s t < a.header.d*a.header.d := by
    have step := Nat.mul_le_mul_right a.header.d minLt
    rw [Nat.succ_mul] at step
    omega
  have cell := Nat.mul_le_mul_right (a.n+1) row
  rw [Nat.succ_mul] at cell
  have head := (groupIntervals a).1
  unfold CubeHeaderInstall.Inputs.packetBase at head
  have count : a.header.entries = a.header.d*a.header.d*(a.n+1) := by simp [CubeHeaderInstall.Inputs.entries,axes]
  change a.header.header+13+a.header.entries+(min s t*a.header.d+max s t)*(a.n+1)+axis < a.publicBase
  omega

/-- The checked aggregate histogram bounds every intermediate group sum.
The compact rows, chosen labels, and incoming demands all precede the histogram. -/
theorem weightFits_of_arena (a : CubeArena.Layout) (w frame axis : ℕ) (mem : ℕ → ℕ)
    (axes : a.header.a = a.n+1) (alphabet : 0 < a.header.d) (valid : axis < a.n+1)
    (high : a.stop < 2^w)
    (mass : ∑ i ∈ range a.header.d, (weightLayout a frame axis).weight mem i < 2^w) :
    (weightLayout a frame axis).Fits w mem := by
  let l := weightLayout a frame axis
  obtain ⟨head,labels,data,_,stop⟩ := groupIntervals a
  obtain ⟨powers,weights,totals,owners⟩ := groupPointers a
  have square : a.header.d*a.header.d ≤ a.header.entries := by
    change _ ≤ a.header.d*a.header.d*a.header.a
    apply Nat.le_mul_of_pos_right
    omega
  have hdr : a.header.entries ≤ a.header.packetBase := by unfold CubeHeaderInstall.Inputs.packetBase; omega
  refine ⟨alphabet,by change a.header.d*a.header.d < 2^w; omega,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro s hs
    change s < a.header.d at hs
    change a.groupWeights+s < 2^w
    omega
  · intro s hs t ht
    exact (row_before_public a frame axis s t axes valid hs ht).trans (by omega)
  · intro c hc
    change c < a.cells at hc
    change a.publicBase+c < 2^w
    omega
  · intro c hc
    change c < a.cells at hc
    change a.demands+c < 2^w
    omega
  · intro s hs t ht u _
    have row := row_before_public a frame axis s t axes valid hs ht
    change (weightLayout a frame axis).rowAddr s t ≠ a.groupWeights+u
    omega
  · intro c hc u _
    change c < a.cells at hc
    change a.publicBase+c ≠ a.groupWeights+u
    omega
  · intro c hc u _
    change c < a.cells at hc
    change a.demands+c ≠ a.groupWeights+u
    omega
  · intro s hs
    exact (single_le_sum (f := l.weight mem) (fun _ _ => Nat.zero_le _) (mem_range.mpr hs)).trans_lt mass

/-- Frame reads, the power lookup at the selected axis, and twice the label
alphabet all fit; the histogram bounds the remaining intermediate products. -/
theorem weightSetup_of_arena (a : CubeArena.Layout) (w frame axis : ℕ) (mem : ℕ → ℕ)
    (primary : frame+112 ≤ a.header.header) (valid : axis < a.n+1) (high : a.stop < 2^w)
    (million : 1000000 < 2^w) (fit : (weightLayout a frame axis).Fits w mem) :
    (weightLayout a frame axis).SetupRoom w := by
  obtain ⟨head,labels,data,twice,stop⟩ := groupIntervals a
  obtain ⟨powers,weights,totals,owners⟩ := groupPointers a
  have hHead : a.header.header+13 ≤ a.header.packetBase := by unfold CubeHeaderInstall.Inputs.packetBase; omega
  apply GroupWeights.Layout.setupRoom_of_fits fit rfl (Nat.succ_pos _)
  · change frame+75 < 2^w
    omega
  · change a.header.header+7 < 2^w
    omega
  · change a.powerBase+axis < 2^w
    omega
  · exact million
  · change 2*a.alphabet < 2^w
    omega

/-- The native assignment's two writable intervals are disjoint and follow
the exact range of input group words. -/
theorem teamAllocated_of_arena (a : CubeArena.Layout) (w r : ℕ)
    (teams : a.teams = r+1) (high : a.stop < 2^w) : (teamLayout a r).Allocated w := by
  have stop := (groupIntervals a).2.2.2.2
  obtain ⟨_,weights,totals,owners⟩ := groupPointers a
  constructor <;> dsimp only [teamLayout] <;> intros <;> (try have hj := (‹Fin (r+1)›).isLt) <;> omega

/-- The fixed scale constant and the scaled volume fit before either capacity
division. All team total addresses come from the actual allocated table. -/
theorem budgetFits_of_arena (a : CubeArena.Layout) (w frame r X : ℕ)
    (teams : a.teams = r+1) (primary : frame+112 ≤ a.header.header) (high : a.stop < 2^w)
    (million : 1000000 < 2^w) (scaled : 1000000*X*(r+1) < 2^w) :
    (⟨r+1,X,a.teamTotals⟩ : TeamBudget.Layout).Fits frame w := by
  have head := (groupIntervals a).1
  have below := a.separated
  have ext := (groupIntervals a).2.2.2.2
  have hh : a.header.header ≤ a.header.packetBase := by unfold CubeHeaderInstall.Inputs.packetBase; omega
  obtain ⟨_,weights,totals,owners⟩ := groupPointers a
  refine ⟨?_,million,(Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans_lt scaled,scaled,?_⟩
  · have pub := below.2.2.2.1
    have pair := below.2.2.2.2.1
    have endCell := below.2.2.2.2.2
    omega
  · intro i hi
    change i < r+1 at hi
    change a.teamTotals+i < 2^w
    omega

/-- The full primary frame survives all group-weight, team-total, and owner
stores, including the frame fields subsequently read by the guard. -/
theorem groupFrame_before (a : CubeArena.Layout) (frame : ℕ) (primary : frame+112 ≤ a.header.header) :
    frame+112 ≤ a.groupWeights ∧ frame+112 ≤ a.teamTotals ∧ frame+112 ≤ a.ownerBase := by
  obtain ⟨head,labels,data,_,_⟩ := groupIntervals a
  obtain ⟨powers,weights,totals,_⟩ := groupPointers a
  unfold CubeHeaderInstall.Inputs.packetBase at head
  omega

/-- Every addressed primary field lies outside all three scheduling arrays. -/
theorem groupFrame_ne (a : CubeArena.Layout) (frame : ℕ) (primary : frame+112 ≤ a.header.header)
    (k : ℕ) (hk : k < 112) :
    (∀ i, frame+k ≠ a.groupWeights+i) ∧ (∀ j, frame+k ≠ a.teamTotals+j) ∧
      (∀ i, frame+k ≠ a.ownerBase+i) := by
  obtain ⟨hw,ht,ho⟩ := groupFrame_before a frame primary
  exact ⟨fun i => by omega, fun j => by omega, fun i => by omega⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowGroupRawRoom
section
/-! # Histogram bounds before the physical row checks

Every ordered symbol pair can charge at most one group, and every delivery
charges exactly one group. These facts give a uniform upper bound for all
in-range declaration streams, including those rejected by the later row checks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Finset

private theorem rowCharge_sum_le (l : Layout) (mem : ℕ → ℕ) (cap q : ℕ)
    (positive : 0 < l.groups) (hq : q < l.groups*l.groups)
    (row : ∀ s < l.groups, ∀ t < l.groups, mem (l.rowAddr s t) ≤ cap) :
    ∑ s ∈ range l.groups, l.rowCharge mem q s ≤ cap+l.selectors := by
  have hs := (Nat.div_lt_iff_lt_mul positive).mpr hq
  have ht := Nat.mod_lt q positive
  rw [sum_eq_single_of_mem (q/l.groups) (mem_range.mpr hs)]
  · unfold Layout.rowCharge
    split
    · exact Nat.add_le_add_right (row _ hs _ ht) _
    · exact Nat.zero_le _
  · intro s _ diff
    simp [Layout.rowCharge,Ne.symm diff]

private theorem dataCharge_sum (l : Layout) (mem : ℕ → ℕ) (c : ℕ) (positive : 0 < l.groups) :
    ∑ s ∈ range l.groups, l.dataCharge mem c s = mem (l.demands+c) := by
  have pos : l.symbol mem c < l.groups := Nat.mod_lt _ positive
  rw [sum_eq_single_of_mem (l.symbol mem c) (mem_range.mpr pos)]
  · simp [Layout.dataCharge]
  · intro s _ diff
    simp [Layout.dataCharge,Ne.symm diff]

/-- A legal but incorrect declaration can change each incident row word by at
most the cap. It cannot duplicate a cell's incoming demand across groups. -/
theorem histogram_mass_le (l : Layout) (mem : ℕ → ℕ) (cap : ℕ)
    (positive : 0 < l.groups) (row : ∀ s < l.groups, ∀ t < l.groups, mem (l.rowAddr s t) ≤ cap) :
    ∑ s ∈ range l.groups, l.weight mem s ≤
      1000000*(l.groups*l.groups*(cap+l.selectors) + ∑ c ∈ range l.cells, mem (l.demands+c)) + l.groups*l.raw := by
  have shared : ∑ s ∈ range l.groups, l.sharedTotal mem (l.groups*l.groups) s ≤
      l.groups*l.groups*(cap+l.selectors) := by
    unfold Layout.sharedTotal
    rw [sum_comm]
    simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_id] using
      (sum_le_sum (fun q hq => rowCharge_sum_le l mem cap q positive (mem_range.mp hq) row))
  have data : ∑ s ∈ range l.groups, l.dataTotal mem l.cells s = ∑ c ∈ range l.cells, mem (l.demands+c) := by
    unfold Layout.dataTotal
    rw [sum_comm]
    exact sum_congr rfl (fun c _ => dataCharge_sum l mem c positive)
  simp only [Layout.weight,TeamNative.scaledWeight,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_id,data]
  omega

end Cube.GroupWeights

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Physical Finset

/-- The actual accepted bit decoder places in-range row values at the exact
addresses used by the histogram's sorted-pair reads. -/
theorem histogramRow_le (a : CubeArena.Layout) (pub : Arg → ℕ) (saved frame axis : ℕ)
    (decl : Broadcast a.n a.header.d a.header.cap) (before : ℕ → ℕ) (z : NatState)
    (decoded : DecodedRows a pub saved decl before z) (rangeOk : declarationInRange decl)
    (valid : axis < a.n+1) (s : ℕ) (hs : s < a.header.d) (t : ℕ) (ht : t < a.header.d) :
    z.mem ((weightLayout a frame axis).rowAddr s t) ≤ a.header.cap := by
  let i : Fin (a.n+1) := ⟨axis,valid⟩
  let u : Fin a.header.d := ⟨min s t,(min_le_left s t).trans_lt hs⟩
  let v : Fin a.header.d := ⟨max s t,max_lt hs ht⟩
  have order : u ≤ v := (min_le_left s t).trans (le_max_left s t)
  have rows := decoded.2.2.2.2.2.1 u v i
  rw [CubeLengths.entryOrder_val,ite_eq_left order] at rows
  have word := rangeOk.2 (Sym2.mk u v) i
  have eq : z.mem ((weightLayout a frame axis).rowAddr s t) = readCode (a.header.cap+1) (decl.2 (Sym2.mk u v) i) := by
    simpa only [weightLayout,GroupWeights.Layout.rowAddr,CubeHeaderInstall.Inputs.decoder,u,v,i,Nat.add_assoc] using rows
  omega

/-- The reserved pair views dominate every in-range row and selector word.
The two raw endpoints of an ordered wire contribute to at most two groups.
Consequently the full histogram fits a fixed multiple of the actual allocation
plus its incoming demand, independent of the correctness of the claimed lengths. -/
theorem rawHistogram_le (a : CubeArena.Layout) (pub : Arg → ℕ) (saved frame axis : ℕ)
    (decl : Broadcast a.n a.header.d a.header.cap) (before : ℕ → ℕ) (z : NatState)
    (decoded : DecodedRows a pub saved decl before z) (rangeOk : declarationInRange decl)
    (valid : axis < a.n+1) (positive : 0 < a.header.d) :
    ∑ s ∈ range a.header.d, (weightLayout a frame axis).weight z.mem s ≤
      1000000*(a.stop+∑ c ∈ range a.cells, z.mem (a.demands+c)) + 2*a.stop := by
  let l := weightLayout a frame axis
  have sum := GroupWeights.histogram_mass_le l z.mem a.header.cap positive
    (histogramRow_le a pub saved frame axis decl before z decoded rangeOk valid)
  have ⟨_,_,vertex,publicLe,views,endCell⟩ := a.separated
  have stride : a.header.cap+l.selectors ≤ a.pairStride := by
    unfold CubeArena.Layout.pairStride
    dsimp only [l,weightLayout]
    omega
  have shared := Nat.mul_le_mul_left (a.header.d*a.header.d) stride
  rw [pow_two] at views
  have bound : a.header.d*a.header.d*(a.header.cap+l.selectors) ≤ a.stop := by omega
  let bc := a.header.blocks*(a.h*a.b)
  let q := a.alphabet/a.header.d
  have first : a.header.d*q ≤ a.alphabet := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self ..
  have raw : a.header.d*l.raw ≤ 2*a.stop := calc
    _ = bc*((a.header.d*q)*(2*a.alphabet-q)) := by
      dsimp only [l,weightLayout,GroupWeights.Layout.raw,bc,q]
      ring
    _ ≤ bc*(a.alphabet*(2*a.alphabet)) :=
      Nat.mul_le_mul_left bc (Nat.mul_le_mul first (Nat.sub_le ..))
    _ = 2*(a.alphabet^2*bc) := by ring
    _ ≤ 2*a.stop := by
      have reserve : a.alphabet^2*bc ≤ a.vertexBase := Nat.le_add_left ..
      exact Nat.mul_le_mul_left 2 (by omega)
  change _ ≤ 1000000*(a.header.d*a.header.d*(a.header.cap+l.selectors)+
    ∑ c ∈ range a.cells, z.mem (a.demands+c)) + a.header.d*l.raw at sum
  exact sum.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right bound _)) raw)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P053
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.ShortenEpochRoundReplay
section


/-!
# Replaying the per-tile bound with arbitrary actual input records

Attach each original record field separately at its particular flat leaf.
The measured program operates on precisely these fields and installs each
histogram's sewn records. Its stage factors are those of the originally
selected steps, multiplied by the fixed fan-in.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
  {states : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
  {e : PaidIdentity K D m} (F : Program (B := B) e view)

/-- Install the indicated input priors and payloads individually at all original flat leaves. -/
def trackedLeaves {L δ : ℝ} {hδ : 0 < δ} (flat : Fin (k^b) → states 0)
    (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ) (input : ∀ i, RecordData (sites i).pack.layout) :
    Fin (k^b) → Tracked view 0 := fun i => ⟨flat i,(sites i).installedData (input i)⟩

set_option maxHeartbeats 2000000 in
/-- Both per-tile record assertions on the same physical histograms, with the per-stage
hypothesis exactly the record certificate supplied by the chosen program. -/
theorem replayed_record_bounds (direct : F.Direct) (hk : 0 < k) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.step i c).RecordFactor e (C i)) {d : ℕ} {L δ A Cout : ℝ} {H : ℕ} {hδ : 0 < δ}
    (flat : Fin (k^b) → states 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (input : ∀ i, RecordData (sites i).pack.layout) (ex : Bool) (M : ℕ)
    (hM : ∀ i t, localRecords (sites i).pack.layout ex (input i).prior (input i).payload
      (fun v => reduceMove (depth 0) ((sites i).routes.origin v) = t) ≤ M) :
    let G := F.withRecords direct
    let leaf := trackedLeaves flat sites input
    let factor := epochRecordFactor I L δ (fun j => C j*k) H
    ∀ (out : ∀ i : G.Hist leaf, SiteOutput (G.terminal leaf i) d L A Cout H),
      (∀ j ≤ b, ∀ z : (G.system.layer j).Name, G.system.fromInputs (fun x => x ∈ Set.range leaf) j z →
        RecordsWithin (G.executed j z) (F.historyRecords direct j z) ex (factor*(1+M))) ∧
      ∀ i : G.Hist leaf,
        let z := (G.system.histories b le_rfl (leavesEquiv k (Tracked view 0) b leaf)).term i
        let r := F.historyRecords direct b z
        ∀ t, 1+localRecords (flattenPack b (G.terminal leaf i).pack).layout ex r.prior r.payload
          (fun v => reduceMove d ((out i).routes.flatten.origin v) = t) ≤ factor*(1+M) := by
  intro G leaf factor out
  apply epoch_record_bounds G leaf sites input (F.historyRecords direct) _ ex M hM (fun j => C j*k) _ out
  · intro i
    rfl
  · exact F.historyRecords_step direct hk C cert ex

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0311x13
section


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundRecordEquiv
section
/-!
# Exact agreement of physical and record-carrying histograms

The original and decorated programs have one-to-one public histograms.
At each node the child correspondence merely transports the selector index
through equality of the actual child tuple. Consequently the original and
decorated physical layouts agree on the corresponding history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Packing BorderVNP.Epoch.Round
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] {bits : P → ℕ}
  {states : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
  {e : PaidIdentity K D m} (F : Program (B := B) e view) (direct : F.Direct)

/-- Original and record-carrying histories with the exact same underlying state. -/
structure RecordMatch (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → states 0)
    (tracked : Fin (k^n) → Tracked view 0) where
  /-- A bijection of the attained joint profile choices. -/
  index : (F.system.histories n hn (leavesEquiv k _ n flat)).Index ≃
    ((F.withRecords direct).system.histories n hn (leavesEquiv k _ n tracked)).Index
  /-- Forgetting the carried records recovers the same physical state. -/
  stored : ∀ i, (((F.withRecords direct).system.layer n).state
    (((F.withRecords direct).system.histories n hn (leavesEquiv k _ n tracked)).term (index i))).1 =
    (F.system.layer n).state ((F.system.histories n hn (leavesEquiv k _ n flat)).term i)

theorem advance_cast (i : Fin b) {c u : Fin k → states i.val} (h : c = u)
    (q : (F.step i c).Index e) :
    F.advance i u ((Equiv.cast (congrArg (fun a => (F.step i a).Index e) h)) q) = F.advance i c q := by
  cases h; rfl

set_option maxHeartbeats 2500000 in
/-- Bijection from the given flat input tuple's actual histogram tree to the same histogram
tree with record fields carried separately at each input occurrence. -/
noncomputable def matchRecords : ∀ (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → states 0)
    (tracked : Fin (k^n) → Tracked view 0), (∀ i, (tracked i).1 = flat i) → F.RecordMatch direct n hn flat tracked
  | 0, _, flat, tracked, h => ⟨Equiv.refl _,fun _ => h 0⟩
  | n+1, hn, flat, tracked, h => by
    let j : Fin b := ⟨n,by omega⟩
    let G := F.withRecords direct
    let old (i : Fin k) := F.system.histories n (by omega)
      (leavesEquiv k _ n (fun x => flat (copyIndex k n (i,x))))
    let fresh (i : Fin k) := G.system.histories n (by omega)
      (leavesEquiv k _ n (fun x => tracked (copyIndex k n (i,x))))
    let sub (i : Fin k) := matchRecords n (by omega) (fun x => flat (copyIndex k n (i,x)))
      (fun x => tracked (copyIndex k n (i,x))) (fun x => h _)
    let tuple : (∀ i, (old i).Index) ≃ (∀ i, (fresh i).Index) := Equiv.piCongrRight (fun i => (sub i).index)
    let c (x : ∀ i, (old i).Index) (i : Fin k) := (F.system.layer n).state ((old i).term (x i))
    let u (y : ∀ i, (fresh i).Index) (i : Fin k) := ((G.system.layer n).state ((fresh i).term (y i))).1
    have ha (x : ∀ i, (old i).Index) : c x = u (tuple x) := funext (fun i => ((sub i).stored (x i)).symm)
    let fiber (x : ∀ i, (old i).Index) : (F.step j (c x)).Index e ≃ (F.step j (u (tuple x))).Index e :=
      Equiv.cast (congrArg (fun a => (F.step j a).Index e) (ha x))
    let whole : (Σ x : ∀ i, (old i).Index, (F.step j (c x)).Index e) ≃
        (Σ y : ∀ i, (fresh i).Index, (F.step j (u y)).Index e) := Equiv.sigmaCongr tuple fiber
    refine ⟨whole,?_⟩
    rintro ⟨x,q⟩
    exact F.advance_cast j (ha x) q

/-- The actual executed network is equal on corresponding histograms at every stage. -/
theorem executed_match {n : ℕ} {hn : n ≤ b} {flat : Fin (k^n) → states 0} {tracked : Fin (k^n) → Tracked view 0}
    (matchR : F.RecordMatch direct n hn flat tracked)
    (i : (F.system.histories n hn (leavesEquiv k _ n flat)).Index) :
    (F.withRecords direct).executed n (((F.withRecords direct).system.histories n hn
      (leavesEquiv k _ n tracked)).term (matchR.index i)) =
      F.executed n ((F.system.histories n hn (leavesEquiv k _ n flat)).term i) := by
  rw [(F.withRecords direct).executed_eq_state (F.withRecords_direct direct),F.executed_eq_state direct]
  exact congrArg (view n) (matchR.stored i)

/-- At the final depth, corresponding original and decorated histogram outputs are the
same physical pack, including all site and tensor data. -/
theorem terminal_match {flat : Fin (k^b) → states 0} {tracked : Fin (k^b) → Tracked view 0}
    (matchR : F.RecordMatch direct b le_rfl flat tracked) (i : F.Hist flat) :
    (F.withRecords direct).terminal tracked (matchR.index i) = F.terminal flat i := by
  exact F.executed_match direct matchR i

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundExecutionRecords
section
/-!
# Record fields on the original enumeration of a site execution

Run the actual inherited record maps through the same selected physical
program and transport them back along the bijection of attained histograms.
Each ordinal of the ordinary flat tensor expansion receives its own retained
prior and payload maps, with one factor uniform over the cover level and all
input fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SiteExecution

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round Adaptive
open scoped Classical BorderVNP.Epoch.Cube

attribute [local instance] portFintype

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} [Fintype P] {bits : P → ℕ}
  {e : PaidIdentity K D m} {h H ν : ℝ} {path : StagePath b e (Cube D) h H ν} {C : Fin b → ℕ}
  {last high : ℕ} {hk : 0 < k} {machine : SiteMachine path C last high hk P bits}
  {low : ℕ} {L weight E A Cout : ℝ} {hh : 0 < h} {cap : ℕ}
  {input : Fin (k^b) → Pack D P bits K} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
  (run : SiteExecution (low := low) machine hh input route weight E A Cout cap)

/-- Input records on the actual site pack supplied to subdivision. -/
def originalData (fields : ∀ i, RecordData (input i).layout) (i : Fin (k^b)) :
    RecordData (run.initialSites i).pack.layout :=
  cast (congrArg (fun p : Pack D P bits K => RecordData p.layout) (run.originalPack i).symm) (fields i)

/-- Record-carrying leaves corresponding to the actual original input occurrences. -/
noncomputable def recordLeaves (fields : ∀ i, RecordData (input i).layout) :=
  Program.trackedLeaves (view := fun j (p : path.State P bits k last high j) => p.val) run.flat run.initialSites (run.originalData fields)

/-- The exact original-to-decorated ordinal correspondence for this input execution. -/
noncomputable def recordMatch (fields : ∀ i, RecordData (input i).layout) :=
  machine.F.matchRecords machine.stored b le_rfl run.flat (run.recordLeaves fields) (fun _ => rfl)

/-- Retained fields on the original, unflattened network at a specified true terminal profile. -/
noncomputable def terminalRecords (fields : ∀ i, RecordData (input i).layout) (i : machine.F.Hist run.flat) :
    RecordData (machine.F.terminal run.flat i).pack.layout :=
  let G := machine.F.withRecords machine.stored
  let leaf := run.recordLeaves fields
  let r := run.recordMatch fields
  let z := (G.system.histories b le_rfl (leavesEquiv k _ b leaf)).term (r.index i)
  transferData (machine.F.terminal_match machine.stored r i) (machine.F.historyRecords machine.stored b z)

/-- Concrete inherited histories and payloads on the original flat summand indexed by `j`. -/
noncomputable def expansionRecords (fields : ∀ i, RecordData (input i).layout) (j : Fin run.expansion.terms) :
    RecordData (run.expansion.pack j).layout :=
  ⟨(run.terminalRecords fields (run.enum j)).prior,(run.terminalRecords fields (run.enum j)).payload⟩

/-- The exact input metadata meet the same cap on the realized leaf sites. -/
theorem originalData_bound (hdepth : path.depths last high 0 = high)
    (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove high ((route i).origin v) = t) ≤ M) :
    ∀ i t, @localRecords D (Port k P 0) (portFintype (P := P)) (width bits k 0) (run.initialSites i).pack.layout
      ex (run.originalData fields i).prior (run.originalData fields i).payload
      (fun v => reduceMove (path.depths last high 0) ((run.initialSites i).routes.origin v) = t) ≤ M := by
  intro i
  exact RecordData.transfer_site_cap hdepth (run.originalPack i) (run.originalRoutes i) (fields i) ex M
    (fun t => by
      have heq : (portFintype (P := P) (k := k) (b := 0) : Fintype P) = ‹Fintype P› := Subsingleton.elim _ _
      change @localRecords D P (portFintype (P := P) (k := k) (b := 0)) bits (input i).layout ex
        (fields i).prior (fields i).payload (fun v => reduceMove high ((route i).origin v) = t) ≤ M
      rw [heq]; exact hm i t)

set_option maxHeartbeats 2500000 in
/-- The actual retained records of every original expansion summand obey the single
schedule-dependent cap, for each counting mode and for arbitrary input metadata. -/
theorem expansionRecords_bound (hdepth : path.depths last high 0 = high)
    (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove high ((route i).origin v) = t) ≤ M) :
    ∀ (j : Fin run.expansion.terms) t,
      1+localRecords (run.expansion.pack j).layout ex (run.expansionRecords fields j).prior
        (run.expansionRecords fields j).payload (fun v => reduceMove low ((run.expansion.routes j).origin v) = t) ≤
        epochRecordFactor (Cube D) L h (fun u => C u*k) cap*(1+M) := by
  let G := machine.F.withRecords machine.stored
  let leaf := run.recordLeaves fields
  let data := machine.F.historyRecords machine.stored
  let R := run.recordMatch fields
  have start (i : Fin (k^b)) : data 0 (leaf i) = (run.initialSites i).installedData (run.originalData fields i) := rfl
  have initial := run.originalData_bound hdepth fields ex M hm
  have step := machine.F.historyRecords_step machine.stored hk C machine.records ex
  have all := record_tree G leaf run.initialSites (run.originalData fields) data start ex M initial (fun u => C u*k) step
  let B := 1+∑ u, C u*k
  let init := (1+3*Fintype.card (Option (allowedMoves (Cube D) L) × Fin (hopCount L h)))*(1+M)
  have hT : 0 < B^b*init := by dsimp only [B,init]; positivity
  intro j t
  let i := run.enum j
  let z := (G.system.histories b le_rfl (leavesEquiv k _ b leaf)).term (R.index i)
  have hz := G.system.fromInputs_histories (fun a => a ∈ Set.range leaf) b le_rfl
    (leavesEquiv k _ b leaf) (allLeaves_of_flat _ b leaf (fun u => ⟨u,rfl⟩)) (R.index i)
  have hc : RecordsWithin (machine.F.terminal run.flat i) (run.terminalRecords fields i) ex (B^b*init) :=
    (recordsWithin_transfer (machine.F.terminal_match machine.stored R i) (data b z) ex (B^b*init)).mpr
      (all b le_rfl z hz)
  have bound := flat_output_record_bound (machine.F.terminal run.flat i) (run.out i)
    (run.terminalRecords fields i) ex hT hc t
  apply bound.trans_eq
  unfold epochRecordFactor
  dsimp only [B,init]
  ring

end Shortening.SiteExecution

namespace Shortening.SiteSchedule

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round Adaptive
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The per-tile multiplier of the fixed site schedule, independent of the execution,
the cover depth, the external slots and the original pack fields. -/
noncomputable def recordFactor : ℕ := epochRecordFactor (Cube D) S.budget S.radius
  (fun i => S.factors i*S.fanIn) S.finalCap

/-- The level of the first physical stage is the prescribed input level of this schedule. -/
theorem depths_inputLevel (d : ℕ) : S.path.depths S.last (S.inputLevel d) 0 = S.inputLevel d := by
  unfold Adaptive.StagePath.depths
  rw [Levels.start]
  unfold inputLevel drop
  omega

/-- The actual schedule's record certificate on its original enumeration of all the flat
site summands. Both descriptor and expanded bounds use the identical input field maps,
record factor and histogram-to-layout assignment. -/
theorem recordCertificate {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Mch : S.Machine d P bits}
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.inputLevel d) S.budget} (run : S.Execution Mch input route)
    (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.inputLevel d) ((route i).origin v) = t) ≤ M) :
    ∀ (j : Fin run.expansion.terms) t, 1+localRecords (run.expansion.pack j).layout ex
      (run.expansionRecords fields j).prior (run.expansionRecords fields j).payload
      (fun v => reduceMove (d+1) ((run.expansion.routes j).origin v) = t) ≤ S.recordFactor*(1+M) := by
  exact run.expansionRecords_bound (S.depths_inputLevel d) fields ex M hm

end Shortening.SiteSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSpecializedSiteEpoch
section
/-! # Cross-field replay at the site epoch boundary

The reference execution supplies the geodesic equality subdivisions, the
chosen histories, and their final integral site routes. The specialized
crossing entries and independent leaf tags determine the tensors on those
very layouts. In particular the field of interpretation may be selected
after the geometric constants and program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open Shortening Crossing

/-- Install arbitrary tables of another scalar type on a site pack. All integral
site labels, active cables, allowed moves and endpoint alignments are preserved. -/
def withTables {D d : ℕ} {I P R S : Type*} [Fintype I] {bits : P → ℕ}
    {p : Pack D P bits R} {L : ℝ} (r : SiteRoutes p I d L) (t : p.layout.Tables S) :
    SiteRoutes (⟨p.layout,t⟩ : Pack D P bits S) I d L where
  origin := r.origin
  active := r.active
  step := r.step
  aligned := r.aligned

end Cover.SiteRoutes

namespace Diagonal.CellEntries.CrossSiteReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing Catalog
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m rounds k : ℕ} [NeZero D] {K E Team Param Gadget P : Type} [Field K] [Field E]
    [Fintype Team] [Fintype Param] [Fintype P] {exp : ℕ} {bits : P → ℕ} {e : PaidIdentity K D m}
    {h H ν : ℝ} {path : StagePath rounds e (Cube D) h H ν} {C : Fin rounds → ℕ}
    {last high : ℕ} {hk : 0 < k} {machine : SiteMachine path C last high hk P bits}
    {low : ℕ} {L weight error A Cout : ℝ} {cap : ℕ} {hh : 0 < h}
    {input : Fin (k^rounds) → Pack D P bits K} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
    (run : SiteExecution (low := low) machine hh input route weight error A Cout cap)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (t : ∀ i, Tracked Team Param Gadget exp (input i).layout)

/-- The complete specialized tagged summand on the exact chosen site histogram,
including the given input subdivision and row-major flattening of external bits. -/
noncomputable def term (j : Fin run.expansion.terms) :
    Tracked (Fin (k^rounds) × Team) Param Gadget exp (run.expansion.pack j).layout :=
  Replay.specializedTerminal machine.F (SiteReplay.storage machine) y hy pos run.flat
    (fun i => SiteReplay.installed run i (t i)) (run.enum j)

/-- Each supplied tuple of external bits gives the same formal parameter polynomial
after summing all reference histograms, in the field of the chosen specialization. -/
theorem sum_terms (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports (fun p : Fin (k^rounds) × P => bits p.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ j, ((term run y hy pos t j).valued values).tensor x := by
  let leaf := fun i => SiteReplay.installed run i (t i)
  refine Eq.trans (Finset.prod_congr rfl fun i _ =>
    (SiteReplay.installed_tensor run i (t i) values (fun p => x (i,p))).symm) ?_
  refine (Replay.specializedTerminal_sum machine.F (SiteReplay.storage machine) y hy pos values
    lookup run.flat leaf x).trans ?_
  exact (run.enum.sum_comp (fun q => ((Replay.specializedTerminal machine.F (SiteReplay.storage machine)
    y hy pos run.flat leaf q).valued values).tensor x)).symm

variable (values : Gadget → E)

/-- The true original site routing on the interpreted independent leaf entries. -/
noncomputable def inputRoutes (i : Fin (k ^ rounds)) :
    SiteRoutes ((t i).valued values) (Cube D) high L :=
  (route i).withTables ((t i).valued values).table

/-- The same final flattening and site rounding on the specialized summand. -/
noncomputable def outputRoutes (j : Fin run.expansion.terms) :
    SiteRoutes ((term run y hy pos t j).valued values) (Cube D) low L :=
  (run.expansion.routes j).withTables ((term run y hy pos t j).valued values).table

/-- Both final geometric measurements apply on the exact same public histories.
The transported routes give the reference rounding's charged width and incidence
concentration, with its original individual upper bounds. -/
theorem output_measurements (j : Fin run.expansion.terms) :
    let r := outputRoutes run y hy pos t values j
    let shadow := machine.F.terminal run.flat (run.enum j)
    r.nonlocalWidth = (run.expansion.routes j).nonlocalWidth ∧
      r.incidenceConcentration = (run.expansion.routes j).incidenceConcentration ∧
      r.nonlocalWidth ≤ A * shadow.length ∧ r.incidenceConcentration ≤ Cout * shadow.concentration :=
  ⟨rfl,rfl,(run.out (run.enum j)).width_le,(run.out (run.enum j)).concentration_le⟩

/-- Equation (6.1) on the actual reference routing and the actual tagged output,
without changing the selected depth, threshold, histograms or constants. -/
theorem potential_bound (j : Fin run.expansion.terms) :
    (outputRoutes run y hy pos t values j).potential weight / (k : ℝ)^rounds ≤
      maximumLeaf hk id (fun i => (inputRoutes (route := route) t values i).potential weight) / 2 +
        error * Fintype.card (Cube D → Deck (high+1)) := run.expansion.bound j

/-- Every specified input record follows the original true histogram into the
specialized flat output. Both descriptor and expanded counting modes retain
the same uniform per-tile bound, for arbitrary input metadata. -/
theorem records_bound (hdepth : path.depths last high 0 = high)
    (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i u, localRecords ((t i).valued values).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove high ((inputRoutes (route := route) t values i).origin v) = u) ≤ M) :
    ∀ (j : Fin run.expansion.terms) u,
      1 + localRecords ((term run y hy pos t j).valued values).layout ex
        (run.expansionRecords fields j).prior (run.expansionRecords fields j).payload
        (fun v => reduceMove low ((outputRoutes run y hy pos t values j).origin v) = u) ≤
        epochRecordFactor (Cube D) L h (fun i => C i*k) cap * (1+M) :=
  run.expansionRecords_bound hdepth fields ex M hm

end Diagonal.CellEntries.CrossSiteReplay

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedSiteRecords
section


/-! # Retained records of each selected outer profile history

The metadata on every original site survives input subdivision. Each actual
inner replacement and final site rounding transports those records and
introduces its own new public descriptors and private payload. The same
physical output and metadata work for both counting modes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive
open scoped Classical
attribute [local instance] portFintype

variable {D : ℕ} {K : Type*} [Field K]

/-- A bound on one plus the exact local record count at every site of a
physically routed pack. -/
def SiteCap {P I : Type} [Fintype P] [Fintype I] {bits : P → ℕ} {d : ℕ} {L : ℝ}
    {p : Pack D P bits K} (r : SiteRoutes p I d L) (fields : RecordData p.layout)
    (ex : Bool) (B : ℕ) := ∀ tile, 1 + localRecords p.layout ex fields.prior fields.payload
      (fun v => reduceMove d (r.origin v) = tile) ≤ B

omit [Field K] in
theorem cap_reindex {P I : Type} [Fintype P] [Fintype I] {bits : P → ℕ} {a d : ℕ} {L : ℝ}
    {p : Pack D P bits K} (r : SiteRoutes p I a L) (eq : a = d) (fields : RecordData p.layout)
    (ex : Bool) (B : ℕ) :
    SiteCap (reindexRoutes eq r) fields ex B ↔ SiteCap r fields ex B := by cases eq; rfl

namespace Factory

variable (F : Factory D K) {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ}

/-- The actual additional metadata on the physical outputs of this particular
tuple, carrying both local bounds for exactly those chosen fields. -/
structure RecordStep {t : ℕ} (child : Fin F.fan → F.State bits start t)
    (data : ∀ i, RecordData (child i).pack.layout)
    (outputs : ProfileSum (F.State bits start (t+1))) (C : ℕ) where
  /-- Retained fields on every physical output box. -/
  fields : ∀ j, RecordData (outputs.term j).pack.layout
  /-- The single physical record multiplier applies at all tiles in both modes. -/
  bound : ∀ (ex : Bool) (B : ℕ), (∀ i, SiteCap (child i).route (data i) ex B) →
    ∀ j, SiteCap (outputs.term j).route (fields j) ex (C*B)

variable (deep : F.floor + 1 + F.drop*T ≤ start) {C : ℕ}
variable (extend : ∀ t (child : Fin F.fan → F.State bits start t) (data : ∀ i, RecordData (child i).pack.layout),
  F.RecordStep child data (F.epoch deep t child) C)
variable (bottom : F.State bits start 0) (base : RecordData bottom.pack.layout)

/-- Traverse the selected child tuple and use its own parent's physical
record transfer. The resulting fields refer to precisely that final pack. -/
noncomputable def historyRecords : (t : ℕ) → (j : (F.histories deep bottom t).Index) →
    RecordData ((F.histories deep bottom t).term j).pack.layout
  | 0, _ => base
  | t+1, j => (extend t (fun i => (F.histories deep bottom t).term (j.1 i))
      (fun i => historyRecords t (j.1 i))).fields j.2

/-- A true selected history transports the initial tile cap through all
physical epochs with the same fixed per-epoch factor. -/
theorem historyRecords_bound (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.route base ex B)
    (t : ℕ) (j : (F.histories deep bottom t).Index) :
    SiteCap ((F.histories deep bottom t).term j).route (F.historyRecords deep extend bottom base t j) ex (C^t*B) := by
  induction t with
  | zero => simpa [historyRecords,histories,packHistory] using hbase
  | succ t ih =>
    let child := fun i => (F.histories deep bottom t).term (j.1 i)
    let data := fun i => F.historyRecords deep extend bottom base t (j.1 i)
    have h := (extend t child data).bound ex (C^t*B) (fun i => ih (j.1 i)) j.2
    rw [pow_succ',Nat.mul_assoc]
    unfold historyRecords
    exact h

end Factory

namespace ExecutedRecords

variable [NeZero D] {m : ℕ} {e : PaidIdentity K D m} (S : SiteSchedule e)
variable (machine : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ), S.Machine d P bits)
variable (run : ∀ d (hd : d ≥ S.floor) (P : Type) [Fintype P] (bits : P → ℕ)
  (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
  (route : ∀ i, SiteRoutes (input i) (Cube D) (S.inputLevel d) S.budget), S.Execution (machine d hd P bits) input route)
variable {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ}
variable (deep : S.floor + 1 + S.drop*T ≤ start)

set_option maxHeartbeats 1200000 in
/-- Instantiate every outer-node metadata transfer with the subdivision,
retained sewing fields, final rounding and port flattening of its genuine
site execution. -/
noncomputable def recordStep (t : ℕ) (child : Fin (S.fanIn^S.rounds) → (Factory.ofSchedule S machine run).State bits start t)
    (data : ∀ i, RecordData (child i).pack.layout) :
    (Factory.ofSchedule S machine run).RecordStep child data
      ((Factory.ofSchedule S machine run).epoch deep t child) S.recordFactor := by
  let F := Factory.ofSchedule S machine run
  change F.RecordStep child data (F.epoch deep t child) S.recordFactor
  by_cases ht : t < T
  · let low := F.depth start (t+1) - 1
    let hd := (F.levels deep ht).1
    let input := fun i => (child i).pack
    let route := fun i => reindexRoutes (F.levels deep ht).2.2.symm (child i).route
    let actual := run low hd _ _ input route
    let H := actual.expansion
    let Z : ProfileSum (F.State bits start (t+1)) :=
      ⟨Fin H.terms,inferInstance,fun j => ⟨H.pack j,reindexRoutes (F.levels deep ht).2.1 (H.routes j)⟩⟩
    rw [show F.epoch deep t child = Z from dite_eq_left ht]
    refine ⟨actual.expansionRecords data,?_⟩
    intro ex B hc j
    have hc' (i) := (cap_reindex (child i).route (F.levels deep ht).2.2.symm (data i) ex B).mpr (hc i)
    have hfan : 0 < F.fan := pow_pos S.positiveFanIn _
    have hpos := hc' ⟨0,hfan⟩ 1
    have hB : 1+(B-1) = B := by omega
    let tested (f : Fintype (Port F.fan P (t+1))) := @SiteCap D K _ _ f _ _ _ _
      (Z.term j).pack (Z.term j).route (actual.expansionRecords data j) ex (S.recordFactor*B)
    apply (congrArg tested (Subsingleton.elim (portFintype (P := P) (k := F.fan) (b := t+1))
      (instFintypeProd (Fin F.fan) (Port F.fan P t)))).mpr
    apply (cap_reindex (H.routes j) (F.levels deep ht).2.1 _ ex _).mpr
    intro tile
    have bound := S.recordCertificate actual data ex (B-1) (fun i x => by
      apply Nat.le_sub_of_add_le
      rw [Nat.add_comm]
      exact hc' i x) j tile
    rwa [hB] at bound
  · let Z : ProfileSum (F.State bits start (t+1)) := ⟨Empty,inferInstance,Empty.elim⟩
    rw [show F.epoch deep t child = Z from dite_eq_right ht]
    exact ⟨fun j => Empty.elim j,fun _ _ _ j => Empty.elim j⟩

end ExecutedRecords
end Packing.PhysicalEpochs

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0009
section


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnFieldLanes
section
/-! # The actual input lanes of a retained site after exterior sewing

A host keeps its old internal cables. A formerly supplied scalar bit is
read either at its grouped free slot or at the physical interval cable
for the corresponding exterior pair. An unoccupied old slot reads zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew
open scoped Classical



variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Free] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner

/-- A previously visible bit has become a grouped free lane or one endpoint of
a true external cable, possibly a loop at the same retained host. -/
def bundleLane (v : N.Site) :
    (t : Free ⊕ (Bool × (Σ c, Fin (cw c)))) → (FineView.layout N lane).attach (B.ports t) = v → InputLane out v
  | .inl f,h => .inr ⟨⟨(freeLane f).1,(aligned f).trans h⟩,(freeLane f).2⟩
  | .inr (false,⟨c,j⟩),h => .inl ⟨⟨.inr c,Or.inl ((B.atEnd c false j).symm.trans h)⟩,j⟩
  | .inr (true,⟨c,j⟩),h => .inl ⟨⟨.inr c,Or.inr ((B.atEnd c true j).symm.trans h)⟩,j⟩

local notation "slot" => bundleLane N lane B gw freeLane owner aligned

/-- Pull back each original incidence bit through the actual fine view,
exterior cable pairing, and grouping of the free literal and pin slots. -/
noncomputable def sewnLane (v : N.Site) : InputLane N v → Option (InputLane out v)
  | .inl ⟨e,j⟩ => some (.inl ⟨⟨.inl e.val,e.property⟩,j⟩)
  | .inr ⟨a,j⟩ =>
    if h : ∃ p, lane p = ⟨a.val,j⟩ then
      let p := h.choose
      have hp : (FineView.layout N lane).attach p = v :=
        (congrArg (fun k : Σ a, Fin (width a) => N.attach k.1) h.choose_spec).trans a.property
      some (slot v (B.ports.symm p) ((congrArg (FineView.layout N lane).attach (B.ports.apply_symm_apply p)).trans hp))
    else none

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp)

/-- Old and new physical site ordinals use their own current edge and port
directories. A missing fine lane has no new source ordinal. -/
noncomputable def sewnRead (v : N.Site) (i : Fin (incoming N v)) : Option (Fin (incoming out v)) :=
  Option.map (sourceOrder out edge port v)
    (sewnLane N lane B gw freeLane owner aligned v ((sourceOrder N oldEdge oldPort v).symm i))

local notation "read₀" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port

omit [Fintype Free] in
/-- All original incident fields are read at their true new source ordinals
when the exterior pairing and the free port groups supply the table input. -/
theorem sewnRead_table {K : Type*} (T : N.Tables K) (v : N.Site)
    (z : ∀ e : Incident out v, Fin ((out).width e.val) → Bool) (x : ∀ p : Attached out v, Fin (gw p.val) → Bool) :
    let oldZ := fun e : Incident N v => z ⟨.inl e.val,e.property⟩
    let free := fun f : Attached B.layout v => fun _ : Fin 1 => x ⟨(freeLane f.val).1,(aligned f.val).trans f.property⟩ (freeLane f.val).2
    let fine := fun p : Attached (FineView.layout N lane) v => OAI.Computability.BorderVNP.Diagonal.ExternalSew.Bundle.localSlot B v z free (B.ports.symm p.val)
      ((congrArg (FineView.layout N lane).attach (B.ports.apply_symm_apply _)).trans p.property)
    let oldX := fun a : Attached N v => fun j : Fin (width a.val) => OAI.Computability.BorderVNP.Diagonal.ExternalSew.FineView.fill lane ⟨a.val,j⟩ fun p hp =>
      fine ⟨p,(congrArg (fun k : Σ a, Fin (width a) => N.attach k.1) hp).trans a.property⟩ 0
    (∀ k, (read₀ v k).elim false (inputWords out edge port v z x) = inputWords N oldEdge oldPort v oldZ oldX k) ∧
      (B.layout.externalTables gw freeLane owner aligned (B.tables (FineView.tables N lane T)) v z x = T v oldZ oldX) := by
  intro oldZ free fine oldX
  refine ⟨?_,rfl⟩
  intro k
  obtain ⟨l,rfl⟩ := (sourceOrder N oldEdge oldPort v).surjective k
  rcases l with ⟨e,j⟩ | ⟨a,j⟩
  · simp only [sewnRead,Equiv.symm_apply_apply,sewnLane,Option.map_some,Option.elim_some]
    exact (inputWords_wire out edge port v z x _ _).trans (inputWords_wire N oldEdge oldPort v oldZ oldX e j).symm
  · rw [inputWords_port N oldEdge oldPort v oldZ oldX a j]
    simp only [sewnRead,Equiv.symm_apply_apply,sewnLane,oldX,OAI.Computability.BorderVNP.Diagonal.ExternalSew.FineView.fill]
    split
    · rename_i h
      let p := h.choose
      let hp : (FineView.layout N lane).attach p = v :=
        (congrArg (fun k : Σ a, Fin (width a) => N.attach k.1) h.choose_spec).trans a.property
      have pull (t : Free ⊕ (Bool × (Σ c, Fin (cw c)))) (ht : (FineView.layout N lane).attach (B.ports t) = v) :
          inputWords out edge port v z x (sourceOrder out edge port v (slot v t ht)) = OAI.Computability.BorderVNP.Diagonal.ExternalSew.Bundle.localSlot B v z free t ht 0 := by
        rcases t with f | ⟨side,c,j'⟩
        · exact inputWords_port out edge port v z x _ _
        · cases side <;> exact inputWords_wire out edge port v z x _ _
      exact pull (B.ports.symm p) ((congrArg (FineView.layout N lane).attach (B.ports.apply_symm_apply _)).trans hp)
    · rfl

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnFieldPortCover
section
/-! # Combining retained cable and free-word interval rows at a sewn site

Each unchanged physical cable has one affine interval. Each old grouped
port contributes its genuine local list of free, linked and zero intervals.
The source directory converts these word offsets to absolute old input
ordinals, including loop edges and zero-width words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew
open scoped BigOperators Classical

variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (v : N.Site)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port v

/-- The actual old physical wire occupies one interval at its new named sparse row. -/
noncomputable def wireInterval (e : Incident N v) : Interval :=
  ⟨wireStart N oldEdge oldPort v e,N.width e.val,
    some (wireStart out edge port v ⟨.inl e.val,e.property⟩)⟩

/-- Relocate an individual port's within-word interval to the actual old incidence ordinal. -/
def atOffset (start : ℕ) (p : Interval) : Interval := ⟨start+p.oldStart,p.width,p.source⟩

local notation "wr" => wireInterval N lane B gw owner oldEdge oldPort edge port v
local notation "pr" => portStart N oldEdge oldPort v

/-- A true per-port interval cover and the one-to-one old wire rows together
cover the entire source map of the exterior-sewn private program. -/
theorem covers_port_words (chunks : Attached N v → List Interval)
    (cover : ∀ p, Covers (chunks p) (fun k : Fin (width p.val) => read₀ (ord (.inr ⟨p,k⟩)))) :
    Covers ((Finset.univ.toList.map wr) ++ (Finset.univ.toList.flatMap fun p => (chunks p).map (atOffset (pr p)))) read₀ := by
  let list := (Finset.univ.toList.map wr) ++ (Finset.univ.toList.flatMap fun p => (chunks p).map (atOffset (pr p)))
  have mem (p : Interval) (hp : p ∈ list) : (∃ e, wr e = p) ∨
      ∃ a q, q ∈ chunks a ∧ atOffset (pr a) q = p := by
    simpa [list,List.mem_flatMap,List.mem_map] using hp
  have wire (e : Incident N v) (k : Fin (N.width e.val)) :
      (read₀ (ord (.inl ⟨e,k⟩))).map Fin.val = some ((wireStart out edge port v ⟨.inl e.val,e.property⟩)+k.val) := by
    simp only [sewnRead,Equiv.symm_apply_apply,sewnLane,Option.map_some]
    exact congrArg some (wireOrdinal out edge port v ⟨.inl e.val,e.property⟩ k)
  constructor
  · intro p hp
    rcases mem p hp with ⟨e,rfl⟩ | ⟨a,q,hq,rfl⟩
    · exact wireEnd_le N oldEdge oldPort v e
    · exact (Nat.add_assoc _ _ _).trans_le ((Nat.add_le_add_left ((cover a).oldFit q hq) _).trans
        (portEnd_le N oldEdge oldPort v a))
  · intro p hp j hj
    rcases mem p hp with ⟨e,rfl⟩ | ⟨a,q,hq,rfl⟩
    · cases hj
      exact wireEnd_le out edge port v ⟨.inl e.val,e.property⟩
    · exact (cover a).newFit q hq j hj
  · intro p hp i hi k hk
    rcases mem p hp with ⟨e,rfl⟩ | ⟨a,q,hq,rfl⟩
    · let j : Fin (N.width e.val) := ⟨i,hi⟩
      have eqn : k = ord (.inl ⟨e,j⟩) := Fin.ext (hk.trans (wireOrdinal N oldEdge oldPort v e j).symm)
      exact eqn ▸ wire e j
    · let j : Fin (width a.val) := ⟨q.oldStart+i,(Nat.add_lt_add_left hi _).trans_le ((cover a).oldFit q hq)⟩
      have eqn : k = ord (.inr ⟨a,j⟩) := Fin.ext
        (hk.trans ((Nat.add_assoc _ _ _).trans (portOrdinal N oldEdge oldPort v a j).symm))
      rw [eqn]
      exact (cover a).agrees q hq i hi j rfl
  · intro k
    obtain ⟨word,rfl⟩ := (ord).surjective k
    rcases word with ⟨e,j⟩ | ⟨a,j⟩
    · exact ⟨wr e,List.mem_append_left _ (List.mem_map.mpr ⟨e,by simp,rfl⟩),j.val,j.isLt,wireOrdinal N oldEdge oldPort v e j⟩
    · obtain ⟨q,hq,i,hi,eqn⟩ := (cover a).covers j
      refine ⟨atOffset (pr a) q,List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,by simp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩),i,hi,?_⟩
      exact (portOrdinal N oldEdge oldPort v a j).trans ((congrArg (pr a+·) eqn).trans (Nat.add_assoc ..).symm)

/-- The actual emitted canonical row count is bounded by one row per old
incident edge plus the exact sum of the old port interval counts. -/
theorem port_words_count (chunks : Attached N v → List Interval)
    (cover : ∀ p, Covers (chunks p) (fun k : Fin (width p.val) => read₀ (ord (.inr ⟨p,k⟩)))) :
    (intervals read₀).length ≤ Fintype.card (Incident N v) + ∑ p, (chunks p).length := by
  have h := intervals_length_le read₀ _ (covers_port_words N lane B gw freeLane owner aligned oldEdge oldPort edge port v chunks cover)
  simpa [List.length_flatMap,List.map_map,Function.comp_def,Finset.sum_toList] using h

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnFieldCopyCover
section
/-! # Concatenating the per-copy exterior intervals within a grouped port -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open scoped BigOperators Classical

/-- The actual copy-major intervals of a grouped word retain their new
source ordinals and shift the old offset by the copy's physical width. -/
noncomputable def copyIntervals (copies width : ℕ) (chunks : Fin copies → List Interval) : List Interval :=
  Finset.univ.toList.flatMap fun i => (chunks i).map (atOffset (i.val*width))

private theorem copyOrdinal {n m : ℕ} (i : Fin n) (j : Fin m) : (finProdFinEquiv (i,j)).val = i.val*m+j.val := by
  change j.val+m*i.val = _
  ac_rfl

/-- Repeated copying preserves the exact source classification of every old
bit, including zero clamps and empty grouped words. -/
theorem copies_cover {copies width next : ℕ} (read : Fin (copies*width) → Option (Fin next))
    (chunks : Fin copies → List Interval) (cover : ∀ i, Covers (chunks i) (fun j => read (finProdFinEquiv (i,j)))) :
    Covers (copyIntervals copies width chunks) read := by
  have mem (p : Interval) (hp : p ∈ copyIntervals copies width chunks) :
      ∃ i q, q ∈ chunks i ∧ atOffset (i.val*width) q = p := by
    simpa [copyIntervals,List.mem_flatMap,List.mem_map] using hp
  constructor
  · intro p hp
    obtain ⟨i,q,hq,rfl⟩ := mem p hp
    calc
      (i.val*width+q.oldStart)+q.width = i.val*width+(q.oldStart+q.width) := Nat.add_assoc ..
      _ ≤ i.val*width+width := Nat.add_le_add_left ((cover i).oldFit q hq) _
      _ = (i.val+1)*width := (Nat.succ_mul ..).symm
      _ ≤ copies*width := Nat.mul_le_mul_right width i.isLt
  · intro p hp j hj
    obtain ⟨i,q,hq,rfl⟩ := mem p hp
    exact (cover i).newFit q hq j hj
  · intro p hp j hj k hk
    obtain ⟨i,q,hq,rfl⟩ := mem p hp
    let l : Fin width := ⟨q.oldStart+j,(Nat.add_lt_add_left hj _).trans_le ((cover i).oldFit q hq)⟩
    have eqn : k = finProdFinEquiv (i,l) := Fin.ext (hk.trans ((Nat.add_assoc ..).trans (copyOrdinal i l).symm))
    rw [eqn]
    exact (cover i).agrees q hq j hj l rfl
  · intro k
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    obtain ⟨q,hq,l,hl,eqn⟩ := (cover i).covers j
    refine ⟨atOffset (i.val*width) q,List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩,l,hl,?_⟩
    exact (copyOrdinal i j).trans ((congrArg (i.val*width+·) eqn).trans (Nat.add_assoc ..).symm)

/-- One physical width interval per copy of each genuine per-copy descriptor. -/
theorem copyIntervals_length {copies width : ℕ} (chunks : Fin copies → List Interval) :
    (copyIntervals copies width chunks).length = ∑ i, (chunks i).length := by
  simp [copyIntervals,List.length_flatMap]

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnFieldUnique
section
/-! # Uniqueness of source lanes under concatenation of sparse staging descriptors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open scoped Classical

/-- A source ordinal belongs to this row's half-open old interval. -/
def Interval.Hits (p : Interval) (k : ℕ) : Prop := p.oldStart ≤ k ∧ k < p.oldStart+p.width

/-- Two descriptor occurrences share no original lane. This includes empty rows at any offset. -/
def Interval.Separate (p q : Interval) : Prop := ∀ k, p.Hits k → q.Hits k → False

/-- A separated cover selects exactly one physical list index, even when some descriptors
are empty or have equal source fields. -/
theorem Covers.unique_index {old next : ℕ} {xs : List Interval} {read : Fin old → Option (Fin next)}
    (covered : Covers xs read) (disjoint : xs.Pairwise Interval.Separate) (k : Fin old) :
    ∃! i : Fin xs.length, (xs.get i).Hits k.val := by
  obtain ⟨p,hp,j,hj,hk⟩ := covered.covers k
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp hp
  have hit : (xs.get i).Hits k.val := by rw [eq]; unfold Interval.Hits; omega
  refine ⟨i,hit,?_⟩
  intro a ha
  rcases lt_trichotomy a i with h|h|h
  · exact False.elim ((List.pairwise_iff_get.mp disjoint a i h) _ ha hit)
  · exact h
  · exact False.elim ((List.pairwise_iff_get.mp disjoint i a h) _ hit ha)

/-- Filtering the reservations with zero physical width preserves the source map. -/
theorem Covers.keep_positive {old next : ℕ} {xs : List Interval} {read : Fin old → Option (Fin next)}
    (covered : Covers xs read) : Covers (xs.filter (fun p => decide (0 < p.width))) read := by
  refine ⟨fun p hp => covered.oldFit p (List.mem_filter.mp hp).1,
    fun p hp => covered.newFit p (List.mem_filter.mp hp).1,
    fun p hp => covered.agrees p (List.mem_filter.mp hp).1,?_⟩
  intro k
  obtain ⟨p,hp,j,hj,eq⟩ := covered.covers k
  exact ⟨p,List.mem_filter.mpr ⟨hp,decide_eq_true (Nat.zero_lt_of_lt hj)⟩,j,hj,eq⟩

/-- Relocating all rows by the same base preserves disjointness. -/
theorem Interval.Separate.atOffset {p q : Interval} (h : p.Separate q) (base : ℕ) :
    (SewnField.atOffset base p).Separate (SewnField.atOffset base q) := by
  intro k ha hb
  change base+p.oldStart ≤ k ∧ k < base+p.oldStart+p.width at ha
  change base+q.oldStart ≤ k ∧ k < base+q.oldStart+q.width at hb
  exact h (k-base) (by unfold Interval.Hits; omega) (by unfold Interval.Hits; omega)

/-- Assemble independently ordered source words. Their physical bases must identify a unique
word for every shared ordinal. Each word's internal row order is unrestricted. -/
theorem offsetBlocks_separate {ι : Type*} [Fintype ι] (width start : ι → ℕ) (chunks : ι → List Interval)
    (within : ∀ a p, p ∈ chunks a → p.oldStart+p.width ≤ width a)
    (unique : ∀ a b (i : Fin (width a)) (j : Fin (width b)), start a+i.val = start b+j.val → a=b)
    (each : ∀ a, (chunks a).Pairwise Interval.Separate) :
    (Finset.univ.toList.flatMap fun a => (chunks a).map (atOffset (start a))).Pairwise Interval.Separate := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun a _ => List.pairwise_map.mpr ((each a).imp fun h => h.atOffset _),?_⟩
  apply (Finset.univ.nodup_toList : (Finset.univ : Finset ι).toList.Pairwise (·≠·)).imp
  intro a b ne p hp q hq k hk hl
  obtain ⟨p,pm,rfl⟩ := List.mem_map.mp hp
  obtain ⟨q,qm,rfl⟩ := List.mem_map.mp hq
  have pc := within a p pm
  have qc := within b q qm
  change start a+p.oldStart ≤ k ∧ k < start a+p.oldStart+p.width at hk
  change start b+q.oldStart ≤ k ∧ k < start b+q.oldStart+q.width at hl
  exact ne (unique a b ⟨k-start a,by omega⟩ ⟨k-start b,by omega⟩ (by simp only; omega))

/-- The copy-major grouping of physical rows is disjoint on the whole old port word. -/
theorem copyIntervals_separate {copies width : ℕ} (chunks : Fin copies → List Interval)
    (within : ∀ a p, p ∈ chunks a → p.oldStart+p.width ≤ width) (each : ∀ a, (chunks a).Pairwise Interval.Separate) :
    (copyIntervals copies width chunks).Pairwise Interval.Separate := by
  apply offsetBlocks_separate (fun _ => width) (fun a => a.val*width) chunks within _ each
  intro a b i j h
  have eq : finProdFinEquiv (a,i) = finProdFinEquiv (b,j) := Fin.ext (by
    change i.val+width*a.val = j.val+width*b.val
    simpa only [Nat.add_comm,Nat.mul_comm] using h)
  exact congrArg Prod.fst (finProdFinEquiv.injective eq)

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnTileOrdinal
section
/-! # The actual grouped field lane at a team, tile, and copy offset

An occupied field slot is read exactly at the grouped lane recorded by
the grid. The same statement detects every missing lane of the padded
last tile. All team and port coordinates use their genuine enumerations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open scoped Classical

variable {R r t pins link inner n V groups copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (count : groups*copies = R+1)

local notation "g" => blockWidth (r*n) V
local notation "groupLane" => groupedLane G V hV groups copies count
local notation "teams" => teamBlocks groups copies count

/-- The inverse grouped lane lookup uses the same team and team-local
ordinal as the native physical tile run. -/
theorem groupedLane_iff (hg : 0 < g) (a : Fin groups × Fin V) (i : Fin copies) (j : Fin g)
    (p : PublicPort R r (G.program.length+t) link) :
    groupLane p = ⟨a,finProdFinEquiv (i,j)⟩ ↔
      p.1 = (teams).symm (a.1,i) ∧ (teamOrdinal p).val = a.2.val*g+j.val := by
  let u := teams p.1
  let slot := wiredLane G V hV p.2
  have physical : groupLane p = ⟨(u.1,slot.1),finProdFinEquiv (u.2,slot.2)⟩ := rfl
  have c := wiredLane_coordinates G hV p.2
  change slot.1.val = (teamOrdinal p).val/g ∧ slot.2.val = (teamOrdinal p).val%g at c
  constructor
  · intro eqn
    rw [physical] at eqn
    have hgroup := congrArg Sigma.fst eqn
    have hbit := finProdFinEquiv.injective (congrArg (fun k : Σ _ : Fin groups × Fin V, Fin (copies*g) => k.2) eqn)
    have team : u = (a.1,i) := Prod.ext (congrArg (fun z : Fin groups × Fin V => z.1) hgroup)
      (congrArg (fun z : Fin copies × Fin g => z.1) hbit)
    have tile : slot.1 = a.2 := congrArg Prod.snd hgroup
    have lane : slot.2 = j := congrArg Prod.snd hbit
    refine ⟨(teams).eq_symm_apply.mpr team,?_⟩
    calc
      (teamOrdinal p).val = (teamOrdinal p).val/g*g+(teamOrdinal p).val%g := (Nat.div_add_mod' ..).symm
      _ = a.2.val*g+j.val := by rw [← c.1,← c.2,tile,lane]
  · rintro ⟨ht,ho⟩
    have team : u = (a.1,i) := (teams).eq_symm_apply.mp ht
    have tile : slot.1 = a.2 := Fin.ext (c.1.trans ((Nat.div_eq_iff hg).mpr (by rw [ho]; have := j.isLt; omega)))
    have lane : slot.2 = j := Fin.ext (c.2.trans (by rw [ho]; simp [Nat.mod_eq_of_lt j.isLt]))
    rw [physical,team,tile,lane]

/-- The actual finite lookup classifies exactly the unique linked/free
slot that occupies a named old grouped incidence lane. -/
theorem lookup_grouped_iff (hg : 0 < g) (a : Fin groups × Fin V) (i : Fin copies) (j : Fin g)
    (s : TileRuns.Slot R r (G.program.length+t) link g) :
    TileRuns.lookup ((teams).symm (a.1,i)) a.2.val j = some s ↔
      groupLane (TileRuns.port R r (G.program.length+t) link g s) = ⟨a,finProdFinEquiv (i,j)⟩ :=
  (TileRuns.lookup_some ..).trans (groupedLane_iff G hV count hg a i j _).symm

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnTileSources
section
/-! # Affine terminal reads on a genuine finite candidate's tile runs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {D R r t pins link inner n V groups copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V)

local notation "g" => blockWidth (r*n) V
local notation "literalWidth" => G.program.length+t
local notation "groupLane" => groupedLane G V hV groups copies count
local notation "room" => gridRoom G hV
local notation "free" => freeLane hg room
local notation "owner" => BlockHosts.groupOwner (N := FineView.layout N groupLane) (V := V) h
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) owner
local notation "tm" => teamBlocks groups copies count

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : (Fin groups × Fin V) ↪ Fin ap)
    (edge : (N.Edge ⊕ Cables R r (G.program.length+t) link (blockWidth (r*n) V)) ↪ Fin be)
    (port : FreeBlock R V ↪ Fin bp) (v : N.Site) (a : Attached N v) (i : Fin copies)

local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N groupLane (BlockHosts.bundle h) (fun _ : FreeBlock R V => g) free
  owner (BlockHosts.groupAligned h hg room) oldEdge oldPort edge port v
local notation "u" => Equiv.symm tm (Prod.fst (Subtype.val a),i)
local notation "slots" => TileRuns.Slot R r literalWidth link g

/-- A copy-local port lane as seen at the old site's actual physical ordinal. -/
noncomputable def copyRead (k : Fin g) : Option (Fin (incoming out v)) :=
  read₀ (ord (.inr ⟨a,finProdFinEquiv (i,k)⟩))

local notation "readAt" => copyRead G hV count N h hg oldEdge oldPort edge port v a i

theorem live (k : Fin g) (s : slots) (hs : TileRuns.lookup u a.val.2.val k = some s) :
    ∃ ht : (FineView.layout N groupLane).attach (h.bundle.ports s) = v,
      readAt k = some (sourceOrder out edge port v
        (bundleLane N groupLane h.bundle (fun _ : FreeBlock R V => g) free owner (h.groupAligned hg room) v s ht)) := by
  have lane : groupLane (h.bundle.ports s) = ⟨a.val,finProdFinEquiv (i,k)⟩ :=
    (lookup_grouped_iff G hV count hg a.val i k s).mp hs
  let ht := (congrArg (fun j : Σ _ : Fin groups × Fin V, Fin (copies*g) => N.attach j.1) lane).trans a.property
  refine ⟨ht,?_⟩
  have ex : ∃ p, groupLane p = ⟨a.val,finProdFinEquiv (i,k)⟩ := ⟨h.bundle.ports s,lane⟩
  have unique : ex.choose = h.bundle.ports s := (groupLane).injective (ex.choose_spec.trans lane.symm)
  simp only [copyRead,sewnRead,Equiv.symm_apply_apply,sewnLane,dite_eq_left ex,unique,Equiv.symm_apply_apply,
    Option.map_some]

/-- Unoccupied old lanes are precisely zero clamps. -/
theorem copyRead_zero (k : Fin g) (hs : TileRuns.lookup (r:=r) (w:=literalWidth) (link:=link) u a.val.2.val k = none) :
    readAt k = none := by
  have no : ¬ ∃ p, groupLane p = ⟨a.val,finProdFinEquiv (i,k)⟩ := by
    rintro ⟨p,hp⟩
    let s := (TileRuns.port R r literalWidth link g).symm p
    have eqn : TileRuns.lookup u a.val.2.val k = some s :=
      (lookup_grouped_iff G hV count hg a.val i k s).mpr (by simpa [s] using hp)
    simp [hs] at eqn
  simp [copyRead,sewnRead,sewnLane,no]

/-- A live free slot reads its old tile offset inside the actual named
free-port word of the retained host. -/
theorem copyRead_free (k : Fin g) (f : FreePort R r literalWidth) (hs : TileRuns.lookup (link:=link) u a.val.2.val k = some (.inl f)) :
    ∃ p : Attached out v, p.val = (u,a.val.2) ∧
      (readAt k).map Fin.val = some (portStart out edge port v p+k.val) := by
  obtain ⟨ht,yes⟩ := live G hV count N h hg oldEdge oldPort edge port v a i k (.inl f) hs
  let p : Attached out v := ⟨(free f).1,(h.groupAligned hg room f).trans ht⟩
  have coord := TileRuns.lookup_free_lane hg room u a.val.2 k f hs
  have lane : (free f).2 = k := congrArg (fun z : Σ _ : FreeBlock R V, Fin g => z.2) coord
  refine ⟨p,congrArg Sigma.fst coord,?_⟩
  rw [yes,Option.map_some]
  apply congrArg some
  exact (portOrdinal out edge port v p (free f).2).trans (congrArg (portStart out edge port v p+·) (congrArg Fin.val lane))

/-- A linked bit reads the given lane of its real interval cable, at the
physical named source or target incidence (including a shared loop). -/
theorem copyRead_cable (k : Fin g) (side : Bool) (c : Cables R r literalWidth link g) (j : Fin (cableWidth c))
    (hs : TileRuns.lookup u a.val.2.val k = some (.inr (side,⟨c,j⟩))) :
    ∃ e : Incident out v, e.val = .inr c ∧
      (readAt k).map Fin.val = some (wireStart out edge port v e+j.val) := by
  obtain ⟨ht,yes⟩ := live G hV count N h hg oldEdge oldPort edge port v a i k (.inr (side,⟨c,j⟩)) hs
  cases side
  · let e : Incident out v := ⟨.inr c,Or.inl ((h.bundle.atEnd c false j).symm.trans ht)⟩
    refine ⟨e,rfl,?_⟩
    rw [yes,Option.map_some]
    exact congrArg some (wireOrdinal out edge port v e j)
  · let e : Incident out v := ⟨.inr c,Or.inr ((h.bundle.atEnd c true j).symm.trans ht)⟩
    refine ⟨e,rfl,?_⟩
    rw [yes,Option.map_some]
    exact congrArg some (wireOrdinal out edge port v e j)

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnPortWordDisjoint
section
/-! # Distinct physical cable and grouped-port input intervals at one real sewn site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew
open scoped Classical

variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (v : N.Site)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port v

local notation "wr" => wireInterval N lane B gw owner oldEdge oldPort edge port v
local notation "pr" => portStart N oldEdge oldPort v

omit [Fintype P] in
/-- The source enumeration distinguishes both ends at distinct hosts, one incidence for a
loop, and all attached grouped words. Translating their internal fragments to this same
old ordinal numbering gives pairwise disjoint descriptors over the entire site. -/
theorem port_words_separate (chunks : Attached N v → List Interval)
    (within : ∀ a q, q ∈ chunks a → q.oldStart+q.width ≤ width a.val)
    (separate : ∀ a, (chunks a).Pairwise Interval.Separate) :
    ((Finset.univ.toList.map wr) ++ (Finset.univ.toList.flatMap fun a => (chunks a).map (atOffset (pr a)))).Pairwise
      Interval.Separate := by
  have wireHit (e : Incident N v) (k : ℕ) (hit : (wr e).Hits k) :
      ∃ i : Fin (N.width e.val), (ord (.inl ⟨e,i⟩)).val = k := by
    let start := wireStart N oldEdge oldPort v e
    change start ≤ k ∧ k < start+N.width e.val at hit
    refine ⟨⟨k-start,by omega⟩,?_⟩
    rw [wireOrdinal]
    change start+(k-start)=k
    omega
  have attachedHit (a : Attached N v) (q : Interval) (hq : q ∈ chunks a) (k : ℕ)
      (hit : (atOffset (pr a) q).Hits k) :
      ∃ i : Fin (width a.val), (ord (.inr ⟨a,i⟩)).val = k := by
    let start := pr a
    change start+q.oldStart ≤ k ∧ k < start+q.oldStart+q.width at hit
    have cap := within a q hq
    refine ⟨⟨k-start,by omega⟩,?_⟩
    rw [portOrdinal]
    change start+(k-start)=k
    omega
  apply List.pairwise_append.mpr
  constructor
  · apply List.pairwise_map.mpr
    apply (Finset.univ.nodup_toList : (Finset.univ : Finset (Incident N v)).toList.Pairwise (·≠·)).imp
    intro a b ne k ha hb
    obtain ⟨i,ai⟩ := wireHit a k ha
    obtain ⟨j,bj⟩ := wireHit b k hb
    have eq := (ord).injective (Fin.ext (ai.trans bj.symm))
    exact ne (congrArg Sigma.fst (Sum.inl.inj eq))
  constructor
  · apply offsetBlocks_separate (fun a : Attached N v => width a.val) pr chunks within _ separate
    intro a b i j eq
    have ordEq := (portOrdinal N oldEdge oldPort v a i).trans (eq.trans (portOrdinal N oldEdge oldPort v b j).symm)
    exact congrArg Sigma.fst (Sum.inr.inj ((ord).injective (Fin.ext ordEq)))
  · intro a ha b hb k h₁ h₂
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨p,_,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨q,hm,rfl⟩ := List.mem_map.mp hb
    obtain ⟨i,eq₁⟩ := wireHit e k h₁
    obtain ⟨j,eq₂⟩ := attachedHit p q hm k h₂
    cases (ord).injective (Fin.ext (eq₁.trans eq₂.symm))

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnTileCovers
section
/-! # At most six exterior staging intervals per original tile and copy

The true physical pieces, contiguous free region, and clamped tail of one
tile give a complete interval cover of the sparse executable site's old
input. Their source ordinals use the new physical wire and port rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {D R r t pins link inner n V groups copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V)

local notation "g" => blockWidth (r*n) V
local notation "literalWidth" => G.program.length+t
local notation "groupLane" => groupedLane G V hV groups copies count
local notation "room" => gridRoom G hV
local notation "free" => freeLane hg room
local notation "owner" => BlockHosts.groupOwner (N := FineView.layout N groupLane) (V := V) h
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) owner
local notation "tm" => teamBlocks groups copies count

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : (Fin groups × Fin V) ↪ Fin ap)
    (edge : (N.Edge ⊕ Cables R r (G.program.length+t) link (blockWidth (r*n) V)) ↪ Fin be)
    (port : FreeBlock R V ↪ Fin bp) (v : N.Site) (a : Attached N v) (i : Fin copies)

local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N groupLane (BlockHosts.bundle h) (fun _ : FreeBlock R V => g) free
  owner (BlockHosts.groupAligned h hg room) oldEdge oldPort edge port v
local notation "u" => Equiv.symm tm (Prod.fst (Subtype.val a),i)
local notation "slots" => TileRuns.Slot R r literalWidth link g

local notation "readAt" => copyRead G hV count N h hg oldEdge oldPort edge port v a i
local notation "tileRun" => TileRuns.Run R r literalWidth link g u (Fin.val (Prod.snd (Subtype.val a)))

/-- Convert a genuine tile fragment into its physical source interval. Empty
fragments at the upper endpoint have no source, and do not access the bank. -/
noncomputable def fragment (q : tileRun) : Interval :=
  ⟨q.first,q.width,if h : q.first<g then (readAt ⟨q.first,h⟩).map Fin.val else none⟩

local notation "fr" => fragment G hV count N h hg oldEdge oldPort edge port v a i

private theorem fragment_agrees (q : tileRun) (j : ℕ) (hj : j<q.width) (k : Fin g) (hk : k.val=q.first+j) :
    (readAt k).map Fin.val = (fr q).source.map (·+j) := by
  have fit := q.fit
  let first : Fin g := ⟨q.first,by omega⟩
  have hfirst : q.first<g := first.isLt
  rw [fragment]
  simp only [dite_eq_left hfirst]
  change (readAt k).map Fin.val = ((readAt first).map Fin.val).map (·+j)
  have r₀ := q.read 0 (by omega) first (Nat.add_zero _).symm
  have r₁ := q.read j hj k hk
  cases kind : q.kind with
  | zero =>
    rw [kind] at r₀ r₁
    rw [copyRead_zero G hV count N h hg oldEdge oldPort edge port v a i first r₀,
      copyRead_zero G hV count N h hg oldEdge oldPort edge port v a i k r₁]
    rfl
  | «free» =>
    rw [kind] at r₀ r₁
    obtain ⟨f₀,h₀⟩ := r₀
    obtain ⟨f₁,h₁⟩ := r₁
    obtain ⟨p₀,v₀,b₀⟩ := copyRead_free G hV count N h hg oldEdge oldPort edge port v a i first f₀ h₀
    obtain ⟨p₁,v₁,b₁⟩ := copyRead_free G hV count N h hg oldEdge oldPort edge port v a i k f₁ h₁
    have same : p₁ = p₀ := Subtype.ext (v₁.trans v₀.symm)
    rw [b₀,b₁,same,hk]
    simp [first,Nat.add_assoc]
  | cable side c =>
    rw [kind] at r₀ r₁
    obtain ⟨j₀,v₀,h₀⟩ := r₀
    obtain ⟨j₁,v₁,h₁⟩ := r₁
    obtain ⟨e₀,ve₀,b₀⟩ := copyRead_cable G hV count N h hg oldEdge oldPort edge port v a i first side c j₀ h₀
    obtain ⟨e₁,ve₁,b₁⟩ := copyRead_cable G hV count N h hg oldEdge oldPort edge port v a i k side c j₁ h₁
    have same : e₁=e₀ := Subtype.ext (ve₁.trans ve₀.symm)
    simp [b₀,b₁,same,v₀,v₁]

/-- The physical field, pin and cable pieces cover every live or clamped
old lane in this copy of the retained tile word. -/
theorem tile_cover (small : g ≤ link) :
    Covers ((TileRuns.runs (r:=r) (w:=literalWidth) u a.val.2.val hg small).map fr) readAt := by
  constructor
  · intro p hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact q.fit
  · intro p hp z hz
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    by_cases positive : 0<q.width
    · have fit := q.fit
      let last : Fin g := ⟨q.first+(q.width-1),by omega⟩
      have eqn := fragment_agrees G hV count N h hg oldEdge oldPort edge port v a i q (q.width-1) (by omega) last rfl
      rw [hz] at eqn
      cases he : readAt last with
      | none => simp [he] at eqn
      | some s =>
        simp [he] at eqn
        have hs := s.isLt
        change z+q.width ≤ _
        omega
    · have zero : q.width=0 := by omega
      change (if h : q.first<g then (readAt ⟨q.first,h⟩).map Fin.val else none) = some z at hz
      change z+q.width ≤ _
      rw [zero,Nat.add_zero]
      split at hz
      next hl =>
        cases hs : readAt ⟨q.first,hl⟩ with
        | none => simp [hs] at hz
        | some s =>
          simp [hs] at hz
          exact hz ▸ Nat.le_of_lt s.isLt
      next => cases hz
  · intro p hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact fragment_agrees G hV count N h hg oldEdge oldPort edge port v a i q
  · intro k
    obtain ⟨q,hq,j,hj,hk⟩ := TileRuns.runs_cover (r:=r) (w:=literalWidth) u a.val.2.val hg small k
    exact ⟨fr q,List.mem_map.mpr ⟨q,hq,rfl⟩,j,hj,hk⟩

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnTileSemantic
section
/-! # Scalar meaning of the emitted reconstruction row of a real terminal tile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t
local notation "lane" => groupedLane G V hV groups copies count
include hV in
theorem tile_room : r*(2*w₀+R*link) ≤ V*g := gridRoom G hV
local notation "room" => tile_room G hV
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) (BlockHosts.groupOwner (N := FineView.layout N lane) (V := V) h)
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

/-- The appended physical row ID is the sparse exterior slot selected by the fixed four-slot naming. -/
theorem tile_piece_id (c : Cables R r w₀ link g) :
    (edge) (.inr c) = FourSlot.pieceOrdinal old V hg small (by omega) room c := rfl

variable {σ : Type*} {W : ℕ} (f : Inputs σ (groups*V) (old+4*(R+1)*V) ((R+1)*V) W)
    (x : σ → Bool) (owner : N.Site → ℕ)

/-- Values of the physical endpoint columns consumed by the tile fragment frame. -/
structure TileColumns : Prop where
  /-- The name of the site that originally hosts the grouped input port. -/
  site : ∀ p, value (x ∘ f.owner (finProdFinEquiv p)) = owner (N.attach p)
  /-- The old site-local input offset of the entire grouped port. -/
  original : ∀ v (a : Attached N v), value (x ∘ f.oldStart (finProdFinEquiv a.val)) =
    portStart N oldEdge oldPort v a
  /-- The new site-local offset of each remaining port. -/
  live : ∀ v (a : Attached out v), value (x ∘ f.newStart (.inr (port a.val))) =
    portStart out edge port v a
  /-- The new site-local offset of the low endpoint, including a shared loop. -/
  source : ∀ c : Cables R r w₀ link g, value (x ∘ f.newStart (Layer.edgeEnd (edge (.inr c)) true)) =
    wireStart out edge port ((out).src (.inr c)) ⟨.inr c,Or.inl rfl⟩
  /-- The new site-local offset of the high endpoint, including a shared loop. -/
  dest : ∀ c : Cables R r w₀ link g, value (x ∘ f.newStart (Layer.edgeEnd (edge (.inr c)) false)) =
    wireStart out edge port ((out).dst (.inr c)) ⟨.inr c,Or.inr rfl⟩

variable (v : N.Site) (a : Attached N v) (i : Fin copies)
local notation "u" => (tm).symm (a.val.1,i)
local notation "runspec" => TileRuns.Run R r w₀ link g u a.val.2.val
local notation "readAt" => copyRead G hV count N h hg oldEdge oldPort edge port v a i
local notation "fr" => fragment G hV count N h hg oldEdge oldPort edge port v a i
local notation "itemAt" => item count u a.val.2 old hg small room

include hg in
private theorem endpoint_at (s : Bool) (c : Cables R r w₀ link g) (j : Fin (cableWidth c)) (k : Fin g)
    (hk : TileRuns.lookup u a.val.2.val k = some (.inr (s,⟨c,j⟩))) :
    (if s then (out).dst (.inr c) else (out).src (.inr c)) = v := by
  have eq := (lookup_grouped_iff G hV count hg a.val i k (.inr (s,⟨c,j⟩))).mp hk
  have ht := (congrArg (fun p : Σ _ : Fin groups × Fin V, Fin (copies*g) => N.attach p.1) eq).trans a.property
  have endSite := (h.bundle.atEnd c s j).symm.trans ht
  cases s <;> exact endSite

/-- The live endpoint operand in a positive physical range is the source of the real affine `Grid.fragment`. -/
theorem tile_source (cols : TileColumns G hV count N h hg small oldEdge oldPort f x owner)
    (q : runspec) (pos : 0 < q.width) :
    (itemAt q).endpoint.map (fun e => value (x ∘ f.newStart e)+(itemAt q).displacement) = (fr q).source := by
  have fit := q.fit
  have low : q.first < g := by omega
  let k : Fin g := ⟨q.first,low⟩
  have live := q.read 0 pos k (Nat.add_zero _).symm
  simp only [fragment,dite_eq_left low]
  change _ = (readAt k).map Fin.val
  cases kind : q.kind with
  | zero =>
    rw [kind] at live
    rw [copyRead_zero G hV count N h hg oldEdge oldPort edge port v a i k live]
    simp [item,kind]
  | «free» =>
    rw [kind] at live
    obtain ⟨z,hz⟩ := live
    obtain ⟨p,eq,rd⟩ := copyRead_free G hV count N h hg oldEdge oldPort edge port v a i k z hz
    have dest := cols.live v p
    change value (x ∘ f.newStart (.inr (finProdFinEquiv p.val))) = _ at dest
    rw [eq] at dest
    simp only [item,kind,Option.map_some,rd,dest,k]
    rfl
  | cable side c =>
    rw [kind] at live
    obtain ⟨j,hj,hj'⟩ := live
    obtain ⟨e,eq,rd⟩ := copyRead_cable G hV count N h hg oldEdge oldPort edge port v a i k side c j hj'
    simp only [hj,Nat.add_zero] at rd
    rw [rd]
    have vt := endpoint_at G hV count N h hg v a i side c j k hj'
    obtain ⟨z,inc⟩ := e
    change z = Sum.inr c at eq
    subst z
    have named : (edge) (.inr c) = FourSlot.pieceOrdinal old V hg small (by omega) room c := rfl
    cases side
    · change (out).src (.inr c) = v at vt
      subst v
      have hs := cols.source c
      rw [named] at hs
      simp only [item,kind,Bool.not_false,Option.map_some,Nat.add_zero]
      exact congrArg some hs
    · change (out).dst (.inr c) = v at vt
      subst v
      have hs := cols.dest c
      rw [named] at hs
      simp only [item,kind,Bool.not_true,Option.map_some,Nat.add_zero]
      exact congrArg some hs

/-- A parsed public tile item is the scalar-valued site name and the true old-port fragment after its two old offsets are added. -/
theorem tileItem_parsed (cols : TileColumns G hV count N h hg small oldEdge oldPort f x owner)
    (q : runspec) (pos : 0 < q.width) :
    f.parsed x (itemAt q) = ⟨owner v,⟨portStart N oldEdge oldPort v a+(i.val*g+q.first),q.width,(fr q).source⟩⟩ := by
  have team := (tm).apply_symm_apply (a.val.1,i)
  have previous := cols.original v a
  have site := (cols.site a.val).trans (congrArg owner a.property)
  have target := tile_source G hV count N h hg small oldEdge oldPort f x owner v a i cols q pos
  change Fragment.Parsed.mk _ (Interval.mk _ _ _) = _
  congr 1
  · simpa only [item,team,Prod.mk.eta] using site
  · congr 1
    · simpa only [item,team,Prod.mk.eta] using congrArg (·+(i.val*g+q.first)) previous

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnWireRoster
section
/-! # The true old-wire incidence roster in the exterior sewing fragment rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open Crossing Inherited CellAddressCircuit CellAddressPhysical ParseBatchSort
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open scoped Classical

variable {D : ℕ} {A : Type} {bits : A → ℕ} (L : Network D A bits)

/-- One live source interval for each positive-width old cable at a physical site. -/
abbrev Incidences := Σ v : L.Site, {z : Incident L v // 0 < L.width z.val}

variable {m : ℕ} (edgeID : L.Edge ↪ Fin m)

/-- The source owns a loop's unique row. Every other cable has two distinct physical ends. -/
noncomputable def index (a : Incidences L) : Fin (2*m) :=
  ordinal (edgeID a.2.val.val,decide (L.src a.2.val.val = a.1))

/-- Different positive physical incidences get different source slots. -/
theorem index_injective : Function.Injective (index L edgeID) := by
  rintro ⟨v,⟨⟨e,he⟩,we⟩⟩ ⟨u,⟨⟨f,hf⟩,wf⟩⟩ eq
  have pair := ordinal.injective eq
  have ef : e=f := edgeID.injective (congrArg Prod.fst pair)
  subst f
  have side : decide (L.src e=v) = decide (L.src e=u) := congrArg Prod.snd pair
  have loc : v=u := by
    by_cases h : L.src e=v
    · have h' : L.src e=u := of_decide_eq_true (side.symm.trans (decide_eq_true h))
      exact h.symm.trans h'
    · have h' : L.src e≠u := of_decide_eq_false (side.symm.trans (decide_eq_false h))
      exact (he.resolve_left h).symm.trans (hf.resolve_left h')
  subst u
  rfl

variable {s n M N C k w : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ]
variable (F : Fields s m n C w k w σ) (B : Fields s M N C w k w τ)
variable (old : σ → τ) (present : Fin m → σ) (retained : Fin m → Fin M)
variable (siteID : L.Site ↪ Fin s) (portID : A ↪ Fin n) (x : τ → Bool)
variable (beforeOK : Views.EndpointData L F siteID edgeID portID (x ∘ old))
variable (occupied : ∀ i, x (old (present i)) = true ↔ i ∈ Set.range edgeID)

include beforeOK occupied in
/-- The active set of the actual sparse gate frame is precisely the image of the
positive physical incidences, including on padded directories with empty slots. -/
theorem active_range (i : Fin (2*m)) :
    Fragment.active ((frame F B old present retained).eval x) i = true ↔ i ∈ Set.range (index L edgeID) := by
  obtain ⟨⟨a,src⟩,rfl⟩ := ordinal.surjective i
  rw [frame_active]
  constructor
  · rintro ⟨occ,pos,side⟩
    obtain ⟨e,rfl⟩ := (occupied a).mp occ
    have hp : 0<L.width e := (beforeOK.edge e) ▸ pos
    cases src with
    | true => exact ⟨⟨L.src e,⟨⟨e,Or.inl rfl⟩,hp⟩⟩,by simp [index]⟩
    | false =>
      have unequal := side.resolve_left (by decide)
      have diff : L.src e ≠ L.dst e := by
        intro h
        apply unequal
        change value ((x ∘ old) ∘ F.ptr (.inl (.inl (edgeID e)))) =
          value ((x ∘ old) ∘ F.ptr (.inl (.inr (edgeID e))))
        rw [beforeOK.src,beforeOK.dst,h]
      exact ⟨⟨L.dst e,⟨⟨e,Or.inr rfl⟩,hp⟩⟩,by simp [index,diff]⟩
  · rintro ⟨⟨v,⟨⟨e,hv⟩,hp⟩⟩,eq⟩
    have same := ordinal.injective eq
    have ea : edgeID e=a := congrArg Prod.fst same
    have sa : decide (L.src e=v)=src := congrArg Prod.snd same
    subst a
    subst src
    refine ⟨(occupied _).mpr ⟨e,rfl⟩,(beforeOK.edge e).symm ▸ hp,?_⟩
    by_cases hs : L.src e=v
    · exact Or.inl (decide_eq_true hs)
    · right
      have hd := hv.resolve_left hs
      change value ((x ∘ old) ∘ F.ptr (.inl (.inl (edgeID e)))) ≠ value ((x ∘ old) ∘ F.ptr (.inl (.inr (edgeID e))))
      rw [beforeOK.src,beforeOK.dst]
      exact fun h => hs ((siteID.injective (F.sites.injective (Fin.ext h))).trans hd)

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnWireImage
section
/-! # Exact physical cable intervals in the actual exterior-sewn directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open Crossing Inherited CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open scoped Classical

variable {D s m n C k w : ℕ} {A : Type} [Fintype A] {bits : A → ℕ} (L : Network D A bits)
variable (siteID : L.Site ↪ Fin s) (edgeID : L.Edge ↪ Fin m) (portID : A ↪ Fin n)
variable {σ : Type} [Fintype σ] (F : Fields s m n C w k w σ) (p : Params) (name : ℕ → ℕ → ℕ)
variable (present : Fin m → σ)

/-- The stable appended cable rectangle begins after all retained cable slots. -/
def retainedRow (m extra : ℕ) (i : Fin m) : Fin (m+extra) := finSumFinEquiv (.inl i : Fin m ⊕ Fin extra)

/-- The public four-word fragment rows on the concrete pre-sew and appended post-sew fields. -/
noncomputable def sewnFrame : Frame (σ ⊕ Bool) (Fragment.Pin (2*m) w) :=
  frame F (FieldExport.fields F p name) Sum.inl present (retainedRow m p.slots)

variable (hp : p.Valid) {P : Type} (lane : P ↪ Σ a, Fin (bits a))
variable {physical : PublicPort p.R p.processors p.literal p.link ≃ P}
variable (hosts : BlockHosts (FineView.layout L lane) physical p.g)
variable (x : σ ⊕ Bool → Bool)
variable (pre : Views.EndpointData L F siteID edgeID portID (x ∘ Sum.inl))
variable (post : Views.EndpointData (finalLayout p hosts) (FieldExport.fields F p name)
    siteID (mergedEdges p hp edgeID) finProdFinEquiv.toEmbedding x)
variable (oldFit : ∀ v, incoming L v < 2^w) (newFit : ∀ v, incoming (finalLayout p hosts) v < 2^w)

local notation3 (prettyPrint := false) "interval" => wireInterval L lane hosts.bundle (fun _ : FreeBlock p.R p.sites => p.g)
  hosts.groupOwner edgeID portID (mergedEdges p hp edgeID) finProdFinEquiv.toEmbedding

include pre post oldFit newFit in
/-- At its genuine row the decoded fragment is exactly the old cable's affine interval,
with the source ordinal taken at the same site's new sparse cable slot. -/
theorem sewn_parse (v : L.Site) (z : Incident L v) :
    Fragment.parse ((sewnFrame F p name present).eval x) (ordinal (edgeID z.val,decide (L.src z.val=v))) =
      ⟨(F.sites (siteID v)).val,interval v z⟩ := by
  let src := decide (L.src z.val=v)
  let output := finalLayout p hosts
  let rows := mergedEdges p hp edgeID
  let newWire : Incident output v := ⟨.inl z.val,z.property⟩
  have oldStart := Views.incident_value L F siteID edgeID portID pre oldFit v z
  have newStart := Views.incident_value output (FieldExport.fields F p name) siteID rows finProdFinEquiv.toEmbedding
    post newFit v newWire
  have owner : value ((x ∘ Sum.inl) ∘ F.ptr (Layer.edgeEnd (edgeID z.val) src)) = (F.sites (siteID v)).val := by
    by_cases h : L.src z.val=v
    · simpa only [src,h,decide_true,Layer.edgeEnd,ite_true] using (pre.src z.val).trans (congrArg (fun u => (F.sites (siteID u)).val) h)
    · simpa only [src,h,decide_false,Layer.edgeEnd,Bool.false_eq_true,ite_false] using (pre.dst z.val).trans
        (congrArg (fun u => (F.sites (siteID u)).val) (z.property.resolve_left h))
  have moved : rows newWire.val = retainedRow m p.slots (edgeID z.val) := rfl
  change value (fun j => (Views.frame (FieldExport.fields F p name)).eval x
    (.inl (Layer.edgeEnd (rows newWire.val) src),j)) = wireStart output rows finProdFinEquiv.toEmbedding v newWire at newStart
  rw [moved] at newStart
  rw [sewnFrame,frame_parse]
  change Fragment.Parsed.mk (value ((x ∘ Sum.inl) ∘ F.ptr (Layer.edgeEnd (edgeID z.val) src)))
    ⟨value (fun j => (Views.frame F).eval (x ∘ Sum.inl) (.inl (Layer.edgeEnd (edgeID z.val) src),j)),
     value ((x ∘ Sum.inl) ∘ F.edgeWidth (edgeID z.val)),some (value (fun j => (Views.frame (FieldExport.fields F p name)).eval x
      (.inl (Layer.edgeEnd (retainedRow m p.slots (edgeID z.val)) src),j)))⟩ = _
  rw [owner,oldStart,pre.edge,newStart]
  rfl

private theorem projected {n w : ℕ} (y : Fragment.Pin n w → Bool) (v : ℕ) :
    Fragment.siteRuns v (Fragment.list y) =
      ((List.finRange n).filter (fun i => Fragment.active y i && decide ((Fragment.parse y i).site=v))).map
        (fun i => (Fragment.parse y i).run) := by
  unfold Fragment.siteRuns Fragment.list
  induction List.finRange n with
  | nil => rfl
  | cons i l ih =>
    cases h : Fragment.active y i <;> by_cases hs : (Fragment.parse y i).site=v <;> simp [h,hs,ih]

variable (live : ∀ i, x (.inl (present i)) = true ↔ i ∈ Set.range edgeID)

include pre post oldFit newFit live in
/-- Filtering the actual enabled rows at one named site gives precisely its positive-width
old cable intervals in any duplicate-free enumeration of that site's true incident cables. -/
theorem sewn_siteRuns (v : L.Site) (wires : List (Incident L v)) (nodup : wires.Nodup)
    (all : ∀ z, z ∈ wires) :
    (Fragment.siteRuns (F.sites (siteID v)).val (Fragment.list ((sewnFrame F p name present).eval x))).Perm
      ((wires.filter (fun z => decide (0<L.width z.val))).map (interval v)) := by
  let y := (sewnFrame F p name present).eval x
  let owner := (F.sites (siteID v)).val
  let key (z : Incident L v) := ordinal (edgeID z.val,decide (L.src z.val=v))
  let on := (List.finRange (2*m)).filter (fun i => Fragment.active y i && decide ((Fragment.parse y i).site=owner))
  let pos := wires.filter fun z => decide (0<L.width z.val)
  have unique : Function.Injective key := fun a b h => Subtype.ext (edgeID.injective (congrArg Prod.fst (ordinal.injective h)))
  have enabled := active_range L edgeID F (FieldExport.fields F p name) Sum.inl present (retainedRow m p.slots)
    siteID portID x pre live
  have parse := sewn_parse L siteID edgeID portID F p name present hp lane hosts x pre post oldFit newFit
  have mem (i) : i ∈ on ↔ i ∈ pos.map key := by
    simp only [on,List.mem_filter,List.mem_finRange,true_and,Bool.and_eq_true,decide_eq_true_eq,List.mem_map,pos]
    constructor
    · rintro ⟨h,here⟩
      obtain ⟨⟨u,⟨z,hz⟩⟩,rfl⟩ := (enabled i).mp h
      have pz := parse u z
      have he : (F.sites (siteID u)).val = owner := (congrArg Fragment.Parsed.site pz).symm.trans here
      have eq : u=v := siteID.injective (F.sites.injective (Fin.ext he))
      subst u
      exact ⟨z,⟨all z,hz⟩,rfl⟩
    · rintro ⟨z,⟨_,hz⟩,rfl⟩
      exact ⟨(enabled (key z)).mpr ⟨⟨v,⟨z,hz⟩⟩,rfl⟩,congrArg Fragment.Parsed.site (parse v z)⟩
  have eq := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) ((nodup.filter _).map unique)).mpr mem
  rw [projected]
  change (on.map (fun i => (Fragment.parse y i).run)).Perm (pos.map (interval v))
  have out := eq.map fun i => (Fragment.parse y i).run
  rw [List.map_map] at out
  exact out.trans (List.Perm.of_eq (List.map_congr_left fun z _ => congrArg Fragment.Parsed.run (parse v z)))

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0020
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointReaderValue
section
/-! # The actual matrix entry left on a globally accepted physical assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM TeamContraction CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped Classical

variable {dim box lanes selectors symbols w n : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    {gen : Fragment IO} (S : PositiveTeam id gen n w)

/-- The unique returning deterministic subtotal computation on a passing
prepared assignment. Its output memory contains the serialized totals. -/
noncomputable def finish (p : S.Prefix) (ok : S.tallyReturns p) :
    Returns (finishExpansion signedOccurrences) S.pub (install gen n S.routines)
      (cellBank S.pub (install gen n S.routines) p.2.val.2.1 p.2.val.2.2) p.2.val.2.2 :=
  ok.some

/-- A returning nonlead tally has exactly the unit continuation weight. -/
theorem other_reader_one (p : S.Prefix) (ok : S.tallyReturns p)
    (other : (S.finish p ok).val.2.2 (S.pub 0).val ≠ 0) : S.readerWeight p = 1 :=
  Diagonal.tallyValue_otherTeam _ _ _ _ signedOccurrences signedOccurrences_deterministic (by decide)
    (S.finish p ok).property other

end RoutingISA.Evaluator.PositiveTeam

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator
open BorderVNP.Cube
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {teamPred r multBits tally w pin exp : ℕ} (reader : ChosenReader chart (teamPred+1) r multBits tally w pin)

local notation "h" => pairedTableParameters (k+1) s
local notation "query" => Board.Physical h pin tally (G.Entry ⊕ ι)
local notation "guess" reader => Guess (Fin h) (ChosenReader.gridRank reader) (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)

/-- Physical lead-team receipt on the native memory produced by its genuine
finished subtotal stage. Its fields name actual locations and bytes, not
an assertion that a contraction or a matrix has the desired value. -/
structure ReaderImage (pub : Arg → Word w) (out : Memory w)
    (rowBits colBits : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (μ : Fin (pairedTableParameters (k+1) s) →₀ ℕ) (δ : G.Entry ⊕ ι → ℕ) where
  /-- Packed reader's public work registers and source addresses. -/
  base : ℕ
  /-- Start of the native residue entry's working region. -/
  entry : ℕ
  /-- Packed literal containing its actual gate program. -/
  dense : ℕ
  /-- Substituted binary index. -/
  row : ℕ
  /-- Live binary index. -/
  col : ℕ
  /-- Binary subtotal word array. -/
  totals : ℕ
  /-- The same extended directory stored in the native packet. -/
  extension : Fin 81 → Word w
  /-- Physical output of the finite-field staged reader is allocated in this word range. -/
  layout : DiagonalResidueRAM.Layout base entry dense
    (sourceAddress row col totals ∘ (Fintype.equivFin query).symm) (Fintype.card (guess reader)) reader.gates w
  /-- The startup frame fits the public address space. -/
  frame : (pub 0).val+30 < 2^w
  /-- Native read of the finite circuit header. -/
  control : packFrame pub out dense entry (6+3*reader.gates+Fintype.card query)
  /-- The bytes of the actual advised circuit remain at the addressed memory range. -/
  literal : DiagonalTallyBits.WordsAt out dense ((reader.nativePacket base entry row col totals extension).entry.map wordBits)
  /-- Every named original bit of the substituted row is present. -/
  rowImage : ∀ j, out (row+j.val) = wordBit w (rowBits j)
  /-- Every original bit of the independent live column is present. -/
  colImage : ∀ j, out (col+j.val) = wordBit w (colBits j)
  /-- The accumulated parameter exponents occupy their numbered coordinates. -/
  powers : ∀ (i : Fin h) (j : Fin tally), out (totals+i.val*tally+j.val) = wordBit w ((μ i).testBit j.val)
  /-- Every gadget coordinate is the true sum of its occurrence multiplicities. -/
  gadgets : ∀ (i : G.Entry ⊕ ι) (j : Fin tally), out (totals+(h+(Fintype.equivFin (G.Entry ⊕ ι) i).val)*tally+j.val) =
    wordBit w ((δ i).testBit j.val)

variable {dim box lanes selectors symbols n : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    {gen : Fragment IO} (S : Fin (teamPred+1) → PositiveTeam id gen n w)
    (joint : ∀ a : (u : Fin (teamPred+1)) → (S u).Prefix,
      JoinedCells (fun u => (S u).pub) (fun u => (S u).postMemory) (fun u => (S u).generated) a)
    (a : PositiveAssignment S joint) (ok : positivePass S joint a)

/-- Reduction of this actual accepted joint term. All nonlead subtotal
continuations return one. The lead team's genuine circuit handles the
independently guessed raw pin, including out-of-range codes. -/
theorem joint_entry (rowBits : Fin ((h+2)*pin) → Bool) (j : Index (Fin (Module.finrank (ZMod R.p) chart.E))
    (Fin h) (chart.pinRadius (teamPred+1) r)) (t : Tally (Fin (teamPred+1)) (Fin h) (G.Entry ⊕ ι) exp)
    (sign : (joint a.1).privateWeight a.2 = 1)
    (team : ∀ u, ((S u).finish (a.1 u) (ok.2 u)).val.2.2 ((S u).pub 0).val = u.val)
    (I : ReaderImage reader (S 0).pub ((S 0).finish (a.1 0) (ok.2 0)).val.2.2 rowBits
      ((boxPinCodec h reader.rankFits reader.boxFits).encode j) t.exponents (fun l => ∑ u, t.counts u l))
    (range : ResidueIndex.Fits (chart.pinRadius (teamPred+1) r) (parameterShift t.exponents))
    (widthP : ∀ i, t.exponents i < 2^tally)
    (multiplicity : ∀ l, ∑ u, t.counts u l < 2^multBits)
    (widthG : ∀ l, ∑ u, t.counts u l < 2^tally) :
    let codec := boxPinCodec h reader.rankFits reader.boxFits
    (positiveAssignmentWeight S joint a : ZMod R.p) = (codec.decode rowBits).elim 0 fun i =>
      entryWeight R.p (Module.finBasis (ZMod R.p) chart.E) (chart.pinRadius (teamPred+1) r) (R.p^reader.power)
        (pow_pos R.prime.pos reader.power) (signedEquations chart.E k s ord chart.advice) t.exponents i j
        (t.coefficient chart.gadgets) := by
  intro codec
  unfold positiveAssignmentWeight
  rw [sign,one_mul,Finset.prod_eq_single (0 : Fin (teamPred+1))]
  · have read := reader.tallyValue_entry (S 0).pub _ _ _ signedOccurrences signedOccurrences_deterministic (by decide)
      ((S 0).finish (a.1 0) (ok.2 0)).property (Fin.ext (team 0)) I.base I.entry I.dense I.row I.col I.totals I.extension
      I.layout I.frame I.control I.literal rowBits (codec.encode j) t.exponents (fun l => ∑ u, t.counts u l)
      I.rowImage I.colImage I.powers I.gadgets range widthP multiplicity widthG
    have back : (boxPinCodec h reader.rankFits reader.boxFits).decode (codec.encode j) = some j :=
      (codec.decode_eq_some (codec.encode j) j).mpr rfl
    change _ = (codec.decode rowBits).elim 0 _ at read
    simp only [back,Option.elim_some] at read
    refine read.trans ?_
    unfold Tally.coefficient
    congr 1
  · intro u _ other
    exact (S u).other_reader_one (a.1 u) (ok.2 u) (fun eq => other (Fin.ext ((team u).symm.trans (congrArg Fin.val eq))))
  · simp

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalProfilePaidTags
section
/-! # The paid box reports the selected tagged entries, before evaluating their scalars -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.PaidSite

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals PaidBox Diagonal.CellEntries

open scoped Classical

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {D m ne np : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type*} [Fintype P] {bits : P → ℕ}
    {Param Gadget : Type*} (e : PaidIdentity K D m) (src : Pack D P bits (Entry Param Gadget))
    (field : src.layout.Tables K) {A : Type} [Fintype A] (bin : src.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : src.layout.Edge → Bool) (first : Fin D × Bool)
    (q : ProfileCounts e (blocks src.layout bin perm m)) (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
    (a : A) (i : Fin e.count) (v : (e.net i).Site)

local notation3 "p₀" => (⟨src.layout,field⟩ : Pack D P bits K)
local notation3 "G₀" => (output e p₀ bin perm positive first q).layout
local notation3 "here₀" => PaidPhysical.site e p₀ bin perm positive first q a i v

/-- Every local assignment has exactly one successful staging word and reports exactly
the scalar positions occurring in its tagged product, including repeated positions. -/
theorem tag_read (edgeID : (G₀).Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (z : ∀ c : Incident G₀ here₀, Fin ((G₀).width c.val) → Bool)
    (x : ∀ u : Attached G₀ here₀, Fin (bits u.val) → Bool) :
    Nonempty ((physical e p₀ bin perm positive first q a i v edgeID portID (num ∘ pos)).TagRead (inputWords G₀ edgeID portID here₀ z x) (fun _ => True)
      ((roundTags src bin perm e pos positive first q).table here₀ z x) num) := by
  let wires := extendWires G₀ here₀ z
  let ext := extendPorts G₀ here₀ x
  have hz : (fun c : Incident G₀ here₀ => wires c.val) = z := by
    funext c k
    simp only [wires,extendWires,dite_eq_left c.property]
  have hx : (fun u : Attached G₀ here₀ => ext u.val) = x := by
    funext u k
    simp only [ext,extendPorts,dite_eq_left u.property]
  let selected (j : Fin ((q a).val i)) := pos (selectedEntry e i v (q a).val
    (PaidPhysical.profileWires e p₀ bin perm positive first q a wires) j)
  let words := inputWords G₀ edgeID portID here₀ z x
  let canon := canonicalWork ((q a).val i) (incoming G₀ here₀) e i v
    (starts e p₀ bin perm positive first q a i v edgeID portID) words
  let seen := List.ofFn fun j => (false,some (num (selected j)))
  let tagged : (G₀).Tables (Entry Param Gadget) := (roundTags src bin perm e pos positive first q).table
  have ht := PaidPhysical.tagged_read e src field bin perm positive first q pos a i v wires ext
  change tagged here₀ (fun c : Incident G₀ here₀ => wires c.val) (fun u : Attached G₀ here₀ => ext u.val) = ∏ j, gadget (Param := Param) (selected j) at ht
  rw [hz,hx] at ht
  change Nonempty ((physical e p₀ bin perm positive first q a i v edgeID portID (num ∘ pos)).TagRead words
    (fun _ => True) (tagged here₀ z x) num)
  rw [ht]
  have pass : (∏ j, gadget (Param := Param) (selected j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => WithZero.coe_ne_zero
  refine ⟨⟨canon,seen,trivial,?_,fun _ => PaidPhysical.observed_count (Param := Param) selected num⟩⟩
  intro g os _
  have h := physical_work_iff e p₀ bin perm positive first q a i v edgeID portID (num ∘ pos) wires ext g os
  rw [hz,hx] at h
  exact h.trans ⟨fun h => ⟨pass,h⟩,And.right⟩

end Packing.Inherited.PaidSite

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundDenseExecutionRecords
section
/-!
# Record certificates on the actual publicly normalized site execution

The fixed source path contributes the record factor of each selected dense
physical stage. The machine contributes the concrete destination numbering
of each true histogram. Both per-tile assertions are evaluated on those
same physical states, with the original leaf records supplied independently
at each occurrence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open BorderVNP.Cover BorderVNP.Crossing BorderVNP.Shortening BorderVNP.Epoch BorderVNP.Epoch.Round
open BorderVNP.Shortening.Adaptive
open scoped Classical BorderVNP.Epoch.Cube

attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}

namespace SiteSchedule

/-- Uniform per-tile record multiplier fixed before the layout, level, field entries or ordinal. -/
noncomputable def recordFactor (S : SiteSchedule e) :=
  epochRecordFactor (Cube D) S.budget S.radius (fun i => (S.source.pattern i).record*S.fanIn) S.finalCap

/-- The input stage occupies exactly the prescribed higher congruence level. -/
theorem start_level (S : SiteSchedule e) (d : ℕ) : S.level d 0 = S.high d := by
  let w := fun i => (S.source.pattern i).word
  change Levels.level w (S.high d-S.drop) S.last 0 = _
  rw [Levels.start]
  change S.high d-S.drop+S.drop = S.high d
  unfold high
  omega

end SiteSchedule

namespace SiteExecution

variable {S : SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Mch : SiteMachine S d P bits}
  {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : SiteExecution S Mch input route)

/-- The original input record maps on the actual site network passed to the subdivision. -/
def inputFields (fields : ∀ i, RecordData (input i).layout) (i : Fin (S.fanIn^S.rounds)) :
    RecordData (run.initialSites i).pack.layout :=
  cast (congrArg (fun p : Pack D P bits K => RecordData p.layout) (run.originalPack i).symm) (fields i)

/-- The real record maps installed on the ordinary flat network of this original histogram ordinal. -/
noncomputable def recordFields (fields : ∀ i, RecordData (input i).layout) (q : Mch.F.Hist run.flat) :
    RecordData (flattenPack S.rounds (Mch.F.terminal run.flat q).pack).layout :=
  let r := Mch.F.siteRecords Mch.saveNames run.flat run.initialSites (run.inputFields fields) q
  ⟨r.prior,r.payload⟩

/-- Transfer the stated original per-tile cap through the actual starting route equality. -/
theorem inputFields_bound (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) :
    ∀ i t, @localRecords D (Port S.fanIn P 0) (portFintype (P := P)) (width bits S.fanIn 0)
      (run.initialSites i).pack.layout ex (run.inputFields fields i).prior (run.inputFields fields i).payload
      (fun v => reduceMove (S.level d 0) ((run.initialSites i).routes.origin v) = t) ≤ M := by
  intro i
  exact RecordData.transfer_site_cap (S.start_level d) (run.originalPack i) (run.originalRoutes i) (fields i) ex M
    (fun t => by
      have heq : (portFintype (P := P) (k := S.fanIn) (b := 0) : Fintype P) = ‹Fintype P› := Subsingleton.elim _ _
      change @localRecords D P (portFintype (P := P) (k := S.fanIn) (b := 0)) bits (input i).layout ex
        (fields i).prior (fields i).payload (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M
      rw [heq]; exact hm i t)

/-- Uniform terminal bound on the installed public and expanded fields of the same flat
summands as the exact normalized tensor expansion. -/
theorem recordCertificate (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) :
    ∀ (q : Mch.F.Hist run.flat) t, 1+localRecords (flattenPack S.rounds (Mch.F.terminal run.flat q).pack).layout ex
      (run.recordFields fields q).prior (run.recordFields fields q).payload
      (fun v => reduceMove (d+1) ((run.out q).routes.flatten.origin v) = t) ≤ S.recordFactor*(1+M) := by
  intro q t
  exact Mch.F.siteRecords_bound Mch.saveNames (fun i => (S.source.pattern i).record) Mch.records
    run.flat run.initialSites (run.inputFields fields) ex M (run.inputFields_bound fields ex M hm) q (run.out q) t

/-- The retained fields on the ordinary external-slot layout at the execution's own
enumerated public summand number. -/
noncomputable def expansionRecords (fields : ∀ i, RecordData (input i).layout) (j : Fin run.expansion.terms) :
    RecordData (run.expansion.pack j).layout := run.recordFields fields (run.enum j)

/-- Both record modes obey the fixed multiplier on the same finite enumeration of the
ordinary site packs that appears in the execution's tensor identity. -/
theorem expansionRecords_bound (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) :
    ∀ (j : Fin run.expansion.terms) t, 1+localRecords (run.expansion.pack j).layout ex
      (run.expansionRecords fields j).prior (run.expansionRecords fields j).payload
      (fun v => reduceMove (d+1) ((run.expansion.routes j).origin v) = t) ≤ S.recordFactor*(1+M) :=
  fun j => run.recordCertificate fields ex M hm (run.enum j)

/-- The same cap throughout every original normalized physical subtree, counting the
actual records installed by its selected cuts and second row numberings. -/
theorem intermediateRecordCertificate (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M)
    (n : ℕ) (hn : n ≤ S.rounds) (pick : Fin (S.fanIn^n) → Fin (S.fanIn^S.rounds))
    (q : Mch.F.FlatHist n hn (run.flat ∘ pick)) :
    RecordsWithin (Mch.F.flatPack n hn (run.flat ∘ pick) q)
      (Mch.F.replayRecords Mch.saveNames n hn (run.flat ∘ pick)
        (fun i => (run.initialSites (pick i)).installedData (run.inputFields fields (pick i))) q) ex
      (S.recordFactor*(1+M)) :=
  Mch.F.intermediateSiteRecords_bound Mch.saveNames (fun i => (S.source.pattern i).record) Mch.records S.finalCap
    run.flat run.initialSites (run.inputFields fields) ex M (run.inputFields_bound fields ex M hm) n hn pick q

end SiteExecution
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSpecializedDenseSiteEpoch
section
/-! # Cross-field replay on the physical dense site epoch

The reference field determines every sorted cable slot, sample selector and minimizing
terminal motion. Independent input tags and a relation-preserving specialization of
the crossing entries are installed on those same layouts. The summation uses the
execution's own enumeration of dense histories.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseSiteReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing
open PackedHistoryCircuit.Normalized
open scoped Classical BigOperators BorderVNP.Epoch.Cube

attribute [local instance] portFintype

variable {D m d exp : ℕ} [NeZero D] {K E Team Param Gadget P : Type} [Field K] [Field E]
  [Fintype Team] [Fintype Param] [Fintype P] {bits : P → ℕ}
  {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {M : PackedHistoryCircuit.Normalized.SiteMachine S d P bits}
  {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : PackedHistoryCircuit.Normalized.SiteExecution S M input route)

/-- Install independent scalar tags through the equality subdivision of the actual leaf. -/
noncomputable def installed (i : Fin (S.fanIn^S.rounds)) (t : Tracked Team Param Gadget exp (input i).layout) :
    Tracked Team Param Gadget exp (run.flat i).val.pack.layout := by
  let data := run.initialSites i
  let original := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let saved := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact saved.tracked ((original.tracked t).subdivide (data.routes.routes S.radius))

/-- The subdivision preserves the evaluated leaf polynomial, for every external assignment. -/
theorem installed_tensor (i : Fin (S.fanIn^S.rounds)) (t : Tracked Team Param Gadget exp (input i).layout)
    (values : Gadget → E) (x : Ports bits) :
    ((installed run i t).valued values).tensor x = (t.valued values).tensor x := by
  let data := run.initialSites i
  let original := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let saved := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact (saved.tracked_tensor _ values x).trans
    (((original.tracked t).subdivide_tensor (data.routes.routes S.radius) values x).trans
      (original.tracked_tensor t values x))

/-- The public stage sends each edge to the dense rank of its actual stored row number. -/
noncomputable def storage (M : PackedHistoryCircuit.Normalized.SiteMachine S d P bits) : DenseReplay.Saved M.F :=
  fun i c q => by
    change Storage ((M.F.stage i c).result e q).pack.layout (M.F.advance i c q).val.pack.layout
    rw [M.stored i c q]
    exact Storage.dense _ (M.after i c (M.F.stage i c) q).number

variable (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (t : ∀ i, Tracked Team Param Gadget exp (input i).layout)

/-- Tagged specialized summand at the finite ordinal of the true stored and flattened
reference site layout, preserving the same row-major external ports and unary labels. -/
noncomputable def term (j : Fin run.expansion.terms) :
    Tracked (Fin (S.fanIn^S.rounds) × Team) Param Gadget exp (run.expansion.pack j).layout :=
  Replay.publicFlat M.F.system (fun _ a => a.val.pack.layout)
    (DenseReplay.move M.F y hy pos (storage M)) S.rounds le_rfl run.flat
    (fun i => installed run i (t i)) (run.enum j)

/-- Evaluate the actual finite set of stored histories on independent tagged leaves
in the specialization field. No geometric choices are made over that field. -/
theorem sum_terms (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports (fun p : Fin (S.fanIn^S.rounds) × P => bits p.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ j, ((term run y hy pos t j).valued values).tensor x := by
  let leaf := fun i => installed run i (t i)
  refine Eq.trans (Finset.prod_congr rfl fun i _ => (installed_tensor run i (t i) values (fun p => x (i,p))).symm) ?_
  refine (Replay.publicFlat_sum M.F.system (fun _ a => a.val.pack.layout)
    (DenseReplay.move M.F y hy pos (storage M)) values (DenseReplay.move_exact M.F y hy pos (storage M) values lookup)
    S.rounds le_rfl run.flat leaf x).trans ?_
  exact (run.enum.sum_comp (fun q => ((Replay.publicFlat M.F.system (fun _ a => a.val.pack.layout)
    (DenseReplay.move M.F y hy pos (storage M)) S.rounds le_rfl run.flat leaf q).valued values).tensor x)).symm

variable (values : Gadget → E)

/-- Use the original site coordinates on the independently valued leaf. -/
noncomputable def inputRoutes (i : Fin (S.fanIn^S.rounds)) :
    SiteRoutes ((t i).valued values) (Cube D) (S.high d) S.budget :=
  (route i).withTables ((t i).valued values).table

/-- Use the reference minimizing motion and actual stored endpoint addresses on the
specialized output. Only the scalar tables have been installed from the specialization. -/
noncomputable def outputRoutes (j : Fin run.expansion.terms) :
    SiteRoutes ((term run y hy pos t j).valued values) (Cube D) (d+1) S.budget :=
  (run.expansion.routes j).withTables ((term run y hy pos t j).valued values).table

/-- Width and spatial concentration are measured on the same true terminal routes. -/
theorem output_measurements (j : Fin run.expansion.terms) :
    let r := outputRoutes run y hy pos t values j
    let shadow := M.F.terminal run.flat (run.enum j)
    r.nonlocalWidth = (run.expansion.routes j).nonlocalWidth ∧
      r.incidenceConcentration = (run.expansion.routes j).incidenceConcentration ∧
      r.nonlocalWidth ≤ S.finalWidth*shadow.length ∧ r.incidenceConcentration ≤ S.finalConcentration*shadow.concentration :=
  ⟨rfl,rfl,(run.out (run.enum j)).width_le,(run.out (run.enum j)).concentration_le⟩

/-- The reference potential inequality applies without changing the density order,
calibrated saving, selected motion or the absolute epoch level. -/
theorem potential_bound (j : Fin run.expansion.terms) :
    (outputRoutes run y hy pos t values j).potential S.weight / (S.fanIn:ℝ)^S.rounds ≤
      maximumLeaf S.positiveFanIn id (fun i => (inputRoutes (route := route) t values i).potential S.weight)/2 +
        S.error*Fintype.card (Cube D → Deck (S.high d+1)) := run.expansion.bound j

/-- Both sparse and expanded input record fields obey the same calibrated bound on
the identical output enumeration and physical row order. -/
theorem records_bound (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (cap : ℕ)
    (hm : ∀ i u, localRecords ((t i).valued values).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((inputRoutes (route := route) t values i).origin v) = u) ≤ cap) :
    ∀ (j : Fin run.expansion.terms) u,
      1+localRecords ((term run y hy pos t j).valued values).layout ex
        (run.expansionRecords fields j).prior (run.expansionRecords fields j).payload
        (fun v => reduceMove (d+1) ((outputRoutes run y hy pos t values j).origin v) = u) ≤
        S.recordFactor*(1+cap) :=
  run.expansionRecords_bound fields ex cap hm

end Diagonal.CellEntries.DenseSiteReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDenseTerminal
section
/-! # Replay over all outer epochs of the sorted physical factory

The dense programs and their reference-field geometry are fixed before the scalar
specialization. Local expansions use the stored sorted cable order. The outer replay
then sums precisely the factory's public histories and the independent hidden
choices of all its bottom bundles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseTerminal

open Crossing Shortening Adaptive Packing Packing.PhysicalEpochs Epoch Epoch.Round Cover
open scoped BigOperators Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m exp : ℕ} [NeZero D] {K E P Team Param Gadget Hidden : Type}
  [Field K] [Field E] [Fintype P] [Fintype Team] [Fintype Param]
  {bits : P → ℕ} {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
  (program : Factory.Dense.Programs S)


variable {start T : ℕ} (deep : (Factory.ofDenseSchedule program).floor+1+(Factory.ofDenseSchedule program).drop*T ≤ start)

/-- The particular dense site execution underlying this active factory node. -/
noncomputable abbrev execution {t : ℕ} (ht : t < T) (child : Fin (Factory.ofDenseSchedule program).fan → (Factory.ofDenseSchedule program).State bits start t) :=
  program.run ((Factory.ofDenseSchedule program).depth start (t+1)-1) ((Factory.ofDenseSchedule program).levels deep ht).1
    (Port (Factory.ofDenseSchedule program).fan P t) (width bits (Factory.ofDenseSchedule program).fan t) (fun i => (child i).pack)
    (fun i => reindexRoutes ((Factory.ofDenseSchedule program).levels deep ht).2.2.symm (child i).route)

/-- Enumerate the team ports at epoch `n` by child indices and then by the original team. -/
noncomputable local instance {n : ℕ} : Fintype (Port (Factory.ofDenseSchedule program).fan Team n) := Replay.batchFinite (Factory.ofDenseSchedule program).fan Team n

variable (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget)

/-- The tagged summands are taken from the original factory node's finite output
ordinal, using the chosen dense saved rows for every internal shortening step. -/
noncomputable def emit (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget) :
    FactoryReplay.Emit (Team := Team) (Param := Param) (Gadget := Gadget) (exp := exp) (bits := bits) (Factory.ofDenseSchedule program) deep :=
  by
    intro t ht child tagged j
    letI : Fintype (Port (Factory.ofDenseSchedule program).fan P t) := portFintype
    exact DenseSiteReplay.term (execution program deep ht child) y hy pos tagged j

/-- Local arithmetic replay on the same finite output indices as the factory's
width and site concentration estimates. -/
theorem correct (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (t : ℕ) (ht : t < T) (child : Fin (Factory.ofDenseSchedule program).fan → (Factory.ofDenseSchedule program).State bits start t)
    (tagged : ∀ i, Tracked (Port (Factory.ofDenseSchedule program).fan Team t) Param Gadget exp (child i).pack.layout)
    (x : Ports (width bits (Factory.ofDenseSchedule program).fan (t+1))) :
    (∏ i, ((tagged i).valued values).tensor (fun p => x (i,p))) =
      ∑ j, ((emit program deep y hy pos t ht child tagged j).valued values).tensor x := by
  let : Fintype (Port (Factory.ofDenseSchedule program).fan P t) := portFintype
  exact DenseSiteReplay.sum_terms (execution program deep ht child) y hy pos tagged values lookup x

variable [Fintype Hidden] (bottom : (Factory.ofDenseSchedule program).State bits start 0)
    (base : Hidden → Tracked Team Param Gadget exp bottom.pack.layout)

/-- Conditioned parameter polynomial and unary positions on the complete actual
outer history, with its specified independent bottom assignments. -/
noncomputable def terminal (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index) (z : Fin ((Factory.ofDenseSchedule program).fan^T) → Hidden) :
    Tracked (Port (Factory.ofDenseSchedule program).fan Team T) Param Gadget exp (((Factory.ofDenseSchedule program).histories deep bottom T).term q).pack.layout :=
  FactoryReplay.terminal (Factory.ofDenseSchedule program) deep (emit program deep y hy pos) bottom base q z

/-- The product of the bottom polynomial sums is the full sum over the reference
factory's actual terminal histories and all independent bottom choices, interpreted
in the scalar field of this branch. -/
theorem terminal_sum (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports (fun q : Fin ((Factory.ofDenseSchedule program).fan^T) × P => bits q.2)) :
    (∏ i, ∑ z : Hidden, ((base z).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ∑ z, ((terminal program deep y hy pos bottom base q z).flat.valued values).tensor x :=
  FactoryReplay.terminal_sum (Factory.ofDenseSchedule program) deep (emit program deep y hy pos) values
    (correct program deep y hy pos values lookup) bottom base x

end Diagonal.CellEntries.DenseTerminal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewDenseFactory
section
/-! # Site ancestry on the actual dense site schedule and every outer branch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Adaptive Packing Packing.PhysicalEpochs Cover Epoch Epoch.Round CellEntries
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m d : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {M : PackedHistoryCircuit.Normalized.SiteMachine S d P bits}
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
    (run : PackedHistoryCircuit.Normalized.SiteExecution S M input route)

/-- Installation in the dense site machine keeps each original vertex
through the measured equality subdivision of that particular input pack. -/
noncomputable def denseInstalledHosts (i : Fin (S.fanIn^S.rounds)) :
    Retains (input i).layout (run.flat i).val.pack.layout := by
  let data := run.initialSites i
  let original := Retains.ofEq (congrArg Pack.layout (run.originalPack i).symm)
  let stored := Retains.ofEq (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact original.trans ((Retains.subdivide data.pack.layout (data.routes.routes S.radius)).trans stored)

/-- The complete dense site epoch keeps the original flat tuple's host
addresses on each of its actual sorted and stored output networks. -/
noncomputable def denseEpochHosts (j : Fin run.expansion.terms) :
    Retains (parallelPacks input).layout (run.expansion.pack j).layout :=
  (Retains.parallel (denseInstalledHosts run)).trans
    (normalizedHosts M.F (DenseSiteReplay.storage M) run.flat (run.enum j))

variable (program : Factory.Dense.Programs S) {start T : ℕ}
    (deep : (Factory.ofDenseSchedule program).floor+1+(Factory.ofDenseSchedule program).drop*T ≤ start)

/-- The chosen active outer profile is the finite output of the physical
dense machine on that tuple. -/
noncomputable def denseFactoryStepHosts : FactoryStepHosts (bits := bits) (Factory.ofDenseSchedule program) deep := by
  intro n hn child
  unfold Factory.epoch
  rw [dite_eq_left hn]
  let F := Factory.ofDenseSchedule program
  let actual := program.run _ (F.levels deep hn).1 _ _ (fun i => (child i).pack)
    (fun i => reindexRoutes (F.levels deep hn).2.2.symm (child i).route)
  exact denseEpochHosts actual

/-- The retained vertex map for every attained profile history of the
actual dense factory, on its true flattened terminal network. -/
noncomputable def denseOuterHosts (bottom : (Factory.ofDenseSchedule program).State bits start 0)
    (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index) :
    Retains (parallelPacks (fun _ : Fin ((Factory.ofDenseSchedule program).fan^T) => bottom.pack)).layout
      (flattenPack T (((Factory.ofDenseSchedule program).histories deep bottom T).term q).pack).layout :=
  factoryOuterHosts (Factory.ofDenseSchedule program) deep (denseFactoryStepHosts program deep) bottom q

variable (bottom : (Factory.ofDenseSchedule program).State bits start 0)
variable (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index)

/-- The actual final cover tile at which this original bottom box is located. -/
noncomputable def denseOriginTile (i : Fin ((Factory.ofDenseSchedule program).fan^T)) (v : bottom.pack.layout.Site) :=
  let F := Factory.ofDenseSchedule program
  let state := (F.histories deep bottom T).term q
  reduceMove (F.depth start T) (state.route.origin ((denseOuterHosts program deep bottom q).site ⟨i,v⟩))

/-- Delivery to the final host of an original grouped port uses the same
tile as delivery to its original private box. -/
theorem denseOriginTile_attach (i : Fin ((Factory.ofDenseSchedule program).fan^T)) (p : P) :
    let F := Factory.ofDenseSchedule program
    let state := (F.histories deep bottom T).term q
    denseOriginTile program deep bottom q i (bottom.pack.layout.attach p) =
      reduceMove (F.depth start T) (state.route.origin ((flattenPack T state.pack).layout.attach (i,p))) := by
  let hosts := denseOuterHosts program deep bottom q
  let state := ((Factory.ofDenseSchedule program).histories deep bottom T).term q
  exact congrArg (fun v => reduceMove _ (state.route.origin v)) (hosts.attach (i,p)).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewDenseSum
section
/-! # The post-sew expansion on the very dense schedule used by the public allocator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.PhysicalEpochs Packing.DeckGrid
open CellEntries TeamContraction ParseBatch
open scoped BigOperators Classical

variable {D m : ℕ} [NeZero D] {K E : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} (program : Factory.Dense.Programs S)
    {R r t pins link inner n : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {start T copies : ℕ}
    (deep : (Factory.ofDenseSchedule program).floor+1+(Factory.ofDenseSchedule program).drop*T ≤ start)
    (count : (Factory.ofDenseSchedule program).fan^T*copies = R+1)
    (bottom : (Factory.ofDenseSchedule program).State (fun _ : Fin (GridHosts.tileCount axes gridDepth) =>
      copies*GridHosts.inputBlockWidth r n axes gridDepth) start 0)
    (installed : bottom.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)
    {Team Param Gadget Hidden : Type} [Fintype Team] [Fintype Param] [Fintype Hidden] {exp : ℕ}
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (base : Hidden → Tracked Team Param Gadget exp bottom.pack.layout)

section

/-- Unary slot owners after the complete public tree of dense epochs. -/
noncomputable local instance denseSewnOwnerFinite {j : ℕ} :
    Fintype (Port (Factory.ofDenseSchedule program).fan Team j) :=
  Replay.batchFinite (Factory.ofDenseSchedule program).fan Team j

/-- The exact tagged network with the dense allocator's real row order, the
physical paired cables and one remaining input word per team and initial site. -/
noncomputable def denseSewnTerm (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index)
    (z : Fin ((Factory.ofDenseSchedule program).fan^T) → Hidden) :=
  factorySewnTerm (Factory.ofDenseSchedule program) G axes gridDepth order position deep count bottom
    installed (denseOuterHosts program deep bottom) (DenseTerminal.terminal program deep y hy pos bottom base)
    hg q z

/-- The exact post-sew formula on the dense, input-sorted profile histories.
The grouped input and the delivered words are those of the physical
processor layout. The original port owners travel through the actual
subdivisions, input sorts, profile insertions and subsequent dense saves. -/
theorem sum_dense_sewn (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth) (pin : Fin pins → Bool)
    (bank : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
      GridHosts.inputBlockWidth r n axes gridDepth))
    (delivered : ∀ p, let a := freeLane hg (GridHosts.gridRoom G Fintype.card_pos) p
      bank a.1 a.2 = freeBits G pin p) :
    (∑ ext : Exterior R r link → Bool, ∏ i : Fin ((Factory.ofDenseSchedule program).fan^T), ∑ z : Hidden,
      ((base z).valued values).tensor (fun p =>
        factoryInputs (Factory.ofDenseSchedule program) G axes gridDepth count pin ext (i,p))) =
      ∑ q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index,
        ∑ z : Fin ((Factory.ofDenseSchedule program).fan^T) → Hidden,
          ((denseSewnTerm program G axes gridDepth order position deep count bottom installed
            y hy pos base hg q z).valued values).tensor bank :=
  sum_factory_sewn (Factory.ofDenseSchedule program) G axes gridDepth order position deep count bottom
    installed (denseOuterHosts program deep bottom) (DenseTerminal.terminal program deep y hy pos bottom base)
    base values (DenseTerminal.terminal_sum program deep y hy pos bottom base values lookup)
    hg pin bank delivered

end
end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSewnTape
section
/-! # The exact substituted parse row on the attained dense histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.SewnTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Packing.PhysicalEpochs Cover TeamContraction
open ExternalSew ExternalSew.GridHosts VPVNP
open scoped BigOperators Classical

set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} (U : Factory.Dense.Programs S)
    {R r pins link k axes gridDepth a regs w ec width s copies T start : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)

/-- The actual registered handoff/sorter wiring with the chosen program and site literals. -/
abbrev wiring (pins : ℕ) := tapeWiring p free
  (Wires.ownerSlots (r := r) (k := regs) (w := w) (e := ec) (W := width)) pins link (k+1) fit

/-- Row-major enumeration of the original batches after these packing stages. -/
noncomputable local instance batchFinite {j : ℕ} :
    Fintype (Port (Factory.ofDenseSchedule U).fan (Fin copies × Unit) j) :=
  Replay.batchFinite (Factory.ofDenseSchedule U).fan (Fin copies × Unit) j

variable (deep : (Factory.ofDenseSchedule U).floor+1+(Factory.ofDenseSchedule U).drop*T ≤ start) (count : (Factory.ofDenseSchedule U).fan^T*copies = R+1)
    (bottom : (Factory.ofDenseSchedule U).State (fun _ : Fin (tileCount axes gridDepth) => copies*(inputBlockWidth r (k+1) axes gridDepth)) start 0)
    (installed : bottom.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => (inputBlockWidth r (k+1) axes gridDepth)) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < (inputBlockWidth r (k+1) axes gridDepth))

/-- Cast the actual zero-literal conditioned table to the public bottom
state selected by the site compiler. -/
noncomputable def base (z : Fin copies → W.Hidden position) :
    Tracked (Fin copies × Unit) (PairedParameters k s) Gadget (Nat.clog 2 (r*(2*k+1)+1)) bottom.pack.layout :=
  (W.bundle position copies z).castLayout installed.symm

/-- The compressed physical network, sewn at its retained exterior hosts.
It depends only on the public history and the original port layout. -/
noncomputable def network (q : ((Factory.ofDenseSchedule U).histories deep bottom T).Index) :
    Network D (FreeBlock R (tileCount axes gridDepth)) (fun _ => inputBlockWidth r (k+1) axes gridDepth) :=
  let L := (flattenPack T (((Factory.ofDenseSchedule U).histories deep bottom T).term q).pack).layout
  let keep := (Retains.parallel (fun _ : Fin ((Factory.ofDenseSchedule U).fan^T) =>
    Retains.ofEq installed.symm)).trans (denseOuterHosts U deep bottom q)
  let h := blockHosts (wiring p fit free pins) axes gridDepth order position
    ((Factory.ofDenseSchedule U).fan^T) copies count L keep
  h.bundle.layout.packExternal (fun _ : FreeBlock R (tileCount axes gridDepth) =>
    inputBlockWidth r (k+1) axes gridDepth) h.groupOwner

/-- The precise tagged tables after all normalized epochs, carrying the
fine-route private choices and the matched physical exterior wires. -/
noncomputable def tags (q : ((Factory.ofDenseSchedule U).histories deep bottom T).Index)
    (z : Fin ((Factory.ofDenseSchedule U).fan^T) → Fin copies → W.Hidden position) :
    Tracked (Port (Factory.ofDenseSchedule U).fan (Fin copies × Unit) T) (PairedParameters k s) Gadget
      (Nat.clog 2 (r*(2*k+1)+1)) (network U p fit position free deep count bottom installed q) :=
  denseSewnTerm U (wiring p fit free pins) axes gridDepth order position deep count bottom installed y hy pos
    (base U p fit W position bottom installed) hg q z

/-- These fully compressed and sewn terms compute the original formal
substitution on the actual installed program literals and each actual pin.
The finite scalar specialization is applied only after the whole geometry
and original fine-route assignments have been fixed. -/
theorem substituted_eq (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (pin : Fin pins → Bool) (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => (inputBlockWidth r (k+1) axes gridDepth)))
    (delivered : ∀ z, let a := freeLane hg (gridRoom (wiring p fit free pins) Fintype.card_pos) z
      bank a.1 a.2 = freeBits (wiring p fit free pins) pin z) :
    substituted E k s (wiring p fit free pins).slot pin = ∑ q : ((Factory.ofDenseSchedule U).histories deep bottom T).Index,
      ∑ z : Fin ((Factory.ofDenseSchedule U).fan^T) → Fin copies → W.Hidden position,
        ((tags U p fit W position free deep count bottom installed y hy pos hg q z).valued values).tensor bank := by
  have eqv := W.tape_bottom (Factory.ofDenseSchedule U) count p fit position values free pin
  refine eqv.trans (Eq.trans ?_ (sum_dense_sewn U (wiring p fit free pins) axes gridDepth order position deep count
    bottom installed y hy pos (base U p fit W position bottom installed) values lookup hg pin bank delivered))
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro z _
  exact (Tracked.castLayout_tensor installed.symm (W.bundle position copies z) values _).symm

end Diagonal.CellEntries.SewnTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNumberedTape
section
/-! # Complete numbered parse-row expansion on the actual physical tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.SewnTape


open Crossing Shortening Adaptive Packing Packing.DeckGrid Packing.PhysicalEpochs Cover TeamContraction
open ExternalSew ExternalSew.GridHosts VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical

set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} (U : Factory.Dense.Programs S)
    {R r pins link k axes gridDepth a regs w ec width s copies T start : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)

/-- Row-major enumeration of the original batches after these packing stages. -/
noncomputable local instance numberedBatchFinite {j : ℕ} :
    Fintype (Port (Factory.ofDenseSchedule U).fan (Fin copies × Unit) j) :=
  Replay.batchFinite (Factory.ofDenseSchedule U).fan (Fin copies × Unit) j

variable (deep : (Factory.ofDenseSchedule U).floor+1+(Factory.ofDenseSchedule U).drop*T ≤ start) (count : (Factory.ofDenseSchedule U).fan^T*copies = R+1)
    (bottom : (Factory.ofDenseSchedule U).State (fun _ : Fin (tileCount axes gridDepth) => copies*(inputBlockWidth r (k+1) axes gridDepth)) start 0)
    (installed : bottom.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => (inputBlockWidth r (k+1) axes gridDepth)) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < (inputBlockWidth r (k+1) axes gridDepth))


/-- Original exponent-word teams in the row-major order of the physical machine. -/
def teamNumber (fan T copies R : ℕ) (count : fan^T*copies = R+1) :
    Port fan (Fin copies × Unit) T ≃ Fin (R+1) :=
  (portEquiv fan (Fin copies × Unit) T).trans
    (((Equiv.refl (Fin (fan^T))).prodCongr (Equiv.prodUnique (Fin copies) Unit)).trans
      (teamBlocks (fan^T) copies count).symm)

variable {cn cd cb ch cK cs : ℕ} {Pin : Type} [Fintype Gadget]
    (packet : ∀ q, PacketPlacement (Port (Factory.ofDenseSchedule U).fan (Fin copies × Unit) T)
      cn cd cb ch cK (network U p fit position free deep count bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (encode : Pin → Fin pins → Bool)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

/-- Each physical path has one public geometry history, one original private
route assignment per batch copy, then one passing packed cube assignment.
The scalar and length declaration choices are attached to that same path. -/
noncomputable abbrev assignedPath (i : Pin) :=
  Assigned.Path (network U p fit position free deep count bottom installed) packet
    (tags U p fit W position free deep count bottom installed y hy pos hg)
    (fun i _ => bank i) cubePos i

/-- All scalar positions, including selected zero positions, and all real
parameter occurrences on this assignment, in the reader's native order. -/
noncomputable def assigned (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (i : Pin) (v : assignedPath U p fit W position free deep count bottom installed y hy pos hg packet cubePos bank i) :=
  Assigned.numbered (network U p fit position free deep count bottom installed) packet
    (tags U p fit W position free deep count bottom installed y hy pos hg)
    (fun i _ => bank i) cubePos ord (teamNumber _ T copies R count) i v

/-- Equation (11.2) on the original wired parse table. The same named
fine verifier is used on every substituted pin, on all subsequent choices
of literal tails and at every finite scalar specialization. -/
theorem numbered_expansion (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (cube : ValidTables (values ∘ cubePos)) (i : Pin)
    (delivered : ∀ z, let a := freeLane hg (gridRoom (wiring p fit free pins) Fintype.card_pos) z
      bank i a.1 a.2 = freeBits (wiring p fit free pins) (encode i) z) :
    numberedSubstituted E k s ord (wiring p fit free pins).slot (encode i) =
      ∑ v : assignedPath U p fit W position free deep count bottom installed y hy pos hg packet cubePos bank i,
        monomial (assigned U p fit W position free deep count bottom installed y hy pos hg packet cubePos bank ord i v).exponents
          ((assigned U p fit W position free deep count bottom installed y hy pos hg packet cubePos bank ord i v).coefficient values) :=
by
  have row := Assigned.numbered_row (network U p fit position free deep count bottom installed) packet
    (tags U p fit W position free deep count bottom installed y hy pos hg) (fun i _ => bank i) cubePos
    ord (teamNumber _ T copies R count) (wiring p fit free pins).slot encode values cube i
  have sewn := substituted_eq U p fit W position free deep count bottom installed y hy pos hg
    values lookup (encode i) (bank i) delivered
  refine Eq.trans ?_ (Eq.trans (row (sewn.trans ?_)) ?_)
  · unfold numberedSubstituted
    exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl
  · apply Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _))
    intro q _
    exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl
  · exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl

end Diagonal.CellEntries.SewnTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBottomScalarCounts
section
/-! # No replacement scalar occurrences in the actual private bottom checker -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Tracked

open Crossing Packing
open scoped Classical

variable {D exp : ℕ} {P Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    {bits : P → ℕ} {N M : Network D P bits}

/-- Empty scalar multiplicities are preserved when the tagged tables are
installed through equality of their physical layouts. -/
theorem cast_no_gadgets (t : Tracked Team Param Gadget exp N) (eqn : N = M)
    (empty : ∀ v a x, (counters (t.tags v a x)).2 = 0) :
    ∀ v a x, (counters ((t.castLayout eqn).tags v a x)).2 = 0 := by
  cases eqn
  exact empty

variable {H A : Type} {N : Network D P (fun _ => 1)} (width : A → ℕ)
    (lane : P ↪ Σ a, Fin (width a)) (owner : A → N.Site)
    (aligned : ∀ p, owner (lane p).1 = N.attach p)
    (base : H → Tracked Team Param Gadget exp N)

/-- Concatenating copies and grouping the external tile words introduces
only existing factors and keeps every scalar multiplicity at zero. -/
theorem grouped_no_gadgets {copies : ℕ} (z : Fin copies → H)
    (empty : ∀ j v a x, (counters ((base j).tags v a x)).2 = 0)
    (v a x) : (counters ((groupedCopies width lane owner aligned base z).tags v a x)).2 = 0 :=
  repeat_no_gadgets (fun i => (base (z i)).tags) (fun i => empty (z i)) v a _

end Diagonal.CellEntries.Tracked

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal.CellEntries Cover TeamContraction ParseBatch.Prewire
open Diagonal.ExternalSew.GridHosts
open scoped Classical

variable {D q depth R r t pins link inner n g copies : ℕ} {Edge Gadget : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {state : Fin g}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The named grouped, routed seed checker contains precisely zero gadget
ID occurrences on every private assignment and every incident wire word. -/
theorem bundle_no_gadgets (z : Fin copies → W.Hidden position) (v a x) :
    (counters ((W.bundle (Gadget := Gadget) position copies z).tags v a x)).2 = 0 := by
  apply Tracked.grouped_no_gadgets
  intro j
  exact Tracked.cast_no_gadgets ⟨W.seedTags (Gadget := Gadget) position j,W.seedWords position j⟩
    (W.seedGrid_eq position) (W.seed_no_gadgets position j)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNumberedReportUses
section
/-! # Numbering the original unary occurrences in a processor's assigned cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Shortening.Adaptive DiagonalTallyCellReports
open BorderVNP.Cube.Physical
open scoped Classical

/-- Row-major original leaf and copy labels name precisely one of the
recursive mathematical slots for each grammar parameter and exponent bit. -/
def originalReportSlots {Param : Type} (fan depth copies B : ℕ) :
    Fin copies × (Fin (fan^depth) × (Param × Fin B)) ≃ PowerSlot (Port fan (Fin copies × Unit) depth) Param B where
  toFun z := ((portEquiv fan (Fin copies × Unit) depth).symm (z.2.1,z.1,()),z.2.2)
  invFun i := let old := portEquiv fan (Fin copies × Unit) depth i.1; (old.2.1,old.1,i.2)
  left_inv z := by simp
  right_inv i := by
    rcases i with ⟨t,w⟩
    let index := portEquiv fan (Fin copies × Unit) depth
    change (index.symm ((index t).1,(index t).2.1,()),w) = (t,w)
    have eta : ((index t).1,(index t).2.1,()) = index t := by
      rcases index t with ⟨j,i,⟨⟩⟩
      rfl
    rw [eta,index.symm_apply_apply]

/-- Restrict an enumeration by the current owner while retaining the
independent original copy index. The target owner is checked on every slot. -/
def numberedOwnedSlots {C U V Team : Type*} (slots : C × U ≃ V) (owner : U → Team)
    (current : Team) (readOwner : V → Team) (same : ∀ c u, readOwner (slots (c,u)) = owner u) :
    C × {u // owner u=current} ≃ {i // readOwner i=current} where
  toFun a := ⟨slots (a.1,a.2.val),(same a.1 a.2.val).trans a.2.property⟩
  invFun i := let p := slots.symm i.val; (p.1,⟨p.2,(same p.1 p.2).symm.trans
    ((congrArg readOwner (slots.apply_symm_apply i.val)).trans i.property)⟩)
  left_inv a := by apply Prod.ext <;> simp
  right_inv i := Subtype.ext (slots.apply_symm_apply i.val)

variable {fan T copies R B H U : ℕ} {Param Gadget : Type} [Fintype Param]
    (count : fan^T*copies=R+1) (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U)

local notation "batch" => SewnTape.teamNumber fan T copies R count
local notation "source" => originalReportSlots (Param := Param) fan T copies B
local notation "nums" => numberSlot (b := B) batch param

/-- The actual three-axis numerical encoding used by the residue reader. -/
def numberedOriginalReportSlots :
    Fin copies × (Fin (fan^T) × (Param × Fin B)) ≃ PowerSlot (Fin (R+1)) (Fin H) B :=
  (source).trans nums

/-- Finite enumeration of the native row-major nested batch labels. -/
noncomputable local instance numberedInputTeams {f n c : ℕ} : Fintype (Port f (Fin c × Unit) n) :=
  Replay.batchFinite f (Fin c × Unit) n

variable {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits} {tags : N.Tables (Entry Param Gadget)}
  (words : PowerWords (Port fan (Fin copies × Unit) T) Param Gadget B N tags)
  (z : PowerSites.LocalEdges N) (x : PowerSites.LocalPorts N)
  {l : ReportLayout} (reports : List (ReportCell l))
  (owner : (Fin (fan^T) × (Param × Fin B)) → Fin (R+1)) (current : Fin (R+1))
  (readOwner : PowerSlot (Fin (R+1)) (Fin H) B → Fin (R+1))
  (sourceRows : UseOccurrence reports ≃ Fin copies × {u // owner u=current})
  (same : ∀ c u, readOwner (numberedOriginalReportSlots count param (c,u)) = owner u)

local notation "encoded" => numberedOriginalReportSlots (B := B) count param
local notation "numbered" => words.number batch param scalar

/-- Chronological physical uses, with their processing-team filter, in the
same slot coordinates as the genuinely numbered power tally. -/
noncomputable def numberedReportSource :
    UseOccurrence reports ≃ {i // readOwner i = current} :=
  sourceRows.trans (numberedOwnedSlots encoded owner current readOwner same)

/-- The integer descriptor of each true native use has the numbered grammar
coordinate and exactly the weight of its own physical path bit. -/
theorem numberedReportSource_pair
    (agree : ∀ u : UseOccurrence reports, let a := sourceRows u
      let s := source (a.1,a.2.val)
      occurrencePair reports u = ((param a.2.val.2.1).val,if words.localUse z x s.1 s.2.1 s.2.2 then 2^s.2.2.val else 0))
    (u : UseOccurrence reports) :
    let i := (numberedReportSource count param reports owner current readOwner sourceRows same u).val
    occurrencePair reports u = (i.2.1.val,if (numbered).localUse z x i.1 i.2.1 i.2.2 then 2^i.2.2.val else 0) := by
  let a := sourceRows u
  let w := source (a.1,a.2.val)
  change occurrencePair reports u = ((param w.2.1).val,if (numbered).localUse z x (batch w.1) (param w.2.1) w.2.2 then 2^w.2.2.val else 0)
  rw [PowerWords.number_localUse,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact agree u

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0023
section


-- SOURCE OAI.Computability.BorderVNP.PackedSewnTileItemFits
section
/-! # Address and width bounds of positive frozen tile operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t
local notation "lane" => groupedLane G V hV groups copies count

local notation "room" => tile_room G hV
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) (BlockHosts.groupOwner (N := FineView.layout N lane) (V := V) h)
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {σ : Type*} {W : ℕ} (f : Inputs σ (groups*V) (old+4*(R+1)*V) ((R+1)*V) W)
    (x : σ → Bool) (owner : N.Site → ℕ)

variable (v : N.Site) (a : Attached N v) (i : Fin copies)
local notation "u" => (tm).symm (a.val.1,i)
local notation "runspec" => TileRuns.Run R r w₀ link g u a.val.2.val
local notation "readAt" => copyRead G hV count N h hg oldEdge oldPort edge port v a i
local notation "fr" => fragment G hV count N h hg oldEdge oldPort edge port v a i
local notation "itemAt" => item count u a.val.2 old hg small room


/-- The enabled public operands fit the word width whenever the two true site inputs fit. -/
theorem tileItem_fits (cols : TileColumns G hV count N h hg small oldEdge oldPort f x owner)
    (q : runspec) (pos : 0 < q.width) (oldFit : incoming N v < 2^W) (newFit : incoming out v < 2^W) :
    f.Fits x (itemAt q) := by
  have team := (tm).apply_symm_apply (a.val.1,i)
  have oldSlot := cols.original v a
  have endOld := portEnd_le N oldEdge oldPort v a
  change portStart N oldEdge oldPort v a+copies*g ≤ incoming N v at endOld
  have nextCopy := Nat.mul_le_mul_right g (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at nextCopy
  have fit := q.fit
  have low : q.first < g := by omega
  have target := tile_source G hV count N h hg small oldEdge oldPort f x owner v a i cols q pos
  refine ⟨?_,?_,?_⟩
  · simp only [item,team,Prod.mk.eta,oldSlot]
    omega
  · change q.width < 2^W
    omega
  · intro e he
    rw [he,Option.map_some] at target
    change some _ = (if h : q.first<g then (readAt ⟨q.first,h⟩).map Fin.val else none) at target
    rw [dite_eq_left low] at target
    cases re : readAt ⟨q.first,low⟩ with
    | none => rw [re] at target; contradiction
    | some j =>
      rw [re,Option.map_some,Option.some.injEq] at target
      exact target ▸ j.isLt.trans newFit

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnTilePhysicalSemantic
section
/-! # Actual old and new singleton-site columns of the sewn tile candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t
local notation "lane" => groupedLane G V hV groups copies count

local notation "room" => tile_room G hV
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) (BlockHosts.groupOwner (N := FineView.layout N lane) (V := V) h)
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {γ σ τ : Type*} [Fintype γ] [Fintype σ] [Fintype τ] {s C C' d d' k k' W : ℕ}
    (F : Fields s old (groups*V) C d k W σ)
    (B : Fields s (old+4*(R+1)*V) ((R+1)*V) C' d' k' W τ)
    (oldPin : σ → γ) (newPin : τ → γ) (hd : d ≤ W) (zero : γ) (x : γ → Bool)
    (oldName : N.Site ↪ Fin s) (newName : N.Site ↪ Fin s)
local notation "z" => (physicalBase F B oldPin newPin).eval x
local notation "fields" => physicalFields (m := old+4*(R+1)*V) (n := (R+1)*V) F oldPin hd zero
local notation "siteCode" => fun v => (F.sites (oldName v)).val

/-- Both singleton-cell scans and the old port pointer implement all columns used by the scalar fragment proof. -/
theorem TileColumns.of_physical (hz : x zero = false)
    (rowMajor : ∀ p, oldPort p = finProdFinEquiv p)
    (before : Views.EndpointData N F oldName oldEdge oldPort (x ∘ oldPin))
    (after : Views.EndpointData out B newName edge port (x ∘ newPin))
    (oldRoom : ∀ v, incoming N v < 2^W) (newRoom : ∀ v, incoming out v < 2^W) :
    TileColumns G hV count N h hg small oldEdge oldPort fields z siteCode := by
  constructor
  · intro p
    rw [physical_owner F B oldPin newPin hd zero x hz,← rowMajor p]
    exact before.attach p
  · intro v a
    rw [physical_oldStart F B oldPin newPin hd zero x,← rowMajor a.val]
    exact Views.attached_value N F oldName oldEdge oldPort before oldRoom v a
  · intro v a
    rw [physical_newStart F B oldPin newPin hd zero x]
    exact Views.attached_value out B newName edge port after newRoom v a
  · intro c
    rw [physical_newStart F B oldPin newPin hd zero x]
    exact Views.source_from_endpoints out B newName edge port after newRoom (.inr c)
  · intro c
    rw [physical_newStart F B oldPin newPin hd zero x]
    exact Views.dest_from_endpoints out B newName edge port after newRoom (.inr c)

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentOwners
section
/-! # Real owners of the joined exterior fragment passes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork (Frame)

/-- Every enabled descriptor in the published array is the parse of an occupied slot. -/
theorem exists_slot_of_mem {n w : ℕ} {x : Pin n w → Bool} {p : Parsed} (hp : p ∈ list x) :
    ∃ i, active x i = true ∧ parse x i = p := by
  obtain ⟨i,_,eq⟩ := List.mem_filterMap.mp hp
  cases live : active x i <;> simp [live] at eq
  exact ⟨i,live,eq⟩

/-- The two physical operand arrays share the same named site keys. -/
theorem joinFrame_owners {σ V : Type} [Fintype σ] {n m w : ℕ} (left : Frame σ (Pin n w))
    (right : Frame σ (Pin m w)) (x : σ → Bool) (key : V → ℕ)
    (h₁ : ∀ p ∈ list (left.eval x), ∃ v, p.site=key v) (h₂ : ∀ p ∈ list (right.eval x), ∃ v, p.site=key v) :
    ∀ p ∈ list ((joinFrame left right).eval x), ∃ v, p.site=key v := by
  rw [joinFrame_list]
  intro p hp
  exact (List.mem_append.mp hp).elim (h₁ p) (h₂ p)

end Packing.SewnField.Fragment

namespace Packing.SewnField.WireFragments

open Crossing CellAddressCircuit CellAddressPhysical ParseBatchSort Inherited
open scoped Classical

variable {D s m n M N C k w : ℕ} {A σ τ : Type} [Fintype A] [Fintype σ] [Fintype τ]
    {bits : A → ℕ} (L : Network D A bits) (siteID : L.Site ↪ Fin s) (edgeID : L.Edge ↪ Fin m) (portID : A ↪ Fin n)
variable (F : Fields s m n C w k w σ) (B : Fields s M N C w k w τ) (old : σ → τ)
    (present : Fin m → σ) (retained : Fin m → Fin M) (x : τ → Bool)

omit [Fintype A] in
/-- An enabled wire fragment's owner is the true old source or destination site; a
self-loop supplies just its source-end occurrence. This uses only the old incidence scan. -/
theorem owners (beforeOK : Views.EndpointData L F siteID edgeID portID (x ∘ old))
    (occupied : ∀ i, x (old (present i)) = true ↔ i ∈ Set.range edgeID) :
    ∀ a ∈ Fragment.list ((frame F B old present retained).eval x), ∃ v, a.site = (F.sites (siteID v)).val := by
  intro a ha
  obtain ⟨i,live,rfl⟩ := Fragment.exists_slot_of_mem ha
  obtain ⟨⟨v,⟨e,_⟩⟩,rfl⟩ := (active_range L edgeID F B old present retained siteID portID x beforeOK occupied i).mp live
  refine ⟨v,?_⟩
  rw [index,frame_parse]
  by_cases src : L.src e.val=v
  · simpa only [src,decide_true,Layer.edgeEnd,ite_true,Function.comp_def] using
      (beforeOK.src e.val).trans (congrArg (fun u => (F.sites (siteID u)).val) src)
  · simpa only [decide_eq_false src,Layer.edgeEnd,Bool.false_eq_true,ite_false,Function.comp_def] using
      (beforeOK.dst e.val).trans (congrArg (fun u => (F.sites (siteID u)).val) (e.property.resolve_left src))

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnTileOwners
section
/-! # Each enabled retained-port fragment belongs to a real old site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t
local notation "lane" => groupedLane G V hV groups copies count
include hV in
theorem tile_room_W0023 : r*(2*w₀+R*link) ≤ V*g := gridRoom G hV
local notation "room" => tile_room_W0023 G hV
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) (BlockHosts.groupOwner (N := FineView.layout N lane) (V := V) h)
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {σ : Type*} {W : ℕ} (f : Inputs σ (groups*V) (old+4*(R+1)*V) ((R+1)*V) W)
    (x : σ → Bool) (owner : N.Site → ℕ)

variable [Fintype σ]
local notation "y" => (frame f (slot count old hg small room)).eval x

/-- Decode the copy, tile and six-slot address of each active old port operand. Its
assigned site is the attachment of that original tile, including linked and clamped lanes. -/
theorem tile_owners (cols : TileColumns G hV count N h hg small oldEdge oldPort f x owner)
    (oldFit : ∀ v, incoming N v < 2^W) (newFit : ∀ v, incoming out v < 2^W) :
    ∀ p ∈ Fragment.list y, ∃ v, p.site = owner v := by
  intro p hp
  obtain ⟨j,live,rfl⟩ := Fragment.exists_slot_of_mem hp
  obtain ⟨⟨team,tile,j⟩,rfl⟩ := (ordinal R V).surjective j
  obtain ⟨⟨group,i⟩,rfl⟩ := (tm).symm.surjective team
  let v := N.attach (group,tile)
  let a : Attached N v := ⟨(group,tile),rfl⟩
  let key := ordinal R V ((tm).symm (group,i),tile,j)
  let runs := TileRuns.runs (r:=r) (w:=w₀) ((tm).symm (group,i)) tile.val hg small
  let operand := item count ((tm).symm (group,i)) tile old hg small room
  let read (a : Fin (R+1) × Fin V × Fin 6) :=
    ((TileRuns.runs (r:=r) (w:=w₀) a.1 a.2.1.val hg small)[a.2.2.val]?).map (item count a.1 a.2.1 old hg small room)
  have sl : slot count old hg small room key = runs[j.val]?.map operand :=
    congrArg read ((ordinal R V).symm_apply_apply ((tm).symm (group,i),tile,j))
  have enabled := (active_iff f (slot count old hg small room) x key).mp live
  obtain ⟨row,hit,positive⟩ := enabled
  rw [sl] at hit
  cases get : runs[j.val]? with
  | none => simp [get] at hit
  | some q =>
    have eq : operand q = row := by simpa [get] using hit
    subst row
    change 0 < q.width at positive
    have fit := tileItem_fits G hV count N h hg small oldEdge oldPort f x owner v a i cols q positive (oldFit v) (newFit v)
    have read := (parse_eq f (slot count old hg small room) x (by rw [sl,get]; rfl) fit).trans
      (tileItem_parsed G hV count N h hg small oldEdge oldPort f x owner v a i cols q positive)
    exact ⟨v,congrArg Fragment.Parsed.site read⟩

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnRecordCompile
section
/-! # Compiling sparse sewing intervals and their public site-local operands

The first pass orders and coalesces genuine geometric fragments. Two batched
lookups on the resulting owner words read the measured work and complete old
extent. The final pass freezes the interval descriptors on the same bus.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField Crossing PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

/-- Index a bit of a source site’s work or total-size word. -/
abbrev Amounts (s w : ℕ) := Fin s × Bool × Fin w
/-- Input pins for the merged fragment together with its source-site amount table. -/
abbrev Columns (s n w : ℕ) := Fragment.Pin n w ⊕ Amounts s w

variable {s n w : ℕ} (code : Fin s ↪ Fin (2^w))

noncomputable def amount (b : Bool) : Frame (Columns s n w) (Fin n × Fin w) :=
  PackedLookup.lookup (layout (Fin s) (Fin n)) code (fun v j => .input (.inr (v,b,j))) (fun i j => .input (.inl (i,.inr (0,j))))

def readPin : Input n w → Columns s n w ⊕ ((Fin n × Fin w) ⊕ (Fin n × Fin w))
  | .inl z => .inl (.inl z)
  | .inr (i,b,j) => .inr (if b then .inr (i,j) else .inl (i,j))

/-- Look up both true old site prefixes once per active owner in the maximal sparse rectangle. -/
noncomputable def addressFrame : Frame (Columns s n w) (Input n w) :=
  (parallelFrame (amount code false) (amount code true)).withInput.select readPin

private theorem amount_size (b : Bool) : (amount (n:=n) code b).size ≤ lookupCost s n w w := by
  have h := queries_size (layout (Fin s) (Fin n)) (fun v => fixed (σ:=Columns s n w) (code v))
    (fun v j => .input (.inr (v,b,j))) (fun i j => .input (.inl (i,.inr (0,j))))
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [amount,PackedLookup.lookup,lookupCost,Fintype.card_fin,Nat.mul_one] using h

/-- Only the two physical sparse key searches contribute new gates in the address frame. -/
theorem addressFrame_size : (addressFrame (n:=n) code).size ≤ 2*lookupCost s n w w := by
  simp only [addressFrame,Frame.select_size,Frame.withInput_size,parallelFrame_size,two_mul]
  exact Nat.add_le_add (amount_size ..) (amount_size ..)

/-- The merged interval frame is forwarded without changing its enable or data words. -/
theorem addressFrame_fragment (x : Columns s n w → Bool) (z : Fragment.Pin n w) :
    (addressFrame code).eval x (.inl z) = x (.inl z) := by simp [addressFrame,readPin]

/-- A real site lookup reads the actual selected old scalar, including leading zeroes. -/
theorem addressFrame_value (x : Columns s n w → Bool) (i : Fin n) (v : Fin s) (b : Bool)
    (owner : (Fragment.parse (x ∘ Sum.inl) i).site = (code v).val) :
    value (fun j => (addressFrame code).eval x (.inr (i,b,j))) = value (fun j => x (.inr (v,b,j))) := by
  let table (a : Fin s) (j : Fin w) : Expr (Columns s n w) := .input (.inr (a,b,j))
  let query (r : Fin n) (j : Fin w) : Expr (Columns s n w) := .input (.inl (r,.inr (0,j)))
  have address : wordValue x (query i) = (code v).val := owner
  have h := PackedLookup.lookup_value (layout (Fin s) (Fin n)) code table query x i v address
  change value (fun j => (amount code b).eval x (i,j)) = value (fun j => x (.inr (v,b,j))) at h
  cases b <;> simpa only [addressFrame,readPin,Frame.select_eval,Frame.withInput_eval_inr,Bool.false_eq_true,
    ite_false,ite_true,parallelFrame_eval_inl,parallelFrame_eval_inr] using h

variable {σ : Type*} [Fintype σ] (raw : Frame σ (Fragment.Pin n w)) (col : Amounts s w → σ)

noncomputable def together :=
  parallelFrame ((Fragment.maximal n w).subst raw) (Frame.initial col)

/-- The original state, its true geometry, maximal sparse sort, and two authenticated prefix reads. -/
noncomputable def sourceFrame := (addressFrame code).subst (together raw col)

/-- All public sewing words of the new immutable terminal site section. -/
noncomputable def tape := (frame n w).subst (sourceFrame code raw col)

/-- Gate count in terms of the physical fragment rectangle and real old site slots. -/
theorem tape_size : (tape code raw col).size ≤ raw.size + 3000*(n+1)*(w+Nat.clog 2 n+1)^3 +
    2*lookupCost s n w w + (2*n*(1+w)+9*n*w)*(16*w+22) := by
  simp only [tape,sourceFrame,together,Frame.subst_size,parallelFrame_size,Frame.initial_size,Nat.add_zero]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Fragment.maximal_size n w) _) (addressFrame_size code)) frame_size

/-- Real physical merged interval output inside the final encoder. -/
theorem source_fragment (x : σ → Bool) :
    (sourceFrame code raw col).eval x ∘ Sum.inl = (Fragment.maximal n w).eval (raw.eval x) := by
  funext z
  simp [sourceFrame,together,addressFrame_fragment]

/-- The work prefix and old extent are loaded from precisely the owner of the merged slot. -/
theorem source_base (x : σ → Bool) (i : Fin n) (v : Fin s) (b : Bool)
    (owner : (Fragment.parse ((Fragment.maximal n w).eval (raw.eval x)) i).site = (code v).val) :
    value (fun j => (sourceFrame code raw col).eval x (.inr (i,b,j))) = value (fun j => x (col (v,b,j))) := by
  let y := (together raw col).eval x
  have hy : y ∘ Sum.inl = (Fragment.maximal n w).eval (raw.eval x) := by
    funext z; simp [y,together]
  have h := addressFrame_value code y i v b (hy ▸ owner)
  simpa only [sourceFrame,Frame.subst_eval,y,together,parallelFrame_eval_inr,Frame.initial_eval] using h

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnWireOwners
section
/-! # Every live retained-cable fragment has a genuine terminal site owner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open Crossing Inherited CellAddressCircuit CellAddressPhysical ParseBatchSort
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open scoped Classical

variable {D s m n C k w : ℕ} {A P : Type} {bits : A → ℕ} (L : Network D A bits)
variable (siteID : L.Site ↪ Fin s) (edgeID : L.Edge ↪ Fin m)
variable {σ : Type} [Fintype σ] (F : Fields s m n C w k w σ) (p : Params) (name : ℕ → ℕ → ℕ)
variable (present : Fin m → σ) (hp : p.Valid) (lane : P ↪ Σ a, Fin (bits a))
variable {physical : PublicPort p.R p.processors p.literal p.link ≃ P} (hosts : BlockHosts (FineView.layout L lane) physical p.g)
variable (x : σ ⊕ Bool → Bool)
variable (post : Views.EndpointData (finalLayout p hosts) (FieldExport.fields F p name)
    siteID (mergedEdges p hp edgeID) finProdFinEquiv.toEmbedding x)

include post in
/-- The already represented sewn geometry identifies the site of every active old-wire
fragment. Unused rectangular slots cannot emit a fragment, since their width is zero. -/
theorem owners_of_sewn (a : Fragment.Parsed)
    (member : a ∈ Fragment.list ((sewnFrame F p name present).eval x)) :
    ∃ v, a.site = (F.sites (siteID v)).val := by
  let B := FieldExport.fields F p name
  let y := (sewnFrame F p name present).eval x
  change a ∈ (List.finRange (2*m)).filterMap (fun i => if Fragment.active y i then some (Fragment.parse y i) else none) at member
  obtain ⟨i,_,hm⟩ := List.mem_filterMap.mp member
  obtain ⟨⟨row,side⟩,rfl⟩ := ordinal.surjective i
  split at hm
  next enabled =>
    obtain rfl := Option.some.inj hm
    have live := (frame_active F B Sum.inl present (retainedRow m p.slots) x row side).mp enabled
    have occupied : row ∈ Set.range edgeID := by
      by_contra h
      have empty : retainedRow m p.slots row ∉ Set.range (mergedEdges p hp edgeID) := by
        rintro ⟨e,eq⟩
        cases e with
        | inl e => exact h ⟨e,Sum.inl.inj (finSumFinEquiv.injective eq)⟩
        | inr c =>
          have impossible : (Sum.inr (p.ordinal hp c) : Fin m ⊕ Fin p.slots) = .inl row := finSumFinEquiv.injective eq
          cases impossible
      have width := post.edgeHole _ empty
      simp only [fields,retainedRow,Equiv.symm_apply_apply,Sum.elim_inl,Function.comp_def] at width
      exact (Nat.ne_of_gt live.2.1) width
    obtain ⟨e,rfl⟩ := occupied
    have actual := frame_parse F B Sum.inl present (retainedRow m p.slots) x (edgeID e) side
    change ∃ v, (Fragment.parse y _).site = (F.sites (siteID v)).val
    have label : (Fragment.parse y (ordinal (edgeID e,side))).site = value (x ∘ Sum.inl ∘ F.ptr (Layer.edgeEnd (edgeID e) side)) :=
      congrArg Fragment.Parsed.site actual
    rw [label]
    cases side with
    | false =>
      refine ⟨L.dst e,?_⟩
      have ptr := post.dst (.inl e)
      change value (x ∘ B.ptr (.inl (.inr (finSumFinEquiv (Sum.inl (edgeID e) : Fin m ⊕ Fin p.slots))))) =
        (F.sites (siteID (L.dst e))).val at ptr
      simpa only [Layer.edgeEnd, Bool.false_eq_true, ite_false, B, fields, Equiv.symm_apply_apply,
        Sum.elim_inl,Function.comp_def] using ptr
    | true =>
      refine ⟨L.src e,?_⟩
      have ptr := post.src (.inl e)
      change value (x ∘ B.ptr (.inl (.inl (finSumFinEquiv (Sum.inl (edgeID e) : Fin m ⊕ Fin p.slots))))) =
        (F.sites (siteID (L.src e))).val at ptr
      simpa only [Layer.edgeEnd, ite_true, B, fields, Equiv.symm_apply_apply,Sum.elim_inl,Function.comp_def] using ptr
  next => cases hm

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedPaidPins
section
/-! # Intrinsic seed-packet pins of each paid site

Each bundle's static reference selects its own endpoint in the sewn layout.
The virtual endpoint prefix is measured with zero auxiliary storage, so adding
the site's work places the complete incoming cable in intrinsic coordinates.
The frozen packet expressions then give precisely the site's birth rows and
their relocation marks, for internal edges, self-loops and terminal feeders.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.PaidSite

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open BankJoint BankPacket
open scoped Classical


private theorem atOwner {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (v : N.Site) (z : Incident N v) (edge : N.Edge) (hz : z.val = edge) (side : Bool)
    (hs : (if side then N.src edge else N.dst edge) = v) :
    (if side then wireStart N edgeID portID (N.src edge) ⟨edge,.inl rfl⟩
     else wireStart N edgeID portID (N.dst edge) ⟨edge,.inr rfl⟩) = wireStart N edgeID portID v z := by
  subst edge
  rcases z with ⟨z,hz⟩
  cases side <;> dsimp only [Bool.false_eq_true,ite_false,ite_true] at hs ⊢ <;> subst v <;> rfl

variable {D m ne np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (s : S) (a : Fin e.count) (v : (e.net a).Site)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)

local notation3 "G₀" => (output e p bin perm positive first q).layout
local notation3 "tag₀" => (Sum.inr (Sum.inr ⟨a,v⟩) : TemplateSite e)
local notation3 "ws" => PaidBox.widths (e.net a) v
local notation3 "cp₀" => Subtype.val (q s) a
local notation3 "start₀" => starts e p bin perm positive first q s a v edgeID portID

/-- The selected end of every paid template bundle is the actual incident cable
used by the local sparse program. The source is selected at a paid self-loop. -/
theorem referenced_start (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v))) :
    ∃ u side, reference e tag₀ r = some (u,side) ∧
      let edge : (G₀).Edge := .inr (.inr ⟨s,u⟩)
      (if side then wireStart G₀ edgeID portID ((G₀).src edge) ⟨edge,.inl rfl⟩
       else wireStart G₀ edgeID portID ((G₀).dst edge) ⟨edge,.inr rfl⟩) = start₀ r := by
  let B := PaidBox.Bundle (e.net a) v
  let code (z : B) : TemplateEdge e × Bool := match z with
    | .inl z => (.inr (.inr ⟨a,z.val⟩),decide ((e.net a).src z.val = v))
    | .inr z => (.inr (.inl (a,z.val)),false)
  let z := (Fintype.equivFin B).symm r
  let cable := PaidPhysical.cable e p bin perm positive first q s a v z
  have href : reference e tag₀ r = some (code z) := by
    change paidReference e a v z = some (code z)
    cases z <;> rfl
  have hz : cable.val = .inr (.inr ⟨s,(code z).1⟩) := by
    change (PaidPhysical.cable e p bin perm positive first q s a v z).val = _
    cases z <;> rfl
  have hs := reference_site e p bin perm positive first q s tag₀ r (code z).1 (code z).2 href
  exact ⟨(code z).1,(code z).2,href,atOwner G₀ edgeID portID _ cable _ hz _ hs⟩

variable (position : e.Entry → ℕ)
local notation3 "state₀" => physical e p bin perm positive first q s a v edgeID portID position

/-- The common seed-packet emitter returns exactly the private persistent rows
when fed the site's zero offsets, physical histogram and intrinsic cable bases. -/
theorem emitted_rows (raw : Raw e → ℕ) (hc : raw (.inl (some a)) = cp₀)
    (ho : raw (.inr ⟨tag₀,none⟩) = 0) (hi : raw (.inr ⟨tag₀,some none⟩) = 0)
    (hb : ∀ r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v)),
      raw (.inr ⟨tag₀,some (some r)⟩) = work ws cp₀ + start₀ r) :
    emitted e first raw tag₀ = (state₀).rows := by
  let f := PaidBox.tableFactor e position a v
  have fields : (fun i : Operands e tag₀ => word e raw (pin e tag₀ i)) =
      PaidBinding.fields ws cp₀ 0 0 (source ws cp₀ start₀) := by
    funext i
    rcases i with _ | _ | h | r
    · exact ho
    · exact hi
    · exact congrArg (fun c => PaidBox.header ws c h) hc
    · exact hb r
  have hrows : (state₀).rows = (PaidBinding.fragment ws cp₀ 0 0 (source ws cp₀ start₀) [[f]]).records := by
    exact congrArg CellSparse.Directory.records (directory ws cp₀ (incoming G₀ (PaidPhysical.site e p bin perm positive first q s a v)) start₀ f)
  rw [hrows]
  change (BankPacket.Paid.rows ws).map (RecordCode.read (fun i : Operands e tag₀ => word e raw (pin e tag₀ i))) = _
  rw [fields]
  rfl

/-- The relocation marks belong to precisely the words of those same stored rows. -/
theorem emitted_marks (raw : Raw e → ℕ) (h : emitted e first raw tag₀ = (state₀).rows) :
    ((rows e first tag₀).flatMap markedCode).map
      (fun z => (z.1,z.2.eval (fun i => word e raw (pin e tag₀ i)))) = (state₀).markedWords := by
  rw [Site.markedWords,← h]
  simp only [emitted,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro r _
  exact markedCode_eval r _

end Packing.Inherited.PaidSite

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedPaidEmit
section
/-! # Shared relative-address emitter writes the actual paid birth history

The seed compiler receives the virtual endpoint columns before any relocation.
At each paid site the emitted rows and all address marks equal the permanent
local history used in the observation and field models.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.PaidSite

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open BankJoint InheritedProfile
open scoped Classical

variable {D m ne np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (s : S) (a : Fin e.count) (v : (e.net a).Site)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (position : e.Entry → ℕ)

local notation3 "G₀" => (output e p bin perm positive first q).layout
local notation3 "tag₀" => (Sum.inr (Sum.inr ⟨a,v⟩) : TemplateSite e)
local notation3 "ws" => PaidBox.widths (e.net a) v
local notation3 "cp₀" => Subtype.val (q s) a
local notation3 "start₀" => starts e p bin perm positive first q s a v edgeID portID
local notation3 "raw₀" => relativeRaw e p bin perm positive first q s edgeID portID
local notation3 "state₀" => physical e p bin perm positive first q s a v edgeID portID position

omit [NeZero D] in
/-- Work in the compiler is exactly the two input and staging blocks of the paid program. -/
theorem raw_work (j : ℕ) (hist : Fin e.count → ℕ) :
    intrinsicWork e j hist tag₀ = work ws (hist a) := by
  change 2*(∑ r,ws r)*hist a = hist a*(∑ r,ws r)+hist a*(∑ r,ws r)
  ring

/-- Each genuine intrinsic seed operand is the actual base of the paid-site cable in its finite bank. -/
theorem raw_base (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v))) :
    raw₀ (.inr ⟨tag₀,some (some r)⟩) = work ws cp₀ + start₀ r := by
  obtain ⟨u,side,href,hs⟩ := referenced_start e p bin perm positive first q s a v edgeID portID r
  rw [relative_raw_ref e p bin perm positive first q s edgeID portID tag₀ r u side href,raw_work]
  exact congrArg (work ws cp₀ + ·) hs

/-- The new paid-site rows installed in the attained history are the actual output
of the common public seed-packet encoder, including every private staging and bundle tie. -/
theorem relative_emitted :
    emitted e first raw₀ tag₀ = (state₀).rows :=
  emitted_rows e p bin perm positive first q s a v edgeID portID position raw₀ rfl rfl rfl
    (raw_base e p bin perm positive first q s a v edgeID portID)

/-- Its persistent address/ID relocation marks are emitted in precisely the recorded order. -/
theorem relative_marks :
    ((rows e first tag₀).flatMap markedCode).map
      (fun z => (z.1,z.2.eval (fun i => word e raw₀ (pin e tag₀ i)))) = (state₀).markedWords :=
  emitted_marks e p bin perm positive first q s a v edgeID portID position raw₀
    (relative_emitted e p bin perm positive first q s a v edgeID portID position)

end Packing.Inherited.PaidSite

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedSeedCapacity
section
/-! # Intrinsic seed locations fit in the selected physical tile budget

The incident area of one site is bounded by its tile's expanded records.
The two copied paid banks or padded profile work prefix is bounded by the
same record budget times the frozen seed multiplier. Together they bound
all input addresses of the intrinsic packet compiler.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
open Inherited BankSite BankJoint CellAddresses
open scoped Classical


variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Intrinsic seed work is covered by the full expanded physical charge. -/
theorem intrinsic_work_le (j : ℕ) (h : Fin e.count → ℕ) (total : ∑ i,h i = j) (v : TemplateSite e) :
    intrinsicWork e j h v ≤ BankCharges.volume e j h v := by
  rcases v with ⟨⟩ | t | ⟨i,v⟩
  · exact (work_profile e j h total (.inl ())).le
  · exact (work_profile e j h total (.inr t)).le
  · rw [PaidSite.raw_work]
    change h i*PaidBox.arity e i v + h i*PaidBox.arity e i v ≤ h i*(1+2*PaidBox.arity e i v)
    ring_nf
    omega

variable [NeZero D] {P S : Type} [Fintype P] [Fintype S] {bits : P → ℕ} (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm)
local notation3 "G₀" => (output e p bin perm positive first q).layout

variable {T : Type*} (tile : (output e p bin perm positive first q).layout.Site → T)
    (prior payload : p.layout.Site → ℕ) (M : ℕ)
    (cap : ∀ t, localRecords (output e p bin perm positive first q).layout true
      (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
      (fun v => tile v = t) ≤ M)

include cap in
/-- Every virtual-cell incidence bank is bounded by the actual physical tile cap. -/
theorem incoming_le_cap (v : (G₀).Site) : incoming G₀ v ≤ M := by
  let prev : (G₀).Site → ℕ := Sum.elim prior (fun _ => 0)
  let pay : (G₀).Site → ℕ := Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)
  have h := wireCapacity_le G₀ id v prev pay
  exact h.trans ((OAI.Computability.BorderVNP.Epoch.localRecords_mono G₀ true prev pay (fun u hu => congrArg tile (show u = v from hu))).trans (cap (tile v)))

include cap in
/-- Full work and physical input slab, including loops, fit the chosen word budget. -/
theorem seed_slab_le (a : S) (v : TemplateSite e) :
    intrinsicWork e (blocks p.layout bin perm m a) (q a).val v +
      incoming G₀ (seedSite e p bin perm positive first q a v) ≤ BankCharges.bound e*M+M := by
  have hw := BankCharges.site_le e p bin perm positive first q tile prior payload M cap a v
  exact Nat.add_le_add ((intrinsic_work_le e _ _ (profileCounts_total e _ q a) v).trans ((Nat.le_add_left _ _).trans hw))
    (incoming_le_cap e p bin perm positive first q tile prior payload M cap _)

variable {ne np : ℕ} (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)

include cap in
/-- Each actual intrinsic location field of the frozen public seed encoder fits that same slab bound. -/
theorem relative_location_le (a : S) (z : Σ v : TemplateSite e, Location e v) :
    relativeRaw e p bin perm positive first q a edgeID portID (.inr z) ≤ BankCharges.bound e*M+M := by
  rcases z with ⟨v,(_ | _ | r)⟩
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · cases hr : reference e v r with
    | none => simp [relativeRaw,hr]
    | some pair =>
      obtain ⟨u,side⟩ := pair
      rw [relative_raw_ref e p bin perm positive first q a edgeID portID v r u side hr]
      have hv := reference_site e p bin perm positive first q a v r u side hr
      apply (Nat.add_le_add_left _ _).trans (seed_slab_le e p bin perm positive first q tile prior payload M cap a v)
      cases side
      · exact (Nat.le_add_right _ _).trans ((wireEnd_le G₀ edgeID portID _ ⟨.inr (.inr ⟨a,u⟩),.inr rfl⟩).trans_eq (congrArg (incoming G₀) hv))
      · exact (Nat.le_add_right _ _).trans ((wireEnd_le G₀ edgeID portID _ ⟨.inr (.inr ⟨a,u⟩),.inl rfl⟩).trans_eq (congrArg (incoming G₀) hv))

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedSeedPacket
section
/-! # Compiled immutable seed packets with physical resource bounds

The public finite gate list first computes intrinsic addresses from the real
pointer and width registers. It then serializes the origin, terminal and paid
records. Every intermediate arithmetic fit follows from the common tile cap
and one binary word-width bound chosen before the geometry and histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
open Inherited BankSite BankJoint ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (first : Fin D × Bool) (hm : 0 < m) {S : Type} [Fintype S] {n s k u C d h w : ℕ}
    (seed : S ↪ Fin n) {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w σ)
    (counts : Frame σ (S × Option (Fin e.count) × Fin w))

include hm in
/-- A single bounded gate list emits every intrinsic seed packet, using the
real histogram and cell pointer/width columns on every admissible input. -/
theorem exists_seedPackets :
    ∃ f : Frame σ (S × Output e first × Fin w),
      f.size ≤ counts.size+(Views.frame F).size+6+Fintype.card S *
        ((adjustNodes e + BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2)) ∧
      ∀ {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
        (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (q : Counts e p bin perm)
        (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k) (portID : P ↪ Fin u),
        let G := (output e p bin perm positive first q).layout
        let site := siteRows e p oldSite seed
        let edge := outputRows e p bin perm positive first q oldEdge seed
        ∀ (cell : G.Site → Fin C) (aux : G.Site → ℕ) (x : σ → Bool), Represents G cell aux site edge portID F x →
          (∀ a i, value (fun j => counts.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val) →
          ∀ (prior payload : p.layout.Site → ℕ) (M : ℕ),
          (∀ c, localRecords G true (Sum.elim prior (fun _ => 0))
            (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
            (fun v => cell v = c) ≤ M) →
          addressCoefficient e first * (BankCharges.bound e * M + M + 1) < 2^w →
          ∀ a (z : Output e first),
            value (fun j => f.eval x (a,z,j)) =
              (Packet.fieldList Packet.record (emitted e first (relativeRaw e p bin perm positive first q a edge portID) z.1))[z.2.val]?.getD 0 := by
  obtain ⟨source,hs,he⟩ := exists_relativeRawFrame e seed F counts
  obtain ⟨f,hf,run⟩ := exists_packetFrame e first w source
  refine ⟨f,?_,?_⟩
  · simp only [Nat.add_mul,Nat.mul_add] at hf ⊢
    omega
  · intro P _ bits p bin perm positive q oldSite oldEdge portID G site edge cell aux x rep hcount prior payload M cap room a z
    let U := BankCharges.bound e*M+M
    have hpos : 0 < addressCoefficient e first := by unfold addressCoefficient; omega
    have hU : U < 2^w := (Nat.lt_succ_self U).trans_le (Nat.le_mul_of_pos_left _ hpos) |>.trans room
    have hi : ∀ v, incoming G v < 2^w := fun v =>
      (incoming_le_cap e p bin perm positive first q cell prior payload M cap v).trans_lt ((Nat.le_add_left _ _).trans_lt hU)
    have hv := he p bin perm positive first q oldSite oldEdge portID cell aux x rep hi a (hcount a)
      (fun v => (seed_slab_le e p bin perm positive first q cell prior payload M cap a v).trans_lt hU)
    let raw := relativeRaw e p bin perm positive first q a edge portID
    have wordRoom : addressCoefficient e first * (max (BankCharges.bound e*M) U+1) < 2^w := by
      rwa [max_eq_right (Nat.le_add_right _ _)]
    obtain ⟨hfit,words⟩ := fits_physical e first p bin perm positive q hm cell prior payload M cap a raw (fun _ => rfl)
      (relative_location_le e p bin perm positive first q cell prior payload M cap edge portID a) wordRoom
    have h := run x a
    dsimp only at h
    rw [funext hv] at h
    exact h hfit z (words z)

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenBirthFields
section
/-! # Scalar locations of the immutable main birth records

The count at word zero precedes the payload. A record's first scalar follows
all words of the preceding records, and its finite column selects the exact
relocation tag and expression from the immutable template.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Birth

open BankPacket BankJoint Word CellSparse Shortening.StaticRows Crossing ParseBatchSort
open scoped Classical

theorem tape_split {I : Type*} (rs : List (RecordCode I)) (r : Fin rs.length) :
    tape rs = .const rs.length :: ((rs.take r.val).flatMap RecordCode.words ++
      (rs[r].words ++ (rs.drop (r.val+1)).flatMap RecordCode.words)) := by
  have h := congrArg (List.flatMap RecordCode.words) (List.take_append_drop r.val rs).symm
  rw [List.flatMap_append,List.drop_eq_getElem_cons r.isLt,List.flatMap_cons] at h
  exact congrArg (List.cons (.const rs.length)) h

/-- Word index of the indicated scalar in the full length-prefixed main-packet tape. -/
def wordIndex {I : Type*} (rs : List (RecordCode I)) (r : Fin rs.length) (i : Fin rs[r].words.length) :
    Fin (tape rs).length :=
  ⟨((rs.take r.val).flatMap RecordCode.words).length+i.val+1,by
    rw [tape_split rs r]
    simp only [List.length_cons,List.length_append]
    have := i.isLt
    omega⟩

/-- This finite index reads the indicated word of that record, with every prefix and tag included. -/
theorem wordIndex_read {I : Type*} (rs : List (RecordCode I)) (r : Fin rs.length) (i : Fin rs[r].words.length) :
    (tape rs)[wordIndex rs r i] = rs[r].words[i] := by
  apply Option.some.inj
  change some (tape rs)[(wordIndex rs r i).val] = some rs[r].words[i.val]
  rw [←List.getElem?_eq_getElem (wordIndex rs r i).isLt,←List.getElem?_eq_getElem i.isLt]
  change (tape rs)[((rs.take r.val).flatMap RecordCode.words).length+i.val+1]? = rs[r].words[i.val]?
  rw [tape_split rs r,List.getElem?_cons_succ,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_append_left i.isLt]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)
    (S : Type*) [Fintype S]

/-- All record slots of the immutable main bank at each seed site. -/
noncomputable abbrev Row := Σ sv : S × TemplateSite e, Fin (rows e first sv.2).length

/-- The single stored record expression at its finite template row. -/
noncomputable def code (r : Row e first S) : RecordCode (Operands e r.1.2) := (rows e first r.1.2)[r.2]

/-- Enumeration of each site's main records in source order, within one complete seed rectangle. -/
noncomputable def rowList : List (Row e first S) :=
  (List.ofFn (Fintype.equivFin (S × TemplateSite e)).symm).flatMap
    (fun z => List.ofFn (fun i : Fin (rows e first z.2).length => (⟨z,i⟩ : Row e first S)))

/-- Relocation roles are fixed by the actual immutable seed schema. -/
noncomputable def fieldTags (r : Row e first S) : List Kind := (markedCode (code e first S r)).map Prod.fst

omit [Fintype S] in
theorem columns (r : Row e first S) : (fieldTags e first S r).length = (code e first S r).words.length := by
  rw [← markedCode_words (code e first S r),List.length_map,fieldTags,List.length_map]

/-- Select exactly the emitted binary scalar of this immutable record. -/
noncomputable def scalar (r : Row e first S) (i : Fin (fieldTags e first S r).length) : Output e first :=
  ⟨r.1.2,wordIndex (rows e first r.1.2) r.2 (Fin.cast (columns e first S r) i)⟩

/-- The frozen record is stored at the exact original compiler word indices. -/
noncomputable def schema (w : ℕ) : Schema (Row e first S) (S × Output e first × Fin w) where
  rows := rowList e first S
  tags := fieldTags e first S
  width _ := w
  pin r i b := (r.1.1,scalar e first S r i,b)

/-- Every scalar selected from the public word frame has its correct fixed relocation role. -/
theorem read {w d : ℕ} (x : Pins (Row e first S) (S × Output e first × Fin w) d → Bool)
    (raw : S → Raw e → ℕ) (h : ∀ a z, value (fun j => x (.inr (a,z,j))) =
      (Packet.fieldList Packet.record (emitted e first (raw a) z.1))[z.2.val]?.getD 0)
    (r : Row e first S) :
    (schema e first S w).read x r =
      marked ((code e first S r).read (fun i => word e (raw r.1.1) (pin e r.1.2 i))) := by
  let vals := fun i => word e (raw r.1.1) (pin e r.1.2 i)
  let c := code e first S r
  let codes := markedCode c
  rw [← markedCode_eval]
  unfold Schema.read
  apply List.ext_getElem
  · simp [schema,fieldTags]
  · intro i hi hj
    let j : Fin (fieldTags e first S r).length := ⟨i,by simpa [schema] using hi⟩
    let k := Fin.cast (columns e first S r) j
    let z := scalar e first S r j
    have hh := (h r.1.1 z).trans (expr_packet e first (raw r.1.1) z).symm
    have hc : expr e first z = c.words[k] := wordIndex_read _ _ _
    have hw : c.words[k] = (codes[i]'(by simpa only [List.length_map,codes,c] using hj)).2 := by
      have hmap := markedCode_words c
      simpa [codes,k,j] using (List.getElem_of_eq hmap.symm (i := i) (by exact k.isLt))
    have hs : value (fun b => x (.inr (r.1.1,z,b))) = (codes[i]'(by simpa only [List.length_map,codes,c] using hj)).2.eval vals :=
      hh.trans (congrArg (WidthExpr.eval vals) (hc.trans hw))
    rw [List.getElem_ofFn,List.getElem_map]
    apply Prod.ext
    · simp [schema,fieldTags]
    · exact hs

end Packing.Inherited.FrozenTape.Birth

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Fused.W0021
section


-- SOURCE OAI.Computability.BorderVNP.CubeTeamRawArenaInputs
section
/-! # Arena inputs for native row scans before the payload is validated -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources BorderVNP.Cube.TeamRows
open BorderVNP.Cube.Scatter CubeHeaderInstall

/-- A layout-only assignment used to address the native arrays and the single scalar
orientation of a diagonal. No selector or crossing bit is read back from this value. -/
def Layout.addressData (a : Layout) (axis : Fin (a.n+1)) (copies : 1 ≤ a.K) :
    Data a.n a.header.d a.header.blocks a.b a.h a.K a.s :=
  ⟨axis,a.header.packetBase,a.singleBank,fun _ => (⟨0,copies⟩,fun _ => (0,0)),
    fun _ _ _ => false,fun _ _ _ => false,fun _ _ => false⟩

/-- Operands supplied by the actual header, owner vector and physical address allocation,
before any selector or row declaration has been validated. -/
structure Layout.RawInputs (a : Layout) {w : ℕ} (frame team : ℕ)
    (decl : LengthDeclaration a.n a.header.d) (copies : 1 ≤ a.K)
    (owner : Fin a.header.d → ℕ) (pub : Arg → Word w) (m : Memory w) : Prop where
  seed : Seed (a.addressData decl.1 copies) (a.scanner frame team decl.1.val a.rowSelectorBits) a.powerBase pub m
  allocation : Allocation (a.addressData decl.1 copies) (a.scanner frame team decl.1.val a.rowSelectorBits)
    a.powerBase a.vertexBase a.publicBase w
  fits : (a.scanner frame team decl.1.val a.rowSelectorBits).Fits w
  fields : (a.scanner frame team decl.1.val a.rowSelectorBits).Fields (readings m)
  directory : readings m (frame+78) = a.vertexBase
  owners : ∀ g : Fin a.header.d, readings m (a.ownerBase+g.val) = owner g
  capacity : a.vertexBase+3*vertexPrefix (a.scanner frame team decl.1.val a.rowSelectorBits) (wordOwner owner)
    a.n a.header.blocks (a.header.d*a.header.d) ≤ a.publicBase
  image : CheckImage (LocalRow.rowLayout a.header a.b a.h a.powerBase)
    (source (a.scanner frame team decl.1.val a.rowSelectorBits) a.powerBase a.n) a.n
    (a.header.header+13) (a.header.header+13+a.header.entries) decl.2 m
  checker : LocalRow.Space (LocalRow.rowLayout a.header a.b a.h a.powerBase) w a.n a.b a.h a.K a.s
    (readings pub 0) (a.header.header+13) (a.header.header+13+a.header.entries)
  labelsFit : a.header.d^(a.n+1) ≤ 2^w
  packetFit : packetTrials a.n a.header.d a.header.blocks*(a.h*a.s) < 2^w
  capFit : declarationCap a.n a.header.d a.header.blocks a.b a.h a.s < 2^w
  afterScratch : LocalRow.head (LocalRow.rowLayout a.header a.b a.h a.powerBase) a.n a.b a.h a.K a.s+8+a.h ≤ a.singleBank
  checkSafe : ∀ x ∈ source (a.scanner frame team decl.1.val a.rowSelectorBits) a.powerBase a.n,
    LocalRow.Protected a.n a.h (a.header.header+13)
      (LocalRow.head (LocalRow.rowLayout a.header a.b a.h a.powerBase) a.n a.b a.h a.K a.s) x

/-- True readbacks of the initial machine image and one ordered arena give all raw scan operands. -/
theorem Layout.rawInputs_of_words (a : Layout) {w : ℕ} (frame team : ℕ)
    (decl : LengthDeclaration a.n a.header.d) (copies : 1 ≤ a.K)
    (owner : Fin a.header.d → ℕ) (pub : Arg → Word w) (m : Memory w)
    (axes : a.header.a = a.n+1) (alphabet : 0 < a.header.d)
    (payload : 0 < a.header.blocks*(a.h*a.b)) (positive : 0 < bankWidth a.n a.b a.h a.K a.s)
    (primary : frame+112 ≤ a.header.header) (stopFit : a.stop < 2^w)
    (fixedFit : LocalRow.templateLimit a.n a.b a.h a.K a.s < 2^w)
    (capFit : declarationCap a.n a.header.d a.header.blocks a.b a.h a.s < 2^w)
    (words : a.ScannerWords frame team decl.1.val owner (readings pub) (readings m) decl.2) :
    a.RawInputs frame team decl copies owner pub m := by
  let A := a.addressData decl.1 copies
  let l := a.scanner frame team decl.1.val a.rowSelectorBits
  let row := TeamRowSources.rowLayout A l a.powerBase
  have eqLayout : row = LocalRow.rowLayout a.header a.b a.h a.powerBase := rfl
  have hblocks : 0 < a.header.blocks := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at payload
  have sp := LocalRow.space_of_arena a w frame axes alphabet hblocks (by omega) stopFit fixedFit positive
  have hdr : LocalRow.head row a.n a.b a.h a.K a.s = a.packetEnd := by
    rw [eqLayout,LocalRow.head_eq]
    rfl
  have sc := sp.1
  have finiteCube : max (Fintype.card (Selector a.n a.K a.h)) (2^(a.n+1)) < 2^w := by
    have edges : Fintype.card (Edge (a.n+1)) < 2^w := sc.edges
    simp [Edge,Vertex] at edges
    have lv : 2^(a.n+1) ≤ 2^(a.n+1)*(a.n+1) := Nat.le_mul_of_pos_right _ (by omega)
    exact max_lt sc.count (lv.trans_lt edges)
  have seed : Seed A l a.powerBase pub m :=
    ⟨words.frameBase,rfl,rfl,a.rowSelectorBits_eq,(by change row.Loaded a.n _ _; rw [eqLayout]; exact words.setup),words.labelCount,words.singleBase⟩
  have ff : l.Fields (readings m) := by
    have fr := words.frameBase
    have sd := words.setup.d
    have sh := words.setup.header
    change readings m (readings pub 0+59) = a.header.d at sd
    change readings m (readings pub 0+63) = a.header.header at sh
    rw [fr] at sd sh
    exact ⟨words.teamID,sd,sh,words.ownersBase,words.views,words.spacing,words.chosen,words.selectorCount⟩
  refine ⟨seed,a.scanner_allocation frame team decl.1.val a.rowSelectorBits w A rfl rfl primary axes
    alphabet payload positive stopFit finiteCube,a.scanner_fits w frame team decl.1.val primary stopFit sc.frameFit.square,
    ff,words.triples,words.owners,a.scanner_capacity frame team decl.1.val a.rowSelectorBits (wordOwner owner),
    a.checkImage frame team decl.1.val a.rowSelectorBits A m _ axes words.actual words.claimed words.table,
    ?_,sp.2.1.le,sp.2.2,capFit,?_,?_⟩
  · rw [words.frameBase]; exact sc
  · change LocalRow.head row a.n a.b a.h a.K a.s+8+a.h ≤ a.singleBank
    rw [hdr]
    rfl
  · intro x hx
    change LocalRow.Protected a.n a.h (a.header.header+13) (LocalRow.head row a.n a.b a.h a.K a.s) x
    rw [hdr]
    exact a.scanner_checker_protected frame team decl.1.val a.rowSelectorBits primary axes alphabet hx

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamRawArenaSides
section
/-! # Inverting the two raw scatter calls on an actual arena view -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources BorderVNP.Cube.TeamRows
open BorderVNP.Cube.Scatter DiagonalResidueRAM OwnedStages OwnedVertex CellDispatch

/-- Physical checker pointers computed from the installed arena. -/
def Layout.checkAddresses (a : Layout) : CheckAddresses :=
  ⟨a.powerBase,a.header.header,a.header.packetBase,a.header.header+13,a.header.header+13+a.header.entries⟩

variable {a : Layout} {w frame team : ℕ} {decl : LengthDeclaration a.n a.header.d} {copies : 1 ≤ a.K}
variable {owner : Fin a.header.d → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {original m mu : Memory w} {r u : Bank w} {es : List (TeamRAM.Event w)}

/-- Read the selector bank of an arbitrary returning strict call in either real directed
orientation. The prefix words and their physical interval are the only routed data required. -/
theorem Layout.RawInputs.strictSide (P : a.RawInputs frame team decl copies owner pub original)
    (p : Symbols a.header.d) (high : Bool) (raw : List Bool) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    let q := key (oriented p high)
    let src := source l a.powerBase a.n
    let out := a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q
    let v := a.checkAddresses
    owner (oriented p high).1 = team →
    (∀ x ∈ src, m x = original x) → readings r 7 = out →
    TeamRowPrepare.ReadyRow l (readings m) q (.ofWords r m) →
    raw.length = 2*a.header.blocks*(a.header.d.choose 2)^a.n*selectorWidth a.n a.K a.h →
    Resident src m (l.view q) raw →
    Runs pub mac (OwnedStages.strictSide a.n a.b a.h a.K a.s) r m es u mu →
    CheckWords a.header.blocks a.b a.h a.K a.s v pub decl p.val.1 p.val.2 u mu ∧
      (∀ x ∈ src, mu x = m x) ∧ (∀ j, Control j → j ≠ 7 → u j = r j) ∧
      u 36 = word w (l.view q+raw.length) ∧ readings u 7 = out+(2*a.header.blocks*(a.header.d.choose 2)^a.n)*(3*2^a.n) ∧
      ∃ S : Packet a.n a.header.d a.header.blocks → Selector a.n a.K a.h,
        raw = commonSelectors S decl.1 p ∧ ∀ z : {z : Packet a.n a.header.d a.header.blocks // z.1.1 decl.1 = p},
          SelectorRead.Stored (readings mu) (v.bank+packetIndex z.val*bankWidth a.n a.b a.h a.K a.s) (S z.val) := by
  intro l q src out v owned same cursor prep len bits run
  let A := a.addressData decl.1 copies
  have room := strict_prefix_room (l := l) P.capacity p high owned
  have before : a.vertexBase ≤ out := Nat.le_add_right ..
  have baseStop : a.vertexBase ≤ a.publicBase := (Nat.le_add_right ..).trans P.capacity
  have singleLow : a.singleBank ≤ a.vertexBase := (Nat.le_add_right ..).trans P.allocation.orderSingles
  have pktLow : a.header.packetBase ≤ a.singleBank := (Nat.le_add_right ..).trans P.allocation.orderPackets
  have curr := P.seed.transfer same
  have fr : (pub 0).val = l.frame := P.seed.frame
  obtain ⟨en,group⟩ := strict_entry P.seed p high r prep
  have sel : r 36 = word w (l.view q) := by
    apply Fin.ext
    exact prep.selectorCursor.trans (word_val _ _ (prep.selectorCursor ▸ (r 36).isLt)).symm
  have space : RawSideSpace a.header.blocks a.b a.h a.K a.s v a.singleBank out decl.1 p pub src := by
    refine ⟨fr ▸ P.allocation.packets,fr ▸ P.allocation.singles,fr ▸ frame_protected (A := A) (l := l) (power := a.powerBase),
      ⟨fr ▸ primary (by decide),fr ▸ primary (by decide)⟩,?_,fun x y j hj => (P.allocation.singleDest baseStop x y hj).1,
      P.allocation.orderPackets,P.allocation.orderPackets.trans (singleLow.trans before),room.trans_lt P.allocation.endFit,?_,P.checker⟩
    · intro z _ x hx
      by_contra! bad
      have off : x-A.packetAddr z < bankWidth a.n a.b a.h a.K a.s := by
        change x-bankAt v.bank _ z < _; omega
      have outside := (P.allocation.packetDest baseStop z off).1
      have le : A.packetAddr z ≤ x := bad.1
      exact outside ((Nat.add_sub_of_le le).symm ▸ hx)
    · intro x hx
      rcases P.allocation.outside hx with low | hi
      · exact .inl (low.trans_le (pktLow.trans (singleLow.trans before)))
      · exact .inr (room.trans hi)
  exact rawStrict_return v decl p high a.singleBank (l.view q) out src raw en group sel cursor curr.loaded
    (P.image.transfer same) (fr ▸ curr.labels) (fr ▸ curr.singles) space len bits run

/-- The real diagonal singleton scatter supplies the public table and endpoint registers
for its checker. The observed private singleton choices are unrestricted. -/
theorem Layout.RawInputs.diagonalSide (P : a.RawInputs frame team decl copies owner pub original) (g : Fin a.header.d) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    (∀ x ∈ source l a.powerBase a.n, m x = original x) →
    TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m) →
    Runs pub mac (OwnedStages.diagonalSide a.n) r m es u mu →
    CheckWords a.header.blocks a.b a.h a.K a.s a.checkAddresses pub decl g g u mu := by
  intro l same prep run
  let A := a.addressData decl.1 copies
  let D := A.single g g (l.view (key (g,g))) (l.crossing (key (g,g)))
  have room := (Nat.le_add_right ..).trans P.capacity
  have ready := diagonal_ready P.seed P.allocation g r room same prep
  have fr : (pub 0).val = l.frame := P.seed.frame
  exact diagonal_check_words a.checkAddresses decl g D rfl rfl rfl ready.entry ready.selector ready.crossing
    ready.loaded (fr ▸ frame_protected (A := A) (l := l) (power := a.powerBase)) P.checker (P.image.transfer same) ready.prepared
    ready.fields.1 ready.fields.2 ready.labels ready.bank ready.room run

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamRawArenaRoles
section
/-! # Native returning roles preserve the raw scan's actual source and cursors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources BorderVNP.Cube.TeamRows
open BorderVNP.Cube.Scatter OwnedStages CellDispatch

variable {a : Layout} {w frame team : ℕ} {decl : LengthDeclaration a.n a.header.d} {copies : 1 ≤ a.K}
variable {owner : Fin a.header.d → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {original m mt : Memory w} {r t : Bank w} {es : List (TeamRAM.Event w)}

/-- Actual received selector-prefix words in every directed view incident with the team. -/
def Layout.RawPrefixes (a : Layout) {w : ℕ} (frame team : ℕ) (decl : LengthDeclaration a.n a.header.d)
    (owner : Fin a.header.d → ℕ) (raw : Symbols a.header.d → List Bool) (original : Memory w) : Prop :=
  let l := a.scanner frame team decl.1.val a.rowSelectorBits
  ∀ p high, owner (oriented p high).1 = team →
    (raw p).length = 2*a.header.blocks*(a.header.d.choose 2)^a.n*selectorWidth a.n a.K a.h ∧
      Resident (source l a.powerBase a.n) original (l.view (key (oriented p high))) (raw p)

private theorem strictRoleReturn (P : a.RawInputs frame team decl copies owner pub original)
    {raw : Symbols a.header.d → List Bool} (views : a.RawPrefixes frame team decl owner raw original)
    (p : Symbols a.header.d) (high : Bool) (owned : owner (oriented p high).1 = team) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    let q := key (oriented p high)
    let src := source l a.powerBase a.n
    (∀ x ∈ src, m x = original x) → readings r 7 = a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q →
    TeamRowPrepare.ReadyRow l (readings m) q (.ofWords r m) →
    Runs pub mac (strictRole a.n a.b a.h a.K a.s) r m es t mt →
    (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7+3*strictVertices a.n a.header.d a.header.blocks ∧
      readings t 22 = q ∧ readings t 23 = a.header.d*a.header.d := by
  intro l q src same cursor prep run
  obtain ⟨_,u,mu,_,_,side,checker⟩ := seq_split run
  obtain ⟨len,bits⟩ := views p high owned
  obtain ⟨z,keep,ctrl,_,out,S,_,stored⟩ := P.strictSide p high (raw p) owned same cursor prep len (bits.congr same) side
  let v := a.checkAddresses
  have test := (LocalRow.strictChecked_run pub mac u mu (v.layout a.header.d a.header.blocks a.b a.h) decl.1 p
    a.b a.h a.K a.s v.actual v.claimed S decl.2 z.loaded z.actual z.claimed z.table z.space rfl
    P.labelsFit P.packetFit P.capFit stored z.entry.zero z.entry.one z.entry.axis z.entry.left z.entry.right).sound checker
  have ret := test.2
  refine ⟨fun x hx => (Fin.ext (ret.outside x (P.checkSafe x hx))).trans (keep x hx),?_,
    ret.cursor.trans ((congrArg Fin.val (ctrl 22 (by decide) (by decide))).trans prep.cursor),
    ret.bound.trans ((congrArg Fin.val (ctrl 23 (by decide) (by decide))).trans prep.bound)⟩
  have restore : readings t 7 = readings u 7 := ret.vertex
  rw [restore,out,cursor]
  simp only [l,q,strictVertices,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem diagonalRoleReturn (P : a.RawInputs frame team decl copies owner pub original) (g : Fin a.header.d) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    let q := key (g,g)
    let src := source l a.powerBase a.n
    (∀ x ∈ src, m x = original x) → TeamRowPrepare.ReadyRow l (readings m) q (.ofWords r m) →
    Runs pub mac (diagonalRole a.n a.b a.h a.K a.s) r m es t mt →
    (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7 ∧ readings t 22 = q ∧ readings t 23 = a.header.d*a.header.d := by
  intro l q src same prep run
  let A := a.addressData decl.1 copies
  have ready := diagonal_ready P.seed P.allocation g r ((Nat.le_add_right ..).trans P.capacity) same prep
  have fr : (pub 0).val = l.frame := P.seed.frame
  obtain ⟨_,vert,cur,bound,_,_,safe,_⟩ := diagonal_role_recover (l := l) (A := A) g ready
    (fr ▸ frame_protected (A := A) (l := l) (power := a.powerBase)) (P.image.transfer same) P.checker P.labelsFit P.capFit P.afterScratch
    P.allocation.orderSingles P.checkSafe run
  exact ⟨safe,vert,cur.trans prep.cursor,bound.trans prep.bound⟩

/-- Invert the real branch selected by the quotient and remainder. Both directed
orientations are included, even when a single team owns both symbols. -/
theorem Layout.RawInputs.visit (P : a.RawInputs frame team decl copies owner pub original)
    {raw : Symbols a.header.d → List Bool} (views : a.RawPrefixes frame team decl owner raw original)
    (q : Fin (a.header.d*a.header.d)) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    let src := source l a.powerBase a.n
    wordOwner owner (q.val/l.d) = team → (∀ x ∈ src, m x = original x) →
    readings r 7 = a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q.val →
    TeamRowPrepare.ReadyRow l (readings m) q.val (.ofWords r m) →
    Runs pub mac (if q.val/l.d = q.val%l.d then diagonalRole a.n a.b a.h a.K a.s else strictRole a.n a.b a.h a.K a.s) r m es t mt →
    (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7+(if q.val/l.d = q.val%l.d then 0 else 3*strictVertices a.n l.d a.header.blocks) ∧
      readings t 22 = q.val ∧ readings t 23 = l.d*l.d := by
  intro l src owned same cursor prep run
  let v := pairAt a.header.d q
  have keyAt : key v = q.val := congrArg Fin.val (finProdFinEquiv.apply_symm_apply q)
  have digits := key_digits v
  rw [keyAt] at digits
  change wordOwner owner (q.val/a.header.d) = team at owned
  have owns : owner v.1 = team := by simpa only [digits.1,wordOwner,dite_eq_left v.1.isLt] using owned
  have eqn : q.val/l.d = q.val%l.d ↔ v.1 = v.2 := by
    change q.val/a.header.d = q.val%a.header.d ↔ _
    rw [digits.1,digits.2]; exact ⟨Fin.ext,congrArg Fin.val⟩
  have strict (p : Symbols a.header.d) (high : Bool) (order : oriented p high = v) (different : v.1 ≠ v.2) :
      (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7+3*strictVertices a.n l.d a.header.blocks ∧
        readings t 22 = q.val ∧ readings t 23 = l.d*l.d := by
    have ho := order.symm ▸ owns
    have k : key (oriented p high) = q.val := (congrArg key order).trans keyAt
    have path := (ite_eq_right (different ∘ eqn.mp)) ▸ run
    have ret := strictRoleReturn P views p high ho same (k.symm ▸ cursor) (k.symm ▸ prep) path
    exact ⟨ret.1,ret.2.1,ret.2.2.1.trans k,ret.2.2.2⟩
  rcases lt_trichotomy v.1 v.2 with lo | eq | hi
  · rw [ite_eq_right (lo.ne ∘ eqn.mp)]
    exact strict ⟨v,lo⟩ false rfl lo.ne
  · rw [ite_eq_left (eqn.mpr eq),Nat.add_zero]
    have k : key (v.1,v.1) = q.val := by rw [eq,show (v.2,v.2) = v from Prod.ext eq.symm rfl]; exact keyAt
    have path := (ite_eq_left (eqn.mpr eq)) ▸ run
    have ret := diagonalRoleReturn P v.1 same (k.symm ▸ prep) path
    exact ⟨ret.1,ret.2.1,ret.2.2.1.trans k,ret.2.2.2⟩
  · rw [ite_eq_right (hi.ne' ∘ eqn.mp)]
    exact strict ⟨v.swap,hi⟩ true rfl hi.ne'

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamRawPhysicalScans
section
/-! # Recovering distributed selector scans from the actual returned team programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.CubeArena Physical Physical.Owned Scatter TeamRowSources TeamRowPrepare VPVNP.BurstRAM

variable {a : CubeArena.Layout} {teams w : ℕ} {decl : LengthDeclaration a.n a.header.d} {copies : 1 ≤ a.K}
variable {owner : Fin a.header.d → Fin teams} {frame : Fin teams → ℕ}
variable {pub : Fin teams → Arg → Word w} {mac : Fin teams → TeamOpcode.Macros w 8}
variable {original : Fin teams → Memory w} {raw : Symbols a.header.d → List Bool}

/-- The native group returns, physical frame words and the raw delivered prefixes give
the complete distributed scan. Every preservation assertion in the row induction is
obtained from the genuine scatter and checker of the reached branch. -/
theorem RawScans.of_physical
    (input : ∀ team : Fin teams, a.RawInputs (frame team) team.val decl copies (fun g => (owner g).val) (pub team) (original team))
    (views : ∀ team : Fin teams, a.RawPrefixes (frame team) team.val decl (fun g => (owner g).val) raw (original team))
    (returns : ∀ team, ∃ r es t mt, Runs (pub team) (mac team) (ownedGroups a.n a.b a.h a.K a.s) r (original team) es t mt) :
    Nonempty (RawScans owner pub mac decl raw a.header.blocks a.b a.h a.K a.s) := by
  let l (team : Fin teams) := a.scanner (frame team) team.val decl.1.val a.rowSelectorBits
  let num := fun g : Fin a.header.d => (owner g).val
  let old (team : Fin teams) (m : Memory w) := ∀ x ∈ source (l team) a.powerBase a.n, m x = original team x
  let J (team : Fin teams) (q : ℕ) (v : Word w) (m : Memory w) :=
    old team m ∧ v.val = a.vertexBase+3*vertexPrefix (l team) (wordOwner num) a.n a.header.blocks q
  have inventory (team : Fin teams) (m : Memory w) (same : old team m) :
      (l team).Fields (readings m) ∧ readings m ((l team).frame+78) = a.vertexBase ∧
        ∀ g < (l team).d, readings m ((l team).ownerBase+g) = wordOwner num g :=
    source_inventory (l := l team) (input team).fields (input team).directory (input team).owners same
  have visit (team : Fin teams) (q : ℕ) (hq : q < (l team).d*(l team).d)
      (owned : wordOwner num (q/(l team).d) = (l team).teamID) (r : Bank w) (m : Memory w) (same : old team m)
      (cursor : readings r 7 = a.vertexBase+3*vertexPrefix (l team) (wordOwner num) a.n a.header.blocks q)
      (prep : ReadyRow (l team) (readings m) q (.ofWords r m)) (es t mt)
      (run : Runs (pub team) (mac team)
        (if q/(l team).d = q%(l team).d then diagonalRole a.n a.b a.h a.K a.s else strictRole a.n a.b a.h a.K a.s) r m es t mt) :
      old team mt ∧ readings t 7 = readings r 7+(if q/(l team).d = q%(l team).d then 0 else 3*strictVertices a.n (l team).d a.header.blocks) ∧
        readings t 22 = q ∧ readings t 23 = (l team).d*(l team).d := by
    have obs := (input team).visit (views team) ⟨q,hq⟩ owned same cursor prep run
    exact ⟨fun x hx => (obs.1 x hx).trans (same x hx),obs.2⟩
  have advance (team : Fin teams) {q r m es t mt} (hq : q < (l team).d*(l team).d) (start : J team q (r 7) m)
      (prep : ReadyRow (l team) (readings m) q (.ofWords r m))
      (run : Visit (pub team) (mac team) (l team) (strictRole a.n a.b a.h a.K a.s)
        (diagonalRole a.n a.b a.h a.K a.s) q r m es t mt) : J team (q+1) (t 7) mt := by
    have bounded : q/(l team).d < (l team).d := (pairAt (l team).d ⟨q,hq⟩).1.isLt
    have word := (inventory team m start.1).2.2 _ bounded
    cases run with
    | skip miss =>
      have foreign : wordOwner num (q/(l team).d) ≠ (l team).teamID := fun h => miss (word.trans h)
      exact ⟨start.1,by simpa only [vertexPrefix,Finset.sum_range_succ,foreign,false_and,ite_false,Nat.add_zero] using start.2⟩
    | offDiagonal mine diff run =>
      have own := word.symm.trans mine
      have ret := visit team q hq own r m start.1 start.2 prep _ _ _ (by simpa only [ite_eq_right diff] using run)
      refine ⟨ret.1,?_⟩
      have v := ret.2.1
      change readings _ 7 = _
      rw [v,ite_eq_right diff,show readings r 7 = _ from start.2]
      simp only [vertexPrefix,Finset.sum_range_succ,own,diff,true_and,ne_eq,not_false_eq_true,ite_true,Nat.mul_add,Nat.add_assoc]
    | onDiagonal mine eq run =>
      have own := word.symm.trans mine
      have ret := visit team q hq own r m start.1 start.2 prep _ _ _ (by simpa only [ite_eq_left eq] using run)
      refine ⟨ret.1,?_⟩
      change readings _ 7 = _
      rw [ret.2.1,ite_eq_left eq,Nat.add_zero,show readings r 7 = _ from start.2]
      simp only [vertexPrefix,Finset.sum_range_succ,eq,ne_self_iff_false,and_false,ite_false,Nat.add_zero]
  have history (team : Fin teams) : ∃ z m rows gs u mu, J team 0 (z 7) m ∧ ReturnedRows (pub team) (mac team) (l team)
      (strictRole a.n a.b a.h a.K a.s) (diagonalRole a.n a.b a.h a.K a.s) 0 z m rows gs u mu := by
    obtain ⟨r,es,t,mt,run⟩ := returns team
    obtain ⟨H,zero,_⟩ := ownedGroups_return_induction a.n a.header.blocks a.b a.h a.K a.s
      (l team) (wordOwner num) (fun _ => old team) a.vertexBase (input team).fits (input team).seed.frame
      (fun _ _ => rfl) (fun _ => inventory team) (fun _ _ _ _ same => same) (visit team) run
    exact ⟨H.scanStart,original team,H.rows,H.rowEvents,H.afterScan,H.pre,⟨fun _ _ => rfl,by simpa [vertexPrefix,readings] using zero⟩,H.history⟩
  refine ⟨{
    scanLayout := l
    dimension := fun _ => rfl
    resident := J
    history := history
    advance := advance
    owns := ?_
    strict := ?_
    diagonal := ?_ }⟩
  · intro x y v m hs
    simpa only [wordOwner,dite_eq_left x.isLt,num,l,CubeArena.Layout.scanner] using (inventory (owner x) m hs.1).2.2 x.val x.isLt
  · intro p r m gs u mu start prep side
    let team := owner p.val.1
    have owned : num (oriented p false).1 = team.val := rfl
    obtain ⟨len,read⟩ := views team p false owned
    obtain ⟨word,_,_,_,_,S,eqn,stored⟩ := (input team).strictSide p false (raw p) owned start.1 start.2 prep
      len (read.congr start.1) side
    exact ⟨a.checkAddresses,word,S,eqn,stored⟩
  · intro g r m gs u mu start prep side
    exact ⟨a.checkAddresses,(input (owner g)).diagonalSide g start.1 prep side⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockRawRows
section
/-! # Measuring a returned row from the unvalidated local receive buffer

The native packet stage recovers the selectors of the visited row. Its own
checker forces the received cut length to be the subtotal for these selectors.
This identifies every received cut bit with an actual packet lane or singleton
slot of this row, independently of declarations or guesses on other teams.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube BorderVNP.Cube.Tally Physical Physical.Owned Scatter Padding.Banks
open TeamRows TeamRowSources TeamRowClock RoutingISA.CubeArena RoutingISA.OwnedStages VPVNP.BurstRAM

variable {a : CubeArena.Layout} {w frame team : ℕ} {decl : LengthDeclaration a.n a.header.d} {copies : 1 ≤ a.K}
variable {owner : Fin a.header.d → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
set_option maxHeartbeats 1600000

variable {original m mt : Memory w} {r t : Bank w} {es : List (TeamRAM.Event w)}

/-- Each owned endpoint contains a list of bits of its advertised length.
Even the two lists at a co-located pair may be supplied independently. -/
def LocalReceived (a : CubeArena.Layout) {w : ℕ} (frame team : ℕ) (decl : LengthDeclaration a.n a.header.d)
    (owner : Fin a.header.d → ℕ) (original : Memory w) : Prop :=
  let l := a.scanner frame team decl.1.val a.rowSelectorBits
  ∀ p high, owner (oriented p high).1 = team → ∃ xs : List Bool,
    xs.length = SharedRows.reserved a.header.blocks a.K a.h decl p ∧
      Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) original (l.view (key (oriented p high))) xs

/-- Measure a genuine strict return from its current raw bits and decoded arena.
Only the returned checker at this endpoint is needed to recover its cut length. -/
theorem rawStrictRole_measured (P : a.RawInputs frame team decl copies owner pub original)
    (views : LocalReceived a frame team decl owner original)
    (p : Symbols a.header.d) (high : Bool) (owned : owner (oriented p high).1 = team) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    let q := key (oriented p high)
    let src := source l a.powerBase a.n
    (∀ x ∈ src, m x = original x) →
    readings r 7 = a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q →
    TeamRowPrepare.ReadyRow l (readings m) q (.ofWords r m) →
    Runs pub mac (strictRole a.n a.b a.h a.K a.s) r m es t mt →
    traceCost es ≤ physicalRoleTicks a.header.blocks a.b a.h a.K a.s decl.1 (oriented p high).1 (oriented p high).2 ∧
      (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7+3*strictVertices a.n l.d a.header.blocks ∧
      readings t 22 = q ∧ readings t 23 = l.d*l.d := by
  intro l q src same cursor prep run
  obtain ⟨xs,size,read⟩ := views p high owned
  let width := rowSelectorBits a.n a.header.d a.header.blocks a.K a.h decl.1 (Sym2.mk p.val.1 p.val.2)
  have fit : width ≤ xs.length := size ▸ Nat.le_add_right ..
  have plen : (xs.take width).length = width := by simp only [List.length_take,Nat.min_eq_left fit]
  have count : width = 2*a.header.blocks*(a.header.d.choose 2)^a.n*selectorWidth a.n a.K a.h := by
    rw [show width = _ from strict_rowSelectorBits a.K a.h decl.1 p]
    simp [selectorWidth,VPVNP.MotifWidths.selectorBits,Selector]
  have prefixRead : Resident src m (l.view q) (xs.take width) := by
    simpa only [rawChunk,List.drop_zero,Nat.add_zero] using
      ((resident_views (power := a.powerBase) (n := a.n) read).congr same).chunk 0 width (Nat.zero_le _)
  obtain ⟨_,u,mu,_,_,stage,checker⟩ := CellDispatch.seq_split run
  obtain ⟨words,sourceKeep,regKeep,_,vertex,S,encoded,stored⟩ :=
    P.strictSide p high (xs.take width) owned same cursor prep (plen.trans count) prefixRead stage
  let v := a.checkAddresses
  have checked := (LocalRow.strictChecked_run pub mac u mu (v.layout a.header.d a.header.blocks a.b a.h)
    decl.1 p a.b a.h a.K a.s v.actual v.claimed S decl.2 words.loaded words.actual words.claimed words.table
    words.space rfl P.labelsFit P.packetFit P.capFit stored words.entry.zero words.entry.one
    words.entry.axis words.entry.left words.entry.right).sound checker
  have slen : (xs.drop width).length = subtotals itemRow (crossCount a.b a.s S) decl.1
      (Sym2.mk p.val.1 p.val.2) decl.1 := by
    apply Eq.trans _ (checked.1 decl.1).symm
    rw [List.length_drop,size]
    exact Nat.add_sub_cancel_left ..
  let suffix := (rowCrossEquiv a.b a.s S decl.1 p).symm ⟨xs.drop width,slen⟩
  let A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s :=
    ⟨decl.1,a.header.packetBase,a.singleBank,S,fun _ _ _ => false,rowSupply suffix,
      SingleRowData.extendSlots (rowSingleton suffix)⟩
  let sel := commonSelectors A.select A.axis p
  let cut := commonCrossings a.b A.axis p A.select A.supply (fun z => A.value z.1.val z.2)
  have co : cut = xs.drop width := by
    have val : (fun z : SingleSlot a.n a.header.d a.header.blocks (a.h*a.b) => A.value z.1.val z.2) = rowSingleton suffix :=
      funext (SingleRowData.extendSlots_apply _)
    dsimp only [cut]
    rw [val]
    exact commonCrossings_decode a.b a.s S decl.1 p ⟨xs.drop width,slen⟩
  have spelling : xs = sel++cut := by rw [co,show sel = xs.take width from encoded.symm,List.take_append_drop]
  have resident : Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) original (l.view q) (sel++cut) :=
    spelling ▸ read
  let out := a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q
  have before : a.vertexBase ≤ out := Nat.le_add_right ..
  have room := strict_prefix_room (l := l) P.capacity p high owned
  have seed : Seed A l a.powerBase pub original := ⟨P.seed.frame,P.seed.alphabet,P.seed.axis,P.seed.selectorCount,
    P.seed.loaded,P.seed.labels,P.seed.singles⟩
  have z := P.allocation
  have alloc : Allocation A l a.powerBase a.vertexBase a.publicBase w :=
    ⟨z.packets,z.singles,z.orderPackets,z.orderSingles,z.endFit,z.frame,z.header,z.declaration,z.owners,z.powers,z.views⟩
  have ready := strict_ready seed alloc p high r out cursor before room same prep
    (by simpa only [List.length_nil,Nat.add_zero] using Resident.slice [] sel cut (by simpa using resident))
    (Resident.slice sel cut [] (by simpa using resident))
  have sep (x : ℕ) (hx : x ∈ src) :
      x < out ∨ out+(2*a.header.blocks*(a.header.d.choose 2)^a.n)*(3*2^a.n) ≤ x := by
    rcases alloc.outside hx with low | above
    · have first : A.packetBase ≤ A.singleBase := (Nat.le_add_right ..).trans alloc.orderPackets
      have second : A.singleBase ≤ a.vertexBase := (Nat.le_add_right ..).trans alloc.orderSingles
      exact .inl (low.trans_le (first.trans (second.trans before)))
    · exact .inr (room.trans above)
  refine ⟨?_,fun x hx => (Fin.ext (checked.2.outside x (P.checkSafe x hx))).trans (sourceKeep x hx),?_,
    checked.2.cursor.trans ((congrArg Fin.val (regKeep 22 (by decide) (by decide))).trans prep.cursor),
    checked.2.bound.trans ((congrArg Fin.val (regKeep 23 (by decide) (by decide))).trans prep.bound)⟩
  · exact strictRole_return_cost (A.packet p high (l.view q) (l.crossing q)) (A.side a.powerBase l.header out) ready
      v.actual v.claimed decl.2 (P.image.transfer same) P.checker P.labelsFit P.packetFit P.capFit sep run
  · have restore : readings t 7 = readings u 7 := checked.2.vertex
    change readings t 7 = readings r 7+3*strictVertices a.n a.header.d a.header.blocks
    rw [restore,vertex,cursor]
    simp only [l,q,strictVertices,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

/-- A diagonal visit uses the real layout and private singleton choices. It has
no received selector or crossing input. -/
theorem rawDiagonalRole_cost (P : a.RawInputs frame team decl copies owner pub original) (g : Fin a.header.d) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    (∀ x ∈ source l a.powerBase a.n, m x = original x) →
    TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m) →
    Runs pub mac (diagonalRole a.n a.b a.h a.K a.s) r m es t mt →
    traceCost es ≤ physicalRoleTicks a.header.blocks a.b a.h a.K a.s decl.1 g g := by
  intro l same prep run
  let A := a.addressData decl.1 copies
  have before : a.vertexBase ≤ a.publicBase := (Nat.le_add_right ..).trans P.capacity
  have ready : DiagonalReady A l a.powerBase g pub r m := diagonal_ready P.seed P.allocation g r before same prep
  have fr : (pub 0).val = l.frame := P.seed.frame
  exact diagonalRole_return_cost (l := l) (pub := pub) (mac := mac) A a.powerBase a.checkAddresses.actual a.checkAddresses.claimed decl.2 g ready
    (by rw [fr]; exact frame_protected (A := A) (l := l) (power := a.powerBase)) (P.image.transfer same)
    P.checker P.labelsFit P.capFit run

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedReplaySetup
section
/-! # Instantiating the owned bytecode from its decoded common inputs

The private fiber can vary freely. The scalar layout and every shared word
read by the traversal depend only on the recovered declaration, the true
scheduler, and the two actual directed receiver buffers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows
open TeamRowSources Scatter Assignment Padding.Banks Tally

/-- Literal received lists, before splitting them into selector and crossing parts. -/
def Layout.RawViews (ar : Layout) {w : ℕ} (frame team axis : ℕ) (owner : Fin ar.header.d → ℕ)
    (raw : Symbols ar.header.d → List Bool) (m : Memory w) : Prop :=
  let l := ar.scanner frame team axis ar.rowSelectorBits
  ∀ (p : Symbols ar.header.d) (high : Bool), owner (oriented p high).1 = team →
    Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m (l.view (key (oriented p high))) (raw p)

/-- Numeric resource bounds of the concrete post-geometry arena. -/
structure Layout.ReplayRoom (ar : Layout) (w frame : ℕ) : Prop where
  axes : ar.header.a = ar.n+1
  alphabet : 0 < ar.header.d
  payload : 0 < ar.header.blocks*(ar.h*ar.b)
  positive : 0 < bankWidth ar.n ar.b ar.h ar.K ar.s
  primary : frame+112 ≤ ar.header.header
  stopFit : ar.stop < 2^w
  fixedFit : LocalRow.templateLimit ar.n ar.b ar.h ar.K ar.s < 2^w
  capFit : declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s < 2^w

variable {Team : Type*}
variable (ar : Layout)
variable (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Team)

/-- The actual shared emission of a routed assignment is the selector prefix and
the physical crossing words of its native packet and singleton data. -/
theorem shared_bankData (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) (p : Symbols ar.header.d) :
    let A := bankData q.2 ar.header.packetBase ar.singleBank
    sharedWords (Routed.trueDeclaration ar.b ar.s q.1) (Routed.physicalShared owners q) p =
      commonSelectors A.select A.axis p ++ commonCrossings ar.b A.axis p A.select A.supply (fun z => A.value z.1.val z.2) := by
  intro A
  have singles : (fun z : SingleSlot ar.n ar.header.d ar.header.blocks (ar.h*ar.b) => A.value z.1.val z.2) =
      (fun z => lookup q.2 (.inl z)) := by
    funext z
    exact SingleRowData.extendSlots_apply (fun v => lookup q.2 (.inl v)) z
  rw [singles,commonCrossings_eq_keys]
  rfl

/-- The receiver's original raw buffers, not a presumed private execution, suffice
to initialize the real roles for any assignment with that common emission. -/
theorem Layout.replaySetup {w : ℕ} (code : Team ↪ ℕ) (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners)
    (u : Team) (pub : Arg → Word w) (m : Memory w) (decl : LengthDeclaration ar.n ar.header.d)
    (raw : Symbols ar.header.d → List Bool)
    (shape : Routed.trueDeclaration ar.b ar.s q.1 = decl)
    (emits : sharedWords (Routed.trueDeclaration ar.b ar.s q.1) (Routed.physicalShared owners q) = raw)
    (room : ar.ReplayRoom w (readings pub 0))
    (words : ar.ScannerWords (readings pub 0) (code u) decl.1.val (code ∘ owners q.1) (readings pub) (readings m) decl.2)
    (received : ar.RawViews (readings pub 0) (code u) decl.1.val (code ∘ owners q.1) raw m) :
    let l := ar.scanner (readings pub 0) (code u) decl.1.val ar.rowSelectorBits
    let A := bankData q.2 ar.header.packetBase ar.singleBank
    PhysicalSetup (l := l) A (code ∘ owners q.1) ar.powerBase ar.vertexBase ar.publicBase
      (ar.header.header+13) (ar.header.header+13+ar.header.entries) decl.2 pub m := by
  subst decl
  intro l A
  apply ar.physicalSetup_of_words (readings pub 0) (code u) A (code ∘ owners q.1) pub m
    rfl rfl rfl room.axes room.alphabet room.payload room.positive room.primary room.stopFit room.fixedFit room.capFit words
  intro p high own
  let addr := l.view (key (oriented p high))
  let sel := commonSelectors A.select A.axis p
  let cut := commonCrossings ar.b A.axis p A.select A.supply (fun z => A.value z.1.val z.2)
  have read : Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m addr (sel++cut) := by
    have spell : raw p = sel++cut := (congrFun emits p).symm.trans (shared_bankData ar owners q p)
    exact spell ▸ received p high own
  change Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m addr sel ∧
    Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m (addr+sel.length) cut
  exact ⟨by simpa only [List.length_nil,Nat.add_zero] using Resident.slice [] sel cut (by simpa only [List.nil_append] using read),
    Resident.slice sel cut [] (by simpa only [List.append_nil] using read)⟩

end RoutingISA.CubeArena

namespace Cube.TeamRows

open RoutingISA

/-- Every fetched instruction of a complete owned-group stage is native, including
the positive binary choices. Thus a common extension of two finite tapes forces
identical full runs from the same entry state. -/
theorem ownedGroups_native (n b h K s : ℕ) : ∀ pc, (ownedGroups n b h K s).program.tag pc = .native := by
  apply Code.program_tag_native
  have st := (LocalRow.strictChecked n b h K s).nativeOnly_of_unsigned (LocalRow.strictChecked_unsigned ..)
  have dt := (LocalRow.diagonalChecked n b h K s).nativeOnly_of_unsigned (LocalRow.diagonalChecked_unsigned ..)
  simp only [ownedGroups,scan,body,select,strictRole,diagonalRole,OwnedStages.diagonalSide,Code.block,Code.nativeOnly,
    OwnedStages.strictSide_nativeOnly,OwnedStages.singleStage_nativeOnly,st,dt,Bool.and_self]
  rfl

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedReturnedAssignment
section
/-! # Recovering one routed assignment from all actual team returns

The shared words determine the public selectors and their common cut bits.
Extend each team's actual finite private tape by zeroes, read the expected
number of keys, and replay that assignment from the original machine states.
Native return uniqueness forces each complete actual tape, trace and memory
to equal its replay. In particular, the original tape lengths are recovered
from the runs and the final endpoint banks carry this one assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical Physical.NativeAssignments Scatter Scatter.Assignment Padding.Banks HostAddress
open RoutingISA RoutingISA.Owned DiagonalResidueRAM VPVNP.BurstRAM

/-- Complete native owned-group returns at all teams of a single execution. -/
structure Returns (Team : Type*) (ar : CubeArena.Layout) (w : ℕ) where
  /-- Physical public input registers of each team. -/
  pub : Team → Arg → Word w
  /-- Instruction-table macro environment of each original run. -/
  macros : Team → TeamOpcode.Macros w 8
  /-- Register bank after installation and before ownership scanning. -/
  initialRegs : Team → Bank w
  /-- Physical memory before each ownership traversal. -/
  input : Team → Memory w
  /-- Chronological native events emitted by the original machines. -/
  events : Team → List (TeamRAM.Event w)
  /-- Register banks returned by the original traversals. -/
  finalRegs : Team → Bank w
  /-- Returned physical memories containing vertex and endpoint banks. -/
  output : Team → Memory w
  path : ∀ t, Runs (pub t) (macros t) (ownedGroups ar.n ar.b ar.h ar.K ar.s)
    (initialRegs t) (input t) (events t) (finalRegs t) (output t)

variable {Team : Type*} [DecidableEq Team] {w : ℕ} (ar : CubeArena.Layout)
variable (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Team)
variable (code : Team ↪ ℕ) (F : Returns Team ar w)

/-- Chronological private bits of the original returning machine, including every local choice. -/
def Returns.tape (t : Team) : List Bool := (F.events t).flatMap TeamRAM.Event.choices

/-- The actual scanner at one team for the common declared coordinate. -/
def Returns.layout (decl : LengthDeclaration ar.n ar.header.d) (t : Team) : TeamRowPrepare.Layout :=
  ar.scanner (readings (F.pub t) 0) (code t) decl.1.val ar.rowSelectorBits

/-- A complete record of what all returned machines observed. -/
def Returns.observed (decl : LengthDeclaration ar.n ar.header.d) (raw : Symbols ar.header.d → List Bool) :
    Routed.Words ar.n ar.header.d Team := ⟨decl,raw,F.tape ar⟩

/-- Real state and input-bank consequences for the one recovered assignment,
including actual vertex counts, protected inputs, and every owned vertex read. -/
structure Recovered (decl : LengthDeclaration ar.n ar.header.d) (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) :
    Prop where
  traces : ∀ t, TraceOK (F.events t)
    (Routed.dispatchWord owners code (F.layout ar code decl) (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) q t)
    (F.events t).length
  costs : ∀ t, traceCost (F.events t) ≤ 4+(ticks (F.layout ar code decl t) (wordOwner (code ∘ owners q.1))
    (physicalCostAt (F.layout ar code decl t) ar.header.blocks ar.b ar.h ar.K ar.s (chosen ar.b ar.s q.1))+11)
  completion : ∀ t, PhysicalCompletion (l := F.layout ar code decl t)
    (bankData q.2 ar.header.packetBase ar.singleBank) (code ∘ owners q.1) ar.powerBase ar.vertexBase
    (F.input t) (fun _ _ => True) (F.finalRegs t) (F.output t)
  endBanks : EndBanks (chosen ar.b ar.s q.1) (owners q.1) (fun _ => ar.header.packetBase) (fun _ => ar.singleBank)
    (fun t => readings (F.output t)) (fun x => lookup q.2 (.inl x)) (demands q.2) ar.K ar.s

/-- From an actual decoded common payload and all returning programs recover
the exact physical private lengths and exactly one routed assignment with the
original machine memories as its endpoint and vertex banks. -/
theorem Returns.recover (decl : LengthDeclaration ar.n ar.header.d) (raw : Symbols ar.header.d → List Bool)
    (shared : DeclaredShared ar.header.blocks ar.b ar.h ar.K ar.s decl) (emits : sharedWords decl shared = raw)
    (room : ∀ t, ar.ReplayRoom w (readings (F.pub t) 0)) (width : 0 < w)
    (words : ∀ t, ar.ScannerWords (readings (F.pub t) 0) (code t) decl.1.val (code ∘ owners shared.1.val)
      (readings (F.pub t)) (readings (F.input t)) decl.2)
    (received : ∀ t, ar.RawViews (readings (F.pub t) 0) (code t) decl.1.val (code ∘ owners shared.1.val) raw (F.input t)) :
    (∀ t, (F.tape ar t).length = (teamPrivateKeys ar.b ar.s shared.1.val decl.1 (owners shared.1.val) t).length) ∧
      ∃! q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners, q.1 = shared.1.val ∧
        Routed.Realizes owners code (F.layout ar code decl) (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) q
          (F.observed ar decl raw) ∧ Recovered ar owners code F decl q := by
  let l := F.layout ar code decl
  let count t := (teamPrivateKeys ar.b ar.s shared.1.val decl.1 (owners shared.1.val) t).length
  let pad t := ChoiceTape.segment (ChoiceTape.extend (F.tape ar t)) 0 (count t)
  let candidate : Routed.Words ar.n ar.header.d Team := ⟨decl,raw,pad⟩
  have sizes (t : Team) : (pad t).length = count t := by simp [pad,ChoiceTape.segment]
  obtain ⟨q,⟨select,real⟩,unique⟩ := Routed.unique_dispatch_of_decoded owners code l (fun _ => ar.header.packetBase)
    (fun _ => ar.singleBank) (fun _ => rfl) (fun _ => rfl) candidate shared emits sizes
  let A := bankData q.2 ar.header.packetBase ar.singleBank
  have prescribed (t : Team) : choices (l t) (wordOwner (code ∘ owners q.1)) (A.privateTapeAt (l t)) = pad t :=
    congrFun real.2.2 t
  have each (t : Team) :
      TraceOK (F.events t) (choices (l t) (wordOwner (code ∘ owners q.1)) (A.privateTapeAt (l t))) (F.events t).length ∧
      traceCost (F.events t) ≤ 4+(ticks (l t) (wordOwner (code ∘ owners q.1))
        (physicalCostAt (l t) ar.header.blocks ar.b ar.h ar.K ar.s A.axis)+11) ∧
      PhysicalCompletion (l := l t) A (code ∘ owners q.1) ar.powerBase ar.vertexBase
        (F.input t) (fun _ _ => True) (F.finalRegs t) (F.output t) := by
    have installed := ar.replaySetup owners code q t (F.pub t) (F.input t) decl raw real.1 real.2.1
      (room t) (select ▸ words t) (select ▸ received t)
    obtain ⟨fs,r,m,run,trace,budget,done⟩ := ownedGroups_physical_run installed (F.macros t) (F.initialRegs t)
    obtain ⟨suffix,other,compatible⟩ := ChoiceTape.compatible (F.tape ar t) (count t)
    have agreement := (congrArg (· ++ suffix) (trace.2.1.trans (prescribed t))).trans compatible
    obtain ⟨he,hr,hm⟩ := unique_returns (ownedGroups_native ar.n ar.b ar.h ar.K ar.s) run (F.path t) agreement
    rw [he] at trace budget
    rw [hr,hm] at done
    exact ⟨trace,budget,done⟩
  have tapes : pad = F.tape ar := funext fun t => (prescribed t).symm.trans (each t).1.2.1.symm
  have eqn : candidate = F.observed ar decl raw := Routed.Words.ext rfl rfl tapes
  have banks := A.endBanks_of_views width (owners q.1) (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) F.output
    (fun t x own => (each t).2.2.views x (congrArg code own))
  have singles : (fun x : SingleSlot ar.n ar.header.d ar.header.blocks (ar.h*ar.b) => A.value x.1.val x.2) =
      (fun x => lookup q.2 (.inl x)) := by
    funext x
    exact SingleRowData.extendSlots_apply (fun v => lookup q.2 (.inl v)) x
  rw [singles] at banks
  refine ⟨fun t => (congrArg List.length (congrFun tapes t)).symm.trans (sizes t),
    q,⟨select,eqn ▸ real,⟨fun t => (each t).1,fun t => (each t).2.1,fun t => (each t).2.2,banks⟩⟩,?_⟩
  intro q' hq'
  exact unique q' ⟨hq'.1,eqn ▸ hq'.2.1⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterRawArenaDelivery
section
/-! # Initializing the raw native traversal from the genuine delivered words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRowSources
open DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}

/-- The whole delivered row survives the actual constant installation on either owner,
without requiring its prefix or declaration to have passed any check. -/
theorem SharedWriters.raw_arena_views (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (team : Fin (R+1)) (template : Frame) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (banks : g.banks = ar.pairBase) (spacing : g.stride = ar.pairStride) :
    let hist := H team
    let frame := CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
    let idBase := CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s
    CubeConstants.Fits frame w (readings hist.pub 0) idBase id →
      CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2) →
      ∀ {es out mem}, Runs hist.pub hist.macros (CubeConstants.install id) hist.history.val.2.1 hist.history.val.2.2 es out mem →
        ar.RawViews (readings hist.pub 0) team.val decl.1.val (fun x => (group x).val) (f.receivedRows g group) mem := by
  intro hist frame idBase fit fields es out mem install p high owned
  let l := ar.scanner (readings hist.pub 0) team.val decl.1.val ar.rowSelectorBits
  have destination : (if high then group p.val.2 else group p.val.1) = team := by cases high <;> exact Fin.ext owned
  let base := if high then g.view p.val.2 p.val.1 else g.view p.val.1 p.val.2
  obtain ⟨_,_,_,lower,upper⟩ := writer.declaredRows symbols p
  have read : Resident (pairRegion g) hist.history.val.2.2 base (f.receivedRows g group p) := by
    change Resident _ (H team).history.val.2.2 _ _
    rw [←destination]
    cases high <;> first | exact lower | exact upper
  have arena : g.banks+g.stride*g.groups^2 ≤ frame.zeroAddr := by
    simpa only [banks,spacing,symbols.groups,frame,CubeConstants.inArena] using ar.orderedViews_before_tables
  have preserve x (hx : x ∈ pairRegion g) := TeamHistory.install_before hist frame idBase id fit fields install x (hx.2.trans_le arena)
  have region : Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d)) = pairRegion g := by
    simp only [l,CubeArena.Layout.scanner,pairRegion,banks,spacing,symbols.groups,pow_two]
  have pointer : l.view (key (oriented p high)) = base := by
    have shared : l.view (key (oriented p high)) = (TeamRowPrepare.Layout.ofShared g team.val).view (key (oriented p high)) := by
      simp only [l,CubeArena.Layout.scanner,TeamRowPrepare.Layout.view,TeamRowPrepare.Layout.ofShared,banks,spacing]
    rw [shared,TeamRowPrepare.Layout.ofShared_view,symbols.groups,(key_digits (oriented p high)).1,(key_digits (oriented p high)).2]
    cases high <;> rfl
  change Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) mem (l.view (key (oriented p high))) _
  rw [region,pointer]; exact read.congr preserve

/-- The raw directed rows yield the exact selector slices read by the native candidate loop. -/
theorem SharedWriters.raw_arena_prefixes (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group) (team : Fin (R+1))
    (mem : Memory w)
    (views : ar.RawViews (readings (H team).pub 0) team.val decl.1.val (fun x => (group x).val) (f.receivedRows g group) mem) :
    ar.RawPrefixes (readings (H team).pub 0) team.val decl (fun x => (group x).val)
      (fun p => (f.receivedRows g group p).take (rowSelectorBits ar.n ar.header.d ar.header.blocks ar.K ar.h decl.1 (Sym2.mk p.val.1 p.val.2))) mem := by
  intro p high owned
  let u := if high then group p.val.2 else group p.val.1
  let width := rowSelectorBits ar.n ar.header.d ar.header.blocks ar.K ar.h decl.1 (Sym2.mk p.val.1 p.val.2)
  have count := (writer.raw_prefix symbols p high ar.powerBase (H u).history.val.2.2 (fun _ _ => rfl)).1
  have read := resident_views (power := ar.powerBase) (n := ar.n) (views p high owned)
  exact ⟨count,by simpa only [rawChunk,List.drop_zero,Nat.add_zero] using read.chunk 0 width (Nat.zero_le _)⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedScannerWords
section
/-! # Retaining the actual scanner inputs through shared transmission and lookup installation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM CubeHeaderInstall BorderVNP.Cube

/-- All metadata and the immutable declared row array are below the pair
directory. The shared writer may update the physical row count at frame 13. -/
theorem Layout.ScannerWords.transfer {a : Layout} {frame team axis : ℕ} {owner : Fin a.header.d → ℕ}
    {p : Arg → ℕ} {orig out : ℕ → ℕ} {rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ}
    (words : a.ScannerWords frame team axis owner p orig rows) (axes : a.header.a = a.n+1)
    (frameLow : frame+112 ≤ a.header.header)
    (same : ∀ x < a.pairDirectory, x ≠ frame+13 → out x = orig x) :
    a.ScannerWords frame team axis owner p out rows := by
  have bank := LocalRow.arenaExtents a
  have powers := a.source_order.2.1
  have dir : a.pairDirectory = a.ownerBase+a.header.d := rfl
  have cap : a.packetEnd+8+a.h ≤ a.powerBase := bank.2.1
  have H : a.header.header+13+2*a.header.entries+a.header.a = a.header.packetBase := rfl
  have primary (j : ℕ) (hj : j < 112) (different : j ≠ 13) : out (frame+j) = orig (frame+j) := by
    exact same _ (by omega) (by omega)
  have primary' (j : ℕ) (hj : j < 112) (different : j ≠ 13) :
      frameField p out j = frameField p orig j := by
    simp only [frameField,words.frameBase]
    exact primary _ hj different
  have hWord (j : ℕ) (hj : j < 13) : out (a.header.header+j) = orig (a.header.header+j) :=
    same _ (by omega) (by omega)
  have entry (s t : Fin a.header.d) (j : Fin (a.n+1)) :
      out (a.header.header+13+a.header.entries+(CubeLengths.entryOrder a.header.d (a.n+1) ((s,t),j)).val) =
      orig (a.header.header+13+a.header.entries+(CubeLengths.entryOrder a.header.d (a.n+1) ((s,t),j)).val) := by
    have hk := (CubeLengths.entryOrder a.header.d (a.n+1) ((s,t),j)).isLt
    change _ < a.header.d*a.header.d*(a.n+1) at hk
    have shape : a.header.d*a.header.d*(a.n+1) = a.header.entries := by simp [Inputs.entries,axes]
    have hke := hk.trans_le shape.le
    exact same _ (by omega) (by omega)
  have inputs := words.setup
  have loaded : (LocalRow.rowLayout a.header a.b a.h a.powerBase).Loaded a.n p out :=
    ⟨(primary' 59 (by decide) (by decide)).trans inputs.d,(primary' 60 (by decide) (by decide)).trans inputs.axes,
     (primary' 61 (by decide) (by decide)).trans inputs.bc,(primary' 62 (by decide) (by decide)).trans inputs.power,
     (primary' 63 (by decide) (by decide)).trans inputs.header,(hWord 7 (by decide)).trans inputs.blocks,
     (hWord 8 (by decide)).trans inputs.bank,fun j hj =>
       (same (a.powerBase+j) (by omega) (by omega)).trans (inputs.powers j hj)⟩
  exact ⟨words.frameBase,loaded,(hWord 0 (by decide)).trans words.actual,(hWord 1 (by decide)).trans words.claimed,
    fun u v j => (entry u v j).trans (words.table u v j),(primary 0 (by decide) (by decide)).trans words.teamID,
    (primary 56 (by decide) (by decide)).trans words.labelCount,(primary 77 (by decide) (by decide)).trans words.ownersBase,
    (primary 78 (by decide) (by decide)).trans words.triples,(primary 85 (by decide) (by decide)).trans words.views,
    (primary 86 (by decide) (by decide)).trans words.spacing,(primary 88 (by decide) (by decide)).trans words.singleBase,
    (hWord 5 (by decide)).trans words.chosen,(hWord 6 (by decide)).trans words.selectorCount,
    fun g => (same (a.ownerBase+g.val) (by have := g.isLt; omega) (by omega)).trans (words.owners g)⟩

end RoutingISA.CubeArena

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
  {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}

/-- A real returning team delivery and the following native lookup installation
preserve all the scanner metadata of the shared writer's physical input. -/
theorem SharedWriters.scannerWords_after_install (writer : SharedWriters f g src) (ar : CubeArena.Layout)
    (frame count axis : ℕ) (u : Fin (R+1)) (group : Fin ar.header.d → ℕ)
    (rows : Sym2 (Fin ar.header.d) → Fin (ar.n+1) → ℕ) (template : Frame)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (table : f.table = ar.table frame count)
    (physicalFrame : g.frame = frame) (frameLow : frame+112 ≤ ar.header.header)
    (axes : ar.header.a = ar.n+1)
    (source : ar.ScannerWords frame u.val axis group (readings (H u).pub) (src u) rows) :
    let layout := CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
    let idBase := CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s
    CubeConstants.Fits layout w (readings (H u).pub 0) idBase id →
      CubeConstants.Fields layout (readings (H u).pub 0) idBase (readings (H u).history.val.2.2) →
      ∀ {es out mem}, Runs (H u).pub (H u).macros (CubeConstants.install id)
        (H u).history.val.2.1 (H u).history.val.2.2 es out mem →
        ar.ScannerWords frame u.val axis group (readings (H u).pub) (readings mem) rows := by
  intro layout idBase fit fields es out mem run
  apply source.transfer axes frameLow
  intro x hx different
  have records : ar.pairDirectory ≤ ar.records := by unfold CubeArena.Layout.records CubeArena.Layout.hostDirectory; omega
  have post : ar.pairDirectory ≤ ar.stop := by
    unfold CubeArena.Layout.stop CubeArena.Layout.cellBank CubeArena.Layout.pairBase TableLayout.reserveEnd
      CubeArena.Layout.records CubeArena.Layout.hostDirectory
    omega
  have kept := TeamHistory.install_before (H u) layout idBase id fit fields run x (hx.trans_le post)
  have prior := writer.returned_static ar frame count table u x (hx.trans_le records) (physicalFrame ▸ different)
  exact (congrArg Fin.val kept).trans prior

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPhysicalDeclaration
section
/-! # Actual native team histories give the distributed declaration checker -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

/-- Raw declaration scans constructed from the successful shared writers, their
real received RAM, and the consecutive installer and owned-group returns on every
team. The only initial table is the decoded *advertised* declaration. -/
theorem SharedWriters.physical_scans (writer : SharedWriters f g src) (ar : CubeArena.Layout)
    (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (template : Frame) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)
    (banks : g.banks = ar.pairBase) (spacing : g.stride = ar.pairStride) (copies : 1 ≤ ar.K)
    (room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0))
    (table : ∀ u, f.table = ar.table (readings (H u).pub 0) count)
    (atFrame : ∀ u, g.frame = readings (H u).pub 0)
    (words : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val) (readings (H u).pub) (src u) decl.2) :
    let layout := CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
    let idBase := CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s
    (∀ u, CubeConstants.Fits layout w (readings (H u).pub 0) idBase id) →
    (∀ u, CubeConstants.Fields layout (readings (H u).pub 0) idBase (readings (H u).history.val.2.2)) →
    (∀ u, ∃ es out mem fs t mt, Runs (H u).pub (H u).macros (CubeConstants.install id)
      (H u).history.val.2.1 (H u).history.val.2.2 es out mem ∧
      Runs (H u).pub (H u).macros (ownedGroups ar.n ar.b ar.h ar.K ar.s) out mem fs t mt) →
    Nonempty (RawScans group (fun u => (H u).pub) (fun u => (H u).macros) decl
      (fun p => (f.receivedRows g group p).take (rowSelectorBits ar.n ar.header.d ar.header.blocks ar.K ar.h decl.1
        (Sym2.mk p.val.1 p.val.2))) ar.header.blocks ar.b ar.h ar.K ar.s) := by
  intro layout idBase fits fields stages
  choose es out mem fs t mt install scan using stages
  have initial (u : Fin (R+1)) := writer.scannerWords_after_install ar (readings (H u).pub 0) count decl.1.val u
    (fun x => (group x).val) decl.2 template id (table u) (atFrame u) (room u).primary (room u).axes (words u)
    (fits u) (fields u) (install u)
  have inputs (u : Fin (R+1)) := ar.rawInputs_of_words (readings (H u).pub 0) u.val decl copies
    (fun x => (group x).val) (H u).pub (mem u) (room u).axes (room u).alphabet (room u).payload
    (room u).positive (room u).primary (room u).stopFit (room u).fixedFit (room u).capFit (initial u)
  exact RawScans.of_physical inputs (fun u => writer.raw_arena_prefixes symbols u (mem u)
    (writer.raw_arena_views symbols u template id banks spacing (fits u) (fields u) (install u)))
    (fun u => ⟨out u,fs u,t u,mt u,scan u⟩)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterReturnedOwnedViews
section
/-! # The full unvalidated shared words at the owned-team replay entry

The returned transmission gives the same raw list in both directed buffers
of a strict symbol row. The table installer writes only after those buffers.
Consequently the input to each team's traversal contains its literal received
word, before any selector check, declaration validation, or private replay.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRowSources DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

/-- At the actual handoff from installation to the owned-group loop, both the
scalar scanner metadata and all unvalidated row words are resident together.
The single installer trace supplies both conclusions on the same memory. -/
theorem SharedWriters.replayInputs_after_install (writer : SharedWriters f g src) (ar : CubeArena.Layout)
    (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (u : Fin (R+1)) (template : Frame) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)
    (banks : g.banks = ar.pairBase) (spacing : g.stride = ar.pairStride)
    (room : ar.ReplayRoom w (readings (H u).pub 0)) (table : f.table = ar.table (readings (H u).pub 0) count)
    (pFrame : g.frame = readings (H u).pub 0)
    (source : ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
      (readings (H u).pub) (src u) decl.2) :
    let hist := H u
    let frame := CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
    let idBase := CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s
    CubeConstants.Fits frame w (readings hist.pub 0) idBase id →
      CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2) →
      ∀ {es out mem}, Runs hist.pub hist.macros (CubeConstants.install id)
        hist.history.val.2.1 hist.history.val.2.2 es out mem →
      ar.ScannerWords (readings hist.pub 0) u.val decl.1.val (fun x => (group x).val)
        (readings hist.pub) (readings mem) decl.2 ∧
      ar.RawViews (readings hist.pub 0) u.val decl.1.val (fun x => (group x).val) (f.receivedRows g group) mem := by
  intro hist frame idBase fit fields es out mem install
  exact ⟨writer.scannerWords_after_install ar (readings hist.pub 0) count decl.1.val u _ decl.2 template id
      table pFrame room.primary room.axes source fit fields install,
    writer.raw_arena_views symbols u template id banks spacing fit fields install⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end
end
