module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G014
public import OAI.Compact.P051
public import OAI.Grouped.G023
public import OAI.Grouped.G009
public import OAI.Grouped.G006
public import OAI.Grouped.G013
public import OAI.Grouped.G022
public import OAI.Grouped.G001
public import OAI.Grouped.G024
public import OAI.Compact.P044
public import OAI.Grouped.G020
public import OAI.Grouped.G018
public import OAI.Grouped.G016
public import OAI.Grouped.G012
public import Mathlib.Data.List.OfFn

@[expose] public section

-- CLEAN MODULE OAI.Compact.P055
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubeLabelDirectoryProgram
section


/-! # One fixed RAM program constructing the sparse directory and choosing all labels -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

/-- The complete public label routine, including its own directory initialization. -/
def directoryProgram : Code := .seq program LabelTrial.program

/-- Initialization and choice use only deterministic team instructions. -/
theorem directoryProgram_deterministic : directoryProgram.deterministic = true := by decide

/-- Exact bound for initialization from the occupied source and destination arrays. -/
def initTicks (l : Layout) := 63+6*l.cells+40*l.cableCount+13*l.deliveryCount+4*l.labels^2+5*l.labels

/-- The constants in the initialization bound count actual row slots and both loop ends. -/
theorem initTicks_eq (l : Layout) : initTicks l = setup.slots + (Phase.clear.ticks l +
    (Phase.cable.ticks l + (Phase.delivery.ticks l + (Phase.cableBins.ticks l + Phase.dataBins.ticks l)))) := by
  change initTicks l = 53 + (l.cells*6+2+(l.cableCount*40+2+(l.deliveryCount*13+2+
    (l.labels*l.labels*4+2+(l.labels*5+2)))))
  unfold initTicks
  ring

/-- Clearing and construction take linear time in the cells, descriptors and mean bins. -/
theorem initTicks_le (l : Layout) :
    initTicks l ≤ 63*(l.cells+l.cableCount+l.deliveryCount+l.labels^2+1) := by
  have leq : l.labels ≤ l.labels^2 := Nat.le_self_pow (by decide) _
  unfold initTicks
  omega

/-- Per-cell incident lists extracted from the actual initial cable triples. -/
def directoryRows (l : Layout) (m : ℕ → ℕ) (c : ℕ) : List LabelTrial.Incident :=
  incidents (cableAt l m) c l.cableCount

/-- From the original frame, with arbitrary starting registers, the combined
native execution returns the chooser's full memory image and the winning label
word at every cell. Its tick count includes both initialization and all scans. -/
theorem directoryProgram_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (z : ℕ) (s : Bank w) (m : Memory w) :
    let before := readings m
    let l := layout (pub 0).val before
    let p := LabelTrial.Frame.decode (pub 0).val before
    let rows := directoryRows l before
    let initial := (image l before).mem
    let pref := p.prefix z rows initial
    (pub 0).val+56 < l.heads → (pub 0).val+56 < 2^w →
    Allocated l → Endpoints l before → Fits l w before → p.Fitted w z rows initial →
    ∃ tr t mt, Runs pub macros directoryProgram s m tr t mt ∧
      traceCost tr ≤ initTicks l + LabelTrial.assignmentTicks LabelTrial.setup.slots z l.cells
        (fun c => (rows c).length) ∧
      (t 1).val = l.cells ∧ readings mt = pref l.cells ∧
      ∀ c < l.cells, (mt (p.labels+c)).val = (p.winner z c (pref c) (rows c)).val := by
  intro before l p rows initial pref frame hf al ep fit chooser
  have hz : l.labels*l.labels < 2^w := by
    have count := chooser.count
    change l.labels^2+l.labels < 2^w at count
    rw [pow_two] at count
    omega
  obtain ⟨es,u,mu,build,bc,ready⟩ := program_runs pub macros s m hf hz (room_of_fits l before w al ep fit)
  have mem : readings mu = initial := ready.2.2.2
  have untouched := (image_view l before al ep).input
  have field (k : ℕ) (hk : k ≤ 56) : readings mu ((pub 0).val+k) = before ((pub 0).val+k) := by
    rw [mem]; exact untouched _ (by omega)
  have eq : LabelTrial.Frame.decode (pub 0).val (readings mu) = p := by
    dsimp only [p,LabelTrial.Frame.decode]
    simp only [field _ (by decide : 56 ≤ 56),field _ (by decide : 11 ≤ 56),
      field _ (by decide : 48 ≤ 56),field _ (by decide : 49 ≤ 56),field _ (by decide : 50 ≤ 56),
      field _ (by decide : 51 ≤ 56),field _ (by decide : 52 ≤ 56),field _ (by decide : 53 ≤ 56)]
  obtain ⟨fs,t,mt,choose,fc,endCell,table,win⟩ := LabelTrial.program_run pub macros z rows u mu hf
    (by rw [eq,mem]; exact chooser)
  rw [eq] at fc endCell table win
  rw [mem] at table win
  refine ⟨es++fs,t,mt,build.seq choose,?_,endCell,table,win⟩
  rw [initTicks_eq]
  exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add bc fc)

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0252x2
section


-- SOURCE OAI.Computability.BorderVNP.LabelIndexChooserSpace
section
/-! # Static words of the indexed label chooser at every cell and bin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

/-- Completed cell decisions alter only cache words and the labels already assigned. -/
theorem Frame.prefix_off (p : Frame) (z : ℕ) (rows : ℕ → List Incident) (m : ℕ → ℕ) (c a : ℕ)
    (cache : ∀ i < p.Z^2+p.Z, a ≠ p.cacheAddr i) (lab : ∀ j < c, a ≠ p.labels+j) :
    p.prefix z rows m c a = m a := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Frame.prefix,Function.update_of_ne (lab c (Nat.lt_succ_self _))]
    unfold Frame.updated
    rw [PassBins.image_off _ _ _ a cache]
    exact ih fun j hj => lab j (Nat.lt_succ_of_lt hj)

private theorem sums_congr (q : Query) (m n : ℕ → ℕ) (es : List Incident)
    (labels : ∀ e ∈ es, m (q.labels+e.other) = n (q.labels+e.other)) : q.sums m es = q.sums n es := by
  have eq : es.map (q.weights m) = es.map (q.weights n) := List.map_congr_left fun e he =>
    by simp only [Query.weights,labels e he]
  simpa only [Query.sums,List.map_map,Function.comp_def] using congrArg (fun xs : List (ℕ×ℕ) =>
    ((xs.map Prod.fst).sum,(xs.map Prod.snd).sum)) eq

/-- Numerators are functions only of the incident endpoint labels and the cell's own demand. -/
theorem Frame.incident_congr (p : Frame) (c v i : ℕ) (m n : ℕ → ℕ) (es : List Incident)
    (labs : ∀ e ∈ es, m (p.labels+e.other) = n (p.labels+e.other))
    (data : m (p.demands+c) = n (p.demands+c)) :
    p.incident c v i m es = p.incident c v i n es := by
  unfold incident
  split
  · exact sums_congr _ m n es labs
  · rw [data]

end RoutingISA.LabelTrial

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- A cache word always belongs to one of the two allocated bin segments. -/
theorem cache_between (l : Layout) (al : Allocated l) (lab i : ℕ) (hi : i < l.labels^2+l.labels) :
    l.cableMean ≤ (l.trialFrame lab).cacheAddr i ∧ (l.trialFrame lab).cacheAddr i < l.dataMean+l.labels := by
  have sep := al.cableMean
  rw [← pow_two] at sep
  change l.cableMean ≤ (if i < l.labels^2 then l.cableMean+i else l.dataMean+(i-l.labels^2)) ∧ _
  dsimp only [Layout.trialFrame,Frame.cacheAddr]
  split <;> omega

/-- The output label array can be placed before the heads or after the final cache. -/
def LabelSegment (l : Layout) (lab : ℕ) : Prop :=
  lab+l.cells ≤ l.heads ∨ l.dataMean+l.labels ≤ lab

/-- The endpoint label of any real cell is outside the whole bin cache. -/
theorem LabelSegment.off_cache {l : Layout} {lab : ℕ} (placement : LabelSegment l lab)
    (al : Allocated l) {c i : ℕ} (hc : c < l.cells) (hi : i < l.labels^2+l.labels) :
    lab+c ≠ (l.trialFrame lab).cacheAddr i := by
  have bounds := cache_between l al lab i hi
  have heads := al.heads
  have nodes := al.nodes
  have data := al.data
  unfold LabelSegment at placement
  omega

/-- Words between the heads and the first cache survive every completed cell. -/
theorem prefix_directory {l : Layout} (al : Allocated l) {lab : ℕ} (placement : LabelSegment l lab)
    (z : ℕ) (rows : ℕ → List Incident) (m : ℕ → ℕ) (c a : ℕ) (hc : c ≤ l.cells)
    (lo : l.heads ≤ a) (hi : a < l.cableMean) :
    (l.trialFrame lab).prefix z rows m c a = m a := by
  apply Frame.prefix_off
  · intro i h
    have bounds := cache_between l al lab i h
    omega
  · intro j hj
    change a ≠ lab+j
    have sep := al.cableMean
    unfold LabelSegment at placement
    omega

/-- Public word bounds for the source directory and its cable and demand sums. -/
structure ChooserSpace (l : Layout) (m : ℕ → ℕ) (lab w : ℕ) : Prop where
  /-- The final cache segment fits in the word address space. -/
  endAddr : l.dataMean+l.labels ≤ 2^w
  /-- All label words fit in the same address space. -/
  labelAddr : lab+l.cells ≤ 2^w
  /-- All cable subtotals, scaled by the common denominator, fit. -/
  cableCap : sumWidth (Cable.width ∘ cableAt l m) l.cableCount*l.labels^2 < 2^w
  /-- All scaled demand subtotals fit. -/
  dataCap : sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount*l.labels^2 < 2^w

/-- Native scan guards and numerators on a partially written bin pass agree with those on
the current prefix. The addresses come from the initialized sparse directory. -/
theorem indexed_pass_space {l : Layout} {m : ℕ → ℕ} {a : Acc}
    (view : View l m a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels)
    (al : Allocated l) (ep : Endpoints l m) {lab w : ℕ} (placement : LabelSegment l lab)
    (space : ChooserSpace l m lab w) (z c v i : ℕ) (commit : Bool)
    (hz : 0 < l.labels) (hc : c < l.cells) (hi : i < l.labels^2+l.labels) :
    let p := l.trialFrame lab
    let rows := fun j => incidents (cableAt l m) j l.cableCount
    let t := p.prefix z rows a.mem c
    let cur := (p.bins c v t (rows c)).memory commit t i
    p.room w c v i cur (rows c) ∧ p.incident c v i cur (rows c) = p.incident c v i t (rows c) := by
  intro p rows t cur
  have untouched (x : ℕ) (off : ∀ j < i, x ≠ p.cacheAddr j) : cur x = t x := by
    cases commit with
    | false => rfl
    | true => exact (p.bins c v t (rows c)).image_off t i x off
  have prev (x : ℕ) (lo : l.heads ≤ x) (high : x < l.cableMean) : cur x = a.mem x := by
    rw [untouched x (fun j hj eq => by have hlow : l.cableMean ≤ p.cacheAddr j := (cache_between l al lab j (hj.trans hi)).1; omega)]
    exact prefix_directory al placement z rows a.mem c x hc.le lo high
  have heads := al.heads
  have nodes := al.nodes
  have data := al.data
  have de := untouched (l.data+c) (fun j hj eq => by
    have hlow : l.cableMean ≤ p.cacheAddr j := (cache_between l al lab j (hj.trans hi)).1; omega)
  refine ⟨frame_room view al ep cur lab w c v i hz hc hi (prev _ (by omega) (by omega))
    (fun x lo high => prev x (by omega) (by omega)) (prev _ (by omega) (by omega))
    space.endAddr space.labelAddr space.cableCap space.dataCap, p.incident_congr c v i cur t (rows c) ?_ de⟩
  intro e he
  have hb := (incidents_bounded l m ep c le_rfl).1 e he
  exact untouched _ (fun j hj => placement.off_cache al hb (hj.trans hi))

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.LabelIndexChooserFit
section
/-! # Fit of the complete label program on the indexed traffic table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial MeanChoice

/-- At each trial the old cache and both incident subtotals are the scaled means for
the original traffic table. The pinned set and label map can vary with the cell. -/
def IndexedBinMeans (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m)
    (lab z : ℕ) (initial : ℕ → ℕ) : Prop :=
  ∀ (c : Fin l.cells) (v : Fin (z+1)),
    let p := l.trialFrame lab
    let rows := fun j => incidents (cableAt l m) j l.cableCount
    let t := p.prefix z rows initial c.val
    let b := p.bins c.val v.val t (rows c.val)
    let traffic := fromTables l m ep
    ∃ (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)),
      (∀ j, t (b.addr (binOrdinal z j).val) = cache traffic s x j) ∧
      (∀ j, b.before (binOrdinal z j).val = incidentSum traffic c s x j) ∧
      (∀ j, b.after (binOrdinal z j).val =
        incidentSum traffic c (insert c s) (Function.update x c v) j)

/-- All native cell and bin passes fit the allocated address space and selected word
width. The hypotheses bound only the public layout, raw volumes and mathematical means. -/
theorem indexed_frame_fitted {l : Layout} {m : ℕ → ℕ} {a : Acc}
    (view : View l m a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels)
    (al : Allocated l) (ep : Endpoints l m) {lab w z : ℕ} (placement : LabelSegment l lab)
    (space : ChooserSpace l m lab w) (hz : l.labels = z+1)
    (count : l.labels^2+l.labels < 2^w)
    (cacheCap : totalWidth (fromTables l m ep)*(z+1)^2 < 2^w)
    (scoreCap : 2*(z+1)^6*(totalWidth (fromTables l m ep))^2 < 2^w)
    (model : IndexedBinMeans l m ep lab z a.mem) :
    (l.trialFrame lab).Fitted w z (fun j => incidents (cableAt l m) j l.cableCount) a.mem := by
  let p := l.trialFrame lab
  let rows j := incidents (cableAt l m) j l.cableCount
  have labels := space.labelAddr
  have sep : p.cables+p.Z^2 ≤ p.data := by simpa only [p,Layout.trialFrame,pow_two] using al.cableMean
  have both (c : Fin l.cells) (v : Fin (z+1)) (change : Bool) :
      PassRoom p w c.val v.val (p.prefix z rows a.mem c.val) (rows c.val) change := by
    have src (i : ℕ) (hi : i < p.Z^2+p.Z) :=
      indexed_pass_space view al ep placement space z c.val v.val i change
        (hz ▸ Nat.zero_lt_succ _) c.isLt hi
    refine ⟨fun i hi => (src i hi).1,fun i hi => (src i hi).2,?_⟩
    intro i hi
    let t := p.prefix z rows a.mem c.val
    let b := p.bins c.val v.val t (rows c.val)
    obtain ⟨s,x,means,old,new⟩ := model c v
    have small : i < (z+1)^2+(z+1) := by simpa only [p,Layout.trialFrame,hz] using hi
    cases change
    · exact trial_fits (fromTables l m ep) s x c v b t means new 0
        (by simpa only [Nat.zero_add] using scoreCap) i small
    · exact commit_fits (fromTables l m ep) s x c v b t means old new cacheCap i 0 small
        fun j hj eq => (Nat.ne_of_gt hj) (p.cacheAddr_injective sep eq)
  refine ⟨hz,count,fun c hc => ?_,fun _ hc _ hi => placement.off_cache al hc hi,?_,?_⟩
  · change lab+c < 2^w
    change c < l.cells at hc
    omega
  · intro c hc v
    exact both ⟨c,hc⟩ v false
  · intro c hc
    exact both ⟨c,hc⟩ (p.winner z c (p.prefix z rows a.mem c) (rows c)) true

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelResources
section
/-! # A common word envelope for initialization and all public label trials -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial Cube.MeanChoice TeamScales Filter

/-- Aggregate compressed widths before self-cables are absorbed. -/
def inputWidth (l : Layout) (m : ℕ → ℕ) := sumWidth (Cable.width ∘ cableAt l m) l.cableCount +
  sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount

/-- Dropping absorbed self-cables only decreases the volume used by the chooser. -/
theorem totalWidth_le_inputWidth (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) :
    totalWidth (fromTables l m ep) ≤ inputWidth l m := by
  rw [totalWidth_tables]
  exact Nat.add_le_add_right (sumWidth_le le_rfl fun _ _ => by
    simp only [Function.comp_apply, liveWidth]; split <;> omega) _

/-- A single polynomial bound covers the number of bins, each incident sum, and
the entire accumulated trial score, also for empty source arrays. -/
def wordEnvelope (Z volume : ℕ) := 4*(volume+1)^2*(Z+1)^6

/-- Numerical capacities required by the row and cache proof. -/
theorem wordCaps (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (w : ℕ)
    (cap : wordEnvelope l.labels (inputWidth l m) < 2^w) :
    l.labels^2+l.labels < 2^w ∧
    sumWidth (Cable.width ∘ cableAt l m) l.cableCount*l.labels^2 < 2^w ∧
    sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount*l.labels^2 < 2^w ∧
    totalWidth (fromTables l m ep)*l.labels^2 < 2^w ∧
    2*l.labels^6*(totalWidth (fromTables l m ep))^2 < 2^w := by
  let D := inputWidth l m
  let Z := l.labels
  have hz : Z^2 ≤ (Z+1)^6 := (Nat.pow_le_pow_left (Nat.le_succ Z) 2).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  have hd : D ≤ (D+1)^2 := (Nat.le_succ D).trans (Nat.le_self_pow (by decide) _)
  have hC : sumWidth (Cable.width ∘ cableAt l m) l.cableCount ≤ D := Nat.le_add_right ..
  have hD : sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount ≤ D := Nat.le_add_left ..
  have hL : totalWidth (fromTables l m ep) ≤ D := totalWidth_le_inputWidth l m ep
  have hscaled : D*Z^2 < 2^w := calc
    _ ≤ (D+1)^2*(Z+1)^6 := Nat.mul_le_mul hd hz
    _ ≤ 4*(D+1)^2*(Z+1)^6 := by gcongr; exact Nat.le_mul_of_pos_left _ (by decide)
    _ < _ := cap
  refine ⟨?_,(Nat.mul_le_mul_right _ hC).trans_lt hscaled,
    (Nat.mul_le_mul_right _ hD).trans_lt hscaled,(Nat.mul_le_mul_right _ hL).trans_lt hscaled,?_⟩
  · have base : Z^2+Z ≤ (Z+1)^2 := by nlinarith
    have hs : (Z+1)^2 ≤ (Z+1)^6 := Nat.pow_le_pow_right (by omega) (by decide)
    exact ((base.trans hs).trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 4*(D+1)^2))).trans_lt cap
  · have bound : 2*Z^6*(totalWidth (fromTables l m ep))^2 ≤ 4*(D+1)^2*(Z+1)^6 := calc
      _ ≤ 4*(Z+1)^6*(D+1)^2 := by gcongr <;> omega
      _ = _ := by ring
    exact bound.trans_lt cap

/-- The common envelope also covers the constructor's raw, unscaled and
single-label-scaled input volumes. -/
theorem Fits.of_envelope (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (w : ℕ)
    (hz : 0 < l.labels) (addresses : l.dataMean+l.labels ≤ 2^w)
    (cap : wordEnvelope l.labels (inputWidth l m) < 2^w) : Fits l w m := by
  obtain ⟨_,cab,dat,_,_⟩ := wordCaps l m ep w cap
  have pos : 0 < l.labels^2 := pow_pos hz 2
  refine ⟨addresses,(Nat.le_mul_of_pos_right _ pos).trans_lt cab,
    (Nat.le_mul_of_pos_right _ pos).trans_lt dat,?_⟩
  exact (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)).trans_lt dat

/-- For the paper's alphabet and traffic volume, the complete word envelope and all
polynomial base addresses fit one team word, uniformly in the number of processors. -/
theorem eventually_envelope {α ξ : ℝ} (hα : 0 < α) (a : ℕ) (small : α*a < 1/10^6)
    (hξ : 0 ≤ ξ) (B d : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ r R w base volume : ℕ, 1 ≤ r → R ≤ n →
    logWidth r n^2 ≤ w → base ≤ (2*n*r)^d → volume ≤ B*(exterior ξ r n*R+1) →
    base + wordEnvelope (labelCount α a n) volume < 2^w := by
  filter_upwards [eventually_label_word hα a small hξ (4*(B+1)^2) d] with n bound
  intro r R w base volume hr hR hw hb hv
  let W := exterior ξ r n * R
  have hvol : volume+1 ≤ (B+1)*(W+1) := by change volume ≤ B*(W+1) at hv; rw [Nat.add_mul]; omega
  apply lt_of_le_of_lt _ (bound r R w base hr hR hw hb)
  apply Nat.add_le_add_left
  unfold wordEnvelope
  rw [show 4*(B+1)^2*(W+1)^2 = 4*((B+1)*(W+1))^2 by ring]
  gcongr

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelDirectoryTicks
section
/-! # Sparse end-to-end cost of constructing and traversing the label directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial Finset
open scoped BigOperators

/-- Adding a live oriented cable increases the degree only at its two endpoints. -/
theorem Cable.prepend_length (e : Cable) (c : ℕ) (xs : List Incident) :
    (e.prepend c xs).length ≤ xs.length + (if c=e.src then 1 else 0) + (if c=e.dst then 1 else 0) := by
  unfold Cable.prepend
  split_ifs <;> (try simp only [List.length_cons]) <;> omega

/-- The total number of linked visits across the cells is at most twice the number
of physical cable descriptors, even with parallel cables and absorbed rows. -/
theorem incidence_count_le (rows : ℕ → Cable) (cells n : ℕ) :
    (∑ c ∈ range cells, (incidents rows c n).length) ≤ 2*n := by
  induction n with
  | zero => simp [incidents]
  | succ i ih =>
    have h := sum_le_sum (s := range cells) (fun c _ => (rows i).prepend_length c (incidents rows c i))
    change (∑ c ∈ range cells, ((rows i).prepend c (incidents rows c i)).length) ≤ _
    apply h.trans
    rw [sum_add_distrib,sum_add_distrib]
    simp only [sum_ite_eq',Finset.mem_range]
    split_ifs <;> omega

/-- Total cost of the fixed initializer followed by all candidate and commit passes. -/
def directoryTicks (l : Layout) (z : ℕ) (m : ℕ → ℕ) :=
  initTicks l + assignmentTicks RoutingISA.LabelTrial.setup.slots z l.cells
    (fun c => (directoryRows l m c).length)

/-- The complete machine is linear in the actual cell and descriptor counts and
uses a cubic factor in the number of labels. -/
theorem directoryTicks_le (l : Layout) (m : ℕ → ℕ) (z : ℕ) (hz : l.labels = z+1) :
    directoryTicks l z m ≤ 600*(1+l.cells+l.cableCount+l.deliveryCount)*(l.labels+1)^3 := by
  let n := 1+l.cells+l.cableCount+l.deliveryCount
  let k := (l.labels+1)^3
  have pos : 0 < n := by dsimp [n]; omega
  have one : 0 < k := by dsimp [k]; positivity
  have sq : l.labels^2 ≤ k := by
    dsimp [k]
    nlinarith only [Nat.zero_le (l.labels^3), Nat.zero_le (l.labels^2), Nat.zero_le l.labels]
  have count : (∑ c ∈ range l.cells, (directoryRows l m c).length) ≤ 2*l.cableCount :=
    incidence_count_le _ _ _
  have scan := assignmentTicks_le (setupSlots := RoutingISA.LabelTrial.setup.slots) (by decide) z l.cells
    (fun c => (directoryRows l m c).length)
  rw [← hz] at scan
  have nn := Nat.le_mul_of_pos_right n one
  have kk := Nat.le_mul_of_pos_left k pos
  have init := initTicks_le l
  have a : initTicks l ≤ 126*(n*k) := by have hn : n = 1+l.cells+l.cableCount+l.deliveryCount := rfl; omega
  have c : 1+l.cells+(∑ i ∈ range l.cells, (directoryRows l m i).length) ≤ 2*n := by dsimp [n]; omega
  have b := (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 200 c))
  change directoryTicks l z m ≤ 600*n*k
  unfold directoryTicks
  calc
    _ ≤ 126*(n*k)+(200*(2*n))*k := Nat.add_le_add a (scan.trans b)
    _ = 526*(n*k) := by ring
    _ ≤ 600*n*k := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)

/-- The physical rate obeys the manuscript's scan envelope for sparse descriptor counts. -/
theorem directoryTicks_le_envelope (l : Layout) (m : ℕ → ℕ) (z B degree : ℕ) (hz : l.labels = z+1)
    (counts : 1+l.cells+l.cableCount+l.deliveryCount ≤ B*(l.cells+1)*(degree+1)) :
    directoryTicks l z m ≤ MeanChoice.scanEnvelope (600*B) l.cells degree l.labels := by
  apply (directoryTicks_le l m z hz).trans
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left 600 counts)
    (Nat.pow_le_pow_right (show 0 < l.labels+1 by omega) (show 3 ≤ 6 by decide))
  simpa only [MeanChoice.scanEnvelope,Nat.mul_assoc] using h

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0298x0
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyPacketLookupLoop
section
/-! # Exact native execution over the selected packet vertices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacket

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM


variable {w : ℕ}

/-- Bounds for the packet descriptor, every referenced bit, and the selected ID table word. -/
def supplied (m : Memory w) (table limit : ℕ) : ℕ → List Request → Prop
  | _, [] => True
  | p, r::rs => p+2 ≤ limit ∧ r.start+r.digits.length ≤ limit ∧
    (∀ d ∈ r.digits, d.1 < limit) ∧ table+r.index < limit ∧ r.resident m p ∧
    supplied m table limit (p+2) rs

private theorem supplied_congr (m m' : Memory w) (table limit p : ℕ) (rs : List Request)
    (he : ∀ i < limit, m' i = m i) (h : supplied m table limit p rs) : supplied m' table limit p rs := by
  induction rs generalizing p with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨hp,hd,href,ht,⟨a,b,c⟩,tail⟩ := h
    exact ⟨hp,hd,href,ht,⟨(congrArg Fin.val (he p (by omega))).trans a,
      (congrArg Fin.val (he _ (by omega))).trans b,DiagonalTallyMaterialize.refs_congr m m' _ _ _ he c hd href⟩,
      ih _ tail⟩

/-- Successive selected ID words in the actual output array. -/
def selectedWords (m : Memory w) : ℕ → List (Word w) → Memory w
  | _, [] => m
  | d, x::xs => selectedWords (Function.update m d x) (d+1) xs

theorem selectedWords_before (m : Memory w) (d a : ℕ) (xs : List (Word w)) (ha : a<d) :
    selectedWords m d xs a = m a := by
  induction xs generalizing m d with
  | nil => rfl
  | cons x xs ih =>
    rw [selectedWords,ih _ _ (by omega),Function.update_of_ne ha.ne]

/-- Exact one-word output per owned vertex. -/
theorem selectedWords_at (m : Memory w) (d : ℕ) (xs : List (Word w))
    (i : ℕ) (hi : i<xs.length) : selectedWords m d xs (d+i) = xs[i] := by
  induction xs generalizing m d i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [selectedWords,selectedWords_before _ (d+1) d _ (by omega)]
    | succ i =>
      rw [selectedWords,show d+(i+1) = (d+1)+i by omega,ih _ _ _ (by simpa using hi)]
      rfl

private theorem loop_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (rs : List Request) (p stop dst table limit : ℕ) (hs : ready s p stop dst table)
    (hr : supplied m table limit p rs) (hsep : limit ≤ dst) (hend : p+2*rs.length = stop)
    (hroom : dst+rs.length < 2^w) :
    ∃ es t, Runs pub mac loop s m es t (selectedWords m dst (rs.map fun r => m (table+r.index))) ∧
      traceCost es ≤ 11*rs.length+8*(rs.map fun r => r.digits.length).sum+1 ∧
      ready t stop stop (dst+rs.length) table := by
  induction rs generalizing s m p dst with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at hend
    refine ⟨_,s,.whileDone (by change ¬(s 40).val < (s 41).val; rw [hs.1,hs.2.1,hend]; omega),?_,?_⟩
    · simp [traceCost,VPVNP.RAMBuckets.cost,tick,TeamTranscript.Action.extra]
    · simpa [hend] using hs
  | cons r rs ih =>
    obtain ⟨_,_,_,hTable,resident,tail⟩ := hr
    have hstop : stop < 2^w := hs.2.1 ▸ (s 41).isLt
    simp only [List.length_cons,Nat.mul_succ] at hend hroom
    obtain ⟨a,t,ra,ha,ht⟩ := body_runs pub mac s m r p stop dst table hs resident (by omega)
      (by omega) (by omega)
    let mt := Function.update m dst (m (table+r.index))
    have preserve (i : ℕ) (hi : i<limit) : mt i = m i := Function.update_of_ne (by omega) ..
    have hr' := supplied_congr m mt table limit (p+2) rs preserve tail
    obtain ⟨b,z,rb,hb,hz⟩ := ih t mt (p+2) (dst+1) ht hr' (by omega) (by omega) (by omega)
    have stable : (rs.map fun q => mt (table+q.index)) = rs.map fun q => m (table+q.index) := by
      apply List.map_congr_left
      intro q hq
      have loc (rs : List Request) (ptr : ℕ) (hr : supplied m table limit ptr rs)
          (hq : q ∈ rs) : table+q.index < limit := by
        induction rs generalizing ptr with
        | nil => simp at hq
        | cons z zs ih =>
          rcases List.mem_cons.mp hq with rfl | hm
          · exact hr.2.2.2.1
          · exact ih _ hr.2.2.2.2.2 hm
      exact preserve _ (loc rs (p+2) tail hq)
    rw [stable] at rb
    refine ⟨_,z,.whileStep (by change (s 40).val < (s 41).val; rw [hs.1,hs.2.1]; omega) ra rb,?_,?_⟩
    · change 1+traceCost (a++b) ≤ _
      rw [show traceCost (a++b) = traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ,Nat.mul_add]
      omega
    · simpa only [List.length_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hz

/-- The four directory words accessed by the fixed packet table routine. -/
def frameAt (pub : Arg → Word w) (m : Memory w) (p dst table n : ℕ) : Prop :=
  (m ((pub 0).val+45)).val = p ∧ (m ((pub 0).val+46)).val = n ∧
    (m ((pub 0).val+47)).val = table ∧ (m ((pub 0).val+71)).val = dst

/-- Run the compiled table on the actual list of owned packet vertices, producing
exactly the IDs retrieved from the finite table. The loop's digits come only from the
referenced selector, vertex, shared demand and supply banks and the two literal words. -/
theorem packetLookup_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (rs : List Request) (p dst table limit : ℕ)
    (hf : frameAt pub m p dst table rs.length) (hs : supplied m table limit p rs)
    (hsep : limit ≤ dst) (hdir : (pub 0).val+71 < 2^w)
    (hptr : p+2*rs.length < 2^w) (hout : dst+rs.length < 2^w) :
    ∃ es t, Runs pub mac packetLookup s m es t (selectedWords m dst (rs.map fun r => m (table+r.index))) ∧
      traceCost es ≤ setup.slots+11*rs.length+8*(rs.map fun r => r.digits.length).sum+1 ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) := by
  obtain ⟨hp,hn,hTab,hd⟩ := hf
  have hw : w ≠ 0 := by rintro rfl; simp at hdir
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [setup,readFrame,Code.block,Code.evalNat,Code.safeReadOnly,readings,Function.update,addressOp,
      addressOpFits,hp,hn,hw]; omega
  obtain ⟨a,t,ra,ha,ht⟩ := Code.runReadOnly setup pub mac m s safe
  have loaded : ready t p (p+2*rs.length) dst table := by
    change readings t 40 = _ ∧ readings t 41 = _ ∧ readings t 42 = _ ∧ readings t 43 = _ ∧ readings t 63 = _
    rw [ht]
    simp [setup,readFrame,Code.block,Code.evalNat,readings,Function.update,addressOp,hp,hd,hTab,hn,two_mul]
  obtain ⟨b,z,rb,hb,_⟩ := loop_runs pub mac t m rs p _ dst table limit loaded hs hsep rfl hout
  have run := ra.seq rb
  refine ⟨_,_,run,?_,DiagonalTallyRAM.ordinary_run (show DiagonalTallyRAM.ordinary packetLookup = true by decide) run⟩
  rw [show traceCost (a++b) = traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]; omega

end DiagonalTallyPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyPacketEmit
section
/-!
# Emitting physical packet lookup operands from the owned triples

The ownership scan emits triples (packet base, selector number, vertex number). The first
native loop writes a begin/end pair for each row. The second resolves each digit's
fixed recipe into a literal word address or a relative packet address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacketEmit

open VPVNP.BurstRAM RoutingISA

/-- The frame fields for the generated operand vectors. -/
structure Frame where
  /-- The number of owned packet vertices. -/
  count : ℕ
  /-- First input triple. -/
  triples : ℕ
  /-- Start of fixed relative recipes indexed by selector, vertex and digit. -/
  recipes : ℕ
  /-- First generated absolute bit reference. -/
  refs : ℕ
  /-- First generated row descriptor. -/
  descriptors : ℕ
  /-- Word holding literal zero. -/
  zeroAddr : ℕ
  /-- Word holding literal one. -/
  oneAddr : ℕ
  /-- Digits in every fixed lookup argument. -/
  width : ℕ
  /-- Cardinality of the cube vertex alphabet. -/
  vertices : ℕ

/-- Initial values of the native frame fields. -/
def Frame.resident (f : Frame) (pub : Arg → ℕ) (m : ℕ → ℕ) : Prop :=
  let a := pub 0
  m (a+46) = f.count ∧ m (a+78) = f.triples ∧ m (a+79) = f.recipes ∧
    m (a+80) = f.refs ∧ m (a+45) = f.descriptors ∧ m (a+81) = f.zeroAddr ∧
    m (a+82) = f.oneAddr ∧ m (a+83) = f.width ∧ m (a+84) = f.vertices

/-- Shared row-major recipe location for the selected cube vertex and digit. -/
def Frame.recipeAddr (f : Frame) (m : ℕ → ℕ) (i j : ℕ) : ℕ :=
  f.recipes+(m (f.triples+3*i+1)*f.vertices+m (f.triples+3*i+2))*f.width+j

/-- Address represented by one code from the fixed finite recipe table. -/
def Frame.resolve (f : Frame) (base code : ℕ) : ℕ :=
  if code=0 then f.zeroAddr else if code=1 then f.oneAddr else base+(code-2)

/-- Result of the absolute-address computation for one flattened reference. -/
def Frame.refValue (f : Frame) (m : ℕ → ℕ) (k : ℕ) : ℕ :=
  f.resolve (m (f.triples+3*(k/f.width))) (m (f.recipeAddr m (k/f.width) (k%f.width)))

/-- Word of the flattened begin/end descriptor array. -/
def Frame.descValue (f : Frame) (k : ℕ) : ℕ := f.refs+(k/2+k%2)*f.width

/-- A prefix of an output array as an actual memory update. -/
def written (dst : ℕ) (output : ℕ → ℕ) (m : ℕ → ℕ) (n a : ℕ) : ℕ :=
  if dst ≤ a ∧ a-dst<n then output (a-dst) else m a

theorem written_at (dst : ℕ) (output m : ℕ → ℕ) {n i : ℕ} (hi : i<n) :
    written dst output m n (dst+i) = output i := by simp [written,hi]

theorem written_before (dst : ℕ) (output m : ℕ → ℕ) {n i : ℕ} (hi : i<dst) :
    written dst output m n i = m i := by simp [written,Nat.not_le_of_lt hi]

/-- The next word write extends the physical prefix by one. -/
theorem written_step (dst : ℕ) (out m : ℕ → ℕ) (i : ℕ) :
    Function.update (written dst out m i) (dst+i) (out i) = written dst out m (i+1) := by
  funext a
  by_cases he : a=dst+i
  · subst a; simp [written]
  · rw [Function.update_of_ne he]
    unfold written; split_ifs <;> first | rfl | omega

/-- Read the native directory and prepare both flattened loop bounds. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 3,
  readFrame 4 62 63 46,readFrame 5 62 63 78,readFrame 6 62 63 79,readFrame 7 62 63 80,
  readFrame 8 62 63 45,readFrame 9 62 63 81,readFrame 10 62 63 82,readFrame 11 62 63 83,
  readFrame 12 62 63 84,.binary .add 13 4 4,.binary .mul 14 4 11,.copy 15 0]

/-- One half of a row descriptor: use the row number and side to compute its begin or end. -/
def descStep : Code := .block [
  .binary .div 16 15 2,.binary .mod 17 15 2,.binary .add 16 16 17,.binary .mul 16 16 11,
  .binary .add 16 7 16,.binary .add 17 8 15,.store 17 16,.binary .add 15 15 1]

/-- Use the flattened reference index to locate its triple and selected recipe slot. -/
def selectRef : Code := .block [
  .binary .div 16 15 11,.binary .mod 17 15 11,.binary .mul 16 3 16,.binary .add 16 5 16,
  .load 18 16,.binary .add 16 16 1,.load 19 16,.binary .add 16 16 1,.load 20 16,
  .binary .mul 19 19 12,.binary .add 19 19 20,.binary .mul 19 19 11,
  .binary .add 19 6 19,.binary .add 19 19 17,.load 21 19]

/-- Relocate a literal or relative packet address according to the static recipe. -/
def resolveRef : Code := .ifEq 21 0 (.copy 22 9) (.ifEq 21 1 (.copy 22 10)
  (.seq (.binary .sub 22 21 2) (.binary .add 22 18 22)))

/-- Store the computed absolute address and advance the flattened reference cursor. -/
def storeRef : Code := .block [.binary .add 23 7 15,.store 23 22,.binary .add 15 15 1]

/-- Compute and write the next actual packet argument source. -/
def refStep : Code := .seq selectRef (.seq resolveRef storeRef)

/-- Produce all reference operands from the triples, before reading the selected IDs. -/
def emitReferences : Code := .block [setup,.whileLt 15 13 descStep,.copy 15 0,.whileLt 15 14 refStep]

/-- The immutable source tables precede both outputs, and all reached addresses fit
the actual word space. The directory's fixed recipe contents can be shared among all teams. -/
structure Frame.Fits (f : Frame) (m : ℕ → ℕ) (w frame : ℕ) : Prop where
  /-- Full runtime frame is below the fresh arrays. -/
  frameBefore : frame+85 ≤ f.descriptors
  /-- The triple stream is below the generated descriptors. -/
  triplesBefore : f.triples+3*f.count ≤ f.descriptors
  /-- Every needed fixed recipe entry is below the generated descriptors. -/
  recipesBefore : ∀ i < f.count, ∀ j < f.width, f.recipeAddr m i j < f.descriptors
  /-- The two distinct output arrays are in increasing order. -/
  outputs : f.descriptors+2*f.count ≤ f.refs
  /-- The final output sentinel fits. -/
  room : f.refs+f.count*f.width < 2^w
  /-- Packet-relative physical bit addresses fit, including those from delivered triples. -/
  digit : ∀ k < f.count*f.width, f.refValue m k < 2^w
  /-- Every selected slice number fits, including when the cube table has no lookup digits. -/
  slice : ∀ i < f.count, m (f.triples+3*i+1)*f.vertices+m (f.triples+3*i+2) < 2^w

/-- Loop registers shared by the two consecutive table writers. -/
structure State (f : Frame) (i : ℕ) (z : NatState) : Prop where
  zeroEq : z.reg 0 = 0
  oneEq : z.reg 1 = 1
  twoEq : z.reg 2 = 2
  threeEq : z.reg 3 = 3
  count : z.reg 4 = f.count
  triples : z.reg 5 = f.triples
  recipes : z.reg 6 = f.recipes
  refs : z.reg 7 = f.refs
  descriptors : z.reg 8 = f.descriptors
  zeroAddr : z.reg 9 = f.zeroAddr
  oneAddr : z.reg 10 = f.oneAddr
  width : z.reg 11 = f.width
  vertices : z.reg 12 = f.vertices
  numDesc : z.reg 13 = 2*f.count
  numRefs : z.reg 14 = f.count*f.width
  cursor : z.reg 15 = i

/-- Equality of the protected frame registers suffices to retain the whole loop state. -/
theorem State.preserve {f : Frame} {i j : ℕ} {z z' : NatState} (hs : State f i z)
    (h : ∀ r : Reg, r.val < 15 → z'.reg r = z.reg r) (hj : z'.reg 15 = j) : State f j z' := by
  constructor
  all_goals first | exact hj | rw [h _ (by decide)]; first
    | exact hs.zeroEq | exact hs.oneEq | exact hs.twoEq | exact hs.threeEq | exact hs.count
    | exact hs.triples | exact hs.recipes | exact hs.refs | exact hs.descriptors
    | exact hs.zeroAddr | exact hs.oneAddr | exact hs.width | exact hs.vertices
    | exact hs.numDesc | exact hs.numRefs

/-- One descriptor step reaches the exact new prefix. -/
theorem descStep_runs {w : ℕ} (f : Frame) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (orig : ℕ → ℕ) (i : ℕ) (hi : i<2*f.count)
    (fit : f.Fits orig w (pub 0).val) (state : State f i (.ofWords s m))
    (mem : readings m = written f.descriptors f.descValue orig i) :
    BoundedRun pub mac descStep s m descStep.slots (fun z => State f (i+1) z ∧
      z.mem = written f.descriptors f.descValue orig (i+1)) := by
  let z := NatState.ofWords s m
  change State f i z at state
  have initial := state
  obtain ⟨_,h1,h2,_,_,_,_,h7,h8,_,_,h11,_,_,_,h15⟩ := state
  have divBound : i/2+i%2 ≤ f.count := by omega
  have hd := Nat.mul_le_mul_right f.width divBound
  have hw := fit.room
  have hout := fit.outputs
  have safe : descStep.fixedSafe w (readings pub) z := by
    simp [descStep,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,addressOp,h1,h2,h7,h8,h11,h15]; omega
  apply (descStep.runFixed pub mac s m safe).mono le_rfl
  intro z' eq
  rw [eq]
  change State f (i+1) (descStep.fixedEval (readings pub) z) ∧
    (descStep.fixedEval (readings pub) z).mem = _
  constructor
  · apply State.preserve (i := i) (z := z) (by assumption)
    · exact Code.fixedEval_protected _ _ _ (show descStep.protects 15 = true by decide)
    · simp [descStep,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,h15,h1]
  · change z.mem = written f.descriptors f.descValue orig i at mem
    simp [descStep,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,h2,h7,h8,h11,h15]
    rw [mem]
    exact written_step _ _ _ _

end DiagonalTallyPacketEmit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyPacketEmitRef
section
/-! # Native computation of each packet-relative address -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacketEmit

open VPVNP.BurstRAM RoutingISA

variable {w : ℕ}

private theorem read_preserves_state (c : Code) (pub : Arg → Word w) (m : Memory w)
    (s t : Bank w) (f : Frame) (i : ℕ) (state : State f i (.ofWords s m))
    (hc : c.protects 16 = true) (he : readings t = c.evalNat (readings pub) (readings m) (readings s)) :
    State f i (.ofWords t m) := by
  have hr (r : Reg) (h : r.val<16) : readings t r = readings s r := by
    rw [he,c.evalNat_protected _ _ _ hc r h]
  apply state.preserve (fun r h => hr r (by omega))
  exact (hr 15 (by decide)).trans state.cursor

private theorem select_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (orig : ℕ → ℕ) (i : ℕ) (hi : i<f.count*f.width)
    (fit : f.Fits orig w (pub 0).val) (state : State f i (.ofWords s m))
    (unchanged : ∀ a < f.descriptors, readings m a = orig a) :
    ∃ es t, Runs pub mac selectRef s m es t m ∧ traceCost es ≤ selectRef.slots ∧
      State f i (.ofWords t m) ∧ readings t 18 = orig (f.triples+3*(i/f.width)) ∧
      readings t 21 = orig (f.recipeAddr orig (i/f.width) (i%f.width)) := by
  have initial := state
  obtain ⟨_,h1,_,h3,_,h5,h6,_,_,_,_,h11,h12,_,_,h15⟩ := state
  change readings s 1 = _ at h1
  change readings s 3 = _ at h3
  change readings s 5 = _ at h5
  change readings s 6 = _ at h6
  change readings s 11 = _ at h11
  change readings s 12 = _ at h12
  change readings s 15 = _ at h15
  have hw : 0<f.width := by by_contra! h; rw [show f.width=0 by omega,Nat.mul_zero] at hi; omega
  have hrow : i/f.width<f.count := (Nat.div_lt_iff_lt_mul hw).mpr hi
  have hdigit := Nat.mod_lt i hw
  have htr := fit.triplesBefore
  have hdir := fit.outputs
  have hroom := fit.room
  have hBase := unchanged (f.triples+3*(i/f.width)) (by omega)
  have hSel := unchanged (f.triples+3*(i/f.width)+1) (by omega)
  have hVert := unchanged (f.triples+3*(i/f.width)+2) (by omega)
  have hRecipe := fit.recipesBefore (i/f.width) hrow (i%f.width) hdigit
  have hCode := unchanged _ hRecipe
  have hSlice := fit.slice (i/f.width) hrow
  unfold Frame.recipeAddr at hRecipe hCode
  have safe : selectRef.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [selectRef,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOp,addressOpFits,
      h1,h3,h5,h6,h11,h12,h15,hSel,hVert,hw]
    omega
  obtain ⟨es,t,r,hc,ht⟩ := Code.runReadOnly selectRef pub mac m s safe
  refine ⟨es,t,r,hc,read_preserves_state selectRef pub m s t f i initial (by decide) ht,?_⟩
  rw [ht]
  simp [selectRef,Code.block,Code.evalNat,Function.update,addressOp,h1,h3,h5,h6,h11,h12,h15,
    hBase,hSel,hVert,hCode,Frame.recipeAddr]

private theorem resolve_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (i base code : ℕ) (state : State f i (.ofWords s m))
    (h18 : readings s 18 = base) (h21 : readings s 21 = code)
    (hfit : f.resolve base code < 2^w) :
    ∃ es t, Runs pub mac resolveRef s m es t m ∧ traceCost es ≤ resolveRef.slots ∧
      State f i (.ofWords t m) ∧ readings t 22 = f.resolve base code := by
  have h0 : readings s 0 = 0 := state.zeroEq
  have h1 : readings s 1 = 1 := state.oneEq
  have h2 : readings s 2 = 2 := state.twoEq
  have h9 : readings s 9 = f.zeroAddr := state.zeroAddr
  have h10 : readings s 10 = f.oneAddr := state.oneAddr
  have spec : resolveRef.safeReadOnly w (readings pub) (readings m) (readings s) ∧
      resolveRef.evalNat (readings pub) (readings m) (readings s) 22 = f.resolve base code := by
    by_cases hz : code=0 <;> by_cases ho : code=1 <;>
      simp_all [resolveRef,Code.safeReadOnly,Code.evalNat,Frame.resolve,Function.update,addressOpFits,addressOp]
    omega
  obtain ⟨es,t,r,hc,ht⟩ := Code.runReadOnly resolveRef pub mac m s spec.1
  exact ⟨es,t,r,hc,read_preserves_state resolveRef pub m s t f i state (by decide) ht,
    (congrFun ht 22).trans spec.2⟩

/-- Fetch and relocate the current digit's reference, and write that word into the
generated vector. The earlier prefix and each protected register survive. -/
theorem refStep_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : Frame) (orig previous : ℕ → ℕ) (i : ℕ) (hi : i<f.count*f.width)
    (fit : f.Fits orig w (pub 0).val) (state : State f i (.ofWords s m))
    (unchanged : ∀ a < f.descriptors, readings m a = orig a)
    (mem : readings m = written f.refs (f.refValue orig) previous i) :
    BoundedRun pub mac refStep s m refStep.slots (fun z => State f (i+1) z ∧
      z.mem = written f.refs (f.refValue orig) previous (i+1)) := by
  obtain ⟨a,t,ra,ha,ht,t18,t21⟩ := select_runs pub mac s m f orig i hi fit state unchanged
  obtain ⟨b,u,rb,hb,hu,u22⟩ := resolve_runs pub mac t m f i _ _ ht t18 t21 (fit.digit i hi)
  change readings u 22 = f.refValue orig i at u22
  let z := NatState.ofWords u m
  change State f i z at hu
  have h1 := hu.oneEq
  have h7 := hu.refs
  have h15 := hu.cursor
  change z.reg 22 = _ at u22
  have room := fit.room
  have safe : storeRef.fixedSafe w (readings pub) z := by
    simp [storeRef,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,Function.update,
      addressOp,addressOpFits,h7,h15,h1]; omega
  obtain ⟨c,y,my,rc,hc,eq⟩ := storeRef.runFixed pub mac u m safe
  refine ⟨_,y,my,ra.seq (rb.seq rc),?_,?_⟩
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+traceCost c) ≤ selectRef.slots+(resolveRef.slots+storeRef.slots)
    omega
  · rw [eq]
    change State f (i+1) (storeRef.fixedEval (readings pub) z) ∧
      (storeRef.fixedEval (readings pub) z).mem = _
    constructor
    · apply hu.preserve (Code.fixedEval_protected _ _ _ (show storeRef.protects 15 = true by decide))
      simp [storeRef,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,h15,h1]
    · change z.mem = written f.refs (f.refValue orig) previous i at mem
      simp [storeRef,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,h7,h15,u22]
      rw [mem,written_step]

end DiagonalTallyPacketEmit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyOperandArray
section
/-! # Native array stores for the count and use operand directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.BurstRAM RoutingISA DiagonalTallyPacketEmit

/-- Store the computed value at the next physical array index and advance. -/
def save : Code := .block [.binary .add 54 42 40,.store 54 50,.binary .add 40 40 43]

/-- Each expression reads the physical row index in register 40 and returns register 50. -/
def array (expr : Code) : Code := .whileLt 40 41 (.seq expr save)

structure State (orig : Reg → ℕ) (mem : ℕ → ℕ) (output : ℕ → ℕ)
    (dst len i : ℕ) (z : NatState) : Prop where
  low : ∀ j : Reg, j.val<40 → z.reg j=orig j
  cursor : z.reg 40=i
  bound : z.reg 41=len
  dest : z.reg 42=dst
  unit : z.reg 43=1
  image : z.mem=written dst output mem i

/-- Every initialized array entry is written by an actual native store. The original
state is otherwise unrestricted, including old contents of the destination interval. -/
theorem array_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (expr : Code) (output : ℕ → ℕ) (dst len : ℕ)
    (hp : expr.protects 44=true) (h0 : (s 40).val=0) (hn : (s 41).val=len)
    (hd : (s 42).val=dst) (hu : (s 43).val=1) (hroom : dst+len<2^w)
    (value : ∀ (i : ℕ), i<len → ∀ z : NatState,
      (∀ j : Reg, j.val<40 → z.reg j=(s j).val) → z.reg 40=i → z.reg 43=1 →
      expr.safeReadOnly w (readings pub) z.mem z.reg ∧
        expr.evalNat (readings pub) z.mem z.reg 50=output i) :
    ∃ es t mt, Runs pub mac (array expr) s m es t mt ∧
      traceCost es ≤ len*(expr.slots+save.slots+1)+1 ∧
      readings mt=written dst output (readings m) len ∧
      (∀ j : Reg, j.val<40 → t j=s j) := by
  let P := State (readings s) (readings m) output dst len
  have step (i : ℕ) (hi : i<len) (u : Bank w) (mu : Memory w) (hs : P i (.ofWords u mu)) :
      BoundedRun pub mac (.seq expr save) u mu (expr.slots+save.slots) (P (i+1)) := by
    let z := NatState.ofWords u mu
    change P i z at hs
    obtain ⟨lo,ci,bn,de,un,mi⟩ := hs
    obtain ⟨safe,val⟩ := value i hi z lo ci un
    obtain ⟨a,u₁,r₁,c₁,e₁⟩ := expr.runReadOnly pub mac mu u safe
    let z₁ := NatState.ofWords u₁ mu
    have stable (j : Reg) (hj : j.val<44) : z₁.reg j=z.reg j :=
      (congrFun e₁ j).trans (expr.evalNat_protected _ _ _ hp _ hj)
    have ci₁ := (stable 40 (by decide)).trans ci
    have bn₁ := (stable 41 (by decide)).trans bn
    have de₁ := (stable 42 (by decide)).trans de
    have un₁ := (stable 43 (by decide)).trans un
    have val₁ : z₁.reg 50=output i := (congrFun e₁ 50).trans val
    have safe₁ : save.fixedSafe w (readings pub) z₁ := by
      simp [save,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
        Function.update,addressOpFits,ci₁,de₁,un₁]; omega
    obtain ⟨b,y,my,r₂,c₂,e₂⟩ := save.runFixed pub mac u₁ mu safe₁
    refine ⟨_,y,my,r₁.seq r₂,?_,?_⟩
    · rw [show traceCost (a++b)=traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]; omega
    · rw [e₂]
      change P (i+1) (save.fixedEval (readings pub) z₁)
      constructor
      case low =>
        intro j hj
        have h40 : j≠40 := by rintro rfl; exact (by decide : ¬ (40 : Reg).val<40) hj
        have h54 : j≠54 := by rintro rfl; exact (by decide : ¬ (54 : Reg).val<40) hj
        simpa [save,Code.block,Code.fixedEval,Code.evalNat,Function.update,h40,h54] using
          (stable j (by omega)).trans (lo j hj)
      case image =>
        have mem₁ : z₁.mem=written dst output (readings m) i := mi
        simp [save,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,ci₁,de₁,val₁,
          mem₁,written_step]
      all_goals simp [save,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,ci₁,bn₁,de₁,un₁]
  have init : P 0 (.ofWords s m) := ⟨fun _ _ => rfl,h0,hn,hd,hu,by funext j; simp [written,NatState.ofWords]⟩
  obtain ⟨es,t,mt,r,hcost,endState⟩ := run_counted_loop pub mac 40 41 (.seq expr save)
    len (expr.slots+save.slots) P (fun _ _ h => ⟨h.cursor,h.bound⟩) step 0 (by omega) s m init
  exact ⟨es,t,mt,r,by simpa using hcost,endState.image,fun j hj => Fin.ext (endState.low j hj)⟩

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyOperandExpressions
section
/-! # Native descriptor and bit-reference expressions for compact cell reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.BurstRAM RoutingISA

/-- A fixed gadget-count field or all copies of the marked unary rows in one bottom bundle. -/
inductive Kind | count | unary deriving DecidableEq

/-- Registers kept live while a count block or one decoded bundle is being emitted. -/
structure Frame where
  /-- Number of parameter coordinates. -/
  parameters : ℕ
  /-- Number of fixed gadget coordinates. -/
  gadgets : ℕ
  /-- Number of bits per gadget count. -/
  width : ℕ
  /-- Address of a zero word in ordinary memory. -/
  zeroAddr : ℕ
  /-- Start of the packed sidecar including its count. -/
  side : ℕ
  /-- Number of marked positions in that original site. -/
  marked : ℕ
  /-- Number of copies in the current bundle. -/
  copies : ℕ
  /-- Absolute first report-bit address for this stage. -/
  external : ℕ
  /-- First output descriptor word. -/
  descriptors : ℕ
  /-- First output reference word. -/
  refs : ℕ
  /-- Previously emitted operand count. -/
  prior : ℕ

/-- Values of the stable caller registers. -/
structure Frame.Loaded (f : Frame) (r : Reg → ℕ) : Prop where
  /-- Parameter-coordinate offset. -/
  parameters : r 9=f.parameters
  /-- Fixed gadget count. -/
  gadgets : r 10=f.gadgets
  /-- Bit width of each gadget count. -/
  width : r 11=f.width
  /-- Physical zero-word address. -/
  zeroAddr : r 12=f.zeroAddr
  /-- Decoded metadata base. -/
  side : r 20=f.side
  /-- Current bundle multiplicity. -/
  copies : r 21=f.copies
  /-- Current absolute report cursor. -/
  external : r 22=f.external
  /-- Current five-word descriptor cursor. -/
  descriptors : r 30=f.descriptors
  /-- Current reference cursor. -/
  refs : r 31=f.refs
  /-- Number of previously appended operands. -/
  prior : r 32=f.prior

/-- Each selected unary copy has one reference; each count has a full bit field. -/
def Frame.nrefs (f : Frame) : Kind → ℕ
  | .count => f.gadgets*f.width
  | .unary => f.marked*f.copies

/-- Number of five-word descriptors actually appended. -/
def Frame.nrows (f : Frame) : Kind → ℕ
  | .count => f.gadgets
  | .unary => f.marked*f.copies

/-- Sufficient physical word headroom for this block's dynamic cursors and indirect addresses. -/
structure Frame.Fits (f : Frame) (k : Kind) (w : ℕ) : Prop where
  /-- The small immediate five fits. -/
  small : 5<2^w
  /-- Last decoded triple and its end sentinel fit. -/
  sideEnd : f.side+1+3*f.marked<2^w
  /-- The entire external report interval fits. -/
  externalEnd : f.external+f.nrefs k<2^w
  /-- The reference array fits. -/
  refsEnd : f.refs+f.nrefs k<2^w
  /-- The descriptor array fits. -/
  descEnd : f.descriptors+5*f.nrows k<2^w
  /-- All gadget coordinates fit. -/
  coordinateEnd : f.parameters+f.gadgets<2^w
  /-- The final operand count fits. -/
  countEnd : f.prior+f.nrows k<2^w

/-- Word at the given index of the bit-reference vector. Count bits are physically
little-endian and are enumerated most-significant first by the gather operation. -/
def Frame.refValue (f : Frame) (k : Kind) (i : ℕ) : ℕ :=
  match k with
  | .unary => f.external+i
  | .count => f.external+(i-i%f.width+(f.width-1-i%f.width))

/-- The five ordinary descriptor fields at the given flattened index. -/
def Frame.field (f : Frame) (k : Kind) (i : ℕ) : ℕ :=
  let g := i/5
  let j := i%5
  match k with
  | .unary =>
    let p := f.side+3*(g/f.copies)+1
    if j=0 then 0 else if j=1 then p else if j=2 then f.refs+g
    else if j=3 then f.refs+g+1 else p+1
  | .count =>
    let a := f.refs+g*f.width
    if j=0 then f.parameters+g else if j=1 then f.zeroAddr else if j=2 then a
    else if j=3 then a+f.width else f.zeroAddr

/-- Compile one bit-reference expression, using the actual physical index and live cursors. -/
def refExpr : Kind → Code
  | .unary => .binary .add 50 22 40
  | .count => .block [.binary .mod 44 40 11,.binary .sub 45 40 44,.binary .sub 46 11 43,
      .binary .sub 46 46 44,.binary .add 45 45 46,.binary .add 50 22 45]

/-- Decode the flattened field index once, then read the relevant static or dynamic operands. -/
def fieldExpr (k : Kind) : Code :=
  let index := Code.block [.constant 46 5,.binary .div 44 40 46,.binary .mod 45 40 46,
    .constant 47 0,.constant 48 2,.constant 49 3]
  let assign (a b c d e : Code) := Code.ifEq 45 47 a
    (.ifEq 45 43 b (.ifEq 45 48 c (.ifEq 45 49 d e)))
  .seq index (match k with
  | .unary => .block [.binary .div 51 44 21,.binary .mul 51 49 51,.binary .add 51 20 51,
      .binary .add 51 51 43,.binary .add 52 31 44,
      assign (.copy 50 47) (.copy 50 51) (.copy 50 52) (.binary .add 50 52 43) (.binary .add 50 51 43)]
  | .count => .block [.binary .mul 51 44 11,.binary .add 52 31 51,
      assign (.binary .add 50 9 44) (.copy 50 12) (.copy 50 52) (.binary .add 50 52 11) (.copy 50 12)])

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyPacketEmitRun
section
/-! # Returning native execution for all owned packet argument references -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacketEmit

open VPVNP.BurstRAM RoutingISA

variable {w : ℕ}

/-- Memory after the complete descriptor and reference arrays have been written. -/
def Frame.image (f : Frame) (orig : ℕ → ℕ) : ℕ → ℕ :=
  written f.refs (f.refValue orig) (written f.descriptors f.descValue orig (2*f.count)) (f.count*f.width)

/-- Physical addresses preceding both output arrays retain their original values. -/
theorem Frame.image_before (f : Frame) (m : ℕ → ℕ) (hd : f.descriptors ≤ f.refs) (a : ℕ)
    (h : a < f.descriptors) : f.image m a = m a := by
  rw [Frame.image,written_before _ _ _ (h.trans_le hd),written_before _ _ _ h]

/-- An entire generated digit-address vector is in the bank starting at slot 80. -/
theorem Frame.image_ref (f : Frame) (m : ℕ → ℕ) (i : ℕ) (hi : i < f.count*f.width) :
    f.image m (f.refs+i) = f.refValue m i := written_at _ _ _ hi

/-- The end pointers and start pointers for all vertices are in the descriptor bank. -/
theorem Frame.image_descriptor (f : Frame) (m : ℕ → ℕ) (h : f.descriptors+2*f.count ≤ f.refs)
    (i : ℕ) (hi : i<2*f.count) : f.image m (f.descriptors+i) = f.descValue i := by
  rw [Frame.image,written_before _ _ _ (by omega),written_at _ _ _ hi]

set_option maxRecDepth 4000 in
private theorem setup_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : Frame) (hr : f.resident (readings pub) (readings m))
    (fit : f.Fits (readings m) w (pub 0).val) :
    ∃ es t, Runs pub mac setup s m es t m ∧ traceCost es ≤ setup.slots ∧ State f 0 (.ofWords t m) := by
  obtain ⟨count,triples,recipes,refs,desc,zeroAddr,oneAddr,width,vertices⟩ := hr
  have dir : readings pub 0+84 < 2^w := by
    change (pub 0).val+84 < _
    have := fit.frameBefore; have := fit.outputs; have := fit.room; omega
  have space := fit.room
  have hd := fit.outputs
  have hw : w ≠ 0 := by rintro rfl; simp at dir
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [setup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,addressOp,count,width,hw]; omega
  obtain ⟨es,t,r,hc,ht⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨es,t,r,hc,?_⟩
  constructor
  all_goals
    change readings t _ = _
    rw [ht]
    simp (config := {decide := true}) [setup,readFrame,Code.block,Code.evalNat,Function.update,addressOp,
      count,triples,recipes,refs,desc,zeroAddr,oneAddr,width,vertices,two_mul]

/-- The actual finite native table resolves every owned triple and static recipe.
No dynamic bit-address vector is assumed on entry. -/
theorem emitReferences_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : Frame) (hr : f.resident (readings pub) (readings m))
    (fit : f.Fits (readings m) w (pub 0).val) :
    ∃ es t m', Runs pub mac emitReferences s m es t m' ∧
      traceCost es ≤ setup.slots+(2*f.count)*(descStep.slots+1)+1+1+
        (f.count*f.width)*(refStep.slots+1)+1 ∧
      readings m' = f.image (readings m) ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) := by
  let orig := readings m
  obtain ⟨a,t,ra,ha,ht⟩ := setup_runs pub mac s m f hr fit
  let I (i : ℕ) (z : NatState) := State f i z ∧ z.mem = written f.descriptors f.descValue orig i
  have hI : I 0 (.ofWords t m) := ⟨ht,by funext k; simp [written,orig,NatState.ofWords]⟩
  obtain ⟨b,u,mu,rb,hb,hu⟩ := run_counted_loop pub mac 15 13 descStep (2*f.count) descStep.slots I
    (fun _ _ h => ⟨h.1.cursor,h.1.numDesc⟩)
    (fun i hi su mu h => descStep_runs f pub mac su mu orig i hi fit h.1 h.2) 0 (by omega) t m hI
  let previous := written f.descriptors f.descValue orig (2*f.count)
  have mPrev : readings mu = previous := hu.2
  have hc : (Code.copy 15 0).safeReadOnly w (readings pub) (readings mu) (readings u) := trivial
  obtain ⟨c,y,rc,hc',cy⟩ := (Code.copy 15 0).runReadOnly pub mac mu u hc
  have hReset : State f 0 (.ofWords y mu) := by
    apply hu.1.preserve
    · intro j hj
      change readings y j = readings u j
      rw [cy]
      exact (Code.copy 15 0).evalNat_protected _ _ _ (by decide) j hj
    · change readings y 15 = 0
      rw [cy]; simp only [Code.evalNat,Function.update_self]; exact hu.1.zeroEq
  let J (i : ℕ) (z : NatState) := State f i z ∧ z.mem = written f.refs (f.refValue orig) previous i
  have hJ : J 0 (.ofWords y mu) := ⟨hReset,by funext k; simp [written,NatState.ofWords,mPrev]⟩
  have step (i : ℕ) (hi : i<f.count*f.width) (sy : Bank w) (my : Memory w)
      (h : J i (.ofWords sy my)) :
      BoundedRun pub mac refStep sy my refStep.slots (J (i+1)) := by
    apply refStep_runs pub mac sy my f orig previous i hi fit h.1 _ h.2
    intro k hk
    change (NatState.ofWords sy my).mem k = orig k
    rw [h.2,written_before _ _ _ (by have := fit.outputs; omega)]
    exact written_before _ _ _ hk
  obtain ⟨d,z,mz,rd,hd,hz⟩ := run_counted_loop pub mac 15 14 refStep (f.count*f.width) refStep.slots J
    (fun _ _ h => ⟨h.1.cursor,h.1.numRefs⟩) step 0 (by omega) y mu hJ
  have run : Runs pub mac emitReferences s m (a++(b++(c++d))) z mz := ra.seq (rb.seq (rc.seq rd))
  refine ⟨_,z,mz,run,?_,hz.2,DiagonalTallyRAM.ordinary_run (by decide) run⟩
  unfold traceCost
  simp only [VPVNP.RAMBuckets.cost_append]
  change traceCost a+(traceCost b+(traceCost c+traceCost d)) ≤ _
  simp only [Nat.sub_zero] at hb hd
  change traceCost c ≤ 1 at hc'
  omega

end DiagonalTallyPacketEmit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyPacketEvidence
section
/-! # Interpreting the emitted references at an owned cube vertex -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacketEmit

open VPVNP.BurstRAM RoutingISA _root_.OAI.Computability.BorderVNP.Cube Cube.Tally VPVNP.MotifBase DiagonalTallyGather
open DiagonalTallyMaterialize (digitRefsAt)

variable {n b h K s D w : ℕ}

/-- The selected packet term and the physical assignment at one owned vertex.
Only attached ends and incident edges are required by the native execution. -/
structure Visit (n b h K s : ℕ) where
  /-- Runtime address of this packet’s bit bank. -/
  base : ℕ
  /-- Selected cube summand supplied to all incident groups. -/
  selector : Selector n K h
  /-- Cube vertex owned by the current processor group. -/
  vertex : Vertex (n+1)
  /-- Demand-end words of the assigned packet. -/
  ends : Ends n → Fin (h*b) → Bool
  /-- One shared assignment for each directed supply edge. -/
  supply : (e : Edge (n+1)) → Fin (payload (onEdge s) selector.2 e) → Bool

/-- The row of the genuine cube table for this visit. -/
def Visit.entry (v : Visit n b h K s) (D : ℕ) : TableEntry n b h K s :=
  packetEntry D b s v.selector v.vertex v.ends v.supply

/-- The reference vector with its physical addresses and the bits reached in the source bank. -/
noncomputable def Visit.request (v : Visit n b h K s) (f : Frame) (m : ℕ → ℕ) (i : ℕ) :
    DiagonalTallyPacket.Request :=
  ⟨f.refs+i*f.width,(recipe v.selector v.vertex b s).map fun r =>
    let a := r.address v.base f.zeroAddr f.oneAddr
    (a,decide (m a = 1))⟩

/-- The three runtime words written by the physical packet ownership scan. -/
def Visit.tripleAt (v : Visit n b h K s) (m : ℕ → ℕ) (p : ℕ) : Prop :=
  m p=v.base ∧ m (p+1)=(selectorOrder n K h v.selector).val ∧
    m (p+2)=(vertexOrder (n+1) v.vertex).val

/-- A single fixed relative recipe table shared by all packet instances and input lengths. -/
def Frame.recipeAt (f : Frame) (m : ℕ → ℕ) (n b h K s : ℕ) : Prop :=
  f.width = argumentWidth n b h K s ∧ f.vertices = Fintype.card (Vertex (n+1)) ∧
    ∀ (u : Selector n K h) (v : Vertex (n+1)) (j : ℕ) (hj : j<(recipe u v b s).length),
      m (f.recipes+((selectorOrder n K h u).val*f.vertices+(vertexOrder _ v).val)*f.width+j) =
        ((recipe u v b s)[j]).code

private theorem resolve_code (f : Frame) (base : ℕ) (r : Reference) :
    f.resolve base r.code = r.address base f.zeroAddr f.oneAddr := by
  cases r with
  | literal b => cases b <;> rfl
  | packet k =>
    simp [Frame.resolve,Reference.code,Reference.address,show k+2≠1 by omega]

/-- The generated pointer is the relocation of the fixed recipe for this selector and vertex. -/
theorem Visit.generatedRef (v : Visit n b h K s) (f : Frame) (m : ℕ → ℕ) (i : ℕ)
    (hFrame : f.recipeAt m n b h K s) (ht : v.tripleAt m (f.triples+3*i)) {j : ℕ} (hj : j<f.width) :
    f.refValue m (i*f.width+j) = ((recipe v.selector v.vertex b s)[j]'(by rw [recipe_length,← hFrame.1]; exact hj)).address
      v.base f.zeroAddr f.oneAddr := by
  have hw : 0<f.width := Nat.zero_lt_of_lt hj
  have hd : (i*f.width+j)/f.width = i := by
    simp [Nat.mul_comm i f.width,Nat.mul_add_div hw,Nat.div_eq_of_lt hj]
  have hm : (i*f.width+j)%f.width = j := by simp [Nat.add_mod,Nat.mod_eq_of_lt hj]
  obtain ⟨hb,hs,hv⟩ := ht
  simp only [Frame.refValue,Frame.recipeAddr,hd,hm,hb,hs,hv]
  rw [hFrame.2.2 _ _ _ (by rw [recipe_length,← hFrame.1]; exact hj),resolve_code]

private theorem data_as_bits (xs : List ℕ) (ys : List Bool) (he : xs=ys.map Bool.toNat) :
    xs.map (fun a => decide (a=1)) = ys ∧ ∀ a ∈ xs, a=(decide (a=1)).toNat := by
  subst xs
  constructor
  · simp only [List.map_map]
    convert List.map_id ys
    funext b
    cases b <;> rfl
  · intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    cases b <;> rfl

/-- Every generated request has exactly the physical selected-ID lookup index. -/
theorem Visit.request_index (v : Visit n b h K s) (f : Frame) (m : Memory w) (i : ℕ)
    (hb : VertexAt m v.base v.selector v.vertex v.ends v.supply)
    (hzero : (m f.zeroAddr).val=0) (hone : (m f.oneAddr).val=1) (D : ℕ) :
    (v.request f (readings m) i).index = lookupIndex (selectorOrder n K h) (vertexOrder _) (v.entry D) := by
  have he := recipe_reads_at (D := D) m v.base f.zeroAddr f.oneAddr v.selector v.vertex v.ends v.supply hb hzero hone
  have h := (data_as_bits _ _ he).1
  simp only [List.map_map,Function.comp_def] at h
  rw [DiagonalTallyPacket.Request.index,Visit.request]
  simp only [List.map_map,Function.comp_def,readings]
  exact (congrArg (readDigits 0) h).trans (lookupDigits_index _ _ _)

theorem refsAt_of_index (m : Memory w) (p : ℕ) (xs : List (ℕ × Bool))
    (h : ∀ j, (hj : j<xs.length) → (m (p+j)).val=xs[j].1 ∧ (m xs[j].1).val=xs[j].2.toNat) :
    digitRefsAt m p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    have head := h 0 (by simp)
    refine ⟨by simpa using head.1,by simpa using head.2,ih (p+1) ?_⟩
    intro j hj
    have hx := h j.succ (by simpa using hj)
    rw [List.getElem_cons_succ] at hx
    simpa only [Nat.add_assoc,Nat.add_comm 1 j] using hx

/-- The concrete descriptor and digit vector written by the finite emitter satisfy the
full input predicate of the native lookup loop, with actual local vertex bits. -/
theorem Visit.resident_after_emit (v : Visit n b h K s) (f : Frame) (m m' : Memory w) (i : ℕ)
    (hi : i<f.count) (hFrame : f.recipeAt (readings m) n b h K s)
    (ht : v.tripleAt (readings m) (f.triples+3*i))
    (hb : VertexAt m v.base v.selector v.vertex v.ends v.supply)
    (hz : (m f.zeroAddr).val=0) (ho : (m f.oneAddr).val=1)
    (hbelow : ∀ r ∈ recipe v.selector v.vertex b s, r.address v.base f.zeroAddr f.oneAddr<f.descriptors)
    (hSep : f.descriptors+2*f.count ≤ f.refs) (he : readings m'=f.image (readings m)) :
    (v.request f (readings m) i).resident m' (f.descriptors+2*i) := by
  have len : (v.request f (readings m) i).digits.length = f.width := by
    simp [Visit.request,recipe_length,← hFrame.1]
  have hstart : readings m' (f.descriptors+2*i) = f.refs+i*f.width := by
    rw [he,f.image_descriptor _ hSep (2*i) (by omega)]
    simp [Frame.descValue]
  have hstop : readings m' (f.descriptors+2*i+1) = f.refs+i*f.width+f.width := by
    rw [he, Nat.add_assoc,f.image_descriptor _ hSep (2*i+1) (by omega)]
    simp [Frame.descValue,Nat.mul_add_div (by decide : 0<2),Nat.add_mul,Nat.add_assoc]
  refine ⟨hstart,?_,refsAt_of_index m' _ _ ?_⟩
  · rw [len]; exact hstop
  intro j hj
  rw [len] at hj
  have hlen : j<(recipe v.selector v.vertex b s).length := by rw [recipe_length,← hFrame.1]; exact hj
  let r := (recipe v.selector v.vertex b s)[j]
  have rmem : r ∈ recipe v.selector v.vertex b s := List.getElem_mem hlen
  let addr := r.address v.base f.zeroAddr f.oneAddr
  have hidx : i*f.width+j < f.count*f.width := by
    have h := Nat.mul_le_mul_right f.width hi
    rw [Nat.succ_mul] at h; omega
  have first : readings m' (f.refs+i*f.width+j) = addr := by
    rw [he,Nat.add_assoc,f.image_ref _ _ hidx,v.generatedRef f _ i hFrame ht hj]
  have current : readings m' addr = readings m addr := by
    rw [he,f.image_before _ (by omega) _ (hbelow r rmem)]
  have eq := recipe_reads_at (D := 0) m v.base f.zeroAddr f.oneAddr v.selector v.vertex v.ends v.supply hb hz ho
  have hv := (data_as_bits _ _ eq).2 (readings m addr) (List.mem_map.mpr ⟨r,rmem,rfl⟩)
  simp only [Visit.request,List.getElem_map]
  exact ⟨first,current.trans hv⟩

end DiagonalTallyPacketEmit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyPacketResult
section
/-! # Producing the actual cube gadget IDs from the physical packet assignments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacketEmit

open VPVNP.BurstRAM RoutingISA _root_.OAI.Computability.BorderVNP.Cube Cube.Tally DiagonalTallyPacket

variable {w n b h K s D : ℕ}

/-- The two linked finite programs first generate local physical references and then
read each vertex's selected gadget ID. -/
def producePacketIDs : Code := .seq emitReferences packetLookup

private theorem supplied_ofFn {N : ℕ} (m : Memory w) (table limit p : ℕ) (r : Fin N → Request)
    (hf : ∀ i, p+2*i.val+2 ≤ limit ∧ (r i).start+(r i).digits.length ≤ limit ∧
      (∀ d ∈ (r i).digits, d.1<limit) ∧ table+(r i).index<limit ∧ (r i).resident m (p+2*i.val)) :
    supplied m table limit p (List.ofFn r) := by
  induction N generalizing p with
  | zero => simp [supplied]
  | succ N ih =>
    rw [List.ofFn_succ]
    have h0 := hf 0
    simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero] at h0
    refine ⟨h0.1,h0.2.1,h0.2.2.1,h0.2.2.2.1,h0.2.2.2.2,ih (p+2) (fun i => r i.succ) ?_⟩
    intro i
    have hh := hf i.succ
    simpa only [Fin.val_succ,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

private theorem selectedWords_after (m : Memory w) (dst a : ℕ) (xs : List (Word w))
    (ha : dst+xs.length ≤ a) : selectedWords m dst xs a=m a := by
  induction xs generalizing m dst with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at ha
    rw [selectedWords,ih _ _ (by omega),Function.update_of_ne (by omega)]

private theorem written_after (base : ℕ) (val orig : ℕ → ℕ) (len a : ℕ) (h : base+len ≤ a) :
    written base val orig len a=orig a := by
  rw [written,ite_eq_right (by omega)]

/-- End-to-end register-level execution with the full writable address interval bounded on the current team's triples. Each output ID
is the lookup on the actual selector, vertex, attached ends and incident supply words.
The constant finite tables are common to all packets. -/
theorem producePacketIDs_runs_separated (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w)
    (m : Memory w) (f : Frame) (visits : Fin f.count → Visit n b h K s)
    (id : TableEntry n b h K s → ℕ) (table dst D : ℕ)
    (hr : f.resident (readings pub) (readings m)) (fit : f.Fits (readings m) w (pub 0).val)
    (hRecipe : f.recipeAt (readings m) n b h K s)
    (hTriples : ∀ i, (visits i).tripleAt (readings m) (f.triples+3*i.val))
    (hBanks : ∀ i, VertexAt m (visits i).base (visits i).selector (visits i).vertex (visits i).ends (visits i).supply)
    (hz : (m f.zeroAddr).val=0) (ho : (m f.oneAddr).val=1)
    (below : ∀ i, ∀ r ∈ recipe (visits i).selector (visits i).vertex b s,
      r.address (visits i).base f.zeroAddr f.oneAddr<f.descriptors)
    (h47 : (m ((pub 0).val+47)).val=table) (h71 : (m ((pub 0).val+71)).val=dst)
    (hTable : ∀ k < 2^argumentWidth n b h K s,
      (m (table+k)).val=idTable (selectorOrder n K h) (vertexOrder _) id k)
    (tableFit : table+2^argumentWidth n b h K s ≤ f.descriptors)
    (separate : f.refs+f.count*f.width ≤ dst) (room : dst+f.count < 2^w) :
    ∃ es t m', Runs pub mac producePacketIDs bank m es t m' ∧
      traceCost es ≤ DiagonalTallyPacketEmit.setup.slots + DiagonalTallyPacket.setup.slots + 4 +
        f.count*(2*(descStep.slots+1)+11) + (f.count*f.width)*(refStep.slots+1+8) ∧
      (∀ i : Fin f.count, (m' (dst+i.val)).val = id ((visits i).entry D)) ∧
      (∀ a, a<f.descriptors ∨ dst+f.count ≤ a → m' a = m a) ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) := by
  obtain ⟨a,t,mt,ra,ha,image,_⟩ := emitReferences_runs pub mac bank m f hr fit
  let rq (i : Fin f.count) := (visits i).request f (readings m) i.val
  let rs := List.ofFn rq
  have hlen : rs.length=f.count := List.length_ofFn
  have widths (i : Fin f.count) : (rq i).digits.length=f.width := by
    simp [rq,Visit.request,recipe_length,← hRecipe.1]
  have total : (rs.map fun r => r.digits.length).sum=f.count*f.width := by
    simp [rs,List.map_ofFn,Function.comp_def,widths,List.ofFn_const]
  have hd := fit.outputs
  have hFrame := fit.frameBefore
  have hpre (i : ℕ) (hi : i<f.descriptors) : mt i=m i := by
    apply Fin.ext
    change readings mt i = readings m i
    rw [image,f.image_before _ (by omega) _ hi]
  obtain ⟨hcount,_,_,_,hdesc,_,_,_,_⟩ := hr
  have frame : DiagonalTallyPacket.frameAt pub mt f.descriptors dst table rs.length := by
    rw [hlen]
    refine ⟨?_,?_,?_,?_⟩
    all_goals rwa [hpre _ (by omega)]
  have allRows := supplied_ofFn mt table dst f.descriptors rq (by
    intro i
    have hblock := Nat.mul_le_mul_right f.width i.isLt
    rw [Nat.succ_mul] at hblock
    have hidx := (visits i).request_index f m i.val (hBanks i) hz ho D
    have bound := lookupIndex_lt ((visits i).entry D)
    refine ⟨by have := i.isLt; omega,?_,?_,?_,?_⟩
    · rw [widths]; change f.refs+i.val*f.width+f.width ≤ dst; omega
    · intro d hm
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
      exact (below i r hr).trans_le (by omega)
    · change table+((visits i).request f (readings m) i.val).index < dst
      rw [hidx]; omega
    · exact (visits i).resident_after_emit f m mt i.val i.isLt hRecipe (hTriples i) (hBanks i)
        hz ho (below i) hd image)
  obtain ⟨btrace,z,rb,hb,_⟩ := packetLookup_runs pub mac t mt rs f.descriptors dst table dst frame allRows
    le_rfl (by omega) (by rw [hlen]; omega) (by rwa [hlen])
  have run := ra.seq rb
  refine ⟨_,_,_,run,?_,?_,?_,DiagonalTallyRAM.ordinary_run (show DiagonalTallyRAM.ordinary producePacketIDs = true by decide) run⟩
  · rw [show traceCost (a++btrace) = traceCost a+traceCost btrace from VPVNP.RAMBuckets.cost_append ..]
    rw [hlen,total] at hb
    nlinarith only [ha,hb]
  · intro i
    have hi : i.val < (rs.map fun r => mt (table+r.index)).length := by simp [hlen]
    rw [selectedWords_at _ _ _ _ hi,List.getElem_map]
    have he : rs[i.val] = rq i := List.getElem_ofFn ..
    rw [he]
    have hidx := (visits i).request_index f m i.val (hBanks i) hz ho D
    change (mt (table+((visits i).request f (readings m) i.val).index)).val=_
    rw [hidx,hpre _ (by have := lookupIndex_lt ((visits i).entry D); omega),
      hTable _ (lookupIndex_lt ((visits i).entry D)),← lookupDigits_index,idTable_lookup]
  · intro p hp
    rcases hp with before | after
    · rw [selectedWords_before _ _ _ _ (by omega),hpre p before]
    · rw [selectedWords_after _ _ _ _ (by simpa [hlen] using after)]
      apply Fin.ext
      change readings mt p=readings m p
      rw [image,Frame.image,written_after _ _ _ _ _ (by omega),written_after _ _ _ _ _ (by omega)]


/-- End-to-end register-level execution on the current team's triples. Each output ID
is the lookup on the actual selector, vertex, attached ends and incident supply words.
The constant finite tables are common to all packets. -/
theorem producePacketIDs_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w)
    (m : Memory w) (f : Frame) (visits : Fin f.count → Visit n b h K s)
    (id : TableEntry n b h K s → ℕ) (table dst D : ℕ)
    (hr : f.resident (readings pub) (readings m)) (fit : f.Fits (readings m) w (pub 0).val)
    (hRecipe : f.recipeAt (readings m) n b h K s)
    (hTriples : ∀ i, (visits i).tripleAt (readings m) (f.triples+3*i.val))
    (hBanks : ∀ i, VertexAt m (visits i).base (visits i).selector (visits i).vertex (visits i).ends (visits i).supply)
    (hz : (m f.zeroAddr).val=0) (ho : (m f.oneAddr).val=1)
    (below : ∀ i, ∀ r ∈ recipe (visits i).selector (visits i).vertex b s,
      r.address (visits i).base f.zeroAddr f.oneAddr<f.descriptors)
    (h47 : (m ((pub 0).val+47)).val=table) (h71 : (m ((pub 0).val+71)).val=dst)
    (hTable : ∀ k < 2^argumentWidth n b h K s,
      (m (table+k)).val=idTable (selectorOrder n K h) (vertexOrder _) id k)
    (tableFit : table+2^argumentWidth n b h K s ≤ f.descriptors)
    (separate : f.refs+f.count*f.width ≤ dst) (room : dst+f.count < 2^w) :
    ∃ es t m', Runs pub mac producePacketIDs bank m es t m' ∧
      traceCost es ≤ DiagonalTallyPacketEmit.setup.slots + DiagonalTallyPacket.setup.slots + 4 +
        f.count*(2*(descStep.slots+1)+11) + (f.count*f.width)*(refStep.slots+1+8) ∧
      (∀ i : Fin f.count, (m' (dst+i.val)).val = id ((visits i).entry D)) ∧
      (∀ a < f.descriptors, m' a = m a) ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) := by
  obtain ⟨es,t,m',run,cost,vals,keep,trace⟩ := producePacketIDs_runs_separated pub mac bank m f visits
    id table dst D hr fit hRecipe hTriples hBanks hz ho below h47 h71 hTable tableFit separate room
  exact ⟨es,t,m',run,cost,vals,fun a ha => keep a (.inl ha),trace⟩

end DiagonalTallyPacketEmit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeConstants
section
/-! # The cube recipe and table-position literals used by the signed evaluator

The finite identity fixes the order of summands, vertices and input digits.
The two arrays below contain only relative addresses and integer position
numbers. Their contents can be synthesized by a finite sequence of ordinary
word instructions independently of the input length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeConstants

open VPVNP.BurstRAM VPVNP.MotifBase _root_.OAI.Computability.BorderVNP.Cube Cube.Tally
open DiagonalTallyPacketEmit

variable {n b h K s : ℕ}

/-- Number of words in the flattened selector, vertex and digit recipe table. -/
noncomputable def recipeCount (n b h K s : ℕ) : ℕ :=
  Fintype.card (Selector n K h)*Fintype.card (Vertex (n+1))*argumentWidth n b h K s

/-- The row-major address of a fixed recipe digit. -/
noncomputable def recipeIndex (u : Selector n K h) (v : Vertex (n+1))
    (i : Fin (argumentWidth n b h K s)) : Fin (recipeCount n b h K s) :=
  finProdFinEquiv (finProdFinEquiv (selectorOrder n K h u,vertexOrder (n+1) v),i)

/-- The numeric address agrees with the addressing of the native recipe emitter. -/
theorem recipeIndex_val (u : Selector n K h) (v : Vertex (n+1)) (i : Fin (argumentWidth n b h K s)) :
    (recipeIndex u v i).val =
      ((selectorOrder n K h u).val * Fintype.card (Vertex (n+1))+(vertexOrder _ v).val)*
        argumentWidth n b h K s+i.val := by
  change i.val+argumentWidth n b h K s*((vertexOrder _ v).val+
    Fintype.card (Vertex (n+1))*(selectorOrder n K h u).val) = _
  ring

/-- Decode the static row number and emit the relative reference used in this digit. -/
noncomputable def recipeWord (n b h K s : ℕ) (i : Fin (recipeCount n b h K s)) : ℕ :=
  let (uv,j) := (finProdFinEquiv : _ × Fin (argumentWidth n b h K s) ≃ _).symm i
  let (a,c) := (finProdFinEquiv : Fin (Fintype.card (Selector n K h)) × Fin (Fintype.card (Vertex (n+1))) ≃ _).symm uv
  let u := (selectorOrder n K h).symm a
  let v := (vertexOrder (n+1)).symm c
  ((recipe u v b s)[j.val]'(by rw [recipe_length]; exact j.isLt)).code

/-- The full fixed address recipes, in the exact packed order of the ISA. -/
noncomputable def recipes (n b h K s : ℕ) : List ℕ := List.ofFn (recipeWord n b h K s)

/-- Each fixed native lookup retrieves the specified relative address code. -/
theorem recipeWord_at (u : Selector n K h) (v : Vertex (n+1))
    (i : Fin (argumentWidth n b h K s)) :
    recipeWord n b h K s (recipeIndex u v i) =
      ((recipe u v b s)[i.val]'(by rw [recipe_length]; exact i.isLt)).code := by
  simp [recipeWord,recipeIndex]

/-- Integer table-position number at every possible encoded Boolean input. -/
noncomputable def ids (id : TableEntry n b h K s → ℕ) : List ℕ :=
  List.ofFn fun k : Fin (2^argumentWidth n b h K s) ↦
    idTable (selectorOrder n K h) (vertexOrder (n+1)) id k.val

/-- The fixed code installs the literal zero and one and both complete finite
cube tables into the arrays addressed by the true primary frame. -/
noncomputable def install (id : TableEntry n b h K s → ℕ) : Code := .block [
  Constants.atField 81 [0],Constants.atField 82 [1],
  Constants.atField 79 (recipes n b h K s),Constants.atField 47 (ids id)]

/-- Memory following the four finite tables, without any preloaded value assumptions. -/
noncomputable def image (f : Frame) (idBase : ℕ) (id : TableEntry n b h K s → ℕ)
    (old : ℕ → ℕ) : ℕ → ℕ :=
  Constants.image idBase (ids id) (Constants.image f.recipes (recipes n b h K s)
    (Constants.image f.oneAddr [1] (Constants.image f.zeroAddr [0] old)))

/-- Consecutive disjoint placement after all primary frame words. -/
structure Fits (f : Frame) (w base idBase : ℕ) (id : TableEntry n b h K s → ℕ) : Prop where
  /-- The immutable frame precedes both literal words. -/
  frame : base+112 ≤ f.zeroAddr
  /-- Separate Boolean constants. -/
  zero : f.zeroAddr < f.oneAddr
  /-- Recipes begin after the literal one. -/
  one : f.oneAddr < f.recipes
  /-- Table numbers begin after the fixed recipes. -/
  recipesRoom : f.recipes+(recipes n b h K s).length ≤ idBase
  /-- Last cursor fits. -/
  idsRoom : idBase+(ids id).length < 2^w
  /-- Each fixed recipe code is representable at this word width. -/
  recipeWords : ∀ x ∈ recipes n b h K s, x < 2^w
  /-- Each fixed scalar position number is representable. -/
  idWords : ∀ x ∈ ids id, x < 2^w

/-- The four fixed data arrays satisfy exactly the requirements of the native
lookup on a cube vertex. -/
theorem image_values (f : Frame) {w base idBase : ℕ} (id : TableEntry n b h K s → ℕ)
    (old : ℕ → ℕ) (fit : Fits f w base idBase id)
    (width : f.width=argumentWidth n b h K s) (verts : f.vertices=Fintype.card (Vertex (n+1))) :
    f.recipeAt (image f idBase id old) n b h K s ∧
    (∀ j<2^argumentWidth n b h K s, image f idBase id old (idBase+j) =
      idTable (selectorOrder n K h) (vertexOrder (n+1)) id j) ∧
    image f idBase id old f.zeroAddr=0 ∧ image f idBase id old f.oneAddr=1 := by
  let m₀ := Constants.image f.zeroAddr [0] old
  let m₁ := Constants.image f.oneAddr [1] m₀
  let mr := Constants.image f.recipes (recipes n b h K s) m₁
  have before (a : ℕ) (ha : a < f.recipes) : image f idBase id old a = m₁ a := by
    have hr := fit.recipesRoom
    exact (Constants.image_outside _ _ mr _ (Or.inl (by omega))).trans
      (Constants.image_outside _ _ m₁ _ (Or.inl ha))
  refine ⟨⟨width,verts,?_⟩,?_,?_,?_⟩
  · intro u v j hj
    let k := recipeIndex u v (b := b) (s := s) ⟨j,(recipe_length u v b s) ▸ hj⟩
    have hi : k.val < (recipes n b h K s).length := by simpa only [recipes,List.length_ofFn] using k.isLt
    have eq := Constants.image_at f.recipes (recipes n b h K s) m₁ ⟨k.val,hi⟩
    change mr (f.recipes+k.val) = _ at eq
    have keep := Constants.image_outside idBase (ids id) mr (f.recipes+k.val)
      (Or.inl (by have := fit.recipesRoom; omega))
    rw [verts,width,Nat.add_assoc f.recipes _ j,← recipeIndex_val u v (b := b) (s := s) ⟨j,(recipe_length u v b s) ▸ hj⟩]
    exact keep.trans (eq.trans (by simpa only [recipes,List.getElem_ofFn] using recipeWord_at u v ⟨j,_⟩))
  · intro j hj
    have hi : j < (ids id).length := by simpa only [ids,List.length_ofFn] using hj
    exact (Constants.image_at idBase (ids id) mr ⟨j,hi⟩).trans (by simp only [ids,List.getElem_ofFn])
  · rw [before _ (fit.zero.trans fit.one),show m₁ f.zeroAddr=m₀ f.zeroAddr from
      Constants.image_outside _ _ _ _ (.inl fit.zero)]
    exact Function.update_self ..
  · rw [before _ fit.one]
    exact Function.update_self ..

end RoutingISA.CubeConstants

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeConstantRun
section
/-! # Native installation of the cube lookup operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Constants

/-- Loading a static binary word uses only unsigned returning operations. -/
theorem literal_unsigned (ds : List Bool) : (literal ds).unsigned = true ∧
    (literal ds).withoutAccept = true := by
  induction ds with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih => cases b <;> simp [literal,Code.unsigned,Code.withoutAccept,ih.1,ih.2]

/-- Installing any fixed table takes only unsigned ordinary word instructions
and always uses the enclosing table's final continuation. -/
theorem atField_unsigned (field : VPVNP.BurstRAM.Word 8) (xs : List ℕ) :
    (atField field xs).unsigned = true ∧ (atField field xs).withoutAccept = true := by
  have loop : (emitWords xs).unsigned = true ∧ (emitWords xs).withoutAccept = true := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons a as ih => simp [emitWords,emitWord,Code.unsigned,Code.withoutAccept,
        (literal_unsigned (digits a)).1,(literal_unsigned (digits a)).2,ih.1,ih.2]
  simpa only [atField,readFrame,Code.block,Code.unsigned,Code.withoutAccept,Bool.true_and] using loop

end RoutingISA.Constants

namespace RoutingISA.CubeConstants

open VPVNP.BurstRAM _root_.OAI.Computability.BorderVNP.Cube Cube.Tally DiagonalTallyPacketEmit

variable {n b h K s w : ℕ}

/-- Four real frame pointers designate the fixed lookup constants. -/
def Fields (f : Frame) (base idBase : ℕ) (mem : ℕ → ℕ) : Prop :=
  mem (base+81)=f.zeroAddr ∧ mem (base+82)=f.oneAddr ∧ mem (base+79)=f.recipes ∧ mem (base+47)=idBase

private theorem after_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (field : Word 8) (xs : List ℕ) (p : ℕ) (old : ℕ → ℕ) (st : Bank w) (m : Memory w)
    (actual : readings m=old) (hf : readings pub 0+field.val<2^w) (hp : old (readings pub 0+field.val)=p)
    (hw : 1<2^w) (room : p+xs.length<2^w) (values : ∀ x∈xs,x<2^w) :
    BoundedRun pub mac (Constants.atField field xs) st m (Constants.atField field xs).slots
      (fun z ↦ z.mem=Constants.image p xs old) :=
  (Constants.atField_run pub mac st m field xs p hf (actual ▸ hp) hw room values).mono le_rfl
    (fun z hz ↦ by rwa [actual] at hz)

/-- All four constant arrays are produced by actual ordinary instructions at
the announced addresses. The complete cost is bounded by the size of this
fixed fragment, which depends only on the chosen cube identity. -/
theorem install_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (st : Bank w) (m : Memory w)
    (f : Frame) (idBase : ℕ) (id : TableEntry n b h K s → ℕ)
    (fit : Fits f w (readings pub 0) idBase id) (fields : Fields f (readings pub 0) idBase (readings m)) :
    BoundedRun pub mac (install id) st m (install id).slots (fun z ↦ z.mem=image f idBase id (readings m)) := by
  let base := readings pub 0
  let orig := readings m
  let m₀ := Constants.image f.zeroAddr [0] orig
  let m₁ := Constants.image f.oneAddr [1] m₀
  let mr := Constants.image f.recipes (recipes n b h K s) m₁
  obtain ⟨zAddr,oAddr,rAddr,iAddr⟩ := fields
  have fb : base+112 ≤ f.zeroAddr := fit.frame
  have zo := fit.zero
  have ore := fit.one
  have ri := fit.recipesRoom
  have iw := fit.idsRoom
  have hw : 1 < 2^w := by omega
  have frame₀ (j : ℕ) (hj : j ≤ 111) : m₀ (base+j)=orig (base+j) :=
    Constants.image_outside _ _ _ _ (.inl (by omega))
  have frame₁ (j : ℕ) (hj : j ≤ 111) : m₁ (base+j)=orig (base+j) :=
    (Constants.image_outside _ _ _ _ (.inl (by omega))).trans (frame₀ j hj)
  have frameR (j : ℕ) (hj : j ≤ 111) : mr (base+j)=orig (base+j) :=
    (Constants.image_outside _ _ _ _ (.inl (by omega))).trans (frame₁ j hj)
  have addr (j : Word 8) (h : j.val ≤ 111) : readings pub 0+j.val < 2^w := by change base+j.val<_; omega
  have h₀ := after_run pub mac 81 [0] f.zeroAddr orig st m rfl (addr _ (by decide)) zAddr hw
    (by simp; omega) (by simp)
  have h₁ (u : Bank w) (mu : Memory w) (hm : readings mu=m₀) :=
    after_run pub mac 82 [1] f.oneAddr m₀ u mu hm (addr _ (by decide)) ((frame₀ 82 (by decide)).trans oAddr)
      hw (by simp; omega) (by simpa using hw)
  have hr (u : Bank w) (mu : Memory w) (hm : readings mu=m₁) :=
    after_run pub mac 79 (recipes n b h K s) f.recipes m₁ u mu hm (addr _ (by decide))
      ((frame₁ 79 (by decide)).trans rAddr) hw (by omega) fit.recipeWords
  have hi (u : Bank w) (mu : Memory w) (hm : readings mu=mr) :=
    after_run pub mac 47 (ids id) idBase mr u mu hm (addr _ (by decide)) ((frameR 47 (by decide)).trans iAddr)
      hw iw fit.idWords
  exact h₀.seq (fun u mu hu ↦ (h₁ u mu hu).seq fun v mv hv ↦ (hr v mv hv).seq hi)

/-- The fixed initialization adds neither choices, signs, nor an early accept. -/
theorem install_unsigned (id : TableEntry n b h K s → ℕ) : (install id).unsigned=true ∧
    (install id).withoutAccept=true := by
  have t₀ := Constants.atField_unsigned 81 [0]
  have t₁ := Constants.atField_unsigned 82 [1]
  have tr := Constants.atField_unsigned 79 (recipes n b h K s)
  have ti := Constants.atField_unsigned 47 (ids id)
  simp only [install,Code.block,Code.unsigned,Code.withoutAccept,t₀.1,t₀.2,t₁.1,t₁.2,tr.1,tr.2,ti.1,ti.2,
    Bool.and_self,and_self]

end RoutingISA.CubeConstants

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeConstantArena
section
/-! # Placing the fixed cube lookup tables outside all routed input banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeConstants

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit

variable {n b h K s w : ℕ}

/-- Installing the fixed tables leaves every other input or scratch address intact. -/
theorem image_outside (f : Frame) (idBase : ℕ) (id : TableEntry n b h K s → ℕ) (old : ℕ → ℕ)
    (a : ℕ) (zero : a≠f.zeroAddr) (one : a≠f.oneAddr)
    (recipe : a<f.recipes ∨ f.recipes+(recipes n b h K s).length ≤ a)
    (numbers : a < idBase ∨ idBase+(ids id).length ≤ a) : image f idBase id old a = old a := by
  unfold image
  rw [Constants.image_outside _ _ _ _ numbers,Constants.image_outside _ _ _ _ recipe,
    Constants.image_outside _ _ _ _ (show a<f.oneAddr ∨ f.oneAddr+[1].length ≤ a by simp; omega),
    Constants.image_outside _ _ _ _ (show a<f.zeroAddr ∨ f.zeroAddr+[0].length ≤ a by simp; omega)]

/-- A routed bit held below the cube-constant arena survives the constant
initializer between transmission and the owned-group traversal. -/
theorem image_before (f : Frame) (idBase : ℕ) (id : TableEntry n b h K s → ℕ)
    (old : ℕ → ℕ) {base : ℕ} (fit : Fits f w base idBase id) (a : ℕ) (ha : a<f.zeroAddr) :
    image f idBase id old a = old a := by
  have h₁ := fit.zero
  have h₂ := fit.one
  have h₃ := fit.recipesRoom
  exact image_outside f idBase id old a (by omega) (by omega) (.inl (by omega)) (.inl (by omega))

/-- Four contiguous banks, followed by the first free word, with no padding
proportional to the processor length. -/
noncomputable def idBase (fresh n b h K s : ℕ) := fresh+2+(recipes n b h K s).length

/-- One-past address of all immutable finite cube tables. -/
noncomputable def arenaEnd (fresh : ℕ) (id : TableEntry n b h K s → ℕ) :=
  idBase fresh n b h K s+(ids id).length

/-- Preserve the dynamic descriptors and triples and set the fixed operands
to the actual chosen contiguous ranges. -/
noncomputable def inArena (f : Frame) (fresh n b h K s : ℕ) : Frame :=
  { f with
    zeroAddr := fresh
    oneAddr := fresh+1
    recipes := fresh+2
    width := argumentWidth n b h K s
    vertices := Fintype.card (Vertex (n+1)) }

/-- An input-length-independent bound on every immediate table value. -/
noncomputable def valueBound (id : TableEntry n b h K s → ℕ) :=
  (recipes n b h K s).sum+(ids id).sum

private theorem le_sum {x : ℕ} {xs : List ℕ} (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.mem_cons] at hx
    rw [List.sum_cons]
    rcases hx with rfl | hx
    · omega
    · exact (ih hx).trans (Nat.le_add_left _ _)

/-- The whole native installer fits once its end address and its fixed finite
maximum fit. The threshold on values is independent of processor length. -/
theorem inArena_fits (f : Frame) (fresh base : ℕ) (id : TableEntry n b h K s → ℕ)
    (frame : base+112 ≤ fresh) (address : arenaEnd fresh id < 2^w)
    (values : valueBound id < 2^w) :
    Fits (inArena f fresh n b h K s) w base (idBase fresh n b h K s) id := by
  refine ⟨frame,by simp [inArena],by simp [inArena],le_rfl,address,?_,?_⟩
  · intro x hx
    exact ((le_sum hx).trans (Nat.le_add_right _ _)).trans_lt values
  · intro x hx
    exact ((le_sum hx).trans (Nat.le_add_left _ _)).trans_lt values

end RoutingISA.CubeConstants

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRowSetupLiterals
section
/-! # Literal packet parameters for the owned row iterator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedRowSetup

open VPVNP.BurstRAM _root_.OAI.Computability.BorderVNP.Cube Cube.Tally Constants

/-- Install the selector bit width, number of selectors and packet bank stride. -/
def parameters (n b h K s : ℕ) : Code := .block [
  .constant 57 1, literal (digits (selectorWidth n K h)), .copy 8 58,
  literal (digits (Fintype.card (Selector n K h))), .copy 9 58,
  literal (digits (bankWidth n b h K s)), .copy 16 58]

/-- The fixed parameters are synthesized by deterministic ordinary instructions. -/
theorem parameters_deterministic (n b h K s : ℕ) : (parameters n b h K s).deterministic = true := by
  have det (bits : List Bool) : (literal bits).deterministic = true := by
    induction bits with
    | nil => rfl
    | cons bit bits ih => cases bit <;> simp [literal, Code.deterministic, ih]
  simp [parameters, Code.block, Code.deterministic, det]

/-- Literal synthesis preserves the sign and consumes no branch choices. -/
theorem parameters_unsigned (n b h K s : ℕ) : (parameters n b h K s).unsigned = true := by
  simp [parameters, Code.block, Code.unsigned, (literal_unsigned _).1]

/-- Native synthesis supplies the three packet parameters, retaining all other
caller registers outside the two synthesis registers and preserving memory. -/
theorem parameters_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (n b h K s : ℕ)
    (widthFit : selectorWidth n K h < 2^w) (countFit : Fintype.card (Selector n K h) < 2^w)
    (strideFit : bankWidth n b h K s < 2^w) (hw : 1 < 2^w) :
    BoundedRun pub mac (parameters n b h K s) r m (parameters n b h K s).slots (fun z =>
      z.reg 8 = selectorWidth n K h ∧ z.reg 9 = Fintype.card (Selector n K h) ∧
      z.reg 16 = bankWidth n b h K s ∧
      (∀ j : Reg, j ≠ 8 → j ≠ 9 → j ≠ 16 → j ≠ 57 → j ≠ 58 → z.reg j = readings r j) ∧
      z.mem = readings m) := by
  simp at countFit
  have safe (x : ℕ) (z : NatState) (one : z.reg 57 = 1) (room : x < 2^w) :=
    (literal_word_effect x w (readings pub) z one room).1
  have value (x : ℕ) (z : NatState) (one : z.reg 57 = 1) (room : x < 2^w) :=
    (literal_word_effect x w (readings pub) z one room).2
  apply (Code.runFixed _ pub mac r m ?_).mono le_rfl
  · rintro _ rfl
    simp (config := {decide := true}) [parameters, Code.block, Code.fixedEval, Code.evalNat,
      NatState.ofWords, value, widthFit, countFit, strideFit]
    intro j h8 h9 h16 h57 h58
    simp [h8, h9, h16, h57, h58]
  · simp (config := {decide := true}) [parameters, Code.block, Code.fixedSafe, Code.safeReadOnly,
      Code.fixedEval, Code.evalNat, NatState.ofWords, value, safe, widthFit, countFit, strideFit, hw]

end RoutingISA.OwnedRowSetup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRowSetupPacket
section
/-! # Native setup of the strict symbol-pair packet loop -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedRowSetup

open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical.Owned Cube.Tally VPVNP.BurstRAM

/-- Convert the loaded endpoint count and grouping place into packet trial counts. -/
def packetRadices : Code := .block [.binary .mul 11 10 10,.binary .mul 12 12 12,
  .binary .mul 19 19 13,.binary .mul 19 19 2]

/-- Native packet setup. The static gadget parameters use the fixed literal table;
all layout-dependent operands are loaded from the primary frame and its two arrays. -/
def packet (n b h K s : ℕ) : Code := .seq single (.seq packetRadices (parameters n b h K s))

/-- The initializer never branches on a guessed bit or invokes a private routine. -/
theorem packet_deterministic (n b h K s : ℕ) : (packet n b h K s).deterministic = true := by
  simp only [packet,Code.deterministic,single_swap_deterministic.1,
    show packetRadices.deterministic = true by decide,parameters_deterministic,Bool.and_true]

/-- Neither packet setup nor its fixed scalar construction emits signed events or private choices. -/
theorem packet_unsigned (n b h K s : ℕ) : (packet n b h K s).unsigned = true := by
  simp only [packet,Code.unsigned,show single.unsigned = true by decide,
    show packetRadices.unsigned = true by decide,parameters_unsigned,Bool.and_true]

private theorem held_ne {j : Reg} (hj : Held j) : j ≠ 11 ∧ j ≠ 12 ∧ j ≠ 19 ∧ j ≠ 8 ∧ j ≠ 9 ∧
    j ≠ 16 ∧ j ≠ 57 ∧ j ≠ 58 := by
  simp only [Held,List.mem_cons,List.mem_nil_iff,or_false] at hj
  rcases hj with h|h|h|h|h|h|h|h|h|h|h <;> subst j <;> decide

/-- An addressed frame, the selected grouping coordinate and the endpoint registers supply
every input of the packet iterator and its vertex/selector callback. -/
theorem packet_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (r : Bank w)
    (m : Memory w) (l : Layout) (i : Fin (n+1)) (pair : Symbols l.d) (b h K s : ℕ)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : l.Fits w n (readings pub 0))
    (trials : packetTrials n l.d l.blocks < 2^w) (widthFit : selectorWidth n K h < 2^w)
    (countFit : Fintype.card (Selector n K h) < 2^w) (strideFit : bankWidth n b h K s < 2^w)
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (axis : readings r 4 = i.val)
    (ha : readings r 14 = pair.val.1.val) (hb : readings r 15 = pair.val.2.val) :
    BoundedRun pub mac (packet n b h K s) r m (packet n b h K s).slots (fun z =>
      Owned.packetReady (blocks := l.blocks) i pair (bankWidth n b h K s) l.bank 0 z ∧
      z.reg 5 = n ∧ z.reg 8 = selectorWidth n K h ∧ z.reg 9 = Fintype.card (Selector n K h) ∧
      (∀ j, Held j → z.reg j = readings r j) ∧ z.mem = readings m) := by
  apply (prepare_run pub mac r m l i loaded fit h0 h1 axis).seq
  rintro t mt ⟨p,keep,mem⟩
  have hi : l.d^i.val ≤ l.d^n := Nat.pow_le_pow_right (Nat.zero_lt_of_lt pair.val.1.isLt) (by omega)
  have place : l.d^i.val*l.d^i.val < 2^w := (Nat.mul_le_mul hi hi).trans_lt fit.endpoints
  have bound : singlePairTrials n l.d*l.blocks*2 = packetTrials n l.d l.blocks := by
    simp only [singlePairTrials,packetTrials,mul_pow]; ac_rfl
  have count : singlePairTrials n l.d*l.blocks*2 < 2^w := bound ▸ trials
  have h10 : readings t 10 = l.d := p.radix
  have h12 : readings t 12 = l.d^i.val := p.place
  have h13 : readings t 13 = l.blocks := p.blocks
  have h19 : readings t 19 = singlePairTrials n l.d := p.trials
  have h2 : readings t 2 = 2 := p.two
  have safe : packetRadices.fixedSafe w (readings pub) (.ofWords t mt) := by
    simp (config := {decide := true}) [packetRadices,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,
      Code.safeReadOnly,addressOp,addressOpFits,NatState.ofWords,h10,h12,h13,h19,h2,place,fit.square,count]
    omega
  apply (Code.runFixed packetRadices pub mac t mt safe).seq
  rintro u mu eu
  have ur := congrArg NatState.reg eu
  have um : readings mu = readings mt := congrArg NatState.mem eu
  have ku (j : Reg) (j11 : j ≠ 11) (j12 : j ≠ 12) (j19 : j ≠ 19) : readings u j = readings t j := by
    change (NatState.ofWords u mu).reg j = _
    rw [eu]
    simp [packetRadices,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,j11,j12,j19]
  have u11 : readings u 11 = l.d*l.d := by
    simpa (config := {decide := true}) [packetRadices,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,NatState.ofWords,h10] using congrFun ur 11
  have u12 : readings u 12 = (l.d*l.d)^i.val := by
    simpa (config := {decide := true}) [packetRadices,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,NatState.ofWords,h12,mul_pow] using congrFun ur 12
  have u19 : readings u 19 = packetTrials n l.d l.blocks := by
    simpa (config := {decide := true}) [packetRadices,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,NatState.ofWords,h19,h13,h2,bound] using congrFun ur 19
  have hw : 1 < 2^w := by have h := fit.primary; omega
  apply (parameters_run pub mac u mu n b h K s widthFit countFit strideFit hw).mono le_rfl
  rintro z ⟨w8,c9,stride,kz,zm⟩
  have fixed (j : Reg) (hj : Held j) : z.reg j = readings r j := by
    obtain ⟨j11,j12,j19,j8,j9,j16,j57,j58⟩ := held_ne hj
    exact (kz _ j8 j9 j16 j57 j58).trans ((ku _ j11 j12 j19).trans (keep _ hj))
  have preserved (j : Reg) (j8 : j ≠ 8) (j9 : j ≠ 9) (j16 : j ≠ 16) (j57 : j ≠ 57) (j58 : j ≠ 58)
      (j11 : j ≠ 11) (j12 : j ≠ 12) (j19 : j ≠ 19) : z.reg j = readings t j :=
    (kz _ j8 j9 j16 j57 j58).trans (ku _ j11 j12 j19)
  refine ⟨⟨(fixed _ (by decide)).trans h0,(fixed _ (by decide)).trans h1,?_,?_,?_,?_,?_,
    (fixed _ (by decide)).trans ha,(fixed _ (by decide)).trans hb,stride,?_,?_,?_⟩,?_,w8,c9,fixed,zm.trans (um.trans mem)⟩
  · exact (preserved 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.two
  · exact (preserved 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.radix
  · exact (kz 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans u11
  · exact (kz 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans u12
  · exact (preserved 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.blocks
  · exact (preserved 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.bank
  · exact (preserved 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.cursor
  · exact (kz 19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans u19
  · exact (preserved 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.dim

end RoutingISA.OwnedRowSetup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyOperandExprProof
section
/-! # Arithmetic correctness and word bounds for compact tally descriptors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open RoutingISA

variable (f : Frame) (k : Kind) {w : ℕ} (fit : f.Fits k w)
include fit

/-- Every expression for a reference uses a positive divisor exactly when it is executed. -/
theorem refExpr_correct (pub : Arg → ℕ) (z : NatState) (i : ℕ) (h : i<f.nrefs k)
    (load : f.Loaded z.reg) (idx : z.reg 40=i) (unit : z.reg 43=1) :
    (refExpr k).safeReadOnly w pub z.mem z.reg ∧
      (refExpr k).evalNat pub z.mem z.reg 50=f.refValue k i := by
  have hend := fit.externalEnd
  obtain ⟨_,_,width,_,_,_,ext,_,_,_⟩ := load
  cases k with
  | unary =>
    simp [refExpr,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,Frame.refValue,ext,idx]
    omega
  | count =>
    change i<f.gadgets*f.width at h
    change f.external+f.gadgets*f.width<2^w at hend
    have hp : 0<f.width := by
      by_contra! hz
      have e : f.width=0 := by omega
      simp [e] at h
    have modlt := Nat.mod_lt i hp
    have modle := Nat.mod_le i f.width
    have divlt := (Nat.div_lt_iff_lt_mul hp).mpr h
    have prod := Nat.mul_le_mul_right f.width (Nat.succ_le_of_lt divlt)
    rw [Nat.succ_mul] at prod
    have split := Nat.div_add_mod' i f.width
    simp [refExpr,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
      idx,unit,width,ext,Frame.refValue]
    omega

/-- The physical row contains exactly the five fields expected by the operand
materializer, including the last cursor, on all marked copies and all gadgets. -/
theorem fieldExpr_correct (pub : Arg → ℕ) (z : NatState) (i : ℕ) (h : i<5*f.nrows k)
    (load : f.Loaded z.reg) (idx : z.reg 40=i) (unit : z.reg 43=1) :
    (fieldExpr k).safeReadOnly w pub z.mem z.reg ∧
      (fieldExpr k).evalNat pub z.mem z.reg 50=f.field k i := by
  obtain ⟨par,_,width,zeroAddr,side,copies,_,_,refs,_⟩ := load
  have hsmall := fit.small
  have sBound := fit.sideEnd
  have rBound := fit.refsEnd
  have cBound := fit.coordinateEnd
  have row : i/5<f.nrows k := by omega
  cases k with
  | unary =>
    change i/5<f.marked*f.copies at row
    change f.refs+f.marked*f.copies<2^w at rBound
    have hp : 0<f.copies := by
      by_contra! hz
      have e : f.copies=0 := by omega
      simp [e] at row
    have source : i/5/f.copies<f.marked := (Nat.div_lt_iff_lt_mul hp).mpr row
    by_cases c0 : i%5=0 <;> by_cases c1 : i%5=1 <;> by_cases c2 : i%5=2 <;> by_cases c3 : i%5=3 <;>
      simp [fieldExpr,Frame.field,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
        idx,unit,copies,side,refs,c0,c1,c2,c3] <;> omega
  | count =>
    change i/5<f.gadgets at row
    change f.refs+f.gadgets*f.width<2^w at rBound
    have prod := Nat.mul_le_mul_right f.width (Nat.succ_le_of_lt row)
    rw [Nat.succ_mul] at prod
    by_cases c0 : i%5=0 <;> by_cases c1 : i%5=1 <;> by_cases c2 : i%5=2 <;> by_cases c3 : i%5=3 <;>
      simp [fieldExpr,Frame.field,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
        idx,unit,width,zeroAddr,par,refs,c0,c1,c2,c3] <;> omega

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0307x2
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyOperandWriter
section
/-! # Writing native operand and reference arrays for each compact report block -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.BurstRAM RoutingISA DiagonalTallyPacketEmit

/-- Read the actual marked count for a unary bundle or the two fixed count dimensions,
and install the first of the two array loops. -/
def start (k : Kind) : Code := .seq (match k with
  | .count => .block [.copy 14 10,.binary .mul 13 10 11]
  | .unary => .block [.load 14 20,.binary .mul 14 14 21,.copy 13 14])
  (.block [.constant 40 0,.copy 41 13,.copy 42 31,.constant 43 1])

/-- Each row occupies five words in the operand array. -/
def next : Code := .block [.constant 40 0,.constant 46 5,.binary .mul 41 46 14,.copy 42 30,.constant 43 1]

/-- Advance the four cursors for the following cell or bundle. -/
def finish : Code := .block [.constant 46 5,.binary .mul 46 46 14,.binary .add 30 30 46,
  .binary .add 31 31 13,.binary .add 32 32 14,.binary .add 22 22 13]

/-- The two arrays are generated through scalar stores at the owner's current cursors. -/
def writer (k : Kind) : Code := .block [start k,array (refExpr k),next,array (fieldExpr k),finish]

/-- Physical state after the reference words followed by all five-word descriptors. -/
def Frame.image (f : Frame) (k : Kind) (m : ℕ → ℕ) : ℕ → ℕ :=
  written f.descriptors (f.field k) (written f.refs (f.refValue k) m (f.nrefs k)) (5*f.nrows k)

/-- Only a unary block consumes the dynamically decoded mark count. -/
def Frame.countAt (f : Frame) (k : Kind) (m : ℕ → ℕ) : Prop :=
  match k with | .count => True | .unary => m f.side=f.marked

/-- Native upper bound, including every expression and all loop guard ticks. -/
def Frame.cost (f : Frame) (k : Kind) : ℕ := (start k).slots+
  (f.nrefs k*((refExpr k).slots+save.slots+1)+1)+next.slots+
  (5*f.nrows k*((fieldExpr k).slots+save.slots+1)+1)+finish.slots

private theorem loaded_congr (f : Frame) (r t : Reg → ℕ) (h : f.Loaded r)
    (eq : ∀ j : Reg, j.val<40 → j≠13 → j≠14 → t j=r j) : f.Loaded t := by
  obtain ⟨a,b,c,d,e,g,i,l,n,p⟩ := h
  constructor <;> first | exact (eq _ (by decide) (by decide) (by decide)).trans a
                        | exact (eq _ (by decide) (by decide) (by decide)).trans b
                        | exact (eq _ (by decide) (by decide) (by decide)).trans c
                        | exact (eq _ (by decide) (by decide) (by decide)).trans d
                        | exact (eq _ (by decide) (by decide) (by decide)).trans e
                        | exact (eq _ (by decide) (by decide) (by decide)).trans g
                        | exact (eq _ (by decide) (by decide) (by decide)).trans i
                        | exact (eq _ (by decide) (by decide) (by decide)).trans l
                        | exact (eq _ (by decide) (by decide) (by decide)).trans n
                        | exact (eq _ (by decide) (by decide) (by decide)).trans p

private def ready (r : Reg → ℕ) (dst len : ℕ) : Prop := r 40=0 ∧ r 41=len ∧ r 42=dst ∧ r 43=1

private theorem start_ok (f : Frame) (k : Kind) (w : ℕ) (fit : f.Fits k w)
    (pub : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) (h : f.Loaded r) (header : f.countAt k m) :
    (start k).safeReadOnly w pub m r ∧
      let t := (start k).evalNat pub m r
      ready t f.refs (f.nrefs k) ∧ t 13=f.nrefs k ∧ t 14=f.nrows k := by
  obtain ⟨_,g,width,_,side,b,_,_,refs,_⟩ := h
  have small := fit.small
  have hw : w≠0 := by rintro rfl; simp at small
  have re := fit.refsEnd
  cases k <;> simp_all [start,ready,Frame.nrefs,Frame.nrows,Frame.countAt,Code.block,Code.safeReadOnly,
    Code.evalNat,Function.update,addressOpFits,addressOp] <;> omega

/-- Both count and unary loops operate on the actual dynamic marked count and write
the exact numerical pointer tables subsequently consumed by materialization. -/
theorem writer_runs {w : ℕ} (f : Frame) (k : Kind) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (h : f.Loaded (readings s)) (fit : f.Fits k w)
    (header : f.countAt k (readings m)) :
    ∃ es t mt, Runs pub mac (writer k) s m es t mt ∧ traceCost es ≤ f.cost k ∧
      readings mt=f.image k (readings m) ∧
      (t 22).val=f.external+f.nrefs k ∧ (t 30).val=f.descriptors+5*f.nrows k ∧
      (t 31).val=f.refs+f.nrefs k ∧ (t 32).val=f.prior+f.nrows k := by
  obtain ⟨safe,st⟩ := start_ok f k w fit (readings pub) (readings m) (readings s) h header
  obtain ⟨a,t₁,r₁,c₁,e₁⟩ := (start k).runReadOnly pub mac m s safe
  rw [← e₁] at st
  obtain ⟨⟨i₁,n₁,d₁,u₁⟩,x₁,y₁⟩ := st
  have l₁ := loaded_congr f _ _ h (fun j hj hn ho => congrArg Fin.val (r₁.keepsReg (by
    have keep : ∀ mode : Kind, ∀ q : Reg, q.val<40 → q≠13 → q≠14 → (start mode).keeps q=true := by intro mode; cases mode <;> decide
    exact keep k j hj hn ho)))
  obtain ⟨b,t₂,m₂,r₂,c₂,e₂,low₂⟩ := array_runs pub mac t₁ m (refExpr k) (f.refValue k)
    f.refs (f.nrefs k) (by cases k <;> decide) i₁ n₁ d₁ u₁ fit.refsEnd (fun i hi z lo idx unit =>
      refExpr_correct f k fit _ z i hi (loaded_congr f _ _ l₁ fun j hj _ _ => lo j hj) idx unit)
  have l₂ := loaded_congr f _ _ l₁ (fun j hj _ _ => congrArg Fin.val (low₂ j hj))
  have x₂ := (congrArg Fin.val (low₂ 13 (by decide))).trans x₁
  have y₂ := (congrArg Fin.val (low₂ 14 (by decide))).trans y₁
  have hsmall := fit.small
  have hw : w≠0 := by rintro rfl; simp at hsmall
  have dr := fit.descEnd
  have safe₃ : next.safeReadOnly w (readings pub) (readings m₂) (readings t₂) := by
    simp [next,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,readings,hw,y₂]
    omega
  obtain ⟨c,t₃,r₃,c₃,e₃⟩ := next.runReadOnly pub mac m₂ t₂ safe₃
  have d₂ := l₂.descriptors
  have st₃ : ready (readings t₃) f.descriptors (5*f.nrows k) := by
    rw [e₃]
    simp [next,ready,Code.block,Code.evalNat,Function.update,addressOp,d₂,y₂,readings] at *
  have l₃ := loaded_congr f _ _ l₂ (fun j hj _ _ => congrArg Fin.val (r₃.keepsReg (by
    have keep : ∀ q : Reg, q.val<40 → next.keeps q=true := by decide
    exact keep j hj)))
  obtain ⟨i₃,n₃,d₃,u₃⟩ := st₃
  obtain ⟨e,t₄,m₄,r₄,c₄,e₄,low₄⟩ := array_runs pub mac t₃ m₂ (fieldExpr k) (f.field k)
    f.descriptors (5*f.nrows k) (by cases k <;> decide) i₃ n₃ d₃ u₃ fit.descEnd (fun i hi z lo idx unit =>
      fieldExpr_correct f k fit _ z i hi (loaded_congr f _ _ l₃ fun j hj _ _ => lo j hj) idx unit)
  have l₄ := loaded_congr f _ _ l₃ (fun j hj _ _ => congrArg Fin.val (low₄ j hj))
  have x₄ : (t₄ 13).val=f.nrefs k := (congrArg Fin.val ((low₄ 13 (by decide)).trans
    (r₃.keepsReg (by decide)))).trans x₂
  have y₄ : (t₄ 14).val=f.nrows k := (congrArg Fin.val ((low₄ 14 (by decide)).trans
    (r₃.keepsReg (by decide)))).trans y₂
  obtain ⟨_,_,_,_,_,_,ext₄,desc₄,refs₄,prior₄⟩ := l₄
  change (t₄ 22).val=f.external at ext₄
  change (t₄ 30).val=f.descriptors at desc₄
  change (t₄ 31).val=f.refs at refs₄
  change (t₄ 32).val=f.prior at prior₄
  have safe₅ : finish.safeReadOnly w (readings pub) (readings m₄) (readings t₄) := by
    have ext := fit.externalEnd
    have ref := fit.refsEnd
    have count := fit.countEnd
    simp [finish,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
      readings,x₄,y₄,ext₄,desc₄,refs₄,prior₄]
    omega
  obtain ⟨g,t,r₅,c₅,e₅⟩ := finish.runReadOnly pub mac m₄ t₄ safe₅
  refine ⟨_,t,m₄,r₁.seq (r₂.seq (r₃.seq (r₄.seq r₅))),?_,?_,?_⟩
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+(traceCost c+(traceCost e+traceCost g))) ≤ _
    unfold Frame.cost
    omega
  · rw [e₄,e₂,Frame.image]
  · change readings t 22=_ ∧ readings t 30=_ ∧ readings t 31=_ ∧ readings t 32=_
    rw [e₅]
    simp [finish,Code.block,Code.evalNat,Function.update,addressOp,readings,x₄,y₄,ext₄,desc₄,refs₄,prior₄]

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyOperandRead
section
/-! # Reading physically relocated cell report operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.BurstRAM VPVNP.TapeWord RoutingISA DiagonalTallyPacketEmit
open DiagonalTallyMaterialize DiagonalTallyGather


/-- Every output field and physical bit reference of one completed writer block. -/
structure Frame.ArraysAt (f : Frame) (k : Kind) (m : ℕ → ℕ) : Prop where
  /-- The five consecutive fields for each native operand. -/
  descriptor : ∀ i < 5*f.nrows k, m (f.descriptors+i)=f.field k i
  /-- The absolute addresses read later by the gather operation. -/
  reference : ∀ i < f.nrefs k, m (f.refs+i)=f.refValue k i

/-- On disjoint reference and descriptor intervals the actual writer image supplies both. -/
theorem Frame.arraysAt_image (f : Frame) (k : Kind) (m : ℕ → ℕ)
    (apart : f.refs+f.nrefs k ≤ f.descriptors ∨ f.descriptors+5*f.nrows k ≤ f.refs) :
    f.ArraysAt k (f.image k m) := by
  constructor
  · exact fun _ hi => written_at _ _ _ hi
  · intro i hi
    unfold Frame.image
    have outside : ¬(f.descriptors ≤ f.refs+i ∧ f.refs+i-f.descriptors<5*f.nrows k) := by omega
    rw [written,ite_eq_right outside,written_at _ _ _ hi]

/-- Count bits are gathered most-significant first from their real external addresses. -/
def Frame.countDigits (f : Frame) (g : Fin f.gadgets) (bits : Fin f.width → Bool) : List (ℕ × Bool) :=
  (List.ofFn fun j => (f.external+g.val*f.width+j.val,bits j)).reverse

/-- Unlike private bit-bank indices, these count operands name absolute shared memory. -/
def Frame.countRow (f : Frame) (g : Fin f.gadgets) (bits : Fin f.width → Bool) : Operand :=
  ⟨f.parameters+g.val,f.zeroAddr,0,f.refs+g.val*f.width,f.countDigits g bits,f.zeroAddr,0⟩

/-- Address relocation preserves the reported value and its gadget coordinate. -/
theorem Frame.count_pair (f : Frame) (g : Fin f.gadgets) (bits : Fin f.width → Bool) :
    (f.countRow g bits).pair=(f.parameters+g.val,value (List.ofFn bits)) := by
  simp [countRow,countDigits,Operand.pair,List.map_ofFn,Function.comp_def,readDigits_reverse]

private theorem rows (f : Frame) (k : Kind) (m : ℕ → ℕ) (a : f.ArraysAt k m)
    {i j : ℕ} (hi : i<f.nrows k) (hj : j<5) :
    m (f.descriptors+5*i+j)=f.field k (5*i+j) := by
  rw [Nat.add_assoc,a.descriptor _ (by omega)]

/-- The actual allocated five-word count record dereferences the whole canonical count field,
including its little-endian bit order, with no dependence on private-bank offsets. -/
theorem Frame.count_resident {w : ℕ} (f : Frame) (m : Memory w) (a : f.ArraysAt .count (readings m))
    (zero : (m f.zeroAddr).val=0) (g : Fin f.gadgets) (bits : Fin f.width → Bool)
    (data : ∀ j : Fin f.width, (m (f.external+g.val*f.width+j.val)).val=(bits j).toNat) :
    (f.countRow g bits).resident m (f.descriptors+5*g.val) := by
  have hrow (j : ℕ) (hj : j<5) := rows f .count (readings m) a (i := g.val) g.isLt hj
  have r0 := hrow 0 (by decide)
  have r1 := hrow 1 (by decide)
  have r2 := hrow 2 (by decide)
  have r3 := hrow 3 (by decide)
  have r4 := hrow 4 (by decide)
  simp [field,Nat.mul_add_div (by decide : 0<5),readings] at r0 r1 r2 r3 r4
  have hlen : (f.countDigits g bits).length=f.width := by simp [countDigits]
  refine ⟨r0,r1,zero,r2,?_,r4,zero,?_⟩
  · simpa only [countRow,hlen] using r3
  · apply refsAt_of_index
    intro j hj
    change j<(f.countDigits g bits).length at hj
    rw [hlen] at hj
    let t : Fin f.width := ⟨f.width-1-j,by omega⟩
    have rd : (f.countDigits g bits)[j]'(by rwa [hlen])=(f.external+g.val*f.width+t.val,bits t) := by
      simp [countDigits,List.getElem_reverse,t]
    change (m (f.refs+g.val*f.width+j)).val=(f.countDigits g bits)[j].1 ∧
      (m (f.countDigits g bits)[j].1).val=(f.countDigits g bits)[j].2.toNat
    rw [rd]
    have he := Nat.mul_le_mul_right f.width g.isLt
    rw [Nat.succ_mul] at he
    have ref := a.reference (g.val*f.width+j) (by change _<f.gadgets*f.width; omega)
    simp only [readings,refValue,Nat.mul_add_mod_of_lt hj] at ref
    simp only [t]
    exact ⟨by simpa [Nat.add_assoc] using ref,data t⟩

/-- Each actual marked copy names the decoded one-copy parameter and place,
and exactly one bit in the owner's compact use bank. -/
theorem Frame.unary_resident {w : ℕ} (f : Frame) (m : Memory w) (a : f.ArraysAt .unary (readings m))
    (i : ℕ) (hi : i<f.marked*f.copies) (param place : ℕ) (b : Bool)
    (paramAt : (m (f.side+3*(i/f.copies)+1)).val=param)
    (placeAt : (m (f.side+3*(i/f.copies)+1+1)).val=place)
    (bitAt : (m (f.external+i)).val=b.toNat) :
    (unaryOperand (f.side+3*(i/f.copies)+1) (f.side+3*(i/f.copies)+1+1) (f.refs+i)
      (f.external+i) param place b).resident m (f.descriptors+5*i) := by
  have hrow (j : ℕ) (hj : j<5) := rows f .unary (readings m) a (i := i) hi hj
  have r0 := hrow 0 (by decide)
  have r1 := hrow 1 (by decide)
  have r2 := hrow 2 (by decide)
  have r3 := hrow 3 (by decide)
  have r4 := hrow 4 (by decide)
  simp [field,Nat.mul_add_div (by decide : 0<5),readings] at r0 r1 r2 r3 r4
  exact ⟨by rw [r0]; rfl,r1,paramAt,r2,r3,r4,placeAt,a.reference i hi,bitAt,trivial⟩

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyCountChecked
section
/-! # Reindexing an accepted private count into the absolute external report bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.TapeWord CellSparse DiagonalTallyCellReports

theorem word_eq_value (bank : ℕ → Bool) (xs : List ℕ) :
    CellSparse.word bank xs=value (xs.map bank) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases e : bank a <;> simp [CellSparse.word,value,e,ih]

/-- The native count operand of a passing cell counts the corresponding observed
ID at its absolute external addresses. The cell check itself uses private-bank indices. -/
theorem Frame.count_pair_checked (f : Frame) (g : Fin f.gadgets) (base : ℕ) (bank : ℕ → Bool)
    (D : Directory) (fields : D.reportedCounts=countFields base f.gadgets f.width)
    (obs : List (Bool × Option ℕ)) (valid : countsValid bank D.reportedCounts obs) :
    (f.countRow g (fun j => bank (base+g.val*f.width+j.val))).pair =
      (f.parameters+g.val,(obs.filterMap Prod.snd).count g.val) := by
  rw [fields] at valid
  let a : Fin (countFields base f.gadgets f.width).length := ⟨g.val,by simp⟩
  have hg := valid.2 a
  simp [a,word_eq_value,countFields,List.map_ofFn,Function.comp_def] at hg
  rw [f.count_pair,hg]

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyCubeSuffix
section
/-! # Building cube tally operands from the chosen ID array -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCubeSuffix

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM
open DiagonalTallyPacketEmit (written written_before written_at written_step)

/-- Dimensions and physical addresses of the append operation. -/
structure Frame where
  /-- Number of existing private-cell operands. -/
  prior : ℕ
  /-- Number of actual owned cube vertices. -/
  count : ℕ
  /-- Beginning of the five-word operand table. -/
  descriptors : ℕ
  /-- Actual output of the selected cube ID reader. -/
  ids : ℕ
  /-- Source word holding zero. -/
  zeroAddr : ℕ
  /-- Number of parameter coordinates before the gadget bank. -/
  parameters : ℕ

/-- Actual frame seeds supplied by the cell pass and packet-vertex pass. -/
def Frame.resident (f : Frame) (d : ℕ) (m : ℕ → ℕ) : Prop :=
  m (d+35)=f.prior ∧ m (d+46)=f.count ∧ m (d+44)=f.descriptors ∧
    m (d+71)=f.ids ∧ m (d+81)=f.zeroAddr ∧ m (d+95)=f.parameters

/-- Start of the cube suffix following all previously checked cell summaries. -/
def Frame.start (f : Frame) : ℕ := f.descriptors+5*f.prior

/-- Runtime descriptor fields. The frame word at slot 82 already contains the address
of a true literal word and is therefore a one-element reference vector. -/
def Frame.field (f : Frame) (d i : ℕ) : ℕ :=
  let k := i%5
  if k=0 then f.parameters else if k=1 then f.ids+i/5 else if k=2 then d+82 else if k=3 then d+83 else f.zeroAddr

/-- Complete suffix writes and final update of the dynamic operand count. -/
def Frame.image (f : Frame) (d : ℕ) (m : ℕ → ℕ) : ℕ → ℕ :=
  Function.update (written f.start (f.field d) m (5*f.count)) (d+35) (f.prior+f.count)

/-- Read the old count and public addresses, prepare the suffix cursor and directory
addresses, and compute the final count. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 3,.constant 4 5,
  readFrame 5 62 63 35,readFrame 6 62 63 46,readFrame 7 62 63 44,readFrame 8 62 63 71,
  readFrame 9 62 63 81,readFrame 10 62 63 95,.publicWord 11 0,.constant 12 82,
  .binary .add 11 11 12,.binary .add 12 11 1,.binary .mul 13 4 5,.binary .add 13 7 13,
  .copy 14 6,.binary .add 15 5 6,.copy 16 0]

/-- Write the five words for a single vertex, including a dynamic ID pointer and
the directory word serving as a one-element vector of literal-bit addresses. -/
def step : Code := .block [.binary .mul 19 4 16,.binary .add 20 13 19,.binary .add 18 8 16,
  .store 20 10,.binary .add 20 20 1,.store 20 18,.binary .add 20 20 1,.store 20 11,
  .binary .add 20 20 1,.store 20 12,.binary .add 20 20 1,.store 20 9,.binary .add 16 16 1]

/-- Write every cube operand and install the total cell-plus-cube record count. -/
def appendCubeOperands : Code := .block [setup,.whileLt 16 14 step,writeFrame 15 62 63 35]

private structure State (f : Frame) (d i : ℕ) (orig : ℕ → ℕ) (z : NatState) : Prop where
  z0 : z.reg 0=0
  z1 : z.reg 1=1
  z2 : z.reg 2=2
  z3 : z.reg 3=3
  z4 : z.reg 4=5
  ids : z.reg 8=f.ids
  zeroAddr : z.reg 9=f.zeroAddr
  parameters : z.reg 10=f.parameters
  oneRef : z.reg 11=d+82
  oneEnd : z.reg 12=d+83
  start : z.reg 13=f.start
  count : z.reg 14=f.count
  total : z.reg 15=f.prior+f.count
  cursor : z.reg 16=i
  mem : z.mem=written f.start (f.field d) orig (5*i)

variable {w : ℕ}

private theorem step_runs (f : Frame) (d : ℕ) (orig : ℕ → ℕ) (i : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (hi : i<f.count) (hroom : f.start+5*f.count<2^w) (hid : f.ids+f.count<2^w)
    (hs : State f d i orig (.ofWords s m)) :
    BoundedRun pub mac step s m step.slots (State f d (i+1) orig) := by
  let z := NatState.ofWords s m
  change State f d i orig z at hs
  have init := hs
  obtain ⟨z0,z1,z2,z3,z4,idb,zAddr,par,oRef,oEnd,start,count,total,cursor,mem⟩ := hs
  have safe : step.fixedSafe w (readings pub) z := by
    simp [step,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,addressOp,z1,z4,idb,start,cursor]
    omega
  apply (step.runFixed pub mac s m safe).mono le_rfl
  intro z' eq
  rw [eq]
  change State f d (i+1) orig (step.fixedEval (readings pub) z)
  constructor
  case cursor => simp [step,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,cursor,z1]
  case mem =>
    simp [step,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,z1,z4,idb,zAddr,par,
      oRef,oEnd,start,cursor,mem]
    rw [show 5*(i+1) = 5*i+1+1+1+1+1 by omega]
    conv_rhs => rw [← written_step,← written_step,← written_step,← written_step,← written_step]
    simp [Frame.field,Nat.mul_add_div (by decide : 0<5),Nat.add_assoc]
  all_goals
    rwa [Code.fixedEval_protected step _ z (show step.protects 16 = true by decide) _ (by decide)]

/-- Exact native assembly of the cube suffix. The preceding cell descriptors survive
when the frame and operand banks occupy disjoint intervals. -/
theorem appendCubeOperands_runs (f : Frame) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hr : f.resident (pub 0).val (readings m))
    (hdir : (pub 0).val+95<2^w) (hspace : f.start+5*f.count<2^w)
    (hids : f.ids+f.count<2^w) :
    ∃ es t mt, Runs pub mac appendCubeOperands s m es t mt ∧
      traceCost es ≤ setup.slots+f.count*(step.slots+1)+1+(writeFrame 15 62 63 35).slots ∧
      readings mt=f.image (pub 0).val (readings m) ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) := by
  obtain ⟨prior,count,desc,ids,zeroAddr,param⟩ := hr
  simp only [readings] at prior count desc ids zeroAddr param
  change f.descriptors+5*f.prior+5*f.count<2^w at hspace
  have hw : w≠0 := by rintro rfl; simp at hdir
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [setup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
      readings,Function.update,addressOpFits,addressOp,hw,prior,count,desc] at ⊢
    omega
  obtain ⟨a,t,ra,ha,ht⟩ := setup.runReadOnly pub mac m s safe
  have init : State f (pub 0).val 0 (readings m) (.ofWords t m) := by
    constructor
    case mem => funext j; simp [written,NatState.ofWords]
    all_goals
      change readings t _ = _
      rw [ht]
      simp (config := {decide := true}) [setup,readFrame,Code.block,Code.evalNat,readings,Function.update,addressOp,
        prior,count,desc,ids,zeroAddr,param,Frame.start]
  obtain ⟨b,u,mu,rb,hb,hu⟩ := run_counted_loop pub mac 16 14 step f.count step.slots
    (fun i => State f (pub 0).val i (readings m)) (fun _ _ h => ⟨h.cursor,h.count⟩)
    (fun i hi su mu h => step_runs f _ _ i pub mac su mu hi hspace hids h) 0 (by omega) t m init
  let z := NatState.ofWords u mu
  have endSafe : (writeFrame 15 62 63 35).fixedSafe w (readings pub) z := by
    simp [writeFrame,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,readings]; omega
  obtain ⟨c,y,my,rc,hc,hy⟩ := (writeFrame 15 62 63 35).runFixed pub mac u mu endSafe
  have run := ra.seq (rb.seq rc)
  refine ⟨_,_,_,run,?_,?_,DiagonalTallyRAM.ordinary_run (show DiagonalTallyRAM.ordinary appendCubeOperands = true by decide) run⟩
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+traceCost c) ≤ _
    simp only [Nat.sub_zero] at hb
    omega
  · have h := congrArg NatState.mem hy
    change readings my=((writeFrame 15 62 63 35).fixedEval (readings pub) z).mem at h
    rw [h]
    change State f (pub 0).val f.count (readings m) z at hu
    simp [writeFrame,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,Frame.image,
      hu.total,hu.mem,readings]

end DiagonalTallyCubeSuffix

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyCubeSuffixRead
section
/-! # Reading the physically assembled cube operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCubeSuffix

open VPVNP.BurstRAM RoutingISA DiagonalTallyPacketEmit DiagonalTallyMaterialize

/-- All source words and earlier cell descriptors outside the count update survive. -/
theorem Frame.image_before (f : Frame) (d : ℕ) (m : ℕ → ℕ) {a : ℕ}
    (ha : a<f.start) (hn : a≠d+35) : f.image d m a=m a := by
  rw [Frame.image,Function.update_of_ne hn,written_before _ _ _ ha]

/-- The actual five-word write for each vertex is readable in native memory. -/
theorem Frame.image_field (f : Frame) (d : ℕ) (m : ℕ → ℕ) (hdis : d+35<f.start)
    {i k : ℕ} (hi : i<f.count) (hk : k<5) :
    f.image d m (f.start+5*i+k) = f.field d (5*i+k) := by
  rw [Frame.image,Function.update_of_ne (by omega),Nat.add_assoc,written_at _ _ _ (by omega)]

/-- The compiled suffix reaches the genuine chosen ID and the designated true and
zero literal words at each owned vertex. -/
theorem Frame.packetOperand_resident {w : ℕ} (f : Frame) (d : ℕ) (m mt : Memory w)
    (out : readings mt=f.image d (readings m)) (i : ℕ) (hi : i<f.count)
    (hdir : d+95<f.start) (hids : f.ids+f.count≤f.start) (hz : f.zeroAddr<f.start)
    (trueAddr : ℕ) (ht : trueAddr<f.start)
    (hidframe : f.ids+i≠d+35) (hzframe : f.zeroAddr≠d+35) (htframe : trueAddr≠d+35)
    (hptr : (m (d+82)).val=trueAddr) (hzero : (m f.zeroAddr).val=0)
    (hone : (m trueAddr).val=1) :
    (packetOperand f.parameters (f.ids+i) f.zeroAddr (d+82) trueAddr (m (f.ids+i)).val).resident
      mt (f.start+5*i) := by
  have load (a : ℕ) (ha : a<f.start) (hn : a≠d+35) : (mt a).val=(m a).val := by
    change readings mt a=readings m a
    rw [out,f.image_before _ _ ha hn]
  have row (k : ℕ) (hk : k<5) :
      (mt (f.start+5*i+k)).val = f.field d (5*i+k) := by
    change readings mt (f.start+5*i+k) = _
    rw [out,f.image_field _ _ (by omega) hi hk]
  have hdr := row 0 (by decide)
  have a := row 1 (by decide)
  have b := row 2 (by decide)
  have c := row 3 (by decide)
  have e := row 4 (by decide)
  simp [Frame.field,Nat.mul_add_div (by decide : 0<5)] at hdr a b c e
  change (mt (f.start+5*i)).val=f.parameters ∧ (mt (f.start+5*i+1)).val=f.ids+i ∧
    (mt (f.ids+i)).val=(m (f.ids+i)).val ∧ (mt (f.start+5*i+2)).val=d+82 ∧
    (mt (f.start+5*i+3)).val=d+82+1 ∧ (mt (f.start+5*i+4)).val=f.zeroAddr ∧
    (mt f.zeroAddr).val=0 ∧ (mt (d+82)).val=trueAddr ∧ (mt trueAddr).val=1 ∧ True
  exact ⟨hdr,a,load (f.ids+i) (by omega) hidframe,b,c,e,(load _ hz hzframe).trans hzero,
    (load (d+82) (by omega) (by omega)).trans hptr,(load _ ht htframe).trans hone,trivial⟩

end DiagonalTallyCubeSuffix

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0327x0
section


-- SOURCE OAI.Computability.BorderVNP.PackedBottomReportSources
section
/-! # Source names and physical bytes in the bottom report directory

A weighted verifier vertex carries a parameter and a binary exponent position.
These two immutable names are stored in the opaque site's sidecar. The private
truth factor uses only the selected wire and the relative report lane. Placement
determines the compact absolute use-bit addresses after the site is delivered.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing CellSparse GridBoxes
open scoped Classical

/-- An original report label carrying two immutable source names. -/
def sourceTag (parameter place : ℕ) : Port := ⟨parameter,place,0⟩

/-- The private serialized sidecar, in the same order as the compact report records. -/
def positions (next : ℕ) (fs : List Factor) : List TallySidecar.Position :=
  (sidecar next fs).map (fun x => ⟨x.1.base,x.1.copyStride,x.2⟩)

/-- The actual packet stores one three-word sidecar position per designated unary row. -/
@[simp] theorem positions_length (next : ℕ) (fs : List Factor) :
    (positions next fs).length = count fs := by simp [positions]

/-- Ordered relative lane addresses of the real private sidecar. -/
theorem positions_ranks (next : ℕ) (fs : List Factor) :
    (positions next fs).map TallySidecar.Position.stagedReportRel = List.range' next (count fs) := by
  simpa only [positions,List.map_map,Function.comp_def] using sidecar_ranks next fs

/-- The names recovered from a physical private factor. -/
def factorTag : Factor → Option Port
  | .unary _ p => some p
  | _ => none

/-- Original labels survive the staging pass exactly in their stored source order. -/
theorem sidecar_tags (next : ℕ) (fs : List Factor) :
    (sidecar next fs).map Prod.fst = fs.filterMap factorTag := by
  induction fs generalizing next with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [sidecar,List.filterMap_cons,factorTag,ih]

/-- The source names actually serialized are those from the original unary entries. -/
theorem positions_labels (next : ℕ) (fs : List Factor) :
    (positions next fs).map (fun p => (p.parameter,p.place)) =
      (fs.filterMap factorTag).map (fun t => (t.base,t.copyStride)) := by
  rw [← sidecar_tags next]
  simp [positions,List.map_map,Function.comp_def]

/-- Word-level scan of the staged site's actual delivered bytes. -/
theorem received_position_words {description w : ℕ} (m : VPVNP.BurstRAM.Memory w)
    (slot H bodyCap orig : ℕ) (fs : List Factor)
    (hbox : (Packet.Source.boxBody (stage orig fs)).length ≤ bodyCap)
    (hsize : H+bodyCap+(TallySidecar.bits H (positions orig fs)).length ≤ description)
    (received : ∀ j : Fin description, (m (slot+j.val)).val =
      (Packet.Source.siteWithTally H bodyCap (stage orig fs) (TallySidecar.bits H (positions orig fs)) j).toNat) :
    DiagonalTallyBits.WordsAt m (slot+H+bodyCap) (TallySidecar.words H (positions orig fs)) :=
  TallySidecar.delivered_words m slot H bodyCap (stage orig fs) (positions orig fs) hbox hsize received

/-- Labels on the abstract local rule, before its incidence lanes are placed. -/
def ruleTag {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits} {v : N.Site} :
    Rule N v → Option Port
  | .truth _ => none
  | .unary _ p => some p

/-- Encoding actual fine-site rules at a cell preserves all and only the weighted tags. -/
theorem factorTag_rule {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → C) (c : C) {m n : ℕ} (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)
    (v : {v : N.Site // cell v = c}) (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val)))
    (r : Rule N v.val) :
    factorTag (ruleFactor N cell c edges ports v order r) = ruleTag r := by cases r <;> rfl

/-- The staged private sidecar of a real grid cell enumerates its actual unary sources
in the original site directory order; ordinary Boolean checks do not add entries. -/
theorem grid_labels {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → C) (c : C) {m n s : ℕ} (sites : N.Site ↪ Fin s)
    (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n) (rules : ∀ v : {v : N.Site // cell v = c}, Rule N v.val)
    (next : ℕ) :
    (positions next (factors N cell c sites edges ports rules)).map (fun p => (p.parameter,p.place)) =
      ((siteList N cell c sites).filterMap (fun v => ruleTag (rules v))).map (fun p => (p.base,p.copyStride)) := by
  rw [positions_labels]
  simp [factors,List.filterMap_map,factorTag_rule]

open VPVNP VPVNP.BooleanTranscript ParseBatch ParseBatchTrees ParseBatchVerifier

/-- A designated source contributes the correct name and place for the *rewired*
physical verifier, independently of the truth table at all ordinary sites. -/
theorem verifier_tag_at {X W J R : Type} [Fintype X] [Fintype W] [Fintype J] [CommSemiring R]
    {s : ℕ} (c : Circuit (X ⊕ W) s) (weighted : J → W) (weight : J → Bool → R)
    (parameter place : J → ℕ) (j : J) :
    ruleTag (verifierRule c weighted weight (fun k => sourceTag (parameter k) (place k))
      (BooleanLayout.weightSite c weighted j)) = some (sourceTag (parameter j) (place j)) := by
  have h : ∃ k, BooleanLayout.weightSite c weighted k = BooleanLayout.weightSite c weighted j := ⟨j,rfl⟩
  have he := (BooleanLayout.weightSite c weighted).injective h.choose_spec
  simp only [verifierRule,dite_eq_left h,ruleTag,he]

/-- An ordinary rewired verifier site never generates a weighted sidecar row. -/
theorem verifier_tag_other {X W J R : Type} [Fintype X] [Fintype W] [Fintype J] [CommSemiring R]
    {s : ℕ} (c : Circuit (X ⊕ W) s) (weighted : J → W) (weight : J → Bool → R)
    (tag : J → Port) (v : (BooleanLayout.layout c weighted).Site)
    (h : ¬ ∃ k, BooleanLayout.weightSite c weighted k = v) :
    ruleTag (verifierRule c weighted weight tag v) = none := by
  simp only [verifierRule,dite_eq_right h,ruleTag]

/-- In the original parse batch, the emitted private metadata uses the actual
grammar parameter of this weighted vertex and the integer index of its exponent bit. -/
theorem query_tag_at {m g n r : ℕ} (d : Fin n) (trees : VerifierNetwork.Frame (BatchPins m g n r d) Unit)
    (code : GrammarLabel (Fin m × Bool) (Fin g) n → ℕ) (j : WeightSites m g r d) :
    ruleTag (queryRule d trees (fun p k => sourceTag (code p) k)
      (BooleanLayout.weightSite (verifier d trees) weightedPin j)) =
      some (sourceTag (code j.1) j.2.val) := by
  have h : ∃ k : WeightSites m g r d, BooleanLayout.weightSite (verifier d trees) weightedPin k =
      BooleanLayout.weightSite (verifier d trees) weightedPin j := ⟨j,rfl⟩
  have he := (BooleanLayout.weightSite (verifier d trees) weightedPin).injective h.choose_spec
  simp only [queryRule,dite_eq_left h,ruleTag,he]

/-- Subdivision preserves each original sidecar tag; intermediate hop checks
never become listed sources. -/
theorem routed_tag {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (routes : N.WireRoutes)
    (original : ∀ v, Rule N v) (v : (N.subdivide routes).Site) :
    ruleTag (routedRule N routes original v) = v.elim (fun x => ruleTag (original x)) (fun _ => none) := by
  cases v with
  | inl v => cases h : original v <;> simp only [routedRule,h,ruleTag,Sum.elim_inl]
  | inr => rfl

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedReportWriter
section
/-! # Native writer for a bottom box's report bindings

The delivered sidecar lists three words for each weighted source. The third
word is its relative report lane. The writer binds that lane for all copies
to a consecutive interval of use guesses and pins the unused lanes to zero.
Its only stores go to the supplied output cursor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.Writer

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM CellSparse

/-- Consecutive scalar stores, advancing the packet cursor in register 28. -/
def push : List Reg → Code
  | [] => .nop
  | r :: rs => .seq (.store 28 r) (.seq (.binary .add 28 28 42) (push rs))

/-- The count and the loop's small constants. -/
def setup : Code := .block [.constant 40 0, .load 41 20, .constant 42 1,
  .constant 43 0, .constant 44 3]

/-- Read the third word of the current sidecar position and rebase its report lane. -/
def readLane : Code := .block [.binary .add 45 40 42, .binary .mul 45 45 44,
  .binary .add 45 20 45, .load 46 45, .binary .add 46 25 46]

/-- A tagged equality record, with both three-word ports in packet order. -/
def equalRegs : List Reg := [42,21,42,46,26,42,24,42,42]

/-- Advance to the next source and its block of use guesses. -/
def advance : Code := .block [.binary .add 24 24 21, .binary .add 29 29 42,
  .binary .add 40 40 42]

/-- Emit one equality for the entire bundle of copies. -/
def body : Code := .block [readLane, push equalRegs, advance]

/-- Rebase the unused suffix and measure its length. -/
def tailLane : Code := .block [.binary .sub 47 27 41, .binary .add 46 19 41,
  .binary .add 46 25 46]

/-- A tagged zero record with its three-word port. -/
def zeroRegs : List Reg := [43,21,47,46,26,42]

/-- Emit a single zero record. A zero-length suffix has a valid empty check. -/
def finish : Code := .block [tailLane,push zeroRegs,.binary .add 29 29 42]

/-- Fixed native report writer. The input pointer and all other caller registers
below 40 except the three output cursors are preserved. -/
def program : Code := .block [setup,.whileLt 40 41 body,finish]

/-- Chronological effect of consecutive scalar stores. -/
def write (m : ℕ → ℕ) (a : ℕ) : List ℕ → ℕ → ℕ
  | [] => m
  | x :: xs => write (Function.update m a x) (a+1) xs

/-- Concatenation of packet fragments is chronological composition of their stores. -/
theorem write_append (m : ℕ → ℕ) (a : ℕ) (xs ys : List ℕ) :
    write m a (xs++ys) = write (write m a xs) (a+xs.length) ys := by
  induction xs generalizing m a with
  | nil => simp [write]
  | cons x xs ih => simp only [List.cons_append,List.length_cons,write,ih]; congr 1; omega

/-- Words before and after the emitted packet survive every store. -/
theorem write_outside (m : ℕ → ℕ) (a : ℕ) (xs : List ℕ) (j : ℕ)
    (outside : j < a ∨ a+xs.length ≤ j) : write m a xs j = m j := by
  induction xs generalizing a m with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at outside
    rw [write, ih _ _ (by omega), Function.update_of_ne (by omega : j ≠ a)]

/-- Each output word equals the corresponding scalar in the packet. -/
theorem write_read (m : ℕ → ℕ) (a : ℕ) (xs : List ℕ) (i : Fin xs.length) :
    write m a xs (a+i) = xs[i] := by
  induction xs generalizing m a with
  | nil => exact i.elim0
  | cons x xs ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.val_zero,Nat.add_zero,write]
      rw [write_outside _ _ _ _ (Or.inl (by omega)),Function.update_self]
      rfl
    · simpa [write,Nat.add_assoc,Nat.add_comm 1] using ih (Function.update m a x) (a+1) k

theorem push_eval (pub : Arg → ℕ) (z : NatState) (rs : List Reg)
    (unit : z.reg 42 = 1) (fresh : 28 ∉ rs) :
    (push rs).fixedEval pub z =
      ⟨Function.update z.reg 28 (z.reg 28 + rs.length), write z.mem (z.reg 28) (rs.map z.reg)⟩ := by
  induction rs generalizing z with
  | nil => simp [push,Code.fixedEval,Code.evalNat,write,Function.update_eq_self]
  | cons r rs ih =>
    let u : NatState := ⟨Function.update z.reg 28 (z.reg 28+1),
      Function.update z.mem (z.reg 28) (z.reg r)⟩
    have htail : 28 ∉ rs := fun h => fresh (.tail _ h)
    have hu : u.reg 42 = 1 := by simpa [u] using unit
    have hmap : rs.map u.reg = rs.map z.reg := by
      apply List.map_congr_left
      intro v hv
      have hne : v ≠ (28 : Reg) := by rintro rfl; exact htail hv
      exact Function.update_of_ne hne ..
    have head : (push (r::rs)).fixedEval pub z = (push rs).fixedEval pub u := by
      simp [push,Code.fixedEval,Code.evalNat,addressOp,unit,u]
    rw [head,ih u hu htail,hmap]
    simp [u,write,Function.update_idem,Nat.add_assoc,Nat.add_comm 1]

theorem push_safe (pub : Arg → ℕ) (w : ℕ) (z : NatState) (rs : List Reg)
    (unit : z.reg 42 = 1) (fit : z.reg 28 + rs.length < 2^w) :
    (push rs).fixedSafe w pub z := by
  induction rs generalizing z with
  | nil => trivial
  | cons r rs ih =>
    let u : NatState := ⟨Function.update z.reg 28 (z.reg 28+1),
      Function.update z.mem (z.reg 28) (z.reg r)⟩
    have hu : u.reg 42 = 1 := by simpa [u] using unit
    have hf : u.reg 28 + rs.length < 2^w := by simpa [u,Nat.add_assoc,Nat.add_comm 1] using fit
    have tail := ih u hu hf
    simp only [push,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,
      unit,true_and]
    exact ⟨by simp only [List.length_cons] at fit; omega,tail⟩

/-- Input register values, before reading the sidecar's count. -/
structure Frame where
  /-- First staging lane in a one-copy box. -/
  orig : ℕ
  /-- Base of the decoded sidecar words. -/
  side : ℕ
  /-- Number of copies in the bottom bundle. -/
  copies : ℕ
  /-- First externally guessed use lane. -/
  useStart : ℕ
  /-- Base of the box inside the assignment bank. -/
  base : ℕ
  /-- Physical copy stride, including the reserved suffix. -/
  stride : ℕ
  /-- Reserved staging lanes per copy. -/
  cap : ℕ
  /-- First free output word. -/
  dst : ℕ
  /-- Number of records previously emitted. -/
  previousRows : ℕ

/-- The static ABI inputs held through all loop iterations. -/
def Frame.static (f : Frame) (z : NatState) : Prop :=
  z.reg 19 = f.orig ∧ z.reg 20 = f.side ∧ z.reg 21 = f.copies ∧
  z.reg 25 = f.base ∧ z.reg 26 = f.stride ∧ z.reg 27 = f.cap

/-- The frozen register interface at the start of the fragment. -/
def Frame.loaded (f : Frame) (z : NatState) : Prop :=
  f.static z ∧ z.reg 24 = f.useStart ∧ z.reg 28 = f.dst ∧ z.reg 29 = f.previousRows

/-- Sidecar input and supplemental output are disjoint, and all reached indices fit. -/
structure Frame.Fits (f : Frame) (w n : ℕ) (rel : ℕ → ℕ) : Prop where
  /-- Enough staging lanes for this site's weighted sources. -/
  count_le : n ≤ f.cap
  /-- The last sidecar word can be addressed. -/
  side_end : f.side+3*n < 2^w
  /-- The one-past-end output cursor can be represented. -/
  dst_end : f.dst+9*n+6 < 2^w
  /-- The record count after emitting all bindings and the padding record fits. -/
  count_end : f.previousRows+n+1 < 2^w
  /-- The compact use cursor after the last copy fits. -/
  use_end : f.useStart+n*f.copies < 2^w
  /-- The unused suffix starts at an address representable even when it is empty. -/
  padding_base : f.base+(f.orig+n) < 2^w
  /-- Every listed relative lane translates to a bank address. -/
  row_base : ∀ i < n, f.base+rel i < 2^w
  /-- Writing output cannot overwrite an unread sidecar word. -/
  disjoint : f.side+3*n < f.dst ∨ f.dst+9*n+6 ≤ f.side

/-- Equality tying a staged lane to the external guesses for all copies. -/
def Frame.equalRow (f : Frame) (i rel : ℕ) : Record :=
  .equal f.copies 1 (stagedPort f.base f.stride rel) (usePort (f.useStart+i*f.copies))

/-- Exactly one row pins the whole unused suffix. -/
def Frame.zeroRow (f : Frame) (n : ℕ) : Record :=
  .zero f.copies (f.cap-n) (stagedPort f.base f.stride (f.orig+n))

/-- Prefix of rows already emitted by the source scan. -/
def Frame.rows (f : Frame) (rel : ℕ → ℕ) : ℕ → List Record
  | 0 => []
  | i+1 => f.rows rel i ++ [f.equalRow i (rel i)]

/-- The prefix occupies exactly nine words per source regardless of the bundle multiplicity. -/
theorem Frame.rows_words_length (f : Frame) (rel : ℕ → ℕ) (n : ℕ) :
    ((f.rows rel n).flatMap Packet.record).length = 9*n := by
  induction n with
  | zero => simp [rows]
  | succ n ih => simp [rows,ih,equalRow,Packet.record,Packet.port,Nat.mul_succ]

/-- The fragment never touches the other caller registers in any successful run. -/
theorem program_keeps {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (run : Runs pub mac program s m es t mt)
    (r : Reg) (hr : r.val < 40) (h24 : r ≠ 24) (h28 : r ≠ 28) (h29 : r ≠ 29) : t r = s r := by
  have h : ∀ i : Reg, i.val < 40 → i ≠ 24 → i ≠ 28 → i ≠ 29 → program.keeps i = true := by decide
  exact run.keepsReg (h r hr h24 h28 h29)

end Packing.BottomReports.Writer

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0327x1
section


-- SOURCE OAI.Computability.BorderVNP.PackedReportWriterRun
section
/-! # Exact execution of the supplemental report-row writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.Writer

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM CellSparse


/-- The input count and relative lane words actually read from the decoded sidecar. -/
def Frame.input (f : Frame) (n : ℕ) (rel : ℕ → ℕ) (m : ℕ → ℕ) : Prop :=
  m f.side = n ∧ ∀ i < n, m (f.side+3*(i+1)) = rel i

structure Scan (f : Frame) (m₀ : ℕ → ℕ) (rel : ℕ → ℕ) (n i : ℕ) (z : NatState) : Prop where
  fixed : f.static z
  useLane : z.reg 24 = f.useStart+i*f.copies
  output : z.reg 28 = f.dst+9*i
  recordCount : z.reg 29 = f.previousRows+i
  index : z.reg 40 = i
  bound : z.reg 41 = n
  one : z.reg 42 = 1
  zero : z.reg 43 = 0
  three : z.reg 44 = 3
  image : z.mem = write m₀ f.dst ((f.rows rel i).flatMap Packet.record)

theorem initial (pub : Arg → ℕ) (f : Frame) (w n : ℕ) (rel : ℕ → ℕ)
    (fit : f.Fits w n rel) (z : NatState) (loaded : f.loaded z) (supplied : f.input n rel z.mem) :
    setup.fixedSafe w pub z ∧ Scan f z.mem rel n 0 (setup.fixedEval pub z) := by
  obtain ⟨⟨h19,h20,h21,h25,h26,h27⟩,h24,h28,h29⟩ := loaded
  have hd := fit.dst_end
  have hn := supplied.1
  have hw : w ≠ 0 := by rintro rfl; simp at hd
  constructor
  · simp [setup,Code.block,Code.fixedSafe,Code.safeReadOnly,hw]; omega
  · constructor <;>
      simp [Frame.static,setup,Code.block,Code.fixedEval,Code.evalNat,Function.update,
        h19,h20,h21,h25,h26,h27,h24,h28,h29,hn,Frame.rows,write]

private theorem iteration (pub : Arg → ℕ) (f : Frame) (w n : ℕ) (m₀ rel : ℕ → ℕ)
    (fit : f.Fits w n rel) (supplied : f.input n rel m₀) (i : ℕ) (hi : i < n)
    (z : NatState) (h : Scan f m₀ rel n i z) :
    body.fixedSafe w pub z ∧ Scan f m₀ rel n (i+1) (body.fixedEval pub z) := by
  obtain ⟨h19,h20,h21,h25,h26,h27⟩ := h.fixed
  have hsep : f.side+3*(i+1) < f.dst ∨
      f.dst+((f.rows rel i).flatMap Packet.record).length ≤ f.side+3*(i+1) := by
    rw [f.rows_words_length]
    rcases fit.disjoint with hdis | hdis <;> omega
  have hread : z.mem (f.side+3*(i+1)) = rel i := by
    rw [h.image,write_outside _ _ _ _ hsep]
    exact supplied.2 i hi
  have haddr := fit.side_end
  have hrow := fit.row_base i hi
  have hout := fit.dst_end
  have hcnt := fit.count_end
  have huse := fit.use_end
  have hmul : (i+1)*f.copies ≤ n*f.copies := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at hmul
  let a := readLane.fixedEval pub z
  have ar : a.reg = Function.update (Function.update z.reg 45 (f.side+3*(i+1))) 46 (f.base+rel i) := by
    simp [a,readLane,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update_idem,
      h.index,h.one,h.three,h20,h25,Nat.mul_comm (i+1) 3,hread]
  have am : a.mem = z.mem := rfl
  have au : a.reg 42 = 1 := by simp [ar,h.one]
  have ao : a.reg 28 = f.dst+9*i := by simp [ar,h.output]
  have aw : equalRegs.map a.reg = Packet.record (f.equalRow i (rel i)) := by
    simp [equalRegs,ar,h21,h26,h.one,h.useLane,Frame.equalRow,Packet.record,Packet.port,stagedPort,usePort]
  let b := (push equalRegs).fixedEval pub a
  have be : b = ⟨Function.update a.reg 28 (f.dst+9*i+9),
      write z.mem (f.dst+9*i) (Packet.record (f.equalRow i (rel i)))⟩ := by
    rw [show b = _ from push_eval pub a equalRegs au (by decide),aw,am,ao]
    rfl
  constructor
  · change readLane.fixedSafe w pub z ∧ (push equalRegs).fixedSafe w pub a ∧ advance.fixedSafe w pub b
    refine ⟨?_,push_safe pub w a equalRegs au (by rw [ao]; change _+9 < _; omega),?_⟩
    · simp [readLane,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,
        addressOp,Function.update,h.index,h.one,h.three,h20,h25,Nat.mul_comm (i+1) 3,hread]
      omega
    · simp [advance,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,
        addressOp,Function.update,be,ar,h.useLane,h21,h.recordCount,h.one,h.index]
      omega
  · change Scan f m₀ rel n (i+1) (advance.fixedEval pub b)
    constructor <;>
      simp [advance,Code.block,Code.fixedEval,Code.evalNat,addressOp,be,ar,Function.update,
        Frame.static,h19,h20,h21,h25,h26,h27,h.useLane,h.recordCount,h.index,h.bound,h.one,h.zero,
        h.three,Frame.rows,List.flatMap_append,write_append,f.rows_words_length,h.image,
        Nat.succ_mul,Nat.add_assoc]
    omega

/-- Observable registers and memory after writing the whole packet. -/
structure Frame.Result (f : Frame) (n : ℕ) (rel m₀ : ℕ → ℕ) (z : NatState) : Prop where
  /-- The use cursor advances by the number of sources times the bundle multiplicity. -/
  useLane : z.reg 24 = f.useStart+n*f.copies
  /-- Nine words per equality and six for the final zero record. -/
  output : z.reg 28 = f.dst+9*n+6
  /-- One binding for each listed position and one for the unused suffix. -/
  count : z.reg 29 = f.previousRows+n+1
  /-- The entire resulting word memory, including all addresses outside the packet. -/
  image : z.mem = write m₀ f.dst (((f.rows rel n)++[f.zeroRow n]).flatMap Packet.record)

private theorem finalStep (pub : Arg → ℕ) (f : Frame) (w n : ℕ) (m₀ rel : ℕ → ℕ)
    (fit : f.Fits w n rel) (z : NatState) (h : Scan f m₀ rel n n z) :
    finish.fixedSafe w pub z ∧ f.Result n rel m₀ (finish.fixedEval pub z) := by
  obtain ⟨h19,_,h21,h25,h26,h27⟩ := h.fixed
  let a := tailLane.fixedEval pub z
  have ar : a.reg = Function.update (Function.update z.reg 47 (f.cap-n)) 46 (f.base+(f.orig+n)) := by
    simp [a,tailLane,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update_idem,
      h19,h25,h27,h.bound]
  have am : a.mem = z.mem := rfl
  have au : a.reg 42 = 1 := by simp [ar,h.one]
  have ao : a.reg 28 = f.dst+9*n := by simp [ar,h.output]
  have aw : zeroRegs.map a.reg = Packet.record (f.zeroRow n) := by
    simp [zeroRegs,ar,h21,h26,h.zero,h.one,Frame.zeroRow,Packet.record,Packet.port,stagedPort]
  let b := (push zeroRegs).fixedEval pub a
  have be : b = ⟨Function.update a.reg 28 (f.dst+9*n+6),write z.mem (f.dst+9*n) (Packet.record (f.zeroRow n))⟩ := by
    rw [show b = _ from push_eval pub a zeroRegs au (by decide),aw,am,ao]
    rfl
  constructor
  · change tailLane.fixedSafe w pub z ∧ (push zeroRegs).fixedSafe w pub a ∧
      (Code.binary .add 29 29 42).fixedSafe w pub b
    refine ⟨?_,push_safe pub w a zeroRegs au (by rw [ao]; exact fit.dst_end),?_⟩
    · have hpad := fit.padding_base
      simp [tailLane,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,
        addressOp,Function.update,h19,h25,h27,h.bound,fit.count_le]; omega
    · simpa [Code.fixedSafe,Code.safeReadOnly,addressOpFits,be,ar,h.recordCount,h.one] using fit.count_end
  · change f.Result n rel m₀ ((Code.binary .add 29 29 42).fixedEval pub b)
    constructor <;> simp [Code.fixedEval,Code.evalNat,addressOp,Function.update,be,ar,h.useLane,
      h.recordCount,h.one,h.image,write_append,f.rows_words_length]

/-- Real word-machine run of the fixed writer, including the exact memory image
and cursor changes. The cost includes all probes, loop guards and the empty-source case. -/
theorem program_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : Frame) (n : ℕ) (rel : ℕ → ℕ)
    (loaded : f.loaded (.ofWords s m)) (fit : f.Fits w n rel) (supplied : f.input n rel (readings m)) :
    BoundedRun pub mac program s m (28*n+23) (f.Result n rel (readings m)) := by
  obtain ⟨hs,init⟩ := initial (readings pub) f w n rel fit (.ofWords s m) loaded supplied
  have run := (setup.runFixed pub mac s m hs).seq (fun u mu hu => by
    have h₀ : Scan f (readings m) rel n 0 (.ofWords u mu) := hu ▸ init
    have loop := run_counted_loop pub mac 40 41 body n body.slots (Scan f (readings m) rel n)
      (fun _ _ h => ⟨h.index,h.bound⟩) (fun i hi s' m' h => by
        obtain ⟨ha,hb⟩ := iteration (readings pub) f w n (readings m) rel fit supplied i hi (.ofWords s' m') h
        exact (body.runFixed pub mac s' m' ha).mono le_rfl (fun _ he => he ▸ hb))
      0 (Nat.zero_le _) u mu h₀
    exact loop.seq (fun v mv hv => by
      obtain ⟨ha,hb⟩ := finalStep (readings pub) f w n (readings m) rel fit (.ofWords v mv) hv
      exact (finish.runFixed pub mac v mv ha).mono le_rfl (fun _ he => he ▸ hb)))
  exact run.mono (by change 5+((n-0)*(27+1)+1+17) ≤ _; omega) (fun _ h => h)

/-- The native table has no private choices, signed corrections or burst charges. -/
theorem program_ordinary {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (h : Runs pub mac program s m es t mt) :
    ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0 :=
  DiagonalTallyRAM.ordinary_run (by decide) h

end Packing.BottomReports.Writer

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBundleCopy
section
/-! # Native copying of scalar bundle-directory sections -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket
open BottomReports.Writer (write write_outside)

/-- Copy one scalar and advance both physical addresses. -/
def copyStep : Code := .block [.load 53 50,.store 52 53,.binary .add 50 50 63,.binary .add 52 52 63]

/-- Copy the half-open sorted section, omitting its markers. -/
def copySection : Code := .whileLt 50 51 copyStep

/-- Only the two cursors and the scalar temporary are changed by the copy loop. -/
theorem copy_keeps {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (h : Runs pub mac copySection s m es t mt)
    (r : Reg) (h50 : r ≠ 50) (h52 : r ≠ 52) (h53 : r ≠ 53) : t r = s r := by
  exact h.keepsReg (by simp [copySection,copyStep,Code.block,Code.keeps,h50,h52,h53])

/-- Exact chronological word copy, including the guard on an empty range and
both possible orders of the two disjoint allocations. -/
theorem copy_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (a d : ℕ) (xs : List ℕ)
    (src : (s 50).val = a) (stop : (s 51).val = a+xs.length) (dst : (s 52).val = d)
    (one : (s 63).val = 1) (stored : WordsAt (readings m) a xs)
    (apart : a+xs.length ≤ d ∨ d+xs.length ≤ a) (fit : d+xs.length < 2^w) :
    BoundedRun pub mac copySection s m (5*xs.length+1) (fun z =>
      z.reg 50 = a+xs.length ∧ z.reg 52 = d+xs.length ∧ z.mem = write (readings m) d xs) := by
  induction xs generalizing a d s m with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at stop ⊢
    exact ⟨_,s,m,.whileDone (show ¬(s 50).val<(s 51).val by omega),le_rfl,src,dst,rfl⟩
  | cons x xs ih =>
    simp only [List.length_cons] at stop apart fit
    have hstop := (s 51).isLt
    have val : readings m a = x := by simpa using stored ⟨0,by simp⟩
    have safe : copyStep.fixedSafe w (readings pub) (.ofWords s m) := by
      simp [copyStep,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
        addressOpFits,NatState.ofWords,readings,Function.update,src,dst,one]; omega
    obtain ⟨es,t,mt,step,hc,hr⟩ := copyStep.runFixed pub mac s m safe
    have reg (i : Reg) := congrFun (congrArg NatState.reg hr) i
    have hm := congrArg NatState.mem hr
    have next : readings mt = Function.update (readings m) d x := by
      simpa [copyStep,Code.block,Code.fixedEval,Code.evalNat,Function.update,NatState.ofWords,
        src,dst,readings,show (m a).val=x from val] using hm
    have ha : (t 50).val = a+1 := by
      simpa [copyStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,
        Function.update,readings,src,one] using reg 50
    have hd : (t 52).val = d+1 := by
      simpa [copyStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,
        Function.update,readings,dst,one] using reg 52
    have hn : (t 51).val = a+1+xs.length := by
      simpa [copyStep,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,Function.update,
        readings,stop,Nat.add_assoc,Nat.add_comm 1] using reg 51
    have hu : (t 63).val = 1 := by
      simpa [copyStep,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,Function.update,readings,one]
        using reg 63
    have ht : WordsAt (readings mt) (a+1) xs := by
      intro i
      have := i.isLt
      rw [next,Function.update_of_ne (by rcases apart with h | h <;> omega : a+1+i.val ≠ d)]
      simpa [Nat.add_assoc,Nat.add_comm 1] using stored i.succ
    obtain ⟨fs,u,mu,tail,hf,us,ud,um⟩ := ih t mt (a+1) (d+1) ha hn hd hu ht
      (by rcases apart with h | h <;> omega) (by omega)
    refine ⟨_,u,mu,.whileStep (show (s 50).val < (s 51).val by omega) step tail,?_,?_,?_,?_⟩
    · change 1+traceCost (es++fs) ≤ 5*(xs.length+1)+1
      rw [show traceCost (es++fs) = traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
      change traceCost es ≤ 4 at hc
      omega
    · simpa [Nat.add_assoc,Nat.add_comm 1] using us
    · simpa [Nat.add_assoc,Nat.add_comm 1] using ud
    · rw [write,←next]; exact um

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRowsState
section
/-! # Register and memory specification for the three sparse input passes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Diagonal.ExternalSew.Fragments VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Each pass visits its source once, retaining the public order. -/
inductive Pass where
  | cable (side : Bool)
  | data

/-- Instruction sequence for processing one entry of the selected pass. -/
def Pass.step : Pass → Code
  | .cable side => cableStep side
  | .data => dataStep

/-- Register containing the upper bound of the selected traversal. -/
def Pass.boundReg : Pass → Reg
  | .cable _ => 7
  | .data => 9

/-- Number of source entries examined by this pass. -/
def Pass.count (l : Layout) : Pass → ℕ
  | .cable _ => l.host.count
  | .data => l.count

/-- Read a cable row on the selected side or a live data row at the given index. -/
def Pass.row (l : Layout) (m : ℕ → ℕ) : Pass → ℕ → Option Quad
  | .cable side => Diagonal.ExternalSew.Fragments.cable l.host m side
  | .data => l.liveRow m

/-- Stable configuration of the three loops. -/
def Layout.regValue (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 7
  | 6 => l.host.cables | 7 => l.host.count | 8 => l.deliveries | 9 => l.count
  | 10 => l.host.relative | 11 => l.host.cells | 12 => l.control | 13 => l.quads
  | 16 => l.supplied | _ => 0

/-- The registers used by the three passes hold their layout-specified initial values. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop :=
  ∀ j : Reg, j.val ≤ 13 ∨ j.val = 16 → z.reg j = l.regValue j.val

/-- Each input word used in later iterations retains its original value. -/
def Layout.Frozen (l : Layout) (before m : ℕ → ℕ) : Prop := ∀ a, l.Input a → m a = before a

/-- Exact register and full memory result of emitting an optional quadruple. -/
def StepResult (l : Layout) (m : ℕ → ℕ) (i used : ℕ) (o : Option Quad) (z : NatState) : Prop :=
  l.Ready z ∧ z.reg 15 = i+1 ∧ z.reg 14 = used+o.toList.length ∧
    z.mem = Packing.BottomReports.Writer.write m (l.quads+4*used) (o.toList.flatMap Quad.words)

set_option maxHeartbeats 2000000 in
/-- The fixed entry initializes its registers directly from the same memory
whose cable and data words the passes subsequently use. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout)
    (layout : l = Layout.fromFrame (readings pub 0) (readings m)) (fit : l.Fits w (readings m)) :
    BoundedRun pub mac setup r m setup.slots (fun z => l.Ready z ∧ z.reg 14 = 0 ∧ z.mem = readings m) := by
  subst l
  let l := Layout.fromFrame (readings pub 0) (readings m)
  have head : readings pub 0 + 92 < 2^w := fit.head
  have ctl : readings m (readings pub 0+92)+29 < 2^w := fit.control
  have rel : readings m (readings pub 0+87)+2*readings m (readings pub 0+7) < 2^w :=
    (Nat.le_add_right l.supplied l.cells).trans_lt fit.relativeEnd
  have fs (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 92) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z := readFrame_fixedSafe d f _ z w (by omega)
  have hw : w ≠ 0 := by rintro rfl; norm_num at head
  have safe : setup.fixedSafe w (readings pub) (.ofWords r m) := by
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,readFrame_fixedEval,NatState.ofWords,addressOpFits,addressOp,fs,hw]
    omega
  apply (setup.runFixed pub mac r m safe).mono le_rfl
  rintro z rfl
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rcases j with ⟨j,hj'⟩
    change j ≤ 13 ∨ j = 16 at hj
    rcases hj with h|rfl
    · interval_cases j <;> simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
        readFrame_fixedEval,Layout.regValue,Layout.fromFrame,Cube.HostScatter.Layout.fromFrame,
        NatState.ofWords,addressOp]
    · simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,readFrame_fixedEval,
        Layout.regValue,Layout.fromFrame,Layout.supplied,Cube.HostScatter.Layout.fromFrame,NatState.ofWords,addressOp]
  · simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,readFrame_fixedEval,NatState.ofWords]
  · simp [setup,Code.block,Code.fixedEval,readFrame_fixedEval,NatState.ofWords]

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRowsCable
section
/-! # Actual native transition for a sparse cable end -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Diagonal.ExternalSew.Fragments Cube.HostScatter VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private theorem keeps_ready (p : Pass) (j : Reg) (hj : j.val ≤ 13 ∨ j.val = 16) : p.step.keeps j = true := by
  revert j
  cases p with
  | cable side => cases side <;> decide
  | data => decide

/-- Preserve the fixed source registers and install the three verified scalar
and memory outputs of a straight-line step. -/
theorem run_step_of_eval {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (p : Pass) (i used : ℕ) (o : Option Quad)
    (ready : l.Ready (.ofWords r m))
    (safe : p.step.fixedSafe w (readings pub) (.ofWords r m))
    (ok : let z := p.step.fixedEval (readings pub) (.ofWords r m)
          z.reg 15 = i+1 ∧ z.reg 14 = used+o.toList.length ∧
          z.mem = Packing.BottomReports.Writer.write (readings m) (l.quads+4*used) (o.toList.flatMap Quad.words)) :
    BoundedRun pub mac p.step r m p.step.slots (StepResult l (readings m) i used o) := by
  obtain ⟨es,t,mt,run,ticks,eq⟩ := p.step.runFixed pub mac r m safe
  exact ⟨es,t,mt,run,ticks,fun j h => (congrArg Fin.val (run.keepsReg (keeps_ready p j h))).trans (ready j h),eq ▸ ok⟩

set_option maxHeartbeats 3000000 in
/-- Scan the actual three-word cable, skip padding and same-cell ends, and
append the addressed crossing interval for the selected endpoint. -/
theorem cable_step_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (before : ℕ → ℕ) (side : Bool) (i used : ℕ)
    (fit : l.Fits w before) (ready : l.Ready (.ofWords r m)) (freeze : l.Frozen before (readings m))
    (idx : readings r 15 = i) (cnt : readings r 14 = used) (hi : i < l.host.count)
    (room : used < 2*l.host.count+l.count) :
    BoundedRun pub mac (cableStep side) r m (cableStep side).slots
      (StepResult l (readings m) i used (cable l.host before side i)) := by
  have hreg (j : Reg) (hj : j.val ≤ 13 ∨ j.val = 16) : readings r j = l.regValue j.val := ready j hj
  have tri (j : ℕ) (hj : j < 3) : readings m (l.host.cables+3*i+j) = before (l.host.cables+3*i+j) :=
    freeze _ (Or.inl ⟨by omega,by omega⟩)
  have t0 := tri 0 (by decide)
  have t1 := tri 1 (by decide)
  have t2 := tri 2 (by decide)
  simp only [Nat.add_zero] at t0
  have ends := fit.cableEnd
  have capacity := fit.quadEnd
  by_cases same : before (l.host.cables+3*i) = before (l.host.cables+3*i+1)
  · apply run_step_of_eval pub mac r m l (.cable side) i used _ ready
    · simp (config := {decide := true}) [Pass.step,cableStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,NatState.ofWords,addressOpFits,addressOp,hreg,Layout.regValue,idx,t0,t1,same]
      omega
    · simp (config := {decide := true}) [Pass.step,cableStep,Code.block,Code.fixedEval,Code.evalNat,
        NatState.ofWords,addressOp,hreg,Layout.regValue,idx,cnt,t0,t1,same,cable,Cube.HostScatter.Layout.cell,
        Packing.BottomReports.Writer.write]
  by_cases zero : before (l.host.cables+3*i+2) = 0
  · apply run_step_of_eval pub mac r m l (.cable side) i used _ ready
    · simp (config := {decide := true}) [Pass.step,cableStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,NatState.ofWords,addressOpFits,addressOp,hreg,Layout.regValue,idx,t0,t1,t2,same,zero]
      omega
    · simp (config := {decide := true}) [Pass.step,cableStep,Code.block,Code.fixedEval,Code.evalNat,
        NatState.ofWords,addressOp,hreg,Layout.regValue,idx,cnt,t0,t1,t2,same,zero,cable,
        Cube.HostScatter.Layout.cell,Cube.HostScatter.Layout.width,Packing.BottomReports.Writer.write]
  have cFit := fit.cableCell i hi side zero (by simpa [Cube.HostScatter.Layout.cell] using same)
  have sFit := fit.cableSource i hi side zero (by simpa [Cube.HostScatter.Layout.cell] using same)
  have relFit := fit.relativeEnd
  have bankFit := fit.cellEnd
  have offs := freeze (l.host.relative+2*i+side.toNat) (Or.inr (Or.inr (Or.inl ⟨by omega,by
    dsimp [Layout.supplied]; cases side <;> simp <;> omega⟩)))
  let cell := l.host.cell before i side
  have absBase := freeze (l.host.cells+2*cell+1) (Or.inr (Or.inr (Or.inr ⟨by omega,by change cell < l.cells at cFit; omega⟩)))
  dsimp only [cell] at absBase
  dsimp only [Layout.supplied] at relFit
  cases side <;> simp [Cube.HostScatter.Layout.cell,Cube.HostScatter.Layout.dest] at cFit sFit offs absBase <;>
    apply run_step_of_eval pub mac r m l (.cable _) i used _ ready
  all_goals first
    | simp (config := {decide := true}) [Pass.step,cableStep,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
        Code.evalNat,NatState.ofWords,addressOpFits,addressOp,hreg,Layout.regValue,idx,cnt,t0,t1,t2,same,zero,
        offs,absBase,appendQuad]
      omega
    | simp (config := {decide := true}) [Pass.step,cableStep,Code.block,Code.fixedEval,Code.evalNat,
        NatState.ofWords,addressOp,hreg,Layout.regValue,idx,cnt,t0,t1,t2,same,zero,offs,absBase,appendQuad,cable,
        Cube.HostScatter.Layout.cell,Cube.HostScatter.Layout.width,Cube.HostScatter.Layout.dest,
        Quad.words,Packing.BottomReports.Writer.write]

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRowsPass
section
/-! # Iterating one stable pass of the native sparse fragment row writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Diagonal.ExternalSew.Fragments VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open Packing.BottomReports.Writer (write write_append write_outside)

/-- Source rows accepted by the first `i` iterations of a single pass. -/
def Pass.rows (l : Layout) (before : ℕ → ℕ) (p : Pass) (i : ℕ) : List Quad :=
  (List.range i).filterMap (p.row l before)

@[simp] theorem Pass.rows_zero (l : Layout) (before : ℕ → ℕ) (p : Pass) : p.rows l before 0 = [] := rfl

theorem Pass.rows_succ (l : Layout) (before : ℕ → ℕ) (p : Pass) (i : ℕ) :
    p.rows l before (i+1) = p.rows l before i ++ (p.row l before i).toList := by
  simp [rows,List.range_succ]
  cases h : p.row l before i <;> simp [h]

theorem Pass.rows_length (l : Layout) (before : ℕ → ℕ) (p : Pass) (i : ℕ) :
    (p.rows l before i).length ≤ i := by simpa [rows] using
      (List.length_filterMap_le (f := p.row l before) (l := List.range i))

/-- Each accepted row occupies exactly four consecutive scalar words. -/
theorem quadWords_length (qs : List Quad) : (qs.flatMap Quad.words).length=4*qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [Quad.words,ih,Nat.mul_succ]

/-- Exact cumulative register and memory state after any prefix of the three scans. -/
def Layout.Emitted (l : Layout) (before : ℕ → ℕ) (qs : List Quad) (z : NatState) : Prop :=
  l.Ready z ∧ z.reg 14=qs.length ∧ z.mem=write before l.quads (qs.flatMap Quad.words)

private theorem frozen_of_emitted {l : Layout} {before : ℕ → ℕ} {qs : List Quad} {z : NatState}
    {w : ℕ} (fit : l.Fits w before) (cap : qs.length ≤ 2*l.host.count+l.count)
    (h : l.Emitted before qs z) : l.Frozen before z.mem := by
  intro a ha
  rw [h.2.2]
  apply write_outside
  rw [quadWords_length]
  rcases fit.outside a ha with h | h <;> omega

/-- Run the actual finite loop from an already emitted prefix. At each iteration the
complete memory image protects the original input rows and supplies the next free slot. -/
theorem pass_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (before : ℕ → ℕ) (p : Pass) (prior : List Quad)
    (fit : l.Fits w before) (start : l.Emitted before prior (.ofWords r m))
    (room : prior.length+p.count l ≤ 2*l.host.count+l.count)
    (one : ∀ (t : Bank w) (mt : Memory w) (i used : ℕ), l.Ready (.ofWords t mt) →
      l.Frozen before (readings mt) → readings t 15=i → readings t 14=used → i<p.count l →
      used<2*l.host.count+l.count → BoundedRun pub mac p.step t mt p.step.slots
        (StepResult l (readings mt) i used (p.row l before i))) :
    BoundedRun pub mac (FragmentBucket.forEach 15 p.boundReg p.step) r m (2+p.count l*(p.step.slots+1))
      (l.Emitted before (prior++p.rows l before (p.count l))) := by
  let Q := fun i => prior++p.rows l before i
  let I := fun i (z : NatState) => l.Emitted before (Q i) z ∧ z.reg 15=i
  apply (FragmentBucket.forEach_run pub mac 15 p.boundReg p.step (p.count l) p.step.slots I r m ?_ ?_ ?_).mono
    le_rfl (fun _ h => h.1)
  · obtain ⟨ready,used,mem⟩ := start
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro j hj
      have ne : j≠15 := by intro eq; subst j; norm_num at hj
      simpa [Code.fixedEval,Code.evalNat,Function.update,ne] using ready j hj
    · simpa [Q,Code.fixedEval,Code.evalNat,Function.update] using used
    · simpa [Q,Code.fixedEval] using mem
    · simp [Code.fixedEval,Code.evalNat]
  · rintro i z ⟨⟨ready,_,_⟩,idx⟩
    exact ⟨idx,by cases p with
      | cable _ => exact ready 7 (by decide)
      | data => exact ready 9 (by decide)⟩
  · rintro i t mt ⟨old,idx⟩
    have hl := p.rows_length l before i.val
    have hi := i.isLt
    have count : (Q i.val).length<2*l.host.count+l.count := by simp only [Q,List.length_append]; omega
    have frozen := frozen_of_emitted fit count.le old
    have step := one t mt i.val _ old.1 frozen idx old.2.1 hi count
    apply step.mono le_rfl
    rintro z ⟨ready,next,used,mem⟩
    have qs : Q (i.val+1) = Q i.val ++ (p.row l before i.val).toList := by
      simp [Q,Pass.rows_succ,List.append_assoc]
    refine ⟨⟨ready,by rwa [qs,List.length_append],?_⟩,next⟩
    have old_mem : readings mt = write before l.quads ((Q i.val).flatMap Quad.words) := old.2.2
    rw [mem,old_mem,qs]
    conv_rhs => rw [List.flatMap_append,write_append,quadWords_length]

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRowsStep
section
/-! # Native transition for each actual populated delivery or cable -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Diagonal.ExternalSew.Fragments VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

set_option maxHeartbeats 3000000 in
/-- Emit one positive interval precisely when its row points into the supplied
bank. Private-description deliveries are skipped at their actual offset. -/
theorem data_step_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (before : ℕ → ℕ) (i used : ℕ)
    (fit : l.Fits w before) (ready : l.Ready (.ofWords r m)) (freeze : l.Frozen before (readings m))
    (idx : readings r 15 = i) (cnt : readings r 14 = used) (hi : i < l.count)
    (room : used < 2*l.host.count+l.count) :
    BoundedRun pub mac dataStep r m dataStep.slots
      (StepResult l (readings m) i used (l.liveRow before i)) := by
  have hreg (j : Reg) (hj : j.val ≤ 13 ∨ j.val = 16) : readings r j = l.regValue j.val := ready j hj
  have atRow (j : ℕ) (hj : j < 7) : readings m (l.deliveries+7*i+j) = before (l.deliveries+7*i+j) :=
    freeze _ (Or.inr (Or.inl ⟨by omega,by omega⟩))
  have t4 := atRow 4 (by decide)
  have t5 := atRow 5 (by decide)
  have t6 := atRow 6 (by decide)
  have cFit : before (l.deliveries+7*i+4) < l.cells := fit.dataCell i hi
  have supplied := freeze (l.supplied+before (l.deliveries+7*i+4)) (Or.inr (Or.inr (Or.inl ⟨by
    dsimp [Layout.supplied]; omega,by omega⟩)))
  have absBase := freeze (l.host.cells+2*before (l.deliveries+7*i+4)+1) (Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩)))
  have ends := fit.dataEnd
  have capacity := fit.quadEnd
  have supEnd := fit.relativeEnd
  have bankEnd := fit.cellEnd
  by_cases small : before (l.deliveries+7*i+5) < before (l.supplied+before (l.deliveries+7*i+4))
  · by_cases zero : before (l.deliveries+7*i+6) = 0
    · apply run_step_of_eval pub mac r m l .data i used _ ready
      · simp (config := {decide := true}) [Pass.step,dataStep,Code.block,Code.fixedSafe,Code.fixedEval,
          Code.safeReadOnly,Code.evalNat,NatState.ofWords,addressOpFits,addressOp,hreg,Layout.regValue,idx,t4,t5,t6,supplied,small,zero]
        omega
      · simp (config := {decide := true}) [Pass.step,dataStep,Code.block,Code.fixedEval,Code.evalNat,
          NatState.ofWords,addressOp,hreg,Layout.regValue,idx,cnt,t4,t5,t6,supplied,small,zero,
          Layout.liveRow,live,Layout.row,Packing.BottomReports.Writer.write]
    have pos : 0 < before (l.deliveries+7*i+6) := Nat.pos_of_ne_zero zero
    let q : Quad := ⟨before (l.deliveries+7*i+4),before (l.deliveries+7*i+5),
      before (l.host.cells+2*before (l.deliveries+7*i+4)+1)+before (l.deliveries+7*i+5),
      before (l.deliveries+7*i+6)⟩
    have src := fit.dataSource i hi q (by simp [q,Layout.liveRow,live,Layout.row,small,pos])
    dsimp only [q] at src
    apply run_step_of_eval pub mac r m l .data i used _ ready
    · simp (config := {decide := true}) [Pass.step,dataStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,NatState.ofWords,addressOpFits,addressOp,hreg,Layout.regValue,idx,cnt,
        t4,t5,t6,supplied,small,zero,absBase,appendQuad]
      omega
    · simp (config := {decide := true}) [Pass.step,dataStep,Code.block,Code.fixedEval,Code.evalNat,
        NatState.ofWords,addressOp,hreg,Layout.regValue,idx,cnt,t4,t5,t6,supplied,small,zero,pos,absBase,
        appendQuad,Layout.liveRow,live,Layout.row,Quad.words,Packing.BottomReports.Writer.write]
  · apply run_step_of_eval pub mac r m l .data i used _ ready
    · simp (config := {decide := true}) [Pass.step,dataStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,NatState.ofWords,addressOpFits,addressOp,hreg,Layout.regValue,idx,t4,t5,supplied,small]
      omega
    · simp (config := {decide := true}) [Pass.step,dataStep,Code.block,Code.fixedEval,Code.evalNat,
        NatState.ofWords,addressOp,hreg,Layout.regValue,idx,cnt,t4,t5,supplied,small,Layout.liveRow,
        live,Layout.row,Packing.BottomReports.Writer.write]

/-- One verified iteration of any of the three fixed native passes. -/
theorem step_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (before : ℕ → ℕ) (p : Pass) (i used : ℕ)
    (fit : l.Fits w before) (ready : l.Ready (.ofWords r m)) (freeze : l.Frozen before (readings m))
    (idx : readings r 15 = i) (cnt : readings r 14 = used) (hi : i < p.count l)
    (room : used < 2*l.host.count+l.count) :
    BoundedRun pub mac p.step r m p.step.slots (StepResult l (readings m) i used (p.row l before i)) := by
  cases p with
  | cable side => exact cable_step_run pub mac r m l before side i used fit ready freeze idx cnt hi room
  | data => exact data_step_run pub mac r m l before i used fit ready freeze idx cnt hi room

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRowsProgram
section
/-! # The complete native sparse external fragment directory producer

The three scans run in source-endpoint, destination-endpoint, and data-delivery
order. Word 29 of the indirect control table publishes the resulting row count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Diagonal.ExternalSew.Fragments VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open Packing.BottomReports.Writer (write write_read)

/-- Chronological quadruple stores followed by the published occupied row count. -/
def Layout.image (l : Layout) (m : ℕ → ℕ) : ℕ → ℕ :=
  Function.update (write m l.quads ((l.stream m).flatMap Quad.words)) (l.control+29) (l.stream m).length

@[simp] theorem Layout.image_count (l : Layout) (m : ℕ → ℕ) :
    l.image m (l.control+29)=(l.stream m).length := Function.update_self ..

/-- Every scalar of every live quadruple survives the publication of the count. -/
theorem Layout.image_quads (l : Layout) (m : ℕ → ℕ) {w : ℕ} (fit : l.Fits w m) :
    CellPacket.WordsAt (l.image m) l.quads ((l.stream m).flatMap Quad.words) := by
  intro i
  have len : (l.stream m).length ≤ 2*l.host.count+l.count := by
    simpa [Layout.stream] using stream_length l.host m (fun c => m (l.supplied+c)) ((List.range l.count).map (l.row m))
  have bound := i.isLt.trans_le (quadWords_length (l.stream m)).le
  have ne : l.quads+i.val ≠ l.control+29 := by rcases fit.controlOutside with h|h <;> omega
  rw [Layout.image,Function.update_of_ne ne]
  exact write_read _ _ _ i

private theorem finish_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before)
    (ready : l.Emitted before (l.stream before) (.ofWords s m)) :
    BoundedRun pub mac finish s m finish.slots (fun z => z.mem=l.image before) := by
  let z := NatState.ofWords s m
  have ctl : z.reg 12=l.control := ready.1 _ (by decide)
  have used : z.reg 14=(l.stream before).length := ready.2.1
  have mem : z.mem=write before l.quads ((l.stream before).flatMap Quad.words) := ready.2.2
  have hc := fit.control
  have safe : finish.fixedSafe w (readings pub) z := by
    simp [finish,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,Code.safeReadOnly,addressOpFits,ctl]
    omega
  apply (finish.runFixed pub mac s m safe).mono le_rfl
  rintro _ rfl
  change (finish.fixedEval (readings pub) z).mem=_
  simp [finish,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update,ctl,used,mem,Layout.image]

/-- All three native passes produce the specified stable stream, using at most
256 ticks per potential input row including fixed setup and publication. -/
theorem program_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout)
    (layout : l=Layout.fromFrame (readings pub 0) (readings m)) (fit : l.Fits w (readings m)) :
    BoundedRun pub mac program s m (256*(2*l.host.count+l.count+1)) (fun z => z.mem=l.image (readings m)) := by
  let before := readings m
  let a := Pass.cable false
  let b := Pass.cable true
  let d := Pass.data
  let qs := a.rows l before l.host.count
  let rs := b.rows l before l.host.count
  have aSize : qs.length≤l.host.count := a.rows_length l before l.host.count
  have bSize : rs.length≤l.host.count := b.rows_length l before l.host.count
  have complete : (qs++rs)++d.rows l before l.count=l.stream before := by
    simp [qs,rs,a,b,d,Pass.rows,Pass.row,Layout.stream,stream,List.filterMap_map]
    rfl
  have pass (p : Pass) (prior : List Quad) (r : Bank w) (mr : Memory w)
      (input : l.Emitted before prior (.ofWords r mr)) (room : prior.length+p.count l≤2*l.host.count+l.count) :=
    pass_run pub mac r mr l before p prior fit input room
      (fun t mt i used h₁ h₂ h₃ h₄ h₅ h₆ => step_run pub mac t mt l before p i used fit h₁ h₂ h₃ h₄ h₅ h₆)
  have start := setup_run pub mac s m l layout fit
  have first (r : Bank w) (mr : Memory w) (input : l.Emitted before [] (.ofWords r mr)) :
      BoundedRun pub mac (FragmentBucket.forEach 15 7 (cableStep false)) r mr (2+l.host.count*((cableStep false).slots+1))
        (l.Emitted before qs) := by
    simpa [a,qs,Pass.count,Pass.boundReg,Pass.step] using pass a [] r mr input (by change 0+l.host.count≤_; omega)
  have whole := start.seq fun r mr hr =>
    (first r mr hr).seq fun t mt ht =>
      (pass b qs t mt ht (by change qs.length+l.host.count≤_; omega)).seq fun u mu hu =>
        (pass d (qs++rs) u mu hu (by change (qs++rs).length+l.count≤_; simp only [List.length_append]; omega)).seq
          fun v mv hv => finish_run pub mac v mv l before fit (complete ▸ hv)
  apply whole.mono _ (fun _ h => h)
  change setup.slots + ((2+l.host.count*((cableStep false).slots+1)) +
    ((2+l.host.count*((cableStep true).slots+1)) + ((2+l.count*(dataStep.slots+1))+finish.slots))) ≤ _
  have hs : setup.slots≤200 := by decide
  have ha : (cableStep false).slots+1≤256 := by decide
  have hb : (cableStep true).slots+1≤256 := by decide
  have hd : dataStep.slots+1≤256 := by decide
  have hf : finish.slots≤20 := by decide
  have h₁ := Nat.mul_le_mul_left l.host.count ha
  have h₂ := Nat.mul_le_mul_left l.host.count hb
  have h₃ := Nat.mul_le_mul_left l.count hd
  omega

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRowsBucketInput
section
/-! # The native fragment producer supplies the counting sort's tagged input

The bucket pass reads the cell tag and three payload scalars directly from
the published quadruple array. Each accepted tag names a genuine cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Diagonal.ExternalSew.Fragments

private theorem cable_cell_lt {l : Layout} {w : ℕ} {m : ℕ → ℕ} (fit : l.Fits w m)
    {i : ℕ} (hi : i<l.host.count) (side : Bool) {q : Quad} (eq : cable l.host m side i=some q) :
    q.cell<l.cells := by
  unfold cable at eq
  split at eq
  · contradiction
  · rename_i h
    obtain ⟨cross,wide⟩ := not_or.mp h
    cases eq
    exact fit.cableCell i hi side wide cross

/-- Every accepted source row carries an in-range destination cell. -/
theorem Layout.stream_cell {l : Layout} {w : ℕ} {m : ℕ → ℕ} (fit : l.Fits w m)
    {q : Quad} (mem : q ∈ l.stream m) : q.cell<l.cells := by
  simp only [Layout.stream,Diagonal.ExternalSew.Fragments.stream,List.mem_append,List.mem_filterMap] at mem
  rcases mem with (⟨i,hi,eq⟩|⟨i,hi,eq⟩)|⟨r,hr,eq⟩
  · exact cable_cell_lt fit (List.mem_range.mp hi) false eq
  · exact cable_cell_lt fit (List.mem_range.mp hi) true eq
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    unfold live at eq
    split at eq
    · cases eq
      exact fit.dataCell i (List.mem_range.mp hi)
    · contradiction

/-- Address a whole quadruple by its row ordinal in the flat scalar array. -/
theorem quad_at (m : ℕ → ℕ) (base : ℕ) (qs : List Quad)
    (rows : CellPacket.WordsAt m base (qs.flatMap Quad.words)) (i : Fin qs.length) :
    CellPacket.WordsAt m (base+4*i.val) qs[i.val].words := by
  induction qs generalizing base with
  | nil => exact i.elim0
  | cons q qs ih =>
    change CellPacket.WordsAt m base (q.words++qs.flatMap Quad.words) at rows
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa using rows.left
    · have tail := ih (base+q.words.length) rows.right k
      simpa [Quad.words,Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using tail

/-- Exact payload consumed by the native bucketer in its three field positions. -/
def fieldValue (q : Quad) (j : Fin 3) : ℕ := q.words[1+j.val]'(by simp [Quad.words]; omega)

/-- The source row of the stream at an ordinal of the published bucket array. -/
def Layout.bucketRow (l : Layout) (m : ℕ → ℕ) (b : FragmentBucket.Layout)
    (count : b.rows=(l.stream m).length) (i : Fin b.rows) : Quad := (l.stream m)[(i.cast count).val]

/-- In-range tagged cell of the actual stream row used in the bucket scan. -/
def Layout.bucketTag {l : Layout} {m : ℕ → ℕ} {w : ℕ} (fit : l.Fits w m)
    (b : FragmentBucket.Layout) (count : b.rows=(l.stream m).length) (cells : b.cells=l.cells)
    (i : Fin b.rows) : Fin b.cells :=
  ⟨(l.bucketRow m b count i).cell,cells ▸ Layout.stream_cell fit (List.getElem_mem _)⟩

/-- After the fragment producer, the actual quadruple bank satisfies the typed bucket
program's complete input contract, including when no row survived the scans. -/
theorem Layout.bucket_input {l : Layout} {m : ℕ → ℕ} {w : ℕ} (fit : l.Fits w m)
    (b : FragmentBucket.Layout) (base : b.quads=l.quads) (count : b.rows=(l.stream m).length)
    (cells : b.cells=l.cells) :
    b.Input (l.bucketTag fit b count cells) (fun i => fieldValue (l.bucketRow m b count i)) (l.image m) := by
  have row (i : Fin b.rows) : CellPacket.WordsAt (l.image m) (b.quads+4*i.val) (l.bucketRow m b count i).words :=
    base ▸ quad_at _ _ _ (l.image_quads m fit) (i.cast count)
  constructor
  · intro i
    simpa [Layout.bucketTag,Quad.words] using row i ⟨0,by simp [Quad.words]⟩
  · intro i j
    simpa only [fieldValue,Nat.add_assoc] using row i ⟨1+j.val,by simp [Quad.words]; omega⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedReportWriterDecoded
section
/-! # Report rows emitted from the physically decoded site sidecar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.Writer

open RoutingISA VPVNP.BurstRAM VPVNP.TapeWord TallySidecar DiagonalTallyBits

private theorem relative_field (ps : List Position) (i : ℕ) :
    (ps.flatMap Position.fields)[3*i+2]? = (ps[i]?).map Position.stagedReportRel := by
  induction ps generalizing i with
  | nil => simp
  | cons p ps ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simpa [Position.fields,Nat.mul_succ,Nat.add_assoc] using ih i

theorem decoded_field {w : ℕ} (m : Memory w) (d H : ℕ) (ps : List Position)
    (hw : H ≤ w) (valid : TallySidecar.Fits H ps) (j : ℕ) (hj : j < (fields ps).length) :
    (outputMemory m d (words H ps) (d+j)).val = (fields ps)[j] := by
  have hi : j < (words H ps).length := by simpa [words] using hj
  have hs : (words H ps)[j].length ≤ w := by simpa [words] using hw
  rw [outputMemory_word_val _ _ _ j hi hs]
  have he := congrArg (fun (xs : List ℕ) => xs[j]?) (words_values H ps valid)
  simpa only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
    Option.map_some,Option.some.injEq] using he

/-- The memory image returned by the native sidecar decoder supplies the header and
the third word of every position, including when the list is empty. -/
theorem Frame.input_decoded {w : ℕ} (f : Frame) (m : Memory w) (H : ℕ) (ps : List Position)
    (hw : H ≤ w) (valid : TallySidecar.Fits H ps) (rel : ℕ → ℕ)
    (rows : ∀ i (hi : i < ps.length), rel i = ps[i].stagedReportRel) :
    f.input ps.length rel (readings (outputMemory m f.side (words H ps))) := by
  constructor
  · have he := decoded_field m f.side H ps hw valid 0 (by simp [fields])
    simpa [readings,fields] using he
  · intro i hi
    have hj : 3*(i+1) < (fields ps).length := by rw [fields_length]; omega
    rw [readings,decoded_field m f.side H ps hw valid _ hj,rows i hi]
    have he := relative_field ps i
    have hfield : (fields ps)[3*(i+1)]? = some ps[i].stagedReportRel := by
      rw [show 3*(i+1) = (3*i+2)+1 by omega]
      simpa [fields,List.getElem?_eq_getElem hi] using he
    simpa [List.getElem?_eq_getElem hj] using hfield

/-- Decode the actual count and position triples, then append the corresponding
sparse equality and zero records. Only the two explicitly allocated output regions
change. Each step is a native probe, arithmetic instruction or loop guard. -/
theorem decode_write_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : Frame) (p H : ℕ) (ps : List Position) (rel : ℕ → ℕ)
    (loaded : f.loaded (.ofWords s m)) (fit : f.Fits w ps.length rel)
    (hp : (s 16).val = p) (hh : (s 17).val = H) (hw : H ≤ w)
    (rawRoom : p+(1+3*ps.length)*H < 2^w) (sideRoom : f.side+(1+3*ps.length) < 2^w)
    (separate : p+(1+3*ps.length)*H ≤ f.side ∨ f.side+(1+3*ps.length) ≤ p)
    (valid : TallySidecar.Fits H ps) (raw : WordsAt m p (words H ps))
    (rows : ∀ i (hi : i < ps.length), rel i = ps[i].stagedReportRel) :
    BoundedRun pub mac (.seq decode program) s m
      (TallySidecar.headerSetup.slots + ticks 1 H + rowsSetup.slots + ticks (3*ps.length) H + (28*ps.length+23))
      (f.Result ps.length rel (readings (outputMemory m f.side (words H ps)))) := by
  have room := fit.dst_end
  obtain ⟨a,t,ra,ca,keep,_⟩ := decode_runs pub mac s m p f.side H ps hp hh loaded.1.2.1 hw
    (by omega) rawRoom sideRoom separate valid raw
  have ht : f.loaded (.ofWords t (outputMemory m f.side (words H ps))) := by
    simpa only [Frame.loaded,Frame.static,NatState.ofWords,readings,keep 19 (by decide),keep 20 (by decide),
      keep 21 (by decide),keep 25 (by decide),keep 26 (by decide),keep 27 (by decide),keep 24 (by decide),
      keep 28 (by decide),keep 29 (by decide)] using loaded
  obtain ⟨b,u,mu,rb,cb,h⟩ := program_runs pub mac t (outputMemory m f.side (words H ps)) f ps.length
    rel ht fit (f.input_decoded m H ps hw valid rel rows)
  exact ⟨_,u,mu,ra.seq rb,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add ca cb),h⟩

end Packing.BottomReports.Writer

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportDriver
section
/-! # Traversing the actual compact owned cells and their retained bottom bundles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyOperandArray

/-- Read one word of the public control structure reached through frame slot 92. -/
def readControl (dst : Reg) (n : Fin 256) : Code := .block [.constant 60 n,
  .binary .add 60 2 60,.load dst 60]

/-- Physical layout and initial output cursors, before visiting the first owned cell. -/
def prepareSetup : Code := .block [readFrame 2 60 61 92,readControl 0 17,
  readFrame 1 60 61 90,.constant 60 6,.binary .mul 1 1 60,.binary .add 1 0 1,
  readControl 3 19,readFrame 9 60 61 95,readControl 10 27,readControl 11 22,readFrame 12 60 61 81,
  readControl 17 23,readControl 23 24,.binary .add 23 17 23,
  readControl 20 25,readFrame 30 60 61 44,readControl 31 26,.constant 32 0]

/-- Load a scalar from the current row and advance its public cursor by one word. -/
def consume (cursor dst : Reg) : Code := .block [.load dst cursor,.binary .add cursor cursor 63]

/-- Read the independently prepared six-word owned-cell header. The canonical count
region precedes all weighted use flags, and the private and external cursors differ
by the private assignment prefix. -/
def enterCell : Code := .block [.constant 63 1,.constant 60 6,consume 0 7,
  consume 0 22,consume 0 4,consume 0 15,consume 0 5,consume 0 6,
  .binary .add 24 15 4,.binary .mul 61 10 11,.binary .add 24 24 61,
  .binary .add 22 22 4,.copy 4 22,.binary .mul 5 5 60,.binary .add 5 3 5,
  .binary .mul 6 6 60,.binary .add 6 3 6,readControl 28 12,readControl 61 13,
  .binary .mul 61 7 61,.binary .add 28 28 61,.copy 8 28,.constant 29 0,.constant 21 0]

/-- The six public fields contain an actual delivered source address, clone count,
bottom lane base/stride/capacity, and beginning of the staged lanes. -/
def enterBundle : Code := .block [.constant 63 1,consume 5 16,consume 5 21,consume 5 25,
  consume 5 26,consume 5 27,consume 5 19,.binary .add 16 16 23]

/-- Preserve the packed metadata of every processed bundle until the tally materializer
has performed all its indirect reads. -/
def advancePacked : Code := .block [.load 60 20,.constant 61 3,.binary .mul 60 60 61,
  .constant 61 1,.binary .add 60 60 61,.binary .add 20 20 60]

/-- Decode the delivered positions, write the private checker bindings and the actual
use operands, then reserve the packed fields for their later indirect reads. -/
def bundleKernel : Code := .block [.seq TallySidecar.decode Packing.BottomReports.Writer.program,
  writer .unary,advancePacked]

/-- Read one retained bottom bundle and compile its supplemental records. -/
def bundleReports : Code := .seq enterBundle bundleKernel

/-- Install the true supplement row/word counts and compact tail width for this cell.
Restore the bit cursor to the start of the count-and-use region for the one guess pass. -/
def publishCell : Code := .block [.constant 63 1,readControl 60 14,.constant 61 2,
  .binary .mul 61 61 7,.binary .add 60 60 61,.store 60 29,.binary .add 60 60 63,
  .binary .sub 61 28 8,.store 60 61,.binary .sub 18 22 4,readControl 60 7,
  .binary .add 60 60 7,.store 60 18,.copy 22 4]

/-- Emit the count descriptors and all original-bundle bindings, before sampling the report tail. -/
def cellPrefix : Code := .block [enterCell,writer .count,.whileLt 5 6 bundleReports]

/-- Zero-bundle cells still contain all their genuine gadget count fields. -/
def cellReports : Code := .seq cellPrefix (.seq publishCell guessReports)

/-- The entire native preparation runs before typed task construction and all private calls. -/
def prepareCellReports : Code := .block [prepareSetup,.whileLt 0 1 cellReports,writeFrame 32 60 61 35]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0327x2
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportBundle
section
/-! # Executing the complete native kernel for a delivered bottom bundle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyPacketEmit
open DiagonalTallyBits TallySidecar
open Packing.BottomReports


/-- Chronological write of the packed metadata, the private checker bindings, and the
actual reference and descriptor tables for all copies of the marked positions. -/
def bundleImage {w : ℕ} (m : Memory w) (f : DiagonalTallyOperandArray.Frame) (g : Writer.Frame)
    (H : ℕ) (ps : List Position) (rel : ℕ → ℕ) : ℕ → ℕ :=
  f.image .unary (Writer.write (readings (outputMemory m g.side (words H ps))) g.dst
    (((g.rows rel ps.length)++[g.zeroRow ps.length]).flatMap CellSparse.Packet.record))

/-- All output cursors of the current bundle, including the private-stack report cursor. -/
structure BundleResult (f : DiagonalTallyOperandArray.Frame) (g : Writer.Frame)
    (n : ℕ) (r : Reg → ℕ) : Prop where
  /-- Persistent decoded metadata immediately after the count and triples. -/
  packed : r 20=f.side+1+3*n
  /-- Compact external use-report pointer after all marked copies. -/
  external : r 22=f.external+f.nrefs .unary
  /-- Corresponding use cursor inside the private macro assignment. -/
  privateUse : r 24=g.useStart+n*g.copies
  /-- Supplemental checker packet cursor, including the zero-padding row. -/
  supplement : r 28=g.dst+9*n+6
  /-- Number of supplemental records, including the padding record. -/
  supplementCount : r 29=g.previousRows+n+1
  /-- Next five-word operand descriptor. -/
  descriptors : r 30=f.descriptors+5*f.nrows .unary
  /-- Next indirect bit-address vector. -/
  refs : r 31=f.refs+f.nrefs .unary
  /-- Accumulated local operand count. -/
  operands : r 32=f.prior+f.nrows .unary

/-- Exact physical execution on a genuine decoded box, with no table of selected rows
in the common advice. The number of copies affects the operand writer and the lane
strides, while the sidecar is read just once per bottom bundle. -/
theorem bundleKernel_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : DiagonalTallyOperandArray.Frame) (g : Writer.Frame)
    (p H : ℕ) (ps : List Position) (rel : ℕ → ℕ)
    (load : f.Loaded (readings s)) (lg : g.loaded (.ofWords s m))
    (fit : f.Fits .unary w) (fg : g.Fits w ps.length rel)
    (marks : f.marked=ps.length) (hp : (s 16).val=p) (hh : (s 17).val=H) (hw : H ≤ w)
    (rawRoom : p+(1+3*ps.length)*H<2^w) (sideRoom : g.side+(1+3*ps.length)<2^w)
    (separate : p+(1+3*ps.length)*H ≤ g.side ∨ g.side+(1+3*ps.length) ≤ p)
    (valid : Fits H ps) (raw : WordsAt m p (words H ps))
    (rows : ∀ i (hi : i<ps.length), rel i=ps[i].stagedReportRel)
    (refSep : f.side<f.refs) (descSep : f.side<f.descriptors) :
    ∃ es t mt, Runs pub mac bundleKernel s m es t mt ∧
      traceCost es ≤ TallySidecar.headerSetup.slots+DiagonalTallyBits.ticks 1 H+rowsSetup.slots+
        DiagonalTallyBits.ticks (3*ps.length) H+(28*ps.length+23)+f.cost .unary+advancePacked.slots ∧
      readings mt=bundleImage m f g H ps rel ∧ BundleResult f g ps.length (readings t) := by
  have side : f.side=g.side := load.side.symm.trans lg.1.2.1
  obtain ⟨a,t₁,m₁,r₁,c₁,h₁⟩ := Writer.decode_write_runs pub mac s m g p H ps rel lg fg hp hh hw
    rawRoom sideRoom separate valid raw rows
  have l₁ : f.Loaded (readings t₁) := by
    obtain ⟨a,b,c,d,e,h,i,j,k,l⟩ := load
    constructor <;> first | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans a
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans b
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans c
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans d
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans e
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans h
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans i
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans j
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans k
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans l
  let before := readings (outputMemory m g.side (words H ps))
  let rows' := ((g.rows rel ps.length)++[g.zeroRow ps.length]).flatMap CellSparse.Packet.record
  have out₁ : readings m₁=Writer.write before g.dst rows' := h₁.image
  have len : rows'.length=9*ps.length+6 := by
    simp [rows',List.flatMap_append,g.rows_words_length,Writer.Frame.zeroRow,CellSparse.Packet.record,CellSparse.Packet.port]
  have hdr₁ : (m₁ f.side).val=f.marked := by
    change readings m₁ f.side=_
    rw [out₁,side,Writer.write_outside _ _ _ _ (by rw [len]; have := fg.disjoint; omega),marks]
    have hd := Packing.BottomReports.Writer.decoded_field m g.side H ps hw valid 0 (by simp [fields])
    simpa [before,readings,fields] using hd
  obtain ⟨b,t₂,m₂,r₂,c₂,h₂,ext,desc,refs,oper⟩ :=
    DiagonalTallyOperandArray.writer_runs f .unary pub mac t₁ m₁ l₁ fit hdr₁
  have img : readings m₂=bundleImage m f g H ps rel := by rw [h₂,out₁]; rfl
  have hdr₂ : (m₂ f.side).val=f.marked := by
    change readings m₂ f.side=_
    rw [h₂,DiagonalTallyOperandArray.Frame.image,written_before _ _ _ descSep,written_before _ _ _ refSep]
    exact hdr₁
  have ptr : (t₂ 20).val=f.side := (congrArg Fin.val (r₂.keepsReg (by decide))).trans l₁.side
  have hs := fit.sideEnd
  have hm := fit.small
  have hwpos : w≠0 := by rintro rfl; simp at hm
  have safe : advancePacked.safeReadOnly w (readings pub) (readings m₂) (readings t₂) := by
    simp [advancePacked,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
      readings,ptr,hdr₂,hwpos]; omega
  obtain ⟨c,t₃,r₃,c₃,e₃⟩ := advancePacked.runReadOnly pub mac m₂ t₂ safe
  have pack : readings t₃ 20=f.side+1+3*ps.length := by
    rw [e₃]
    simp [advancePacked,Code.block,Code.evalNat,Function.update,addressOp,readings,ptr,hdr₂,marks]; omega
  refine ⟨_,_,_,r₁.seq (r₂.seq r₃),?_,img,?_⟩
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+traceCost c) ≤ _
    omega
  · have keep (j : Reg) (h : advancePacked.keeps j=true) := congrArg Fin.val (r₃.keepsReg h)
    have keep' (j : Reg) (h : (DiagonalTallyOperandArray.writer .unary).keeps j=true) :=
      congrArg Fin.val (r₂.keepsReg h)
    exact ⟨pack,(keep 22 (by decide)).trans ext,
      (keep 24 (by decide)).trans ((keep' 24 (by decide)).trans h₁.useLane),
      (keep 28 (by decide)).trans ((keep' 28 (by decide)).trans h₁.output),
      (keep 29 (by decide)).trans ((keep' 29 (by decide)).trans h₁.count),
      (keep 30 (by decide)).trans desc,(keep 31 (by decide)).trans refs,(keep 32 (by decide)).trans oper⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorNativeBucket
section
/-! # Feeding the actual stable-bucket output to the native sparse writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM FragmentBucket Diagonal.ExternalSew.Fragments

/-- The chronological stable-bucket subsequence of the three producer passes
is the span list passed to the private restoration proof. -/
theorem span_list {l : FragmentBucket.Layout} (tag : Fin l.rows → Fin l.cells)
    (q : Fin l.rows → Quad) (data : ℕ → ℕ → Bool) (c : Fin l.cells) (qs : List Quad)
    (enumeration : List.ofFn q=qs) (owner : ∀ i, (tag i).val=(q i).cell) :
    ((List.finRange l.rows).filter (fun i => tag i=c)).map (fun i => (q i).span data) =
      spans qs data c.val := by
  rw [← enumeration,spans,List.ofFn_eq_map,List.filter_map,List.map_map]
  congr 2
  funext i
  change decide (tag i=c)=decide ((q i).cell=c.val)
  rw [← owner]
  by_cases e : tag i=c
  · simp [e]
  · simp [e]; exact fun h => e (Fin.ext h)

/-- The actual physical cell base and count, read from the two-word header
after the native stable scatter, are the start and length of its true spans. -/
theorem cell_header {l : FragmentBucket.Layout} {tag : Fin l.rows → Fin l.cells} {before z : NatState}
    (q : Fin l.rows → Quad) (data : ℕ → ℕ → Bool) (c : Fin l.cells) (qs : List Quad)
    (enumeration : List.ofFn q=qs) (owner : ∀ i, (tag i).val=(q i).cell)
    (result : Result l tag (fun i => FragmentRows.fieldValue (q i)) before z) :
    z.mem (l.pairs+2*c.val)=start tag c.val ∧
    z.mem (l.pairs+2*c.val+1)=(spans qs data c.val).length := by
  refine ⟨result.starts c,?_⟩
  rw [result.counts,←span_list tag q data c qs enumeration owner,←stable_cell]
  simp

/-- All three fields at every sorted word address are the actual logical
offset, physical source and length. Reading those true inputs gives precisely
the spans of the genuine emitted stream in their original order. -/
theorem rows_from_bucket {w : ℕ} {l : FragmentBucket.Layout} {tag : Fin l.rows → Fin l.cells}
    {before : NatState} {s : Bank w} {m : Memory w} (q : Fin l.rows → Quad) (data : ℕ → ℕ → Bool)
    (c : Fin l.cells) (qs : List Quad) (enumeration : List.ofFn q=qs) (owner : ∀ i, (tag i).val=(q i).cell)
    (result : Result l tag (fun i => FragmentRows.fieldValue (q i)) before (.ofWords s m))
    : ∀ i : Fin (spans qs data c.val).length,
      Row m (l.triples+3*start tag c.val+3*i.val) (spans qs data c.val)[i] := by
  let P (rs : List Span) := ∀ i : Fin rs.length, Row m (l.triples+3*start tag c.val+3*i.val) rs[i]
  change P (spans qs data c.val)
  rw [←span_list tag q data c qs enumeration owner,←stable_cell]
  let atSlot (k : Fin (count tag c)) := (dest tag).symm (cellPos tag c k)
  intro i
  let k : Fin (count tag c) := ⟨i.val,by simpa using i.isLt⟩
  have field (j : Fin 3) : readings m (l.triples+3*start tag c.val+3*i.val+j.val)=FragmentRows.fieldValue (q (atSlot k)) j := by
      have h := result.fields (atSlot k) j
      change readings m (l.triples+3*(dest tag (atSlot k)).val+j.val)=_ at h
      simpa [atSlot,cellPos_val,k,Nat.mul_add,Nat.add_assoc] using h
  have idx : ((List.finRange (count tag c)).map (fun k => (q (atSlot k)).span data))[i.val]
        =(q (atSlot k)).span data := by simp [k]
  change Row m _ (((List.finRange (count tag c)).map (fun k => (q (atSlot k)).span data))[i.val])
  rw [idx]
  exact ⟨field 0,field 1,(field 2).trans (by simp [FragmentRows.fieldValue,Quad.span,Quad.words])⟩

/-- All three fields at every sorted word address are the actual logical
offset, physical source and length. Reading those true inputs gives precisely
the spans of the genuine emitted stream in their original order. -/
theorem stored_from_bucket {w : ℕ} {l : FragmentBucket.Layout} {tag : Fin l.rows → Fin l.cells}
    {before : NatState} {s : Bank w} {m : Memory w} (q : Fin l.rows → Quad) (data : ℕ → ℕ → Bool)
    (c : Fin l.cells) (qs : List Quad) (enumeration : List.ofFn q=qs) (owner : ∀ i, (tag i).val=(q i).cell)
    (result : Result l tag (fun i => FragmentRows.fieldValue (q i)) before (.ofWords s m))
    (reads : ∀ r ∈ spans qs data c.val, r.Reads m)
    (tb : ℕ) (tail : List Bool) (report : CompactWrite.Source m tb tail) :
    Stored m (l.triples+3*start tag c.val) tb (spans qs data c.val) tail :=
  ⟨rows_from_bucket q data c qs enumeration owner result,reads,report⟩

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchWiredGrid
section
/-! # Within-team links are private before placement on the public deck grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {R r t pins link inner n : ℕ} {Edge : Type} [Fintype Edge]
    (G : Wiring R r t pins link inner n Edge)

omit [Fintype Edge] in
theorem free_slots_le : r * publicWidth G ≤ r*n :=
  Nat.mul_le_mul_left r ((Nat.le_add_right (publicWidth G) inner).trans G.fits)

/-- Uniform public layout for the actual live fields. There are no public
ports for interior handoffs, sorter messages, zero clamps or trailing padding.
The address block width uses the entire r*n-slot envelope of Section 7.3. -/
noncomputable def wiredGrid {D : ℕ} (q depth : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    Network D (Fin r × Fin (publicWidth G)) (fun _ => 1) :=
  publicGridSlots position (step q (depth+2)) finProdFinEquiv order (fun _ => 1) (r*n) (free_slots_le G)
    (batchVolume n r) (q*(1+3*depth^3))

/-- The precise repeated bottom-grid realization, after every within-team
physical variable has become a private verifier input. Only the public
literal/exterior/pin field ordinals are handed to the placement procedure.
The same term family works over every coefficient ring and all field values. -/
theorem tagged_wired_batch_bundle {Gadget : Type} {D g s : ℕ} (q depth copies : ℕ)
    (d : Fin n) (state : Fin g) (hn : n = d.val+1) (hg : g ≤ 2*n+s+1) (hr : (n+s+2)^24 ≤ r)
    (hedge : Fintype.card Edge ≤ r*inner)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    let M := (wiredGrid G q depth order position).repeatGrid copies
    let Param := GrammarLabel (Fin n × Bool) (Fin g) n
    ∃ (Hidden : Type) (_ : Fintype Hidden) (term : Hidden → M.Tables (Diagonal.CellEntries.Entry Param Gadget)),
      (∀ z, Nonempty (PowerWords (Fin copies × Unit) Param Gadget
        (Nat.clog 2 (r*(2*d.val+1)+1)) M (term z))) ∧
      ∀ (E : Type*) [CommRing E] (values : Gadget → E)
        (x : Fin copies → (Fin r × Fin (publicWidth G)) → Bool),
        (∑ z, M.value (fun v a y => interpret values (term z v a y)) (fun p _ => x p.1 p.2)) =
        ∏ i, MvPolynomial.map (Int.castRingHom E) (∑ int : Edge → Bool,
          ∏ j, labelQuery d state (fun l => readInput (Function.uncurry (source G)) (x i) int (j,l))) := by
  obtain ⟨trees,ht,hv,_⟩ := batched_queries d state hn hg hr
  let c := verifier d trees
  let f := Function.uncurry (source G)
  let c' := Prewire.circuit (projection f) c
  let weight := weightedPin (m := n) (g := g) (r := r) (d := d)
  let w' : WeightSites n g r d → Edge ⊕ _ := fun j => Sum.inr (weight j)
  have hV := (rewire_volume f c weight (card_public_private_le G hedge)).trans hv
  obtain ⟨H,inst,term,words,eqv⟩ := tagged_verifier_bundle (Gadget := Gadget) c' w'
    (batchVolume n r) (q*(1+3*depth^3)) copies hV position (step q (depth+2))
    (inverse_letter q (depth+2)) (short_words q depth) finProdFinEquiv order (r*n) (free_slots_le G)
  refine ⟨H,inst,term,words,?_⟩
  intro E _ values x
  refine (eqv E values x).trans ?_
  apply Finset.prod_congr rfl
  intro i _
  apply congrArg (MvPolynomial.map (Int.castRingHom E))
  refine (rewire_value f c weight BooleanLayout.powerWeight (x i)).trans ?_
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro z _
  exact ht (fun j l => readInput f (x i) z (j,l))

/-- On the actual physical field values the rewired batch factor is the
substituted query product with each interior edge summed exactly once. -/
theorem wired_queries_actual {g : ℕ} (d : Fin n) (state : Fin g)
    (team : Fin (R+1)) (pin : Fin pins → Bool) (ext : Exterior R r link → Bool) :
    (∑ int : Edge → Bool, ∏ j, labelQuery d state (fun l =>
      readInput (Function.uncurry (source G)) (publicBits G team pin ext) int (j,l))) =
      ∑ int : Edge → Bool, ∏ j, labelQuery d state (G.word pin ext int team j) := by
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.prod_congr rfl
  intro j _
  exact congrArg (labelQuery d state) (funext (source_read G team pin ext z j))

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchWiredSubstitution
section
/-! # The initial physical team contraction in the residue diagonal

The exterior assignment is shared across both endpoints of each physical link.
Every team's interior handoff and sorter variables are already private to its
placed parse verifier. Reassembling these two classes of indices gives the exact
formal substituted polynomial of Section 11.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {R r t pins link inner k : ℕ} {Edge : Type} [Fintype Edge]
    (G : Wiring R r t pins link inner (k+1) Edge)

/-- Reindex the full substituted table contraction as the exterior sum
of the products of independent, interior-summed team query batches. -/
theorem substituted_wired_queries (s : ℕ) (E : Type*) [CommRing E] (pin : Fin pins → Bool) :
    Diagonal.substituted E k s G.slot pin =
      ∑ ext : Exterior R r link → Bool, ∏ team : Fin (R+1), MvPolynomial.map (Int.castRingHom E)
        (∑ int : Edge → Bool, ∏ j : Fin r, labelQuery (Fin.last k)
          (0 : ParseTable.State (Fin (k+1) × Bool) s) (G.word pin ext int team j)) := by
  let eqv := assignmentEquiv (R := R) (r := r) (link := link) (Edge := Edge)
  let value := fun links : Diagonal.Layout.Wire R r link Edge → Bool =>
    ∏ proc : Fin (R+1) × Fin r, MvPolynomial.map (Int.castRingHom E)
      (ParseTable.table _ k s (Diagonal.pairedQuery G.slot pin links proc))
  trans ∑ links, value links
  · unfold Diagonal.substituted
    apply Finset.sum_congr (Finset.ext fun _ => by simp)
    intro l _
    exact Finset.prod_congr (Finset.ext fun _ => by simp) fun _ _ => rfl
  rw [← eqv.sum_comp value, Fintype.sum_prod_type]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  simp only [map_sum,map_prod]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ints _
  dsimp only [value]
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr (Finset.ext fun _ => by simp)
  intro u _
  apply Finset.prod_congr (Finset.ext fun _ => by simp)
  intro j _
  apply congrArg (MvPolynomial.map (Int.castRingHom E))
  exact (universal_table_query k s (fun i => (G.slot (u,j) i).read pin (assignments ext ints))).trans
    (congrArg (labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s))
      (G.read_eq pin ext ints u j))

/-- Choose the term family on the fixed physical template before selecting
the private literal tails. The routing, hidden assignment type, local tables
and unary locations serve every such tail, simultaneously for all live pins. -/
theorem tagged_before_literals {Gadget : Type} {D a K w e W : ℕ}
    (p : UniversalMachine.Program) (s q depth : ℕ)
    (fit : 2*((UniversalMachine.programPrefix p).length+(cutWidth (k+1)+a))+R*link+Wires.innerWidth r K w e W ≤ k+1)
    (hr : ((k+1)+s+2)^24 ≤ r)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    let wire := Wires.ownerSlots (r := r) (k := K) (w := w) (e := e) (W := W)
    let G₀ := tapeWiring p (fun _ _ (_ : Fin a) => false) wire pins link (k+1) fit
    let M := (wiredGrid G₀ q depth order position).repeatGrid (R+1)
    let Param := Diagonal.PairedParameters k s
    ∃ (Hidden : Type) (_ : Fintype Hidden) (term : Hidden → M.Tables (Diagonal.CellEntries.Entry Param Gadget)),
      (∀ z, Nonempty (PowerWords (Fin (R+1) × Unit) Param Gadget
        (Nat.clog 2 (r*(2*k+1)+1)) M (term z))) ∧
      ∀ (free : Fin (R+1) → Fin r → Fin a → Bool) (E : Type*) [CommRing E] (values : Gadget → E)
        (pin : Fin pins → Bool),
        let G := tapeWiring p free wire pins link (k+1) fit
        (∑ ext : Exterior R r link → Bool, ∑ z, M.value (fun v b y => interpret values (term z v b y))
          (fun u _ => publicBits G u.1 pin ext u.2)) = Diagonal.substituted E k s G.slot pin := by
  intro wire G₀ M Param
  have hr0 : 0 < r := (Nat.pow_pos (by omega : 0 < (k+1)+s+2)).trans_le hr
  let d := Fin.last k
  let state : ParseTable.State (Fin (k+1) × Bool) s := 0
  obtain ⟨H,inst,term,words,eqv⟩ := tagged_wired_batch_bundle (Gadget := Gadget) G₀ q depth (R+1) d state rfl
    (by simp [Nat.mul_comm]) hr (tape_edges_le r K w e W hr0) order position
  refine ⟨H,inst,term,words,?_⟩
  intro free E _ values pin G
  rw [substituted_wired_queries]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  refine (eqv E values (fun u => publicBits G u pin ext)).trans ?_
  exact Finset.prod_congr rfl fun u _ =>
    congrArg (MvPolynomial.map (Int.castRingHom E)) (wired_queries_actual G d state u pin ext)

/-- On the physical tape wiring and actual sorter/handoff edge type, the sum
over the public exterior links of the repeated grid's hidden contraction equals
the entire substituted row polynomial, for every live pin and coefficient ring. -/
theorem tagged_tapeWiring_contraction {Gadget : Type} {D a K w e W : ℕ}
    (p : UniversalMachine.Program) (free : Fin (R+1) → Fin r → Fin a → Bool) (s q depth : ℕ)
    (fit : 2*((UniversalMachine.programPrefix p).length+(cutWidth (k+1)+a))+R*link+Wires.innerWidth r K w e W ≤ k+1)
    (hr : ((k+1)+s+2)^24 ≤ r)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    let G := tapeWiring p free (Wires.ownerSlots (k := K) (w := w) (e := e) (W := W)) pins link (k+1) fit
    let M := (wiredGrid G q depth order position).repeatGrid (R+1)
    let Param := Diagonal.PairedParameters k s
    ∃ (Hidden : Type) (_ : Fintype Hidden) (term : Hidden → M.Tables (Diagonal.CellEntries.Entry Param Gadget)),
      (∀ z, Nonempty (PowerWords (Fin (R+1) × Unit) Param Gadget
        (Nat.clog 2 (r*(2*k+1)+1)) M (term z))) ∧
      ∀ (E : Type*) [CommRing E] (values : Gadget → E) (pin : Fin pins → Bool),
        (∑ ext : Exterior R r link → Bool, ∑ z, M.value (fun v b y => interpret values (term z v b y))
          (fun u _ => publicBits G u.1 pin ext u.2)) = Diagonal.substituted E k s G.slot pin := by
  obtain ⟨H,inst,term,words,eqv⟩ :=
    tagged_before_literals (pins := pins) (Gadget := Gadget) p s q depth fit hr order position
  exact ⟨H,inst,term,words,eqv free⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P094
section


-- ORIGINAL MODULE OAI.Fused.B0345
section


-- SOURCE OAI.Computability.BorderVNP.CoverDeckShiftBank
section
/-!
# Updating the bin counts after choosing a product-deck translation

The address multipliers compute the left-translated tile keys once. Every
relative bin then reads its candidate counts at these keys and adds them to
its previous counts at the original tiles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedHistogram ParseBatchSort PackedDeckScore VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

private abbrev Tiles (q l : ℕ) := Fin q → Deck l
private abbrev Raw (B : Type*) (q l w : ℕ) := CountBits B q l w ⊕ Fin (keyWidth q l)
private abbrev Mid (B : Type*) (q l w : ℕ) := CountBits B q l w ⊕ (Tiles q l × Fin (keyWidth q l))

private def candidate {B : Type*} {q l w : ℕ} (b : B) (g : Tiles q l) (j : Fin w) :
    Expr (Mid B q l w) := .input (.inl (true,b,g,j))

private def request {B : Type*} {q l w : ℕ} (g : Tiles q l) (j : Fin (keyWidth q l)) :
    Expr (Mid B q l w) := .input (.inr (g,j))

private noncomputable def reader {B : Type*} [Fintype B] (q l w : ℕ) (b : B) :
    Frame (Mid B q l w) (Tiles q l × Fin w) :=
  PackedLookup.lookup (layout (Tiles q l) (Tiles q l)) (productKey q l) (candidate b) request

private theorem reader_size {B : Type*} [Fintype B] (q l w : ℕ) (b : B) :
    (reader q l w b).size ≤ queryCost (batchBits (Tiles q l) (Tiles q l)) (keyWidth q l) w := by
  apply (queries_size _ _ _ _ 1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)).trans
  simp [queryCost,batchBits]

private theorem add_mod {σ : Type*} {w : ℕ} (x : σ → Bool) (a b : Fin w → Expr σ) :
    wordValue x (addWord a b) = (wordValue x a + wordValue x b) % 2^w := by
  have h := sumWord_value_carry x false a b
  simp only [Bool.toNat_false,Nat.add_zero] at h
  rw [← h,Nat.mul_comm _ (2^w),Nat.mul_add_mod]
  exact (Nat.mod_eq_of_lt (value_lt _)).symm

private noncomputable def rawCost (B : Type*) [Fintype B] (q l w C e : ℕ) :=
  let V := Fintype.card (Tiles q l)
  (1+(V*q)*(3*width l+C*(l+1)^e)) +
    (1+Fintype.card B * queryCost (batchBits (Tiles q l) (Tiles q l)) (keyWidth q l) w) +
    (Fintype.card B*(V*w))*(16*w+22)

private theorem raw_frames :
    ∃ C e : ℕ, ∀ (B : Type*) [Fintype B] (q l w : ℕ),
      ∃ f : Frame (Raw B q l w) (B × Tiles q l × Fin w),
        f.size ≤ rawCost B q l w C e ∧
        ∀ (z : CountBits B q l w → Bool) (h : Tiles q l) (b : B) (g : Tiles q l),
          value (fun j => f.eval (Sum.elim z (keyWord q l h)) (b,g,j)) =
            (physicalCount z false b g + physicalCount z true b (h*g)) % 2^w := by
  obtain ⟨C,e,translate⟩ := translationKeys_frames
  refine ⟨C,e,?_⟩
  intro B inst q l w
  obtain ⟨keys,hkeys,evalKeys⟩ := translate q l 1
  let lift : Frame (Raw B q l w) (Fin 1 × Fin (keyWidth q l)) := Frame.initial (fun p => .inr p.2)
  let shifted := (keys.subst lift).select (fun p : Tiles q l × Fin (keyWidth q l) => (0,p))
  let start : Frame (Raw B q l w) (Mid B q l w) := Crossing.parallelFrame (Frame.initial Sum.inl) shifted
  obtain ⟨reads,hs,he⟩ := Crossing.exists_parallelFrames
    (out := fun _ : B => Tiles q l × Fin w) (reader q l w)
  let bank := reads.withInput.subst start
  let old (b : B) (g : Tiles q l) (j : Fin w) : Expr (Mid B q l w ⊕ (Σ _ : B, Tiles q l × Fin w)) :=
    .input (.inl (.inl (false,b,g,j)))
  let moved (b : B) (g : Tiles q l) (j : Fin w) : Expr (Mid B q l w ⊕ (Σ _ : B, Tiles q l × Fin w)) :=
    .input (.inr ⟨b,(g,j)⟩)
  let sums (p : B × Tiles q l × Fin w) := addWord (old p.1 p.2.1) (moved p.1 p.2.1) p.2.2
  refine ⟨bank.step sums,?_,?_⟩
  · have hstart : start.size ≤ 1+(Fintype.card (Tiles q l)*q)*(3*width l+C*(l+1)^e) := by
      simpa [start,shifted,lift] using hkeys
    have hr := Finset.sum_le_sum (s := (Finset.univ : Finset B)) (fun b _ => reader_size q l w b)
    have hreads : reads.size ≤ 1+Fintype.card B * queryCost (batchBits (Tiles q l) (Tiles q l)) (keyWidth q l) w := by
      simpa using hs.trans (Nat.add_le_add_left hr 1)
    have hb := Nat.add_le_add hstart hreads
    rw [show start.size+reads.size = bank.size by simp [bank]] at hb
    have hadd := Frame.step_size_le bank sums (16*w+22) (fun p =>
      sumWord_size_le false (old p.1 p.2.1) (moved p.1 p.2.1) 1 (fun _ => le_rfl) (fun _ => le_rfl) p.2.2)
    simpa [rawCost,Fintype.card_prod] using hadd.trans (Nat.add_le_add_right hb _)
  · intro z h b g
    let x : Raw B q l w → Bool := Sum.elim z (keyWord q l h)
    let y : Mid B q l w → Bool := Sum.elim z (fun p => keyWord q l (h*p.1) p.2)
    have hl : lift.eval x = fun p => keyWord q l h p.2 := by
      funext i; exact Frame.initial_eval _ _ _
    have hstart : start.eval x = y := by
      funext p
      rcases p with a | ⟨v,j⟩
      · simp [start,x,y]
      · simpa only [start,Crossing.parallelFrame_eval_inr,shifted,Frame.select_eval,Frame.subst_eval,hl,y,
          Sum.elim_inr] using evalKeys (fun _ => h) 0 v j
    have hread (v : Tiles q l) (j : Fin w) : (reader q l w b).eval y (v,j) = z (true,b,h*v,j) :=
      PackedLookup.lookup_bits (layout (Tiles q l) (Tiles q l)) (productKey q l) (candidate b)
        request y v (h*v) rfl j
    have ha : wordValue (bank.eval x) (old b g) = physicalCount z false b g := by
      apply congrArg value
      funext j
      simp [bank,old,hstart,y,StatementCircuit.Expr.eval]
    have hb : wordValue (bank.eval x) (moved b g) = physicalCount z true b (h*g) := by
      apply congrArg value
      funext j
      simp only [bank,moved,StatementCircuit.Expr.eval,Frame.subst_eval,hstart,Frame.withInput_eval_inr,
        he,hread]
    change value (fun j => (bank.step sums).eval x (b,g,j)) = _
    simp only [Frame.step_eval]
    exact (add_mod (bank.eval x) (old b g) (moved b g)).trans (by rw [ha,hb])

private theorem rawCost_uniform (B : Type*) [Fintype B] (q C e : ℕ) :
    ∃ D p : ℕ, ∀ l w : ℕ, rawCost B q l w C e ≤ Fintype.card (Tiles q l)*D*(l+w+1)^p := by
  let A := 180*q+2
  let b := Fintype.card B
  let p := e+3
  let D := 2 + q*(90+C) + b*600*A^3 + b*38
  refine ⟨D,p,?_⟩
  intro l w
  let V := Fintype.card (Tiles q l)
  let S := l+w+1
  let k := keyWidth q l
  let T := batchBits (Tiles q l) (Tiles q l)
  let P := S^p
  have hv : 1 ≤ V := Fintype.card_pos
  have hS : 1 ≤ S := Nat.succ_pos _
  have hP (i : ℕ) (hi : i ≤ p) : S^i ≤ P := Nat.pow_le_pow_right hS hi
  have hSP : S ≤ P := by simpa only [pow_one] using hP 1 (by dsimp [p]; omega)
  have hVP : 1 ≤ V*P := Nat.mul_pos hv (hS.trans hSP)
  have hk : k ≤ (90*q)*S := by
    change q*(30*(l+1)*3) ≤ _
    calc
      _ = (90*q)*(l+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by dsimp [S]; omega)
  have hV : V ≤ 2^k := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (productKey q l).injective
  have hT : T ≤ k+1 := by
    apply Nat.clog_le_of_le_pow
    change V+V ≤ _
    rw [pow_succ]; omega
  have hpad : 2^T ≤ 4*V := by
    have h := (layout_size (Tiles q l) (Tiles q l) (Nat.add_pos_left hv _)).le
    change 2^T ≤ 2*(V+V) at h
    omega
  have hW : w+1 ≤ S := by dsimp [S]; omega
  have hwidth : T+k+w+1 ≤ A*S := by
    have he : A*S = 2*((90*q)*S)+2*S := by unfold A; ring
    omega
  have hq : queryCost T k w ≤ (4*V)*(150*(A^3*P)) := by
    apply (queryCost_le ..).trans
    gcongr
    exact (Nat.pow_le_pow_left hwidth 3).trans ((mul_pow ..).trans_le
      (Nat.mul_le_mul_left _ (hP 3 (by dsimp [p]; omega))))
  have hw : width l ≤ 30*P := Nat.mul_le_mul_left _ ((show l+1 ≤ S by dsimp [S]; omega).trans hSP)
  have hc : (l+1)^e ≤ P := (Nat.pow_le_pow_left (show l+1 ≤ S by dsimp [S]; omega) e).trans
    (hP e (by dsimp [p]; omega))
  have ha : w*(16*w+22) ≤ 38*P := by
    calc
      _ ≤ S*(16*S+22*S) := by gcongr <;> omega
      _ = 38*S^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hP 2 (by dsimp [p]; omega))
  unfold rawCost
  change 1+(V*q)*(3*width l+C*(l+1)^e)+(1+b*queryCost T k w)+(b*(V*w))*(16*w+22) ≤ _
  calc
    _ = 1+(V*q)*(3*width l+C*(l+1)^e)+(1+b*queryCost T k w)+(b*V)*(w*(16*w+22)) := by ring
    _ ≤ V*P+(V*q)*(3*(30*P)+C*P)+(V*P+b*((4*V)*(150*(A^3*P))))+(b*V)*(38*P) := by gcongr
    _ = V*D*P := by unfold D; ring

/-- Apply the selected left translation to all candidate bins and add the
previous bin counts at the original tiles. The bit-level update computes the
sum modulo its width for arbitrary inputs, and its gates cost one full-cover
volume times a polynomial in depth and bit width. -/
theorem shiftBank_frames (B : Type*) [Fintype B] (q : ℕ) :
    ∃ D p : ℕ, ∀ l w : ℕ, ∃ f :
      Frame (CountBits B q l w ⊕ Fin (keyWidth q l)) (B × (Fin q → Deck l) × Fin w),
      f.size ≤ Fintype.card (Fin q → Deck l) * D * (l+w+1)^p ∧
      ∀ (z : CountBits B q l w → Bool) (h : Fin q → Deck l) (b : B) (g : Fin q → Deck l),
        value (fun j => f.eval (Sum.elim z (keyWord q l h)) (b,g,j)) =
          (physicalCount z false b g + physicalCount z true b (h*g)) % 2^w := by
  obtain ⟨C,e,make⟩ := raw_frames
  obtain ⟨D,p,bound⟩ := rawCost_uniform B q C e
  refine ⟨D,p,?_⟩
  intro l w
  obtain ⟨f,hf,he⟩ := make B q l w
  exact ⟨f,hf.trans (bound l w),he⟩

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomBundleHeader
section
/-! # Physical geometry operands for the bottom-bundle sidecar scanner

The delivered metadata address comes from the completed private placement and
the destination cell's receive-bank pointer. The work base comes from the
canonical allocation at the retained original vertex. These addresses have
different origins and both enter the weighted-source scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing CellAddresses RoutingISA Diagonal.ExternalSew

/-- The six public scalar fields consumed once per original site and bottom bundle. -/
structure BundleHeader where
  /-- Absolute RAM address of the delivered opaque private metadata. -/
  siteSlot : ℕ
  /-- Number of copies represented by this one-copy private description. -/
  copies : ℕ
  /-- Cell-local bank address of the first bit in the original box. -/
  boxBase : ℕ
  /-- Distance between the starts of consecutive copies. -/
  stride : ℕ
  /-- Reserved report lanes per copy. -/
  cap : ℕ
  /-- First report lane relative to the start of a copy. -/
  orig : ℕ
  deriving DecidableEq

/-- The actual six-word row, prior to stable grouping by its final owner. -/
def BundleHeader.words (r : BundleHeader) : List ℕ :=
  [r.siteSlot,r.copies,r.boxBase,r.stride,r.cap,r.orig]

/-- The native report writer's input frame for this bundle. Only the decoded
sidecar buffer and the current output cursors are supplied by the caller. -/
def BundleHeader.writer (r : BundleHeader) (side useStart dst previousRows : ℕ) : Writer.Frame :=
  ⟨r.orig,side,r.copies,useStart,r.boxBase,r.stride,r.cap,dst,previousRows⟩

/-- Fields obtained by loading the completed private placement table and receive-bank
directory. The original box starts at offset zero in its retained site's work prefix. -/
def rawHeader (mem : ℕ → ℕ) (raw receive j copies siteBase capFine incoming capReport : ℕ) : BundleHeader :=
  let owner := mem (raw+2*j)
  let recvBase := mem (receive+2*owner+1)
  let orig := capFine+incoming
  ⟨recvBase+mem (raw+2*j+1),copies,siteBase,bottomStride orig capReport,capReport,orig⟩

/-- The slot read by the outer program is the true byte address of this delivered
site, after all supplied bits, reserved report capacity, and preceding descriptions. -/
theorem raw_slot (l : PrivatePlacement.Layout) {w : ℕ} (before after : ℕ → ℕ)
    (img : l.Image before l.entries after) (fit : l.Fits w before) (receive : ℕ) (j : Fin l.entries)
    (b base capFine incoming capReport : ℕ) :
    (rawHeader after l.raw receive j.val b base capFine incoming capReport).siteSlot =
      after (receive+2*l.owner before j.val+1) +
        (before (l.supplied+l.owner before j.val)+l.gap+
          PrivatePlacement.prefixCounts (l.owner before) l.desc j.val (l.owner before j.val)) := by
  unfold rawHeader
  rw [img.owner_eq fit j.isLt,img.slots j.val j.isLt]

open ParseBatchSort CellAddressCircuit CellAddressPhysical CellAddressViews
variable {D s m n C d k w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable {N M : Network D P bits} (retain : Retains N M)
variable (cell : M.Site → Fin C) (aux : M.Site → ℕ)
variable (siteID : M.Site ↪ Fin s) (edgeID : M.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}

/-- Direct six-word source for an original host in a genuine retained-site history.
The source takes its staging base from the computed final allocation column. -/
noncomputable def geometryHeader (l : PrivatePlacement.Layout) (after : ℕ → ℕ) (receive : ℕ)
    (origin : Fin l.entries → N.Site) (j : Fin l.entries) (b capFine incoming capReport : ℕ) :
    BundleHeader :=
  rawHeader after l.raw receive j.val b
    (value fun k => (CellAddressViews.frame F).eval x (.inr (.inl (siteID (retain.site (origin j)))),k))
    capFine incoming capReport

/-- The geometry source binds the one-copy box to its precise retained site's
canonical local offset in the owning final cell. -/
theorem geometry_base (h : CellAddressPhysical.Represents M cell aux siteID edgeID portID F x)
    (fit : ∀ c, guessedSize M cell c + siteSize M cell c aux + suppliedSize M cell c < 2^w)
    (l : PrivatePlacement.Layout) (after : ℕ → ℕ) (receive : ℕ) (origin : Fin l.entries → N.Site)
    (j : Fin l.entries) (b capFine incoming capReport : ℕ) :
    (geometryHeader retain siteID F (x := x) l after receive origin j b capFine incoming capReport).boxBase =
      siteBase M cell (cell (retain.site (origin j))) siteID aux ⟨retain.site (origin j),rfl⟩ :=
  CellAddressViews.site_value M cell aux siteID edgeID portID F h fit _

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomReportCursors
section
/-! # The weighted-source cursor across a cell's ordered bottom bundles

The cursor advances only by a bundle's actual weighted count times its copy
count. The native equality-row scan and the private evaluator consequently
use the same report bit for every source occurrence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse

/-- Exactly one equality for each element of the private weighted list. -/
@[simp] theorem links_length (base stride copies cursor : ℕ) (ps : List (Port × ℕ)) :
    (links base stride copies cursor ps).length = ps.length := by
  induction ps generalizing cursor with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨p,r⟩; simp [links,ih]

/-- Address of the actual use flag at a row's implicit sidecar rank. -/
theorem links_at (base stride copies cursor : ℕ) (ps : List (Port × ℕ)) (i : Fin ps.length) :
    (links base stride copies cursor ps)[i.val]'(by simp) =
      .equal copies 1 (stagedPort base stride ps[i.val].2) (usePort (cursor+i.val*copies)) := by
  induction ps generalizing cursor with
  | nil => exact i.elim0
  | cons p ps ih =>
    rcases p with ⟨p,r⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [links]
    · simp only [links,Fin.val_succ,List.getElem_cons_succ,ih (cursor+copies) j,Nat.succ_mul]
      congr 2
      omega

private theorem rows_range (f : Writer.Frame) (rel : ℕ → ℕ) (n : ℕ) :
    f.rows rel n = (List.range n).map (fun i => f.equalRow i (rel i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Writer.Frame.rows,List.range_succ,ih]

/-- Native scalar packet rows are exactly the typed constraints, with the
third field of each decoded immutable sidecar row used as a relative lane. -/
theorem writer_reportRows (f : Writer.Frame) (fs : List Factor) (rel : ℕ → ℕ)
    (hs : f.stride = bottomStride f.orig f.cap)
    (hrel : ∀ i : Fin (positions f.orig fs).length, rel i.val = (positions f.orig fs)[i.val].stagedReportRel) :
    f.rows rel (count fs) ++ [f.zeroRow (count fs)] = reportRows f.base f.orig f.cap f.copies f.useStart fs := by
  unfold reportRows
  congr 1
  · rw [rows_range]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hi' : i < (sidecar f.orig fs).length := by simpa using hj
      have hk : i < (positions f.orig fs).length := by simpa using hi'
      rw [links_at f.base (bottomStride f.orig f.cap) f.copies f.useStart (sidecar f.orig fs) ⟨i,hi'⟩]
      simp only [List.getElem_map,List.getElem_range,Writer.Frame.equalRow,hs,hrel ⟨i,hk⟩,
        positions,List.getElem_map]
  · simp only [Writer.Frame.zeroRow,padding,hs]

/-- One owned bundle, with its true private immutable source factor list. -/
structure Bundle where
  /-- Public geometry operands read from the six-word array. -/
  header : BundleHeader
  /-- Real one-copy fine factors before staging. -/
  factors : List Factor

/-- The actual report section consumes one bit per expanded weighted source. -/
def Bundle.useBits (s : Bundle) := count s.factors * s.header.copies

/-- Advance past the weighted positions of all preceding bundles in this cell. -/
def nextCursor (start : ℕ) (ss : List Bundle) : ℕ := start+(ss.map Bundle.useBits).sum

/-- Successive stable sublists use adjacent intervals in the use-guess suffix. -/
theorem nextCursor_append (start : ℕ) (xs ys : List Bundle) :
    nextCursor start (xs++ys) = nextCursor (nextCursor start xs) ys := by
  simp [nextCursor,Nat.add_assoc]

/-- A single box consumes precisely its true sidecar count times its multiplicity. -/
theorem nextCursor_cons (start : ℕ) (x : Bundle) (xs : List Bundle) :
    nextCursor start (x::xs) = nextCursor (start+x.useBits) xs := by simp [nextCursor,Nat.add_assoc]

/-- Supplemental records accumulated in the order of the cell's actual bottom sites. -/
def supplements : ℕ → List Bundle → List Record
  | _, [] => []
  | start, x :: xs =>
    reportRows x.header.boxBase x.header.orig x.header.cap x.header.copies start x.factors ++
      supplements (start+x.useBits) xs

/-- Every later bundle begins precisely after all previous expanded weighted uses. -/
theorem supplements_append (start : ℕ) (xs ys : List Bundle) :
    supplements start (xs++ys) = supplements start xs ++ supplements (nextCursor start xs) ys := by
  induction xs generalizing start with
  | nil => simp [supplements,nextCursor]
  | cons x xs ih => simp only [List.cons_append,supplements,ih,nextCursor_cons,List.append_assoc]

/-- The native row count charges one equality per weighted source and one zero suffix
per bottom description; the copy count stays inside a strided record. -/
theorem supplements_length (start : ℕ) (xs : List Bundle) :
    (supplements start xs).length = (xs.map (fun x => count x.factors)).sum+xs.length := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    simp only [supplements,reportRows,List.length_append,links_length,sidecar_length,
      List.length_cons,List.length_nil,List.map_cons,List.sum_cons,ih]
    omega

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBundleDirectoryISA
section
/-! # Compacting the live sorted six-word bundle directory

The stable geometry sort returns a payload array and an inverse-rank array.
Two ranks give the exact sorted interval for every global cell. This fixed
assembly fragment copies just those intervals, writes the first and past
bundle ordinals, and advances through empty cells as well.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA

/-- Global frame and the four distinct directory allocations. -/
structure Layout where
  /-- Global ABI frame base. -/
  frame : ℕ
  /-- Address in global frame slot 92 of the 22-word tally-control table. -/
  control : ℕ
  /-- Number of final cells, in frame slot 15. -/
  cells : ℕ
  /-- Number of original retained bundles, in frame slot 66. -/
  bundles : ℕ
  /-- First/past ordinal output array in control word 18. -/
  ranges : ℕ
  /-- Compacted six-word rows in control word 19. -/
  output : ℕ
  /-- Sorted payload bank in control word 20. -/
  payload : ℕ
  /-- Inverse-rank bank in control word 21. -/
  rank : ℕ

/-- The stop markers occur after the start markers and all six-word input rows. -/
def Layout.stopRank (l : Layout) := l.rank+l.cells+6*l.bundles

/-- Absolute addresses of the first and one-past-last actual source words of a cell. -/
def Layout.start (l : Layout) (m : ℕ → ℕ) (c : ℕ) := l.payload+m (l.rank+c)+1

/-- Absolute address of the right marker. -/
def Layout.stop (l : Layout) (m : ℕ → ℕ) (c : ℕ) := l.payload+m (l.stopRank+c)

/-- Read one fixed field of the tally-control directory. -/
def controlField (dst : Reg) (k : Word 8) : Code :=
  .block [.constant 63 k,.binary .add 62 60 63,.load dst 62]

/-- Load C, N, both input banks, both output banks, and the scalar constants. -/
def setup : Code := .block [readFrame 31 62 63 15,readFrame 34 62 63 66,
  readFrame 60 62 63 92,controlField 35 18,controlField 36 19,
  controlField 32 20,controlField 33 21,.constant 37 6,.binary .mul 34 37 34,
  .binary .add 34 31 34,.binary .add 34 33 34,.copy 52 36,.constant 38 0,.constant 39 0,
  .constant 63 1]

/-- Read the two ranks and skip the left marker to obtain a half-open copy range. -/
def openSection : Code := .block [.binary .add 40 33 38,.load 40 40,
  .binary .add 41 34 38,.load 41 41,.binary .add 50 32 40,.binary .add 50 50 63,
  .binary .add 51 32 41]

/-- Write bundle ordinals (one per six scalar words), then advance to the next cell. -/
def closeSection : Code := .block [.store 35 39,.binary .add 35 35 63,
  .binary .sub 39 52 36,.binary .div 39 39 37,.store 35 39,
  .binary .add 35 35 63,.binary .add 38 38 63]

/-- Both pointer words are written even if the selected range is empty. -/
def cellStep : Code := .block [openSection,copySection,closeSection]

/-- Length-independent native compaction after the marked sort's physical return. -/
def program : Code := .seq setup (.whileLt 38 31 cellStep)

/-- Header values read from the actual shared frame. -/
def Layout.loaded (l : Layout) (frameBase : ℕ) (m : ℕ → ℕ) : Prop :=
  frameBase = l.frame ∧ m (l.frame+15) = l.cells ∧ m (l.frame+66) = l.bundles ∧
  m (l.frame+92) = l.control ∧ m (l.control+18) = l.ranges ∧ m (l.control+19) = l.output ∧
  m (l.control+20) = l.payload ∧ m (l.control+21) = l.rank

/-- Half-open disjoint allocations; either physical address order is allowed. -/
def apart (a len b size : ℕ) : Prop := a+len ≤ b ∨ b+size ≤ a

/-- End pointers and all addresses used by the native fragment fit the hardware word width. -/
structure Layout.Fits (l : Layout) (w width : ℕ) : Prop where
  /-- The last scalar in the global frame header can be addressed. -/
  frameEnd : l.frame+92 < 2^w
  /-- The last control word can be addressed. -/
  controlEnd : l.control+21 < 2^w
  /-- Capacity of each of the two stable sort banks. -/
  markers : l.cells+6*l.bundles+l.cells ≤ width
  /-- The one-past pointer of the sorted payload bank fits. -/
  payloadEnd : l.payload+width < 2^w
  /-- The one-past pointer of the inverse-rank bank fits. -/
  rankEnd : l.rank+width < 2^w
  /-- The two-word cell range pointer fits, including at termination. -/
  rangesEnd : l.ranges+2*l.cells < 2^w
  /-- The six-word bundle pointer fits, including at termination. -/
  outputEnd : l.output+6*l.bundles < 2^w
  /-- Range words and bundle fields occupy separate banks. -/
  rangesOutput : apart l.ranges (2*l.cells) l.output (6*l.bundles)
  /-- Range writes preserve all live rank words. -/
  rangesRank : apart l.ranges (2*l.cells) l.rank width
  /-- Range writes preserve the sorted source words. -/
  rangesPayload : apart l.ranges (2*l.cells) l.payload width
  /-- Bundle writes preserve the inverse-rank bank. -/
  outputRank : apart l.output (6*l.bundles) l.rank width
  /-- Bundle writes preserve the sorted payload bank. -/
  outputPayload : apart l.output (6*l.bundles) l.payload width

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportModel
section
/-! # Compact cells, their chronological report bits and the emitted operand order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM TallySidecar DiagonalTallyMaterialize
open Packing.BottomReports

/-- Addresses and fixed field dimensions supplied to the owner's traversal. -/
structure ReportLayout where
  /-- Public frame address. -/
  frame : ℕ
  /-- Frame-92 control subdirectory. -/
  control : ℕ
  /-- Beginning of the six-word owned-cell headers. -/
  headers : ℕ
  /-- Beginning of the globally grouped six-word bottom bundle headers. -/
  bundleTable : ℕ
  /-- Number of parameter coordinates before the gadget counts. -/
  parameters : ℕ
  /-- Number of possible gadget IDs, fixed with the shortening identity. -/
  gadgets : ℕ
  /-- Per-gadget count bit width. -/
  countWidth : ℕ
  /-- Scalar width of the delivered private sidecar metadata. -/
  fieldWidth : ℕ
  /-- Reserved one-copy box body length before the separate sidecar. -/
  bodyCap : ℕ
  /-- Address of the literal zero word. -/
  zeroAddr : ℕ
  /-- Tail-width output words indexed by genuine global cell. -/
  tailWidths : ℕ
  /-- Reserved supplemental checker-row arena. -/
  supplement : ℕ
  /-- Address stride of that arena between global cells. -/
  supplementStride : ℕ
  /-- Address of the two supplemental counters per global cell. -/
  counters : ℕ

/-- Persistent physical output cursors across owned cells. -/
structure ReportCursor where
  /-- First unused packed metadata word. -/
  packed : ℕ
  /-- First unused five-word descriptor position. -/
  descriptors : ℕ
  /-- First unused indirect bit-address word. -/
  refs : ℕ
  /-- Number of complete operands already emitted. -/
  prior : ℕ

/-- One immutable site description, its public clone geometry, and the prescribed
use bits of the currently considered expanded assignment. -/
structure ReportBundle where
  /-- The six public physical operands read from the retained-site traversal. -/
  header : BundleHeader
  /-- The actual original factor description in the opaque box prefix. -/
  factors : List CellSparse.Factor
  /-- Listed weighted positions, with immutable one-copy relative staging lanes. -/
  positions : List Position
  /-- One true/false choice for each listed position and each copy, in that order. -/
  uses : Fin (positions.length*header.copies) → Bool

/-- An owned cell and the reports physically guessed before its private call. -/
structure ReportCell (l : ReportLayout) where
  /-- Global cell number in the prepared owned row. -/
  number : ℕ
  /-- Absolute RAM address of the cell's supplied words. -/
  external : ℕ
  /-- Number of original supplied words before the supplement. -/
  supplied : ℕ
  /-- Number of private wires before the supplied wires in the private assignment. -/
  privateWires : ℕ
  /-- First ordinal in the stable globally grouped bottom-bundle array. -/
  first : ℕ
  /-- The cell's actual retained bottom bundles in their native order. -/
  bundles : List ReportBundle
  /-- Checked gadget fields, little-endian per coordinate. -/
  counts : Fin l.gadgets → Fin l.countWidth → Bool

/-- The owned-cell ABI contains every cell, including an empty original-bundle range. -/
def ReportCell.headerWords {l : ReportLayout} (c : ReportCell l) : List ℕ :=
  [c.number,c.external,c.supplied,c.privateWires,c.first,c.first+c.bundles.length]

/-- Number of actual weighted-use bits in this bottom bundle. -/
def ReportBundle.useCount (b : ReportBundle) := b.positions.length*b.header.copies

/-- The exact compact choice stream, with each reported bit guessed once. -/
def ReportCell.bits {l : ReportLayout} (c : ReportCell l) : List Bool :=
  (List.ofFn fun g => List.ofFn (c.counts g)).flatten ++ c.bundles.flatMap (fun b => List.ofFn b.uses)

/-- Exact count-and-use width supplied to the typed task row builder. -/
def ReportCell.tailWidth {l : ReportLayout} (c : ReportCell l) : ℕ :=
  l.gadgets*l.countWidth+(c.bundles.map ReportBundle.useCount).sum

theorem ReportCell.bits_length {l : ReportLayout} (c : ReportCell l) : c.bits.length=c.tailWidth := by
  simp [bits,tailWidth,List.length_flatten,List.map_ofFn,
    Function.comp_def,List.ofFn_const]
  rfl

/-- The per-cell count writer starts immediately after the original supplied inputs. -/
def ReportCell.countFrame {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    DiagonalTallyOperandArray.Frame :=
  ⟨l.parameters,l.gadgets,l.countWidth,l.zeroAddr,q.packed,0,0,c.external+c.supplied,
    q.descriptors,q.refs,q.prior⟩

/-- A bundle's unary writer uses that site's decoded metadata and the current physical cursors. -/
def ReportBundle.frame (l : ReportLayout) (b : ReportBundle) (q : ReportCursor) (external : ℕ) :
    DiagonalTallyOperandArray.Frame :=
  ⟨l.parameters,l.gadgets,l.countWidth,l.zeroAddr,q.packed,b.positions.length,b.header.copies,
    external,q.descriptors,q.refs,q.prior⟩

/-- Reserve just the emitted words after the gadget block. -/
def ReportCursor.afterCounts (q : ReportCursor) (l : ReportLayout) : ReportCursor :=
  ⟨q.packed,q.descriptors+5*l.gadgets,q.refs+l.gadgets*l.countWidth,q.prior+l.gadgets⟩

/-- Reserve the count header, three fields per mark, and one operand per actual marked copy. -/
def ReportCursor.afterBundle (q : ReportCursor) (b : ReportBundle) : ReportCursor :=
  ⟨q.packed+1+3*b.positions.length,q.descriptors+5*b.useCount,q.refs+b.useCount,q.prior+b.useCount⟩

/-- The immutable source of the given flattened position/copy occurrence. -/
def ReportBundle.source (b : ReportBundle) (i : Fin b.useCount) : Position :=
  b.positions[i.val/b.header.copies]'(by
    have hi := i.isLt
    change i.val<b.positions.length*b.header.copies at hi
    have hp : 0<b.header.copies := by
      by_contra! hz
      have e : b.header.copies=0 := by omega
      simp [e] at hi
    exact (Nat.div_lt_iff_lt_mul hp).mpr hi)

/-- A real emitted use row, with the address of the source parameter and exponent, its
own report bit and the corresponding binary increment. -/
def ReportBundle.operand (b : ReportBundle) (q : ReportCursor) (external : ℕ) (i : Fin b.useCount) :
    Operand :=
  let a := q.packed+3*(i.val/b.header.copies)+1
  unaryOperand a (a+1) (q.refs+i.val) (external+i.val) (b.source i).parameter (b.source i).place (b.uses i)

/-- All chronological uses for the grouped bottom bundles, retaining exact physical addresses. -/
def bundleOperands : List ReportBundle → ReportCursor → ℕ → List Operand
  | [],_,_ => []
  | b::bs,q,a => List.ofFn (b.operand q a) ++ bundleOperands bs (q.afterBundle b) (a+b.useCount)

/-- The actual descriptor order of one owned cell, before the final cube suffix. -/
def ReportCell.operands {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) : List Operand :=
  (List.ofFn fun g => (c.countFrame q).countRow g (c.counts g)) ++
    bundleOperands c.bundles (q.afterCounts l) (c.external+c.supplied+l.gadgets*l.countWidth)

/-- The next owned cell inherits precisely the four advanced global cursors. -/
def ReportCell.after {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) : ReportCursor :=
  c.bundles.foldl ReportCursor.afterBundle (q.afterCounts l)

/-- The physical operand list of all owned cells in native order. -/
def cellOperands {l : ReportLayout} : List (ReportCell l) → ReportCursor → List Operand
  | [],_ => []
  | c::cs,q => c.operands q ++ cellOperands cs (c.after q)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportHeaderRun
section
/-! # Native reads of the six-word cell and bottom-bundle headers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA Packing.BottomReports

/-- The invariant frame-wide operands of the two nested scans. -/
def ReportLayout.stable (l : ReportLayout) (r : Reg → ℕ) : Prop :=
  r 2=l.control ∧ r 3=l.bundleTable ∧ r 9=l.parameters ∧ r 10=l.gadgets ∧
  r 11=l.countWidth ∧ r 12=l.zeroAddr ∧ r 17=l.fieldWidth ∧ r 23=l.fieldWidth+l.bodyCap

/-- The four output cursors at the beginning of a cell or bundle. -/
def ReportCursor.loaded (q : ReportCursor) (r : Reg → ℕ) : Prop :=
  r 20=q.packed ∧ r 30=q.descriptors ∧ r 31=q.refs ∧ r 32=q.prior

/-- The independently populated common directory and sparse-writer control scalars. -/
def ReportLayout.seed (l : ReportLayout) (q : ReportCursor) (owned : ℕ) (m : ℕ → ℕ) : Prop :=
  m (l.frame+92)=l.control ∧ m (l.frame+90)=owned ∧ m (l.frame+95)=l.parameters ∧
  m (l.frame+81)=l.zeroAddr ∧ m (l.frame+44)=q.descriptors ∧
  m (l.control+17)=l.headers ∧ m (l.control+19)=l.bundleTable ∧
  m (l.control+22)=l.countWidth ∧ m (l.control+23)=l.fieldWidth ∧ m (l.control+24)=l.bodyCap ∧
  m (l.control+25)=q.packed ∧ m (l.control+26)=q.refs ∧ m (l.control+27)=l.gadgets

/-- The compact header traversal starts with zero prior cell operands. -/
theorem prepareSetup_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (l : ReportLayout) (q : ReportCursor) (owned : ℕ) (fp : (pub 0).val=l.frame)
    (zero : q.prior=0) (seed : l.seed q owned (readings m))
    (frame : l.frame+95<2^w) (ctl : l.control+27<2^w) (data : l.headers+6*owned<2^w)
    (raw : l.fieldWidth+l.bodyCap<2^w) :
    ∃ es t, Runs pub mac prepareSetup s m es t m ∧ traceCost es ≤ prepareSetup.slots ∧
      l.stable (readings t) ∧ q.loaded (readings t) ∧
      (t 0).val=l.headers ∧ (t 1).val=l.headers+6*owned := by
  obtain ⟨ctrl,num,pars,zaddr,desc,heads,bundles,hc,field,body,packed,refs,u⟩ := seed
  simp only [readings] at ctrl num pars zaddr desc heads bundles hc field body packed refs u
  have safe : prepareSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [prepareSetup,readControl,readFrame,Code.block,Code.safeReadOnly,
      Code.evalNat,Function.update,addressOpFits,addressOp,readings,fp,ctrl,num,heads,field,body]
    omega
  obtain ⟨es,t,r,cost,eq⟩ := prepareSetup.runReadOnly pub mac m s safe
  refine ⟨es,t,r,cost,?_⟩
  change l.stable (readings t) ∧ q.loaded (readings t) ∧ readings t 0=_ ∧ readings t 1=_
  rw [eq]
  simp (config := {decide := true}) [prepareSetup,readControl,readFrame,Code.block,Code.evalNat,
    Function.update,addressOp,readings,fp,ctrl,num,pars,zaddr,desc,heads,bundles,hc,field,body,packed,
    refs,u,ReportLayout.stable,ReportCursor.loaded,zero,Nat.mul_comm 6]

/-- Local cursors immediately after reading the genuine owned header. -/
def ReportCell.entered {l : ReportLayout} (c : ReportCell l) (p : ℕ) (r : Reg → ℕ) : Prop :=
  r 0=p+6 ∧ r 7=c.number ∧ r 4=c.external+c.supplied ∧ r 15=c.privateWires ∧
  r 5=l.bundleTable+6*c.first ∧ r 6=l.bundleTable+6*(c.first+c.bundles.length) ∧
  r 22=c.external+c.supplied ∧ r 24=c.privateWires+c.supplied+l.gadgets*l.countWidth ∧
  r 8=l.supplement+c.number*l.supplementStride ∧ r 28=l.supplement+c.number*l.supplementStride ∧
  r 29=0 ∧ r 21=0

/-- All header arithmetic and native array cursors fit in this cell. -/
def ReportCell.headerFits {l : ReportLayout} (c : ReportCell l) (p w : ℕ) : Prop :=
  l.control+13<2^w ∧ p+6<2^w ∧ c.external+c.supplied<2^w ∧
  c.privateWires+c.supplied+l.gadgets*l.countWidth<2^w ∧
  l.bundleTable+6*(c.first+c.bundles.length)<2^w ∧ l.supplement+c.number*l.supplementStride<2^w

/-- Reading the actual compact row, without consulting the later typed task's extent,
provides the canonical private and external addresses for its own supplement. -/
theorem enterCell_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (l : ReportLayout) (c : ReportCell l) (p : ℕ)
    (hp : (s 0).val=p) (hs : l.stable (readings s)) (fit : c.headerFits p w)
    (supp : (m (l.control+12)).val=l.supplement) (stride : (m (l.control+13)).val=l.supplementStride)
    (row : CellPacket.WordsAt (readings m) p c.headerWords) :
    ∃ es t, Runs pub mac enterCell s m es t m ∧ traceCost es ≤ enterCell.slots ∧ c.entered p (readings t) := by
  obtain ⟨ctl,btable,_,u,Hc,_,_,_⟩ := hs
  simp only [readings] at ctl btable u Hc
  obtain ⟨hctl,hend,hext,hprivate,hpast,hsupp⟩ := fit
  have r0 := row ⟨0,by simp [ReportCell.headerWords]⟩
  have r1 := row ⟨1,by simp [ReportCell.headerWords]⟩
  have r2 := row ⟨2,by simp [ReportCell.headerWords]⟩
  have r3 := row ⟨3,by simp [ReportCell.headerWords]⟩
  have r4 := row ⟨4,by simp [ReportCell.headerWords]⟩
  have r5 := row ⟨5,by simp [ReportCell.headerWords]⟩
  simp [ReportCell.headerWords,readings] at r0 r1 r2 r3 r4 r5
  have hw : w≠0 := by rintro rfl; simp at hend
  have safe : enterCell.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [enterCell,consume,readControl,Code.block,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,addressOp,readings,hp,ctl,btable,u,Hc,r0,r1,r2,r3,r4,r5,supp,stride,hw,
      Nat.add_assoc,Nat.mul_comm _ 6]
    omega
  obtain ⟨es,t,r,cost,eq⟩ := enterCell.runReadOnly pub mac m s safe
  refine ⟨es,t,r,cost,?_⟩
  rw [eq]
  simp (config := {decide := true}) [ReportCell.entered,enterCell,consume,readControl,Code.block,Code.evalNat,
    Function.update,addressOp,readings,hp,ctl,btable,u,Hc,r0,r1,r2,r3,r4,r5,supp,stride,Nat.add_assoc,
    Nat.mul_comm _ 6]

/-- The public six-word bundle row supplies exactly the addresses and dimensions used by the
private row writer. Its sidecar is at the fixed offset from the *delivered* site address. -/
theorem enterBundle_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (b : BundleHeader) (p skip : ℕ) (hp : (s 5).val=p) (hs : (s 23).val=skip)
    (hend : p+6<2^w) (hraw : b.siteSlot+skip<2^w) (row : CellPacket.WordsAt (readings m) p b.words) :
    ∃ es t, Runs pub mac enterBundle s m es t m ∧ traceCost es ≤ enterBundle.slots ∧
      (t 5).val=p+6 ∧ (t 16).val=b.siteSlot+skip ∧ (t 21).val=b.copies ∧
      (t 25).val=b.boxBase ∧ (t 26).val=b.stride ∧ (t 27).val=b.cap ∧ (t 19).val=b.orig := by
  have r0 := row ⟨0,by simp [BundleHeader.words]⟩
  have r1 := row ⟨1,by simp [BundleHeader.words]⟩
  have r2 := row ⟨2,by simp [BundleHeader.words]⟩
  have r3 := row ⟨3,by simp [BundleHeader.words]⟩
  have r4 := row ⟨4,by simp [BundleHeader.words]⟩
  have r5 := row ⟨5,by simp [BundleHeader.words]⟩
  simp [BundleHeader.words,readings] at r0 r1 r2 r3 r4 r5
  have hw : w≠0 := by rintro rfl; simp at hend
  have safe : enterBundle.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [enterBundle,consume,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
      readings,hw,hp,hs,r0,Nat.add_assoc]; omega
  obtain ⟨es,t,r,cost,eq⟩ := enterBundle.runReadOnly pub mac m s safe
  refine ⟨es,t,r,cost,?_⟩
  change readings t 5=_ ∧ readings t 16=_ ∧ readings t 21=_ ∧ readings t 25=_ ∧
    readings t 26=_ ∧ readings t 27=_ ∧ readings t 19=_
  rw [eq]
  simp (config := {decide := true}) [enterBundle,consume,Code.block,Code.evalNat,Function.update,
    addressOp,readings,hp,hs,r0,r1,r2,r3,r4,r5,Nat.add_assoc]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteReportPermutation
section
/-! # Guessing bit-major field claims with the native count-bit loop

The native report loop guesses a flat word of fresh bits. The ordinary
gadget-major row decoder and the finite-field bit-major row decoder index
that same word in different rectangular shapes. Their bijection is exact
for every field cardinality and every subtotal width, including width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteScalarRounds

open DiagonalTallyCellReports

/-- Rectangular index change that preserves the actual flat ordinal. -/
def reorder (m n : ℕ) : (Fin m × Fin n) ≃ (Fin n × Fin m) :=
  finProdFinEquiv.trans ((finCongr (Nat.mul_comm m n)).trans finProdFinEquiv.symm)

/-- Interpret a bit-major count table in the indices expected by the native report
guess loop. The map permutes coordinates, preserving every possible choice word. -/
def nativeCounts (m n : ℕ) : (Fin m → Fin n → Bool) ≃ (Fin m → Fin n → Bool) where
  toFun f := fun i j => let a := reorder m n (i,j); f a.2 a.1
  invFun f := fun i j => let a := (reorder m n).symm (j,i); f a.1 a.2
  left_inv f := by funext i j; simp
  right_inv f := by funext i j; simp

theorem ordinal {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i,j)).val = i.val*n+j.val := by change _+_*_=_; ring

/-- Chronological row-major reading of the permuted counts gives exactly the
bit-major physical field payload accepted by the scalar tape table. -/
theorem nativeCounts_flatten (F : Type*) [Fintype F] {d : ℕ} (c : Index F → Fin d → Bool) :
    (List.ofFn fun v : Index F => List.ofFn ((nativeCounts (Fintype.card F) d c) v)).flatten = stream F c := by
  let q := Fintype.card F
  let read (k : Fin (q*d)) := let z : Fin d × Fin q := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm q d) k); c z.2 z.1
  have first : (List.ofFn fun v : Fin q => List.ofFn ((nativeCounts q d c) v)).flatten = List.ofFn read := by
    rw [List.ofFn_mul]
    congr 2
    funext v
    apply congrArg List.ofFn
    funext j
    change read (finProdFinEquiv (v,j)) = read ⟨v.val*d+j.val,_⟩
    exact congrArg read (Fin.ext (ordinal v j))
  rw [first,List.ofFn_mul',stream]
  congr 2
  funext j
  apply congrArg List.ofFn
  funext v
  have fits : q*j.val+v.val < q*d := by
    simpa only [ordinal,Nat.mul_comm j.val q,Nat.mul_comm d q] using (finProdFinEquiv (j,v)).isLt
  have same : Fin.cast (Nat.mul_comm q d) (⟨q*j.val+v.val,fits⟩ : Fin (q*d)) = finProdFinEquiv (j,v) := by
    apply Fin.ext
    change q*j.val+v.val = _
    rw [ordinal,Nat.mul_comm q j.val]
  simp only [read,same,Equiv.symm_apply_apply]

/-- In the finite-field branch, all the native count guesses give the one canonical
bit-major exterior suffix. Empty weighted-use fields contribute no extra bits. -/
theorem report_bits {F : Type*} [Fintype F] (l : ReportLayout) (r : ReportCell l) (g : l.gadgets=Fintype.card F)
    (c : Index F → Fin l.countWidth → Bool)
    (counts : ∀ v j, r.counts v j=nativeCounts (Fintype.card F) l.countWidth c (Fin.cast g v) j)
    (use : ∀ b ∈ r.bundles, b.useCount=0) : r.bits = stream F c := by
  have empty : (r.bundles.flatMap (fun b => List.ofFn b.uses)) = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [List.length_flatMap]
    apply List.sum_eq_zero_iff.mpr
    intro k hk
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hk
    rw [List.length_ofFn]; exact use _ hb
  rw [ReportCell.bits,empty,List.append_nil,←nativeCounts_flatten F c]
  apply congrArg List.flatten
  simpa only [List.ofFn_congr g,Fin.cast_cast,Fin.cast_refl,id] using congrArg List.ofFn (show
    (fun v : Fin l.gadgets => List.ofFn (r.counts v)) =
      (fun v : Fin l.gadgets => List.ofFn ((nativeCounts (Fintype.card F) l.countWidth c) (Fin.cast g v))) from
    funext fun v => congrArg List.ofFn (funext (counts v)))

end FiniteScalarRounds

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalCellOperandOrder
section
/-! # The actual descriptor order of a processor's tally scanner

The writer emits each owned cell's reported counts before that cell's unary
positions, then emits its routed cube lookups. Moving the unary rows to the
front for the mathematical sum preserves the multiset of coordinate and value
pairs, even when many copies report the same parameter or a zero increment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.TapeWord DiagonalTallyMaterialize

/-- The actual source parameter, exponent and use bit of one marked copy. -/
def ReportBundle.usePair (b : ReportBundle) (i : Fin b.useCount) : ℕ × ℕ :=
  ((b.source i).parameter,if b.uses i then 2^(b.source i).place else 0)

/-- The true ordered sequence of binary increments for all marked copies in a cell. -/
def ReportCell.usePairs {l : ReportLayout} (c : ReportCell l) : List (ℕ × ℕ) :=
  c.bundles.flatMap fun b => List.ofFn b.usePair

/-- The checked little-endian gadget count fields of the same cell. -/
def ReportCell.countPairs {l : ReportLayout} (c : ReportCell l) : List (ℕ × ℕ) :=
  List.ofFn fun g : Fin l.gadgets => (l.parameters+g.val,value (List.ofFn (c.counts g)))

/-- Indirect RAM pointers, which advance separately at each bundle, give the designated
binary increment for each actual chronological report. -/
theorem bundleOperands_pairs (bs : List ReportBundle) (q : ReportCursor) (a : ℕ) :
    (bundleOperands bs q a).map Operand.pair = bs.flatMap (fun b => List.ofFn b.usePair) := by
  induction bs generalizing q a with
  | nil => rfl
  | cons b bs ih =>
    simp only [bundleOperands,List.map_append,List.map_ofFn,List.flatMap_cons,ih]
    exact congrArg (· ++ _) (congrArg List.ofFn (funext fun i =>
      unaryOperand_pair _ _ _ _ _ _ (b.uses i)))

/-- Every count operand uses its physical absolute source addresses and decodes the
same little-endian bits the private directory checked. -/
theorem ReportCell.operand_pairs {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    (c.operands q).map Operand.pair = c.countPairs ++ c.usePairs := by
  rw [ReportCell.operands,List.map_append,List.map_ofFn,bundleOperands_pairs]
  exact congrArg (· ++ _) (congrArg List.ofFn (funext fun g => (c.countFrame q).count_pair g (c.counts g)))

/-- Reorder the emitted absolute-address descriptors of all owned cells, preserving
every repeated pair. The native writer itself still traverses the cells in order. -/
theorem cellOperands_pairs_perm {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    ((cellOperands cs q).map Operand.pair).Perm
      (cs.flatMap ReportCell.usePairs ++ cs.flatMap ReportCell.countPairs) := by
  induction cs generalizing q with
  | nil => rfl
  | cons c cs ih =>
    rw [cellOperands,List.map_append,ReportCell.operand_pairs]
    simp only [List.flatMap_cons,List.append_assoc]
    let swap : (c.countPairs ++ (c.usePairs ++ cs.flatMap ReportCell.usePairs)).Perm
        ((c.usePairs ++ cs.flatMap ReportCell.usePairs) ++ c.countPairs) := List.perm_append_comm
    have moved := swap.append_right (cs.flatMap ReportCell.countPairs)
    apply (List.Perm.append_left _ (List.Perm.append_left _ (ih (c.after q)))).trans
    simpa only [List.append_assoc] using moved

variable {l : ReportLayout} {Site : Type*} [Fintype Site]
    (c : ReportCell l) (cell : Cube.Physical.NativeLedger.CellRead Site l.gadgets)
    (fields : cell.directory.reportedCounts = countFields (c.privateWires+c.supplied) l.gadgets l.countWidth)
    (source : ∀ g j, c.counts g j = cell.bank (c.privateWires+c.supplied+g.val*l.countWidth+j.val))

include source fields in
/-- The physical scanner's absolute-address count row agrees with the relative private
directory's reported field, and therefore with the sum of this cell's original site IDs. -/
theorem countPair_siteSum (g : Fin l.gadgets) (q : ReportCursor) :
    ((c.countFrame q).countRow g (c.counts g)).pair =
      (l.parameters+g.val,∑ v : Site, ((cell.observed v).filterMap Prod.snd).count g.val) := by
  have valid : CellSparse.countsValid cell.bank cell.directory.reportedCounts
      ((List.ofFn cell.order).flatMap cell.observed) := by
    by_contra hn
    apply cell.pass
    simp [CellSparse.Directory.weight,cell.reads,hn]
  rw [show c.counts g = fun j => cell.bank (c.privateWires+c.supplied+g.val*l.countWidth+j.val)
    from funext (source g)]
  refine ((c.countFrame q).count_pair_checked g _ cell.bank cell.directory fields _ valid).trans ?_
  rw [CellSparse.count_site_ids,List.map_ofFn,List.sum_ofFn]
  exact congrArg (Prod.mk _) (cell.order.sum_comp (fun v => ((cell.observed v).filterMap Prod.snd).count g.val))

/-- Source ordinal of a physical unary report, distinguishing cells, bundle occurrences,
and every original position/copy pair even when the stored values agree. -/
abbrev UseOccurrence {l : ReportLayout} (cs : List (ReportCell l)) :=
  (i : Fin cs.length) × (j : Fin cs[i].bundles.length) × Fin cs[i].bundles[j].useCount

/-- The parameter and binary increment read at this genuine report position. -/
def occurrencePair {l : ReportLayout} (cs : List (ReportCell l)) (u : UseOccurrence cs) : ℕ × ℕ :=
  cs[u.1].bundles[u.2.1].usePair u.2.2

private theorem count_flatMap {α β : Type*} [BEq β] (xs : List α) (f : α → List β) (p : β) :
    (xs.flatMap f).count p = ∑ i : Fin xs.length, (f xs[i]).count p := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change (List.flatMap f (x::xs)).count p = ∑ i : Fin (xs.length+1), (f (x::xs)[i]).count p
    rw [List.flatMap_cons,List.count_append,Fin.sum_univ_succ,ih]
    rfl

private theorem count_ofFn {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α] {n : ℕ} (f : Fin n → α) (x : α) :
    (List.ofFn f).count x = ∑ i, if f i = x then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ,List.count_cons,ih]
    simp only [beq_iff_eq]
    by_cases h : f 0 = x
    · rw [h]; simp only [ite_true]; omega
    · simp only [h,ite_false,Nat.add_zero,Nat.zero_add]

/-- Exact resource charge of the physical sparse report stream. -/
theorem occurrence_card {l : ReportLayout} (cs : List (ReportCell l)) :
    Fintype.card (UseOccurrence cs) = ∑ i : Fin cs.length, ∑ j : Fin cs[i].bundles.length,
      cs[i].bundles[j].useCount := by
  simp only [UseOccurrence,Fintype.card_sigma,Fintype.card_fin]

/-- Moving actual report rows to any enumeration of their original power slots preserves
the exact coordinate/value pairs, including repeated and rejected-bit contributions. -/
theorem usePairs_perm {l : ReportLayout} {Slots : Type*} [Fintype Slots] {n : ℕ}
    (cs : List (ReportCell l)) (source : UseOccurrence cs ≃ Slots)
    (order : Fin n ≃ Slots) (read : Slots → ℕ × ℕ)
    (aligned : ∀ u, occurrencePair cs u = read (source u)) :
    (cs.flatMap ReportCell.usePairs).Perm (List.ofFn fun j => read (order j)) := by
  apply List.perm_iff_count.mpr
  intro p
  let term (u : Slots) : ℕ := if read u = p then 1 else 0
  have natural : (cs.flatMap ReportCell.usePairs).count p =
      ∑ u : UseOccurrence cs, if occurrencePair cs u = p then 1 else 0 := by
    simp only [count_flatMap,ReportCell.usePairs,count_ofFn,UseOccurrence,Fintype.sum_sigma,occurrencePair]
    congr 1
  rw [natural,count_ofFn]
  simp_rw [aligned]
  exact (source.sum_comp term).trans (order.sum_comp term).symm

/-- The same incidence identification gives a uniform upper bound on the number of
actual unary descriptor writes, without scanning every parameter at every cell. -/
theorem useCount_le {l : ReportLayout} {Slots : Type*} [Fintype Slots]
    (cs : List (ReportCell l)) (source : UseOccurrence cs ↪ Slots) :
    (∑ i : Fin cs.length, ∑ j : Fin cs[i].bundles.length, cs[i].bundles[j].useCount) ≤ Fintype.card Slots :=
  (occurrence_card cs).symm.le.trans (Fintype.card_le_of_injective _ source.injective)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalReportLedger
section
/-! # The complete emitted report and cube descriptor list has the physical path tally

A private cell checks its own reported digit addresses while the scanner uses
absolute RAM addresses. The two operands are compared only by their coordinate
and natural value. The proof also permits repeated, equal cube IDs and zero
unary increments at different true report positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open Crossing Diagonal Diagonal.CellEntries DiagonalTallyMaterialize DiagonalTallyCellReports
open scoped BigOperators Classical

variable {l : ReportLayout} {n d blocks b h K s D B T : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] {N : Network D P bits} {cell : N.Site → Cell}
variable (tags : N.Tables (Entry (Fin l.parameters) (Fin l.gadgets)))
    (pos : Packet n d blocks → TableEntry n b h K s → Fin l.gadgets)
    (words : PowerWords (Fin T) (Fin l.parameters) (Fin l.gadgets) B N tags)
    (label : Cell → Label (n+1) d) (team : Fin d → Fin T)
    (a : Path N cell n d blocks b h K s) (t : Fin T)
    (o : Orders tags words label team a t)
    (uses : PowerSlot (Fin T) (Fin l.parameters) B → UseRead)
    (cells : ∀ c : Cell, CellRead {v : N.Site // cell v = c} l.gadgets)
    (packets : Packet n d blocks × Vertex (n+1) → PacketRead)
    (reports : Cell → ReportCell l)

/-- The actual compact team-cell enumeration used by its native report writer. -/
noncomputable abbrev teamReports := List.ofFn fun j => reports (o.cells j).val

omit [DecidableEq Cell] [Fintype Cell] in
/-- Every checked physical count row has the same arithmetic content as the
relative digit words of the merged private checker. -/
theorem reportCountPairs (c : Cell)
    (fields : (cells c).directory.reportedCounts =
      countFields ((reports c).privateWires+(reports c).supplied) l.gadgets l.countWidth)
    (data : ∀ g j, (reports c).counts g j =
      (cells c).bank ((reports c).privateWires+(reports c).supplied+g.val*l.countWidth+j.val))
    (q : ReportCursor) :
    (reports c).countPairs = List.ofFn fun g => ((cells c).operand l.parameters g).pair := by
  apply congrArg List.ofFn
  funext g
  let f := (reports c).countFrame q
  exact (f.count_pair g ((reports c).counts g)).symm.trans
    ((countPair_siteSum (reports c) (cells c) fields data g q).trans ((cells c).operand_pair l.parameters g).symm)

omit [Fintype Cell] [DecidableEq Cell] in
/-- The true native chronological descriptor list can be used directly in
the allocated natural tally theorem. Its reported count fields are forced by the
passing private directory, its unary slots are identified once each in the physical
sidecars and its last words are the actual routed packet lookups. -/
theorem emittedPairs_perm (q : ReportCursor) (cube : Fin o.nVertex → Operand)
    (source : UseOccurrence (teamReports tags words label team a t o reports) ≃
      {i // routedPowerOwner tags words label team a i = t})
    (align : ∀ u, let i := (source u).val
      occurrencePair (teamReports tags words label team a t o reports) u =
        (i.2.1.val,if (uses i).bit then 2^i.2.2.val else 0))
    (fields : ∀ c, (cells c).directory.reportedCounts =
      countFields ((reports c).privateWires+(reports c).supplied) l.gadgets l.countWidth)
    (data : ∀ c g j, (reports c).counts g j =
      (cells c).bank ((reports c).privateWires+(reports c).supplied+g.val*l.countWidth+j.val))
    (lookup : ∀ j, (cube j).pair = (l.parameters+(pathPacketID pos a (o.vertices j).val).val,1)) :
    ((cellOperands (teamReports tags words label team a t o reports) q ++ List.ofFn cube).map Operand.pair).Perm
      ((operands tags pos words label team a t o uses cells packets).map Operand.pair) := by
  let cs := teamReports tags words label team a t o reports
  let val := fun i : {i // routedPowerOwner tags words label team a i = t} =>
    (i.val.2.1.val,if (uses i.val).bit then 2^i.val.2.2.val else 0)
  have hu := usePairs_perm cs source o.uses val align
  have hc : cs.flatMap ReportCell.countPairs =
      (List.ofFn fun j => List.ofFn fun g => ((cells (o.cells j).val).operand l.parameters g).pair).flatten := by
    rw [List.flatMap_def,List.map_ofFn]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext j
    exact reportCountPairs cells reports _ (fields _) (data _) q
  have hp : (List.ofFn cube).map Operand.pair =
      List.ofFn fun j => (l.parameters+(pathPacketID pos a (o.vertices j).val).val,1) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext lookup)
  rw [List.map_append,hp,operands]
  simp only [List.map_append,List.map_flatten,List.map_ofFn,Function.comp_def,unaryOperand_pair,packetOperand_pair]
  apply List.Perm.append_right
  apply (cellOperands_pairs_perm cs q).trans
  rw [hc]
  exact hu.append_right _

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalChronologicalUseRead
section
/-! # Addressing a numbered power slot at its actual native report occurrence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open DiagonalTallyCellReports DiagonalTallyMaterialize
open scoped Classical

variable {l : ReportLayout}

/-- The physical cursor before this cell and bundle, including all preceding
count fields and listed copies. All four addresses are the ones used by the
native unary operand writer. -/
def occurrenceRead (reports : List (ReportCell l)) (start : ReportCursor) (u : UseOccurrence reports) : UseRead :=
  let cell := reports[u.1]
  let bundle := cell.bundles[u.2.1]
  let q := (reports.take u.1.val).foldl (fun q c => c.after q) start
  let earlier := cell.bundles.take u.2.1.val
  let atBundle := earlier.foldl ReportCursor.afterBundle (q.afterCounts l)
  let atBit := cell.external+cell.supplied+l.gadgets*l.countWidth+(earlier.map ReportBundle.useCount).sum
  let param := atBundle.packed+3*(u.2.2.val/bundle.header.copies)+1
  ⟨param,param+1,atBundle.refs+u.2.2.val,atBit+u.2.2.val,bundle.uses u.2.2⟩

/-- A zero increment at a real report position is equivalent to a false use
bit, since every binary place has positive weight. -/
theorem occurrenceRead_bit {reports : List (ReportCell l)} (start : ReportCursor) (u : UseOccurrence reports)
    (param place : ℕ) (active : Bool)
    (pair : occurrencePair reports u = (param,if active then 2^place else 0)) :
    (occurrenceRead reports start u).bit = active := by
  have value := congrArg Prod.snd pair
  let b := reports[u.1].bundles[u.2.1]
  change (if b.uses u.2.2 then 2^(b.source u.2.2).place else 0) =
    (if active then 2^place else 0) at value
  change b.uses u.2.2=active
  cases h : b.uses u.2.2 <;> cases active <;> simp_all
  exact (Nat.ne_of_lt (Nat.two_pow_pos place)) value

variable {Team Slot : Type*} (owner : Slot → Team) (reports : Team → List (ReportCell l))
    (cursor : Team → ReportCursor) (source : ∀ t,UseOccurrence (reports t) ≃ {i : Slot // owner i=t})

/-- Decode each slot in the report list of the processor that currently owns
its physical site. This retains the actual bit pointer even when that bit is zero. -/
noncomputable def ownedOccurrenceRead (i : Slot) : UseRead :=
  occurrenceRead (reports (owner i)) (cursor (owner i)) ((source (owner i)).symm ⟨i,rfl⟩)

/-- Agreement at each emitted position supplies the native use bit for every
mathematical slot, through the inverse of its actual owning report directory. -/
theorem ownedOccurrenceRead_bit (param place : Slot → ℕ) (active : Slot → Bool)
    (aligned : ∀ t u, let i := (source t u).val
      occurrencePair (reports t) u = (param i,if active i then 2^(place i) else 0))
    (i : Slot) : (ownedOccurrenceRead owner reports cursor source i).bit = active i := by
  let u := (source (owner i)).symm ⟨i,rfl⟩
  have pair := aligned (owner i) u
  dsimp only at pair
  rw [show (source (owner i) u).val=i by exact congrArg Subtype.val ((source (owner i)).apply_symm_apply _)] at pair
  exact occurrenceRead_bit _ u _ _ _ pair

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportMemory
section
/-! # Chronological memory images of the compact cell report traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyBits TallySidecar Packing.BottomReports


/-- The decoded sidecar's chronological word writes have exactly the literal natural values. -/
theorem packed_readings {w : ℕ} (m : Memory w) (a H : ℕ) (ps : List Position) (hw : H ≤ w)
    (valid : Fits H ps) :
    readings (outputMemory m a (words H ps))=Writer.write (readings m) a (fields ps) := by
  funext k
  have len : (words H ps).length=(fields ps).length := by simp [words]
  by_cases here : a ≤ k ∧ k<a+(fields ps).length
  · let i : Fin (fields ps).length := ⟨k-a,by omega⟩
    have eq : k=a+i.val := by dsimp [i]; omega
    rw [eq,Writer.write_read]
    exact OAI.Computability.BorderVNP.Packing.BottomReports.Writer.decoded_field m a H ps hw valid _ i.isLt
  · have ho : k<a ∨ a+(fields ps).length ≤ k := by omega
    rw [Writer.write_outside _ _ _ _ ho]
    exact congrArg Fin.val (outputMemory_outside _ _ _ _ (len ▸ ho))

/-- Physical guesses write the specified bit values, once at each consecutive address. -/
theorem guessed_readings {w : ℕ} (m : Memory w) (a : ℕ) (bs : List Bool) (hw : 1<2^w) :
    readings (putBits m a bs)=Writer.write (readings m) a (bs.map Bool.toNat) := by
  funext k
  by_cases here : a ≤ k ∧ k<a+bs.length
  · let i : Fin bs.length := ⟨k-a,by omega⟩
    let j : Fin (bs.map Bool.toNat).length := ⟨i.val,by simp⟩
    have eq : k=a+i.val := by dsimp [i]; omega
    rw [eq,show a+i.val=a+j.val by rfl,Writer.write_read]
    change (putBits m a bs (a+i.val)).val=(bs.map Bool.toNat)[i.val]
    rw [putBits_get,wordBit_val hw,List.getElem_map]
  · have ho : k<a ∨ a+bs.length ≤ k := by omega
    rw [Writer.write_outside _ _ _ _ (by simpa using ho)]
    exact congrArg Fin.val (putBits_outside _ _ _ _ ho)

/-- Cursors for one cell's compact tail, its binding packet and the persistent operand arrays. -/
structure LocalReportCursor extends ReportCursor where
  /-- Absolute next use-bit address in the team's supplied array. -/
  external : ℕ
  /-- Corresponding use address in the complete private assignment. -/
  privateUse : ℕ
  /-- Current output position within this cell's supplemental packet. -/
  supplement : ℕ
  /-- Number of supplemental checker records already emitted. -/
  previousRows : ℕ

/-- Exact local state advance from one genuine original bundle. -/
def LocalReportCursor.advance (a : LocalReportCursor) (b : ReportBundle) : LocalReportCursor :=
  ⟨a.toReportCursor.afterBundle b,a.external+b.useCount,a.privateUse+b.useCount,
    a.supplement+9*b.positions.length+6,a.previousRows+b.positions.length+1⟩

/-- One private box's staged lane in the immutable scalar field order. -/
def ReportBundle.relative (b : ReportBundle) (i : ℕ) := ((b.positions[i]?).map Position.stagedReportRel).getD 0

/-- Public strided checker rows emitted for this original bundle. -/
def ReportBundle.rows (b : ReportBundle) (q : LocalReportCursor) : List CellSparse.Record :=
  let f := b.header.writer q.packed q.privateUse q.supplement q.previousRows
  f.rows b.relative b.positions.length ++ [f.zeroRow b.positions.length]

/-- Exact numerical memory image of the native bundle's three distinct outputs. -/
def ReportBundle.image (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor) (m : ℕ → ℕ) : ℕ → ℕ :=
  let packed := Writer.write m q.packed (fields b.positions)
  let checked := Writer.write packed q.supplement ((b.rows q).flatMap CellSparse.Packet.record)
  (b.frame l q.toReportCursor q.external).image .unary checked

/-- The local register contents at the start of a genuine bundle iteration. -/
def LocalReportCursor.ready (q : LocalReportCursor) (l : ReportLayout) (p stop : ℕ) (r : Reg → ℕ) : Prop :=
  l.stable r ∧ q.toReportCursor.loaded r ∧ r 5=p ∧ r 6=stop ∧ r 22=q.external ∧
    r 24=q.privateUse ∧ r 28=q.supplement ∧ r 29=q.previousRows

/-- The scalar address and capacity bounds for the true sidecar and its compact outputs. -/
structure ReportBundle.Input {w : ℕ} (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor)
    (p description : ℕ) (m : ℕ → ℕ) : Prop where
  /-- The six-word row produced by the genuine public placement and stable grouping. -/
  header : CellPacket.WordsAt m p b.header.words
  /-- The complete private string, including its actual opaque box and marked site rows. -/
  received : ∀ j : Fin description, m (b.header.siteSlot+j.val)=
    (CellSparse.Packet.Source.siteWithTally l.fieldWidth l.bodyCap b.factors (bits l.fieldWidth b.positions) j).toNat
  /-- The opaque prefix fits in its common reservation. -/
  bodyRoom : (CellSparse.Packet.Source.boxBody b.factors).length ≤ l.bodyCap
  /-- Actual marked metadata fits in the delivered site slice. -/
  descriptionRoom : l.fieldWidth+l.bodyCap+(bits l.fieldWidth b.positions).length ≤ description
  /-- The site metadata width fits a machine word. -/
  width : l.fieldWidth ≤ w
  /-- All immutable numeric metadata fields fit in their declared bit width. -/
  values : TallySidecar.Fits l.fieldWidth b.positions
  /-- The physical public header fits. -/
  headerEnd : p+6<2^w
  /-- The supplied literal description interval fits. -/
  rawEnd : b.header.siteSlot+description<2^w
  /-- The packed metadata and raw literal intervals are disjoint. -/
  rawPacked : b.header.siteSlot+description ≤ q.packed ∨
    q.packed+1+3*b.positions.length ≤ b.header.siteSlot
  /-- Strided row writer bounds from the actual geometry and immutable marked positions. -/
  rowFit : (b.header.writer q.packed q.privateUse q.supplement q.previousRows).Fits w
    b.positions.length b.relative
  /-- Every indirect address and operand-count update fits. -/
  operandFit : (b.frame l q.toReportCursor q.external).Fits .unary w
  /-- The first packed scalar survives both later output arrays. -/
  outputAfter : q.packed<q.refs ∧ q.packed<q.descriptors

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportBundleStep
section
/-! # Consuming a real retained-site header and its delivered private payload -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyBits TallySidecar Packing.BottomReports

/-- Registers with fixed input data throughout the cell traversal. -/
def stableRegs : List Reg := [2,3,9,10,11,12,17,23]

/-- The layout-wide input registers remain available across native fragments that do not write them. -/
theorem ReportLayout.stable_after {w : ℕ} (l : ReportLayout) {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {c : Code} {s m es t mt} (r : Runs pub mac c s m es t mt)
    (hs : l.stable (readings s)) (kept : stableRegs.all c.keeps=true) : l.stable (readings t) := by
  have eq (j : Reg) (hj : j∈stableRegs) : readings t j=readings s j :=
    congrArg Fin.val (r.keepsReg ((List.all_eq_true.mp kept) j hj))
  simpa only [ReportLayout.stable,eq 2 (by decide),eq 3 (by decide),eq 9 (by decide),eq 10 (by decide),
    eq 11 (by decide),eq 12 (by decide),eq 17 (by decide),eq 23 (by decide)] using hs

/-- Explicit tick allowance charged to one source description and its actual weighted copies. -/
def ReportBundle.cost (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor) :=
  enterBundle.slots + (TallySidecar.headerSetup.slots+DiagonalTallyBits.ticks 1 l.fieldWidth+rowsSetup.slots+
  DiagonalTallyBits.ticks (3*b.positions.length) l.fieldWidth + (28*b.positions.length+23)+
  (b.frame l q.toReportCursor q.external).cost .unary+advancePacked.slots)

/-- One whole bundle iteration consumes the genuine six-word geometry row and opaque site
string. The next cursor state and numerical memory image contain no predicted reads. -/
theorem ReportBundle.runs {w : ℕ} (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor)
    (p stop description : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (ready : q.ready l p stop (readings s)) (input : b.Input (w := w) l q p description (readings m)) :
    ∃ es t mt, Runs pub mac bundleReports s m es t mt ∧ traceCost es ≤ b.cost l q ∧
      (q.advance b).ready l (p+6) stop (readings t) ∧ readings mt=b.image l q (readings m) := by
  obtain ⟨stable,loaded,ptr,stopReg,ext,priv,supp,rows⟩ := ready
  obtain ⟨ctrl,tab,params,gadgets,width,zero,H,skip⟩ := stable
  obtain ⟨packed,descs,refs,prior⟩ := loaded
  have data := input.descriptionRoom
  have rawEnd := input.rawEnd
  obtain ⟨a,t₁,r₁,c₁,next,site,copies,base,stride,cap,orig⟩ :=
    enterBundle_runs pub mac s m b.header p _ ptr skip input.headerEnd (by omega) input.header
  let f := b.frame l q.toReportCursor q.external
  let g := b.header.writer q.packed q.privateUse q.supplement q.previousRows
  have keep (j : Reg) (hj : enterBundle.keeps j=true) : readings t₁ j=readings s j :=
    congrArg Fin.val (r₁.keepsReg hj)
  have lf : f.Loaded (readings t₁) := ⟨(keep 9 (by decide)).trans params,(keep 10 (by decide)).trans gadgets,
    (keep 11 (by decide)).trans width,(keep 12 (by decide)).trans zero,(keep 20 (by decide)).trans packed,
    copies,(keep 22 (by decide)).trans ext,(keep 30 (by decide)).trans descs,(keep 31 (by decide)).trans refs,
    (keep 32 (by decide)).trans prior⟩
  have lg : g.loaded (.ofWords t₁ m) := ⟨⟨orig,(keep 20 (by decide)).trans packed,copies,base,stride,cap⟩,
    (keep 24 (by decide)).trans priv,(keep 28 (by decide)).trans supp,(keep 29 (by decide)).trans rows⟩
  have raw := delivered_words m b.header.siteSlot l.fieldWidth l.bodyCap b.factors b.positions
    input.bodyRoom input.descriptionRoom input.received
  have len := bits_length l.fieldWidth b.positions
  have rawRoom : b.header.siteSlot+l.fieldWidth+l.bodyCap+(1+3*b.positions.length)*l.fieldWidth<2^w := by
    rw [← Nat.mul_comm,← len]; omega
  have sideRoom := input.operandFit.sideEnd
  change q.packed+1+3*b.positions.length<2^w at sideRoom
  have apart := input.rawPacked
  have rawSep : b.header.siteSlot+l.fieldWidth+l.bodyCap+(1+3*b.positions.length)*l.fieldWidth ≤ q.packed ∨
      q.packed+(1+3*b.positions.length) ≤ b.header.siteSlot+l.fieldWidth+l.bodyCap := by
    rw [← Nat.mul_comm,← len]; omega
  obtain ⟨e,t,mt,r₂,c₂,img,post⟩ := bundleKernel_runs pub mac t₁ m f g _ _ b.positions b.relative lf lg
    input.operandFit input.rowFit rfl (by simpa [Nat.add_assoc] using site) ((keep 17 (by decide)).trans H)
    input.width rawRoom (by change q.packed+(1+3*b.positions.length)<2^w; omega)
    rawSep
    input.values raw (fun i hi => by simp [ReportBundle.relative,List.getElem?_eq_getElem hi])
    input.outputAfter.1 input.outputAfter.2
  have run := r₁.seq r₂
  refine ⟨_,t,mt,run,?_,?_,?_⟩
  · rw [show traceCost (a++e)=traceCost a+traceCost e from VPVNP.RAMBuckets.cost_append ..]
    exact Nat.add_le_add c₁ c₂
  · refine ⟨l.stable_after run ⟨ctrl,tab,params,gadgets,width,zero,H,skip⟩ (by decide),
      ⟨post.packed,post.descriptors,post.refs,post.operands⟩,?_,?_,post.external,
      post.privateUse,post.supplement,post.supplementCount⟩
    · exact (congrArg Fin.val (r₂.keepsReg (by decide))).trans next
    · exact (congrArg Fin.val (run.keepsReg (by decide))).trans stopReg
  · rw [img]
    unfold bundleImage ReportBundle.image
    rw [packed_readings _ _ _ _ input.width input.values]
    rfl

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportPublish
section
/-! # Publishing supplemental counters and guessing the actual compact report bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM Packing.BottomReports

/-- Actual terminal register values after the cell's count and bundle writers. -/
structure ReportCell.PublishRegs {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor)
    (r : Reg → ℕ) : Prop where
  control : r 2 = l.control
  number : r 7 = c.number
  start : r 4 = c.external+c.supplied
  packet : r 8 = l.supplement+c.number*l.supplementStride
  external : r 22 = q.external
  supplement : r 28 = q.supplement
  rows : r 29 = q.previousRows

/-- Bounds and pointer reads for the terminal three native stores. The tail-directory
pointer is read after both counter stores. -/
structure ReportCell.PublishFit {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor)
    (w : ℕ) (m : ℕ → ℕ) : Prop where
  counters : m (l.control+14) = l.counters
  widths : m (l.control+7) = l.tailWidths
  controlEnd : l.control+14 < 2^w
  counterEnd : l.counters+2*c.number+1 < 2^w
  widthEnd : l.tailWidths+c.number < 2^w
  supplementLe : l.supplement+c.number*l.supplementStride ≤ q.supplement
  externalLe : c.external+c.supplied ≤ q.external
  firstClear : l.control+7 ≠ l.counters+2*c.number
  pastClear : l.control+7 ≠ l.counters+2*c.number+1

/-- Memory after installing the record count, its actual scalar payload length, and the
exact number of supplemental bits obtained from the external cursor difference. -/
def ReportCell.publishImage {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor)
    (m : ℕ → ℕ) : ℕ → ℕ :=
  let counted := Writer.write m (l.counters+2*c.number)
    [q.previousRows,q.supplement-(l.supplement+c.number*l.supplementStride)]
  Function.update counted (l.tailWidths+c.number) (q.external-(c.external+c.supplied))

/-- The actual bit guesses follow the three scalar stores in chronological order. -/
def ReportCell.finalImage {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor) (m : ℕ → ℕ) :=
  Writer.write (c.publishImage q m) (c.external+c.supplied) (c.bits.map Bool.toNat)

/-- Every physical report lane contains its prescribed choice in the complete image. -/
theorem ReportCell.finalBits {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor) (m : ℕ → ℕ) :
    CellPacket.WordsAt (c.finalImage q m) (c.external+c.supplied) (c.bits.map Bool.toNat) :=
  Writer.write_read _ _ _

/-- The two counter words and the actual tail width survive the subsequent guesses
when their physical addresses lie outside the compact bit interval. -/
theorem ReportCell.finalCounters {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor) (m : ℕ → ℕ)
    (eqEnd : q.external=c.external+c.supplied+c.tailWidth)
    (separate : l.tailWidths+c.number < l.counters+2*c.number ∨ l.counters+2*c.number+2 ≤ l.tailWidths+c.number)
    (counterGap : l.counters+2*c.number+2 ≤ c.external+c.supplied ∨ q.external ≤ l.counters+2*c.number)
    (widthGap : l.tailWidths+c.number < c.external+c.supplied ∨ q.external ≤ l.tailWidths+c.number) :
    CellPacket.WordsAt (c.finalImage q m) (l.counters+2*c.number)
      [q.previousRows,q.supplement-(l.supplement+c.number*l.supplementStride)] ∧
    c.finalImage q m (l.tailWidths+c.number)=c.tailWidth := by
  have len : (c.bits.map Bool.toNat).length=c.tailWidth := by simp [bits_length]
  constructor
  · intro i
    have hi : i.val<2 := i.isLt
    rw [finalImage,Writer.write_outside _ _ _ _ (by rw [len]; omega),publishImage,
      Function.update_of_ne (by omega)]
    exact Writer.write_read _ _ _ i
  · rw [finalImage,Writer.write_outside _ _ _ _ (by rw [len]; omega),publishImage,Function.update_self,eqEnd]
    omega

private theorem publish_trace {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {es t mt} (r : Runs pub mac publishCell s m es t mt) :
    TraceOK es [] publishCell.slots := by
  have h := effect_runs pub mac false s m publishCell (by decide)
  obtain ⟨rfl,_,_⟩ := r.unique_of_deterministic (by decide) h
  simp [publishCell,readControl,Code.block,effect,TraceOK,tick,Code.slots]

/-- Native execution writes both counters and the tail width, resets the bit cursor,
and leaves the exact positive deterministic trace. -/
theorem publishCell_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (c : ReportCell l) (q : LocalReportCursor)
    (regs : c.PublishRegs q (readings s)) (fit : c.PublishFit q w (readings m)) :
    ∃ es t mt, Runs pub mac publishCell s m es t mt ∧ TraceOK es [] publishCell.slots ∧
      traceCost es=publishCell.slots ∧ readings mt=c.publishImage q (readings m) ∧
      readings t 22=c.external+c.supplied ∧ readings t 18=q.external-(c.external+c.supplied) := by
  let z := NatState.ofWords s m
  obtain ⟨r₂,r₇,r₄,r₈,r₂₂,r₂₈,r₂₉⟩ := regs
  obtain ⟨hc,ht,bc,br,bt,hs,he,clear₁,clear₂⟩ := fit
  change z.reg 2=_ at r₂
  change z.reg 7=_ at r₇
  change z.reg 4=_ at r₄
  change z.reg 8=_ at r₈
  change z.reg 22=_ at r₂₂
  change z.reg 28=_ at r₂₈
  change z.reg 29=_ at r₂₉
  change z.mem (l.control+14)=_ at hc
  change z.mem (l.control+7)=_ at ht
  have hw : w ≠ 0 := by rintro rfl; simp at bc
  have safe : publishCell.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [publishCell,readControl,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,Function.update,hw,r₂,r₇,r₄,r₈,r₂₂,r₂₈,
      r₂₉,hc,ht,clear₁,clear₂,bc,br,bt,hs,he]
    omega
  obtain ⟨es,t,mt,r,_,state⟩ := publishCell.runFixed pub mac s m safe
  change NatState.ofWords t mt = publishCell.fixedEval (readings pub) z at state
  have tr := publish_trace pub mac s m r
  refine ⟨es,t,mt,r,tr,(plain_return publishCell (by decide) r).1.trans tr.1,?_,?_,?_⟩
  · change (NatState.ofWords t mt).mem = _
    rw [state]
    simp (config := {decide := true}) [publishCell,readControl,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      ReportCell.publishImage,Writer.write,Function.update,r₂,r₇,r₄,r₈,r₂₂,r₂₈,r₂₉,hc,ht,clear₁,clear₂]
    rfl
  · change (NatState.ofWords t mt).reg 22 = _
    rw [state]
    simp [publishCell,readControl,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update,r₄]
  · change (NatState.ofWords t mt).reg 18 = _
    rw [state]
    simp [publishCell,readControl,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update,r₄,r₂₂]

/-- All and only the actual report choices are consumed on this execution. Its counter
stores, compact report image and native tick charge refer to the same path. -/
theorem publishGuess_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (c : ReportCell l) (q : LocalReportCursor)
    (regs : c.PublishRegs q (readings s)) (fit : c.PublishFit q w (readings m))
    (eqEnd : q.external=c.external+c.supplied+c.tailWidth) :
    ∃ es t mt, Runs pub mac (.seq publishCell guessReports) s m es t mt ∧
      TraceOK es c.bits (publishCell.slots+(6*c.bits.length+6)) ∧
      traceCost es=publishCell.slots+(6*c.bits.length+6) ∧ readings mt=c.finalImage q (readings m) ∧
      ∀ j : Reg, j.val<33 → j≠18 → j≠22 → t j=s j := by
  obtain ⟨xs,u,mu,ru,tu,_,mi,hs,hn⟩ := publishCell_runs pub mac s m l c q regs fit
  have he := (s 22).isLt
  change readings s 22 < 2^w at he
  rw [regs.external,eqEnd] at he
  have hl : (u 18).val=c.bits.length := by rw [show (u 18).val=_ from hn,eqEnd,c.bits_length]; omega
  obtain ⟨ys,t,rt,tt,keep⟩ := guessReports_runs pub mac u mu (c.external+c.supplied) c.bits hs hl
    (by rwa [c.bits_length])
  have run := ru.seq rt
  have tr : TraceOK (xs++ys) c.bits (publishCell.slots+(6*c.bits.length+6)) := by
    simpa only [List.nil_append] using tu.append tt
  refine ⟨_,_,_,run,tr,(plain_return _ (by decide) run).1.trans tr.1,?_,?_⟩
  · rw [guessed_readings _ _ _ (by have := fit.controlEnd; omega),mi]
    rfl
  · intro j hj h18 h22
    have kept : ∀ i : Reg, i.val<33 → i≠18 → i≠22 → publishCell.keeps i=true := by decide
    exact (keep j hj).trans (ru.keepsReg (kept j hj h18 h22))

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportBundleLoop
section
/-! # Scanning every retained bundle of an owned cell, including empty sections -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA

/-- Chronological memory images from the true ordered bundle section. -/
def bundleImages (l : ReportLayout) : List ReportBundle → LocalReportCursor → (ℕ → ℕ) → ℕ → ℕ
  | [],_,m => m
  | b::bs,q,m => bundleImages l bs (q.advance b) (b.image l q m)

/-- Necessary physical input ranges, stated on the explicit numeric write images. -/
def bundleInputs (w : ℕ) (l : ReportLayout) (description : ℕ) :
    List ReportBundle → LocalReportCursor → ℕ → (ℕ → ℕ) → Prop
  | [],_,_,_ => True
  | b::bs,q,p,m => b.Input (w := w) l q p description m ∧
    bundleInputs w l description bs (q.advance b) (p+6) (b.image l q m)

/-- The actual sparse loop visits each original description once and each of its
marked copies once, in the native order. -/
def bundleTicks (l : ReportLayout) : List ReportBundle → LocalReportCursor → ℕ
  | [],_ => 1
  | b::bs,q => 1+b.cost l q+bundleTicks l bs (q.advance b)

/-- Fixed compiled loop for the half-open range named by the six-word cell header. -/
theorem bundleLoop_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : ReportLayout) (description : ℕ) (bs : List ReportBundle) (q : LocalReportCursor)
    (p : ℕ) (s : Bank w) (m : Memory w)
    (ready : q.ready l p (p+6*bs.length) (readings s))
    (input : bundleInputs w l description bs q p (readings m)) :
    ∃ es t mt, Runs pub mac (.whileLt 5 6 bundleReports) s m es t mt ∧
      traceCost es ≤ bundleTicks l bs q ∧
      (bs.foldl LocalReportCursor.advance q).ready l (p+6*bs.length) (p+6*bs.length) (readings t) ∧
      readings mt=bundleImages l bs q (readings m) := by
  induction bs generalizing q p s m with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero,List.foldl_nil,bundleTicks,bundleImages] at ready ⊢
    have endLoop : ¬s 5<s 6 := by
      change ¬readings s 5<readings s 6
      rw [ready.2.2.1,ready.2.2.2.1]; omega
    exact ⟨_,s,m,.whileDone endLoop,by simp [traceCost,tick,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra],
      ready,rfl⟩
  | cons b bs ih =>
    have tailEnd : p+6*(b::bs).length=(p+6)+6*bs.length := by simp; omega
    have guard : s 5<s 6 := by
      change readings s 5<readings s 6
      rw [ready.2.2.1,ready.2.2.2.1,tailEnd]; omega
    obtain ⟨a,t,mt,r₁,c₁,h₁,m₁⟩ := b.runs l q p _ description pub mac s m ready input.1
    rw [tailEnd] at h₁
    obtain ⟨e,u,mu,r₂,c₂,h₂,m₂⟩ := ih (q.advance b) (p+6) t mt h₁ (m₁ ▸ input.2)
    have r := Runs.whileStep guard r₁ r₂
    refine ⟨_,u,mu,r,?_,?_,?_⟩
    · change 1+traceCost (a++e) ≤ 1+b.cost l q+bundleTicks l bs (q.advance b)
      rw [show traceCost (a++e)=traceCost a+traceCost e from VPVNP.RAMBuckets.cost_append ..]; omega
    · simpa only [List.foldl_cons,tailEnd] using h₂
    · rw [m₂,m₁,bundleImages]

/-- The global descriptor cursors are the ones used in the exact operand list. -/
theorem local_fold_global (bs : List ReportBundle) (q : LocalReportCursor) :
    (bs.foldl LocalReportCursor.advance q).toReportCursor =
      bs.foldl ReportCursor.afterBundle q.toReportCursor := by
  induction bs generalizing q with
  | nil => rfl
  | cons b bs ih => exact ih (q.advance b)

/-- Only actual marked copies consume the compact use tail. -/
theorem local_fold_external (bs : List ReportBundle) (q : LocalReportCursor) :
    (bs.foldl LocalReportCursor.advance q).external=q.external+(bs.map ReportBundle.useCount).sum := by
  induction bs generalizing q with
  | nil => simp
  | cons b bs ih => simp [List.foldl_cons,ih,LocalReportCursor.advance,Nat.add_assoc]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportCellPrefix
section
/-! # Preparing all actual descriptors before sampling the owned cell's reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyOperandArray

/-- The physical local state after emitting the fixed gadget count descriptors. -/
def ReportCell.localStart {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) : LocalReportCursor :=
  ⟨q.afterCounts l,c.external+c.supplied+l.gadgets*l.countWidth,
    c.privateWires+c.supplied+l.gadgets*l.countWidth,l.supplement+c.number*l.supplementStride,0⟩

/-- Exact terminal local cursors once all bundles of the cell have been visited. -/
def ReportCell.localEnd {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) : LocalReportCursor :=
  c.bundles.foldl LocalReportCursor.advance (c.localStart q)

/-- Numeric effect of the two array writes for counts and every subsequent bundle write. -/
def ReportCell.prefixImage {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (m : ℕ → ℕ) :=
  bundleImages l c.bundles (c.localStart q) ((c.countFrame q).image .count m)

/-- Every live physical input of one owned cell, including the zero-bundle case. -/
structure ReportCell.PrefixInput {l : ReportLayout} (c : ReportCell l) (q : ReportCursor)
    (w p description : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Public header emitted for this genuine owned cell. -/
  row : CellPacket.WordsAt m p c.headerWords
  /-- Header array and canonical count-and-use start addresses fit the machine word. -/
  headerFit : c.headerFits p w
  /-- The two actual public allocation controls used for its supplemental row stream. -/
  supplement : m (l.control+12)=l.supplement ∧ m (l.control+13)=l.supplementStride
  /-- The count pointer arrays and their updates fit. -/
  countFit : (c.countFrame q).Fits .count w
  /-- Genuine grouped physical inputs for the later bottom-bundle scan. -/
  bundles : bundleInputs w l description c.bundles (c.localStart q) (l.bundleTable+6*c.first)
    ((c.countFrame q).image .count m)

/-- Cursor state immediately before publishing the two counters and guessing the compact tail. -/
def ReportCell.prepared {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (p : ℕ) (r : Reg → ℕ) :=
  let endPtr := l.bundleTable+6*(c.first+c.bundles.length)
  (c.localEnd q).ready l endPtr endPtr r ∧ r 0=p+6 ∧ r 7=c.number ∧
    r 4=c.external+c.supplied ∧ r 8=l.supplement+c.number*l.supplementStride

/-- Tick cost of the count and variable-size use descriptor preparations in this cell. -/
def ReportCell.prefixCost {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :=
  enterCell.slots+(c.countFrame q).cost .count+bundleTicks l c.bundles (c.localStart q)

/-- Native execution of the complete owned-cell prefix, with the actual memory image and
end cursors used by the width publisher and outer branch guesses. -/
theorem ReportCell.prefix_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (c : ReportCell l) (q : ReportCursor)
    (p description : ℕ) (hs : l.stable (readings s)) (hq : q.loaded (readings s))
    (cursor : (s 0).val=p) (input : c.PrefixInput q w p description (readings m)) :
    ∃ es t mt, Runs pub mac cellPrefix s m es t mt ∧ traceCost es ≤ c.prefixCost q ∧
      c.prepared q p (readings t) ∧ readings mt=c.prefixImage q (readings m) := by
  obtain ⟨a,t₁,r₁,c₁,enter⟩ := enterCell_runs pub mac s m l c p cursor hs input.headerFit
    input.supplement.1 input.supplement.2 input.row
  obtain ⟨step,number,start,_,first,last,ext,use,sbase,supp,rows,copies⟩ := enter
  have k₁ (j : Reg) (h : enterCell.keeps j=true) : readings t₁ j=readings s j := congrArg Fin.val (r₁.keepsReg h)
  have st₁ := l.stable_after r₁ hs (by decide)
  obtain ⟨_,_,par,g,H,zero,_,_⟩ := st₁
  obtain ⟨pack,desc,refs,prior⟩ := hq
  let f := c.countFrame q
  have lf : f.Loaded (readings t₁) := ⟨par,g,H,zero,(k₁ 20 (by decide)).trans pack,copies,ext,
    (k₁ 30 (by decide)).trans desc,(k₁ 31 (by decide)).trans refs,(k₁ 32 (by decide)).trans prior⟩
  obtain ⟨b,t₂,m₂,r₂,c₂,mimg,ext₂,desc₂,ref₂,prior₂⟩ := writer_runs f .count pub mac t₁ m lf input.countFit trivial
  have k₂ (j : Reg) (h : (writer .count).keeps j=true) : readings t₂ j=readings t₁ j :=
    congrArg Fin.val (r₂.keepsReg h)
  have stop : l.bundleTable+6*(c.first+c.bundles.length)=(l.bundleTable+6*c.first)+6*c.bundles.length := by omega
  have ready : (c.localStart q).ready l (l.bundleTable+6*c.first)
      ((l.bundleTable+6*c.first)+6*c.bundles.length) (readings t₂) :=
    ⟨l.stable_after (r₁.seq r₂) hs (by decide),
    ⟨(k₂ 20 (by decide)).trans ((k₁ 20 (by decide)).trans pack),desc₂,ref₂,prior₂⟩,
    (k₂ 5 (by decide)).trans first,(k₂ 6 (by decide)).trans (last.trans stop),ext₂,
    (k₂ 24 (by decide)).trans use,(k₂ 28 (by decide)).trans supp,(k₂ 29 (by decide)).trans rows⟩
  obtain ⟨e,t,mt,r₃,c₃,ending,img⟩ := bundleLoop_runs pub mac l description c.bundles (c.localStart q)
    (l.bundleTable+6*c.first) t₂ m₂ ready (mimg ▸ input.bundles)
  have rest := r₂.seq r₃
  refine ⟨_,t,mt,r₁.seq rest,?_,?_,?_⟩
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+traceCost e) ≤ _
    rw [prefixCost,Nat.add_assoc]
    exact Nat.add_le_add c₁ (Nat.add_le_add c₂ c₃)
  · rw [← stop] at ending
    have k₃ (j : Reg) (h : (Code.seq (writer .count) (.whileLt 5 6 bundleReports)).keeps j=true) :
        readings t j=readings t₁ j := congrArg Fin.val (rest.keepsReg h)
    exact ⟨ending,(k₃ 0 (by decide)).trans step,(k₃ 7 (by decide)).trans number,
      (k₃ 4 (by decide)).trans start,(k₃ 8 (by decide)).trans sbase⟩
  · rw [img,mimg,ReportCell.prefixImage]

/-- The publisher derives the precise guess count by subtracting the physical first-bit
address from the advancing actual output cursor. -/
theorem ReportCell.external_end {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    (c.localEnd q).external=c.external+c.supplied+c.tailWidth := by
  rw [localEnd,local_fold_external]
  simp [localStart,tailWidth,Nat.add_assoc]

theorem ReportCell.global_end {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    (c.localEnd q).toReportCursor=c.after q := local_fold_global c.bundles (c.localStart q)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0363x0
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportCost
section
/-! # Charging the native report preparation to its physical sparse input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA DiagonalTallyOperandArray

/-- The one gadget block uses a single descriptor and one address vector per gadget. -/
theorem countWriter_cost (f : Frame) :
    f.cost .count=19+10*(f.gadgets*f.width)+105*f.gadgets := by
  unfold Frame.cost
  change 6+(f.gadgets*f.width*(6+3+1)+1)+5+(5*f.gadgets*(17+3+1)+1)+6=_
  ring

/-- The unary descriptor writer's cost is linear in the number of actual marked copies. -/
theorem unaryWriter_cost (f : Frame) : f.cost .unary=20+125*(f.marked*f.copies) := by
  unfold Frame.cost
  change 7+(f.marked*f.copies*(1+3+1)+1)+5+(5*(f.marked*f.copies)*(20+3+1)+1)+6=_
  ring

/-- The compact original-site scalar metadata costs one scan per bundle. Only the
marked positions incur the second, per-copy charge. -/
theorem ReportBundle.sparse_cost (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor) :
    b.cost l q ≤ 128*(1+b.positions.length)*(l.fieldWidth+1)+125*b.useCount := by
  have h := DiagonalTallyBits.ticks_le 1 l.fieldWidth
  have h' := DiagonalTallyBits.ticks_le (3*b.positions.length) l.fieldWidth
  unfold ReportBundle.cost
  rw [unaryWriter_cost]
  change 14+(5+DiagonalTallyBits.ticks 1 l.fieldWidth+3+
    DiagonalTallyBits.ticks (3*b.positions.length) l.fieldWidth+(28*b.positions.length+23)+
    (20+125*(b.positions.length*b.header.copies))+6) ≤
    128*(1+b.positions.length)*(l.fieldWidth+1)+125*(b.positions.length*b.header.copies)
  nlinarith [Nat.zero_le (b.positions.length*l.fieldWidth)]

/-- Number of weighted one-copy positions plus one header per genuine source bundle. -/
def originalFields (bs : List ReportBundle) := (bs.map (fun b => 1+b.positions.length)).sum

/-- Number of actual weighted copies, the only report work proportional to clone multiplicity. -/
def weightedCopies (bs : List ReportBundle) := (bs.map ReportBundle.useCount).sum

/-- Uniform bound on the actual retained-bundle loop, including its final guard. -/
theorem bundleTicks_sparse (l : ReportLayout) (bs : List ReportBundle) (q : LocalReportCursor) :
    bundleTicks l bs q ≤ 1+129*originalFields bs*(l.fieldWidth+1)+125*weightedCopies bs := by
  induction bs generalizing q with
  | nil => simp [bundleTicks,originalFields,weightedCopies]
  | cons b bs ih =>
    have step := b.sparse_cost l q
    have tail := ih (q.advance b)
    change 1+b.cost l q+bundleTicks l bs (q.advance b) ≤ _
    simp only [originalFields,weightedCopies,List.map_cons,List.sum_cons] at ⊢
    unfold originalFields weightedCopies at tail
    nlinarith [Nat.zero_le (b.positions.length*l.fieldWidth)]

/-- Cost of the whole per-cell prefix, counter publication and exact compact bit
sampling. The parameter count occurs only in addresses; no length-h array is visited here. -/
theorem ReportCell.sparse_cost {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    c.prefixCost q + publishCell.slots + (6*c.bits.length+6) ≤
      78+105*l.gadgets+16*(l.gadgets*l.countWidth)+
      129*originalFields c.bundles*(l.fieldWidth+1)+131*weightedCopies c.bundles := by
  have hb := bundleTicks_sparse l c.bundles (c.localStart q)
  rw [ReportCell.prefixCost,countWriter_cost,c.bits_length]
  change 34+(19+10*(l.gadgets*l.countWidth)+105*l.gadgets)+
    bundleTicks l c.bundles (c.localStart q)+18+
    (6*(l.gadgets*l.countWidth+weightedCopies c.bundles)+6) ≤ _
  omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportCell
section
/-! # Native execution and exact chronological choices of one owned cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Full native memory image for an owned cell, including its exact physically sampled tail. -/
def ReportCell.image {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (m : ℕ → ℕ) :=
  c.finalImage (c.localEnd q) (c.prefixImage q m)

/-- All numeric input and allocation conditions of an owned cell, on its chronological
natural memory images. No machine execution is assumed. -/
def ReportCell.Input {l : ReportLayout} (c : ReportCell l) (q : ReportCursor)
    (w p description : ℕ) (m : ℕ → ℕ) :=
  c.PrefixInput q w p description m ∧ c.PublishFit (c.localEnd q) w (c.prefixImage q m)

/-- Work for exactly this cell's compiled native instructions. -/
def ReportCell.work {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :=
  c.prefixCost q+publishCell.slots+(6*c.bits.length+6)

/-- Each step preserves the uniform outer inputs and advances the four persistent cursors.
The only choices are the emitted count and use flags of this one cell. -/
theorem ReportCell.runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (c : ReportCell l) (q : ReportCursor)
    (p description : ℕ) (hs : l.stable (readings s)) (hq : q.loaded (readings s))
    (cursor : (s 0).val=p) (input : c.Input q w p description (readings m)) :
    ∃ es t mt, Runs pub mac cellReports s m es t mt ∧ TraceOK es c.bits es.length ∧
      traceCost es ≤ c.work q ∧ l.stable (readings t) ∧ (c.after q).loaded (readings t) ∧
      (t 0).val=p+6 ∧ readings mt=c.image q (readings m) := by
  obtain ⟨a,u,mu,r₁,c₁,pre,img⟩ := c.prefix_runs pub mac s m l q p description hs hq cursor input.1
  obtain ⟨loc,ptr,num,start,sbase⟩ := pre
  obtain ⟨ls,lq,_,_,ext,_,supp,rows⟩ := loc
  have regs : c.PublishRegs (c.localEnd q) (readings u) := ⟨ls.1,num,start,sbase,ext,supp,rows⟩
  obtain ⟨b,t,mt,r₂,tr₂,cb,img₂,keep⟩ := publishGuess_runs pub mac u mu l c (c.localEnd q)
    regs (img ▸ input.2) (c.external_end q)
  have fields := r₁.unsigned_events (by decide)
  have tr₁ : TraceOK a [] a.length :=
    ⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (fields e he).1,fun e he => (fields e he).2⟩
  have run := r₁.seq r₂
  refine ⟨_,t,mt,run,?_,?_,l.stable_after run hs (by decide),?_,?_,?_⟩
  · rw [List.length_append,tr₂.1]
    simpa only [List.nil_append] using tr₁.append tr₂
  · rw [show traceCost (a++b)=traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..,cb,work,
      Nat.add_assoc]
    exact Nat.add_le_add_right c₁ _
  · rw [c.global_end q] at lq
    obtain ⟨packed,desc,refs,prior⟩ := lq
    exact ⟨(congrArg Fin.val (keep 20 (by decide) (by decide) (by decide))).trans packed,
      (congrArg Fin.val (keep 30 (by decide) (by decide) (by decide))).trans desc,
      (congrArg Fin.val (keep 31 (by decide) (by decide) (by decide))).trans refs,
      (congrArg Fin.val (keep 32 (by decide) (by decide) (by decide))).trans prior⟩
  · exact (congrArg Fin.val (keep 0 (by decide) (by decide) (by decide))).trans ptr
  · rw [img₂,img,image]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportBatch
section
/-! # Complete native report preparation over the true owned-cell array -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Physical memory after preparing the actual owned cells, in their stable order. -/
def cellImages {l : ReportLayout} : List (ReportCell l) → ReportCursor → (ℕ → ℕ) → ℕ → ℕ
  | [],_,m => m
  | c::cs,q,m => cellImages cs (c.after q) (c.image q m)

/-- Numeric and address conditions on the actual chronological intermediate memory,
including every private site literal and the checker's supplemental arena. -/
def cellInputs {l : ReportLayout} (w description : ℕ) :
    List (ReportCell l) → ReportCursor → ℕ → (ℕ → ℕ) → Prop
  | [],_,_,_ => True
  | c::cs,q,p,m => c.Input q w p description m ∧ cellInputs w description cs (c.after q) (p+6) (c.image q m)

/-- Sum of the actual variable cell charges and loop tests. -/
def cellTicks {l : ReportLayout} : List (ReportCell l) → ReportCursor → ℕ
  | [],_ => 1
  | c::cs,q => 1+c.work q+cellTicks cs (c.after q)

/-- Chronological order of the private report-bit choices. -/
def reportBits {l : ReportLayout} (cs : List (ReportCell l)) : List Bool := cs.flatMap ReportCell.bits

/-- The descriptor pointer and count advance together over all weighted copies. -/
theorem bundleOperands_length (bs : List ReportBundle) (q : ReportCursor) (p : ℕ) :
    (bundleOperands bs q p).length=weightedCopies bs := by
  induction bs generalizing q p with
  | nil => rfl
  | cons b bs ih => simp [bundleOperands,weightedCopies,ih]

private theorem fold_prior (bs : List ReportBundle) (q : ReportCursor) :
    (bs.foldl ReportCursor.afterBundle q).prior=q.prior+weightedCopies bs := by
  induction bs generalizing q with
  | nil => simp [weightedCopies]
  | cons b bs ih => simp [List.foldl_cons,ih,ReportCursor.afterBundle,weightedCopies,Nat.add_assoc]

/-- Number of five-word descriptors at the end of one cell. -/
theorem ReportCell.after_prior {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    (c.after q).prior=q.prior+(c.operands q).length := by
  simp [after,fold_prior,operands,ReportCursor.afterCounts,bundleOperands_length,Nat.add_assoc,countFrame]

/-- The aggregate count passed in frame slot 35 is the true emitted list length. -/
theorem cellOperands_count {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    (cs.foldl (fun a c => c.after a) q).prior=q.prior+(cellOperands cs q).length := by
  induction cs generalizing q with
  | nil => simp [cellOperands]
  | cons c cs ih => simp [cellOperands,List.foldl_cons,ih,c.after_prior,Nat.add_assoc]

private theorem cells_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : ReportLayout) (cs : List (ReportCell l)) (q : ReportCursor) (p description : ℕ) (s : Bank w) (m : Memory w)
    (stable : l.stable (readings s)) (loaded : q.loaded (readings s)) (ptr : (s 0).val=p)
    (stop : (s 1).val=p+6*cs.length) (input : cellInputs w description cs q p (readings m)) :
    ∃ es t mt, Runs pub mac (.whileLt 0 1 cellReports) s m es t mt ∧ TraceOK es (reportBits cs) es.length ∧
      traceCost es ≤ cellTicks cs q ∧ (cs.foldl (fun a c => c.after a) q).loaded (readings t) ∧
      readings mt=cellImages cs q (readings m) := by
  induction cs generalizing q p s m with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at stop
    have guard : ¬s 0<s 1 := by change ¬(s 0).val<(s 1).val; rw [ptr,stop]; omega
    exact ⟨_,s,m,.whileDone guard,by simp [TraceOK,tick,reportBits],
      by simp [cellTicks,traceCost,tick,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra],loaded,rfl⟩
  | cons c cs ih =>
    have endAddr : p+6*(c::cs).length=(p+6)+6*cs.length := by simp; omega
    have guard : s 0<s 1 := by change (s 0).val<(s 1).val; rw [ptr,stop,endAddr]; omega
    obtain ⟨a,u,mu,r₁,tr₁,c₁,st,ld,p',m₁⟩ := c.runs pub mac s m l q p description stable loaded ptr input.1
    have stp : (u 1).val=(p+6)+6*cs.length := (congrArg Fin.val (r₁.keepsReg (by decide))).trans (stop.trans endAddr)
    obtain ⟨b,t,mt,r₂,tr₂,c₂,final,image⟩ := ih (c.after q) (p+6) u mu st ld p' stp (m₁ ▸ input.2)
    refine ⟨_,t,mt,.whileStep guard r₁ r₂,?_,?_,final,?_⟩
    · simpa only [reportBits,List.flatMap_cons,List.length_cons,List.length_append] using (tr₁.append tr₂).cons_tick
    · change 1+traceCost (a++b) ≤ 1+c.work q+cellTicks cs (c.after q)
      rw [show traceCost (a++b)=traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]; omega
    · rw [image,m₁,cellImages]

/-- The actual pre-call owner traversal installs the true operand count and every physically
addressed report bit, private checker binding and tally descriptor. Only the represented
cell bits are guessed. All arithmetic and delivery preconditions refer to real input words
and the explicitly given intermediate memory writes. -/
theorem prepareCellReports_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (cs : List (ReportCell l)) (q : ReportCursor)
    (description : ℕ) (fp : (pub 0).val=l.frame) (zero : q.prior=0)
    (seed : l.seed q cs.length (readings m)) (frame : l.frame+95<2^w) (ctl : l.control+27<2^w)
    (headerRoom : l.headers+6*cs.length<2^w) (raw : l.fieldWidth+l.bodyCap<2^w)
    (input : cellInputs w description cs q l.headers (readings m)) :
    ∃ es t mt, Runs pub mac prepareCellReports s m es t mt ∧ TraceOK es (reportBits cs) es.length ∧
      traceCost es ≤ prepareSetup.slots+cellTicks cs q+(writeFrame 32 60 61 35).slots ∧
      readings mt=Function.update (cellImages cs q (readings m)) (l.frame+35) (cellOperands cs q).length := by
  obtain ⟨a,u,r₁,c₁,st,ld,ptr,stop⟩ := prepareSetup_runs pub mac s m l q cs.length fp zero seed frame ctl headerRoom raw
  obtain ⟨b,y,my,r₂,tr₂,c₂,final,img⟩ := cells_run pub mac l cs q l.headers description u m st ld ptr stop input
  let z := NatState.ofWords y my
  have count : z.reg 32=(cellOperands cs q).length := by
    have he := final.2.2.2
    change readings y 32=(cellOperands cs q).length
    simpa [cellOperands_count,zero] using he
  have safe : (writeFrame 32 60 61 35).fixedSafe w (readings pub) z := by
    simp [writeFrame,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,readings,fp]; omega
  obtain ⟨d,t,mt,r₃,c₃,e₃⟩ := (writeFrame 32 60 61 35).runFixed pub mac y my safe
  have plain {code : Code} {s₀ m₀ xs s₁ m₁} (r : Runs pub mac code s₀ m₀ xs s₁ m₁) (h : code.unsigned=true) :
      TraceOK xs [] xs.length :=
    ⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (r.unsigned_events h e he).1,fun e he => (r.unsigned_events h e he).2⟩
  refine ⟨_,t,mt,r₁.seq (r₂.seq r₃),?_,?_,?_⟩
  · simpa only [List.length_append,List.nil_append,List.append_nil] using
      (plain r₁ (by decide)).append (tr₂.append (plain r₃ (by decide)))
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+traceCost d) ≤ _
    omega
  · have he := congrArg NatState.mem e₃
    change readings mt=((writeFrame 32 60 61 35).fixedEval (readings pub) z).mem at he
    rw [he]
    have hm : z.mem=cellImages cs q (readings m) := img
    simp [writeFrame,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,readings,fp,count,hm]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Once the actual report stream is fixed, two native returns are identical in every
event, register and shared-memory word, including all original load/store histories. -/
theorem prepareCellReports_unique {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m a t mt b u mu} (ra : Runs pub mac prepareCellReports s m a t mt)
    (rb : Runs pub mac prepareCellReports s m b u mu)
    (choice : a.flatMap TeamRAM.Event.choices=b.flatMap TeamRAM.Event.choices) :
    a=b ∧ t=u ∧ mt=mu :=
  unique_returns (c := prepareCellReports) (by decide) ra rb
    (tail := []) (tail' := []) (by simpa using choice)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportBatchCost
section
/-! # Sparse total native charge over the owning team's true cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA DiagonalResidueRAM

/-- Actual original-site header and one-copy weighted metadata volume. -/
def teamOriginal {l : ReportLayout} (cs : List (ReportCell l)) :=
  (cs.map fun c => originalFields c.bundles).sum

/-- Actual number of expanded marked occurrences among this owner's cells. -/
def teamWeighted {l : ReportLayout} (cs : List (ReportCell l)) :=
  (cs.map fun c => weightedCopies c.bundles).sum

/-- All loop guards, header decoding, supplemental rows, and sampled bits are
charged to the owned cells and genuine metadata. The multiplicity term charges
only the physically listed marked positions. -/
theorem cellTicks_sparse {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    cellTicks cs q ≤ 1+(79+105*l.gadgets+16*(l.gadgets*l.countWidth))*cs.length+
      129*teamOriginal cs*(l.fieldWidth+1)+131*teamWeighted cs := by
  induction cs generalizing q with
  | nil => simp [cellTicks,teamOriginal,teamWeighted]
  | cons c cs ih =>
    have step := c.sparse_cost q
    have tail := ih (c.after q)
    change 1+(c.prefixCost q+publishCell.slots+(6*c.bits.length+6))+cellTicks cs (c.after q) ≤ _
    simp only [teamOriginal,teamWeighted,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    unfold teamOriginal teamWeighted at tail
    nlinarith

/-- Uniform ordinary-tick bound for the complete native owner program, with no
work on unused staging capacity and no per-cell scan of the parameter vector. -/
theorem prepare_sparse_charge {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    prepareSetup.slots+cellTicks cs q+(writeFrame 32 60 61 35).slots ≤
      54+(79+105*l.gadgets+16*(l.gadgets*l.countWidth))*cs.length+
      129*teamOriginal cs*(l.fieldWidth+1)+131*teamWeighted cs := by
  have h := cellTicks_sparse cs q
  change 49+cellTicks cs q+4 ≤ _
  omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportWrites
section
/-! # Persistent reads from the actual chronological report writes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyPacketEmit Packing.BottomReports

/-- One physically contiguous block of report words written by the owner. -/
structure ReportWrite where
  /-- Absolute destination. -/
  address : ℕ
  /-- The actual successive natural scalar values. -/
  data : List ℕ

/-- Consecutive native stores as a numerical memory update. -/
def ReportWrite.apply (s : ReportWrite) (m : ℕ → ℕ) := Writer.write m s.address s.data

/-- Chronological execution of a list of compact write intervals. -/
def applyWrites (m : ℕ → ℕ) (ss : List ReportWrite) := ss.foldl (fun x s => s.apply x) m

/-- The two destination intervals have no shared word. -/
def ReportWrite.apart (s t : ReportWrite) :=
  s.address+s.data.length ≤ t.address ∨ t.address+t.data.length ≤ s.address

/-- Words outside every written range survive the whole report traversal. -/
theorem writes_outside (m : ℕ → ℕ) (ss : List ReportWrite) (a : ℕ)
    (no : ∀ t∈ss, a<t.address ∨ t.address+t.data.length ≤ a) : applyWrites m ss a=m a := by
  induction ss generalizing m with
  | nil => rfl
  | cons t ts ih =>
    change applyWrites (t.apply m) ts a=m a
    rw [ih _ (fun z hz => no z (.tail _ hz))]
    exact Writer.write_outside _ _ _ _ (no _ List.mem_cons_self)

/-- Every block is read back exactly after the whole write plan on disjoint physical intervals. -/
theorem writes_readback (m : ℕ → ℕ) (ss : List ReportWrite) (apart : ss.Pairwise ReportWrite.apart)
    (s : ReportWrite) (mem : s∈ss) :
    CellPacket.WordsAt (applyWrites m ss) s.address s.data := by
  induction ss generalizing m with
  | nil => simp at mem
  | cons t ts ih =>
    obtain ⟨dis,tail⟩ := List.pairwise_cons.mp apart
    rcases List.mem_cons.mp mem with rfl | ht
    · intro i
      change applyWrites (s.apply m) ts (s.address+i.val)=_
      rw [writes_outside _ _ _ (by
        intro u hu
        have h := dis u hu
        have hi := i.isLt
        rcases h with a | b <;> omega)]
      exact Writer.write_read _ _ _ i
    · exact ih (t.apply m) tail ht

private theorem written_as_words (base : ℕ) (values m : ℕ → ℕ) (len : ℕ) :
    written base values m len=Writer.write m base (List.ofFn fun i : Fin len => values i.val) := by
  funext p
  by_cases h : base ≤ p ∧ p<base+len
  · let i : Fin len := ⟨p-base,by omega⟩
    let j : Fin (List.ofFn fun k : Fin len => values k.val).length := ⟨i.val,by simp⟩
    have eq : p=base+i.val := by dsimp [i]; omega
    rw [eq,written_at _ _ _ i.isLt,show base+i.val=base+j.val by rfl,Writer.write_read]
    simp [j]
  · rw [written,ite_eq_right (by omega),Writer.write_outside _ _ _ _ (by simp; omega)]

/-- The actual bit-reference block and the five-word descriptor block of one writer. -/
def operandWrites (f : DiagonalTallyOperandArray.Frame) (k : DiagonalTallyOperandArray.Kind) : List ReportWrite :=
  [⟨f.refs,List.ofFn fun i : Fin (f.nrefs k) => f.refValue k i.val⟩,
   ⟨f.descriptors,List.ofFn fun i : Fin (5*f.nrows k) => f.field k i.val⟩]

theorem operandWrites_image (f : DiagonalTallyOperandArray.Frame) (k : DiagonalTallyOperandArray.Kind)
    (m : ℕ → ℕ) : f.image k m=applyWrites m (operandWrites f k) := by
  simp only [DiagonalTallyOperandArray.Frame.image,written_as_words,operandWrites,applyWrites,
    List.foldl_cons,List.foldl_nil,ReportWrite.apply]

/-- Chronological outputs for one original retained site. -/
def ReportBundle.writes (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor) :=
  [⟨q.packed,TallySidecar.fields b.positions⟩,⟨q.supplement,(b.rows q).flatMap CellSparse.Packet.record⟩] ++
    operandWrites (b.frame l q.toReportCursor q.external) .unary

theorem ReportBundle.writes_image (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor) (m : ℕ → ℕ) :
    b.image l q m=applyWrites m (b.writes l q) := by
  rw [image,operandWrites_image,writes]
  rfl

/-- The compact memory writes of all bundles in their stable physical order. -/
def bundleWrites (l : ReportLayout) : List ReportBundle → LocalReportCursor → List ReportWrite
  | [],_ => []
  | b::bs,q => b.writes l q ++ bundleWrites l bs (q.advance b)

theorem bundleWrites_image (l : ReportLayout) (bs : List ReportBundle) (q : LocalReportCursor) (m : ℕ → ℕ) :
    bundleImages l bs q m=applyWrites m (bundleWrites l bs q) := by
  induction bs generalizing q m with
  | nil => rfl
  | cons b bs ih =>
    rw [bundleImages,ih,b.writes_image,bundleWrites]
    simp only [applyWrites,List.foldl_append]

/-- Per-cell counter, width and sampled report words after emitting the physical bindings. -/
def ReportCell.finalWrites {l : ReportLayout} (c : ReportCell l) (endCursor : LocalReportCursor) :
    List ReportWrite :=
  [⟨l.counters+2*c.number,[endCursor.previousRows,endCursor.supplement-(l.supplement+c.number*l.supplementStride)]⟩,
   ⟨l.tailWidths+c.number,[endCursor.external-(c.external+c.supplied)]⟩,
   ⟨c.external+c.supplied,c.bits.map Bool.toNat⟩]

/-- True compact layout of the entire cell, including the scalar words in the typed task input. -/
def ReportCell.writes {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :=
  operandWrites (c.countFrame q) .count ++ bundleWrites l c.bundles (c.localStart q) ++
    c.finalWrites (c.localEnd q)

theorem ReportCell.writes_image {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (m : ℕ → ℕ) :
    c.image q m=applyWrites m (c.writes q) := by
  simp only [image,finalImage,publishImage,prefixImage,bundleWrites_image,operandWrites_image,
    writes,finalWrites,applyWrites,List.foldl_append,List.foldl_cons,List.foldl_nil,ReportWrite.apply]
  rfl

/-- Complete chronological plan for the true owned headers. -/
def cellWrites {l : ReportLayout} : List (ReportCell l) → ReportCursor → List ReportWrite
  | [],_ => []
  | c::cs,q => c.writes q ++ cellWrites cs (c.after q)

theorem cellWrites_image {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (m : ℕ → ℕ) :
    cellImages cs q m=applyWrites m (cellWrites cs q) := by
  induction cs generalizing q m with
  | nil => rfl
  | cons c cs ih =>
    rw [cellImages,ih,c.writes_image,cellWrites]
    simp only [applyWrites,List.foldl_append]

/-- Final dynamic count in the real frame word, after all owned-cell writes. -/
def prepareWrites {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :=
  cellWrites cs q ++ [⟨l.frame+35,[(cellOperands cs q).length]⟩]

theorem prepareWrites_image {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (m : ℕ → ℕ) :
    Function.update (cellImages cs q m) (l.frame+35) (cellOperands cs q).length =
      applyWrites m (prepareWrites cs q) := by
  rw [cellWrites_image,prepareWrites]
  simp only [applyWrites,List.foldl_append,List.foldl_cons,List.foldl_nil,ReportWrite.apply,Writer.write]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportChoices
section
/-! # Coordinates for the complete native stream of checked cell reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

/-- Consecutive bits of an arbitrary native guess tape. -/
def reportSlice (a : ℕ → Bool) (p n : ℕ) := List.ofFn fun i : Fin n => a (p+i.val)

theorem slice_append (a : ℕ → Bool) (p n m : ℕ) :
    reportSlice a p n ++ reportSlice a (p+n) m=reportSlice a p (n+m) := by
  simp [reportSlice,List.ofFn_add,Nat.add_assoc]

/-- Replace only the guessed use bits of an immutable bottom site. -/
def ReportBundle.withTape (b : ReportBundle) (a : ℕ → Bool) (p : ℕ) : ReportBundle :=
  {b with uses := fun i => a (p+i.val)}

/-- Copy every site header and one-copy payload, assigning its actual expanded number
of consecutive native choice bits. -/
def tapeBundles (a : ℕ → Bool) : ℕ → List ReportBundle → List ReportBundle
  | _,[] => []
  | p,b::bs => b.withTape a p :: tapeBundles a (p+b.useCount) bs

@[simp] theorem tapeBundles_length (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle) :
    (tapeBundles a p bs).length=bs.length := by
  induction bs generalizing p <;> simp [tapeBundles, *]

@[simp] theorem tapeBundles_useCount (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle) :
    (tapeBundles a p bs).map ReportBundle.useCount=bs.map ReportBundle.useCount := by
  induction bs generalizing p <;> simp [tapeBundles,ReportBundle.withTape,ReportBundle.useCount, *]

theorem tapeBundles_bits (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle) :
    (tapeBundles a p bs).flatMap (fun b => List.ofFn b.uses)=
      reportSlice a p (bs.map ReportBundle.useCount).sum := by
  induction bs generalizing p with
  | nil => simp [tapeBundles,reportSlice]
  | cons b bs ih =>
    simp only [tapeBundles,List.flatMap_cons,ih,List.map_cons,List.sum_cons]
    exact slice_append ..

/-- Row-major gadget fields, followed by the true retained sites' expanded flags. -/
def ReportCell.withTape {l : ReportLayout} (c : ReportCell l) (a : ℕ → Bool) (p : ℕ) : ReportCell l :=
  {c with counts := fun g j => a (p+(g.val*l.countWidth+j.val)),
          bundles := tapeBundles a (p+l.gadgets*l.countWidth) c.bundles}

@[simp] theorem ReportCell.withTape_tailWidth {l : ReportLayout} (c : ReportCell l) (a : ℕ → Bool) (p : ℕ) :
    (c.withTape a p).tailWidth=c.tailWidth := by simp [tailWidth,withTape]

@[simp] theorem ReportCell.withTape_headerWords {l : ReportLayout} (c : ReportCell l) (a : ℕ → Bool) (p : ℕ) :
    (c.withTape a p).headerWords=c.headerWords := by simp [headerWords,withTape]

theorem ReportCell.withTape_bits {l : ReportLayout} (c : ReportCell l) (a : ℕ → Bool) (p : ℕ) :
    (c.withTape a p).bits=reportSlice a p c.tailWidth := by
  simp only [bits,withTape,tapeBundles_bits,tailWidth]
  rw [← slice_append]
  exact congrArg (fun xs => xs++_) (List.ofFn_mul (fun i : Fin (l.gadgets*l.countWidth) => a (p+i.val))).symm

/-- Decode the complete native choice tape against the true ordered physical cells. -/
def tapeCells {l : ReportLayout} (a : ℕ → Bool) : ℕ → List (ReportCell l) → List (ReportCell l)
  | _,[] => []
  | p,c::cs => c.withTape a p :: tapeCells a (p+c.tailWidth) cs

@[simp] theorem tapeCells_length {l : ReportLayout} (a : ℕ → Bool) (p : ℕ) (cs : List (ReportCell l)) :
    (tapeCells a p cs).length=cs.length := by
  induction cs generalizing p <;> simp [tapeCells, *]

theorem tapeCells_bits {l : ReportLayout} (a : ℕ → Bool) (p : ℕ) (cs : List (ReportCell l)) :
    reportBits (tapeCells a p cs)=reportSlice a p (reportBits cs).length := by
  induction cs generalizing p with
  | nil => simp [reportBits,tapeCells,reportSlice]
  | cons c cs ih =>
    change (c.withTape a p).bits++reportBits (tapeCells a (p+c.tailWidth) cs)=_
    rw [c.withTape_bits,ih]
    simp only [reportBits,List.flatMap_cons,List.length_append,c.bits_length]
    exact slice_append ..

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportAllocation
section
/-! # Length-only address reservations for the native report and selected-cube stages -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyAllocation

/-- Length-only ceilings for the two private scratch partitions of a processor. -/
structure Bounds where
  /-- Total number of global cells, bounding the owned subset as well. -/
  cells : ℕ
  /-- Total number of retained one-copy site descriptions. -/
  bundles : ℕ
  /-- Upper bound on marked one-copy positions in a single retained description. -/
  marked : ℕ
  /-- Bound on the expanded marked copies among all cells of the processor. -/
  uses : ℕ
  /-- Fixed gadget coordinate count. -/
  gadgets : ℕ
  /-- Width of each cell gadget count. -/
  countWidth : ℕ
  /-- Bound on actual owned cube vertices. -/
  vertices : ℕ
  /-- Fixed number of bit references for a cube lookup. -/
  cubeWidth : ℕ
  /-- Upper bound on supplemental checker words in any one cell. -/
  supplementStride : ℕ

/-- The per-cell controls and true supplemental sources precede typed private task windows. -/
structure BeforeTasks where
  /-- First address available after the earlier geometry and receive banks. -/
  start : ℕ
  /-- Length-only maxima. -/
  bound : Bounds

/-- One width word per global cell. -/
def BeforeTasks.tailWidths (a : BeforeTasks) := a.start

/-- Reserved contiguous supplemental row stream of every global cell. -/
def BeforeTasks.supplement (a : BeforeTasks) := a.tailWidths+a.bound.cells

/-- Two returned scalar counters per global cell. -/
def BeforeTasks.counters (a : BeforeTasks) := a.supplement+a.bound.cells*a.bound.supplementStride

/-- Merged count scratch for typed calls. -/
def BeforeTasks.merged (a : BeforeTasks) := a.counters+2*a.bound.cells

/-- Compact four-word supplemental headers for the owned cells. -/
def BeforeTasks.four (a : BeforeTasks) := a.merged+a.bound.cells

/-- Independent six-word scanner headers for the owned cells. -/
def BeforeTasks.six (a : BeforeTasks) := a.four+4*a.bound.cells

/-- Two first/past bundle ordinals per global cell. -/
def BeforeTasks.ranges (a : BeforeTasks) := a.six+6*a.bound.cells

/-- The stable six-word list of genuine bottom bundles. -/
def BeforeTasks.bundleTable (a : BeforeTasks) := a.ranges+2*a.bound.cells

/-- First free word for later typed task windows. -/
def BeforeTasks.limit (a : BeforeTasks) := a.bundleTable+6*a.bound.bundles

/-- The exact pre-task footprint includes only address reservations; the program
writes the actual headers and rows counted in its sparse tick bounds. -/
theorem BeforeTasks.footprint (a : BeforeTasks) : a.limit =
    a.start+16*a.bound.cells+a.bound.cells*a.bound.supplementStride+6*a.bound.bundles := by
  simp [limit,bundleTable,ranges,six,four,merged,counters,supplement,tailWidths]; ring

/-- The lookup and tally partitions start after the typed call windows, earlier packet
vertex triples and immutable finite cube tables. -/
structure AfterTasks where
  /-- First fresh address after all previous input banks. -/
  start : ℕ
  /-- Length-only maxima. -/
  bound : Bounds

/-- Two begin/end reference words for each owned vertex. -/
def AfterTasks.lookupRows (a : AfterTasks) := a.start

/-- Gather references to actual incident physical packet bits. -/
def AfterTasks.lookupRefs (a : AfterTasks) := a.lookupRows+2*a.bound.vertices

/-- One chosen cube table ID per owned vertex. -/
def AfterTasks.ids (a : AfterTasks) := a.lookupRefs+a.bound.vertices*a.bound.cubeWidth

/-- The real packed count and three-word metadata rows for each original bundle. -/
def AfterTasks.packed (a : AfterTasks) := a.ids+a.bound.vertices+1

/-- Actual physical bit references for cell count and use operands. -/
def AfterTasks.refs (a : AfterTasks) := a.packed+a.bound.bundles*(1+3*a.bound.marked)+1

/-- The five-word descriptor array, also reserving the subsequent cube suffix. -/
def AfterTasks.descriptors (a : AfterTasks) :=
  a.refs+(a.bound.cells*a.bound.gadgets*a.bound.countWidth+a.bound.uses)+1

/-- Upper bound for the true cell-plus-cube operand count. -/
def Bounds.operands (b : Bounds) := b.cells*b.gadgets+b.uses+b.vertices

/-- Lowest permitted start of the generated scatter records. -/
def AfterTasks.fresh (a : AfterTasks) := a.descriptors+5*a.bound.operands+1

/-- Fixed address of the local subtotal bank, independently of the actual count.
The compiled alignment routine puts the generated records immediately before it. -/
def AfterTasks.localBase (a : AfterTasks) := a.fresh+2*a.bound.operands

/-- Exact tail allocation size before dynamic tally evaluation. Gaps separate source
words and output cursors even at degenerate dimensions. -/
theorem AfterTasks.footprint (a : AfterTasks) : a.fresh=a.start+4+3*a.bound.vertices+
    a.bound.vertices*a.bound.cubeWidth+a.bound.bundles*(1+3*a.bound.marked)+
    a.bound.cells*a.bound.gadgets*a.bound.countWidth+a.bound.uses+5*a.bound.operands := by
  simp [fresh,descriptors,refs,packed,ids,lookupRefs,lookupRows]; ring

/-- The pre-task reservations supply exactly the listed task/geometry control fields.
Other independently installed control scalars are read from the underlying layout. -/
def BeforeTasks.controls (a : BeforeTasks) (previous : ℕ → ℕ) : ℕ → ℕ
  | 7 => a.tailWidths | 11 => a.four | 12 => a.supplement | 13 => a.bound.supplementStride
  | 14 => a.counters | 15 => a.merged | 16 => 1+a.bound.gadgets*(1+a.bound.countWidth)
  | 17 => a.six | 18 => a.ranges | 19 => a.bundleTable | i => previous i

/-- The six post-task supplemental input controls are length-only scalar words. -/
def AfterTasks.controls (a : AfterTasks) (fieldWidth bodyCap : ℕ) (previous : ℕ → ℕ) : ℕ → ℕ
  | 22 => a.bound.countWidth | 23 => fieldWidth | 24 => bodyCap | 25 => a.packed
  | 26 => a.refs | 27 => a.bound.gadgets | i => previous i

/-- The post-task frame pointers share the existing vertex triples in slot 78 and the
immutable recipe, ID lookup, and literal addresses already installed by cube setup. -/
def AfterTasks.frameFields (a : AfterTasks) (previous : ℕ → ℕ) : ℕ → ℕ
  | 34 => a.localBase | 44 => a.descriptors | 45 => a.lookupRows | 71 => a.ids
  | 80 => a.lookupRefs | i => previous i

/-- One scalar ceiling suffices for the allocation proof; separately bounded geometric
dimensions retain their own concrete values in the actual address formulas. -/
structure Bounds.Le (b : Bounds) (K : ℕ) : Prop where
  /-- Global cell count. -/
  cells : b.cells ≤ K
  /-- Retained bottom-bundle count. -/
  bundles : b.bundles ≤ K
  /-- Maximum one-copy marked count. -/
  marked : b.marked ≤ K
  /-- Actual expanded marked-copy ceiling. -/
  uses : b.uses ≤ K
  /-- Gadget alphabet cardinality. -/
  gadgets : b.gadgets ≤ K
  /-- Count bit width. -/
  countWidth : b.countWidth ≤ K
  /-- Owned-vertex ceiling. -/
  vertices : b.vertices ≤ K
  /-- Fixed lookup digit width. -/
  cubeWidth : b.cubeWidth ≤ K
  /-- Per-cell supplemental address stride. -/
  supplementStride : b.supplementStride ≤ K

/-- Pre-task geometry/control allocation fits a fixed polynomial in the common length ceiling. -/
theorem BeforeTasks.polynomial_room (a : BeforeTasks) {K : ℕ} (h : a.bound.Le K) :
    a.limit ≤ a.start+23*(K+1)^2 := by
  rw [a.footprint]
  have prod := Nat.mul_le_mul h.cells h.supplementStride
  nlinarith [h.cells,h.bundles]

/-- The complete lookup/metadata/operand partition has a fixed cubic bound independent
of the profile and private assignment. -/
theorem AfterTasks.polynomial_room (a : AfterTasks) {K : ℕ} (h : a.bound.Le K) :
    a.fresh ≤ a.start+32*(K+1)^3 := by
  rw [a.footprint]
  unfold Bounds.operands
  have lu := Nat.mul_le_mul h.vertices h.cubeWidth
  have pm := Nat.mul_le_mul h.bundles (show 1+3*a.bound.marked ≤ 1+3*K by have := h.marked; omega)
  have cg := Nat.mul_le_mul h.cells h.gadgets
  have cw := Nat.mul_le_mul cg h.countWidth
  nlinarith [h.vertices,h.uses]

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportRanges
section
/-! # Cursor advances and occupied physical intervals of report preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Packing.BottomReports

/-- The number of compact packed source scalars in a list of genuine original bundles. -/
def packedWords (bs : List ReportBundle) := (bs.map fun b => 1+3*b.positions.length).sum

/-- Scalar length of the emitted supplemental checker rows for these genuine bundles. -/
def supplementWords (bs : List ReportBundle) := (bs.map fun b => 9*b.positions.length+6).sum

/-- Both cursor increments count actual emitted scalar words. -/
theorem bundle_fold_fields (bs : List ReportBundle) (q : LocalReportCursor) :
    let e := bs.foldl LocalReportCursor.advance q
    e.packed=q.packed+packedWords bs ∧ e.refs=q.refs+weightedCopies bs ∧
      e.descriptors=q.descriptors+5*weightedCopies bs ∧ e.supplement=q.supplement+supplementWords bs := by
  induction bs generalizing q with
  | nil => simp [packedWords,weightedCopies,supplementWords]
  | cons b bs ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨p,r,d,s⟩ := ih (q.advance b)
    simp only [LocalReportCursor.advance,ReportCursor.afterBundle] at p r d s
    simp only [packedWords,weightedCopies,supplementWords,List.map_cons,List.sum_cons,Nat.mul_add]
    simp only [LocalReportCursor.advance,ReportCursor.afterBundle] at ⊢
    simp only [packedWords,weightedCopies,supplementWords] at p r d s
    omega

/-- Global streams after the count writer and every original bundle of one cell. -/
theorem cell_after_fields {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    (c.after q).packed=q.packed+packedWords c.bundles ∧
    (c.after q).refs=q.refs+l.gadgets*l.countWidth+weightedCopies c.bundles ∧
    (c.after q).descriptors=q.descriptors+5*(l.gadgets+weightedCopies c.bundles) := by
  obtain ⟨p,r,d,_⟩ := bundle_fold_fields c.bundles (c.localStart q)
  rw [← c.global_end q]
  exact ⟨p,r,by simpa [ReportCell.localEnd,ReportCell.localStart,ReportCursor.afterCounts,Nat.mul_add,Nat.add_assoc] using d⟩

/-- Total compact source-word stream of the selected team. -/
def teamPacked {l : ReportLayout} (cs : List (ReportCell l)) := (cs.map fun c => packedWords c.bundles).sum

/-- The actual terminal global cursors, including the fixed count block for every owned cell. -/
theorem cells_fold_fields {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    let e := cs.foldl (fun a c => c.after a) q
    e.packed=q.packed+teamPacked cs ∧ e.refs=q.refs+cs.length*(l.gadgets*l.countWidth)+teamWeighted cs ∧
      e.descriptors=q.descriptors+5*(cs.length*l.gadgets+teamWeighted cs) := by
  induction cs generalizing q with
  | nil => simp [teamPacked,teamWeighted]
  | cons c cs ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨p,r,d⟩ := ih (c.after q)
    obtain ⟨cp,cr,cd⟩ := cell_after_fields c q
    simp only [teamPacked,teamWeighted,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.mul_add]
    simp only [teamPacked,teamWeighted,Nat.mul_add] at p r d
    rw [Nat.mul_add] at cd
    omega

/-- Half-open containment of the entire store block, allowing zero-word arrays. -/
def ReportWrite.within (s : ReportWrite) (a b : ℕ) := a ≤ s.address ∧ s.address+s.data.length ≤ b

theorem row_length (b : ReportBundle) (q : LocalReportCursor) :
    ((b.rows q).flatMap CellSparse.Packet.record).length=9*b.positions.length+6 := by
  rw [ReportBundle.rows,List.flatMap_append,List.length_append,Writer.Frame.rows_words_length]
  simp [Writer.Frame.zeroRow,
    CellSparse.Packet.record,CellSparse.Packet.port]

/-- The four physical output streams over a contiguous sequence of original bundles. -/
def bundleRange (q e : LocalReportCursor) (s : ReportWrite) :=
  s.within q.packed e.packed ∨ s.within q.refs e.refs ∨
    s.within q.descriptors e.descriptors ∨ s.within q.supplement e.supplement

theorem bundle_write_range (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor)
    (s : ReportWrite) (hs : s∈b.writes l q) : bundleRange q (q.advance b) s := by
  simp only [ReportBundle.writes,operandWrites,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with (rfl|rfl)|(rfl|rfl)
  · exact Or.inl ⟨le_rfl,by simp [LocalReportCursor.advance,ReportCursor.afterBundle,TallySidecar.fields_length]; omega⟩
  · exact Or.inr (Or.inr (Or.inr ⟨le_rfl,by rw [row_length]; change q.supplement+(9*b.positions.length+6) ≤ q.supplement+9*b.positions.length+6; omega⟩))
  · exact Or.inr (Or.inl ⟨le_rfl,by simp [ReportBundle.frame,DiagonalTallyOperandArray.Frame.nrefs,
      LocalReportCursor.advance,ReportCursor.afterBundle,ReportBundle.useCount]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨le_rfl,by simp [ReportBundle.frame,DiagonalTallyOperandArray.Frame.nrows,
      LocalReportCursor.advance,ReportCursor.afterBundle,ReportBundle.useCount]⟩))

theorem bundleWrites_range (l : ReportLayout) (bs : List ReportBundle) (q : LocalReportCursor)
    (s : ReportWrite) (hs : s∈bundleWrites l bs q) :
    bundleRange q (bs.foldl LocalReportCursor.advance q) s := by
  induction bs generalizing q with
  | nil => simp [bundleWrites] at hs
  | cons b bs ih =>
    rw [bundleWrites,List.mem_append] at hs
    simp only [List.foldl_cons]
    obtain ⟨p,r,d,a⟩ := bundle_fold_fields bs (q.advance b)
    rcases hs with hb|ht
    · have h := bundle_write_range b l q s hb
      unfold bundleRange ReportWrite.within at h ⊢
      omega
    · have h := ih (q.advance b) ht
      unfold bundleRange ReportWrite.within at h ⊢
      have hp : q.packed ≤ (q.advance b).packed := by change _ ≤ q.packed+1+3*b.positions.length; omega
      have hr : q.refs ≤ (q.advance b).refs := Nat.le_add_right ..
      have hd : q.descriptors ≤ (q.advance b).descriptors := Nat.le_add_right ..
      have ha : q.supplement ≤ (q.advance b).supplement := by change _ ≤ q.supplement+9*b.positions.length+6; omega
      omega

/-- The three globally contiguous output streams shared by all cells of one owner. -/
def cursorRange (q e : ReportCursor) (s : ReportWrite) :=
  s.within q.packed e.packed ∨ s.within q.refs e.refs ∨ s.within q.descriptors e.descriptors

/-- All other stores lie in the true global cell's supplemental rows, counter pair,
width word or freshly guessed tail of the receiving bank. -/
def cellRange {l : ReportLayout} (c : ReportCell l) (s : ReportWrite) :=
  let a := l.supplement+c.number*l.supplementStride
  s.within a (a+supplementWords c.bundles) ∨ s.within (l.counters+2*c.number) (l.counters+2*c.number+2) ∨
    s.within (l.tailWidths+c.number) (l.tailWidths+c.number+1) ∨
    s.within (c.external+c.supplied) (c.external+c.supplied+c.tailWidth)

theorem cell_write_range {l : ReportLayout} (c : ReportCell l) (q : ReportCursor)
    (s : ReportWrite) (hs : s∈c.writes q) : cursorRange q (c.after q) s ∨ cellRange c s := by
  obtain ⟨p,r,d⟩ := cell_after_fields c q
  simp only [ReportCell.writes,List.mem_append] at hs
  rcases hs with (hc|hb)|hf
  · simp only [operandWrites,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl <;> left
    · apply Or.inr; apply Or.inl
      simp [ReportWrite.within,ReportCell.countFrame,DiagonalTallyOperandArray.Frame.nrefs,r]
    · apply Or.inr; apply Or.inr
      simp [ReportWrite.within,ReportCell.countFrame,DiagonalTallyOperandArray.Frame.nrows,d,Nat.mul_add]
  · have h := bundleWrites_range l c.bundles (c.localStart q) s hb
    obtain ⟨_,_,_,a⟩ := bundle_fold_fields c.bundles (c.localStart q)
    change bundleRange (c.localStart q) (c.localEnd q) s at h
    change (c.localEnd q).supplement=(c.localStart q).supplement+supplementWords c.bundles at a
    simp only [bundleRange,c.global_end q,ReportCell.localStart,ReportCursor.afterCounts,a] at h
    unfold cursorRange cellRange ReportWrite.within at *
    omega
  · right
    simp only [ReportCell.finalWrites,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl <;> simp [cellRange,ReportWrite.within,c.bits_length]

/-- Each store from the whole chronological preparation belongs to an actual owned
cell or to one of the three persistent arrays between its initial and final cursors. -/
theorem cellWrites_range {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (s : ReportWrite) (hs : s∈cellWrites cs q) :
    cursorRange q (cs.foldl (fun a c => c.after a) q) s ∨ ∃ c∈cs, cellRange c s := by
  induction cs generalizing q with
  | nil => simp [cellWrites] at hs
  | cons c cs ih =>
    simp only [cellWrites,List.mem_append] at hs
    simp only [List.foldl_cons]
    obtain ⟨p,r,d⟩ := cell_after_fields c q
    obtain ⟨ep,er,ed⟩ := cells_fold_fields cs (c.after q)
    rcases hs with hc|ht
    · rcases cell_write_range c q s hc with h|h
      · left; unfold cursorRange ReportWrite.within at h ⊢; omega
      · exact Or.inr ⟨c,List.mem_cons_self,h⟩
    · rcases ih (c.after q) ht with h|⟨v,hv,h⟩
      · left; unfold cursorRange ReportWrite.within at h ⊢; omega
      · exact Or.inr ⟨v,.tail _ hv,h⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportOperandSource
section
/-! # Reading the source fields and absolute pointer arrays of actual report operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyMaterialize DiagonalTallyOperandArray TallySidecar

/-- Read a block after the full native write history. -/
def present {w : ℕ} (m : Memory w) (s : ReportWrite) := CellPacket.WordsAt (readings m) s.address s.data

/-- The genuine output segments give every pointer that the operand materializer probes. -/
theorem arraysAt_of_present {w : ℕ} (m : Memory w) (f : Frame) (k : Kind)
    (read : ∀ s∈operandWrites f k,present m s) : f.ArraysAt k (readings m) := by
  have refs := read ⟨f.refs,List.ofFn fun i : Fin (f.nrefs k) => f.refValue k i.val⟩ (by simp [operandWrites])
  have desc := read ⟨f.descriptors,List.ofFn fun i : Fin (5*f.nrows k) => f.field k i.val⟩ (by simp [operandWrites])
  constructor
  · intro i hi
    simpa using desc ⟨i,by simpa using hi⟩
  · intro i hi
    simpa using refs ⟨i,by simpa using hi⟩

private theorem source_fields (ps : List Position) (i : ℕ) :
    (ps.flatMap Position.fields)[3*i]?=(ps[i]?).map Position.parameter ∧
    (ps.flatMap Position.fields)[3*i+1]?=(ps[i]?).map Position.place := by
  induction ps generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i => simpa [Position.fields,Nat.mul_succ,Nat.add_assoc] using ih i

/-- Real packed scalar positions read the immutable parameter name and exponent place of each
specific clone. The bounds also handle bundles with no copies without any division probe. -/
theorem ReportBundle.sourceWords {w : ℕ} (b : ReportBundle) (q : ReportCursor) (m : Memory w)
    (stored : present m ⟨q.packed,fields b.positions⟩) (i : Fin b.useCount) :
    let a := q.packed+3*(i.val/b.header.copies)+1
    (m a).val=(b.source i).parameter ∧ (m (a+1)).val=(b.source i).place := by
  have hi := i.isLt
  change i.val<b.positions.length*b.header.copies at hi
  have hb : 0<b.header.copies := by
    by_contra! hz
    have e : b.header.copies=0 := by omega
    simp [e] at hi
  let j := i.val/b.header.copies
  have hj : j<b.positions.length := (Nat.div_lt_iff_lt_mul hb).mpr hi
  have h0 : 3*j+1<(fields b.positions).length := by rw [fields_length]; omega
  have h1 : 3*j+1+1<(fields b.positions).length := by rw [fields_length]; omega
  have a0 := stored ⟨3*j+1,h0⟩
  have a1 := stored ⟨3*j+1+1,h1⟩
  have src := source_fields b.positions j
  have f0 : (fields b.positions)[3*j+1]?=some (b.source i).parameter := by
    simpa [fields,source,List.getElem?_eq_getElem hj,j] using src.1
  have f1 : (fields b.positions)[3*j+1+1]?=some (b.source i).place := by
    simpa [fields,source,List.getElem?_eq_getElem hj,j] using src.2
  simp only [List.getElem?_eq_getElem h0,List.getElem?_eq_getElem h1,Option.some.injEq] at f0 f1
  change (m (q.packed+3*j+1)).val=_ ∧ (m (q.packed+3*j+1+1)).val=_
  constructor
  · simpa only [readings,Nat.add_assoc] using a0.trans f0
  · simpa only [readings,Nat.add_assoc] using a1.trans f1

/-- Every five-word descriptor is available to the native materializer at its actual position. -/
def residents {w : ℕ} (m : Memory w) : ℕ → List Operand → Prop
  | _,[] => True
  | p,o::os => o.resident m p ∧ residents m (p+5) os

/-- Concatenation preserves the five-word physical stride. -/
theorem residents_append {w : ℕ} (m : Memory w) (p : ℕ) (xs ys : List Operand)
    (hx : residents m p xs) (hy : residents m (p+5*xs.length) ys) : residents m p (xs++ys) := by
  induction xs generalizing p with
  | nil => simpa using hy
  | cons x xs ih =>
    exact ⟨hx.1,ih (p+5) hx.2 (by simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hy)⟩

/-- Per-ordinal physical reads imply readiness of the whole finite block. -/
theorem residents_ofFn {w n : ℕ} (m : Memory w) (p : ℕ) (os : Fin n → Operand)
    (each : ∀ i, (os i).resident m (p+5*i.val)) : residents m p (List.ofFn os) := by
  induction n generalizing p with
  | zero => simp [residents]
  | succ n ih =>
    rw [List.ofFn_succ]
    refine ⟨by simpa using each 0,ih (p+5) (fun i => os i.succ) ?_⟩
    intro i
    simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using each i.succ

/-- From actual operand reads, only address ranges and ordinary arithmetic bounds remain
to obtain the verified materializer's full source condition. -/
theorem supplied_of_residents {w : ℕ} (m : Memory w) (p limit : ℕ) (os : List Operand)
    (inputs : residents m p os) (room : p+5*os.length ≤ limit)
    (bounds : ∀ o∈os, o.before limit ∧ o.fits w) : supplied m limit p os := by
  induction os generalizing p with
  | nil => trivial
  | cons o os ih =>
    simp only [List.length_cons,Nat.mul_succ] at room
    have head := bounds o List.mem_cons_self
    exact ⟨by omega,head.1,inputs.1,head.2,ih (p+5) inputs.2 (by omega)
      (fun x hx => bounds x (.tail _ hx))⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportBitsRead
section
/-! # Absolute readback and uniqueness of the compact report choice bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA VPVNP.BurstRAM VPVNP.TapeWord

/-- Each physical raw bit in a list occupies one ordinary word. -/
def literalBitsAt (m : ℕ → ℕ) (p : ℕ) (bs : List Bool) := CellPacket.WordsAt m p (bs.map Bool.toNat)

/-- Read a list of bundles in the same order as the actual use report tail. -/
def useBitsAt (m : ℕ → ℕ) : ℕ → List ReportBundle → Prop
  | _,[] => True
  | p,b::bs => (∀ i : Fin b.useCount,m (p+i.val)=(b.uses i).toNat) ∧
    useBitsAt m (p+b.useCount) bs

private theorem ofFn_bits {n : ℕ} (m : ℕ → ℕ) (p : ℕ) (f : Fin n → Bool)
    (h : literalBitsAt m p (List.ofFn f)) (i : Fin n) : m (p+i.val)=(f i).toNat := by
  simpa using h ⟨i.val,by simp⟩

theorem count_bits {u H : ℕ} (m : ℕ → ℕ) (p : ℕ) (f : Fin u → Fin H → Bool)
    (h : literalBitsAt m p (List.ofFn fun g => List.ofFn (f g)).flatten) :
    ∀ g j, m (p+g.val*H+j.val)=(f g j).toNat := by
  induction u generalizing p with
  | zero => exact fun g => g.elim0
  | succ u ih =>
    rw [literalBitsAt,List.ofFn_succ,List.flatten_cons,List.map_append] at h
    intro g
    refine Fin.cases ?_ (fun i j => ?_) g
    · intro j
      simpa using ofFn_bits m p (f 0) h.left j
    · have hr : literalBitsAt m (p+H) (List.ofFn fun g => List.ofFn (f g.succ)).flatten := by
        simpa only [literalBitsAt,List.length_map,List.length_ofFn] using h.right
      simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (p+H) (fun g => f g.succ) hr i j

theorem use_bits (m : ℕ → ℕ) (p : ℕ) (bs : List ReportBundle)
    (h : literalBitsAt m p (bs.flatMap fun b => List.ofFn b.uses)) : useBitsAt m p bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    rw [literalBitsAt,List.flatMap_cons,List.map_append] at h
    exact ⟨ofFn_bits m p b.uses h.left,ih (p+b.useCount) (by
      simpa only [literalBitsAt,List.length_map,List.length_ofFn,ReportBundle.useCount] using h.right)⟩

/-- Any later memory retaining the genuine contiguous choice words supplies the checked
gadget fields and exactly one use bit per represented marked copy. -/
theorem ReportCell.readBits {l : ReportLayout} (c : ReportCell l) (m : ℕ → ℕ)
    (h : literalBitsAt m (c.external+c.supplied) c.bits) :
    (∀ g j, m (c.external+c.supplied+g.val*l.countWidth+j.val)=(c.counts g j).toNat) ∧
    useBitsAt m (c.external+c.supplied+l.gadgets*l.countWidth) c.bundles := by
  rw [literalBitsAt,bits,List.map_append] at h
  refine ⟨count_bits _ _ _ h.left,use_bits _ _ _ ?_⟩
  simpa [literalBitsAt,List.length_flatten,List.map_ofFn,Function.comp_def,List.ofFn_const] using h.right

/-- Checking a fixed-width gadget multiplicity forces every physically guessed digit of it. -/
theorem countBits_unique {n : ℕ} (a b : Fin n → Bool)
    (h : value (List.ofFn a)=value (List.ofFn b)) : a=b :=
  List.ofFn_injective (eq_of_length_value (by simp) h)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputsBundle
section
/-! # Recovering all private bundle inputs through the native chronological writes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Packing.BottomReports RoutingISA

/-- Addresses containing original scanner input words survive the listed stores. -/
def ReportReadsClear (live : ℕ → Prop) (ss : List ReportWrite) :=
  ∀ a, live a → ∀ t ∈ ss, a < t.address ∨ t.address+t.data.length ≤ a

theorem ReportReadsClear.sublist {live : ℕ → Prop} {ss ts : List ReportWrite}
    (h : ReportReadsClear live ts) (incl : ss ⊆ ts) : ReportReadsClear live ss :=
  fun a ha t ht => h a ha t (incl ht)

theorem ReportReadsClear.read {live : ℕ → Prop} {ss : List ReportWrite}
    (h : ReportReadsClear live ss) (m : ℕ → ℕ) {a : ℕ} (ha : live a) :
    applyWrites m ss a=m a := writes_outside m ss a (h a ha)

/-- The opaque one-copy body and scalar sidecar fit in their delivered interval.
The two translated staging bounds are private-assignment address arithmetic. -/
structure ReportBundle.SiteRoom (b : ReportBundle) (l : ReportLayout) (w description : ℕ) : Prop where
  body : (CellSparse.Packet.Source.boxBody b.factors).length ≤ l.bodyCap
  descriptionRoom : l.fieldWidth+l.bodyCap+(TallySidecar.bits l.fieldWidth b.positions).length ≤ description
  values : TallySidecar.Fits l.fieldWidth b.positions
  marked : b.positions.length ≤ b.header.cap
  padding : b.header.boxBase+(b.header.orig+b.positions.length) < 2^w
  translated : ∀ i < b.positions.length, b.header.boxBase+b.relative i < 2^w

/-- All seven cursors are monotone over any suffix of the actual bundle stream. -/
theorem local_le_fold (bs : List ReportBundle) (q : LocalReportCursor) :
    let t := bs.foldl LocalReportCursor.advance q
    q.packed ≤ t.packed ∧ q.refs ≤ t.refs ∧ q.descriptors ≤ t.descriptors ∧
    q.prior ≤ t.prior ∧ q.external ≤ t.external ∧ q.privateUse ≤ t.privateUse ∧
    q.supplement ≤ t.supplement ∧ q.previousRows ≤ t.previousRows := by
  induction bs generalizing q with
  | nil => simp
  | cons b bs ih =>
    have h := ih (q.advance b)
    simp only [List.foldl_cons,LocalReportCursor.advance,ReportCursor.afterBundle] at h ⊢
    omega

/-- The actual compact endpoints fit in their length-only allocated partitions. -/
structure BundleScanRoom (w : ℕ) (bs : List ReportBundle) (q : LocalReportCursor) : Prop where
  packed : (bs.foldl LocalReportCursor.advance q).packed < q.refs
  refs : (bs.foldl LocalReportCursor.advance q).refs < q.descriptors
  descriptors : (bs.foldl LocalReportCursor.advance q).descriptors < 2^w
  prior : (bs.foldl LocalReportCursor.advance q).prior < 2^w
  external : (bs.foldl LocalReportCursor.advance q).external < 2^w
  privateUse : (bs.foldl LocalReportCursor.advance q).privateUse < 2^w
  supplement : (bs.foldl LocalReportCursor.advance q).supplement ≤ q.packed
  rows : (bs.foldl LocalReportCursor.advance q).previousRows < 2^w

/-- The original receipt consists of a complete private bit string at its delivered site address. -/
def ReportBundle.delivered (b : ReportBundle) (l : ReportLayout) (description : ℕ) (m : ℕ → ℕ) :=
  ∀ j : Fin description, m (b.header.siteSlot+j.val)=
    (CellSparse.Packet.Source.siteWithTally l.fieldWidth l.bodyCap b.factors
      (TallySidecar.bits l.fieldWidth b.positions) j).toNat

/-- Recover the header and opaque site string at *each* native iteration from the original
grouped table and receipt, including after earlier packed, checker and operand stores. -/
theorem bundleInputs_of_received (w : ℕ) (l : ReportLayout) (description : ℕ)
    (bs : List ReportBundle) (q : LocalReportCursor) (p : ℕ) (original m : ℕ → ℕ)
    (live : ℕ → Prop) (read : ∀ a, live a → m a=original a)
    (clear : ReportReadsClear live (bundleWrites l bs q))
    (headers : CellPacket.WordsAt original p (bs.flatMap fun b => b.header.words))
    (headerLive : ∀ i < 6*bs.length, live (p+i))
    (sites : ∀ b ∈ bs, b.delivered l description original ∧ b.SiteRoom l w description ∧
      b.header.siteSlot+description ≤ q.packed ∧ ∀ j : Fin description, live (b.header.siteSlot+j.val))
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets < 2^w)
    (headerEnd : p+6*bs.length < 2^w) (room : BundleScanRoom w bs q) :
    bundleInputs w l description bs q p m := by
  induction bs generalizing q p m with
  | nil => trivial
  | cons b bs ih =>
    let next := q.advance b
    let t := bs.foldl LocalReportCursor.advance next
    have mono := local_le_fold bs next
    obtain ⟨hp,hr,hd,hn,he,hu,hs,hw⟩ := room
    change t.packed < q.refs at hp
    change t.refs < q.descriptors at hr
    change t.descriptors < 2^w at hd
    change t.prior < 2^w at hn
    change t.external < 2^w at he
    change t.privateUse < 2^w at hu
    change t.supplement ≤ q.packed at hs
    change t.previousRows < 2^w at hw
    change next.packed ≤ t.packed ∧ next.refs ≤ t.refs ∧ next.descriptors ≤ t.descriptors ∧
      next.prior ≤ t.prior ∧ next.external ≤ t.external ∧ next.privateUse ≤ t.privateUse ∧
      next.supplement ≤ t.supplement ∧ next.previousRows ≤ t.previousRows at mono
    dsimp only [next,LocalReportCursor.advance,ReportCursor.afterBundle] at mono
    obtain ⟨arrived,site,raw,literal⟩ := sites b List.mem_cons_self
    simp only [List.flatMap_cons] at headers
    simp only [List.length_cons,Nat.mul_succ] at headerLive headerEnd
    have headLen : b.header.words.length=6 := rfl
    refine ⟨?_,?_⟩
    · refine ⟨?_,?_,site.body,site.descriptionRoom,width,site.values,by omega,by omega,
        .inl raw,?_,?_,by omega⟩
      · intro i
        rw [read _ (headerLive i.val (by have h : i.val<6 := i.isLt; omega))]
        exact headers.left i
      · intro j
        rw [read _ (literal j)]
        exact arrived j
      · refine ⟨site.marked,?_,?_,?_,?_,site.padding,site.translated,.inr ?_⟩
        all_goals simp only [BundleHeader.writer]
        all_goals unfold ReportBundle.useCount at mono
        all_goals omega
      · constructor
        all_goals try simp only [ReportBundle.frame,DiagonalTallyOperandArray.Frame.nrows,
          DiagonalTallyOperandArray.Frame.nrefs]
        all_goals unfold ReportBundle.useCount at mono
        all_goals omega
    · have headClear := clear.sublist (ss := b.writes l q) (fun _ h => List.mem_append_left _ h)
      apply ih next (p+6) (b.image l q m)
      · intro a ha
        rw [b.writes_image,headClear.read m ha,read a ha]
      · exact clear.sublist (fun _ h => List.mem_append_right _ h)
      · simpa only [headLen] using headers.right
      · intro i hi
        simpa only [Nat.add_assoc] using headerLive (6+i) (by omega)
      · intro s h
        obtain ⟨del,fit,addr,src⟩ := sites s (List.mem_cons_of_mem _ h)
        exact ⟨del,fit,by dsimp [next,LocalReportCursor.advance,ReportCursor.afterBundle]; omega,src⟩
      · omega
      · refine ⟨?_,?_,hd,hn,he,hu,?_,hw⟩
        · change t.packed < q.refs+b.useCount
          omega
        · change t.refs < q.descriptors+5*b.useCount
          omega
        · change t.supplement ≤ q.packed+1+3*b.positions.length
          omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputsCell
section
/-! # Persistence of the true grouped headers and opaque sites across owned cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA Packing.BottomReports

/-- The per-cell read controls installed in the original frame-92 directory. -/
structure ReportLayout.ScannerControls (l : ReportLayout) (m : ℕ → ℕ) : Prop where
  supplement : m (l.control+12)=l.supplement
  stride : m (l.control+13)=l.supplementStride
  counters : m (l.control+14)=l.counters
  widths : m (l.control+7)=l.tailWidths

/-- Original grouped six-word rows and the literal one-copy private strings. -/
structure ReportCell.Received {l : ReportLayout} (c : ReportCell l) (w description : ℕ) (m : ℕ → ℕ) : Prop where
  headers : CellPacket.WordsAt m (l.bundleTable+6*c.first) (c.bundles.flatMap fun b => b.header.words)
  sites : ∀ b ∈ c.bundles, b.delivered l description m ∧ b.SiteRoom l w description

/-- Bounds on an individual global cell's actual private assignment and public arenas.
All these refer to the static input, before traversing any owned cell. -/
structure ReportCell.ScanRoom {l : ReportLayout} (c : ReportCell l) (w description packed : ℕ) : Prop where
  bundleEnd : l.bundleTable+6*(c.first+c.bundles.length)<2^w
  external : c.external+c.supplied+c.tailWidth<2^w
  privateWires : c.privateWires+c.supplied+c.tailWidth<2^w
  supplement : l.supplement+c.number*l.supplementStride+supplementWords c.bundles ≤ packed
  counterEnd : l.counters+2*c.number+1 < 2^w
  widthEnd : l.tailWidths+c.number < 2^w
  sites : ∀ b ∈ c.bundles, b.header.siteSlot+description ≤ packed

/-- Terminal cursors in the three global scratch streams. -/
structure CellScanRoom {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (w : ℕ) : Prop where
  packed : (cs.foldl (fun a c => c.after a) q).packed < q.refs
  refs : (cs.foldl (fun a c => c.after a) q).refs < q.descriptors
  descriptors : (cs.foldl (fun a c => c.after a) q).descriptors < 2^w
  prior : (cs.foldl (fun a c => c.after a) q).prior < 2^w

private theorem private_fold (bs : List ReportBundle) (q : LocalReportCursor) :
    (bs.foldl LocalReportCursor.advance q).privateUse=q.privateUse+weightedCopies bs := by
  induction bs generalizing q with
  | nil => simp [weightedCopies]
  | cons b bs ih => simp [ih,LocalReportCursor.advance,weightedCopies,Nat.add_assoc]

private theorem rows_fold_le (bs : List ReportBundle) (q : LocalReportCursor) (h : q.previousRows ≤ q.supplement) :
    (bs.foldl LocalReportCursor.advance q).previousRows ≤ (bs.foldl LocalReportCursor.advance q).supplement := by
  induction bs generalizing q with
  | nil => exact h
  | cons b bs ih => exact ih (q.advance b) (by simp only [LocalReportCursor.advance]; omega)

/-- Every native scanner input at its actual chronological memory image is determined by
the original owned rows, grouped bundle headers, private receipts and address reservations. -/
theorem cellInputs_of_received {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (w description p : ℕ) (original m : ℕ → ℕ) (live : ℕ → Prop)
    (read : ∀ a, live a → m a=original a) (clear : ReportReadsClear live (cellWrites cs q))
    (headers : CellPacket.WordsAt original p (cs.flatMap ReportCell.headerWords))
    (headerLive : ∀ i < 6*cs.length, live (p+i))
    (received : ∀ c ∈ cs, c.Received w description original)
    (sourceLive : ∀ c ∈ cs, (∀ i < 6*c.bundles.length, live (l.bundleTable+6*c.first+i)) ∧
      ∀ b ∈ c.bundles, ∀ j : Fin description, live (b.header.siteSlot+j.val))
    (controls : l.ScannerControls original) (ctlLive : ∀ j < 28, live (l.control+j))
    (controlEnd : l.control+27<2^w) (belowCounters : l.control+27<l.counters)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets < 2^w)
    (headEnd : p+6*cs.length<2^w) (cellRoom : ∀ c ∈ cs, c.ScanRoom w description q.packed)
    (room : CellScanRoom cs q w) : cellInputs w description cs q p m := by
  induction cs generalizing q p m with
  | nil => trivial
  | cons c cs ih =>
    let e := cs.foldl (fun a c => c.after a) (c.after q)
    obtain ⟨ep,er,ed,en⟩ := room
    change e.packed < q.refs at ep
    change e.refs < q.descriptors at er
    change e.descriptors < 2^w at ed
    change e.prior < 2^w at en
    obtain ⟨dp,dr,dd⟩ := cell_after_fields c q
    obtain ⟨tep,ter,ted⟩ := cells_fold_fields cs (c.after q)
    have ten := cellOperands_count cs (c.after q)
    change e.packed=_ at tep
    change e.refs=_ at ter
    change e.descriptors=_ at ted
    change e.prior=_ at ten
    have cn : (c.after q).prior=q.prior+l.gadgets+weightedCopies c.bundles := by
      simp [c.after_prior,ReportCell.operands,bundleOperands_length,ReportCell.countFrame,Nat.add_assoc]
    have hlocal := c.global_end q
    have hpack := congrArg ReportCursor.packed hlocal
    have href := congrArg ReportCursor.refs hlocal
    have hdesc := congrArg ReportCursor.descriptors hlocal
    have hprior := congrArg ReportCursor.prior hlocal
    obtain ⟨_,_,_,hsupp⟩ := bundle_fold_fields c.bundles (c.localStart q)
    change (c.localEnd q).supplement=l.supplement+c.number*l.supplementStride+supplementWords c.bundles at hsupp
    have hprivate := private_fold c.bundles (c.localStart q)
    change (c.localEnd q).privateUse=c.privateWires+c.supplied+l.gadgets*l.countWidth+weightedCopies c.bundles at hprivate
    have hrows := rows_fold_le c.bundles (c.localStart q) (Nat.zero_le _)
    change (c.localEnd q).previousRows ≤ (c.localEnd q).supplement at hrows
    have ext := c.external_end q
    have tail : c.tailWidth=l.gadgets*l.countWidth+weightedCopies c.bundles := rfl
    have g := cellRoom c List.mem_cons_self
    obtain ⟨bh,ex,pr,sup,ce,we,raw⟩ := g
    obtain ⟨rows,sites⟩ := received c List.mem_cons_self
    obtain ⟨bhLive,rawLive⟩ := sourceLive c List.mem_cons_self
    simp only [List.flatMap_cons] at headers
    simp only [List.length_cons,Nat.mul_succ] at headEnd headerLive
    have hc := clear.sublist (ss := c.writes q) (fun _ h => List.mem_append_left _ h)
    have hprefix := hc.sublist (ss := operandWrites (c.countFrame q) .count ++
        bundleWrites l c.bundles (c.localStart q)) (fun _ h => List.mem_append_left _ h)
    have hcount := hprefix.sublist (ss := operandWrites (c.countFrame q) .count)
      (fun _ h => List.mem_append_left _ h)
    have countRead (a : ℕ) (ha : live a) : (c.countFrame q).image .count m a=original a := by
      rw [operandWrites_image,hcount.read _ ha,read a ha]
    have prefixRead (j : ℕ) (hj : j<28) : c.prefixImage q m (l.control+j)=original (l.control+j) := by
      rw [ReportCell.prefixImage,bundleWrites_image,operandWrites_image]
      rw [← show ∀ x y, applyWrites m (x ++ y)=applyWrites (applyWrites m x) y from
        fun x y => by simp [applyWrites,List.foldl_append]]
      rw [hprefix.read _ (ctlLive j hj),read _ (ctlLive j hj)]
    refine ⟨⟨?_,?_⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_⟩
      · intro i
        rw [read _ (headerLive i.val (by have h : i.val<6 := i.isLt; omega))]
        exact headers.left i
      · unfold ReportCell.headerFits
        omega
      · rw [read _ (ctlLive 12 (by decide)),read _ (ctlLive 13 (by decide))]
        exact ⟨controls.supplement,controls.stride⟩
      · constructor
        all_goals try simp only [ReportCell.countFrame,DiagonalTallyOperandArray.Frame.nrefs,
          DiagonalTallyOperandArray.Frame.nrows,Nat.mul_zero,Nat.add_zero]
        all_goals omega
      · apply bundleInputs_of_received w l description c.bundles (c.localStart q) _ original _ live countRead
          (hprefix.sublist (fun _ h => List.mem_append_right _ h)) rows bhLive
          (fun b hb => ⟨(sites b hb).1,(sites b hb).2,raw b hb,rawLive b hb⟩) width coords (by omega)
        constructor
        · change (c.localEnd q).packed < q.refs+l.gadgets*l.countWidth
          omega
        · change (c.localEnd q).refs < q.descriptors+5*l.gadgets
          omega
        · change (c.localEnd q).descriptors < 2^w
          omega
        · change (c.localEnd q).prior < 2^w
          omega
        · change (c.localEnd q).external < 2^w
          omega
        · change (c.localEnd q).privateUse < 2^w
          omega
        · change (c.localEnd q).supplement ≤ q.packed
          omega
        · change (c.localEnd q).previousRows < 2^w
          omega
    · refine ⟨(prefixRead 14 (by decide)).trans controls.counters,(prefixRead 7 (by decide)).trans controls.widths,
        by omega,ce,we,by omega,by omega,by omega,by omega⟩
    · apply ih (c.after q) (p+6) (c.image q m)
      · intro a ha
        rw [c.writes_image,hc.read _ ha,read _ ha]
      · exact clear.sublist (fun _ h => List.mem_append_right _ h)
      · exact headers.right
      · intro i hi
        simpa only [Nat.add_assoc] using headerLive (6+i) (by omega)
      · exact fun d hd => received d (.tail _ hd)
      · exact fun d hd => sourceLive d (.tail _ hd)
      · omega
      · intro d hd
        obtain ⟨bh',ex',pr',su',ce',we',raw'⟩ := cellRoom d (.tail _ hd)
        exact ⟨bh',ex',pr',by omega,ce',we',fun b hb => (raw' b hb).trans (by omega)⟩
      · exact ⟨by change e.packed < (c.after q).refs; omega,by change e.refs < (c.after q).descriptors; omega,ed,en⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportDisjoint
section
/-! # Separation of chronological writes into the four bundle streams and cell banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Packing.BottomReports

/-- Order of the four stream partitions over this range of original bundles. -/
def bundleOrdered (q e : LocalReportCursor) :=
  e.supplement ≤ q.packed ∧ e.packed ≤ q.refs ∧ e.refs ≤ q.descriptors

private theorem bundle_step_mono (q : LocalReportCursor) (b : ReportBundle) :
    q.supplement ≤ (q.advance b).supplement ∧ q.packed ≤ (q.advance b).packed ∧
      q.refs ≤ (q.advance b).refs ∧ q.descriptors ≤ (q.advance b).descriptors := by
  simp only [LocalReportCursor.advance,ReportCursor.afterBundle]
  omega

private theorem bundle_step_apart (l : ReportLayout) (q : LocalReportCursor) (b : ReportBundle)
    (h : bundleOrdered q (q.advance b)) : (b.writes l q).Pairwise ReportWrite.apart := by
  have len : ((b.rows q).flatMap CellSparse.Packet.record).length=9*b.positions.length+6 := by
    rw [ReportBundle.rows,List.flatMap_append,List.length_append,Writer.Frame.rows_words_length]
    simp [Writer.Frame.zeroRow,CellSparse.Packet.record,CellSparse.Packet.port]
  simp only [bundleOrdered,LocalReportCursor.advance,ReportCursor.afterBundle] at h
  simp only [ReportBundle.writes,operandWrites,List.cons_append,List.nil_append,List.pairwise_cons,
    List.mem_cons,List.not_mem_nil,or_false,List.Pairwise.nil,and_true,forall_eq_or_imp,
    forall_eq,false_implies,implies_true]
  simp only [ReportWrite.apart,ReportBundle.frame,DiagonalTallyOperandArray.Frame.nrows,
    DiagonalTallyOperandArray.Frame.nrefs,List.length_ofFn,TallySidecar.fields_length,len,ReportBundle.useCount] at *
  omega

/-- All bundle output blocks are pairwise disjoint once their actual four terminal
cursors fit before the next physical banks. -/
theorem bundleWrites_pairwise (l : ReportLayout) (bs : List ReportBundle) (q : LocalReportCursor)
    (h : bundleOrdered q (bs.foldl LocalReportCursor.advance q)) :
    (bundleWrites l bs q).Pairwise ReportWrite.apart := by
  induction bs generalizing q with
  | nil => simp [bundleWrites]
  | cons b bs ih =>
    simp only [List.foldl_cons,bundleOrdered] at h
    obtain ⟨p,r,d,a⟩ := bundle_fold_fields bs (q.advance b)
    have mono := bundle_step_mono q b
    rw [bundleWrites,List.pairwise_append]
    refine ⟨bundle_step_apart l q b (by unfold bundleOrdered; omega),
      ih (q.advance b) (by unfold bundleOrdered; omega),?_⟩
    intro s hs t ht
    have x := bundle_write_range b l q s hs
    have y := bundleWrites_range l bs (q.advance b) t ht
    unfold bundleRange ReportWrite.within at x y
    unfold ReportWrite.apart
    omega

/-- Every indexed bank used by this cell lies below the next shared partition. -/
def ReportCell.banksOrdered {l : ReportLayout} (c : ReportCell l) (packed : ℕ) :=
  c.external+c.supplied+c.tailWidth ≤ l.tailWidths ∧ l.tailWidths+c.number+1 ≤ l.supplement ∧
    l.supplement+c.number*l.supplementStride+supplementWords c.bundles ≤ l.counters ∧
    l.counters+2*c.number+2 ≤ packed

/-- The guess interval and supplemental reservation of two genuine distinct cells
are disjoint, along with their width and counter words. -/
def ReportCell.banksApart {l : ReportLayout} (c d : ReportCell l) :=
  (c.external+c.supplied+c.tailWidth ≤ d.external+d.supplied ∨
    d.external+d.supplied+d.tailWidth ≤ c.external+c.supplied) ∧
  (l.supplement+c.number*l.supplementStride+supplementWords c.bundles ≤ l.supplement+d.number*l.supplementStride ∨
    l.supplement+d.number*l.supplementStride+supplementWords d.bundles ≤ l.supplement+c.number*l.supplementStride) ∧
  c.number ≠ d.number

private theorem count_ranges {l : ReportLayout} (c : ReportCell l) (q : ReportCursor)
    (s : ReportWrite) (h : s∈operandWrites (c.countFrame q) .count) :
    s.within q.refs (c.localStart q).refs ∨ s.within q.descriptors (c.localStart q).descriptors := by
  simp only [operandWrites,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> simp [ReportWrite.within,ReportCell.localStart,ReportCursor.afterCounts,
    ReportCell.countFrame,DiagonalTallyOperandArray.Frame.nrows,DiagonalTallyOperandArray.Frame.nrefs]

private theorem final_ranges {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor)
    (s : ReportWrite) (h : s∈c.finalWrites q) :
    s.within (l.counters+2*c.number) (l.counters+2*c.number+2) ∨
    s.within (l.tailWidths+c.number) (l.tailWidths+c.number+1) ∨
    s.within (c.external+c.supplied) (c.external+c.supplied+c.tailWidth) := by
  simp only [ReportCell.finalWrites,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> simp [ReportWrite.within,c.bits_length]

private theorem one_cell_pairwise {l : ReportLayout} (c : ReportCell l) (q : ReportCursor)
    (bounds : c.banksOrdered q.packed)
    (separate : (c.after q).packed ≤ q.refs ∧ (c.after q).refs ≤ q.descriptors) :
    (c.writes q).Pairwise ReportWrite.apart := by
  obtain ⟨p,r,d⟩ := cell_after_fields c q
  have ⟨ep,er,ed,ea⟩ := bundle_fold_fields c.bundles (c.localStart q)
  change (c.localEnd q).supplement=(c.localStart q).supplement+supplementWords c.bundles at ea
  have hp : (c.localEnd q).packed=(c.after q).packed := congrArg ReportCursor.packed (c.global_end q)
  have hr : (c.localEnd q).refs=(c.after q).refs := congrArg ReportCursor.refs (c.global_end q)
  have hd : (c.localEnd q).descriptors=(c.after q).descriptors := congrArg ReportCursor.descriptors (c.global_end q)
  unfold ReportCell.banksOrdered at bounds
  have bp : (bundleWrites l c.bundles (c.localStart q)).Pairwise ReportWrite.apart :=
    bundleWrites_pairwise _ _ _ (by
      change bundleOrdered (c.localStart q) (c.localEnd q)
      simp only [bundleOrdered,hp,hr,ea,ReportCell.localStart,ReportCursor.afterCounts]
      omega)
  have cp : (operandWrites (c.countFrame q) .count).Pairwise ReportWrite.apart := by
    simp [operandWrites,ReportWrite.apart,ReportCell.countFrame,DiagonalTallyOperandArray.Frame.nrefs,
      DiagonalTallyOperandArray.Frame.nrows]
    omega
  have fp : (c.finalWrites (c.localEnd q)).Pairwise ReportWrite.apart := by
    simp [ReportCell.finalWrites,ReportWrite.apart,c.bits_length]
    omega
  simp only [ReportCell.writes,List.pairwise_append]
  refine ⟨⟨cp,bp,?_⟩,fp,?_⟩
  · intro s hs t ht
    have x := count_ranges c q s hs
    have y := bundleWrites_range l c.bundles (c.localStart q) t ht
    change bundleRange (c.localStart q) (c.localEnd q) t at y
    simp only [bundleRange,hp,hr,hd,ea,ReportCell.localStart,ReportCursor.afterCounts,ReportWrite.within] at x y
    unfold ReportWrite.apart
    omega
  · intro s hs t ht
    have y := final_ranges c (c.localEnd q) t ht
    unfold ReportWrite.within at y
    unfold ReportWrite.apart
    rcases List.mem_append.mp hs with h|h
    · have x := count_ranges c q s h
      simp only [ReportWrite.within,ReportCell.localStart,ReportCursor.afterCounts] at x
      omega
    · have x := bundleWrites_range l c.bundles (c.localStart q) s h
      change bundleRange (c.localStart q) (c.localEnd q) s at x
      simp only [bundleRange,hp,hr,hd,ea,ReportCell.localStart,ReportCursor.afterCounts,ReportWrite.within] at x
      omega

/-- The global streams advance monotonically across cells. The four cell-indexed
partitions can be visited in any order with distinct receiving-bank and cell ordinals. -/
theorem cellWrites_pairwise {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (bank : ∀ c∈cs, c.banksOrdered q.packed) (distinct : cs.Pairwise ReportCell.banksApart)
    (ordered : let e := cs.foldl (fun a c => c.after a) q; e.packed ≤ q.refs ∧ e.refs ≤ q.descriptors) :
    (cellWrites cs q).Pairwise ReportWrite.apart := by
  induction cs generalizing q with
  | nil => simp [cellWrites]
  | cons c cs ih =>
    obtain ⟨bc,br⟩ := List.forall_mem_cons.mp bank
    obtain ⟨dc,dr⟩ := List.pairwise_cons.mp distinct
    dsimp only [List.foldl_cons] at ordered
    obtain ⟨p,r,d⟩ := cell_after_fields c q
    obtain ⟨ep,er,ed⟩ := cells_fold_fields cs (c.after q)
    rw [cellWrites,List.pairwise_append]
    refine ⟨one_cell_pairwise c q bc (by omega),ih (c.after q) (fun v hv => ?_) dr (by omega),?_⟩
    · have h := br v hv
      unfold ReportCell.banksOrdered at h ⊢
      omega
    · intro s hs t ht
      have x := cell_write_range c q s hs
      have y := cellWrites_range cs (c.after q) t ht
      unfold ReportCell.banksOrdered at bc
      unfold ReportWrite.apart
      rcases y with y|⟨v,hv,y⟩
      · simp only [cursorRange,cellRange,ReportWrite.within] at x y
        omega
      · have bv := br v hv
        have different := dc v hv
        simp only [ReportCell.banksOrdered,ReportCell.banksApart] at bv different
        simp only [cursorRange,cellRange,ReportWrite.within] at x y
        omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportResident
section
/-! # Every actual prepared cell operand can be consumed by the native materializer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyMaterialize DiagonalTallyOperandArray TallySidecar

private theorem bundle_residents {w : ℕ} (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor)
    (m : Memory w) (read : ∀ x∈b.writes l q,present m x)
    (flags : ∀ i : Fin b.useCount,(m (q.external+i.val)).val=(b.uses i).toNat) :
    residents m q.descriptors (List.ofFn (b.operand q.toReportCursor q.external)) := by
  let f := b.frame l q.toReportCursor q.external
  have arrays : f.ArraysAt .unary (readings m) :=
    arraysAt_of_present m f .unary (fun x hx => read x (List.mem_append_right _ hx))
  have src : present m ⟨q.packed,fields b.positions⟩ := read _ (List.mem_append_left _ List.mem_cons_self)
  apply residents_ofFn
  intro i
  have ⟨hp,hj⟩ := b.sourceWords q.toReportCursor m src i
  exact f.unary_resident m arrays i.val i.isLt _ _ _ hp hj (flags i)

private theorem uses_residents {w : ℕ} (bs : List ReportBundle) (l : ReportLayout)
    (q : LocalReportCursor) (m : Memory w) (read : ∀ x∈bundleWrites l bs q,present m x)
    (flags : useBitsAt (readings m) q.external bs) :
    residents m q.descriptors (bundleOperands bs q.toReportCursor q.external) := by
  induction bs generalizing q with
  | nil => trivial
  | cons b bs ih =>
    have fst := bundle_residents b l q m (fun x hx => read x (List.mem_append_left _ hx)) flags.1
    have snd := ih (q.advance b) (fun x hx => read x (List.mem_append_right _ hx)) flags.2
    apply residents_append _ _ _ _ fst
    simpa only [List.length_ofFn,LocalReportCursor.advance,ReportCursor.afterBundle] using snd

/-- The actual count and unary arrays are resident together in the later memory, with
the private macro's relative count wires relocated to absolute external addresses. -/
theorem ReportCell.residents {w : ℕ} {l : ReportLayout} (c : ReportCell l) (q : ReportCursor)
    (m : Memory w) (zero : (m l.zeroAddr).val=0) (read : ∀ x∈c.writes q,present m x) :
    DiagonalTallyCellReports.residents m q.descriptors (c.operands q) := by
  let f := c.countFrame q
  have countRead (s : ReportWrite) (hs : s∈operandWrites f .count) : present m s :=
    read s (List.mem_append_left _ (List.mem_append_left _ hs))
  have arrays := arraysAt_of_present m f .count countRead
  have raw : literalBitsAt (readings m) (c.external+c.supplied) c.bits :=
    read ⟨c.external+c.supplied,c.bits.map Bool.toNat⟩ (List.mem_append_right _ (by simp [ReportCell.finalWrites]))
  obtain ⟨digits,uses⟩ := c.readBits _ raw
  have fst := residents_ofFn m q.descriptors (fun g => f.countRow g (c.counts g))
    (fun g => f.count_resident m arrays zero g (c.counts g) (digits g))
  have snd := uses_residents c.bundles l (c.localStart q) m
    (fun x hx => read x (List.mem_append_left _ (List.mem_append_right _ hx))) uses
  apply residents_append _ _ _ _ fst
  simpa only [List.length_ofFn,localStart,ReportCursor.afterCounts,f,countFrame] using snd

private theorem fold_desc (bs : List ReportBundle) (q : ReportCursor) :
    (bs.foldl ReportCursor.afterBundle q).descriptors=q.descriptors+5*weightedCopies bs := by
  induction bs generalizing q with
  | nil => simp [weightedCopies]
  | cons b bs ih =>
    simp [List.foldl_cons,ih,ReportCursor.afterBundle,weightedCopies,Nat.mul_add,Nat.add_assoc]

/-- The next true physical descriptor position is the end of this cell's emitted list. -/
theorem ReportCell.after_descriptors {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    (c.after q).descriptors=q.descriptors+5*(c.operands q).length := by
  simp [after,fold_desc,operands,ReportCursor.afterCounts,bundleOperands_length,countFrame,Nat.mul_add,Nat.add_assoc]

/-- The entire actual owned-cell list has a consecutive sequence of resident descriptors. -/
theorem cellResidents {w : ℕ} {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (m : Memory w) (zero : (m l.zeroAddr).val=0) (read : ∀ x∈cellWrites cs q,present m x) :
    residents m q.descriptors (cellOperands cs q) := by
  induction cs generalizing q with
  | nil => trivial
  | cons c cs ih =>
    apply residents_append
    · exact c.residents q m zero (fun x hx => read x (List.mem_append_left _ hx))
    · rw [← c.after_descriptors]
      exact ih (c.after q) (fun x hx => read x (List.mem_append_right _ hx))

/-- Direct physical precondition of the compiled materializer after the native report
preparation. Besides the original zero literal it uses only numerical address/word bounds
and separation of the concrete write intervals, rather than hypothesized operand contents. -/
theorem supplied_after_prepare {w : ℕ} {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (m mt : Memory w) (limit : ℕ)
    (image : readings mt=Function.update (cellImages cs q (readings m)) (l.frame+35) (cellOperands cs q).length)
    (apart : (prepareWrites cs q).Pairwise ReportWrite.apart) (z : (m l.zeroAddr).val=0)
    (zeroRoom : ∀ t∈prepareWrites cs q, l.zeroAddr<t.address ∨ t.address+t.data.length ≤ l.zeroAddr)
    (room : q.descriptors+5*(cellOperands cs q).length ≤ limit)
    (bounds : ∀ o∈cellOperands cs q,o.before limit ∧ o.fits w) :
    supplied mt limit q.descriptors (cellOperands cs q) := by
  rw [prepareWrites_image] at image
  have zero : (mt l.zeroAddr).val=0 := by
    change readings mt l.zeroAddr=0
    rw [image,writes_outside _ _ _ zeroRoom]
    exact z
  apply supplied_of_residents _ _ _ _ (cellResidents cs q mt zero ?_) room bounds
  intro x hx
  unfold present
  rw [image]
  exact writes_readback _ _ apart _ (List.mem_append_left _ hx)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end
end
end
