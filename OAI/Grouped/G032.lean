module
-- Split at an original section boundary. See NOTICE and audit/line-limits.md.
public import OAI.Grouped.G032First

@[expose] public section
-- CLEAN MODULE OAI.Compact.P069
section


-- ORIGINAL MODULE OAI.Fused.B0261x1
section


-- SOURCE OAI.Computability.BorderVNP.CubeLabelProducerClock
section
/-! # Counting all source slots, including holes, in the public label clock

The terminal internal cable array contains the reserved bands and bank templates at
every shortening step. The exterior layout reserves up to four intervals per original
team/site pair. Deliveries are the compacted nonempty candidates. The cost uses the
original grid size even when many terminal cells are empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open Crossing Shortening Shortening.PublicCapacity Packing TeamScales Filter

/-- A repeated directed Cayley grid uses a single public edge slot per neighbor
and site. Copy multiplicity enlarges widths inside these slots. -/
def gridShape (sites directions : ℕ) : Shape := ⟨sites,sites*directions⟩

/-- Exact site and cable rectangle sizes for the actual initial repeated host. -/
theorem gridShape_physical {D n : ℕ} {P G J : Type} [Group G] [Fintype G] [Fintype J]
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (step : J → G)
    (input : P ≃ Fin n) (order : Fin (Fintype.card G) ≃ G) (bits : P → ℕ)
    (slots : ℕ) (room : n ≤ slots) (s h b : ℕ) :
    let N := (GridPlacement.publicGridSlots position step input order bits slots room s h).repeatGrid b
    gridShape (Fintype.card G) (Fintype.card J) = ⟨Fintype.card N.Site,Fintype.card N.Edge⟩ := by
  change gridShape (Fintype.card G) (Fintype.card J) = Shape.mk (Fintype.card G) (Fintype.card (G×J))
  simp [gridShape,Fintype.card_prod]

/-- Static public descriptors of one full producer configuration. The count is in
terms of initial tiles, not the number of occupied terminal cells. -/
theorem producer_count {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    (fan rounds extra dirs bins T V : ℕ) (hf : 1 ≤ fan) (seeds : ℕ → ℕ → ℕ)
    (seed : ∀ t j, seeds t j ≤ V*bins) (d : Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (hb : 0 < d.block) (fields : d.fields ≤ 2) (room : d.processors*d.literal ≤ d.sites*d.block)
    (sites : d.processors ≤ d.sites) (entries : d.entries ≤ d.teams*d.sites) (grid : d.sites = V)
    (l : Layout) (cells : l.cells ≤ V) (ext : ℕ) (extBound : ext ≤ 4*d.teams*V)
    (cableRows : l.cableCount ≤ (epochRows e fan rounds extra seeds (gridShape V dirs) T).edges + ext)
    (del : l.deliveryCount = (d.directory pp lp).length) :
    let M := max ((epochFactor e fan rounds extra bins)^T) d.teams
    1+l.cells+l.cableCount+l.deliveryCount ≤ (dirs+16)*(V+1)*(M+1) := by
  intro M
  have hi := epochRows_le e hf rounds extra V bins seeds seed (gridShape V dirs) T
  have dat := (d.directory_length_le pp lp).trans (d.candidates_le hb fields room sites entries)
  rw [grid,← del] at dat
  let G := epochFactor e fan rounds extra bins
  have gM : G^T ≤ M := le_max_left ..
  have dM : d.teams ≤ M := le_max_right ..
  have hV : (gridShape V dirs).volume V ≤ (dirs+3)*(V+1) := by
    dsimp [gridShape,Shape.volume]; nlinarith
  have edges : (epochRows e fan rounds extra seeds (gridShape V dirs) T).edges ≤ M*((dirs+3)*(V+1)) :=
    (show _ ≤ (epochRows e fan rounds extra seeds (gridShape V dirs) T).volume V by
      unfold Shape.volume; omega).trans (hi.trans (Nat.mul_le_mul gM hV))
  have traffic : d.teams*V ≤ M*V := Nat.mul_le_mul_right V dM
  have all : 1+l.cells+l.cableCount+l.deliveryCount ≤ 1+V+M*((dirs+3)*(V+1))+12*(M*V) := by
    rw [Nat.mul_assoc 4] at extBound
    omega
  apply all.trans
  nlinarith only [Nat.zero_le M,Nat.zero_le V,Nat.zero_le dirs,Nat.zero_le (dirs*V)]

/-- A clock with global rectangle count charged against the *initial* grid,
allowing for compacted or vacant terminal cells. -/
theorem directoryTicks_le_initial (l : Layout) (m : ℕ → ℕ) (z B V M : ℕ) (hz : l.labels = z+1)
    (h : 1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1)) :
    directoryTicks l z m ≤ MeanChoice.scanEnvelope (600*B) V M l.labels := by
  apply (directoryTicks_le l m z hz).trans
  have hh := Nat.mul_le_mul (Nat.mul_le_mul_left 600 h)
    (Nat.pow_le_pow_right (show 0 < l.labels+1 by omega) (show 3 ≤ 6 by decide))
  simpa only [MeanChoice.scanEnvelope,Nat.mul_assoc] using hh

/-- The maximal fixed-slot multiplicity per original tile obeys the sparse
power bound, for both shortening templates and exterior team copies. -/
theorem multiplicity_le {α τ : ℝ} {G K n : ℕ} (hn : 1 ≤ n) (hτ : 0 ≤ τ)
    (hα : α ≤ 1/1000) (hG : 1 ≤ G) (hK : 1 ≤ K)
    (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ((max (G^epochs τ n) (teams α τ K n) : ℕ) : ℝ) ≤ (n:ℝ)^(1/100 : ℝ) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have g := epoch_growth_le (show 1 ≤ (G:ℝ) by exact_mod_cast hG) hn hτ growth
  have k := teams_le hK hn hτ fan
  rw [Nat.cast_max]
  apply max_le
  · exact_mod_cast g.trans (Real.rpow_le_rpow_of_exponent_le hn' (show α/10 ≤ 1/100 by linarith))
  · exact k.trans (Real.rpow_le_rpow_of_exponent_le hn' (show 2*α ≤ 1/100 by linarith))

/-- The native clock of the rectangular source arrays, even before hole
compaction, is eventually strictly below the public §8.1 clock. -/
theorem eventually_producer_clock {α τ : ℝ} (hα : 0 < α) (a : ℕ) (small : α*a < 1/10^6)
    (hα' : α ≤ 1/1000) (hτ : 0 ≤ τ) (G K B : ℕ) (hG : 1 ≤ G) (hK : 1 ≤ K)
    (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r V z : ℕ) (l : Layout) (m : ℕ → ℕ), 1 ≤ r →
      (V:ℝ) ≤ r*(n:ℝ)^(9/10 : ℝ) → l.labels = labelCount α a n → l.labels = z+1 →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(max (G^epochs τ n) (teams α τ K n)+1) →
      (directoryTicks l z m : ℝ) < r*(n:ℝ)^(95/100 : ℝ) := by
  filter_upwards [MeanChoice.eventually_scanEnvelope hα a small (600*B) 1,eventually_ge_atTop 1] with n clk hn
  intro r V z l m hr hV Z hz h
  have b := directoryTicks_le_initial l m z B V _ hz h
  rw [Z] at b
  have top := clk r V _ hr (by simpa only [Nat.cast_one,one_mul] using hV)
    (multiplicity_le hn hτ hα' hG hK growth fan)
  apply lt_of_le_of_lt _ top
  exact_mod_cast b

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelScratch
section
/-! # Allocation and word room for the complete contiguous chooser scratch region -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open TeamScales MeanChoice Filter

/-- Lay out labels, heads, paired nodes, demand and both mean arrays consecutively
starting at `base`, above the geometry and delivery producers. -/
def Layout.placed (l : Layout) (base : ℕ) : Layout :=
  let heads := base+l.cells
  let nodes := heads+l.cells
  let data := nodes+8*l.cableCount
  let cableMean := data+l.cells
  {l with heads,nodes,data,cableMean,dataMean := cableMean+l.labels^2}

/-- One-past-end address of the six arrays, including the output labels. -/
def scratchEnd (l : Layout) (base : ℕ) :=
  base+3*l.cells+8*l.cableCount+l.labels^2+l.labels

/-- Contiguous placement satisfies each disjointness requirement of the native initializer. -/
theorem Layout.allocated_placed (l : Layout) (base : ℕ) (cab : l.cables+l.cableCount*3 ≤ base)
    (del : l.deliveries+l.deliveryCount*7 ≤ base) : Allocated (l.placed base) := by
  constructor <;> dsimp only [Layout.placed] <;> (try rw [pow_two]) <;> omega

/-- Word address immediately following the final populated mean array. -/
theorem Layout.placed_end (l : Layout) (base : ℕ) :
    (l.placed base).dataMean+l.labels = scratchEnd l base := by
  unfold placed scratchEnd; ring

/-- Allocation never needs more words than the initializer's clock allowance. -/
theorem scratchEnd_le_init (l : Layout) (base : ℕ) : scratchEnd l base ≤ base+initTicks l := by
  unfold scratchEnd initTicks
  omega

/-- On the manuscript clock the whole chooser region occupies at most `nr` words
after the geometry and input-array high-water address. -/
theorem scratchEnd_le_polynomial (l : Layout) (base d n r z : ℕ) (m : ℕ → ℕ)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (old : base ≤ (2*n*r)^d)
    (clock : (directoryTicks l z m : ℝ) < r*(n:ℝ)^(95/100 : ℝ)) :
    scratchEnd l base ≤ (2*n*r)^(d+2) := by
  let X := 2*n*r
  have two : 2 ≤ X := by
    have hp : 0 < n*r := Nat.mul_pos hn hr
    dsimp [X]; rw [Nat.mul_assoc]; omega
  have hnr : n*r ≤ X := by dsimp [X]; rw [Nat.mul_assoc]; omega
  have pow : (n:ℝ)^(95/100 : ℝ) ≤ n := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
      (show (95/100 : ℝ) ≤ 1 by norm_num)
  have cl := clock.le.trans (mul_le_mul_of_nonneg_left pow (Nat.cast_nonneg r))
  have max : directoryTicks l z m ≤ n*r := by rw [mul_comm] at cl; exact_mod_cast cl
  have budget : initTicks l ≤ directoryTicks l z m := Nat.le_add_right ..
  have h₁ : base ≤ X^(d+1) := old.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have h₂ : n*r ≤ X^(d+1) := hnr.trans (Nat.le_self_pow (by omega) _)
  calc
    scratchEnd l base ≤ base+initTicks l := scratchEnd_le_init ..
    _ ≤ X^(d+1)+X^(d+1) := Nat.add_le_add h₁ ((budget.trans max).trans h₂)
    _ = X^(d+1)*2 := by omega
    _ ≤ X^(d+1)*X := Nat.mul_le_mul_left _ two
    _ = _ := (pow_succ X (d+1)).symm

/-- All allocated addresses and all volume and score words fit simultaneously
from a polynomial producer base and the actual clock and volume bounds. -/
theorem eventually_scratch_word {α ξ : ℝ} (hα : 0 < α) (a : ℕ) (small : α*a < 1/10^6)
    (hξ : 0 ≤ ξ) (B d : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ r R w base z (l : Layout) (m : ℕ → ℕ),
      1 ≤ r → R ≤ n → logWidth r n^2 ≤ w → base ≤ (2*n*r)^d → l.labels = labelCount α a n →
      (directoryTicks l z m : ℝ) < r*(n:ℝ)^(95/100 : ℝ) →
      inputWidth l m ≤ B*(exterior ξ r n*R+1) →
      scratchEnd l base + wordEnvelope l.labels (inputWidth l m) < 2^w := by
  filter_upwards [eventually_envelope hα a small hξ B (d+2),eventually_ge_atTop 1] with n word hn
  intro r R w base z l m hr hR hw old Z clock volume
  rw [Z]
  exact word r R w _ _ hr hR hw (scratchEnd_le_polynomial l base d n r z m hn hr old clock) volume

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0309x1
section


-- SOURCE OAI.Computability.BorderVNP.CubeHostScatterPhysicalEnds
section
/-! # Reading the physical crossing bits copied into the host cell banks

The interval scan records the within-bin ordinal of each positive crossing.
The two endpoint cells and the true product labels determine the pair-directory
row. Substituting these actual reads into the host scatter recovers each
corresponding original demand or singleton bit in the supplied cell bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open Physical NativeIntervals HostAddress Crossing Tally VPVNP.MotifBase
open RoutingISA VPVNP.BurstRAM

variable {D m n d blocks b h K s : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
variable {N : Network D P bits} {cell : N.Site → Cell} {il : NativeIntervals.Layout}
variable {before dir mem : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin il.count}
variable {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {hz : d^(n+1)=il.alphabet}

/-- Scalar table shape and resident words as read at the start of the host copy.
The two endpoint columns and the width come from the chooser's processed cable
directory. The ordinal comes from the subsequent native interval scan. -/
structure ResidentRows (l : Layout) (il : NativeIntervals.Layout) (before dir mem : ℕ → ℕ)
    (n d blocks b h K s : ℕ) : Prop where
  count : l.count = il.count
  alphabet : l.alphabet = il.alphabet
  endpoints : ∀ (r : Fin il.count), l.cell mem r.val false = il.src before r.val ∧
    l.cell mem r.val true = il.dst before r.val ∧ l.width mem r.val = il.width before r.val
  labels : ∀ (r : Fin il.count) (side : Bool),
    mem (l.labels+l.cell mem r.val side)=before (il.labels+l.cell mem r.val side)
  ordinals : ∀ (r : Fin il.count), mem (l.ordinals+r.val)=dir (il.ordinals+r.val)
  triples : Padding.TripleWords n d blocks l.pairs mem
  bankShape : l.blocks=blocks ∧ l.bc=h*b ∧ l.bankWidth=bankWidth n b h K s ∧ l.selectorWidth=selectorWidth n K h

private theorem ResidentRows.key {l : Layout} (data : ResidentRows l il before dir mem n d blocks b h K s)
    (r : Fin il.count) : l.key mem r.val=il.key before r.val := by
  rw [Layout.key,NativeIntervals.Layout.key,data.labels r false,data.labels r true,
    (data.endpoints r).1,(data.endpoints r).2.1,data.alphabet]

variable {l : Layout}
variable (data : ResidentRows l il before dir mem n d blocks b h K s)
variable (rows : PhysicalRows N cell il before ord row cells label (productCode n d il.alphabet hz))
variable (img : il.Image before il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ blocks*(h*b))

include rows data in
/-- A positive physical crossing has its genuine endpoints and width in the host's
current RAM, including when other sparse rows denote zero-width cables. -/
theorem ResidentRows.crossing (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let k := (row (ord e)).val
    l.cell mem k false = cells (crossSrc N cell e) ∧ l.cell mem k true = cells (crossDst N cell e) ∧
      l.width mem k = N.width e.val := by
  intro k
  obtain cols | empty := rows.cable (ord e)
  · rw [ord.symm_apply_apply] at cols
    exact ⟨(data.endpoints _).1.trans cols.1,(data.endpoints _).2.1.trans cols.2.1,(data.endpoints _).2.2.trans cols.2.2⟩
  · have bad := empty.2
    rw [ord.symm_apply_apply] at bad
    change N.width e.val = 0 at bad
    exact ((Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)) bad).elim

include rows data img in
/-- The true native source pointer of a crossing bit equals the original padded
host slot's endpoint address, for either side and either kind of pair. -/
theorem ResidentRows.source_eq (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) (side : Bool) :
    let q := packedSlotEmbedding N cell ord label blocks (h*b) cap ⟨e,j⟩
    l.source mem (row (ord e)).val side j.val =
      address d (n+1) blocks (h*b) l.packets (bankWidth n b h K s) (selectorWidth n K h)
        l.singles (code q.1.1) (code q.1.2) q.2.val side := by
  intro q
  let r := row (ord e)
  have spec := rows.packedSlot img blocks (h*b) cap e j
  change il.key before r.val = pairCode _ q.1 ∧ q.2.val = dir (il.ordinals+r.val)+j.val at spec
  have key : l.key mem r.val=code q.1.1*d^(n+1)+code q.1.2 := by
    rw [data.key r,spec.1]
    change code q.1.1 * il.alphabet + code q.1.2 = _
    rw [← hz]
  have off : mem (l.ordinals+r.val)+j.val=q.2.val := by rw [data.ordinals r,spec.2]
  obtain ⟨kind,first,vertex⟩ := data.triples q.1.1 q.1.2
  obtain ⟨blocksEq,bc,width,sel⟩ := data.bankShape
  change l.source mem r.val side j.val = _
  rw [Layout.source,key,kind,first,vertex,off,blocksEq,bc,width,sel]
  unfold address
  by_cases full : ∀ i < n+1, PairDirectory.digit d (code q.1.1) i ≠ PairDirectory.digit d (code q.1.2) i
  · have yes := (PairDirectory.kind_one_iff ..).mpr full
    simp only [yes,one_ne_zero,ite_false,ite_true,Nat.add_assoc]
  · have no : PairDirectory.kind d (code q.1.1) (code q.1.2) (n+1)=0 := by
      have binary (k : ℕ) : PairDirectory.kind d (code q.1.1) (code q.1.2) k ≤ 1 := by
        induction k with
        | zero => exact le_rfl
        | succ k ih => unfold PairDirectory.kind; split <;> omega
      have neq := mt (PairDirectory.kind_one_iff ..).mp full
      have le := binary (n+1)
      omega
    simp only [no,zero_ne_one,ite_false,ite_true]

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeHostScatterScheduledRows
section
/-! # The scheduled team clock on the actual sparse host cable directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open Physical NativeIntervals HostAddress Crossing Tally VPVNP.MotifBase
open RoutingISA VPVNP.BurstRAM
open scoped Classical

variable {D m n d blocks b h K s : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    {N : Network D P bits} {cell : N.Site → Cell} {il : NativeIntervals.Layout} {l : Layout}
    {before dir mem : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin il.count}
    {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {code : Label (n+1) d ↪ Fin il.alphabet}
    (data : ResidentRows l il before dir mem n d blocks b h K s)
    (rows : PhysicalRows N cell il before ord row cells label code)

set_option maxHeartbeats 650000

/-- The resident scatter directory has exactly the physical per-bin loads,
including sparse holes and zero-width records. Its owner fetch on a live
endpoint is the scheduled owner of the original endpoint label. -/
noncomputable def ResidentRows.scheduledCables (hd : 0<d) (axis : Fin (n+1)) (owner : Fin d → ℕ)
    (cellOwner : ∀ c, mem (l.cells+2*cells c)=owner (label c axis))
    (cap : ∀ p, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) p ≤ blocks*(h*b)) :
    l.ScheduledCables mem (blocks*(h*b)) axis owner := by
  let kept (i : Fin m) : Fin l.count := Fin.cast data.count.symm (row i)
  have injective : Function.Injective kept := fun i j h => row.injective (Fin.ext (congrArg (fun x : Fin l.count => x.val) h))
  let names := cablePair ord (crossSrc N cell) (crossDst N cell) label
  let blank : Label (n+1) d := fun _ => ⟨0,hd⟩
  let names' := Function.extend kept names (fun _ => (blank,blank))
  have placed (i : Fin m) : names' (kept i) = names i := injective.extend_apply ..
  have width (i : Fin m) : l.liveWidth mem (kept i) = crossWidth N cell (ord.symm i) := by
    obtain ⟨left,right,bits⟩ := data.endpoints (row i)
    change (if l.cell mem (row i).val false = l.cell mem (row i).val true then 0 else l.width mem (row i).val) = _
    rw [left,right,bits]
    rcases rows.cable i with ⟨a,b,span⟩ | ⟨same|none,zero⟩
    · have diff : cells (crossSrc N cell (ord.symm i)) ≠ cells (crossDst N cell (ord.symm i)) :=
        fun eq => (ord.symm i).property (cells.injective eq)
      rw [a,b,ite_eq_right diff,span]
    · rw [ite_eq_left same,zero]
    · simp [none,zero]
  have hole (j : Fin l.count) (miss : j ∉ Set.range kept) : l.liveWidth mem j = 0 := by
    let r := Fin.cast data.count j
    have absent : r ∉ Set.range row := by
      rintro ⟨i,hi⟩
      exact miss ⟨i,Fin.ext (congrArg (fun z : Fin il.count => z.val) hi)⟩
    obtain ⟨a,b,span⟩ := data.endpoints r
    change (if l.cell mem j.val false = l.cell mem j.val true then 0 else l.width mem j.val) = 0
    change l.cell mem j.val false = _ at a
    change l.cell mem j.val true = _ at b
    change l.width mem j.val = _ at span
    rw [a,b,span]
    rcases rows.holes r absent with eq | zero
    · simp [eq]
    · simp [zero]
  refine ⟨names',fun p => ?_,?_⟩
  · apply le_trans _ (cap p)
    apply le_of_eq
    apply (Fintype.sum_of_injective kept injective _ _ ?_ ?_).symm
    · intro j miss
      simp [binWidth,hole j miss]
    · intro i
      simp [binWidth,placed,width,names]
  · intro j positive split
    have live : l.liveWidth mem j ≠ 0 := by simpa [Layout.liveWidth,split] using positive
    obtain ⟨i,rfl⟩ : j ∈ Set.range kept := by
      by_contra miss
      exact live (hole j miss)
    have hw : 0 < N.width (ord.symm i).val := Nat.pos_of_ne_zero (fun hz => live ((width i).trans hz))
    have cols := (rows.cable i).resolve_right fun empty => hw.ne' empty.2
    have resident := data.endpoints (row i)
    have ends := And.intro (resident.1.trans cols.1) (resident.2.1.trans cols.2.1)
    rw [placed i]
    exact ⟨(congrArg (fun k => mem (l.cells+2*k)) ends.1).trans (cellOwner _),
      (congrArg (fun k => mem (l.cells+2*k)) ends.2).trans (cellOwner _)⟩

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0343
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeEvalPacket
section
/-! # The evaluation tag on the genuine joint-packet processor header

After the fixed boot, literal gathering and extended-frame decode, the common tag is
read from the true shared exterior input. A disagreeing broadcast has no native paths.
A common positive tag invokes the evaluation branch with its true remaining clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped BigOperators Classical



variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- The physical broadcast setup sees the same real exterior words as the initialized
processor header, and every reference word in its prefix is a genuine bit. -/
theorem Wiring.broadcast_input (G : Wiring R r t d link inner n Edge) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase header dst : ℕ)
    (m : Memory w) (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    {base : ℕ} (fit : (G.transferFrame u header dst).Fits w base) :
    let f := G.transferFrame u header dst
    let F := G.processorFields u pin ext ibase hbase starbase
    f.ReferenceBits (readings m) ∧ ∀ v < f.teams, v ≠ f.team → ∀ j < f.capacity,
      readings m (f.addr v j) = readings (processorMemory F w) (f.addr v j) := by
  intro f F
  have hw : 0 < w := by
    by_contra! hz
    obtain rfl := Nat.eq_zero_of_le_zero hz
    have := fit.frame
    have := fit.out
    simp at *; omega
  have hp := f.partner_spec fit.three
  let partner : Fin (R+1) := ⟨f.partner,hp.2⟩
  have ne : u ≠ partner := fun he => hp.1 (congrArg Fin.val he.symm)
  refine ⟨?_,?_⟩
  · intro j hj
    have h := hj.trans_le fit.cap
    let pos : Fin (r*link) := ⟨j,by simpa [Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm] using h⟩
    exact (G.read_exterior_val hw u partner ne pin ext ibase hbase starbase m physical pos).trans_lt (Bool.toNat_lt _)
  · intro v hv hd j hj
    let v' : Fin (R+1) := ⟨v,hv⟩
    have hne : u ≠ v' := fun he => hd (congrArg Fin.val he.symm)
    let pos : Fin (r*link) := ⟨j,by simpa [f,Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm] using hj⟩
    exact (G.read_exterior_val hw u v' hne pin ext ibase hbase starbase m physical pos).trans
      (G.read_exterior_val hw u v' hne pin ext ibase hbase starbase (processorMemory F w) (F.containsInput_initial w) pos).symm

namespace ProcessorSlots

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

set_option maxRecDepth 4000 in
/-- The fully initialized evaluator either rejects a disagreeing physical broadcast or
continues from the actual post-copy state. On tag one, the value is the evaluation
body's finite signed path sum at the exact residual clock. The unchanged physical inputs,
preserved scalar fields and copy of the header are available for that continuation. -/
theorem jointPacket_eval_valueCoreWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout)
    (eval : Code) (he : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    let initial := processorMemory F w
    let value := nativeValue (processorMachine (withStartup eval) pub mac s F) ticks burst clock
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val → ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings initial (f.addr f.partner 0) ≠ 0 →
    jointBudget A.count w + f.readTicks + 2 ≤ ticks →
    (¬ f.Agrees (readings initial) → value = 0) ∧
    (f.Agrees (readings initial) → ∃ used b mb,
      used ≤ jointBudget A.count w + f.readTicks + 2 ∧ F.ContainsInput mb ∧
      Frame L (readings pub) (readings mb) ∧
      (∀ j < header, readings mb (dst+j) = readings initial (f.addr f.partner j)) ∧
      (∃ booted, PacketFrame L f A p.entry.length w (readings pub) (readings booted) ∧
        (∀ i : Fin 81, booted ((pub 0).val+31+i.val) = p.extension i) ∧
        DiagonalTallyBits.WordsAt booted A.dst (p.entry.map wordBits) ∧
        (∀ i : Fin d, booted (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
        (∀ i : Fin 31, booted ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
        readings mb = f.copied (readings booted) f.header) ∧
      value = boundedValue eval pub mac b mb (ticks-used) burst clock) := by
  intro G L F f p initial value scalar fits adv ex off count star one allowance
  obtain ⟨pre,z,mz,start,ct,_,phys,packet,extended,entry,ref,core⟩ := jointPacket_run_coreWith physical P S pack link n e fit u
    pin ext ibase hbase starbase pub mac s f A scalar fits adv ex off count star
  obtain ⟨bits,real⟩ := G.broadcast_input u pin ext ibase hbase starbase header dst mz phys fits
  have partner := f.partner_spec fits.three
  have eq (v : ℕ) (hv : v < f.teams) (hd : v ≠ f.team) (i : ℕ) (hi : i < f.header) :=
    real v hv hd i (hi.trans_le fits.cap)
  have agrees : f.Agrees (readings mz) ↔ f.Agrees (readings initial) :=
    forall_congr' fun v => forall_congr' fun hv => forall_congr' fun hd =>
      forall_congr' fun i => forall_congr' fun hi => by rw [eq v hv hd i hi,eq _ partner.2 partner.1 i hi]
  have test := readBroadcast_test f pub mac z mz packet.broadcast fits bits
  constructor
  · intro bad
    have empty : IsEmpty (NativePath (processorMachine (withStartup eval) pub mac s F) ticks burst clock) := by
      constructor
      intro x
      obtain ⟨⟨b,mb,r⟩,_⟩ := (Code.execute_iff_runs (withoutAccept he)).mp x.property.1
      obtain ⟨_,_,_,_,_,first,tail⟩ := Runs.seq_iff.mp (linked_iff.mp r)
      obtain ⟨_,rfl,rfl⟩ := start.unique_of_deterministic (by decide) first
      obtain ⟨_,_,_,_,_,bc,_⟩ := Runs.seq_iff.mp tail
      exact bad (agrees.mp (test.sound bc).1)
    simp [value,nativeValue]
  · intro good
    obtain ⟨hs,b,mb,bc,cap,stable,copy⟩ := test.complete (agrees.mpr good)
    change readings mb = f.copied (readings mz) f.header at copy
    have dest (j : ℕ) (hj : j < f.header) : readings mb (f.dst+j) = readings initial (f.addr f.partner j) := by
      rw [copy,f.copied_at _ hj,eq _ partner.2 partner.1 j hj]
    have nonzero : (mb f.dst).val ≠ 0 := by
      have h := dest 0 fits.branch
      simpa only [Nat.add_zero,readings] using h.trans_ne one
    have used : pre.length+hs.length+2 ≤ jointBudget A.count w + f.readTicks + 2 := by
      have pLen := start.deterministic_cost (by decide)
      have bLen := bc.deterministic_cost (by decide)
      omega
    have fh : F.header.length ≤ (pub 0).val := by
      rw [F.header_length,scalar.input_extent]
      exact fits.input
    have live : F.ContainsInput mb := by
      intro a ha
      have before : a < f.dst := (ha.trans_le fh).trans_le (by have := fits.frame; omega)
      apply Fin.ext
      change readings mb a = _
      rw [copy,f.copied_before _ _ _ before]
      exact congrArg Fin.val (phys a ha)
    have frame : Frame L (readings pub) (readings mb) := copy ▸ copied_pinFrame f L fits packet.pins
    refine ⟨pre.length+hs.length+2, Function.update b 10 (mb f.dst), mb, used, live, frame, dest,
      ⟨mz,packet,extended,entry,ref,core,copy⟩,?_⟩
    have val := startup_selected_value f eval F s start bc stable he ticks burst clock (used.trans allowance)
    simpa only [selected,ite_eq_right nonzero] using val

/-- The same signed native value with the selected pin and certificate readback. -/
theorem jointPacket_eval_valueWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout)
    (eval : Code) (he : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    let initial := processorMemory F w
    let value := nativeValue (processorMachine (withStartup eval) pub mac s F) ticks burst clock
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val → ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings initial (f.addr f.partner 0) ≠ 0 →
    jointBudget A.count w + f.readTicks + 2 ≤ ticks →
    (¬ f.Agrees (readings initial) → value = 0) ∧
    (f.Agrees (readings initial) → ∃ used b mb,
      used ≤ jointBudget A.count w + f.readTicks + 2 ∧ F.ContainsInput mb ∧
      Frame L (readings pub) (readings mb) ∧
      (∀ j < header, readings mb (dst+j) = readings initial (f.addr f.partner j)) ∧
      (∃ booted, PacketFrame L f A p.entry.length w (readings pub) (readings booted) ∧
        (∀ i : Fin 81, booted ((pub 0).val+31+i.val) = p.extension i) ∧
        DiagonalTallyBits.WordsAt booted A.dst (p.entry.map wordBits) ∧
        (∀ i : Fin d, booted (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
        readings mb = f.copied (readings booted) f.header) ∧
      value = boundedValue eval pub mac b mb (ticks-used) burst clock) := by
  intro G L F f p initial value scalar fits adv ex off count star one allowance
  have full := jointPacket_eval_valueCoreWith physical P S pack link n e fit u pin ext header dst ibase hbase starbase
    pub mac s A eval he ticks burst clock scalar fits adv ex off count star one allowance
  refine ⟨full.1,fun good => ?_⟩
  obtain ⟨used,b,mb,cap,inp,frame,dest,⟨booted,pf,ef,entry,ref,_,copy⟩,result⟩ := full.2 good
  exact ⟨used,b,mb,cap,inp,frame,dest,⟨booted,pf,ef,entry,ref,copy⟩,result⟩

/-- The ordinary signed processor instance of the program-indexed result. -/
theorem jointPacket_eval_value (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : Fits P lib r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout)
    (eval : Code) (he : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let G := wiring P lib (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    let initial := processorMemory F w
    let value := nativeValue (processorMachine (withStartup eval) pub mac s F) ticks burst clock
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val → ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffset P lib r w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings initial (f.addr f.partner 0) ≠ 0 →
    jointBudget A.count w + f.readTicks + 2 ≤ ticks →
    (¬ f.Agrees (readings initial) → value = 0) ∧
    (f.Agrees (readings initial) → ∃ used b mb,
      used ≤ jointBudget A.count w + f.readTicks + 2 ∧ F.ContainsInput mb ∧
      Frame L (readings pub) (readings mb) ∧
      (∀ j < header, readings mb (dst+j) = readings initial (f.addr f.partner j)) ∧
      (∃ booted, PacketFrame L f A p.entry.length w (readings pub) (readings booted) ∧
        (∀ i : Fin 81, booted ((pub 0).val+31+i.val) = p.extension i) ∧
        DiagonalTallyBits.WordsAt booted A.dst (p.entry.map wordBits) ∧
        (∀ i : Fin d, booted (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
        readings mb = f.copied (readings booted) f.header) ∧
      value = boundedValue eval pub mac b mb (ticks-used) burst clock) :=
  jointPacket_eval_valueWith (TeamSite.Processor.machine P lib) P S pack link n e fit u pin ext header dst ibase hbase starbase
    pub mac s A eval he ticks burst clock

end ProcessorSlots
end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalUnitTraceHeader
section
/-! # Common first bit on every accepted full tuple of finite team processors

The startup may be the multi-bit loader. Soundness of the actual broadcast
comparison forces agreement at the two ends of each shared physical link.
Every accepting team therefore reads the same zero-or-one selector.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

/-- The chronological startup, shared-header read and branch selection of one team. -/
def dispatchTable (boot eval : Code) : Code := .seq boot (.seq readBroadcast (select eval))

/-- A returning boot on the genuine header with the unchanged exterior words and
the installed scalar frame used by the following broadcast scan. -/
structure BootSnapshot {R r t d link inner n w : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (u : Fin (R+1)) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase header dst : ℕ)
    (boot : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) where
  /-- True chronological startup events. -/
  events : List (TeamRAM.Event w)
  /-- Post-startup register bank. -/
  registers : Bank w
  /-- Post-startup shared memory. -/
  mem : Memory w
  /-- Normal execution from the physical processor input. -/
  run : Runs pub mac boot bank (processorMemory (G.processorFields u pin ext ibase hbase starbase) w)
    events registers mem
  /-- Every original processor input word has its true value. -/
  input : (G.processorFields u pin ext ibase hbase starbase).ContainsInput mem
  /-- The scalar frame points at this team's physical broadcast and destination. -/
  frame : (G.transferFrame u header dst).At (readings pub) (readings mem)
  /-- All addresses and the nonempty reference prefix fit the physical word width. -/
  fit : (G.transferFrame u header dst).Fits w (pub 0).val

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {boot eval : Code}

/-- A bounded path of the complete fetched table can exist only if the actual
post-startup memory passes the incident-header comparisons. -/
theorem BootSnapshot.agrees {u : Fin (R+1)} {ibase hbase starbase header dst : ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w}
    (b : BootSnapshot G u pin ext ibase hbase starbase header dst boot pub mac bank)
    (det : boot.deterministic = true) (returns : (dispatchTable boot eval).withoutAccept = true)
    {ticks burst clock : ℕ}
    (p : NativePath (processorMachine (dispatchTable boot eval) pub mac bank
      (G.processorFields u pin ext ibase hbase starbase)) ticks burst clock) :
    (G.transferFrame u header dst).Agrees (readings b.mem) := by
  obtain ⟨⟨z,mz,run⟩,_⟩ := (Code.execute_iff_runs returns).mp p.property.1
  obtain ⟨s,m,_,_,_,pre,tail⟩ := Runs.seq_iff.mp run
  obtain ⟨_,rfl,rfl⟩ := pre.unique_of_deterministic det b.run
  obtain ⟨_,_,_,_,_,bc,_⟩ := Runs.seq_iff.mp tail
  have bits := (G.broadcast_input u pin ext ibase hbase starbase header dst b.mem b.input b.fit).1
  exact ((readBroadcast_test _ pub mac _ _ b.frame b.fit bits).sound bc).1

/-- The word tested at the reference position by every team in an accepting native tuple
is one common Boolean value, including on the all-batch finite boot program. -/
theorem acceptedTuple_commonTag
    (ibase hbase starbase header dst : Fin (R+1) → ℕ) (pub : Fin (R+1) → Arg → Word w)
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (bank : Fin (R+1) → Bank w)
    (snap : ∀ u, BootSnapshot G u pin ext (ibase u) (hbase u) (starbase u) (header u) (dst u)
      boot (pub u) (mac u) (bank u))
    (det : boot.deterministic = true) (returns : (dispatchTable boot eval).withoutAccept = true) :
    let f (u) := G.transferFrame u (header u) (dst u)
    let M (u) := processorMachine (dispatchTable boot eval) (pub u) (mac u) (bank u)
      (G.processorFields u pin ext (ibase u) (hbase u) (starbase u))
    ∀ bnd : ∀ u, Bounds r (M u).inputSize, NativeTuple M bnd →
      ∃ tag : Bool, ∀ u, readings (snap u).mem ((f u).addr (f u).partner 0) = tag.toNat := by
  intro f M bnd paths
  let val (u : Fin (R+1)) := readings (snap u).mem ((f u).addr (f u).partner 0)
  have atEdge (u v : Fin (R+1)) (hne : u ≠ v) :
      readings (snap u).mem ((f u).addr v 0) = val u :=
    (snap u).agrees det returns (paths u) v v.isLt (fun h => hne (Fin.ext h.symm)) 0 (snap u).fit.branch
  have allEqual (u v : Fin (R+1)) : val u = val v := by
    by_cases he : u = v
    · rw [he]
    have cap := (snap u).fit.branch.trans_le (snap u).fit.cap
    let pos : Fin (r*link) := ⟨0, by simpa [Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm] using cap⟩
    have wire := G.read_exterior_swap u v he pin ext (ibase u) (hbase u) (starbase u)
      (ibase v) (hbase v) (starbase v) (snap u).mem (snap v).mem (snap u).input (snap v).input pos
    exact (atEdge u v he).symm.trans ((congrArg Fin.val wire).trans (atEdge v u (Ne.symm he)))
  have bits := (G.broadcast_input 0 pin ext (ibase 0) (hbase 0) (starbase 0) (header 0) (dst 0)
    (snap 0).mem (snap 0).input (snap 0).fit).1 0 (snap 0).fit.branch
  change val 0 < 2 at bits
  by_cases hz : val 0 = 0
  · exact ⟨false,fun u => (allEqual u 0).trans hz⟩
  · exact ⟨true,fun u => (allEqual u 0).trans (by change val 0 = 1; omega)⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalUnitTraceWideBoot
section
/-! # The actual all-batch boot supplies the finite team's broadcast snapshot

The joint literal image can carry the field-valued machine prefix. Its serialized
stripe is read from the original physical processor tapes, including at batch size
one. Both boot stages preserve the input region and scalar frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open FiniteBoot GeometryAdvice

/-- The ordinary scalar boot followed by the wide finite-field advice loader. -/
def wideStartup : Code := .seq bootFrame FiniteBoot.installFrame

/-- Charged tick allowance for the deterministic wide startup on a given advice count. -/
def wideStartupBudget (w count : ℕ) : ℕ :=
  126 + (FiniteBoot.setup.slots+count*(copyStripeBit.slots+1)+1 +
    (ExtendedFrame.setup.slots+8*81*(w+1)+8))

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- Every actual jointly installed packet yields the post-startup snapshot for
the common-tag theorem and the pin frame for the unit and evaluation branches. -/
theorem wideBootSnapshot_fields (G : Wiring R r t d link inner n Edge) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase header dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w)
    (a : AdviceLayout) (pre : List (Word w)) (extension : Fin 81 → Word w)
    (D : Packing.Directory.Layout) (start tail : ℕ) (geom : Stripe) (geomBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) :
    let L := G.pinLayout u ibase hbase starbase
    let f := G.transferFrame u header dst
    let fields := G.processorFields u pin ext ibase hbase starbase
    let stripe := bootStripe a f (pre.length+81)
    PacketFrame L f a pre.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val →
    a.count = (pre.length+81)*w → a.offset+width a.count f.processors ≤ f.literal →
    ExtendedFrame.Fits w (pub 0).val a.dst pre.length →
    JointImage D start tail stripe geom (serialized (pre ++ List.ofFn extension)) geomBits strings u.val fields →
    ∃ b : BootSnapshot G u pin ext ibase hbase starbase header dst wideStartup pub mac bank,
      PacketFrame L f a pre.length w (readings pub) (readings b.mem) ∧
      (∀ i : Fin 81, b.mem ((pub 0).val+31+i.val) = extension i) ∧
      (∀ i : Fin 31, b.mem ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
      traceCost b.events ≤ wideStartupBudget w a.count := by
  intro L f fields stripe scalar fit count room space joint
  let initial := processorMemory fields w
  let mb := bootMemory pub initial 31
  obtain ⟨bs,b,boot,bc⟩ := bootFrame_run pub mac bank initial (by have := space.frameBound; omega)
  have bootFields : PacketFrame L f a pre.length w (readings pub) (readings mb) :=
    scalar.congr (boot_field pub initial)
  have inputRoom : fields.header.length ≤ (pub 0).val := by
    rw [fields.header_length,scalar.input_extent]
    exact fit.input
  have bootInput : fields.ContainsInput mb := (fields.containsInput_initial w).boot pub 31 inputRoom
  have cap : (serialized (pre ++ List.ofFn extension)).length ≤ L.processors*stripe.width := by
    simp only [serialized_length,List.length_append,List.length_ofFn]
    change (pre.length+81)*w ≤ f.processors*width a.count f.processors
    rw [← count]
    exact capacity a.count f.processors fit.procs
  have same := joint.stripe_install_eq true stripe _ (by simp) (Nat.zero_lt_succ _) cap
  have loaded : (stripe.install fields (serialized (pre++List.ofFn extension))).ContainsInput mb := by rw [same]; exact bootInput
  obtain ⟨fs,z,wide,ct,_⟩ := initialize_run a f pub mac b mb pre extension fields bootFields.broadcast
    bootFields.pins bootFields.advice fit bootFields.extension count room space loaded
  let dest := stripe.image f.stride mb a.count
  let mt := ExtendedFrame.installed dest (pub 0).val extension
  have below (j : ℕ) (hj : j < (pub 0).val+31) : mt j = mb j := by
    apply (ExtendedFrame.installed_outside dest (pub 0).val extension j (.inl hj)).trans
    exact stripe.image_outside mb (.inl (by change j < a.dst; have := space.separate; omega))
  have keep : fields.ContainsInput mt := fun j hj =>
    (below _ (by have := hj.trans_le inputRoom; omega)).trans (bootInput j hj)
  have post : PacketFrame L f a pre.length w (readings pub) (readings mt) :=
    bootFields.congr fun i hi => by
      change (mt ((pub 0).val+i)).val = (mb ((pub 0).val+i)).val
      exact congrArg Fin.val (below _ (by omega))
  let snap : BootSnapshot G u pin ext ibase hbase starbase header dst wideStartup pub mac bank :=
    ⟨bs++fs,z,mt,boot.seq wide,keep,post.broadcast,fit⟩
  refine ⟨snap,post,fun i => ExtendedFrame.installed_at ..,fun i => ?_,?_⟩
  · exact (below _ (by have := i.isLt; omega)).trans (by
      simp only [mb,bootMemory,Nat.le_add_right,Nat.add_sub_cancel_left,i.isLt,and_self,dite_true]
      apply congrArg pub; apply Fin.ext
      exact (Nat.mod_eq_of_lt (by have := i.isLt; omega : i.val+1 < 32)).symm)
  · change traceCost (bs++fs) ≤ 126+_
    exact (Transmission.cost_append bs fs).trans_le (Nat.add_le_add bc.le ct)

/-- Every actual jointly installed packet yields the post-startup snapshot for
the common-tag theorem and the pin frame for the unit and evaluation branches. -/
theorem wideBootSnapshot (G : Wiring R r t d link inner n Edge) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase header dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w)
    (a : AdviceLayout) (pre : List (Word w)) (extension : Fin 81 → Word w)
    (D : Packing.Directory.Layout) (start tail : ℕ) (geom : Stripe) (geomBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) :
    let L := G.pinLayout u ibase hbase starbase
    let f := G.transferFrame u header dst
    let fields := G.processorFields u pin ext ibase hbase starbase
    let stripe := bootStripe a f (pre.length+81)
    PacketFrame L f a pre.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val →
    a.count = (pre.length+81)*w → a.offset+width a.count f.processors ≤ f.literal →
    ExtendedFrame.Fits w (pub 0).val a.dst pre.length →
    JointImage D start tail stripe geom (serialized (pre ++ List.ofFn extension)) geomBits strings u.val fields →
    ∃ b : BootSnapshot G u pin ext ibase hbase starbase header dst wideStartup pub mac bank,
      Frame L (readings pub) (readings b.mem) ∧ traceCost b.events ≤ wideStartupBudget w a.count := by
  intro L f fields stripe scalar fit count room space joint
  obtain ⟨b,frame,_,_,time⟩ := wideBootSnapshot_fields G u pin ext ibase hbase starbase header dst
    pub mac bank a pre extension D start tail geom geomBits strings scalar fit count room space joint
  exact ⟨b,frame.pins,time⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalUnitTraceDispatch
section
/-! # The unit path with the all-batch finite-field startup

After any deterministic unsigned prefix delivering the actual physical words, the
zero-tag selector enters the unit check. The trace bijection uses the full fetched
program with this prefix, so it also applies to the wide field-valued startup.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

variable {w m g : ℕ} {Q Γ : Type} {K : Type*} [Field K]

private theorem deterministic_branch_trace {L : Layout} (fields : ProcessorFields L)
    (pub : Arg → Word w) (bank : Bank w) (actual alt : Code)
    (fallsThrough : actual.withoutAccept = true) (det : alt.deterministic = true)
    (unsigned : alt.unsigned = true)
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ K m 8) (fuel : ℕ)
    {ct ticks burst clock : ℕ} (budget : ct ≤ ticks) {ok : Prop} {post : NatState → Prop}
    (test : TestRun pub (TeamSiteEvents.macros lib fuel) actual bank (processorMemory fields w) ct ok post)
    (mirror : ∀ {es t mt}, Runs pub (TeamSiteEvents.macros lib fuel) actual bank (processorMemory fields w) es t mt →
      Runs pub (TeamSiteEvents.macros lib fuel) alt bank (processorMemory fields w) es t mt) :
    let M := processorMachine actual pub (TeamSiteEvents.macros lib fuel) bank fields
    Nonempty (NativePath M ticks burst clock ≃ PLift ok) ∧
      ∀ p : NativePath M ticks burst clock,
        FieldProcessor.pathProduct actual.program pub lib ret fuel ⟨0,bank⟩ p.val = 1 := by
  intro M
  have runs (p : NativePath M ticks burst clock) : ∃ t mt, Runs pub (TeamSiteEvents.macros lib fuel)
      actual bank (processorMemory fields w) p.val t mt := ((Code.execute_iff_runs fallsThrough).mp p.property.1).1
  have yes (p : NativePath M ticks burst clock) : ok := by
    obtain ⟨_,_,h⟩ := runs p
    exact (test.sound h).1
  refine ⟨⟨Equiv.ofBijective (fun p => (⟨yes p⟩ : PLift ok)) ⟨?_,?_⟩⟩,?_⟩
  · intro p q _
    obtain ⟨_,_,hp⟩ := runs p
    obtain ⟨_,_,hq⟩ := runs q
    exact Subtype.ext ((mirror hp).unique_of_deterministic det (mirror hq)).1
  · intro h
    obtain ⟨es,t,mt,run,ct',_⟩ := test.complete h.down
    have hAlt := mirror run
    have extra (e) (he : e ∈ es) : e.action.extra = 0 := by
      obtain ⟨probe,hp⟩ := ordinary_of_deterministic hAlt det e he
      rw [hp]; rfl
    refine ⟨⟨es,run.execute,ct'.trans budget,fun e he => (extra e he).le.trans (Nat.zero_le _),?_⟩,Subsingleton.elim ..⟩
    intro e he
    rw [(hAlt.unsigned_events unsigned e he).1]
    exact Nat.zero_le _
  · intro p
    obtain ⟨_,_,run⟩ := runs p
    have hAlt := mirror run
    exact pathProduct_ordinary_positive _ _ _ _ _ _ _ (TeamRAM.execute_spec run.execute).1
      (ordinary_of_deterministic hAlt det) (fun e he => (hAlt.unsigned_events unsigned e he).2)

variable {R r t d link inner n : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {u : Fin (R+1)} {pin : Fin d → Bool} {ext : Exterior R r link → Bool}
  {ibase hbase starbase header dst : ℕ} {pub : Arg → Word w} {bank : Bank w}

/-- The local trace index for a full wide-boot field machine, at its zero header bit.
The numerical field outputs of all private routines are arbitrary. -/
theorem BootSnapshot.unitTrace (advised : Fin d → Bool)
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ K m 8) (fuel : ℕ)
    (b : BootSnapshot G u pin ext ibase hbase starbase header dst wideStartup pub (TeamSiteEvents.macros lib fuel) bank)
    (eval : Code) (fallsThrough : (dispatchTable wideStartup eval).withoutAccept = true)
    (ticks burst clock : ℕ) :
    let f := G.transferFrame u header dst
    let L := G.pinLayout u ibase hbase starbase
    let fields := G.processorFields u pin ext ibase hbase starbase
    (∀ i : Fin d, b.mem (starbase+i.val) = TeamTapeInputEmit.word w (advised i).toNat) →
    readings b.mem (f.addr f.partner 0) = 0 → Frame L (readings pub) (readings b.mem) →
    L.stride < 2^w → L.count < 2^w → L.width ≤ L.count →
    (L.starbase+L.width ≤ f.dst ∨ f.dst+f.header ≤ L.starbase) → (L.team = 0 → IdentityFits L w) →
    traceCost b.events + (f.readTicks+(2+unitBudget f L)) ≤ ticks →
    let M := processorMachine (dispatchTable wideStartup eval) pub (TeamSiteEvents.macros lib fuel) bank fields
    Nonempty (NativePath M ticks burst clock ≃ PLift (LocalUnit u pin advised ext)) ∧
      ∀ p : NativePath M ticks burst clock,
        FieldProcessor.pathProduct (dispatchTable wideStartup eval).program pub lib ret fuel ⟨0,bank⟩ p.val = 1 := by
  intro f L fields ref zero frame stride count room apart pins budget
  let mac : TeamOpcode.Macros w 8 := TeamSiteEvents.macros lib fuel
  have hw : 0 < w := by
    by_contra! hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    have := b.fit.frame; have := b.fit.out; simp at *; omega
  have bits := (G.broadcast_input u pin ext ibase hbase starbase header dst b.mem b.input b.fit).1
  have localTest := broadcast_unit f L eval pub mac b.registers b.mem b.frame b.fit bits zero frame
    stride count room apart pins
  have tailTest := localTest.mono le_rfl (G.unitTest_iff u pin advised ext header dst ibase hbase starbase b.mem
    b.input ref hw room) (fun _ h => h)
  have test : TestRun pub mac (dispatchTable wideStartup eval) bank (processorMemory fields w)
      (traceCost b.events+(f.readTicks+(2+unitBudget f L))) (LocalUnit u pin advised ext)
      (fun _ => True) := by
    constructor
    · intro ok
      obtain ⟨es,z,mz,go,cost,_⟩ := tailTest.complete ok
      exact ⟨b.events++es,z,mz,b.run.seq go,(Transmission.cost_append ..).trans_le
        (Nat.add_le_add_left cost _),trivial⟩
    · intro es z mz run
      obtain ⟨s,m,_,_,_,boot,tail⟩ := Runs.seq_iff.mp run
      obtain ⟨_,rfl,rfl⟩ := boot.unique_of_deterministic (by decide) b.run
      exact ⟨(tailTest.sound tail).1,trivial⟩
  apply deterministic_branch_trace fields pub bank _ (dispatchTable wideStartup unit) fallsThrough
    (by decide) (by decide) lib ret fuel budget test
  intro es z mz run
  obtain ⟨s,m,fs,gs,joined,pre,tail⟩ := Runs.seq_iff.mp run
  obtain ⟨_,rfl,rfl⟩ := pre.unique_of_deterministic (by decide) b.run
  obtain ⟨bb,mm,hs,qs,rfl,bc,branch⟩ := Runs.seq_iff.mp tail
  obtain ⟨_,stable,copy⟩ := (readBroadcast_test f pub mac _ _ b.frame b.fit bits).sound bc
  have at0 : (mm f.dst).val = 0 := by
    change readings mm f.dst = _
    change readings mm = f.copied (readings b.mem) f.header at copy
    rw [copy,←Nat.add_zero f.dst,f.copied_at _ b.fit.branch,zero]
  obtain ⟨body,eq,inside⟩ := (select_iff f eval bb mm stable).mp branch
  exact Runs.seq_iff.mpr ⟨_,_,fs,hs++qs,joined,pre,Runs.seq_iff.mpr ⟨_,_,hs,qs,rfl,bc,
    (select_iff f unit bb mm stable).mpr ⟨body,eq,by simpa only [at0,ite_true] using inside⟩⟩⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalUnitTraceSplit
section
/-! # Partition of the field-weighted native tuples by their common physical tag -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {eval : Code}

/-- A successful ordinary or wide dispatch cannot halt early if its startup
and evaluation branch fall through. -/
theorem dispatchTable_withoutAccept {boot : Code} (hb : boot.withoutAccept = true)
    (he : eval.withoutAccept = true) : (dispatchTable boot eval).withoutAccept = true := by
  simp only [dispatchTable,Code.withoutAccept,hb,select,he,
    show unit.withoutAccept = true by decide,show readBroadcast.withoutAccept = true by decide,
    Bool.and_self]

/-- A common bit partitions the nonzero-weight original tuples, without changing the
underlying tuple or any of its private chronological events. -/
noncomputable def splitOnTag {X : Type*} (tag : Fin (R+1) → ℕ)
    (common : X → ∃ v : Bool, ∀ u, tag u = v.toNat) :
    X ≃ ({_x : X // ∀ u, tag u = 0} ⊕ {_x : X // ∀ u, tag u = 1}) := by
  classical
  refine (Equiv.sumCompl (fun _ : X => ∀ u, tag u = 0)).symm.trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun x => ?_))
  constructor
  · intro h
    obtain ⟨v,hv⟩ := common x
    cases v with
    | false => exact (h hv).elim
    | true => exact hv
  · intro h h'
    have a := h 0
    have b := h' 0
    omega

/-- The actual finite-field evaluator's nonzero trace tuples split into its unit
and evaluation fibers. A mixed zero/one reference input has no successful tuple. -/
noncomputable def wideTupleTagEquiv {K : Type*} [Field K]
    (ibase hbase starbase header dst : Fin (R+1) → ℕ) (pub : Fin (R+1) → Arg → Word w)
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (bank : Fin (R+1) → Bank w)
    (snap : ∀ u, BootSnapshot G u pin ext (ibase u) (hbase u) (starbase u) (header u) (dst u)
      wideStartup (pub u) (mac u) (bank u)) (he : eval.withoutAccept = true) :
    let f (u) := G.transferFrame u (header u) (dst u)
    let tag (u) := readings (snap u).mem ((f u).addr (f u).partner 0)
    let M (u) := processorMachine (dispatchTable wideStartup eval) (pub u) (mac u) (bank u)
      (G.processorFields u pin ext (ibase u) (hbase u) (starbase u))
    ∀ (bnd : ∀ u, Bounds r (M u).inputSize) (weight : NativeTuple M bnd → K),
      let Paths := {p : NativeTuple M bnd // weight p ≠ 0}
      Paths ≃ ({_p : Paths // ∀ u, tag u = 0} ⊕ {_p : Paths // ∀ u, tag u = 1}) := by
  intro f tag M bnd weight Paths
  apply splitOnTag tag
  intro x
  exact acceptedTuple_commonTag ibase hbase starbase header dst pub mac bank snap (by decide)
    (dispatchTable_withoutAccept (by decide) he) bnd x.val

/-- The actual wide-boot tuple on the zero tag reindexes onto the one unit summand.
The startup snapshots may come from any field-machine prefix and batch size. -/
theorem wide_unitTuple {K ι : Type*} [Field K] {Q Γ : Type} {m g : ℕ}
    (ibase hbase starbase header dst : Fin (R+1) → ℕ) (pub : Fin (R+1) → Arg → Word w)
    (bank : Fin (R+1) → Bank w) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
    (ret : FieldProcessor.Returns Q Γ K m 8) (fuel : ℕ)
    (snap : ∀ u, BootSnapshot G u pin ext (ibase u) (hbase u) (starbase u) (header u) (dst u)
      wideStartup (pub u) (TeamSiteEvents.macros lib fuel) (bank u)) (he : eval.withoutAccept = true)
    (ref : Fin (R+1) → Fin d → Bool) :
    let f (u) := G.transferFrame u (header u) (dst u)
    let L (u) := G.pinLayout u (ibase u) (hbase u) (starbase u)
    let M (u) := processorMachine (dispatchTable wideStartup eval) (pub u) (TeamSiteEvents.macros lib fuel) (bank u)
      (G.processorFields u pin ext (ibase u) (hbase u) (starbase u))
    ∀ bnd : ∀ u, Bounds r (M u).inputSize,
      (∀ u, (∀ i : Fin d, (snap u).mem (starbase u+i.val) = TeamTapeInputEmit.word w (ref u i).toNat) ∧
        readings (snap u).mem ((f u).addr (f u).partner 0) = 0 ∧
        Frame (L u) (readings (pub u)) (readings (snap u).mem) ∧
        (L u).stride < 2^w ∧ (L u).count < 2^w ∧ (L u).width ≤ (L u).count ∧
        ((L u).starbase+(L u).width ≤ (f u).dst ∨ (f u).dst+(f u).header ≤ (L u).starbase) ∧
        ((L u).team = 0 → IdentityFits (L u) w) ∧
        traceCost (snap u).events + ((f u).readTicks+(2+unitBudget (f u) (L u))) ≤ (bnd u).ticks) →
      let weight (u) (p : NativePath (M u) (bnd u).ticks (bnd u).burst (bnd u).privateClock) :=
        FieldProcessor.pathProduct (dispatchTable wideStartup eval).program (pub u) lib ret fuel ⟨0,bank u⟩ p.val
      ∃ E : {p : NativeTuple M bnd // tuplePathWeight (M := M) (b := bnd) weight p ≠ 0} ≃
        {tag : Option ι // tag = none ∧ ext = (fun _ => false) ∧ pin = ref 0},
        ∀ p, (E p).val = none ∧ tuplePathWeight (M := M) (b := bnd) weight p.val = 1 := by
  intro f L M bnd h weight
  apply unitTuple_decode M bnd weight pin ref ext
  intro u
  obtain ⟨href,hzero,hframe,hs,hc,hr,ha,hi,ht⟩ := h u
  exact (snap u).unitTrace (ref u) lib ret fuel eval (dispatchTable_withoutAccept (by decide) he)
    (bnd u).ticks (bnd u).burst (bnd u).privateClock href hzero hframe hs hc hr ha hi ht

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalUnitTraceSelected
section
/-! # Reindexing positive-tag wide-boot native traces onto their evaluation-body returns

Every bounded body return extends to the unique accepted full trace on the true
initialized RAM, with the original chronological choices and final registers.
Only the actual startup, broadcast and two dispatch ticks are deducted.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Pins RoutingISA.Evaluator


variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
  {boot eval : Code} {bank mem pre post after hs b mb}

def enterBody (f : BroadcastFrame) (startup : Runs pub mac boot bank mem pre post after)
    (header : Runs pub mac readBroadcast post after hs b mb) (stable : f.Stable (readings b))
    (positive : (mb f.dst).val ≠ 0) (x : Returns eval pub mac (Function.update b 10 (mb f.dst)) mb) :
    Returns (dispatchTable boot eval) pub mac bank mem := by
  have branch : Runs pub mac (select eval) b mb (dispatchEvents f mb x.val.1) x.val.2.1 x.val.2.2 :=
    (select_iff f eval b mb stable).mpr ⟨_,rfl,by simpa only [positive,ite_false] using x.property⟩
  exact ⟨(pre++(hs++dispatchEvents f mb x.val.1),x.val.2),startup.seq (header.seq branch)⟩

noncomputable def bodyReturnsEquiv (f : BroadcastFrame) (startup : Runs pub mac boot bank mem pre post after)
    (det : boot.deterministic = true) (header : Runs pub mac readBroadcast post after hs b mb)
    (stable : f.Stable (readings b)) (positive : (mb f.dst).val ≠ 0) :
    Returns eval pub mac (Function.update b 10 (mb f.dst)) mb ≃ Returns (dispatchTable boot eval) pub mac bank mem := by
  apply Equiv.ofBijective (enterBody f startup header stable positive)
  constructor
  · intro x y h
    have e := congrArg Subtype.val h
    change (pre++(hs++dispatchEvents f mb x.val.1),x.val.2) =
      (pre++(hs++dispatchEvents f mb y.val.1),y.val.2) at e
    obtain ⟨events,state⟩ := Prod.mk.inj e
    exact Subtype.ext (Prod.ext (by simpa [dispatchEvents] using events) state)
  · rintro ⟨⟨es,z,mz⟩,r⟩
    obtain ⟨_,_,_,_,rfl,first,next⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := startup.unique_of_deterministic det first
    obtain ⟨_,_,_,_,rfl,bc,sel⟩ := Runs.seq_iff.mp next
    obtain ⟨rfl,rfl,rfl⟩ := header.unique_of_deterministic (by decide) bc
    obtain ⟨body,rfl,go⟩ := (select_iff f eval b mb stable).mp sel
    exact ⟨⟨(body,z,mz),by simpa only [positive,ite_false] using go⟩,rfl⟩

theorem prefixBounds (f : BroadcastFrame) (startup : Runs pub mac boot bank mem pre post after)
    (det : boot.deterministic = true) (unsigned : boot.unsigned = true)
    (header : Runs pub mac readBroadcast post after hs b mb) :
    Within (pre.length+hs.length+2) 0 0 (dispatchPrefix f mb pre hs) ∧
    traceCost (dispatchPrefix f mb pre hs) = pre.length+hs.length+2 := by
  have cost : traceCost (dispatchPrefix f mb pre hs) = pre.length+hs.length+2 := by
    simp only [dispatchPrefix,traceCost,RAMBuckets.cost_append]
    change traceCost pre + (traceCost hs + 2) = _
    rw [startup.deterministic_cost det,header.deterministic_cost (by decide)]
    omega
  have ordinary {c : Code} {s m es t mt} (r : Runs pub mac c s m es t mt)
      (d : c.deterministic = true) (u : c.unsigned = true) (e) (he : e ∈ es) :
      e.action.extra = 0 ∧ e.choices = [] := by
    obtain ⟨p,hp⟩ := ordinary_of_deterministic r d e he
    exact ⟨by rw [hp]; rfl,(r.unsigned_events u e he).1⟩
  have unitEvents (e : TeamRAM.Event w) (he : e ∈ dispatchPrefix f mb pre hs) :
      e.action.extra = 0 ∧ e.choices = [] := by
    simp only [dispatchPrefix,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with h | h | rfl | rfl
    · exact ordinary startup det unsigned _ h
    · exact ordinary header (by decide) (by decide) _ h
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  exact ⟨⟨cost.le,fun e he => (unitEvents e he).1.le,fun e he => by rw [(unitEvents e he).2]; rfl⟩,cost⟩

/-- Bijection from charged body returns at the actual post-broadcast memory onto full
native traces. The event equation identifies the appended trace, including every
old word and every branch choice in the private library. -/
theorem charged_positiveBodyEquiv {L : Layout} (fields : ProcessorFields L) (f : BroadcastFrame)
    (startup : Runs pub mac wideStartup bank (processorMemory fields w) pre post after)
    (header : Runs pub mac readBroadcast post after hs b mb) (stable : f.Stable (readings b))
    (positive : (mb f.dst).val ≠ 0) (he : eval.withoutAccept = true)
    (ticks burst clock : ℕ) (fits : pre.length+hs.length+2 ≤ ticks) :
    let M := processorMachine (dispatchTable wideStartup eval) pub mac bank fields
    ∃ E : {x : Returns eval pub mac (Function.update b 10 (mb f.dst)) mb //
        Within (ticks-(pre.length+hs.length+2)) burst clock x.val.1} ≃ NativePath M ticks burst clock,
      ∀ x, (E x).val = dispatchPrefix f mb pre hs ++ x.val.val.1 := by
  intro M
  let lift := bodyReturnsEquiv (eval := eval) f startup (by decide) header stable positive
  have hc := dispatchTable_withoutAccept (boot := wideStartup) (by decide) he
  let conv := lift.trans (returnAcceptEquiv (dispatchTable wideStartup eval) pub mac bank (processorMemory fields w) hc)
  have events (x : Returns eval pub mac (Function.update b 10 (mb f.dst)) mb) :
      (conv x).val.2 = dispatchPrefix f mb pre hs ++ x.val.1 := by
    change pre++(hs++dispatchEvents f mb x.val.1) = _
    simp [dispatchPrefix,dispatchEvents]
  have budgets (x : Returns eval pub mac (Function.update b 10 (mb f.dst)) mb) :
      Within (ticks-(pre.length+hs.length+2)) burst clock x.val.1 ↔
        Within ticks burst clock (conv x).val.2 := by
    rw [events]
    have hp := prefixBounds f startup (by decide) (by decide) header
    exact (within_prefix hp.1 hp.2 fits).symm
  let E := (conv.subtypeEquiv budgets).trans
    (boundedAcceptEquiv (dispatchTable wideStartup eval) pub mac bank fields ticks burst clock)
  exact ⟨E,fun x => events x.val⟩

variable {R r t d link inner n : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool}
  {u : Fin (R+1)} {ibase hbase starbase header dst : ℕ}

/-- The full positive-tag tuple really starts its evaluator body in the unique
post-broadcast bank and memory. The reindex uses the remaining exact tick budget,
preserves every event of the body, and prepends only the true deterministic prefix. -/
theorem BootSnapshot.positiveBody (snap : BootSnapshot G u pin ext ibase hbase starbase header dst
      wideStartup pub mac bank) (he : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let f := G.transferFrame u header dst
    let fields := G.processorFields u pin ext ibase hbase starbase
    let M := processorMachine (dispatchTable wideStartup eval) pub mac bank fields
    f.Agrees (readings snap.mem) → readings snap.mem (f.addr f.partner 0) = 1 →
    traceCost snap.events + f.readTicks + 2 ≤ ticks →
    ∃ (hs : List (TeamRAM.Event w)) (b : Bank w) (mb : Memory w),
      Runs pub mac readBroadcast snap.registers snap.mem hs b mb ∧
      readings mb = f.copied (readings snap.mem) f.header ∧ f.Stable (readings b) ∧
      ∃ E : {x : Returns eval pub mac (Function.update b 10 (mb f.dst)) mb //
          Within (ticks-(snap.events.length+hs.length+2)) burst clock x.val.1} ≃ NativePath M ticks burst clock,
        ∀ x, (E x).val = dispatchPrefix f mb snap.events hs ++ x.val.val.1 := by
  intro f fields M agree positive ticksFit
  have bits := (G.broadcast_input u pin ext ibase hbase starbase header dst snap.mem snap.input snap.fit).1
  obtain ⟨hs,b,mb,go,cost,stable,copied⟩ :=
    (readBroadcast_test f pub mac _ _ snap.frame snap.fit bits).complete agree
  change readings mb = f.copied (readings snap.mem) f.header at copied
  have branch : (mb f.dst).val ≠ 0 := by
    change readings mb f.dst ≠ 0
    rw [copied,←Nat.add_zero f.dst,f.copied_at _ snap.fit.branch,positive]
    decide
  have hfit : snap.events.length+hs.length+2 ≤ ticks := by
    rw [snap.run.deterministic_cost (by decide)] at ticksFit
    rw [go.deterministic_cost (by decide)] at cost
    omega
  exact ⟨hs,b,mb,go,copied,stable,charged_positiveBodyEquiv fields f snap.run go stable branch he _ _ _ hfit⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativePacketColumn
section
/-! # The assembled, clocked processor tables give the complete unit column

A local unit contribution is selected by the true bit at the reference address of
the original processor input. The complete machine in each term uses the very same
table, public parameters, register state and private routines as its physical literal.
The product and sum share a single exterior assignment for every pair of endpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open TeamScales Filter Diagonal.Layout
open scoped BigOperators Classical

/-- Public scratch intervals and the number of saved broadcast bits. -/
structure UnitAddresses where
  /-- Common prefix length. -/
  header : ℕ
  /-- Destination of the common broadcast. -/
  dst : ℕ
  /-- Substituted-column base. -/
  ibase : ℕ
  /-- Live-column base. -/
  hbase : ℕ
  /-- Reference-column base in the gathered advice. -/
  starbase : ℕ
  /-- Processor-literal gather parameters. -/
  advice : AdviceLayout

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- The advertised operands and disjoint, word-sized physical ranges at a single
team. These conditions do not depend on the exterior assignment or the chosen live pin. -/
structure UnitAddresses.Fitted (a : UnitAddresses) (G : Wiring R r t d link inner n Edge) (u : Fin (R+1))
    (p : ReferencePacket w d) (pub : Arg → Word w) (offset : ℕ) : Prop where
  /-- Broadcast, pin and packet fields in the pinned public arguments. -/
  operands : PacketFrame (G.pinLayout u a.ibase a.hbase a.starbase) (G.transferFrame u a.header a.dst)
    a.advice p.entry.length w (fun _ => 0) (operand pub)
  /-- Physical inputs precede the broadcast frame. -/
  physical : (G.transferFrame u a.header a.dst).Fits w (pub 0).val
  /-- The designated literal position and advice output fit the physical allocation. -/
  gather : a.advice.Fits (G.transferFrame u a.header a.dst) w (pub 0).val
  /-- The 81-word suffix can be decoded into the extended frame. -/
  extended : ExtendedFrame.Fits w (pub 0).val a.advice.dst p.entry.length
  /-- The gather reads the actual prescribed advice position in each literal. -/
  literalOffset : a.advice.offset = offset
  /-- The full encoded packet fits the literal advice-bit gather. -/
  packet : p.bits.length ≤ a.advice.count
  /-- H* begins immediately after the packed words. -/
  reference : a.starbase = a.advice.dst+p.offset
  /-- Broadcast scratch and the reference slice are disjoint. -/
  apart : a.starbase+d ≤ a.dst ∨ a.dst+a.header ≤ a.starbase

/-- The live secondary positions, literal divisions and reference reads all fit
at the real word width. The ordinary packet and gather allocation implies these bounds. -/
theorem UnitAddresses.Fitted.pinRoom {a : UnitAddresses} {G : Wiring R r t d link inner n Edge}
    {u : Fin (R+1)} {p : ReferencePacket w d} {pub : Arg → Word w} {off : ℕ}
    (h : a.Fitted G u p pub off) :
    let L := G.pinLayout u a.ibase a.hbase a.starbase
    L.stride < 2^w ∧ L.count < 2^w ∧ L.width ≤ L.count ∧ IdentityFits L w := by
  intro L
  let f := G.transferFrame u a.header a.dst
  have physical : f.Fits w (pub 0).val := h.physical
  have stride : L.stride = f.stride := by
    simp [L,f,Wiring.pinLayout,Wiring.transferFrame,Layout.stride,Layout.offset,BroadcastFrame.stride]
    omega
  have procs : 0 < L.processors := physical.procs
  have total : L.processors*L.stride ≤ (pub 0).val := stride ▸ physical.input
  have hs := ((Nat.le_mul_of_pos_left L.stride procs).trans total).trans_lt (pub 0).isLt
  have lit : 0 < L.literal := (Nat.zero_le _).trans_lt h.gather.literal
  have hc : L.count ≤ L.processors*L.stride :=
    Nat.mul_le_mul_left _ (show L.literal ≤ L.stride by simp [Layout.stride])
  have hd : L.width ≤ L.count := (p.dimensions_le h.packet).2.trans
    (h.gather.count.trans (Nat.le_mul_of_pos_right _ lit))
  have hp := h.packet
  rw [ReferencePacket.bits_length] at hp
  have endStar : a.starbase+d ≤ 2^w := by
    have out := h.gather.dest
    rw [h.reference,Nat.add_assoc]
    exact (Nat.add_le_add_left hp a.advice.dst).trans out
  exact ⟨hs,(hc.trans total).trans_lt (pub 0).isLt,hd,lit,fun i hi =>
    ((livePinAddress_lt L (hi.trans_le hd)).trans_le total).trans (pub 0).isLt,
    fun i hi => (Nat.add_lt_add_left hi a.starbase).trans_le endStar⟩

/-- A successful logical unit assignment gives the zero tag at the reference address
in the original, unbooted physical processor memory. -/
theorem UnitAddresses.tag_zero_of_local {a : UnitAddresses} (G : Wiring R r t d link inner n Edge)
    (u : Fin (R+1)) (pin advised : Fin d → Bool) (ext : Exterior R r link → Bool)
    {base : ℕ} (fit : (G.transferFrame u a.header a.dst).Fits w base) (ok : LocalUnit u pin advised ext) :
    let f := G.transferFrame u a.header a.dst
    let F := G.processorFields u pin ext a.ibase a.hbase a.starbase
    readings (processorMemory F w) (f.addr f.partner 0) = 0 := by
  intro f F
  have hw : 0 < w := by by_contra! hz; obtain rfl := Nat.eq_zero_of_le_zero hz; have := fit.frame; have := fit.out; simp at *; omega
  have partner := f.partner_spec fit.three
  let v : Fin (R+1) := ⟨f.partner,partner.2⟩
  have ne : u ≠ v := fun he => partner.1 (congrArg Fin.val he.symm)
  let pos : Fin (r*link) := ⟨0,Nat.mul_pos fit.procs fit.width⟩
  have read := G.read_exterior_val hw u v ne pin ext a.ibase a.hbase a.starbase
    (processorMemory F w) (F.containsInput_initial w) pos
  exact read.trans (by rw [ok.1 v ne _ _]; rfl)

variable {m g a : ℕ} {Q Γ : Type} [Fintype Q]

/-- The unit-tag part of one local native value. The tag is read from the genuine
exterior input of the machine before startup. -/
noncomputable def wiredUnitValueWith (physical : UniversalMachine.Program) (eval : Code) (mac : TeamOpcode.Macros w 8)
    (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (link n e : ℕ) (fit : fitsWith physical 64 32 r w a R link n e)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1)) (args : UnitAddresses) : ℤ :=
  let G := wiringWith physical (withStartup eval).program (S.withPacket pack) d link n e fit
  let f := G.transferFrame u args.header args.dst
  let F := G.processorFields u pin ext args.ibase args.hbase args.starbase
  if readings (processorMemory F w) (f.addr f.partner 0) = 0 then
    nativeValue (processorMachine (withStartup eval) (S.publicWords u) mac
      (S.registers u) F) S.limit.val S.burst.val (n^25)
  else 0

/-- Unit-tag value specialized to the ordinary signed processor. -/
noncomputable def wiredUnitValue (eval : Code) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
    (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (link n e : ℕ) (fit : Fits (withStartup eval).program lib r w a R link n e)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1)) (args : UnitAddresses) (fuel : ℕ) : ℤ :=
  wiredUnitValueWith (TeamSite.Processor.machine (withStartup eval).program lib) eval (TeamSiteEvents.macros lib fuel)
    S pack link n e fit pin ext u args

/-- For every sufficiently large processor length, summing the full initialized native
tables on the unit branch over the one shared exterior assignment gives the basis column
at the advised H* of team zero. Both program and macro library are the ones encoded in
the processor literals; the clock and burst parameters are read from those same literals. -/
theorem eventually_wired_unit_columnWith {ξ η : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hη : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (physical : UniversalMachine.Program) (R r w a d e : ℕ) (eval : Code) (mac : TeamOpcode.Macros w 8)
      (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
      (fit : fitsWith physical 64 32 r w a R (TeamScales.link ξ (R+1) n) n e)
      (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool), eval.withoutAccept = true →
      R+1 ≤ width n η → ticks ξ r n ≤ S.limit.val →
      (let G := wiringWith physical (withStartup eval).program (S.withPacket pack) d (TeamScales.link ξ (R+1) n) n e fit
       ∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
      (∑ ext : Exterior R r (TeamScales.link ξ (R+1) n) → Bool, ∏ u : Fin (R+1),
        wiredUnitValueWith physical eval mac S pack _ n e fit pin ext u (args u)) =
        if pin = (pack 0).reference then 1 else 0 := by
  filter_upwards [eventually_packetUnitBudget_le_ticks hξ hξ' hη] with n budget
  intro physical R r w a d e eval mac S pack fit args pin hc hteams hlimit ready
  let P := (withStartup eval).program
  let l := TeamScales.link ξ (R+1) n
  let G := wiringWith physical P (S.withPacket pack) d l n e fit
  have localValue (ext : Exterior R r l → Bool) (u : Fin (R+1)) :
      wiredUnitValueWith physical eval mac S pack l n e fit pin ext u (args u) =
        if LocalUnit u pin (pack 0).reference ext then 1 else 0 := by
    let a := args u
    let p := pack u
    let f := G.transferFrame u a.header a.dst
    let L := G.pinLayout u a.ibase a.hbase a.starbase
    let F := G.processorFields u pin ext a.ibase a.hbase a.starbase
    have h : a.Fitted G u p (S.publicWords u) (adviceOffsetWith physical r 32 64 w n) := ready u
    have same : LocalUnit u pin p.reference ext ↔ LocalUnit u pin (pack 0).reference ext := by
      by_cases hu : u = 0
      · subst u; rfl
      · simp [LocalUnit,hu]
    by_cases zero : readings (processorMemory F w) (f.addr f.partner 0) = 0
    · unfold wiredUnitValueWith
      rw [ite_eq_left zero,←propext same]
      have team : (f.teams:ℝ) ≤ (n:ℝ)^η :=
        (Nat.cast_le.mpr hteams).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      have time := budget w d ((S.publicWords u) 0).val p a.advice f L h.physical rfl team h.packet h.gather.count rfl
      obtain ⟨hs,hn,hd,ids⟩ := h.pinRoom
      exact jointPacket_unit_valueWith physical P S pack l n e fit u pin ext a.header a.dst a.ibase a.hbase a.starbase
        (S.publicWords u) mac (S.registers u) a.advice eval hc
        S.limit.val S.burst.val (n^25) h.operands h.physical h.gather h.extended h.literalOffset
        h.packet h.reference zero hs hn hd h.apart (fun _ => ids) (time.trans hlimit)
    · have fail : ¬ LocalUnit u pin (pack 0).reference ext := fun ok =>
        zero (UnitAddresses.tag_zero_of_local G u pin _ ext h.physical (same.mpr ok))
      unfold wiredUnitValueWith
      rw [ite_eq_right zero,ite_eq_right fail]
  refine Eq.trans ?_ (unit_column (R := R) (r := r) (link := l) pin (pack 0).reference)
  apply Finset.sum_congr rfl
  intro ext _
  exact Finset.prod_congr rfl (fun u _ => localValue ext u)

/-- Complete unit column for the ordinary signed processor literal. -/
theorem eventually_wired_unit_column {ξ η : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hη : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d e : ℕ) (eval : Code) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
      (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
      (fit : Fits (withStartup eval).program lib r w a R (TeamScales.link ξ (R+1) n) n e)
      (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool) (fuel : ℕ), eval.withoutAccept = true →
      R+1 ≤ width n η → ticks ξ r n ≤ S.limit.val →
      (let G := wiring (withStartup eval).program lib (S.withPacket pack) d (TeamScales.link ξ (R+1) n) n e fit
       ∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffset (withStartup eval).program lib r w n)) →
      (∑ ext : Exterior R r (TeamScales.link ξ (R+1) n) → Bool, ∏ u : Fin (R+1),
        wiredUnitValue eval lib S pack _ n e fit pin ext u (args u) fuel) =
        if pin = (pack 0).reference then 1 else 0 := by
  filter_upwards [eventually_wired_unit_columnWith hξ hξ' hη] with n uniform
  intro R r w a d e eval lib S pack fit args pin fuel
  exact uniform (TeamSite.Processor.machine (withStartup eval).program lib) R r w a d e eval
    (TeamSiteEvents.macros lib fuel) S pack fit args pin

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeModes
section
/-! # Agreement of the physical branch tag in the global signed contraction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator ProcessorSlots
open scoped BigOperators Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool)

/-- Original input image at the team, before the common prefix is copied. -/
noncomputable abbrev modeMemory (u : Fin (R+1)) : Memory w :=
  processorMemory (G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase) w

/-- Tag read from the team's designated reference partner. -/
noncomputable def modeTag (u : Fin (R+1)) : ℕ :=
  let f := G.transferFrame u (args u).header (args u).dst
  readings (modeMemory (w := w) G args pin ext u) (f.addr f.partner 0)

/-- If two teams have both accepted the common-prefix guard, their native
branch instructions necessarily read the same tag on the shared link. -/
theorem modeTag_eq {u v : Fin (R+1)} {bu bv : ℕ}
    (fu : (G.transferFrame u (args u).header (args u).dst).Fits w bu)
    (fv : (G.transferFrame v (args v).header (args v).dst).Fits w bv)
    (hu : (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w := w) G args pin ext u)))
    (hv : (G.transferFrame v (args v).header (args v).dst).Agrees (readings (modeMemory (w := w) G args pin ext v))) :
    modeTag (w := w) G args pin ext u = modeTag (w := w) G args pin ext v := by
  by_cases same : u = v
  · exact congrArg (modeTag (w := w) G args pin ext) same
  let zero : Fin (r*link) := ⟨0,Nat.mul_pos fu.procs fu.width⟩
  let A := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
  let B := G.processorFields v pin ext (args v).ibase (args v).hbase (args v).starbase
  have cross := G.read_exterior_swap u v same pin ext _ _ _ _ _ _
    (processorMemory A w) (processorMemory B w) (A.containsInput_initial w) (B.containsInput_initial w) zero
  exact (hu v v.isLt (fun eq => same (Fin.ext eq.symm)) 0 fu.branch).symm.trans
    ((congrArg Fin.val cross).trans (hv u u.isLt (fun eq => same (Fin.ext eq)) 0 fv.branch))

/-- Every incident block checked by a successful unit computation is zero
at every prefix position, so the broadcast guard has accepted. -/
theorem mode_agrees_of_unit {u : Fin (R+1)} {base : ℕ} (advised : Fin d → Bool)
    (fit : (G.transferFrame u (args u).header (args u).dst).Fits w base)
    (unit : LocalUnit u pin advised ext) :
    (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w := w) G args pin ext u)) := by
  let f := G.transferFrame u (args u).header (args u).dst
  let F := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
  have hw : 0 < w := by
    by_contra! hz
    obtain rfl := Nat.eq_zero_of_le_zero hz
    have := fit.frame
    have := fit.out
    simp at *; omega
  have zero (v j : ℕ) (hv : v < f.teams) (hne : v ≠ f.team) (hj : j < f.header) :
      readings (modeMemory (w := w) G args pin ext u) (f.addr v j) = 0 := by
    let v' : Fin (R+1) := ⟨v,hv⟩
    have ne : u ≠ v' := fun eq => hne (congrArg Fin.val eq.symm)
    let i : Fin (r*link) := ⟨j,by simpa only [BroadcastFrame.capacity,Wiring.transferFrame,Nat.mul_comm] using hj.trans_le fit.cap⟩
    have eq := G.read_exterior_val hw u v' ne pin ext _ _ _ (processorMemory F w) (F.containsInput_initial w) i
    exact eq.trans (by rw [unit.1 v' ne i.divNat i.modNat]; rfl)
  intro v hv ne j hj
  exact (zero v j hv ne hj).trans (zero f.partner j (f.partner_spec fit.three).2 (f.partner_spec fit.three).1 hj).symm

private theorem product_modes (tag : Fin (R+1) → ℕ) (v : Fin (R+1) → ℤ)
    (agree : ∀ i j, v i ≠ 0 → v j ≠ 0 → tag i = tag j) :
    (∏ i, v i) = (∏ i, if tag i = 0 then v i else 0) + (∏ i, if tag i = 0 then 0 else v i) := by
  by_cases zero : ∃ i, v i = 0
  · obtain ⟨i,hi⟩ := zero
    have a : (if tag i = 0 then v i else 0) = 0 := by simp [hi]
    have b : (if tag i = 0 then 0 else v i) = 0 := by simp [hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi,Finset.prod_eq_zero (Finset.mem_univ i) a,
      Finset.prod_eq_zero (Finset.mem_univ i) b,zero_add]
  · have live : ∀ i, v i ≠ 0 := not_exists.mp zero
    have same (i : Fin (R+1)) : tag i = tag 0 := agree i 0 (live i) (live 0)
    by_cases unit : tag 0 = 0
    · simp [same,unit]
    · simp [same,unit]

/-- Split the complete exterior contraction into its all-unit and all-evaluation
products. A mixed tuple has a zero team contribution by the actual link reads,
even when the proposed exterior assignment disagrees between different blocks. -/
theorem sum_mode_products (args : Fin (R+1) → UnitAddresses)
    (base : Fin (R+1) → ℕ) (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (value : (Exterior R r link → Bool) → Fin (R+1) → ℤ)
    (guarded : ∀ ext u, value ext u ≠ 0 →
      (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w := w) G args pin ext u))) :
    (∑ ext, ∏ u, value ext u) =
      (∑ ext, ∏ u, if modeTag (w := w) G args pin ext u = 0 then value ext u else 0) +
      (∑ ext, ∏ u, if modeTag (w := w) G args pin ext u = 0 then 0 else value ext u) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ext _
  exact product_modes _ _ fun u v hu hv =>
    modeTag_eq G args pin ext (fit u) (fit v) (guarded ext u hu) (guarded ext v hv)

end TeamContraction

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0321x1
section


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorBudget
section
/-! # Valid sparse exterior bursts obey the original native square-root and tape budgets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open Filter TeamScales CellMacro CellMacro.Generator CellSparse


/-- Word count and true transition cutoff for each physical compressed external burst. -/
def PrivateCallsAt (A T B j H R k n r : ℕ) : Prop :=
  ∀ M E w p U : ℕ, M ≤ width n (1/5) → E ≤ width n (1/4) → 0<w → w≤n →
    ∀ (D : Directory) (f : Field), f.width+f.tail.length ≤ E → Ordered f.width 0 f.spans →
    (∀ z ∈ f.spans, 0<z.bits.length) →
    D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
    D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
    Packet.storedMass D ≤ A*(M+1)^2 → Packet.RawFields D p U → U.size+1 ≤ B*(logWidth r n+1)^j →
    (∀ row ∈ D.records, (Packet.record row).length ≤ H) → (∀ fs ∈ D.boxes, ∀ z ∈ fs, z.TableBound T) →
    (∀ bs ∈ D.reportedCounts, bs.length ≤ R*(logWidth r n+1)^k) →
    (CompactFrame.pack w (Packet.input D p f.bytes)).length ≤ width n (1/2) ∧ clock w D p f ≤ n^25

private theorem spans_size (ss : List Span) (width pos : ℕ) (ordered : Ordered width pos ss) :
    pos+(ss.map (fun s => s.bits.length)).sum ≤ width := by
  induction ss generalizing pos with
  | nil => simpa [Ordered] using ordered
  | cons s ss ih =>
    have h := ih s.stop ordered.2
    have start := ordered.1
    simp only [List.map_cons,List.sum_cons,Span.stop] at h ⊢
    omega

private theorem span_count (ss : List Span) (positive : ∀ s ∈ ss, 0<s.bits.length) :
    ss.length ≤ (ss.map fun s => s.bits.length).sum := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    have a := positive s List.mem_cons_self
    have b := ih (fun x hx => positive _ (List.mem_cons_of_mem _ hx))
    simp; omega

/-- Per-cell compact payload, using the binary width of actual gaps and avoiding
an extra factor of the external RAM word width on the square-root probe bound. -/
theorem Field.bytes_le (e : Field) {E L : ℕ} (bound : e.width+e.tail.length ≤ E) (digits : e.width.size ≤ L)
    (ordered : Ordered e.width 0 e.spans) (positive : ∀ s ∈ e.spans, 0<s.bits.length) :
    e.bytes.length ≤ 8*(E+1)*(L+1) := by
  have length := encode_length e.tail e.spans ordered (Nat.lt_size_self e.width)
  have total := spans_size e.spans e.width 0 ordered
  have count := (span_count e.spans positive).trans (by simpa only [Nat.zero_add] using total)
  have product := Nat.mul_le_mul (show 2*e.width.size+4 ≤ 4*(L+1) by omega)
    (show e.spans.length+1 ≤ E+1 by omega)
  have paid : E ≤ (E+1)*(L+1) := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))
  change (encode e.width e.tail 0 e.spans).length ≤ _
  rw [show 4*(L+1)*(E+1)=4*((E+1)*(L+1)) by ring] at product
  rw [Nat.mul_assoc]
  omega

/-- With the genuine typed-directory compiler and RLE restorer installed,
the same uniform `n^(1/2)` word and `n^25` transition bounds follow from the
local expanded dimensions. This covers arbitrary gap positions and report bits. -/
theorem eventually_private_cell (A T B j H R k : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w p U : ℕ, 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      M ≤ width n (1/5) → E ≤ width n (1/4) → 0<w → w≤n →
      ∀ (D : Directory) (f : Field), f.width+f.tail.length ≤ E → Ordered f.width 0 f.spans →
      (∀ s ∈ f.spans, 0<s.bits.length) →
      D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
      Packet.storedMass D ≤ A*(M+1)^2 → Packet.RawFields D p U → U.size+1 ≤ B*(logWidth r n+1)^j →
      (∀ row ∈ D.records, (Packet.record row).length ≤ H) → (∀ fs ∈ D.boxes, ∀ z ∈ fs, z.TableBound T) →
      (∀ bs ∈ D.reportedCounts, bs.length ≤ R*(logWidth r n+1)^k) →
      (CompactFrame.pack w (Packet.input D p f.bytes)).length ≤ width n (1/2) ∧ clock w D p f ≤ n^25 := by
  obtain ⟨K,g,_,_,compile⟩ := CellPrivate.translateClock_physical A T B j 10 1 H R k
  let e := max 1 (max j g)
  let W := B+2
  let P := (8*A+4)*(4*W+4)+9
  let C := K+42*P+140
  obtain ⟨ω,hω,physical⟩ := eventually_compiled_load_log A C e
  refine ⟨ω,hω,?_⟩
  filter_upwards [physical,eventually_ge_atTop 1] with n budget hn
  intro r M E w p U hr batch hM hE hw hwn D f he order positive static compact rec report mass raw rawDigits fmt tabs widths
  let X := M+E+1
  let Y := (M+1)^2+E+1
  let L := logWidth r n+1
  have x1 : 1≤X := by dsimp [X]; omega
  have l1 : 1≤L := by dsimp [L]; omega
  have y1 : 1≤Y := by dsimp [Y]; omega
  have pow1 : 1 ≤ L^e := Nat.one_le_pow _ _ l1
  have powL : L ≤ L^e := by simpa using Nat.pow_le_pow_right l1 (le_max_left 1 (max j g))
  have hJ := Nat.pow_le_pow_right l1 ((le_max_left j g).trans (le_max_right 1 _))
  have hG : L^g ≤ L^e := Nat.pow_le_pow_right l1 ((le_max_right j g).trans (le_max_right 1 _))
  have mn := hM.trans (RoutingISA.TypedBatch.small_width hn _ (by norm_num))
  have en := hE.trans (RoutingISA.TypedBatch.small_width hn _ (by norm_num))
  have cubic := RoutingISA.TypedBatch.compact_digits hr mn en
  have work := compile D p M E U (4*X^3) L l1 static mass raw rawDigits compact (by simpa only [pow_one,X,L] using cubic) fmt tabs widths
  have tr := work.trans (Nat.mul_le_mul (Nat.mul_le_mul_left K (Nat.pow_le_pow_right x1 (show 63≤96 by decide))) hG)
  have scalar (v : ℕ) (hv : v ∈ Packet.words D p) : v.size ≤ W*L^e := by
    have lim := Packet.words_bounded _ _ raw v hv
    rcases max_choice 3 U with h|h
    · rw [h] at lim
      have b : (3:ℕ).size ≤ W := by change 2≤B+2; omega
      exact (Nat.size_le_size lim).trans (b.trans (Nat.le_mul_of_pos_right _ pow1))
    · rw [h] at lim
      exact (Nat.size_le_size lim).trans ((Nat.le_succ _).trans (rawDigits.trans (Nat.mul_le_mul (Nat.le_add_right ..) hJ)))
  have pay := Packet.input_length_from_static D p f.bytes static mass scalar
  have digits : f.width.size ≤ logWidth r n := (Nat.size_le_size ((Nat.le_add_right ..).trans (he.trans en))).trans (size_le_logWidth n r hr)
  have ext := f.bytes_le he digits order positive
  change f.bytes.length ≤ 8*(E+1)*L at ext
  have large : E+1 ≤ Y := by dsimp [Y]; omega
  have pp : (M+1)^2 ≤ Y := by dsimp [Y]; omega
  have p1 := Nat.mul_le_mul (Nat.mul_le_mul_left 8 large) powL
  have pf : 4*(W*L^e)+4 ≤ (4*W+4)*L^e := by rw [Nat.add_mul (4*W) 4, Nat.mul_assoc 4 W]; omega
  have mp := Nat.mul_le_mul (Nat.mul_le_mul_left (8*A+4) pp) pf
  have yz : 1 ≤ Y*L^e := y1.trans (Nat.le_mul_of_pos_right _ pow1)
  have hpay : (Packet.input D p f.bytes).length ≤ P*(Y*L^e) := by
    change _ ≤ (8*A+4)*(M+1)^2*(4*(W*L^e)+4)+1+f.bytes.length at pay
    rw [show (8*A+4)*Y*((4*W+4)*L^e)=(8*A+4)*(4*W+4)*(Y*L^e) by ring] at mp
    have exBound := ext.trans p1
    rw [Nat.mul_assoc 8] at exBound
    dsimp only [P]; rw [Nat.add_mul]; omega
  have sc := Private.restore_cost_le f.width 0 f.tail f.spans order positive
  change f.restoreCost ≤ _ at sc
  have xp := Nat.pow_le_pow_right x1 (show 3≤96 by decide)
  have root : f.width+f.tail.length+1 ≤ X := by dsimp [X]; omega
  have re := sc.trans (Nat.mul_le_mul_left 100 ((Nat.pow_le_pow_left root 3).trans xp))
  have scale := Nat.le_mul_of_pos_right (X^96) pow1
  have yx := (Nat.pow_le_pow_left (show M+1≤X by dsimp [X]; omega) 2).trans (Nat.pow_le_pow_right x1 (by decide : 2≤96))
  have lin : X ≤ X^96 := by simpa using Nat.pow_le_pow_right x1 (by decide : 1≤96)
  have ex : E ≤ X := by dsimp [X]; omega
  have scale1 := x1.trans (lin.trans scale)
  have yg : Y ≤ 3*X^96 := by dsimp [Y]; omega
  have metaBound : (Packet.bits D p).length ≤ (Packet.input D p f.bytes).length := by simp [Packet.input,RationalHitting.StackLanguage.codeWord_length]; omega
  have mt := metaBound.trans (hpay.trans (Nat.mul_le_mul_left P (Nat.mul_le_mul_right (L^e) yg)))
  have length := expand_length f.tail f.spans order
  have dense : f.values.length ≤ E := by change (expand _ _ _ _).length ≤ _; omega
  have paid : f.restoreCost+CellPrivate.translateClock D p+14*(Packet.bits D p).length+12*f.values.length+22 ≤ C*X^96*L^e := by
    have regroup (p x l : ℕ) : p*(3*x*l)=3*(p*(x*l)) := by ring
    rw [regroup] at mt
    rw [Nat.mul_assoc K] at tr
    have combine (k p x l : ℕ) : (k+42*p+140)*x*l=k*(x*l)+42*(p*(x*l))+140*(x*l) := by ring
    rw [show C=K+42*P+140 from rfl,combine]
    omega
  obtain ⟨q,h⟩ := budget r M E w p hr batch hM hE hw hwn D static compact rec report _ _
    (by simpa only [Nat.mul_assoc,L,Y] using hpay.trans (Nat.mul_le_mul_right _ (show P≤C by dsimp [C]; omega))) paid
  refine ⟨q,?_⟩
  dsimp only [clock]
  have eq := CompactPacket.packet_work D p (f.restoreCost+CellPrivate.translateClock D p) f.values
  dsimp only at eq
  omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCellCodec
section
/-! # Physical and logical cell arguments for the finite-field evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Cells

open VPVNP.BurstRAM RoutingISA TypedBatch CellDispatch CompactMachine CellMacro.Generator CellSparse

/-- The library has a fixed decoder for its argument representation. For
sparse inputs, the per-cell fields describe the real bytes and the logical
values in the proof of that fixed decoder's execution. -/
inductive Codec where
  /-- Input bytes are exactly the supplied logical values. -/
  | dense
  /-- The logical values are restored from true intervals and the raw report suffix. -/
  | sparse (fields : ℕ → SparseExterior.Field)

/-- The decoder is fixed for each physical input format. -/
noncomputable def Codec.driver : Codec → Fragment IO
  | .dense => cellDriver
  | .sparse _ => SparseExterior.driver

/-- Original directory with the exterior bytes actually present in the fetched argument. -/
def Codec.physical : Codec → (ℕ → CellInput) → ℕ → CellInput
  | .dense, cells => cells
  | .sparse fields, cells => fun i => {cells i with external := (fields i).bytes}

/-- The private clock and the identification of the logical assignment on a real owned row. -/
def Codec.Valid (codec : Codec) (w n : ℕ) (c : CellInput) (i : ℕ) : Prop :=
  c.directory.ProfileWidths ∧ match codec with
  | .dense => cellClock w c ≤ n^25
  | .sparse fields => SparseExterior.clock w c.directory c.privateWires (fields i) ≤ n^25 ∧ (fields i).values=c.external

/-- Executed bytecode, using the field restored by the chosen native decoder. -/
noncomputable def Codec.ops : Codec → CellInput → ℕ → List CellMacro.Op
  | .dense, c, _ => c.stmt.expand []
  | .sparse fields, c, i => (withExternal (fields i).values (c.directory.program c.privateWires)).expand []

theorem Codec.packed {w table count n : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → Task} (codec : Codec) (cells : ℕ → CellInput) (hw : 0 < w)
    (placed : PlacedRows pub m tasks count n (codec.physical cells)) (alloc : Allocated w table count tasks)
    (room : ∀ i < count, (tasks i).cell.Room w) (ctrl : ControlLayout pub m tasks count)
    (valid : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      codec.Valid w n (cells i) i) :
    PackedRows (Frame.ofMemory pub m) (written m tasks count) codec.driver n
      (fun i => Packet.input (cells i).directory (cells i).privateWires ((codec.physical cells i).external))
      (fun i => codec.ops (cells i) i) := by
  cases codec with
  | dense => exact concretePackedRows hw placed alloc room ctrl valid
  | sparse fields =>
    exact SparseExterior.packedRows (fun i => (cells i).directory) (fun i => (cells i).privateWires) fields
      hw placed alloc room ctrl (fun i hi own => ⟨(valid i hi own).1,(valid i hi own).2.1⟩)

theorem Codec.logical {w n : ℕ} (codec : Codec) (c : CellInput) (i : ℕ) (valid : codec.Valid w n c i) :
    CellMacro.value (codec.ops c i) ⟨true,false⟩ [] = c.weight := by
  cases codec with
  | dense => exact value_external_directory ..
  | sparse fields =>
    change CellMacro.value ((withExternal (fields i).values (c.directory.program c.privateWires)).expand []) _ [] = _
    rw [valid.2.2]
    exact value_external_directory ..

/-- True paths and clock of the finite team's physical packet preparation and
signed private calls, with values taken on the restored logical exterior. -/
theorem Codec.team_value (codec : Codec) {w table count n : ℕ} (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    (tasks : ℕ → Task) (cells : ℕ → CellInput) (routines : TeamOpcode.Macros w 8)
    (frame : (pub 0).val+90 < 2^w) (width : (m ((pub 0).val+30)).val=w)
    (base : (m ((pub 0).val+89)).val=table) (len : (m ((pub 0).val+90)).val=count)
    (space : table+7*count ≤ 2^w) (layout : Allocated w table count tasks)
    (source : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m)
    (room : ∀ i < count, (tasks i).callRow+2 < 2^w ∧ (tasks i).cell.Room w)
    (control : ControlLayout pub m tasks count) (placed : PlacedRows pub m tasks count n (codec.physical cells))
    (directory : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (privateData : ∀ i < (Frame.ofMemory pub m).count,
      (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      codec.Valid w n (cells i) i) :
    let mac := install codec.driver n routines
    let f := Frame.ofMemory pub m
    let mt := written m tasks count
    ∃ pre t, Runs pub mac entry s m pre t mt ∧
      traceCost pre ≤ loadDirectory.slots+TypedBatch.setup.slots+(∑ j ∈ Finset.range count, rowCharge (fun k => (tasks k).cell.cost w) j)+1 ∧
      let paths := CompactBatch.preparedHistories pre f pub mt (choices codec.driver n)
      (∀ bits es, TeamRAM.execute (runCells.program.fetch pub mac) ⟨0,s⟩ m bits = some es ↔
        es ∈ paths ∧ es.map TeamRAM.Event.choices = bits) ∧
      (∀ es ∈ paths, TeamContraction.Within (traceCost pre + (17+7*f.count+4*(f.ownedRows mt 0 f.count).length +
        ∑ j ∈ Finset.range count, ((tasks j).cell.burst w).length)) (TeamScales.width n (1/2)) (n^25) es) ∧
      ∑ es ∈ paths, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
        ((f.ownedRows m 0 f.count).map (fun i => (cells i).weight)).prod := by
  intro mac f mt
  obtain ⟨pre,t,prep,cost,_⟩ := entry_run pub mac s m tasks frame width base len space layout source room
  obtain ⟨ff,owners⟩ := control.survives
  change Frame.ofMemory pub mt=f at ff
  change ∀ i < f.count, mt (f.address i)=m (f.address i) at owners
  have hw : 0<w := by cases w with
    | zero => simp at frame
    | succ => omega
  have packed := codec.packed cells hw placed layout (fun i hi => (room i hi).2) control privateData
  refine ⟨pre,t,prep,cost,?_,prepared_within codec.driver routines placed layout (fun i hi => (room i hi).2) control prep,?_⟩
  · intro bits es
    have endRoom : (Frame.ofMemory pub mt).base + 3*(Frame.ofMemory pub mt).count ≤ 2^w := ff ▸ directory
    rw [←ff]
    exact CompactBatch.mem_prepared_iff_of (by decide : entry.deterministic=true)
      (by decide : entry.withoutAccept=true) prep (mem_choices codec.driver n routines) (by omega) endRoom
  · rw [CompactBatch.sum_prepared_of (by decide : entry.unsigned=true) prep,CompactMachine.sum_directory pub _ n packed]
    have same : f.ownedRows mt 0 f.count = f.ownedRows m 0 f.count := by
      apply List.filter_congr
      intro i hi
      rw [owners i (by simpa using hi)]
    rw [same]
    congr 1
    apply List.map_congr_left
    intro i hi
    have mem := List.mem_filter.mp hi
    exact codec.logical (cells i) i (privateData i (by simpa using mem.1) (of_decide_eq_true mem.2))

end FiniteEvaluator.Cells

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorBatchRow
section
/-! # Physical operands and publication for one genuine owned RLE task row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellPacketEncode

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The three frame operands and seven indirect controls read by the native entry. -/
structure Layout.Loaded (l : Layout) (m : ℕ → ℕ) : Prop where
  count : m (l.frame+90)=l.count
  tasks : m (l.frame+89)=l.tasks
  control : m (l.frame+92)=l.control
  six : m (l.control+17)=l.six
  pairs : m (l.control+31)=l.pairs
  triples : m (l.control+32)=l.triples
  compact : m (l.control+34)=l.compact
  stride : m (l.control+35)=l.stride
  counts : m (l.control+36)=l.counts



set_option maxRecDepth 6000 in
/-- Load the installed public controls, including the actual returned owned count. -/
theorem setup_run (s : Bank w) (m : Memory w) (l : Layout) (fp : (pub 0).val=l.frame)
    (loaded : l.Loaded (readings m)) (frame : l.frame+92 < 2^w) (header : l.control+36 < 2^w) :
    ∃ es t, Runs pub mac setup s m es t m ∧ traceCost es ≤ setup.slots ∧ l.Ready 0 (readings t) := by
  obtain ⟨count,table,ctl,six,pairs,triples,compressed,stride,counts⟩ := loaded
  change readings pub 0=l.frame at fp
  have positive : w≠0 := by rintro rfl; simp at frame
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [setup,RoutingISA.SparseExterior.controlWord,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
      addressOpFits,addressOp,fp,ctl,positive]
    omega
  obtain ⟨es,t,run,hc,regs⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨_,_,run,hc,?_⟩
  simp (config := {decide := true}) [Layout.Ready,regs,setup,RoutingISA.SparseExterior.controlWord,readFrame,Code.block,Code.evalNat,
    addressOp,fp,ctl,count,table,six,pairs,triples,compressed,stride,counts]

set_option maxRecDepth 6000 in
/-- Read the global cell ID, true pair-directory endpoints, dense supplied extent
and report tail from the two physical source tables. -/
theorem readOwned_run (s : Bank w) (m : Memory w) (l : Layout) (o : Owned) (i : ℕ)
    (ready : l.Ready i (readings s)) (input : o.Stored l i (readings m)) (room : o.Fits l i w) :
    ∃ es t, Runs pub mac readOwned s m es t m ∧ traceCost es ≤ readOwned.slots ∧ o.Ready l i (readings t) := by
  obtain ⟨count,tasks,six,pairs,triples,compact,stride,counts,cursor,one⟩ := ready
  obtain ⟨number,width,base,size,start,spans⟩ := input
  obtain ⟨constants,header,task,pair,ends,tail,output,counter,advance⟩ := room
  unfold Owned.dest at output
  have endEq : l.triples+o.first*3+o.field.spans.length*3=l.triples+3*(o.first+o.field.spans.length) := by ring
  have safe : readOwned.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [readOwned,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,
      tasks,six,pairs,triples,compact,stride,counts,cursor,one,Nat.mul_comm i 6,Nat.mul_comm i 7,
      number,width,base,size,start,spans,Nat.mul_comm o.global 2,Nat.mul_comm o.first 3,
      Nat.mul_comm o.field.spans.length 3]
    omega
  obtain ⟨es,t,run,hc,regs⟩ := readOwned.runReadOnly pub mac m s safe
  refine ⟨_,_,run,hc,?_⟩
  simp (config := {decide := true}) [Owned.Ready,Layout.Ready,Owned.dest,regs,readOwned,Code.block,Code.evalNat,addressOp,
    count,tasks,six,pairs,triples,compact,stride,counts,cursor,one,Nat.mul_comm i 6,Nat.mul_comm i 7,
    number,width,base,size,start,spans,Nat.mul_comm o.global 2,Nat.mul_comm o.first 3,
    Nat.mul_comm o.field.spans.length 3,Nat.mul_add]
  omega

set_option maxRecDepth 6000 in
/-- Both compact task fields and the true encoded count are published. -/
theorem publish_run (s : Bank w) (m : Memory w) (l : Layout) (o : Owned) (i : ℕ)
    (ready : l.Ready i (readings s)) (task : readings s 49=l.tasks+7*i+2)
    (dest : readings s 51=o.dest l) (counter : readings s 52=l.counts+o.global)
    (cursor : readings s 20=o.dest l+o.field.bytes.length) (room : o.Fits l i w) :
    BoundedRun pub mac publish s m publish.slots (fun z =>
      l.Ready (i+1) z.reg ∧ z.mem=Function.update (Function.update (Function.update (readings m)
        (l.tasks+7*i+2) (o.dest l)) (l.tasks+7*i+3) o.field.bytes.length) (l.counts+o.global) o.field.bytes.length) := by
  obtain ⟨count,tasks,six,pairs,triples,compact,stride,counts,index,one⟩ := ready
  have taskFit := room.task
  have inc := room.advance
  have safe : publish.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [publish,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      NatState.ofWords,addressOp,addressOpFits,task,cursor,dest,index,one]
    omega
  apply (publish.runFixed pub mac s m safe).mono le_rfl
  rintro z rfl
  simp (config := {decide := true}) [Layout.Ready,publish,Code.block,Code.fixedEval,Code.evalNat,
    NatState.ofWords,addressOp,count,tasks,six,pairs,triples,compact,stride,counts,index,one,task,cursor,dest,counter]

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorBatchRun
section
/-! # Execution of the full owned sparse external input preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellPacketEncode Finset

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Physical state after precisely the first `i` compact task rows have been encoded. -/
def written (l : Layout) (owned : ℕ → Owned) (initial : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => initial
  | i+1 => (owned i).image l i (written l owned initial i)

/-- All operands read by one native iteration, including the addressed interval
data and the raw count-and-use suffix in the original dense physical bank. -/
def Owned.Source (o : Owned) (l : Layout) (i a : ℕ) : Prop :=
  a ∈ o.addresses l i ∨
    (l.triples+3*o.first ≤ a ∧ a < l.triples+3*(o.first+o.field.spans.length)) ∨
    (o.dense+o.field.width ≤ a ∧ a < o.dense+o.field.width+o.field.tail.length) ∨
    ∃ r ∈ o.field.spans, r.source ≤ a ∧ a < r.source+r.bits.length

/-- An address not mutated by this iteration's encoded bits or three publications. -/
def Owned.Outside (o : Owned) (l : Layout) (i a : ℕ) : Prop :=
  (a<o.dest l ∨ o.dest l+o.field.bytes.length ≤ a) ∧
  a≠l.tasks+7*i+2 ∧ a≠l.tasks+7*i+3 ∧ a≠l.counts+o.global

/-- Exact entry-level row, original physical live inputs and every word-fit test. -/
structure Owned.Initial (o : Owned) (l : Layout) (i : ℕ) (m : Memory w) : Prop where
  row : o.Stored l i (readings m)
  inputs : Native.Stored m (l.triples+3*o.first) (o.dense+o.field.width) o.field.spans o.field.tail
  fits : o.Fits l i w
  ordered : Ordered o.field.width 0 o.field.spans
  room : Native.Room w (l.triples+3*o.first) (o.dense+o.field.width) (o.dest l) o.field.bytes.length o.field.spans o.field.tail

/-- Any live address outside earlier result regions has its exact original value. -/
theorem written_preserve (l : Layout) (owned : ℕ → Owned) (m : ℕ → ℕ) {i j : ℕ} (ij : i ≤ j)
    (a : ℕ) (safe : ∀ k, i ≤ k → k < j → (owned k).Outside l k a) :
    written l owned m j a=written l owned m i a := by
  induction j with
  | zero => have := Nat.eq_zero_of_le_zero ij; subst i; rfl
  | succ j ih =>
    by_cases last : i=j+1
    · rw [last]
    · obtain ⟨outside,t₁,t₂,ct⟩ := safe j (by omega) (by omega)
      rw [written,Owned.image,Function.update_of_ne ct,Function.update_of_ne t₂,
        Function.update_of_ne t₁,putDigits_outside _ _ _ _ outside]
      exact ih (by omega) fun k hk hk' => safe k hk (by omega)

/-- Transport an original row's verified data through preceding disjoint cell writes. -/
theorem Owned.Initial.congr {l : Layout} {o : Owned} {i : ℕ} {m mt : Memory w} (h : o.Initial l i m)
    (same : ∀ a, o.Source l i a → readings mt a=readings m a) : o.Initial l i mt := by
  have scalar (a : ℕ) (ha : a ∈ o.addresses l i) := same a (.inl ha)
  have hdr := h.row
  have row : o.Stored l i (readings mt) := by
    constructor <;> apply Eq.trans (scalar _ (by simp [Owned.addresses]))
    all_goals first | exact hdr.number | exact hdr.width | exact hdr.base | exact hdr.size | exact hdr.start | exact hdr.length
  refine ⟨row,⟨?_,?_,?_⟩,h.fits,h.ordered,h.room⟩
  · intro j
    have old := h.inputs.rows j
    have atRow (k : ℕ) (hk : k<3) :
        readings mt (l.triples+3*o.first+3*j.val+k) = readings m (l.triples+3*o.first+3*j.val+k) := by
      apply same _ (.inr (.inl ?_))
      have := j.isLt
      omega
    exact ⟨(atRow 0 (by decide)).trans old.logical,(atRow 1 (by decide)).trans old.physical,(atRow 2 (by decide)).trans old.length⟩
  · intro r hr k hk
    exact (same (r.source+k) (.inr (.inr (.inr ⟨r,hr,by omega,by omega⟩)))).trans (h.inputs.sources r hr k hk)
  · intro k hk
    exact (same (o.dense+o.field.width+k) (.inr (.inr (.inl ⟨by omega,by omega⟩)))).trans (h.inputs.reports k hk)

/-- Total per-row allowance, including the counted-loop guard. -/
def Owned.charge (o : Owned) (w : ℕ) := 1+readOwned.slots+(4+Native.ticks w o.field.spans o.field.tail)+publish.slots

private theorem step_run (s : Bank w) (m : Memory w) (l : Layout) (o : Owned) (i : ℕ)
    (ready : l.Ready i (readings s)) (initial : o.Initial l i m) :
    ∃ es t mt, Runs pub mac step s m es t mt ∧ traceCost es+1 ≤ o.charge w ∧
      l.Ready (i+1) (readings t) ∧ readings mt=o.image l i (readings m) := by
  obtain ⟨a,u,read,ha,caller,ptr,past,logical,tail,num,dst,task,dest,counter⟩ :=
    readOwned_run (pub:=pub) (mac:=mac) s m l o i ready initial.row initial.fits
  have endEq : readings u 22=(l.triples+3*o.first)+3*o.field.spans.length := by rw [past]; ring
  obtain ⟨b,v,mv,write,hb,out⟩ := Native.write_run (pub:=pub) (mac:=mac) u m (l.triples+3*o.first)
    o.field.width (o.dense+o.field.width) o.field.spans o.field.tail (by have := initial.fits.constants; omega)
    ptr endEq logical tail num initial.ordered initial.inputs (dst ▸ initial.room)
  have held (j : Reg) (hj : 40 ≤ j.val) : readings v j=readings u j := congrArg Fin.val (write.keepsReg (Native.keeps_high j hj))
  have keep : l.Ready i (readings v) := by
    simp only [Layout.Ready,held 40 (by decide),held 41 (by decide),held 42 (by decide),held 43 (by decide),
      held 44 (by decide),held 45 (by decide),held 46 (by decide),held 47 (by decide),held 48 (by decide),held 53 (by decide)]
    exact caller
  obtain ⟨c,z,mz,pubRun,hc,done,mem⟩ := publish_run (pub:=pub) (mac:=mac) v mv l o i keep
    ((held 49 (by decide)).trans task) ((held 51 (by decide)).trans dest) ((held 52 (by decide)).trans counter)
    (out.cursor.trans (congrArg (·+o.field.bytes.length) dst)) initial.fits
  have effect : readings mv=putDigits (readings m) (o.dest l) o.field.bytes := out.memory.trans (congrArg (fun d => putDigits _ d _) dst)
  refine ⟨_,_,_,read.seq (write.seq pubRun),?_,done,?_⟩
  · rw [show traceCost (a++(b++c))=traceCost a+(traceCost b+traceCost c) from by simp [traceCost,VPVNP.RAMBuckets.cost_append]]
    dsimp only [Owned.charge]
    omega
  · change readings mz=_ at mem
    rw [mem,effect]; rfl

private theorem loop_run (l : Layout) (owned : ℕ → Owned) (m : Memory w)
    (initial : ∀ i < l.count, (owned i).Initial l i m)
    (safe : ∀ i < l.count, ∀ j < i, ∀ a, (owned i).Source l i a → (owned j).Outside l j a)
    (i : ℕ) (hi : i ≤ l.count) (s : Bank w) (mi : Memory w)
    (ready : l.Ready i (readings s)) (current : readings mi=written l owned (readings m) i) :
    ∃ es t mt, Runs pub mac (.whileLt 48 40 step) s mi es t mt ∧
      traceCost es ≤ (∑ j ∈ Ico i l.count, (owned j).charge w)+1 ∧ readings mt=written l owned (readings m) l.count := by
  have cursor := ready.2.2.2.2.2.2.2.2.1
  by_cases last : i=l.count
  · have guard : ¬s 48 < s 40 := show ¬readings s 48<readings s 40 by rw [cursor,ready.1,last]; omega
    exact ⟨_,s,mi,.whileDone guard,by change 1≤_; omega,current.trans (congrArg (written l owned (readings m)) last)⟩
  · have lt : i<l.count := by omega
    have guard : s 48<s 40 := show readings s 48<readings s 40 by rwa [cursor,ready.1]
    have input := (initial i lt).congr (mt:=mi) fun a h => by
      rw [current]; exact written_preserve l owned (readings m) (i:=0) (Nat.zero_le i) a (fun k _ hk => safe i lt k hk a h)
    obtain ⟨x,u,mu,run,hx,ready',img⟩ := step_run (pub:=pub) (mac:=mac) s mi l (owned i) i ready input
    have next : readings mu=written l owned (readings m) (i+1) := by rw [img,current,written]
    obtain ⟨y,t,mt,tail,hy,hm⟩ := loop_run l owned m initial safe (i+1) lt u mu ready' next
    refine ⟨_,_,_,.whileStep guard run tail,?_,hm⟩
    change 1+traceCost (x++y) ≤ _
    rw [show traceCost (x++y)=traceCost x+traceCost y from VPVNP.RAMBuckets.cost_append ..,sum_eq_sum_Ico_succ_bot lt]
    omega
termination_by l.count-i

/-- The actual frame-driven owned scan, including every write of the compressed
external arguments and their pointers, at a linear cost in the true per-row data. -/
theorem prepare_run (s : Bank w) (m : Memory w) (l : Layout) (owned : ℕ → Owned)
    (fp : (pub 0).val=l.frame) (loaded : l.Loaded (readings m))
    (frame : l.frame+92 < 2^w) (header : l.control+36 < 2^w)
    (initial : ∀ i < l.count, (owned i).Initial l i m)
    (safe : ∀ i < l.count, ∀ j < i, ∀ a, (owned i).Source l i a → (owned j).Outside l j a) :
    ∃ es t mt, Runs pub mac prepare s m es t mt ∧
      traceCost es ≤ setup.slots+(∑ i ∈ range l.count, (owned i).charge w)+1 ∧
      readings mt=written l owned (readings m) l.count ∧ (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) := by
  obtain ⟨x,u,head,hx,ready⟩ := setup_run (pub:=pub) (mac:=mac) s m l fp loaded frame header
  obtain ⟨y,t,mt,tail,hy,hm⟩ := loop_run (pub:=pub) (mac:=mac) l owned m initial safe 0 (Nat.zero_le _) u m ready rfl
  have all := head.seq tail
  refine ⟨_,_,_,all,?_,hm,all.unsigned_events (by decide)⟩
  rw [show traceCost (x++y)=traceCost x+traceCost y from VPVNP.RAMBuckets.cost_append ..]
  simp only [Nat.Ico_zero_eq_range] at hy
  omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorTyped
section
/-! # Binding the actual sparse preparation postimage to the typed task initializer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellPacket CellPacketEncode

/-- The original descriptor stream, scratch arena, burst and call row are used by
the same initializer. Its two external operands now refer to the actual encoded buffer. -/
def Owned.typed (o : Owned) (l : Layout) (original : TypedBatch.Task) : TypedBatch.Task :=
  { original with cell := { original.cell with externalBase := o.dest l, external := o.field.bytes } }

/-- Every source of the true typed initializer except the separately produced
RLE external array. Includes the actual opaque original-site data. -/
def TypedSources (t : TypedBatch.Task) (a : ℕ) :=
  (t.cell.descriptorBase ≤ a ∧ a<t.cell.descriptorBase+3*t.cell.chunks.length) ∨
  ∃ c ∈ t.cell.chunks, c.base ≤ a ∧ a<c.endSource

/-- Numerically distinct result rows and compact intervals preserve every already
published field and every future initializer read. -/
structure Protected (l : Layout) (owned : ℕ → Owned) (original : ℕ → TypedBatch.Task) : Prop where
  scalar : ∀ i < l.count, ∀ j < l.count, ∀ k ∈ [0,1,4,5,6], (owned j).Outside l j (l.tasks+7*i+k)
  bytes : ∀ i < l.count, ∀ k < (owned i).field.bytes.length, ∀ j < l.count, j ≠ i → (owned j).Outside l j ((owned i).dest l+k)
  self : ∀ i < l.count, ∀ k < (owned i).field.bytes.length, let a := (owned i).dest l+k
    a ≠ l.tasks+7*i+2 ∧ a ≠ l.tasks+7*i+3 ∧ a ≠ l.counts+(owned i).global
  counter : ∀ i < l.count, l.counts+(owned i).global ≠ l.tasks+7*i+2 ∧ l.counts+(owned i).global ≠ l.tasks+7*i+3
  row : ∀ i < l.count, ∀ j < l.count, j ≠ i → ∀ k ∈ [2,3], (owned j).Outside l j (l.tasks+7*i+k)
  original : ∀ i < l.count, ∀ a, TypedSources (original i) a → ∀ j < l.count, (owned j).Outside l j a

variable {w : ℕ}

/-- Every initializer reads exactly its patched row and the physically staged
compact external data. The original geometrical descriptors and their opaque
body sources stay valid through the complete owning-team scan. -/
theorem stored_after (l : Layout) (owned : ℕ → Owned) (original : ℕ → TypedBatch.Task)
    (m mt : Memory w) (post : readings mt=written l owned (readings m) l.count) (safe : Protected l owned original)
    (i : ℕ) (hi : i<l.count) (row : (original i).Stored m l.tasks i)
    (desc : WordsAt (readings m) (original i).cell.descriptorBase (descriptors (original i).cell.chunks))
    (chunks : ∀ c ∈ (original i).cell.chunks, c.Stored (readings m)) :
    ((owned i).typed l (original i)).Stored mt l.tasks i ∧ ((owned i).typed l (original i)).cell.Stored mt := by
  let o := owned i
  let t := original i
  have keep (a : ℕ) (h : ∀ j < l.count, (owned j).Outside l j a) : readings mt a = readings m a := by
    rw [post]; exact written_preserve l owned (readings m) (i:=0) (Nat.zero_le _) _ (fun j _ hj => h j hj)
  have scalar (k : ℕ) (hk : k ∈ [0,1,4,5,6]) : readings mt (l.tasks+7*i+k) = readings m (l.tasks+7*i+k) :=
    keep _ (fun j hj => safe.scalar i hi j hj k hk)
  have later (a : ℕ) (h : ∀ j, i<j → j<l.count → (owned j).Outside l j a) :
      readings mt a = o.image l i (written l owned (readings m) i) a := by
    rw [post]; exact written_preserve l owned (readings m) (i:=i+1) hi a (fun j hj hlt => h j hj hlt)
  have newRow (k : ℕ) (hk : k ∈ [2,3]) := later (l.tasks+7*i+k) (fun j hj hlt => safe.row i hi j hlt hj.ne' k hk)
  have off := safe.counter i hi
  have ptr : readings mt (l.tasks+7*i+2) = o.dest l := by
    rw [newRow 2 (by decide),Owned.image,Function.update_of_ne off.1.symm,Function.update_of_ne (by omega),Function.update_self]
  have num : readings mt (l.tasks+7*i+3) = o.field.bytes.length := by
    rw [newRow 3 (by decide),Owned.image,Function.update_of_ne off.2.symm,Function.update_self]
  have source (a : ℕ) (h : TypedSources t a) := keep a (safe.original i hi a h)
  obtain ⟨a,b,_,_,d,e,f⟩ := row
  refine ⟨⟨(scalar 0 (by decide)).trans a,(scalar 1 (by decide)).trans b,ptr,num,
    (scalar 4 (by decide)).trans d,(scalar 5 (by decide)).trans e,(scalar 6 (by decide)).trans f⟩,
    ⟨?_,?_,?_⟩⟩
  · intro j
    change readings mt (t.cell.descriptorBase+j.val)=_
    have lt := j.isLt.trans_eq (descriptors_length t.cell.chunks)
    rw [source _ (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left lt _⟩)]
    exact desc j
  · intro c hc
    exact (chunks c hc).congr (fun a h₁ h₂ => source a (.inr ⟨c,hc,h₁,h₂⟩))
  · intro k hk
    have last := later (o.dest l+k) (fun j hj hlt => safe.bytes i hi k hk j hlt hj.ne')
    obtain ⟨d₁,d₂,d₃⟩ := safe.self i hi k hk
    change readings mt (o.dest l+k) = o.field.bytes[k].toNat
    rw [last,Owned.image,Function.update_of_ne d₃,Function.update_of_ne d₂,Function.update_of_ne d₁]
    exact putDigits_read _ _ _ ⟨k,hk⟩

/-- Replacing the two exterior operands supplies the same original private
directory and exactly the encoded suffix specified by the physical driver. -/
theorem Owned.typed_payload (o : Owned) (l : Layout) (t : TypedBatch.Task) (D : CellSparse.Directory) (p : ℕ)
    (packet : t.cell.packet=CellSparse.Packet.bits D p) :
    (o.typed l t).cell.payload = CellSparse.Packet.input D p o.field.bytes := by
  change envelope t.cell.packet o.field.bytes = _
  rw [packet]; rfl

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockTypedInput
section
/-! # Physical typed directory sources after sparse exterior encoding -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CompactMachine CellSparse CellPacket CellPacketEncode

/-- The live frame, seven-word sources and argument allocation at the typed
initializer. The stored cell input here uses the physical exterior encoding. -/
structure TypedDirectoryInput {w : ℕ} (pub : Arg → Word w) (m : Memory w) (table count n : ℕ)
    (tasks : ℕ → TypedBatch.Task) (cells : ℕ → CellInput) : Prop where
  /-- The last frame operand fits in a word. -/
  frame : (pub 0).val+90 < 2^w
  /-- The published width is this machine's word width. -/
  width : (m ((pub 0).val+30)).val=w
  /-- The native task table starts at the specified base. -/
  base : (m ((pub 0).val+89)).val=table
  /-- The native table contains exactly the specified owned rows. -/
  length : (m ((pub 0).val+90)).val=count
  /-- Each of the seven source words of each task is addressable. -/
  space : table+7*count ≤ 2^w
  /-- Every typed task has disjoint argument and publication regions. -/
  allocated : TypedBatch.Allocated w table count tasks
  /-- Both its header and its variable argument sections occur at the input addresses. -/
  stored : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m
  /-- The call and compact data addresses fit. -/
  room : ∀ i < count, (tasks i).callRow+2 < 2^w ∧ (tasks i).cell.Room w
  /-- Each selected row names its actual physical payload and fits the burst cap. -/
  placed : TypedBatch.PlacedRows pub m tasks count n cells
  /-- Owner words and directory frame survive typed publication. -/
  control : TypedBatch.ControlLayout pub m tasks count

/-- The actual sparse writer image supplies each rewritten typed row and its
encoded payload. The root frame and original owner words survive, so the
same compact row witnesses apply at the private call directory. -/
theorem typedDirectory_of_sparseImage {w n : ℕ} (pub : Arg → Word w) (m mt : Memory w)
    (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned) (original : ℕ → TypedBatch.Task)
    (D : ℕ → Directory) (privateWires : ℕ → ℕ) (external : ℕ → SparseExterior.Field)
    (fp : (pub 0).val=l.frame) (loaded : l.Loaded (readings m)) (frame : l.frame+92 < 2^w)
    (post : readings mt=SparseExterior.written l owned (readings m) l.count)
    (clearRows : SparseExterior.Protected l owned original) (width : readings m (l.frame+30)=w)
    (prior : ∀ i < l.count, (original i).Stored m l.tasks i ∧
      WordsAt (readings m) (original i).cell.descriptorBase (descriptors (original i).cell.chunks) ∧
      ∀ c ∈ (original i).cell.chunks, c.Stored (readings m))
    (registers : ∀ i < l.count, ∀ k ∈ [0,14,15,30,89,90], (owned i).Outside l i (l.frame+k))
    (owners : ∀ i < l.count, ∀ j < (Frame.ofMemory pub m).count, (owned i).Outside l i ((Frame.ofMemory pub m).address j)) :
    let tasks := fun i => (owned i).typed l (original i)
    let f := Frame.ofMemory pub m
    l.tasks+7*l.count ≤ 2^w → TypedBatch.Allocated w l.tasks l.count tasks →
    (∀ j < l.count, (tasks j).callRow+2 < 2^w ∧ (tasks j).cell.Room w) → TypedBatch.ControlLayout pub m tasks l.count →
    (∀ i < f.count, readings m (f.address i)=f.team → ∃ j < l.count, (original j).callRow=f.address i ∧
      (original j).cell.packet=Packet.bits (D i) (privateWires i) ∧ (owned j).field=external i) →
    (∀ j < l.count, ((tasks j).cell.burst w).length ≤ TeamScales.width n (1/2)) →
    TypedDirectoryInput pub mt l.tasks l.count n tasks (fun i => ⟨D i,privateWires i,(external i).bytes⟩) ∧
      Frame.ofMemory pub mt=f ∧ (∀ i < f.count, mt (f.address i)=m (f.address i)) := by
  intro tasks f space allocation room control ordinals cap
  have unchanged (a : ℕ) (clear : ∀ i < l.count, (owned i).Outside l i a) : mt a=m a := by
    apply Fin.ext
    change readings mt a = readings m a
    rw [post]
    exact SparseExterior.written_preserve l owned (readings m) (i:=0) (Nat.zero_le _) a (fun j _ hj => clear j hj)
  have fld (k : ℕ) (hk : k ∈ [0,14,15,30,89,90]) : mt ((pub 0).val+k)=m ((pub 0).val+k) :=
    unchanged _ (fun i hi => fp ▸ registers i hi k hk)
  have ff : Frame.ofMemory pub mt=f := by
    simp only [f,Frame.ofMemory,show mt (pub 0).val=m (pub 0).val from fld 0 (by decide),fld 14 (by decide),fld 15 (by decide)]
  have own (i : ℕ) (hi : i < f.count) : mt (f.address i)=m (f.address i) :=
    unchanged _ fun j hj => owners j hj i hi
  have live : ∀ i < l.count, (tasks i).Stored mt l.tasks i ∧ (tasks i).cell.Stored mt := by
    intro i hi
    obtain ⟨row,desc,chunks⟩ := prior i hi
    exact SparseExterior.stored_after l owned original m mt post clearRows i hi row desc chunks
  have ctl : TypedBatch.ControlLayout pub mt tasks l.count := ⟨control.frame,fun j hj i hi => by
    rw [ff] at hi ⊢; exact control.owners j hj i hi⟩
  have placed : TypedBatch.PlacedRows pub mt tasks l.count n (fun i => ⟨D i,privateWires i,(external i).bytes⟩) := by
    refine ⟨?_,cap⟩
    intro i hi belongs
    rw [ff] at hi belongs ⊢
    rw [own i hi] at belongs
    obtain ⟨j,hj,address,packet,field⟩ := ordinals i hi belongs
    refine ⟨j,hj,address,?_⟩
    rw [←field]
    exact (owned j).typed_payload l (original j) (D i) (privateWires i) packet
  refine ⟨⟨by rw [fp]; omega,?_,?_,?_,space,allocation,live,room,placed,ctl⟩,ff,own⟩
  · rw [fld 30 (by decide),fp]; exact width
  · rw [fld 89 (by decide),fp]; exact loaded.tasks
  · rw [fld 90 (by decide),fp]; exact loaded.count

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomStride
section
/-! # Length-only scratch and burst reservations for genuine signed cell calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open TeamScales VPVNP.BurstRAM CellMacro CellSparse



/-- Each unpacked private argument has its own address window. The bound is
independent of its actual source directories and guessed report bits. -/
def scratchWindow (n : ℕ) := (n+1)^2

/-- A packed private call uses no more than the physical square-root probe
bound, hence fits this integral length-only window. -/
def burstWindow (n : ℕ) := n+1

/-- The true framed burst occupies enough physical bits to recover its payload. -/
theorem packed_payload_room {w : ℕ} (hw : 0<w) (payload : List Bool) :
    payload.length ≤ w*(CompactFrame.pack w payload).length := by
  have h := TeamPrivateCall.inputBits_length (CompactFrame.pack w payload)
  rw [CompactFrame.inputBits_pack hw,List.length_append,List.length_replicate,RoutingISA.CompactFrame.frame_length] at h
  rw [Nat.mul_comm]; omega

/-- The actual private burst's certified probe bound covers all three
reservations: raw compact exterior bytes, unpacked scratch and packed words. -/
theorem windows_of_packet {w n p : ℕ} (D : Directory) (f : SparseExterior.Field)
    (hn : 1≤n) (hw : 0<w) (width : w≤n)
    (packed : (CompactFrame.pack w (Packet.input D p f.bytes)).length ≤ TeamScales.width n (1/2)) :
    f.bytes.length ≤ scratchWindow n ∧ (Packet.input D p f.bytes).length ≤ scratchWindow n ∧
      (CompactFrame.pack w (Packet.input D p f.bytes)).length ≤ burstWindow n := by
  have count := packed.trans (RoutingISA.TypedBatch.small_width hn (1/2) (by norm_num))
  have digits := (packed_payload_room hw (Packet.input D p f.bytes)).trans (Nat.mul_le_mul width count)
  have sq : n*n ≤ scratchWindow n := by unfold scratchWindow; nlinarith
  have src : f.bytes.length ≤ (Packet.input D p f.bytes).length := by simp [Packet.input]
  exact ⟨src.trans (digits.trans sq),digits.trans sq,count.trans (Nat.le_succ _)⟩

/-- Apply the selected schedule's authentic private interpreter receipt to
a sorted sparse cell. No separate bound on its encoded payload is required. -/
theorem windows_from_private {A T B j H R k n r : ℕ} (receipt : SparseExterior.PrivateCallsAt A T B j H R k n r)
    (hn : 1≤n) (M E w p U : ℕ) (hM : M≤width n (1/5)) (hE : E≤width n (1/4)) (hw : 0<w) (hW : w≤n)
    (D : Directory) (f : SparseExterior.Field) (size : f.width+f.tail.length≤E)
    (order : SparseExterior.Ordered f.width 0 f.spans) (positive : ∀ z ∈ f.spans, 0<z.bits.length)
    (static : D.StaticBounds A M) (compact : D.CompactFields p (4*(M+E+1)^3))
    (records : D.records.length≤4*(M+E+1)^3) (reports : D.reportedCounts.length≤4*(M+E+1)^3)
    (mass : Packet.storedMass D≤A*(M+1)^2) (raw : Packet.RawFields D p U) (digits : U.size+1≤B*(logWidth r n+1)^j)
    (shapes : ∀ row ∈ D.records, (Packet.record row).length≤H)
    (tables : ∀ fs ∈ D.boxes, ∀ z ∈ fs, z.TableBound T)
    (counts : ∀ bs ∈ D.reportedCounts, bs.length≤R*(logWidth r n+1)^k) :
    f.bytes.length ≤ scratchWindow n ∧ (Packet.input D p f.bytes).length ≤ scratchWindow n ∧
      (CompactFrame.pack w (Packet.input D p f.bytes)).length ≤ burstWindow n :=
  windows_of_packet D f hn hw hW (receipt M E w p U hM hE hw hW D f size order positive static compact
    records reports mass raw digits shapes tables counts).1

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0340x0
section


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryPhysical
section
/-! # Reading sorted packet sections from the physical geometry return

A fixed Boolean frame combines public-word sorting and its validity wire, and the
shared RAM evaluates it from the actual literal stripes. Section base and word count
are obtained from two positions in the return's own memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryFrameEncoding GeometryAdvice RoutingISA.CellPacket

variable {σ : Type*} [Fintype σ] {b k w u : ℕ}

/-- Join the runtime key/payload pin rows and upstream validity flag with one sort.
The dense output is the sorted payload bank followed by the inverse-address bank. -/
noncomputable def geometry (source : Frame σ (Stable.Input b k w ⊕ Unit)) :
    Frame σ (Outputs (2^b+2^b) w) :=
  let sorted := (sortedFrame b k w).subst (Frame.initial (Sum.inl : Stable.Input b k w → _ ⊕ Unit))
  (sorted.withInput.select (fun i : Outputs (2^b+2^b) w => i.elim
    (fun p => .inr (finSumFinEquiv.symm p.1,p.2)) (fun _ => .inl (.inr ())))).subst source

/-- No extra logic is needed to retain the validity flag or to number the two banks. -/
theorem geometry_size (source : Frame σ (Stable.Input b k w ⊕ Unit)) :
    (geometry source).size = source.size + (sortedFrame b k w).size := by
  simp [geometry,Frame.subst_size]

/-- The geometry stage preserves the source's own profile validity check. -/
theorem geometry_valid (source : Frame σ (Stable.Input b k w ⊕ Unit)) (x : σ → Bool) :
    (geometry source).eval x (.inr ()) = source.eval x (.inr ()) := by simp [geometry]

theorem geometry_word (source : Frame σ (Stable.Input b k w ⊕ Unit)) (x : σ → Bool)
    (p : Bank b) (j : Fin w) :
    (geometry source).eval x (.inl (finSumFinEquiv p,j)) =
      (sortedFrame b k w).eval (fun i => source.eval x (.inl i)) (p,j) := by
  simp only [geometry, Frame.subst_eval, Frame.select_eval, Sum.elim_inl, Equiv.symm_apply_apply, Frame.withInput_eval_inr]
  congr 1
  funext i
  exact Frame.initial_eval _ _ _

/-- The two scalar loads required to address one section of the geometry output. -/
def sectionRange (mem : ℕ → ℕ) (dest : ℕ) (lo hi : Fin (2^b)) : ℕ × ℕ :=
  let l := mem (dest + (2^b+lo.val))
  let r := mem (dest + (2^b+hi.val))
  (dest+l+1,r-l-1)

/-- Reading a selected cell section from any two physical sort-result banks. -/
theorem range_read (key payload : Fin (2^b) → ℕ) (mem : ℕ → ℕ) (dest : ℕ)
    (π : Equiv.Perm (Fin (2^b))) (rank : Monotone fun i => 2*key (π i)*2^b+(π i).val)
    (words : ∀ i, mem (dest+i.val) = payload (π i))
    (locations : ∀ i, mem (dest+(2^b+i.val)) = (π.symm i).val)
    (lo hi : Fin (2^b)) (same : key lo = key hi) :
    (sectionRange mem dest lo hi).2 = (inside (key) lo hi).length ∧
    WordsAt mem (sectionRange mem dest lo hi).1 ((inside (key) lo hi).map (payload)) := by
  simp only [sectionRange,locations]
  refine ⟨interval_count _ π rank lo hi same,?_⟩
  rw [← inside_sorted _ π rank lo hi same,List.map_ofFn]
  intro j
  let i : Fin ((π.symm hi).val-(π.symm lo).val-1) := ⟨j.val,by simpa using j.isLt⟩
  have hw := words (innerIndex (π.symm lo) (π.symm hi) i)
  simpa [innerIndex,i,Nat.add_assoc] using hw

set_option maxRecDepth 4000 in
/-- Actual accepted RAM execution places every compact public packet interval at the
addresses read from its original marker rows. The assumptions are the striped literal
input, profile validity, and allocation bounds of the existing physical evaluator. -/
theorem execute_sections (source : Frame σ (Stable.Input b k w ⊕ Unit)) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : RoutingISA.Bank w) (m : Memory w) (f : BroadcastFrame)
    (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L) (l : GeometryOutput.Layout)
    (base start : ℕ) (src : Fin u → ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val) (positionsFit : 2^b ≤ 2^w) :
    let g := geometry source
    let t := compile g pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let raw := fun i => source.eval input (.inl i)
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub m f a L P l base start src t x →
    source.eval input (.inr ()) = true →
    ∃ es z mz, Runs pub mac reconstruct s m es z mz ∧
      traceCost es ≤ GeometryAdviceRate.ticks t.size u (2^b+2^b) w w ∧
      (∀ lo hi : Fin (2^b), Stable.key raw lo = Stable.key raw hi →
        (sectionRange (readings mz) l.dest lo hi).2 = (inside (Stable.key raw) lo hi).length ∧
        WordsAt (readings mz) (sectionRange (readings mz) l.dest lo hi).1
          ((inside (Stable.key raw) lo hi).map (Stable.weight raw))) ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  intro g t input raw layout physical valid
  have accept : g.eval input (.inr ()) = true := (geometry_valid ..).trans valid
  obtain ⟨es,z,mz,run,ticks,output,unique⟩ :=
    (frame_execute pub mac s m f a L P l base start src g pins x fit space layout physical).2 accept
  obtain ⟨π,rank,payload,position⟩ := sortedFrame_values raw positionsFit
  have read (p : Bank b) : readings mz (l.dest+(finSumFinEquiv p).val) =
      value (fun j => (sortedFrame b k w).eval raw (p,j)) := by
    rw [readings,output]
    simp only [g,geometry_word,word,Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (value_lt _)
  refine ⟨es,z,mz,run,ticks,fun lo hi same => range_read (Stable.key raw) (Stable.weight raw) (readings mz) l.dest π rank
    (fun i => (read (.inl i)).trans (payload i)) (fun i => (read (.inr i)).trans (position i)) lo hi same,unique⟩

end CellPacketGeometry

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryDirectory
section
/-! # Dynamic chunk descriptors from sorted public-word positions

The first sort computes the rank of every public word. The public chunk descriptor
can therefore use the actual RAM address of its first word and the distance to its
last word, even as sites move across cells. The descriptor sort uses the same
evaluated input frame and retains all the original validity and word outputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork GeometryFrameEncoding Packing.Word

/-- Upstream public word rows, the cell keys of the descriptor rows, numerical
operand wires such as received site bases, and a profile validity wire. -/
abbrev Columns (p d k w : ℕ) (E : Type*) :=
  Stable.Input p k w ⊕ ((Fin (2^d) × Fin k) ⊕ ((E × Fin w) ⊕ Unit))

abbrev Prepared (p d k w : ℕ) (E : Type*) := Columns p d k w E ⊕ (Bank p × Fin w)

variable {σ E : Type*} [Fintype σ] [Fintype E] {p d k w : ℕ}

/-- First public RAM payload address, measured from the start of the sorted array. -/
def addressExpr (dest : ℕ) (first : Fin (2^p)) : WidthExpr (E ⊕ Fin (2^p)) :=
  .binary .add (.const dest) (.field (.inr first))

/-- Inclusive number of public words in a nonempty part. -/
def extentExpr (first last : Fin (2^p)) : WidthExpr (E ⊕ Fin (2^p)) :=
  .binary .add (.binary .sub (.field (.inr last)) (.field (.inr first))) (.const 1)

/-- The three expression fields of a public word chunk in the second sort. -/
def publicDescriptor (dest : ℕ) (first last : Fin (2^p)) : Fin 3 → WidthExpr (E ⊕ Fin (2^p)) :=
  ![.const 0,addressExpr dest first,extentExpr first last]

/-- A private chunk descriptor exposes just the geometry's absolute slot address
and common length-header width. -/
def privateDescriptor (slot : E) (header : ℕ) : Fin 3 → WidthExpr (E ⊕ Fin (2^p)) :=
  ![.const 1,.field (.inl slot),.const header]

def pin (r : (E ⊕ Fin (2^p)) × Fin w) : Prepared p d k w E :=
  r.1.elim (fun e => .inl (.inr (.inr (.inl (e,r.2))))) (fun i => .inr (.inr i,r.2))

noncomputable def valuesFrame (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) :
    Frame (Prepared p d k w E) (Fin (2^d) × Fin w) :=
  let one := fun i => ((expr i).frame w).subst (Frame.initial (pin (d := d) (k := k)))
  ((Crossing.exists_parallelFrames (out := fun _ : Fin (2^d) => Fin w) one).choose).select
    fun ij => ⟨ij.1,ij.2⟩

private theorem valuesFrame_size (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) :
    (valuesFrame (k := k) (w := w) expr).size ≤ 1 + (∑ i, (expr i).nodes)*(100*(w+1)^2) := by
  let leaf := fun i => ((expr i).frame w).subst (Frame.initial (pin (d := d) (k := k)))
  have hs := (Crossing.exists_parallelFrames (out := fun _ : Fin (2^d) => Fin w) leaf).choose_spec.1
  have hl (i) : (leaf i).size ≤ (expr i).nodes*(100*(w+1)^2) := by
    simpa only [leaf,Frame.subst_size,Frame.initial_size,zero_add] using (expr i).frame_size w
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  rw [← Finset.sum_mul] at hsum
  exact hs.trans (Nat.add_le_add_left hsum 1)

private theorem valuesFrame_eval (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p)))
    (z : Prepared p d k w E → Bool) (i : Fin (2^d)) :
    let h := fun r => value fun j => z (pin (r,j))
    (expr i).Fits w h → value (fun j => (valuesFrame expr).eval z (i,j)) = (expr i).eval h := by
  intro h fit
  let leaf := fun i => ((expr i).frame w).subst (Frame.initial (pin (d := d) (k := k)))
  have get := (Crossing.exists_parallelFrames (out := fun _ : Fin (2^d) => Fin w) leaf).choose_spec.2
  have hw (j) : (valuesFrame expr).eval z (i,j) = ((expr i).frame w).eval (fun r => z (pin r)) j := by
    rw [valuesFrame,Frame.select_eval,get]
    simp only [leaf,Frame.subst_eval]
    congr 1
    funext r
    exact Frame.initial_eval _ _ _
  simp only [hw]
  exact (expr i).frame_value w (fun r => z (pin r)) fit

noncomputable def pre (source : Frame σ (Columns p d k w E)) : Frame σ (Prepared p d k w E) :=
  (((sortedFrame p k w).subst (Frame.initial Sum.inl)).withInput).subst source

noncomputable def descRows (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) :
    Frame (Prepared p d k w E) (Stable.Input d k w) :=
  (valuesFrame expr).withInput.select fun r => r.2.elim
    (fun j => .inl (.inl (.inr (.inl (r.1,j))))) (fun j => .inr (r.1,j))

/-- Global output order consists of the two public word banks, then the two chunk
descriptor banks. Each pair holds sorted payload and inverse position. -/
abbrev Total (p d : ℕ) := (2^p+2^p)+(2^d+2^d)

/-- Fixed joint frame. The public word sort is evaluated once, before any chunk
address is formed. Its payload and both banks of marker positions survive. -/
noncomputable def joint (source : Frame σ (Columns p d k w E))
    (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) : Frame σ (Outputs (Total p d) w) :=
  let second := (sortedFrame d k w).subst (descRows expr)
  let read (i : Outputs (Total p d) w) : Prepared p d k w E ⊕ (Bank d × Fin w) :=
    i.elim (fun r => (finSumFinEquiv.symm r.1).elim
      (fun j => .inl (.inr (finSumFinEquiv.symm j,r.2))) (fun j => .inr (finSumFinEquiv.symm j,r.2)))
      (fun _ => .inl (.inl (.inr (.inr (.inr ())))))
  (second.withInput.select read).subst (pre source)

/-- Two Batcher frames and one arithmetic expression of constant size per
descriptor word suffice. All incoming geometry gates are charged exactly once. -/
theorem joint_size (source : Frame σ (Columns p d k w E))
    (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) :
    (joint source expr).size ≤ source.size + (sortedFrame p k w).size + (sortedFrame d k w).size +
      1 + (∑ i, (expr i).nodes)*(100*(w+1)^2) := by
  have hs := valuesFrame_size (k := k) (w := w) expr
  simp only [joint,Frame.subst_size,Frame.select_size,Frame.withInput_size,pre,
    Frame.initial_size,zero_add,descRows]
  omega

/-- Public operand values and actual returned rank words of the first sort. -/
def operands (up : Columns p d k w E → Bool) (π : Equiv.Perm (Fin (2^p))) :
    E ⊕ Fin (2^p) → ℕ :=
  Sum.elim (fun e => value fun j => up (.inr (.inr (.inl (e,j))))) (fun i => (π.symm i).val)

/-- Each bank is located at its static offset in the dense native output array. -/
def outputIndex (r : Bank p ⊕ Bank d) : Fin (Total p d) :=
  finSumFinEquiv (r.map finSumFinEquiv finSumFinEquiv)

private theorem pre_value (source : Frame σ (Columns p d k w E)) (x : σ → Bool) (pnt : Bank p × Fin w) :
    (pre source).eval x (.inr pnt) = (sortedFrame p k w).eval (fun i => source.eval x (.inl i)) pnt := by
  simp only [pre,Frame.subst_eval,Frame.withInput_eval_inr]
  congr 1
  funext i
  exact Frame.initial_eval _ _ _

private theorem pre_input (source : Frame σ (Columns p d k w E)) (x : σ → Bool) (pnt : Columns p d k w E) :
    (pre source).eval x (.inl pnt) = source.eval x pnt := by simp [pre]

/-- The retained validation wire belongs to the upstream geometry frame. -/
theorem joint_valid (source : Frame σ (Columns p d k w E))
    (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) (x : σ → Bool) :
    (joint source expr).eval x (.inr ()) = source.eval x (.inr (.inr (.inr ()))) := by
  simp [joint,pre_input]

private theorem joint_first (source : Frame σ (Columns p d k w E)) (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p)))
    (x : σ → Bool) (r : Bank p) (j : Fin w) :
    (joint source expr).eval x (.inl (outputIndex (.inl r),j)) =
      (sortedFrame p k w).eval (fun i => source.eval x (.inl i)) (r,j) := by
  simp [joint,outputIndex,pre_value]

theorem joint_second (source : Frame σ (Columns p d k w E)) (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p)))
    (x : σ → Bool) (r : Bank d) (j : Fin w) :
    (joint source expr).eval x (.inl (outputIndex (.inr r),j)) =
      (sortedFrame d k w).eval ((descRows expr).eval ((pre source).eval x)) (r,j) := by
  simp [joint,outputIndex]

/-- Both actual sorting permutations, payload banks and returned-position banks of
the single shared circuit. The descriptor values use the real first-sort positions. -/
theorem joint_values (source : Frame σ (Columns p d k w E))
    (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) (x : σ → Bool)
    (hp : 2^p ≤ 2^w) (hd : 2^d ≤ 2^w) :
    let up := source.eval x
    let raw := fun i => up (.inl i)
    let key := fun (i : Fin (2^d)) => value fun j => up (.inr (.inl (i,j)))
    let read := fun r => value fun j => (joint source expr).eval x (.inl (outputIndex r,j))
    ∃ π : Equiv.Perm (Fin (2^p)), Monotone (fun u => 2*Stable.key raw (π u)*2^p+(π u).val) ∧
      (∀ u, read (.inl (.inl u)) = Stable.weight raw (π u)) ∧
      (∀ u, read (.inl (.inr u)) = (π.symm u).val) ∧
      ((∀ i, (expr i).Fits w (operands up π)) → ∃ τ : Equiv.Perm (Fin (2^d)),
        Monotone (fun u => 2*key (τ u)*2^d+(τ u).val) ∧
        (∀ u, read (.inr (.inl u)) = (expr (τ u)).eval (operands up π)) ∧
        ∀ u, read (.inr (.inr u)) = (τ.symm u).val) := by
  intro up raw key read
  obtain ⟨π,rank,words,ranks⟩ := sortedFrame_values raw hp
  have first (r : Bank p) : read (.inl r) = value (fun j => (sortedFrame p k w).eval raw (r,j)) :=
    congrArg value (funext fun j => joint_first source expr x r j)
  refine ⟨π,rank,fun u => (first _).trans (words u),fun u => (first _).trans (ranks u),?_⟩
  intro fit
  let z := (pre source).eval x
  let input := (descRows expr).eval z
  have heq : (fun r => value fun j => z (pin (r,j))) = operands up π := by
    funext r
    cases r with
    | inl e => simp [pin,z,operands,pre_input,up]
    | inr i =>
      simp only [pin,Sum.elim_inr,z,pre_value,operands]
      exact ranks i
  have keys (i) : Stable.key input i = key i := by
    simp [Stable.key,input,descRows,z,pre_input,key,up]
  have nums (i) : Stable.weight input i = (expr i).eval (operands up π) := by
    have fit' := heq.symm ▸ fit i
    simpa [Stable.weight,input,descRows,heq] using valuesFrame_eval expr z i fit'
  obtain ⟨τ,order,word,rank'⟩ := sortedFrame_values input hd
  have second (r : Bank d) : read (.inr r) = value (fun j => (sortedFrame d k w).eval input (r,j)) :=
    congrArg value (funext fun j => joint_second source expr x r j)
  exact ⟨τ,by simpa only [keys] using order,fun u => (second _).trans ((word u).trans (nums _)),
    fun u => (second _).trans (rank' u)⟩

end CellPacketGeometry

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedTaskPackets
section
/-! # Typed packet rows from sorted descriptor markers and external bit banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM CellPacketGeometry
open scoped Classical

variable {Site : Type} (l : Layout) (mem : ℕ → ℕ) (p : ℕ → CellPacket.Placed Site)

/-- The current placed cell with the actual runtime addresses used by the task builder.
The public compact rows and original private box sources retain the geometry sort's order. -/
def Layout.atCell (c : ℕ) : CellPacket.Placed Site :=
  { p c with
    descriptorBase := l.sorted+mem (l.sorted+l.padded+c)+1
    externalBase := mem (l.banks+2*c+1)
    scratchBase := l.scratch+l.scratchStride*c
    burstBase := l.bursts+l.burstStride*c }

/-- The seven-word initializer task of one compact local row. -/
noncomputable def Layout.task (j : ℕ) : TypedBatch.Task :=
  let c := globalCell l mem j
  ⟨(l.atCell mem p c).task,l.call c⟩

/-- The returned sorted interval contains exactly the three words per placed chunk.
The supplied bit extent is the canonical wire extent plus the actual use/count tail. -/
structure Layout.Contents : Prop where
  /-- Stable marker order also holds for a cell with an empty section. -/
  order : ∀ c < l.cells, mem (l.sorted+l.padded+c) < mem (l.sorted+l.padded+(l.stops+c))
  /-- The exact true descriptor section length. -/
  chunks : ∀ c < l.cells, mem (l.sorted+l.padded+(l.stops+c))-mem (l.sorted+l.padded+c)-1 =
    3*(p c).task.chunks.length
  /-- The actual contiguous supplied bank, with its optional real tail and no reserved gap bits. -/
  external : ∀ c < l.cells, mem (l.offsets+2*l.cables+c)+mem (l.tails+c)=(p c).external.length

/-- The real inverse-sort section range supplies the chunk count used by the task builder. -/
theorem Layout.Contents.from_sections {b : ℕ} (pad : l.padded=2^b)
    (lo hi : Fin l.cells → Fin (2^b)) (ls : ∀ c, (lo c).val=c.val) (hs : ∀ c, (hi c).val=l.stops+c.val)
    (rank : ∀ c, mem (l.sorted+(2^b+(lo c).val)) < mem (l.sorted+(2^b+(hi c).val)))
    (span : ∀ c, (sectionRange mem l.sorted (lo c) (hi c)).2=3*(p c.val).task.chunks.length)
    (external : ∀ c < l.cells, mem (l.offsets+2*l.cables+c)+mem (l.tails+c)=(p c).external.length) :
    l.Contents mem p := by
  refine ⟨fun c hc => ?_,fun c hc => ?_,external⟩
  · simpa [ls,hs,pad,Nat.add_assoc] using rank ⟨c,hc⟩
  · simpa [sectionRange,ls,hs,pad,Nat.add_assoc] using span ⟨c,hc⟩

/-- Seven natural operand words of a typed task row in its native ABI order. -/
def parameters (t : TypedBatch.Task) : List ℕ :=
  [t.cell.descriptorBase,t.cell.descriptorBase+3*t.cell.chunks.length,t.cell.externalBase,t.cell.external.length,
    t.cell.scratchBase,t.cell.burstBase,t.callRow]

private theorem row_parameters (ok : l.Contents mem p) {c : ℕ} (hc : c < l.cells) :
    l.row mem c = parameters ⟨(l.atCell mem p c).task,l.call c⟩ := by
  have span := ok.chunks c hc
  have ord := ok.order c hc
  have ext := ok.external c hc
  have stop : l.sorted+mem (l.sorted+l.padded+(l.stops+c)) =
      l.sorted+mem (l.sorted+l.padded+c)+1+3*(p c).task.chunks.length := by omega
  simp only [Layout.row,parameters,Layout.atCell,CellPacket.Placed.task,stop,ext]
  rfl

/-- Every scalar frame input preceding the published task count survives the producer. -/
theorem Layout.published_field {w : ℕ} (room : l.Room mem w) {k : ℕ} (hn : k ≠ 90)
    (hc : k < 112) : l.published mem (l.frame+k)=mem (l.frame+k) := by
  rw [Layout.published,Function.update_of_ne (by omega : l.frame+k ≠ l.frame+90)]
  apply l.image_outside mem _ le_rfl
  have := room.outputs
  rintro (ha|⟨c,_,ha⟩|ha)
  · omega
  · unfold Layout.call at ha; omega
  · omega

/-- The owner in each global call row is the actual loaded placement owner. -/
theorem Layout.published_owner {w : ℕ} (room : l.Room mem w) {c : ℕ} (hc : c < l.cells) :
    l.published mem (l.call c)=l.owner mem c := by
  have := room.outputs.1
  rw [Layout.published,Function.update_of_ne (by unfold Layout.call; omega : l.call c ≠ l.frame+90)]
  exact l.image_owner mem room hc le_rfl

/-- Any actual typed initializer with these seven scalar fields receives the emitted row. -/
theorem stored_parameters {w : ℕ} (room : l.Room mem w) (after : Memory w)
    (hafter : readings after=l.published mem) {j : ℕ} (hj : j < l.before mem l.cells)
    (t : TypedBatch.Task) (hs : l.row mem (globalCell l mem j)=parameters t) :
    t.Stored after l.tasks j := by
  let c := globalCell l mem j
  obtain ⟨hc,ho,hj'⟩ := global_spec l mem hj
  have fields (b : Fin 7) :
      readings after (l.tasks+7*j+b.val) = (parameters t)[b.val]'(by exact b.isLt) := by
    have hword := l.image_word mem room hc le_rfl ho b
    have ha : l.tasks+7*j+b.val ≠ l.frame+90 := by have := room.outputs.2; omega
    rw [hafter,Layout.published,Function.update_of_ne ha,← hj']
    rw [hword]
    exact List.getElem_of_eq hs (by exact b.isLt)
  have a := fields 0
  have b := fields 1
  have c := fields 2
  have d := fields 3
  have e := fields 4
  have f := fields 5
  have g := fields 6
  simp (config := {decide:=true}) only [Fin.val_zero,Nat.add_zero,parameters,readings,List.getElem_cons_zero] at a
  exact ⟨a,b,c,d,e,f,g⟩

/-- Every word of a genuine placed typed row was stored by the native producer. -/
theorem stored {w : ℕ} (room : l.Room mem w) (ok : l.Contents mem p) (after : Memory w)
    (hafter : readings after=l.published mem) {j : ℕ} (hj : j < l.before mem l.cells) :
    (l.task mem p j).Stored after l.tasks j :=
  stored_parameters l mem room after hafter hj _ (row_parameters l mem p ok (global_spec l mem hj).1)

/-- The three global dispatch fields are preserved after building the compact local tasks. -/
theorem dispatch_frame {w : ℕ} (pub : Arg → Word w) (after : Memory w)
    (hp : (pub 0).val=l.frame) (fields : l.Fields mem) (room : l.Room mem w)
    (hafter : readings after=l.published mem) :
    CellDispatch.Frame.ofMemory pub after = ⟨l.team,l.calls,l.cells⟩ := by
  have keep (k : ℕ) (hk : k < 90) : readings after (l.frame+k)=mem (l.frame+k) := by
    rw [hafter,l.published_field mem room (by omega) (by omega)]
  unfold CellDispatch.Frame.ofMemory
  rw [hp]
  congr 1
  · simpa only [readings,Nat.add_zero] using (keep 0 (by decide)).trans fields.outer.1
  · exact (keep 14 (by decide)).trans fields.outer.2.2.1
  · exact (keep 15 (by decide)).trans fields.outer.2.2.2.1

/-- The owner-indexed dispatch condition is discharged for all globally owned cells by
the true row-to-cell bijection. Only the numeric burst cap remains as a parameter. -/
theorem placedRows {w n : ℕ} (pub : Arg → Word w) (after : Memory w)
    (hp : (pub 0).val=l.frame) (fields : l.Fields mem) (room : l.Room mem w)
    (hafter : readings after=l.published mem)
    (cap : ∀ j < l.before mem l.cells, ((l.task mem p j).cell.burst w).length ≤ TeamScales.width n (1/2)) :
    TypedBatch.PlacedRows pub after (l.task mem p) (l.before mem l.cells) n
      (fun c => TypedBatch.cellInput (l.atCell mem p c)) := by
  apply TypedBatch.PlacedRows.of_placed (l.atCell mem p) _ cap
  rw [dispatch_frame l mem pub after hp fields room hafter]
  intro c hc own
  have ha : (CellDispatch.Frame.mk l.team l.calls l.cells).address c=l.call c := by
    simp [CellDispatch.Frame.address,Layout.call,Nat.add_comm,Nat.mul_comm]
  change readings after ((CellDispatch.Frame.mk l.team l.calls l.cells).address c)=l.team at own
  rw [ha,hafter,l.published_owner mem room hc] at own
  refine ⟨l.before mem c,l.before_strict mem hc own,?_⟩
  simp only [Layout.task,global_at l mem hc own,ha,and_self]

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedTaskAllocation
section
/-! # Allocated scratch, burst and source intervals of the owned task scan

Scratch and burst addresses use fixed strides indexed by the original global
cell. Only the live spans are written. The proofs also apply to a packet whose
reserved descriptor rows are updated by the supplemental sidecar prepass.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM CellDispatch

variable (l : Layout) (mem : ℕ → ℕ)

/-- The order of the compact local table is strictly increasing in the global cell ID. -/
theorem global_strict {i j : ℕ} (ij : i < j) (hj : j < l.before mem l.cells) :
    globalCell l mem i < globalCell l mem j := by
  obtain ⟨_,oi,bi⟩ := global_spec l mem (ij.trans hj)
  obtain ⟨_,oj,bj⟩ := global_spec l mem hj
  by_contra! h
  rcases h.eq_or_lt with eqn|lt
  · rw [eqn] at bj; omega
  · have := l.before_strict mem lt oj; omega

/-- An actual read-only source lies before the scratch arena and outside the call table. -/
structure Layout.SourceRange (base len : ℕ) : Prop where
  /-- End of the supplied input. -/
  end_le : base+len ≤ l.scratch
  /-- This source cannot coincide with a call's published pointer or count. -/
  calls : base+len ≤ l.calls ∨ l.calls+3*l.cells ≤ base

/-- Scalar allocation bounds sufficient for all tasks in their actual ownership order. -/
structure Layout.Arenas (w : ℕ) (tasks : ℕ → TypedBatch.Task) : Prop where
  /-- The global owner table fits below the first scratch word. -/
  calls : l.calls+3*l.cells ≤ l.scratch
  /-- The compact task headers fit below the first scratch word. -/
  table : l.tasks+7*l.cells ≤ l.scratch
  /-- All allocated scratch windows end before the retained bursts. -/
  scratch : l.scratch+l.scratchStride*l.cells ≤ l.bursts
  /-- The seven scalar words retain the allocated starts, including after a supplemental update. -/
  starts : ∀ j < l.before mem l.cells,
    (tasks j).callRow=l.call (globalCell l mem j) ∧
    (tasks j).cell.scratchBase=l.scratch+l.scratchStride*globalCell l mem j ∧
    (tasks j).cell.burstBase=l.bursts+l.burstStride*globalCell l mem j
  /-- Every descriptor range used by a real task. -/
  descriptors : ∀ j < l.before mem l.cells, l.SourceRange (tasks j).cell.descriptorBase (3*(tasks j).cell.chunks.length)
  /-- Every actual external input span, including its compact report/use suffix. -/
  external : ∀ j < l.before mem l.cells, l.SourceRange (tasks j).cell.externalBase (tasks j).cell.external.length
  /-- Actual public and private chunk source ranges. -/
  chunks : ∀ j < l.before mem l.cells, ∀ chunk ∈ (tasks j).cell.chunks,
    chunk.endSource ≤ l.scratch ∧ (chunk.endSource ≤ l.calls ∨ l.calls+3*l.cells ≤ chunk.base)
  /-- A sparse task writes only its actual bit length and actual packed word length. -/
  widths : ∀ j < l.before mem l.cells,
    (tasks j).cell.payload.length ≤ l.scratchStride ∧ ((tasks j).cell.burst w).length ≤ l.burstStride

variable {w : ℕ} {tasks : ℕ → TypedBatch.Task} (room : l.Room mem w) (ar : l.Arenas mem w tasks)

include ar in
/-- A source address below scratch and outside the call table survives every task. -/
theorem below {i a : ℕ} (hi : i < l.before mem l.cells) (ha : a < l.scratch)
    (call : a < l.calls ∨ l.calls+3*l.cells ≤ a) : (tasks i).Outside w a := by
  obtain ⟨cr,sr,br⟩ := ar.starts i hi
  have hc := (global_spec l mem hi).1
  have := ar.scratch
  simp only [TypedBatch.Task.Outside,cr,sr,br,Layout.call]
  rcases call with h|h <;> exact ⟨Or.inl (by omega),Or.inl (by omega),by omega,by omega⟩

include ar room

/-- All reads of a later task survive every earlier packet, and all earlier published
output words survive every later task. No copies of unused stride cells are required. -/
theorem allocated : TypedBatch.Allocated w l.tasks (l.before mem l.cells) tasks := by
  have total := l.before_le mem l.cells
  constructor
  · intro i j hij hj a ha
    have hi := hij.trans hj
    rcases ha with h|h|h|⟨u,hu,h⟩
    · apply below l mem ar hi (by have := ar.table; omega)
      rcases room.ownerTasks with z|z
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    · have src := ar.descriptors j hj
      apply below l mem ar hi (by have := src.end_le; omega)
      rcases src.calls with z|z <;> omega
    · have src := ar.external j hj
      apply below l mem ar hi (by have := src.end_le; omega)
      rcases src.calls with z|z <;> omega
    · obtain ⟨end',apart⟩ := ar.chunks j hj u hu
      apply below l mem ar hi (by omega)
      rcases apart with z|z <;> omega
  · intro i hi k hk
    obtain ⟨cr,_,br⟩ := ar.starts i hi
    have hc := (global_spec l mem hi).1
    have := ar.calls; have := ar.scratch
    rw [cr,br,Layout.call]
    omega
  · intro i j hij hj a ha
    obtain ⟨ci,si,bi⟩ := ar.starts i (hij.trans hj)
    obtain ⟨cj,sj,bj⟩ := ar.starts j hj
    have ord := global_strict l mem hij hj
    have ciFit := (global_spec l mem (hij.trans hj)).1
    have cjFit := (global_spec l mem hj).1
    have wi := (ar.widths i (hij.trans hj)).2
    have wj := (ar.widths j hj).1
    have sjFit := Nat.mul_le_mul_left l.scratchStride (show globalCell l mem j+1 ≤ l.cells from cjFit)
    have ordered := Nat.mul_le_mul_left l.burstStride (show globalCell l mem i+1 ≤ globalCell l mem j from ord)
    simp only [Nat.mul_succ] at sjFit ordered
    have := ar.scratch; have := ar.calls
    simp only [bi,ci,Layout.call] at ha
    simp only [TypedBatch.Task.Outside,sj,bj,cj,Layout.call]
    rcases ha with h|h|h
    · exact ⟨Or.inr (by omega),Or.inl (by omega),by omega,by omega⟩
    · exact ⟨Or.inl (by omega),Or.inl (by omega),by omega,by omega⟩
    · exact ⟨Or.inl (by omega),Or.inl (by omega),by omega,by omega⟩

/-- Each native initializer obeys its local memory room conditions. -/
theorem task_room {i : ℕ} (hi : i < l.before mem l.cells) : (tasks i).cell.Room w := by
  have hc := (global_spec l mem hi).1
  obtain ⟨_,sr,br⟩ := ar.starts i hi
  obtain ⟨hp,hb⟩ := ar.widths i hi
  have ext := (ar.external i hi).end_le
  have desc := (ar.descriptors i hi).end_le
  have sFit := Nat.mul_le_mul_left l.scratchStride (show globalCell l mem i+1 ≤ l.cells from hc)
  have bFit := Nat.mul_le_mul_left l.burstStride (show globalCell l mem i+1 ≤ l.cells from hc)
  simp only [Nat.mul_succ] at sFit bFit
  have := ar.scratch; have := room.scratch; have := room.bursts
  refine ⟨?_,fun u hu => (ar.chunks i hi u hu).1.trans (by rw [sr]; omega),desc.trans (by rw [sr]; omega),
    Or.inl (ext.trans (by rw [sr]; omega)),Or.inl (by rw [sr,br]; omega),by omega,by rw [sr]; omega,
    by rw [br]; omega,by omega⟩
  by_contra! hn; have hw := Nat.eq_zero_of_le_zero hn; subst w
  have := room.frame
  norm_num at this

/-- Private packet preparation preserves all dispatch fields and every global owner word. -/
theorem control {pub : Arg → Word w} {after : Memory w} (hp : (pub 0).val=l.frame)
    (f : CellDispatch.Frame.ofMemory pub after=⟨l.team,l.calls,l.cells⟩) :
    TypedBatch.ControlLayout pub after tasks (l.before mem l.cells) := by
  constructor
  · intro j hj k hk
    have small : k < 112 := by simp at hk; omega
    have := room.outputs.1
    apply below l mem ar hj (by rw [hp]; have := ar.calls; omega) (Or.inl (by rw [hp]; omega))
  · intro j hj i hi
    rw [f] at hi ⊢
    obtain ⟨cj,sj,bj⟩ := ar.starts j hj
    have hc := (global_spec l mem hj).1
    have := ar.calls; have := ar.scratch
    change i < l.cells at hi
    simp only [CellDispatch.Frame.address,TypedBatch.Task.Outside,sj,bj,cj,Layout.call]
    refine ⟨Or.inl (by omega),Or.inl (by omega),?_,?_⟩ <;> omega

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedTaskSupplement
section
/-! # Owned task rows for the actual sidecar-augmented private directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM CellSparse CellPacket CompactMachine

variable {Site : Type} (l : Layout) (mem : ℕ → ℕ) (p : ℕ → Placed Site)
variable (supp : ℕ → Supplement.Layout) (geom : ℕ → ℕ) (extra : ℕ → List Record)

/-- The actual typed task, after the four reserved descriptors have been patched. -/
noncomputable def augmented (j : ℕ) : TypedBatch.Task :=
  let c := globalCell l mem j
  ⟨Supplement.task (supp c) (l.atCell mem p c) (geom c) (extra c),l.call c⟩

/-- The private macro input includes exactly the genuine supplemental row list. -/
def augmentedInput (c : ℕ) : CellInput :=
  let q := l.atCell mem p c
  ⟨{q.directory with records := q.rows++extra c},q.privateWires,q.external⟩

theorem supplemented_length (q : Placed Site) (a : Supplement.Layout) (g : ℕ) (xs : List Record) :
    (Supplement.task a q g xs).chunks.length=q.parts.length+3 := by
  simp only [Supplement.task,List.length_append,Supplement.prefixChunks,Packet.Source.chunks_length,
    Supplement.prefixParts,Supplement.tailChunks,List.length_cons,List.length_map,List.length_nil,Placed.parts,
    Packet.Source.plan,List.length_append]

/-- The actual native seven-word task already has the right descriptor range for
the patched packet. The reserve is three descriptors beyond the ordinary plan. -/
theorem augmented_stored {w : ℕ} (room : l.Room mem w) (after : Memory w) (hout : readings after=l.published mem)
    {j : ℕ} (hj : j < l.before mem l.cells) :
    let c := globalCell l mem j
    mem (l.sorted+l.padded+c) < mem (l.sorted+l.padded+(l.stops+c)) →
    mem (l.sorted+l.padded+(l.stops+c))-mem (l.sorted+l.padded+c)-1 = 3*((p c).parts.length+3) →
    mem (l.offsets+2*l.cables+c)+mem (l.tails+c)=(p c).external.length →
    (augmented l mem p supp geom extra j).Stored after l.tasks j := by
  intro c ord len ext
  apply stored_parameters l mem room after hout hj
  have end' : l.sorted+mem (l.sorted+l.padded+(l.stops+c)) =
      l.sorted+mem (l.sorted+l.padded+c)+1+3*((p c).parts.length+3) := by omega
  change l.row mem c=parameters ⟨Supplement.task (supp c) (l.atCell mem p c) (geom c) (extra c),l.call c⟩
  simp only [Layout.row,parameters,end',ext]
  rw [supplemented_length]
  rfl

/-- After the genuine prepass each owned global call points to the packet for its
augmented directory. Argument shape and its equality with the typed generator input
come from the physical supplemental chunk construction. -/
theorem augmented_placedRows {w n : ℕ} (pub : Arg → Word w) (after : Memory w)
    (hf : CellDispatch.Frame.ofMemory pub after=⟨l.team,l.calls,l.cells⟩)
    (owners : ∀ c < l.cells, readings after (l.call c)=l.owner mem c)
    (cap : ∀ j < l.before mem l.cells, ((augmented l mem p supp geom extra j).cell.burst w).length ≤ TeamScales.width n (1/2)) :
    TypedBatch.PlacedRows pub after (augmented l mem p supp geom extra) (l.before mem l.cells) n
      (augmentedInput l mem p extra) := by
  refine ⟨?_,cap⟩
  rw [hf]
  intro c hc own
  have ha : (CellDispatch.Frame.mk l.team l.calls l.cells).address c=l.call c := by
    simp [CellDispatch.Frame.address,Layout.call,Nat.add_comm,Nat.mul_comm]
  change readings after ((CellDispatch.Frame.mk l.team l.calls l.cells).address c)=l.team at own
  rw [ha,owners c hc] at own
  refine ⟨l.before mem c,l.before_strict mem hc own,?_⟩
  simp only [augmented,global_at l mem hc own,ha,true_and,augmentedInput]
  exact Supplement.payload_eq (supp c) _ (geom c) (extra c)

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedTaskWindows
section
/-! # Explicit length-only allocation of the task producer's output windows

Given a common ceiling on all inputs, use consecutive arenas for the global
three-word calls, compact seven-word task table, unpacked scratch, and retained
bursts. The choice depends on the public dimensions and the worst-case sizes.
Only populated words count toward the execution budget.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM

/-- Place all task-produced outputs after the last input address. -/
def Layout.windows (l : Layout) (limit scratchWidth burstWidth : ℕ) : Layout :=
  { l with
    calls := limit
    tasks := limit+3*l.cells
    scratch := limit+3*l.cells+7*l.cells
    bursts := limit+3*l.cells+7*l.cells+scratchWidth*l.cells
    scratchStride := scratchWidth
    burstStride := burstWidth }

/-- End of the final length-only arena. -/
def Layout.windowsEnd (l : Layout) (limit scratchWidth burstWidth : ℕ) : ℕ :=
  limit+3*l.cells+7*l.cells+scratchWidth*l.cells+burstWidth*l.cells

/-- All read-only geometry, compact extent and header addresses lie in the lower input area. -/
structure Layout.InputBounds (l : Layout) (mem : ℕ → ℕ) (limit : ℕ) : Prop where
  /-- The machine frame and the entire 28-word allocation header fit below the ceiling. -/
  frames : l.frame+112 ≤ limit ∧ l.control+28 ≤ limit
  /-- Actual data arrays fit below the ceiling, and do not use the mutable count word of the frame. -/
  arrays : l.banks+2*l.cells ≤ limit ∧ l.offsets+2*l.cables+l.cells ≤ limit ∧
    l.tails+l.cells ≤ limit ∧ l.sorted+2*l.padded ≤ limit
  /-- The physical arrays begin after the machine frame. -/
  afterFrame : l.frame+112 ≤ l.banks ∧ l.frame+112 ≤ l.offsets ∧ l.frame+112 ≤ l.tails ∧ l.frame+112 ≤ l.sorted
  /-- True first and stop markers are within the returned inverse sort. -/
  markers : l.cells ≤ l.stops ∧ l.stops+l.cells ≤ l.padded
  /-- Physical permutation ranks are bounded by the padded descriptor sort. -/
  ranks : ∀ c < l.cells, mem (l.sorted+l.padded+c) < l.padded ∧
    mem (l.sorted+l.padded+(l.stops+c)) < l.padded
  /-- The transmitted canonical inputs and measured report bits fit the same ceiling. -/
  extents : ∀ c < l.cells, l.owner mem c=l.team → mem (l.offsets+2*l.cables+c)+mem (l.tails+c) ≤ limit

/-- The explicit allocation satisfies every address calculation and memory separation
condition of the real native task producer. -/
theorem windows_room (l : Layout) (mem : ℕ → ℕ) (limit sw bw w : ℕ)
    (h : l.InputBounds mem limit) (word : l.windowsEnd limit sw bw < 2^w) :
    (l.windows limit sw bw).Room mem w := by
  let q := l.windows limit sw bw
  have e := h.extents
  obtain ⟨ff,fc⟩ := h.frames
  obtain ⟨ab,ae,at',as'⟩ := h.arrays
  unfold Layout.windowsEnd at word
  refine ⟨by dsimp [Layout.windows]; omega,by dsimp [Layout.windows]; omega,
    by dsimp [Layout.windows]; omega,by dsimp [Layout.windows]; omega,by dsimp [Layout.windows]; omega,
    by dsimp [Layout.windows]; omega,fun c hc own => (e c hc own).trans_lt (by omega),by dsimp [Layout.windows]; omega,
    by dsimp [Layout.windows]; omega,h.markers,h.ranks,by dsimp [Layout.windows]; omega,
    by dsimp [Layout.windows]; omega,?_,by dsimp [Layout.windows]; omega,by dsimp [Layout.windows]; omega⟩
  intro c hc a ha
  change c < l.cells at hc
  change l.inputAt c a at ha
  obtain ⟨lb,le,lt',ls⟩ := h.afterFrame
  have below : a < limit ∧ l.frame+90 < a := by
    rcases ha with h1|h1|h1|h1|h1|h1 <;> subst a <;> have := h.markers <;> omega
  change ¬((limit+3*l.cells ≤ a ∧ a < (limit+3*l.cells)+7*l.cells) ∨
    (∃ v < l.cells, a=limit+3*v) ∨ a=l.frame+90)
  rintro (ht|⟨v,hv,ha⟩|ha) <;> omega

/-- Within the explicit length-only windows the initializer fits, including arbitrary
true supplemental chunks, whenever each live source lies in the input area and its
actual output sizes obey the public stride bounds. -/
theorem windows_arenas (l : Layout) (mem : ℕ → ℕ) (limit sw bw w : ℕ) (tasks : ℕ → TypedBatch.Task)
    (starts : ∀ j < l.before mem l.cells,
      let c := globalCell l mem j
      (tasks j).callRow=limit+3*c ∧ (tasks j).cell.scratchBase=limit+3*l.cells+7*l.cells+sw*c ∧
      (tasks j).cell.burstBase=limit+3*l.cells+7*l.cells+sw*l.cells+bw*c)
    (desc : ∀ j < l.before mem l.cells, (tasks j).cell.descriptorBase+3*(tasks j).cell.chunks.length ≤ limit)
    (ext : ∀ j < l.before mem l.cells, (tasks j).cell.externalBase+(tasks j).cell.external.length ≤ limit)
    (src : ∀ j < l.before mem l.cells, ∀ u ∈ (tasks j).cell.chunks, u.endSource ≤ limit)
    (size : ∀ j < l.before mem l.cells, (tasks j).cell.payload.length ≤ sw ∧
      ((tasks j).cell.burst w).length ≤ bw) :
    (l.windows limit sw bw).Arenas mem w tasks := by
  let q := l.windows limit sw bw
  have before (i : ℕ) : q.before mem i=l.before mem i := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Layout.before,ih]; rfl
  have total : q.before mem q.cells=l.before mem l.cells := before l.cells
  have order (j : ℕ) (hj : j < l.before mem l.cells) : globalCell q mem j=globalCell l mem j := by
    obtain ⟨hc,own,rk⟩ := global_spec l mem hj
    have h := global_at q mem (c := globalCell l mem j) hc own
    rw [before,rk] at h
    exact h
  refine ⟨by dsimp [Layout.windows]; omega,by dsimp [Layout.windows]; omega,le_rfl,?_,?_,?_,?_,fun j hj => size j (total ▸ hj)⟩
  · intro j hj
    change _ = q.call (globalCell q mem j) ∧ _ = q.scratch+q.scratchStride*globalCell q mem j ∧
      _=q.bursts+q.burstStride*globalCell q mem j
    rw [order j (total ▸ hj)]
    exact starts j (total ▸ hj)
  · intro j hj; have d := desc j (total ▸ hj)
    exact ⟨d.trans (by dsimp [Layout.windows]; omega),Or.inl d⟩
  · intro j hj; have d := ext j (total ▸ hj)
    exact ⟨d.trans (by dsimp [Layout.windows]; omega),Or.inl d⟩
  · intro j hj u hu; have d := src j (total ▸ hj) u hu
    exact ⟨d.trans (by dsimp [Layout.windows]; omega),Or.inl d⟩

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAFiniteScalarMemory
section
/-! # Live scalar suffixes after signed packet construction

All task headers, exterior words and tail widths precede the reusable scratch
arena. The signed validators publish only to their own argument fields.
The subsequent finite-field suffix packs therefore recover the actual claims
of each checked cell from the same shared memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FiniteScalarBatch

open VPVNP.BurstRAM Packing.Directory.ISA TypedTaskBuilder

variable {w : ℕ}

/-- A scalar pack does not touch an address below every task's scratch interval. -/
theorem written_below (m : Memory w) (rows : ℕ → Row) (i a : ℕ)
    (below : ∀ k < i, a < (rows k).task.cell.scratchBase) : written m rows i a = m a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [written,Row.image,putWords_outside _ _ _ _ (.inl (below i (Nat.lt_succ_self _)))]
    exact ih (fun j h => below j (Nat.lt_succ_of_lt h))

/-- Reusing a signed task's scratch arena leaves enough words to pack its checked
tail. This also holds for a cell with zero report bits. -/
theorem Row.pack_le (r : Row) (hw : 2 ≤ w) (bank : r.task.cell.external=r.supplied++r.claims) :
    (r.words w).length ≤ r.task.cell.payload.length := by
  rw [Row.words,CompactFrame.length_pack,←CompactFrame.wordCount,CompactFrame.wordCount_terminator (by omega)]
  have div : (2*r.claims.length)/w ≤ r.claims.length := by
    calc _ ≤ (w*r.claims.length)/w := Nat.div_le_div_right (Nat.mul_le_mul_right _ hw)
         _ = _ := Nat.mul_div_cancel_left _ (by omega)
  simp only [CellPacket.Task.payload,CellPacket.envelope,RationalHitting.StackLanguage.codeWord_length,bank,List.length_append]
  omega

variable (l : Layout) (publicMem : ℕ → ℕ) (rows : ℕ → Row)

/-- The exterior inputs, actual counts, and native task rows survive the complete
signed preparation and all earlier scalar scratch stores. -/
theorem live {original : Memory w} (room : l.Room publicMem w) (ar : l.Arenas publicMem w (fun j => (rows j).task))
    (tailRange : l.SourceRange l.tails l.cells)
    (ids : ∀ i < l.before publicMem l.cells, (rows i).cell=globalCell l publicMem i)
    (stored : ∀ i < l.before publicMem l.cells, (rows i).task.Stored original l.tasks i)
    (data : ∀ i < l.before publicMem l.cells, (rows i).task.cell.Stored original)
    (bank : ∀ i < l.before publicMem l.cells, (rows i).task.cell.external=(rows i).supplied++(rows i).claims)
    (tail : ∀ i < l.before publicMem l.cells, (original (l.tails+(rows i).cell)).val=(rows i).claims.length) :
    let count := l.before publicMem l.cells
    let after := TypedBatch.written original (fun j => (rows j).task) count
    ∀ i < count, Stored (rows i) (written after rows i) l.tasks l.calls l.tails i ∧ Fits (rows i) w l.tails := by
  intro count after i hi
  let r := rows i
  have global : r.cell < l.cells := by rw [show r.cell = _ from ids i hi]; exact (global_spec l publicMem hi).1
  have count_le : count ≤ l.cells := l.before_le publicMem l.cells
  have keep (a : ℕ) (below : a < l.scratch) (apart : a < l.calls ∨ l.calls+3*l.cells ≤ a) :
      written after rows i a = original a := by
    rw [written_below after rows i a (fun j hj => by
      have sr := (ar.starts j (hj.trans hi)).2.1
      change (rows j).task.cell.scratchBase = _ at sr
      omega)]
    exact TypedBatch.preserve original (fun j => (rows j).task) (i:=0) (Nat.zero_le _) a
      (fun j _ hj => TypedTaskBuilder.below l publicMem ar hj below apart)
  have header (k : ℕ) (hk : k < 7) : written after rows i (l.tasks+7*i+k)=original (l.tasks+7*i+k) := by
    apply keep
    · have h := ar.table; omega
    · rcases room.ownerTasks with z|z <;> omega
  have ext := ar.external i hi
  change l.SourceRange r.task.cell.externalBase r.task.cell.external.length at ext
  have len := congrArg List.length (bank i hi)
  change r.task.cell.external.length = (r.supplied++r.claims).length at len
  rw [List.length_append] at len
  have cellRoom := task_room l publicMem room ar hi
  change r.task.cell.Room w at cellRoom
  have st := stored i hi
  change r.task.Stored original l.tasks i at st
  have tbase := (ar.starts i hi).2.1
  change r.task.cell.scratchBase = _ at tbase
  have hw : 2 ≤ w := by
    by_contra! h
    have hf := room.frame
    have p := Nat.pow_le_pow_right (show 0 < 2 by decide) (show w ≤ 1 by omega)
    norm_num at p
    omega
  have q := r.pack_le hw (bank i hi)
  change Stored r (written after rows i) l.tasks l.calls l.tails i ∧ Fits r w l.tails
  constructor
  · constructor
    · unfold TypedBatch.Task.Stored at st ⊢
      simp only [show written after rows i (l.tasks+7*i) = original (l.tasks+7*i) from header 0 (by decide),
        header 1 (by decide),header 2 (by decide),header 3 (by decide),header 4 (by decide),
        header 5 (by decide),header 6 (by decide)]
      exact st
    · exact (ar.starts i hi).1.trans (congrArg (l.call ·) (ids i hi).symm)
    · rw [keep _ (by have := tailRange.end_le; omega) (by rcases tailRange.calls with h|h <;> omega)]
      exact tail i hi
    · exact bank i hi
    · have bits := r.source original (bank i hi) (data i hi).external
      intro k hk
      have small := ext.end_le
      change (written after rows i (r.task.cell.externalBase+r.supplied.length+k)).val = _
      rw [keep _ (by omega) (by rcases ext.calls with h|h <;> omega)]
      exact bits _ hk
  · have sFit := cellRoom.sourceFit
    have dst := cellRoom.scratchFit
    have extEnd := ext.end_le
    refine ⟨by have := room.tails; omega,?_,?_,?_,?_,?_⟩
    · change r.task.cell.externalBase+r.supplied.length < 2^w; omega
    · change r.task.cell.externalBase+r.supplied.length+r.claims.length ≤ 2^w; omega
    · exact (Nat.add_le_add_left q _).trans dst.le
    · omega
    · left; change r.task.cell.externalBase+r.supplied.length+r.claims.length ≤ r.task.cell.scratchBase; omega

end RoutingISA.FiniteScalarBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAFiniteScalarPrepared
section
/-! # Finite-field suffix execution in the actual validator output memory

Only live header words, the preceding signed tasks' original source data and
the ordinary arena layout are needed. The second call at each cell uses at most
the first call's word budget and adds linear work in the actual reported bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FiniteScalarBatch

open VPVNP.BurstRAM TypedTaskBuilder FiniteScalarRounds FiniteScalarLibrary

/-- The second burst is at most the first cell-validator burst, even on an empty tail. -/
theorem Row.burst_le {w : ℕ} (r : Row) (hw : 0 < w) (bank : r.task.cell.external=r.supplied++r.claims) :
    (r.words w).length ≤ (r.task.cell.burst w).length := by
  have len (xs : List Bool) : (CompactFrame.pack w xs).length = (2*xs.length)/w+1 := by
    rw [CompactFrame.length_pack,← CompactFrame.wordCount,CompactFrame.wordCount_terminator hw]
  rw [Row.words,CellPacket.Task.burst,len,len]
  apply Nat.succ_le_succ
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_left
  simp [CellPacket.Task.payload,CellPacket.envelope,bank]
  omega

/-- The per-team charge of the suffix consists of fixed overhead per local cell and
one linear scan of the true checked bits. -/
theorem charge_le {w : ℕ} (rows : ℕ → Row) (count : ℕ) (hw : 0 < w) :
    setup.slots+(∑ j ∈ Finset.range count, ((rows j).cost w+1))+1 ≤
      setup.slots+1+(locate.slots+CompactWrite.setup.slots+FiniteScalarCall.count.slots+6)*count +
        (CompactWrite.step.slots+3)*(∑ j ∈ Finset.range count, (rows j).claims.length) := by
  let C := locate.slots+CompactWrite.setup.slots+FiniteScalarCall.count.slots+6
  let D := CompactWrite.step.slots+3
  have bound (j : ℕ) : (rows j).cost w+1 ≤ C+D*(rows j).claims.length := by
    have q : ((rows j).words w).length ≤ 2*(rows j).claims.length+1 := by
      rw [Row.words,CompactFrame.length_pack,← CompactFrame.wordCount,CompactFrame.wordCount_terminator hw]
      exact Nat.succ_le_succ (Nat.div_le_self ..)
    dsimp [Row.cost,C,D]
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have all := Finset.sum_le_sum (s:=Finset.range count) (fun j _ => bound j)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,←Finset.mul_sum] at all
  change _ ≤ setup.slots+1+C*count+D*(∑ j ∈ Finset.range count, (rows j).claims.length)
  rw [Nat.mul_comm C count]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one]
  omega

/-- A physically prepared finite team executes the scalar correction on the exact
reported words that survived the signed validators. Its accepting path is unique,
its field returns are the original multipliers, and all actual resources fit the
signed argument cap plus the stated linear suffix cost. -/
theorem prepared_field {Q : Type} {w m fuel n : ℕ} (F : Type*) [Field F] [Fintype F]
    (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth) (old : FieldProcessor.Returns Q (Option Bool) F m 8)
    (pub : Arg → Word w) (s : Bank w) (original : Memory w) (l : Layout) (publicMem : ℕ → ℕ)
    (rows : ℕ → Row) (d : ℕ → ℕ) (claim : (i : ℕ) → Index F → Fin (d i) → Bool)
    (hp : (pub 0).val=l.frame) (fields : l.Fields (readings original))
    (width : (original (l.frame+30)).val=w) (len : (original (l.frame+90)).val=l.before publicMem l.cells)
    (room : l.Room publicMem w) (ar : l.Arenas publicMem w (fun j => (rows j).task))
    (headerRange : l.SourceRange l.control 8) (tailRange : l.SourceRange l.tails l.cells)
    (ids : ∀ i < l.before publicMem l.cells, (rows i).cell=globalCell l publicMem i)
    (stored : ∀ i < l.before publicMem l.cells, (rows i).task.Stored original l.tasks i)
    (data : ∀ i < l.before publicMem l.cells, (rows i).task.cell.Stored original)
    (bank : ∀ i < l.before publicMem l.cells, (rows i).task.cell.external=(rows i).supplied++(rows i).claims)
    (tail : ∀ i < l.before publicMem l.cells, (original (l.tails+(rows i).cell)).val=(rows i).claims.length)
    (streamAt : ∀ i < l.before publicMem l.cells, (rows i).claims=stream F (claim i))
    (clock : ∀ i < l.before publicMem l.cells, 2*d i*Fintype.card F < fuel)
    (cap : ∀ i < l.before publicMem l.cells, ((rows i).task.cell.burst w).length ≤ TeamScales.width n (1/2)) :
    let mac := TeamSiteEvents.macros (combine F lib) fuel
    let count := l.before publicMem l.cells
    let after := TypedBatch.written original (fun j => (rows j).task) count
    ∃ es t, Runs pub mac code s after es t (written after rows count) ∧
      TeamContraction.Within (setup.slots+1+(locate.slots+CompactWrite.setup.slots+FiniteScalarCall.count.slots+6)*count +
        (CompactWrite.step.slots+3)*(∑ j ∈ Finset.range count, (rows j).claims.length)) (TeamScales.width n (1/2)) (n^25) es ∧
      bursts es = (List.range count).map (fun j => (rows j).event w) ∧
      (bursts es).map (FieldProcessor.returned (combine F lib 1) (returns F lib old 1) fuel) =
        (List.range count).map (fun j => some (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (List.ofFn (claim j i)))) ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      ∀ gs v mu, Runs pub mac code s after gs v mu → gs=es ∧ v=t ∧ mu=written after rows count := by
  intro mac count after
  have keep (a : ℕ) (below : a < l.scratch) (apart : a < l.calls ∨ l.calls+3*l.cells ≤ a) :
      after a = original a :=
    TypedBatch.preserve original _ (i:=0) (Nat.zero_le _) a (fun j _ hj => TypedTaskBuilder.below l publicMem ar hj below apart)
  have frame (k : ℕ) (hk : k < 112) : after ((pub 0).val+k)=original (l.frame+k) := by
    rw [hp]
    apply keep
    · have := room.outputs.1; have := ar.calls; omega
    · left; have := room.outputs.1; omega
  have control : (after ((pub 0).val+92)).val=l.control := (congrArg Fin.val (frame 92 (by decide))).trans fields.outer.2.2.2.2.2.2.2
  have tailWord : (after ((after ((pub 0).val+92)).val+7)).val=l.tails := by
    rw [control,keep _ (by have := headerRange.end_le; omega) (by rcases headerRange.calls with h|h <;> omega)]
    exact fields.header.2.2.2.2.2.2.2
  have liveRows := live l publicMem rows room ar tailRange ids stored data bank tail
  have fits : (pub 0).val+92 < 2^w := by rw [hp]; have := room.frame; omega
  have hw : 0 < w := by cases w with
    | zero => simp at fits
    | succ w => exact Nat.zero_lt_succ w
  obtain ⟨es,t,run,cost,events,vals,clean,unique⟩ := field_run F lib old pub s after rows d claim fits
    ((congrArg Fin.val (frame 30 (by decide))).trans width)
    ((congrArg Fin.val (frame 89 (by decide))).trans fields.outer.2.2.2.2.2.2.1)
    ((congrArg Fin.val (frame 90 (by decide))).trans len)
    ((congrArg Fin.val (frame 14 (by decide))).trans fields.outer.2.2.1)
    (by rw [control]; have := room.control; omega) tailWord
    (by have := room.tasks; have := l.before_le publicMem l.cells; omega)
    (fun i hi => (liveRows i hi).1) (fun i hi => (liveRows i hi).2) streamAt clock
  refine ⟨es,t,run,⟨cost.trans (charge_le rows count hw),?_,?_⟩,events,vals,clean,unique⟩
  · intro e he
    by_cases b : isBurst e
    · have mem : e ∈ bursts es := List.mem_filter.mpr ⟨he,b⟩
      rw [events] at mem
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
      have h := List.mem_range.mp hi
      exact ((rows i).burst_le hw (bank i h)).trans (cap i h)
    · cases ha : e.action with
      | ordinary a => simp [TeamTranscript.Action.extra]
      | burst a q => simp [isBurst,ha] at b
  · intro e he
    rw [(clean _ he).1]
    exact Nat.zero_le _

end RoutingISA.FiniteScalarBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryDescriptors
section
/-! # Three addressed fields for each sparse cell chunk

Public chunks use the returned positions of the first and last words of their
own section. Original boxes use the independently computed site delivery pointer.
Filtering these descriptors by cell gives the exact native chunk table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open Packing.Word RoutingISA.CellPacket CellSparse CellSparse.Packet.Source

/-- Source-word references of a public block, or the upstream absolute received-slot
operand of an original box. Neither alternative contains private factor bytes. -/
inductive Reference (N : ℕ) (E : Type*) where
  | words (first last : Fin N)
  | site (slot : E)
  | blank

variable {C N p d k w : ℕ} {E S : Type*}

-- Only the finite source ordinal is used in the public chunk expressions.
/-- A reference generates exactly three output words for the native dispatcher. -/
def Reference.fields (fit : C+N+C ≤ 2^p) (dest H : ℕ) :
    Reference N E → Fin 3 → WidthExpr (E ⊕ Fin (2^p))
  | .words first last => publicDescriptor dest (Markers.dataRow fit first) (Markers.dataRow fit last)
  | .site slot => privateDescriptor slot H
  | .blank => fun _ => .const 0

/-- Concrete three words read by a cell, obtained by evaluating the public
expressions. -/
def Reference.values (fit : C+N+C ≤ 2^p) (dest H : ℕ) (oper : E ⊕ Fin (2^p) → ℕ)
    (ref : Reference N E) : List ℕ := List.ofFn fun j => ((ref.fields fit dest H) j).eval oper

private theorem values_words (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (oper : E ⊕ Fin (2^p) → ℕ) (a b : Fin N) :
    (Reference.words a b).values fit dest H oper =
      [0,dest+oper (.inr (Markers.dataRow fit a)),
       oper (.inr (Markers.dataRow fit b))-oper (.inr (Markers.dataRow fit a))+1] := by
  simp [Reference.values,List.ofFn_succ,Reference.fields,publicDescriptor,addressExpr,extentExpr,
    WidthExpr.eval,Op.apply]

private theorem values_site (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (oper : E ⊕ Fin (2^p) → ℕ) (slot : E) :
    (Reference.site slot).values fit dest H oper = [1,oper (.inl slot),H] := by
  simp [Reference.values,List.ofFn_succ,Reference.fields,privateDescriptor,WidthExpr.eval]

/-- An unused reserved descriptor is a triple of zeros before the local tally scan. -/
theorem Reference.values_blank (fit : C+N+C ≤ 2^p) (dest H : ℕ) (oper : E ⊕ Fin (2^p) → ℕ) :
    (Reference.blank : Reference N E).values fit dest H oper = [0,0,0] := by
  simp [Reference.values,List.ofFn_succ,Reference.fields,WidthExpr.eval]

/-- Word-size checks for every descriptor field and each of its intermediates.
The same check works before selecting any private values or actual permutation. -/
theorem Reference.fits (fit : C+N+C ≤ 2^p) (dest H : ℕ) (up : Columns p d k w E → Bool)
    (π : Equiv.Perm (Fin (2^p))) (ref : Reference N E) (i : Fin 3)
    (endFit : dest+2^p < 2^w) (headerFit : H < 2^w) (one : 1 < 2^w) :
    (ref.fields fit dest H i).Fits w (operands up π) := by
  have hw : w ≠ 0 := by rintro rfl; simp at one
  cases ref with
  | words a b =>
    have ha := (π.symm (Markers.dataRow fit a)).isLt
    have hb := (π.symm (Markers.dataRow fit b)).isLt
    fin_cases i <;> simp [Reference.fields,publicDescriptor,addressExpr,extentExpr,
      WidthExpr.Fits,WidthExpr.eval,Op.apply,operands,hw] <;> omega
  | site s =>
    have hs := ParseBatchSort.value_lt (fun j : Fin w => up (.inr (.inr (.inl (s,j)))))
    fin_cases i <;> simp [Reference.fields,privateDescriptor,WidthExpr.Fits,operands,hw,hs,headerFit]
  | blank => exact Nat.two_pow_pos _

/-- Source references certify the first/last *raw* word at each public prefix.
The site clause checks an individual geometry slot operand. The private body
remains wholly absent from the reference and from all its address arithmetic. -/
inductive Links {Site : Type} (owner : Fin N → Fin C) (c : Fin C) (arg : E → ℕ)
    (slot : Site → ℕ) : ℕ → List (CellSparse.Packet.Source.Part Site) → List (Reference N E) → Prop
  | nil (pos) : Links owner c arg slot pos [] []
  | words {pos : ℕ} {xs : List ℕ} {ps : List (CellSparse.Packet.Source.Part Site)} {refs : List (Reference N E)}
      (a b : Fin N) (nonempty : 0 < xs.length)
      (firstOwner : owner a = c) (lastOwner : owner b = c)
      (first : (((List.finRange N).take a.val).filter fun t => decide (owner t = c)).length = pos)
      (last : (((List.finRange N).take b.val).filter fun t => decide (owner t = c)).length = pos+xs.length-1)
      (rest : Links owner c arg slot (pos+xs.length) ps refs) :
      Links owner c arg slot pos (.publicWords xs :: ps) (.words a b :: refs)
  | site {pos : ℕ} {ps : List (CellSparse.Packet.Source.Part Site)} {refs : List (Reference N E)} (j : Site) (s : E)
      (pointer : arg s = slot j) (rest : Links owner c arg slot pos ps refs) :
      Links owner c arg slot pos (.original j :: ps) (.site s :: refs)

/-- All addresses and lengths in the three-word array coincide with the native
typed source plan, including the variable cell-wide record tail. -/
theorem Links.descriptors {Site : Type} {owner : Fin N → Fin C} {c : Fin C} {arg : E → ℕ}
    {slot : Site → ℕ} {pos : ℕ} {ps : List (CellSparse.Packet.Source.Part Site)} {refs : List (Reference N E)}
    (h : Links owner c arg slot pos ps refs) (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (fs : Site → List Factor) (π : Equiv.Perm (Fin (2^p)))
    (sorted : Monotone fun i => 2*Markers.key owner (Markers.row C N (π i).val)*2^p+(π i).val) :
    refs.flatMap (Reference.values fit dest H (Sum.elim arg (fun i => (π.symm i).val))) =
      RoutingISA.CellPacket.descriptors
        (chunks slot H fs (dest+(π.symm (Markers.start fit c)).val+1+pos) ps) := by
  induction h with
  | nil => rfl
  | @words pos xs ps refs a b nonempty firstOwner lastOwner first last rest ih =>
    have ha := (Markers.rank_prefix fit owner c π sorted a firstOwner).trans (congrArg (_ + ·) first)
    have hb := (Markers.rank_prefix fit owner c π sorted b lastOwner).trans (congrArg (_ + ·) last)
    simp only [List.flatMap_cons,values_words,Sum.elim_inr,chunks,RoutingISA.CellPacket.descriptors,
      List.cons_append,List.nil_append,Chunk.descriptor,ha,hb] at ih ⊢
    rw [ih]
    have length_eq (r : ℕ) : r+1+(pos+xs.length-1)-(r+1+pos)+1 = xs.length := by omega
    rw [length_eq]
    simp only [Nat.add_assoc]
  | site j s pointer rest ih =>
    simp only [List.flatMap_cons,values_site,Sum.elim_inl,pointer,chunks,
      RoutingISA.CellPacket.descriptors,List.cons_append,List.nil_append,Chunk.descriptor] at ih ⊢
    rw [ih]

/-- Global sparse descriptor source rows. Triples are adjacent in raw order and
receive the common runtime owner of their part. -/
def descriptorRows (parts : List (Fin C × Reference N E)) (fit : C+N+C ≤ 2^p) (dest H : ℕ) :
    List (Fin C × WidthExpr (E ⊕ Fin (2^p))) :=
  parts.flatMap fun z => (List.ofFn (z.2.fields fit dest H)).map (fun e => (z.1,e))

/-- The padded sort reserves exactly three live input words per source part. -/
theorem descriptorRows_length (parts : List (Fin C × Reference N E)) (fit : C+N+C ≤ 2^p) (dest H : ℕ) :
    (descriptorRows parts fit dest H).length = 3*parts.length := by
  induction parts with
  | nil => rfl
  | cons hd tl ih => simp [descriptorRows] at ih ⊢; omega

/-- Stable selection keeps all three words of each part and no field from other
cells, even if several parts reference the same static payload. -/
theorem select_descriptors (parts : List (Fin C × Reference N E)) (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (oper : E ⊕ Fin (2^p) → ℕ) (c : Fin C) :
    ((descriptorRows parts fit dest H).filter (fun v => decide (v.1 = c))).map
      (fun v => v.2.eval oper) =
      ((parts.filter (fun v => decide (v.1 = c))).map Prod.snd).flatMap (Reference.values fit dest H oper) := by
  induction parts with
  | nil => rfl
  | cons z ps ih =>
    by_cases eqn : z.1 = c <;>
      simp [descriptorRows,List.ofFn_succ,Reference.values,eqn] at ih ⊢ <;> exact ih

end CellPacketGeometry

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryExecute
section
/-! # Simultaneous physical public-word and descriptor arrays

Executing the one advised geometry gate table writes the original-word and chunk
directory intervals. The first sort's returned ranks are the real inputs to address
arithmetic in the second sort. Both kinds of section can be empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork GeometryFrameEncoding Packing.Word
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryAdvice RoutingISA.CellPacket

variable {σ E : Type*} [Fintype σ] [Fintype E] {p d k w u : ℕ}

/-- The descriptor sort's dense region directly follows the public words and ranks. -/
def descriptorBank (dest p : ℕ) : ℕ := dest+(2^p+2^p)

set_option maxRecDepth 4500 in
/-- Native execution from the actual geometry stripes returns both compact arrays at
their computed addresses, together with the unique trace and full serialization charge. -/
theorem execute_directory (source : Frame σ (Columns p d k w E))
    (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : RoutingISA.Bank w) (m : Memory w) (f : BroadcastFrame)
    (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L) (l : GeometryOutput.Layout)
    (base start : ℕ) (src : Fin u → ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val) (hp : 2^p ≤ 2^w) (hd : 2^d ≤ 2^w) :
    let g := joint source expr
    let t := compile g pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let up := source.eval input
    let raw := fun i => up (.inl i)
    let key := fun (i : Fin (2^d)) => value fun j => up (.inr (.inl (i,j)))
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub m f a L P l base start src t x →
    up (.inr (.inr (.inr ()))) = true →
    (∀ (π : Equiv.Perm (Fin (2^p))) i, (expr i).Fits w (operands up π)) →
    ∃ es z mz, ∃ π : Equiv.Perm (Fin (2^p)),
      Runs pub mac reconstruct s m es z mz ∧
      traceCost es ≤ GeometryAdviceRate.ticks t.size u (Total p d) w w ∧
      Monotone (fun i => 2*Stable.key raw (π i)*2^p+(π i).val) ∧
      (∀ i, readings mz (l.dest+(2^p+i.val)) = (π.symm i).val) ∧
      (∀ lo hi : Fin (2^p), Stable.key raw lo = Stable.key raw hi →
        (sectionRange (readings mz) l.dest lo hi).2 = (inside (Stable.key raw) lo hi).length ∧
        WordsAt (readings mz) (sectionRange (readings mz) l.dest lo hi).1
          ((inside (Stable.key raw) lo hi).map (Stable.weight raw))) ∧
      (∀ lo hi : Fin (2^d), key lo = key hi →
        (sectionRange (readings mz) (descriptorBank l.dest p) lo hi).2 = (inside key lo hi).length ∧
        WordsAt (readings mz) (sectionRange (readings mz) (descriptorBank l.dest p) lo hi).1
          ((inside key lo hi).map fun i => (expr i).eval (operands up π))) ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  intro g t input up raw key layout physical valid safe
  have accepted : g.eval input (.inr ()) = true := (joint_valid ..).trans valid
  obtain ⟨es,z,mz,run,ticks,output,unique⟩ :=
    (frame_execute pub mac s m f a L P l base start src g pins x fit space layout physical).2 accepted
  obtain ⟨π,rk,wp,rp,hdesc⟩ := joint_values source expr input hp hd
  obtain ⟨τ,rd,wd,rt⟩ := hdesc (safe π)
  have mem (r : Bank p ⊕ Bank d) : readings mz (l.dest+(outputIndex r).val) =
      value (fun j => g.eval input (.inl (outputIndex r,j))) := by
    rw [readings,output]
    exact Nat.mod_eq_of_lt (value_lt _)
  have pos (i : Fin (2^p)) : readings mz (l.dest+(2^p+i.val)) = (π.symm i).val :=
    (mem (.inl (.inr i))).trans (rp i)
  refine ⟨es,z,mz,π,run,ticks,rk,pos,fun lo hi same => range_read _ _ _ l.dest π rk
    (fun i => (mem (.inl (.inl i))).trans (wp i)) pos lo hi same,fun lo hi same => ?_,unique⟩
  apply range_read key _ _ (descriptorBank l.dest p) τ rd _ _ lo hi same
  · intro i
    simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,Sum.map_inl,
      finSumFinEquiv_apply_right,finSumFinEquiv_apply_left,Fin.val_natAdd,Fin.val_castAdd] using
      (mem (.inr (.inl i))).trans (wd i)
  · intro i
    simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,finSumFinEquiv_apply_right,
      Fin.val_natAdd] using (mem (.inr (.inr i))).trans (rt i)

end CellPacketGeometry

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySchema
section
/-! # Physical row numbering and wiring of both geometry sort inputs

The shared source frame supplies per-word cell and payload pins, a current cell key
for each chunk and the ordinary geometry operand pins. The fixed pin map inserts
all public markers and padding, fans each chunk key to its three adjacent raw rows,
and preserves the numerical geometry operands used by private-slot descriptors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open VPVNP.VerifierNetwork PackedHistogram ParseBatchSort ParseBatchCounts Packing.Word

/-- Live source fields before inserting sort markers and power-of-two padding. -/
abbrev Pins (N M k w : ℕ) (E : Type*) :=
  (Fin N × (Fin k ⊕ Fin w)) ⊕ ((Fin M × Fin k) ⊕ ((E × Fin w) ⊕ Unit))

/-- Fixed raw ordering of the three fields of all source descriptors. -/
def coords (M : ℕ) : List (Fin M × Fin 3) :=
  (List.finRange M).flatMap fun i => [(i,0),(i,1),(i,2)]

/-- Exactly three sortable scalar words per chunk. -/
theorem coords_length (M : ℕ) : (coords M).length = 3*M := by
  have h (xs : List (Fin M)) :
      (xs.flatMap fun i => ([(i,0),(i,1),(i,2)] : List (Fin M × Fin 3))).length = 3*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.length_cons,ih]; omega
  simpa [coords] using h (List.finRange M)

variable {C N M p d k w : ℕ} {E σ : Type*} [Fintype σ] [Fintype E]

noncomputable def natBit (n : ℕ) (j : Fin k) := (numberWords k).symm (Fin.ofNat (2^k) n) j

noncomputable def keyPin {T : Type*} {n : ℕ}
    (wire : Fin n → Fin k → T) (r : Markers.Row C n) (j : Fin k) : Expr T :=
  match r with
  | .start c | .stop c => .const (natBit c.val j)
  | .data i => .input (wire i j)
  | .pad => .const (natBit C j)

def valuePin {T : Type*} {n : ℕ}
    (wire : Fin n → Fin w → T) (r : Markers.Row C n) (j : Fin w) : Expr T :=
  match r with
  | .data i => .input (wire i j)
  | _ => .const false

noncomputable def field (C N M p d k w : ℕ) (E : Type*) :
    Columns p d k w E → Expr (Pins N M k w E)
  | .inl (i,.inl j) => keyPin (fun a b => .inl (a,.inl b)) (Markers.row C N i.val) j
  | .inl (i,.inr j) => valuePin (fun a b => .inl (a,.inr b)) (Markers.row C N i.val) j
  | .inr (.inl (i,j)) => keyPin (fun z b => .inr (.inl (((coords M)[z.val]).1,b)))
      (Markers.row C (coords M).length i.val) j
  | .inr (.inr x) => .input (.inr (.inr x))

/-- Every source pin is selected wire the actual upstream frame or hardwired to a
single constant bit. Dynamic ownership never changes the circuit or its row count. -/
noncomputable def source (C p d : ℕ) (upstream : Frame σ (Pins N M k w E)) : Frame σ (Columns p d k w E) :=
  upstream.step (field C N M p d k w E)

/-- The descriptor expression in a physical raw lane. The empty cells still have
markers and holes, which carry zero payload. -/
def expression (C d : ℕ) (fit : C+N+C ≤ 2^p) (dest H : ℕ) (ref : Fin M → Reference N E)
    (r : Fin (2^d)) : WidthExpr (E ⊕ Fin (2^p)) :=
  match Markers.row C (coords M).length r.val with
  | .data i => let z := (coords M)[i.val]; (ref z.1).fields fit dest H z.2
  | _ => .const 0

theorem keyPin_value {T : Type*} {n : ℕ} (wire : Fin n → Fin k → T) (x : T → Bool)
    (owner : Fin n → Fin C) (correct : ∀ i, value (x ∘ wire i) = (owner i).val)
    (r : Markers.Row C n) (fit : C < 2^k) :
    wordValue x (keyPin wire r) = Markers.key owner r := by
  cases r with
  | start c | stop c => simp [wordValue,keyPin,Markers.key,natBit,
      BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
      Nat.mod_eq_of_lt (c.isLt.trans fit)]
  | data i => exact correct i
  | pad => simp [wordValue,keyPin,Markers.key,natBit,
      BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,Nat.mod_eq_of_lt fit]

theorem valuePin_value {T : Type*} {n : ℕ} (wire : Fin n → Fin w → T) (x : T → Bool)
    (r : Markers.Row C n) : wordValue x (valuePin wire r) = Markers.word (fun i => value (x ∘ wire i)) r := by
  have zero (b : ℕ) : value (fun _ : Fin b => false) = 0 := by induction b <;> simp_all [value]
  cases r <;> simp [valuePin,wordValue,Markers.word,Function.comp_def,
    BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,zero]

/-- Values of the raw words, dynamic keys and retained physical slot operands in
the two geometry sorts. The only semantic inputs concern the actual upstream
pins of the original site and chunk keys. -/
theorem source_values (upstream : Frame σ (Pins N M k w E)) (x : σ → Bool)
    (wordOwner : Fin N → Fin C) (partOwner : Fin M → Fin C) (fit : C < 2^k)
    (pw : ∀ i, value (fun j => upstream.eval x (.inl (i,.inl j))) = (wordOwner i).val)
    (pr : ∀ i, value (fun j => upstream.eval x (.inr (.inl (i,j)))) = (partOwner i).val) :
    let z := (source C p d upstream).eval x
    let raw := fun i => z (.inl i)
    let word := fun i => value fun j => upstream.eval x (.inl (i,.inr j))
    (∀ i, Stable.key raw i = Markers.key wordOwner (Markers.row C N i.val)) ∧
    (∀ i, Stable.weight raw i = Markers.word word (Markers.row C N i.val)) ∧
    (∀ i : Fin (2^d), value (fun j => z (.inr (.inl (i,j)))) =
      Markers.key (fun q => partOwner ((coords M)[q.val]).1) (Markers.row C (coords M).length i.val)) ∧
    ∀ y, z (.inr (.inr y)) = upstream.eval x (.inr (.inr y)) := by
  intro z raw word
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_,fun y => ?_⟩
  · simpa only [Stable.key,raw,z,source,Frame.step_eval,field,wordValue] using
      keyPin_value (fun a b => .inl (a,.inl b)) (upstream.eval x) wordOwner pw (Markers.row C N i.val) fit
  · simpa only [Stable.weight,raw,z,source,Frame.step_eval,field,wordValue,word,Function.comp_def] using
      valuePin_value (fun a b => .inl (a,.inr b)) (upstream.eval x) (Markers.row C N i.val)
  · simpa only [z,source,Frame.step_eval,field,wordValue] using
      keyPin_value (fun q b => .inr (.inl (((coords M)[q.val]).1,b))) (upstream.eval x)
        (fun q => partOwner ((coords M)[q.val]).1) (fun q => pr _) (Markers.row C (coords M).length i.val) fit
  · simp [z,source,field,BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]

omit [Fintype E] in
/-- Every raw row expression fits before knowing the first sorting permutation. -/
theorem expression_fits (fit : C+N+C ≤ 2^p) (dest H : ℕ) (ref : Fin M → Reference N E)
    (up : Columns p d k w E → Bool) (π : Equiv.Perm (Fin (2^p))) (r : Fin (2^d))
    (space : dest+2^p < 2^w) (header : H < 2^w) (one : 1 < 2^w) :
    (expression C d fit dest H ref r).Fits w (operands up π) := by
  unfold expression
  cases Markers.row C (coords M).length r.val with
  | data i => exact (ref _).fits fit dest H up π _ space header one
  | _ => exact Nat.two_pow_pos _

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryCounts
section
/-! # Computing the two dynamic list counts and the live sparse geometry words

Each site has a fixed number of boxes and a fixed sparse row schema. Two batched
histograms sum these lengths by the actual cell labels. Every word of the live
source table is then a constant, an existing geometry result, or one of those
two list counts. No dynamic cell table is installed as advice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ E : Type*} [Fintype σ] [Fintype E] {s C k w N M : ℕ}

/-- A tag is either a moving original site or a hardwired cell. -/
abbrev Owner (s C : ℕ) := Fin s ⊕ Fin C

/-- The numeric sources in the sparse public tape. -/
inductive Atom (E : Type*) (C : ℕ)
  | field (field : E)
  | literal (n : ℕ)
  | boxes (c : Fin C)
  | rows (c : Fin C)

/-- Original site-location pins, upstream evaluated scalar words, and validation. -/
abbrev Input (s k w : ℕ) (E : Type*) := (Fin s × Fin k) ⊕ ((E × Fin w) ⊕ Unit)

noncomputable def scalar {T : Type*} (w n : ℕ) : Fin w → Expr T := PackedHistogram.fixed (Fin.ofNat (2^w) n)

private theorem scalar_value {T : Type*} (x : T → Bool) (w n : ℕ) (h : n < 2^w) :
    wordValue x (scalar w n) = n := by simp [scalar,PackedHistogram.fixed_value,Nat.mod_eq_of_lt h]

/-- Number of designated entries in all sites owned by this cell. -/
def total (owner : Fin s → Fin C) (n : Fin s → ℕ) (c : Fin C) :=
  ∑ j, if owner j = c then n j else 0

noncomputable def counts (s C k w : ℕ) (E : Type*) [Fintype E] (n : Fin s → ℕ) :
    Frame (Input s k w E) (Fin C × Fin w) :=
  PackedHistogram.queries (layout (Fin s) (Fin C)) (fun j i => .input (.inl (j,i)))
    (fun j => scalar w (n j)) (fun c => scalar k c.val)

private theorem counts_value (n : Fin s → ℕ) (x : Input s k w E → Bool) (owner : Fin s → Fin C)
    (keys : ∀ j, value (fun i => x (.inl (j,i))) = (owner j).val)
    (small : C < 2^k) (fits : ∀ c, total owner n c < 2^w) (c : Fin C) :
    value (fun i => (counts s C k w E n).eval x (c,i)) = total owner n c := by
  have entry (j : Fin s) : n j < 2^w := by
    have h := Finset.single_le_sum (f := fun a : Fin s => if owner a = owner j then n a else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact (by simpa only [total,ite_true] using h : n j ≤ total owner n (owner j)).trans_lt (fits _)
  let K := fun (j : Fin s) i => (StatementCircuit.Expr.input (.inl (j,i)) : Expr (Input s k w E))
  have hk (j) : wordValue x (K j) = (owner j).val := keys j
  have all (a : ℕ) : (∑ j : Fin s, if wordValue x (K j) = a then wordValue x (scalar w (n j)) else 0) < 2^w := by
    simp only [hk,scalar_value x w _ (entry _)]
    by_cases h : a < C
    · have eqn (j : Fin s) : (owner j).val = a ↔ owner j = ⟨a,h⟩ := ⟨fun he => Fin.ext he,fun he => congrArg Fin.val he⟩
      simpa only [eqn,total] using fits ⟨a,h⟩
    · have no (j : Fin s) : (owner j).val ≠ a := by have := (owner j).isLt; omega
      simp [no]
  have read := queries_value (layout (Fin s) (Fin C)) K (fun j => scalar w (n j)) (fun c => scalar k c.val) x all c
  simpa only [counts,K,hk,scalar_value x w _ (entry _),scalar_value x k c.val (c.isLt.trans small),
    Fin.val_inj,total] using read

abbrev Stage (s C k w : ℕ) (E : Type*) :=
  Input s k w E ⊕ ((Fin C × Fin w) ⊕ (Fin C × Fin w))

noncomputable def ownerBit (z : Owner s C) (j : Fin k) : Expr (Stage s C k w E) :=
  z.elim (fun v => .input (.inl (.inl (v,j)))) (fun c => scalar k c.val j)

noncomputable def atomBit (z : Atom E C) (j : Fin w) : Expr (Stage s C k w E) :=
  match z with
  | .field e => .input (.inl (.inr (.inl (e,j))))
  | .literal n => scalar w n j
  | .boxes c => .input (.inr (.inl (c,j)))
  | .rows c => .input (.inr (.inr (c,j)))

noncomputable def prepare (boxes rows : Fin s → ℕ) (C k w : ℕ) (E : Type*) [Fintype E] :=
  (Crossing.parallelFrame (counts _ C k w E boxes) (counts _ C k w E rows)).withInput

noncomputable def emit (data : Fin N → Owner s C × Atom E C) (chunk : Fin M → Owner s C) :
    Schema.Pins N M k w E → Expr (Stage s C k w E)
  | .inl (i,.inl j) => ownerBit (data i).1 j
  | .inl (i,.inr j) => atomBit (data i).2 j
  | .inr (.inl (i,j)) => ownerBit (chunk i) j
  | .inr (.inr x) => .input (.inl (.inr x))

/-- Form all public natural words and all chunk cell keys from the true geometry
labels, upstream scalar operands, and the two counts computed by batched sort. -/
noncomputable def frame (up : Frame σ (Input s k w E)) (boxes rows : Fin s → ℕ)
    (data : Fin N → Owner s C × Atom E C) (chunk : Fin M → Owner s C) : Frame σ (Schema.Pins N M k w E) :=
  ((prepare boxes rows C k w E).step (emit data chunk)).subst up

/-- Numerical value of one of the four word sources. -/
def Atom.eval (owner : Fin s → Fin C) (boxes rows : Fin s → ℕ) (field : E → ℕ) : Atom E C → ℕ
  | .field e => field e
  | .literal n => n
  | .boxes c => total owner boxes c
  | .rows c => total owner rows c

/-- Each retained word and the source/descriptor owners are values of the actual
shared frames, with only word-capacity and physical location hypotheses. -/
theorem frame_values (up : Frame σ (Input s k w E)) (boxes rows : Fin s → ℕ)
    (data : Fin N → Owner s C × Atom E C) (chunk : Fin M → Owner s C) (x : σ → Bool)
    (owner : Fin s → Fin C) (keys : ∀ i, value (fun j => up.eval x (.inl (i,j))) = (owner i).val)
    (small : C < 2^k) (bf : ∀ c, total owner boxes c < 2^w) (rf : ∀ c, total owner rows c < 2^w)
    (literals : ∀ i n, (data i).2 = .literal n → n < 2^w) :
    let f := frame up boxes rows data chunk
    let args := fun e => value fun j => up.eval x (.inr (.inl (e,j)))
    (∀ i, value (fun j => f.eval x (.inl (i,.inl j))) = ((data i).1.elim owner id).val) ∧
    (∀ i, value (fun j => f.eval x (.inl (i,.inr j))) = (data i).2.eval owner boxes rows args) ∧
    (∀ i, value (fun j => f.eval x (.inr (.inl (i,j)))) = ((chunk i).elim owner id).val) ∧
    ∀ y, f.eval x (.inr (.inr y)) = up.eval x (.inr y) := by
  intro f args
  let z := (prepare boxes rows C k w E).eval (up.eval x)
  have own (a : Owner s C) : wordValue z (ownerBit a) = (a.elim owner id).val := by
    cases a with
    | inl i => simpa [ownerBit,wordValue,z,prepare,StatementCircuit.Expr.eval] using keys i
    | inr c => exact scalar_value z k c.val (c.isLt.trans small)
  have vals (i) : wordValue z (atomBit (data i).2) = (data i).2.eval owner boxes rows args := by
    cases h : (data i).2 with
    | literal n => exact scalar_value z w n (literals i n h)
    | field e => simp [atomBit,wordValue,z,prepare,StatementCircuit.Expr.eval,Atom.eval,args]
    | boxes c => simpa [atomBit,wordValue,z,prepare,StatementCircuit.Expr.eval,Atom.eval] using
        counts_value boxes (up.eval x) owner keys small bf c
    | rows c => simpa [atomBit,wordValue,z,prepare,StatementCircuit.Expr.eval,Atom.eval] using
        counts_value rows (up.eval x) owner keys small rf c
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_,fun y => ?_⟩
  · exact (by simpa only [f,frame,Frame.subst_eval,Frame.step_eval,emit,wordValue,z] using own (data i).1)
  · exact (by simpa only [f,frame,Frame.subst_eval,Frame.step_eval,emit,wordValue,z] using vals i)
  · exact (by simpa only [f,frame,Frame.subst_eval,Frame.step_eval,emit,wordValue,z] using own (chunk i))
  · simp [f,frame,emit,prepare,StatementCircuit.Expr.eval]

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryArrays
section
/-! # Canonical public and descriptor subsequences of a physical sort return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort Packing.Word RoutingISA.CellPacket

variable {C N p d k w M : ℕ} {E S Orig : Type}

private theorem get_filter {α β : Type*} (xs : List α) (keep : α → Bool) (v : α → β) :
    (((List.finRange xs.length).filter (fun i => keep xs[i.val])).map (fun i => v xs[i.val])) =
      (xs.filter keep).map v := by
  have h := congrArg (fun ys : List α => (ys.filter keep).map v) (List.map_get_finRange xs)
  simpa only [List.filter_map,List.map_map,Function.comp_def,List.get_eq_getElem] using h

private theorem select_eq (rows : List (Fin C × ℕ)) (c : Fin C) :
    (rows.filter (fun r => decide (r.1=c))).map Prod.snd = SiteWords.select c rows := by
  induction rows with
  | nil => rfl
  | cons r rows ih => by_cases h : r.1=c <;> simp [SiteWords.select,h] at ih ⊢ <;> exact ih

/-- The sorted word section of the typed public shape is precisely the public
portion of the private macro packet for this cell. -/
theorem publicArray (D : SiteWords.Directory S Orig C) (fit : C+D.words.length+C ≤ 2^p) (c : Fin C) :
    let owner := fun i : Fin D.words.length => D.words[i.val].1
    let payload := fun i : Fin D.words.length => D.words[i.val].2
    (inside (fun i => Markers.key owner (Markers.row C D.words.length i.val))
      (Markers.start fit c) (Markers.stop fit c)).map
      (fun i => Markers.word payload (Markers.row C D.words.length i.val)) =
    (CellSparse.Packet.Source.plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).flatMap
      CellSparse.Packet.Source.Part.publicBuffer := by
  intro owner payload
  rw [Markers.inside_words]
  exact (get_filter D.words _ Prod.snd).trans ((select_eq D.words c).trans (D.select_words c))

/-- The weighted source-array prefix computed from raw ordinals is exactly the
rank used by a typed span in the public shape. -/
theorem select_prefix (xs : List (Fin C × ℕ)) (c : Fin C) (i : Fin xs.length) :
    (((List.finRange xs.length).take i.val).filter (fun j => decide (xs[j.val].1=c))).length =
      (SiteWords.select c (xs.take i.val)).length := by
  rw [← select_eq,List.length_map]
  have eqn := congrArg (fun ys : List (Fin C × ℕ) => ((ys.take i.val).filter (fun r => decide (r.1=c))).length)
    (List.map_get_finRange xs)
  simpa only [← List.map_take,List.filter_map,List.length_map,Function.comp_def,List.get_eq_getElem] using eqn

/-- First and last public ordinals of the typed block certify the arithmetic
descriptor against the actual stable sort. -/
theorem Links.of_span {raw : List (Fin C × ℕ)} {c : Fin C} {prior : ℕ} {xs : List ℕ}
    (sp : SiteWords.Span raw c prior xs.length) (nonempty : 0 < xs.length)
    {arg : E → ℕ} {slot : Orig → ℕ} {parts : List (CellSparse.Packet.Source.Part Orig)}
    {refs : List (Reference raw.length E)}
    (rest : Links (fun i => raw[i.val].1) c arg slot (prior+xs.length) parts refs) :
    Links (fun i => raw[i.val].1) c arg slot prior (.publicWords xs :: parts)
      (.words sp.first.ordinal sp.last.ordinal :: refs) :=
  .words _ _ nonempty sp.first.owner sp.last.owner
    ((select_prefix raw c sp.first.ordinal).trans sp.first.rank)
    ((select_prefix raw c sp.last.ordinal).trans sp.last.rank) rest

private theorem coord_values (own : Fin M → Fin C) (ref : Fin M → Reference N E)
    (fit : C+N+C ≤ 2^p) (dest H : ℕ) (oper : E ⊕ Fin (2^p) → ℕ) (c : Fin C) :
    ((Schema.coords M).filter (fun r => decide (own r.1 = c))).map
      (fun r => ((ref r.1).fields fit dest H r.2).eval oper) =
    ((List.finRange M).filter (fun i => decide (own i = c))).flatMap
      (fun i => (ref i).values fit dest H oper) := by
  unfold Schema.coords
  generalize List.finRange M = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => by_cases eqn : own a = c <;>
      simp [eqn,Reference.values,List.ofFn_succ,ih]


/-- Stable selection in the descriptor bank yields the three evaluated fields of every
selected chunk, including all explicitly reserved blank rows. -/
theorem descriptorSection (fit : C+N+C ≤ 2^p)
    (space : C+(Schema.coords M).length+C ≤ 2^d) (dest H : ℕ)
    (own : Fin M → Fin C) (ref : Fin M → Reference N E) (c : Fin C) (op : E ⊕ Fin (2^p) → ℕ) :
    let down := fun q : Fin (Schema.coords M).length => own ((Schema.coords M)[q.val]).1
    let key := fun i : Fin (2^d) => Markers.key down (Markers.row C (Schema.coords M).length i.val)
    let value := fun i : Fin (2^d) => (Schema.expression C d fit dest H ref i).eval op
    (inside key (Markers.start space c) (Markers.stop space c)).map value =
      (((List.finRange M).filter fun i => decide (own i=c)).map ref).flatMap (Reference.values fit dest H op) := by
  intro down key value
  let data := fun q : Fin (Schema.coords M).length =>
    let z := (Schema.coords M)[q.val]
    ((ref z.1).fields fit dest H z.2).eval op
  have hv (i) : value i = Markers.word data (Markers.row C (Schema.coords M).length i.val) := by
    dsimp only [value,Schema.expression]
    cases Markers.row C (Schema.coords M).length i.val <;> rfl
  rw [funext hv]
  rw [show key = fun i : Fin (2^d) => Markers.key down (Markers.row C (Schema.coords M).length i.val) from rfl,
    Markers.inside_words]
  have lists := get_filter (Schema.coords M) (fun z => decide (own z.1=c))
    (fun z => ((ref z.1).fields fit dest H z.2).eval op)
  rw [lists,coord_values]
  rw [List.flatMap_map]

/-- The descriptor section has no unused triples. It is the native table for
the correctly linked original and public parts, in their canonical order. -/
theorem descriptorArray {Site : Type} (fit : C+N+C ≤ 2^p)
    (space : C+(Schema.coords M).length+C ≤ 2^d) (dest H : ℕ)
    (own : Fin M → Fin C) (owner : Fin N → Fin C) (ref : Fin M → Reference N E)
    (arg : E → ℕ) (slot : Site → ℕ) (fs : Site → List CellSparse.Factor)
    (c : Fin C) (parts : List (CellSparse.Packet.Source.Part Site))
    (linked : Links owner c arg slot 0 parts (((List.finRange M).filter fun i => decide (own i=c)).map ref))
    (π : Equiv.Perm (Fin (2^p)))
    (rank : Monotone fun i => 2*Markers.key owner (Markers.row C N (π i).val)*2^p+(π i).val) :
    let down := fun q : Fin (Schema.coords M).length => own ((Schema.coords M)[q.val]).1
    let key := fun i : Fin (2^d) => Markers.key down (Markers.row C (Schema.coords M).length i.val)
    let value := fun i : Fin (2^d) => (Schema.expression C d fit dest H ref i).eval (Sum.elim arg (fun j => (π.symm j).val))
    (inside key (Markers.start space c) (Markers.stop space c)).map value =
      descriptors (CellSparse.Packet.Source.chunks slot H fs (dest+(π.symm (Markers.start fit c)).val+1) parts) := by
  exact (descriptorSection fit space dest H own ref c _).trans (by
    simpa only [Nat.add_zero] using linked.descriptors fit dest H fs π rank)

end CellPacketGeometry

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0341
section


-- SOURCE OAI.Computability.BorderVNP.TransmissionSenderHop
section
/-! # The genuine exterior coordinate compared by a native data sender -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- The native sender's team word is the team at its populated scheduling bank. -/
theorem TransferBank.teamWord {u : Fin (R+1)} (A : TransferBank G pin ext L.width w L.header u) :
    (directoryFrame A.pub A.mem 0).val = u.val := by
  simpa [directoryFrame,frameField,Wiring.transferFrame,readings] using A.schedule.frame.1

/-- A source leg lies inside the original physical input tape on the sending
team, with no assumption about local choices or sender equality. -/
theorem TransferBank.source_address_lt {u v : Fin (R+1)} (A : TransferBank G pin ext L.width w L.header u)
    (p : Hop L.three L.width u v) :
    routedAddress (readings A.pub) (readings A.mem) u v p.1 (p.2.val/(R+1-2)) <
      (G.processorFields u pin ext A.ibase A.hbase A.starbase).header.length := by
  have ne := hop_ne_relay p
  have neq : v.val ≠ u.val := fun h => ne (Fin.ext h.symm)
  obtain ⟨f0,f1,_,f3,f4,f5,_⟩ := A.schedule.frame
  let pos := (legEquiv L.three L.width u v p).val + L.header + (if v < u then legLoad L.three L.width v u else 0)
  have addr : legPosition (readings A.pub) (readings A.mem) u v p.1 (p.2.val/(R+1-2)) = pos :=
    (A.schedule.table.legPosition_eq p).trans (show
    (legEquiv L.three L.width u v p).val + frameField (readings A.pub) (readings A.mem) 5 +
      (if v < u then legLoad L.three L.width v u else 0) = pos from by rw [f5]; rfl)
  have cap := A.schedule.capacity v neq
  change L.header+legLoad L.three L.width u v+legLoad L.three L.width v u ≤ link*r at cap
  have room : pos < r*link := by
    have lim := (legEquiv L.three L.width u v p).isLt
    dsimp only [pos]
    rw [Nat.mul_comm r link]
    split <;> omega
  simp only [routedAddress,f0,f1,f3,f4,addr,Wiring.transferFrame,ite_true]
  exact (G.processorFields u pin ext A.ibase A.hbase A.starbase).exterior_address_lt_header
    v.val pos u.isLt v.isLt neq room

/-- The source comparison's addressed word is precisely the exterior value on the
scheduled hop of this row. Its physical address precedes the end of the processor
input segment. Both the remote endpoint and relay ordinal are fixed by the row. -/
theorem TransferBank.sender_hop (hw : 0 < w) {u : Fin (R+1)}
    (A : TransferBank G pin ext L.width w L.header u) (row : Range w)
    (span : ScheduledRange (G.transferFrame u L.header A.dst) L.width row)
    (sel : row.selected (directoryFrame A.pub A.mem 0) = some (some .sendData))
    {j : ℕ} (hj : j < row.width.val) :
    ∃ z : Fin (R+1), ∃ different : u ≠ z,
      let k := row.ordinal.val+j
      let v := Routing.relay L.three different k
      ∃ p : Hop L.three L.width u v, row.teamB.val = z.val ∧ p.1=z ∧ p.2.val=k ∧
        row.senderAddress A.pub A.mem j < (G.processorFields u pin ext A.ibase A.hbase A.starbase).header.length ∧
        (A.mem (row.senderAddress A.pub A.mem j)).val = ((L.exteriorEquiv ext).hop u v p).toNat := by
  obtain ⟨own,remote⟩ := row.sender_endpoints sel
  let z : Fin (R+1) := ⟨row.teamB.val,span.second⟩
  have first : row.teamA.val = u.val := (congrArg Fin.val own.symm).trans A.teamWord
  have diff : u ≠ z := fun e => remote (Fin.ext (first.trans (congrArg Fin.val e)))
  let k := row.ordinal.val+j
  let v := Routing.relay L.three diff k
  have bounds := span.demand remote
  have sa : (⟨row.teamA.val,span.first⟩ : Fin (R+1)) = u := Fin.ext first
  change row.ordinal.val+row.width.val ≤ demand L.width ⟨row.teamA.val,_⟩ z at bounds
  rw [sa] at bounds
  have valid : k < demand L.width u z := (Nat.add_lt_add_left hj _).trans_le bounds
  let p : Hop L.three L.width u v := ⟨z,⟨k,by simp [v,pairBits,diff,valid]⟩⟩
  have own0 : frameField (readings A.pub) (readings A.mem) 0 = u.val := A.schedule.frame.1
  have teams1 : frameField (readings A.pub) (readings A.mem) 1 = R+1 := A.schedule.frame.2.1
  have addr : row.senderAddress A.pub A.mem j =
      routedAddress (readings A.pub) (readings A.mem) u v z (k/(R+1-2)) := by
    change routedAddress _ _ _ (endpointRelay _ _ z.val k) z.val (k/(_-2)) = _
    rw [own0,teams1,endpointRelay_eq L.three diff]
  refine ⟨z,diff,p,rfl,rfl,rfl,?_,?_⟩
  · rw [addr]; exact A.source_address_lt p
  · rw [addr]; exact A.read_source_hop hw p

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionForwardSend
section
/-! # Every genuine data comparison passes on the exterior assigned to the expansion term -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → ℕ} {origin stride : ℕ}

private theorem not_sender_of_shared (a : Range w) (team : Word w) (tag : a.kind = 0) :
    a.selected team ≠ some (some .sendData) := by
  simp (config := {decide := true}) only [Range.selected,decision,Decision.role,Range.bank,tag]
  split_ifs <;> simp_all

/-- In every reached sender comparison the literal/substituted input and the
routed physical word agree with the assigned record payload. Both read addresses
are protected by every earlier store, for arbitrary locally shared guesses. -/
theorem TransferBank.assigned_senders {u : Fin (R+1)} (A : TransferBank G pin ext L.width w L.header u)
    {tab : TableLayout} {row : ℕ → TableRow} {before : Memory w} (teams : R+1 = tab.teams)
    (widths : L.width = tableWidth tab row teams) (al : tab.Allocated w) (fit : tab.RowsFit w row)
    (base : (A.pub 0).val = tab.frame) (fields : tab.frameFields (readings before))
    (records : tab.recordsMatch row (readings before)) (im : tab.Image row (readings before) (readings A.mem))
    (written : WrittenPlacement tab row before A.pub D pp lp owner origin stride (G.pinLayout u A.ibase A.hbase A.starbase))
    (_inputRoom : (G.processorFields u pin ext A.ibase A.hbase A.starbase).header.length ≤ origin)
    (guess : Fin (R+1) → ℕ → Bool) (shared : Fin tab.count → ℕ → Bool)
    (sub : Pins.SubstitutionAt (G.pinLayout u A.ibase A.hbase A.starbase) (guess u) A.mem)
    {fixed : Block (R+1)} {header : Fin L.header → Bool} {high : Fin (R+1) → Fin (R+1) → ℕ → Bool}
    (checks : Checks L.three L.width fixed header high (tab.recordPayload row (G.assignedRows guess D pp lp shared))
      (L.exteriorEquiv ext)) :
    let rows := tableRange tab A.mem
    let team := directoryFrame A.pub A.mem 0
    SendersMatch rows A.pub A.mem ∧ ∀ k < (directoryFrame A.pub A.mem 13).val,
      (rows k).selected team = some (some .sendData) → ∀ j < (rows k).width.val, ∀ i < k,
        (rows i).protectsCell team ((rows k).source.val+j) ∧ (rows i).protectsCell team ((rows k).senderAddress A.pub A.mem j) := by
  let rows := tableRange tab A.mem
  let team := directoryFrame A.pub A.mem 0
  have count := image_count im al A.pub base fields
  obtain ⟨cols,sources⟩ := written.columns A.mem im
  have one (k : ℕ) (hk : k < (directoryFrame A.pub A.mem 13).val) (sel : (rows k).selected team = some (some .sendData))
      (j : ℕ) (hj : j < (rows k).width.val) :
      A.mem ((rows k).source.val+j) = A.mem ((rows k).senderAddress A.pub A.mem j) ∧
      ∀ i < k, (rows i).protectsCell team ((rows k).source.val+j) ∧ (rows i).protectsCell team ((rows k).senderAddress A.pub A.mem j) := by
    let idx : Fin tab.count := ⟨k,count ▸ hk⟩
    have data : k < (D.directory pp lp).length := by
      by_contra! earlier
      exact not_sender_of_shared _ _ (written.sharedTag A.mem im k earlier idx.isLt) sel
    let i : Fin (D.directory pp lp).length := ⟨k,data⟩
    let raw := (D.directory pp lp)[i.val]
    let a := rows k
    have hr : raw ∈ D.directory pp lp := List.getElem_mem i.isLt
    have src : a.source.val = raw.sourceBase (G.pinLayout u A.ibase A.hbase A.starbase) := sources.source i
    have ej : j < raw.width := (cols.width i) ▸ hj
    obtain ⟨hp,ho⟩ := D.populated_source_bounds pp lp hr written.positive ej
    have proc : D.processors = r := written.dimensions.1
    have lit : D.literal = G.program.length+t := written.dimensions.2
    have own : a.teamA.val = u.val := (congrArg Fin.val (a.sender_endpoints sel).1.symm).trans A.teamWord
    have fromTeam : raw.team = u.val := (sources.team i).symm.trans own
    have bits := G.read_dataBit guess u pin ext A.ibase A.hbase A.starbase A.mem A.physical sub raw fromTeam
      (proc ▸ hp) j (lit ▸ ho)
    let frame := G.transferFrame u L.header A.dst
    have span : ScheduledRange frame L.width a :=
      widths.symm ▸ ScheduledRange.of_table im al fit records frame teams idx.isLt
    obtain ⟨z,ne,p,peer,target,offset,addr,peek⟩ := A.sender_hop written.word a span sel hj
    obtain ⟨_,ha,hb,hw,hord⟩ := tableRange_fields im al records idx.isLt
    have first : (row idx).first = u.val := ha.symm.trans own
    have second : (row idx).second = z.val := hb.symm.trans peer
    have value := checks.hop_payload u _ p
    let pay := tab.recordPayload (N := R+1) row (G.assignedRows guess D pp lp shared)
    have off : p.2.val = tab.ordinal row idx+j := offset.trans (congrArg (·+j) hord)
    have rowVal := (congrArg (fun k => pay (min u p.1) (max u p.1) k) off).trans
      ((congrArg (fun peer => pay (min u peer) (max u peer) (tab.ordinal row idx+j)) target).trans
        (tab.recordPayload_eq row _ u z ne idx first second j (hw ▸ hj)))
    have assigned := value.trans rowVal
    rw [Wiring.assignedRows,dite_eq_left (show idx.val < (D.directory pp lp).length from data)] at assigned
    have matchWord : (A.mem (a.senderAddress A.pub A.mem j)).val = (G.dataBit guess raw j).toNat :=
      peek.trans (congrArg Bool.toNat assigned)
    constructor
    · change A.mem (a.source.val+j) = A.mem (a.senderAddress A.pub A.mem j)
      rw [src,bits]
      exact Fin.ext ((Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le (Nat.one_lt_pow written.word.ne' (by decide : 1<2)))).trans matchWord.symm)
    · have sourceLow := D.source_below pp lp hr written.positive ej _ written.dimensions.1 written.dimensions.2 (tab.readExtent _)
          (tab.readExtent_bounds _).2.1 (tab.readExtent_bounds _).2.2
      intro k' hk'
      exact ⟨written.protects A.mem im k' (hk'.trans idx.isLt) team _ (src ▸ sourceLow),
        written.protects A.mem im k' (hk'.trans idx.isLt) team _ (addr.trans_le (by rw [Pins.ProcessorFields.header_length]; exact (tab.readExtent_bounds _).2.1))⟩
  exact ⟨fun k hk sel j hj => (one k hk sel j hj).1,fun k hk sel j hj => (one k hk sel j hj).2⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionAssignedReturns
section
/-! # Complete native route histories for a fully assigned expansion term -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → ℕ} {origin stride : ℕ}

/-- The actual post-scheduler relay and padding predicates hold on the prescribed
exterior without assuming successful route execution. -/
theorem TransferBank.routing_of_checks (hw : 0 < w) {u : Fin (R+1)} (A : TransferBank G pin ext L.width w L.header u)
    (tab : TableLayout) (row : ℕ → TableRow) (teams : R+1 = tab.teams) (widths : L.width = tableWidth tab row teams)
    {fixed : Block (R+1)} {header : Fin L.header → Bool} {high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool}
    (checks : Checks L.three L.width fixed header high payload (L.exteriorEquiv ext)) :
    routingChecks tab row (G.transferFrame u L.header A.dst) A.pub A.schedule.fit teams A.mem := by
  constructor
  · intro v hv
    have ne : u ≠ v := fun h => hv (congrArg Fin.val h.symm)
    have zero := (A.padding_iff hw v ne).mpr (fun x => checks.2.2.2.2 ⟨blockOf u v ne,x⟩)
    exact widths ▸ zero
  · obtain ⟨frame,T,c,rec,width,off,used,ord⟩ := tab
    change R+1 = T at teams
    subst T
    let l : TableLayout := ⟨frame,R+1,c,rec,width,off,used,ord⟩
    have mat : L.width = l.widthMatrix row := widths
    apply (relayChecks_iff_hops l row L.three u (readings A.pub) (readings A.mem)).mpr
    rw [← mat]
    intro x p
    exact (A.relay_hop_iff hw p).mpr (checks.2.2.2.1 x u p)

/-- Every fixed chronological local slot word has precisely one complete native
route return on the assigned exterior. All sender, relay and padding predicates are
derived from the actual physical inputs and populated row ordinals. The true final
memory, positive sign, exact local word and sparse cost are retained. -/
theorem TransferBank.assigned_slot_returns {u : Fin (R+1)} (A : TransferBank G pin ext L.width w L.header u)
    {tab : TableLayout} {row : ℕ → TableRow} {before : Memory w} (teams : R+1 = tab.teams)
    (widths : L.width = tableWidth tab row teams) (al : tab.Allocated w) (ordered : tab.Ordered) (fit : tab.RowsFit w row)
    (base : (A.pub 0).val = tab.frame) (fields : tab.frameFields (readings before))
    (records : tab.recordsMatch row (readings before))
    (frame : (G.transferFrame u L.header A.dst).At (readings A.pub) (readings before))
    (capacity : ∀ x y, L.header+legLoad al.teamCount (tab.widthMatrix row) x y+
      legLoad al.teamCount (tab.widthMatrix row) y x ≤ (G.transferFrame u L.header A.dst).capacity)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) {log t'}
    (scheduled : Runs A.pub mac scheduleTable s before log t' A.mem)
    (written : WrittenPlacement tab row before A.pub D pp lp owner origin stride (G.pinLayout u A.ibase A.hbase A.starbase))
    (inputRoom : (G.processorFields u pin ext A.ibase A.hbase A.starbase).header.length ≤ origin)
    (guess : Fin (R+1) → ℕ → Bool) (shared : Fin tab.count → ℕ → Bool)
    (sub : Pins.SubstitutionAt (G.pinLayout u A.ibase A.hbase A.starbase) (guess u) A.mem)
    {fixed : Block (R+1)} {header : Fin L.header → Bool} {high : Fin (R+1) → Fin (R+1) → ℕ → Bool}
    (checks : Checks L.three L.width fixed header high (tab.recordPayload row (G.assignedRows guess D pp lp shared))
      (L.exteriorEquiv ext)) :
    let rows := tableRange tab A.mem
    let team := directoryFrame A.pub A.mem 0
    ∃ E : LocalSlots rows A.pub A.mem ≃ Returns route A.pub mac s before, ∀ b,
      (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
      (E b).val.2.2 = tableMemory rows team A.pub A.mem (decodeChoices rows team (List.ofFn b)) tab.count ∧
      traceCost (E b).val.1 ≤ routeSetupBudget tab row (G.transferFrame u L.header A.dst) +
        256*(1+tab.count+∑ i ∈ Finset.range tab.count, (rows i).incident team) ∧
      ∀ e ∈ (E b).val.1, e.sign = .plus := by
  intro rows team
  obtain ⟨_,_,mt,canonical,image,_,all⟩ := route_image_returns tab row A.pub mac s before al ordered fit base fields records
    _ frame A.schedule.fit teams capacity
  obtain ⟨_,_,hm⟩ := canonical.unique_of_deterministic (by decide) scheduled
  subst mt
  have pass := A.routing_of_checks written.word tab row teams widths checks
  have ranges := written.route A.mem image
  obtain ⟨E,eff⟩ := all pass ranges
  obtain ⟨passing,kept⟩ := A.assigned_senders teams widths al fit base fields records image written inputRoom guess shared sub checks
  have count := image_count image al A.pub base fields
  have span {i : ℕ} (hi : i < (directoryFrame A.pub A.mem 13).val) :=
    ScheduledRange.of_table image al fit records (G.transferFrame u L.header A.dst) teams (count ▸ hi)
  have tr : (G.transferFrame u L.header A.dst).teams = tab.teams := teams
  let slots := localSlotsEquiv rows A.pub A.mem A.schedule.frame A.schedule.fit
    (fun i hi => tr ▸ Range.scheduleSeparated_of_ordered image ordered A.pub base fields _ _ (ranges.destinations i (count ▸ hi)))
    (fun _ hi => (span hi).second) kept passing
  exact ⟨slots.trans E,fun b => eff (slots b)⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionAssignedProgram
section
/-! # Forward routing from the populated pre-scheduler RAM -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → ℕ} {origin stride : ℕ}

/-- The real scheduler supplies its own image and initialized physical bank. On the
assigned exterior every local slot word then indexes exactly one return of the whole
route, including the two validation stages and every remote data comparison. -/
theorem assigned_route_from_input (u : Fin (R+1)) (ib hb sb dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (before : Memory w)
    (tab : TableLayout) (row : ℕ → TableRow) (teams : R+1 = tab.teams)
    (widths : L.width = tableWidth tab row teams) (al : tab.Allocated w) (ordered : tab.Ordered) (fit : tab.RowsFit w row)
    (base : (pub 0).val = tab.frame) (fields : tab.frameFields (readings before)) (records : tab.recordsMatch row (readings before))
    (frame : (G.transferFrame u L.header dst).At (readings pub) (readings before))
    (fitFrame : (G.transferFrame u L.header dst).Fits w (pub 0).val)
    (capacity : ∀ x y, L.header+legLoad al.teamCount (tab.widthMatrix row) x y+
      legLoad al.teamCount (tab.widthMatrix row) y x ≤ (G.transferFrame u L.header dst).capacity)
    (physical : (G.processorFields u pin ext ib hb sb).ContainsInput before)
    (inputBefore : (G.processorFields u pin ext ib hb sb).header.length ≤ tab.records)
    (written : WrittenPlacement tab row before pub D pp lp owner origin stride (G.pinLayout u ib hb sb))
    (guess : Fin (R+1) → ℕ → Bool) (shared : Fin tab.count → ℕ → Bool)
    (sub : Pins.SubstitutionAt (G.pinLayout u ib hb sb) (guess u) before)
    (subBefore : ib+(G.pinLayout u ib hb sb).count ≤ tab.records)
    {fixed : Block (R+1)} {header : Fin L.header → Bool} {high : Fin (R+1) → Fin (R+1) → ℕ → Bool}
    (checks : Checks L.three L.width fixed header high (tab.recordPayload row (G.assignedRows guess D pp lp shared))
      (L.exteriorEquiv ext)) :
    ∃ mt : Memory w, (∃ log t', Runs pub mac scheduleTable s before log t' mt) ∧
      tab.Image row (readings before) (readings mt) ∧
      let rows := tableRange tab mt
      let team := directoryFrame pub mt 0
      ∃ E : LocalSlots rows pub mt ≃ Returns route pub mac s before, ∀ b,
        (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
        (E b).val.2.2 = tableMemory rows team pub mt (decodeChoices rows team (List.ofFn b)) tab.count ∧
        traceCost (E b).val.1 ≤ routeSetupBudget tab row (G.transferFrame u L.header dst) +
          256*(1+tab.count+∑ i ∈ Finset.range tab.count, (rows i).incident team) ∧
        ∀ e ∈ (E b).val.1, e.sign = .plus := by
  obtain ⟨log,t',mt,scheduled,_,_,image⟩ := scheduleTable_image pub mac s before tab row al fit base fields records
  change tab.Image row (readings before) (readings mt) at image
  let A := TransferBank.ofScheduled pub u ib hb sb dst teams widths image al ordered base fields frame fitFrame capacity
    physical inputBefore
  have room : (G.processorFields u pin ext ib hb sb).header.length ≤ origin := by
    obtain ⟨_,rec,ws,off,use⟩ := ordered
    have after := written.after
    omega
  have prepared : Pins.SubstitutionAt (G.pinLayout u ib hb sb) (guess u) mt := by
    intro x hx
    have h := image.before_records ordered (by omega : ib+x < tab.records)
    exact (Fin.ext h).trans (sub x hx)
  exact ⟨mt,⟨log,t',scheduled⟩,image,A.assigned_slot_returns teams widths al ordered fit base fields records frame capacity mac s scheduled
    written room guess shared prepared checks⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionReverseSend
section
/-! # Every actual hop of a returned nonlocal data row carries the forced input bit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing



variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {ib hb sb : Fin (R+1) → ℕ}
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "Delivery" => ReturnedDelivery G pin ext L D pp lp owner origin stride H PL

/-- A returning sender's actual comparison forces the originally programmed literal
or prepared substitute on the precisely identified exterior hop. The argument is
an arbitrary hop with the scheduled endpoints and ordinal, as needed to invert
`TableLayout.recordBitsEquiv` on all exterior positions. -/
theorem ReturnedDelivery.remote_data_hop (f : Delivery) (guess : Fin (R+1) → ℕ → Bool)
    {u v : Fin (R+1)} (p : Hop L.three L.width u v) (sub : Pins.SubstitutionAt (PL u) (guess u) (H u).initial)
    (i : Fin (D.directory pp lp).length) (j : Fin (D.directory pp lp)[i.val].width)
    (first : (f.row i).first = u.val) (second : (f.row i).second = p.1.val)
    (ord : p.2.val = f.table.ordinal f.row i+j.val) :
    (L.exteriorEquiv ext).hop u v p = G.dataBit guess (D.directory pp lp)[i.val] j.val := by
  let raw := (D.directory pp lp)[i.val]
  let a := (H u).rows i
  have reach := i.isLt.trans_le (f.placed u).count
  obtain ⟨_,ha,hpeer,_,ho⟩ := tableRange_fields (f.image u) f.allocated (f.records u) (i.isLt.trans_le f.prefixCount)
  rw [← f.ranges u] at ha hpeer ho
  have srcTeam : a.teamA.val = u.val := ha.trans first
  have dstTeam : a.teamB.val = p.1.val := hpeer.trans second
  have own : (H u).team = a.teamA := Fin.ext ((f.bank u).team.trans srcTeam.symm)
  obtain ⟨ne,relay⟩ := hop_relay p
  have remote : a.teamA ≠ a.teamB := fun h => ne (Fin.ext (srcTeam.symm.trans ((congrArg Fin.val h).trans dstTeam)))
  have sel : a.selected (H u).team = some (some .sendData) :=
    own ▸ sendingData f.word ((f.placed u).columns.kind i) remote
  have hj : j.val < a.width.val := ((f.placed u).columns.width i).symm ▸ j.isLt
  have checked := (H u).word.property i reach sel j hj
  let A := (f.bank u).before (f.placed u) reach.le
  have args : A.pub = (H u).pub := (f.bank u).args
  have offset : a.ordinal.val+j.val = p.2.val := (congrArg (·+j.val) ho).trans ord.symm
  have own0 : frameField (readings A.pub) (readings A.mem) 0 = u.val := A.schedule.frame.1
  have num : frameField (readings A.pub) (readings A.mem) 1 = R+1 := A.schedule.frame.2.1
  have addr : a.senderAddress (H u).pub A.mem j = routedAddress (readings A.pub) (readings A.mem) u v p.1
      (p.2.val/(R+1-2)) := by
    calc _ = a.senderAddress A.pub A.mem j := congrArg (fun x => a.senderAddress x A.mem j) args.symm
         _ = _ := by simp only [Range.senderAddress,own0,num,dstTeam,offset,endpointRelay_eq L.three ne,relay]
  change A.mem (a.source.val+j.val) = A.mem (a.senderAddress (H u).pub A.mem j.val) at checked
  rw [addr] at checked
  have physical := A.read_source_hop f.word p
  have source : a.source.val = raw.sourceBase (PL u) := (f.placed u).sources.source i
  have hteam : raw.team = u.val := ((f.placed u).sources.team i).symm.trans srcTeam
  have low := D.source_below pp lp (List.getElem_mem i.isLt) f.positive j.isLt (PL u) (f.dimensions u).1 (f.dimensions u).2
    (f.table.readExtent (PL u)) (f.table.readExtent_bounds _).2.1 (f.table.readExtent_bounds _).2.2
  obtain ⟨hp,hbit⟩ := D.populated_source_bounds pp lp (List.getElem_mem i.isLt) f.positive j.isLt
  have pc : D.processors = r := (f.dimensions u).1
  have lc : D.literal = G.program.length+t := (f.dimensions u).2
  have bit := G.read_dataBit guess u pin ext (ib u) (hb u) (sb u) (H u).initial (f.loaded u) sub raw hteam
    (pc ▸ hp) j (lc ▸ hbit)
  have initial : A.mem (a.source.val+j.val) = (H u).initial (raw.sourceBase (PL u)+j.val) := by
    rw [source]; exact (f.placed u).before_low reach.le low
  have compare := (congrArg Fin.val checked).symm.trans (congrArg Fin.val (initial.trans bit))
  rw [Fin.val_ofNat,Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le (Nat.one_lt_pow f.word.ne' (by decide : 1<2)))] at compare
  exact (show Function.Injective Bool.toNat by decide) (physical.symm.trans compare)

/-- Either endpoint of any data descriptor forces the same concrete input bit.
The reversed leg follows from the successful native relay comparison. -/
theorem ReturnedDelivery.data_pair_value (f : Delivery) (guess : Fin (R+1) → ℕ → Bool)
    (sub : ∀ u, Pins.SubstitutionAt (PL u) (guess u) (H u).initial)
    {u v : Fin (R+1)} (p : Hop L.three L.width u v)
    (i : Fin (D.directory pp lp).length) (j : Fin (D.directory pp lp)[i.val].width)
    (ends : (f.row i).first = u.val ∧ (f.row i).second = p.1.val ∨
      (f.row i).first = p.1.val ∧ (f.row i).second = u.val)
    (ord : p.2.val = f.table.ordinal f.row i+j.val) :
    (L.exteriorEquiv ext).hop u v p = G.dataBit guess (D.directory pp lp)[i.val] j.val := by
  rcases ends with ⟨first,second⟩ | ⟨first,second⟩
  · exact f.remote_data_hop guess p (sub u) i j first second ord
  · exact (((f.relay v).relay_hop_iff f.word p).mp (f.checked u v p)).trans
      (f.remote_data_hop guess (otherHop L.three L.width p) (sub p.1) i j first second ord)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionEarlyWorkspace
section
/-! # The actual demand directory before the geometry output and cell-placement tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open Filter TeamScales Packing.Directory
open GeometryAdviceRate (packetWords)

/-- A private site contributes two slice records. The initial site block width `g`
satisfies `r*t₀ ≤ V*g` since the initial slot sequence contains the literal field of
every processor. This bounds all live slices by their actual site count. -/
theorem demand_reserve_le {D : Packing.Directory.Layout} {packs V r : ℕ}
    (procs : D.processors = r) (count : D.entries = packs*V)
    (fields : D.fields = 2) (block : 0 < D.block) (slots : r*D.literal ≤ V*D.block) :
    7*D.candidates ≤ 14*(packs*V+D.teams*(V+2*r)) := by
  have h : r*(D.literal/D.block) ≤ V := by
    apply Nat.le_of_mul_le_mul_right (c := D.block) _ block
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)).trans slots
  calc
    _ = 14*(packs*V+D.teams*(r*(D.literal/D.block)+2*r)) := by
      rw [Layout.candidates,procs,count,fields]; ring
    _ ≤ _ := by gcongr

/-- The initial site count and the pack growth from (7.1) give sublinear space per
processor for all seven words of every unfiltered demand candidate. -/
theorem eventually_raw_demand {α τ : ℝ} (ha : 0 < α) (ha' : α < 1/1000) (ht : 0 ≤ τ)
    {K : ℕ} (hK : 1 ≤ K) (growth : τ*Real.logb 2 K ≤ α) (A : ℝ) (factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (r V : ℕ) (D : Packing.Directory.Layout),
      D.teams = teams α τ K n → D.processors = r → D.entries = K^epochs τ n*V → D.fields = 2 →
      0 < D.block → r*D.literal ≤ V*D.block → (V:ℝ) ≤ A*r*(n:ℝ)^(9/10:ℝ) →
      factor*(7*D.candidates) ≤ r*n := by
  have gap := eventually_rpow_gap (by linarith : 2*α+(9/10:ℝ) < 1) ((factor:ℝ)*14*(2*(abs A)+2))
  filter_upwards [gap,eventually_ge_atTop 1] with n large hn
  intro r V D ts ps cnt fs bk slots cap
  let low : ℝ := (n:ℝ)^(9/10:ℝ)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n:ℝ) := by linarith
  have one : 1 ≤ low := Real.one_le_rpow hn' (by norm_num)
  have small : 1 ≤ width n α := Nat.le_floor (by simpa using Real.one_le_rpow hn' ha.le)
  have room : (D.teams:ℝ) ≤ (n:ℝ)^(2*α) := ts ▸ teams_le hK hn ht growth
  have packs : K^epochs τ n ≤ D.teams := ts ▸ Nat.le_mul_of_pos_left _ small
  have copies : (↑(K^epochs τ n):ℝ) ≤ (n:ℝ)^(2*α) := (show (↑(K^epochs τ n):ℝ) ≤ D.teams by exact_mod_cast packs).trans room
  have hv : (V:ℝ) ≤ (abs A)*r*low := cap.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self A) (Nat.cast_nonneg r)) (by positivity : 0 ≤ (n:ℝ)^(9/10:ℝ)))
  have vr : (V:ℝ)+2*r ≤ ((abs A)+2)*r*low := by
    calc
      _ ≤ (abs A)*r*low+2*r*low := add_le_add hv (le_mul_of_one_le_right (by positivity) one)
      _ = _ := by ring
  have raw := demand_reserve_le ps cnt fs bk slots
  have hraw : (7*D.candidates : ℝ) ≤ 14*((K^epochs τ n:ℕ)*(V:ℝ)+D.teams*(V+2*(r:ℝ))) := by exact_mod_cast raw
  rw [Real.rpow_one] at large
  have target : (factor:ℝ)*(7*D.candidates) ≤ (r:ℝ)*n := by
    calc
      _ ≤ (factor:ℝ)*(14*((K^epochs τ n:ℕ)*(V:ℝ)+D.teams*(V+2*(r:ℝ)))) := mul_le_mul_of_nonneg_left hraw (Nat.cast_nonneg factor)
      _ ≤ (factor:ℝ)*(14*((n:ℝ)^(2*α)*((abs A)*r*low)+(n:ℝ)^(2*α)*(((abs A)+2)*r*low))) := by gcongr
      _ = (r:ℝ)*(((factor:ℝ)*14*(2*(abs A)+2))*(n:ℝ)^(2*α+(9/10:ℝ))) := by
        dsimp only [low]; rw [Real.rpow_add hnpos]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left large (Nat.cast_nonneg r)
  exact_mod_cast target

/-- The end of the real packed-word geometry allocation consumes at most six times
its serialized bit count after the unfiltered demand reserve. -/
theorem geometry_stop_le (base rows u k o b w : ℕ) (hb : 1 ≤ b) (hw : 1 ≤ w) :
    GeometryAdvice.Allocation.stop (base+7*rows) u k o b w ≤
      base+7*rows+6*(packetWords k u o b*w) := by
  have ho : o ≤ o*b := Nat.le_mul_of_pos_right _ hb
  have n : 8+4*k+2*u+o*(b+1) ≤ 2*packetWords k u o b := by
    rw [Nat.mul_add,Nat.mul_one]; unfold packetWords; omega
  apply (GeometryAdvice.Allocation.stop_le ..).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ (2*packetWords k u o b)*(3*w) := by gcongr; omega
    _ = _ := by ring

/-- With the directory at the first free address and geometry placed immediately
after its maximum capacity, their combined end and all intervening writes fit below
the machine word modulus. The remaining interval beyond this end can be made any
fixed fraction of the reserved `r*n` words. -/
theorem eventually_geometry_stop {α τ : ℝ} (ha : 0 < α) (ha' : α < 1/1000) (ht : 0 ≤ τ)
    {K : ℕ} (hK : 1 ≤ K) (growth : τ*Real.logb 2 K ≤ α) (A : ℝ) (factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (r V base u k o b w : ℕ) (D : Packing.Directory.Layout),
      D.teams = teams α τ K n → D.processors = r → D.entries = K^epochs τ n*V → D.fields = 2 →
      0 < D.block → r*D.literal ≤ V*D.block → (V:ℝ) ≤ A*r*(n:ℝ)^(9/10:ℝ) →
      1 ≤ b → 1 ≤ w → packetWords k u o b*w ≤ r*width n (95/100:ℝ) →
      let stop := GeometryAdvice.Allocation.stop (base+7*D.candidates) u k o b w
      factor*(stop-base) ≤ r*n ∧ (0 < factor → base+r*n < 2^w → stop < 2^w) := by
  have geom := eventually_rpow_gap (by norm_num : (95/100:ℝ) < 1) ((factor:ℝ)*12)
  filter_upwards [eventually_raw_demand ha ha' ht hK growth A (2*factor),geom] with n raw room
  intro r V base u k o b w D ts ps cnt fs bk lit cap hb hw serialized stop
  have rc := raw r V D ts ps cnt fs bk lit cap
  rw [Real.rpow_one] at room
  have half : 12*factor*width n (95/100:ℝ) ≤ n := by
    have round : (width n (95/100:ℝ):ℝ) ≤ (n:ℝ)^(95/100:ℝ) := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    rw [Nat.mul_comm 12 factor]
    exact_mod_cast (mul_le_mul_of_nonneg_left round (show 0 ≤ (factor:ℝ)*12 by positivity)).trans room
  have gc : 2*factor*(6*(packetWords k u o b*w)) ≤ r*n := by
    calc
      _ ≤ 2*factor*(6*(r*width n (95/100:ℝ))) := by gcongr
      _ = r*(12*factor*width n (95/100:ℝ)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ half
  have endRoom := geometry_stop_le base D.candidates u k o b w hb hw
  change stop ≤ base+7*D.candidates+6*(packetWords k u o b*w) at endRoom
  have scale : 2*factor*(stop-base) ≤ 2*(r*n) := by
    calc
      _ ≤ 2*factor*(7*D.candidates+6*(packetWords k u o b*w)) := by gcongr; omega
      _ = 2*factor*(7*D.candidates)+2*factor*(6*(packetWords k u o b*w)) := Nat.mul_add ..
      _ ≤ _ := by omega
  have bound : factor*(stop-base) ≤ r*n := by rw [Nat.mul_assoc] at scale; omega
  exact ⟨bound,fun pos fit => by have h := (Nat.le_mul_of_pos_left (stop-base) pos).trans bound; omega⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionCoverWorkspace
section
/-! # Demand and geometry scratch for the actual rounded initial product cover -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open Filter TeamScales Packing
open GeometryAdviceRate (packetWords)

/-- The unfiltered demand rows are placed at the true startup end. The subsequent
geometry packet and its outputs therefore stay addressable at the actual initial
cover depth and ceiling block width. The estimate uses the full count of occupied
processor slots, including at least all literal slots. -/
theorem eventually_cover_workspace (I : Type) [Fintype I] [Nonempty I]
    {α τ : ℝ} (ha : 0 < α) (ha' : α < 1/1000) (ht : 0 < τ) (hts : τ < α/100)
    {K : ℕ} (hK : 1 ≤ K) (fan : τ*Real.logb 2 K ≤ α) (factor : ℕ) (positive : 0 < factor) :
    ∀ᶠ n : ℕ in atTop, ∀ (r header copied w slots u k o b : ℕ) (D : Directory.Layout),
      0 < r → 0 < slots → r*literal α n ≤ slots → slots ≤ r*n →
      let N := teams α τ K n
      let V := CoverScale.sites I (CoverScale.initialDepth I r n)
      let arena : StartupArena := ⟨N,r,literal α n,link (τ/5) N n,header,copied⟩
      D.teams = N → D.processors = r → D.entries = K^epochs τ n*V → D.fields = 2 →
      D.block = blockWidth slots V → D.literal = literal α n →
      header ≤ r*arena.link → copied ≤ r*block (τ/5) n → logWidth r n ≤ w → 1 ≤ b → 1 ≤ w →
      packetWords k u o b*w ≤ r*width n (95/100:ℝ) →
      let fresh := arena.next+7*D.candidates
      let stop := GeometryAdvice.Allocation.stop fresh u k o b w
      arena.frame+112 ≤ arena.next ∧ arena.next+7*D.candidates = fresh ∧
      factor*(stop-arena.next) ≤ r*n ∧ stop < 2^w := by
  have cover := eventually_rpow_gap (by norm_num : (0:ℝ) < 9/10) (CoverScale.sites I 1)
  have stages := eventually_geometry_stop ha ha' ht.le hK fan 1 factor
  have blocks := Diagonal.ExternalSew.eventually_block_fields I ha ha' ht.le hts hK fan
  have arenas := StartupArena.eventually_fits (by linarith : 0<τ/5) (by linarith : τ/5≤α)
  filter_upwards [cover,stages,blocks,arenas,eventually_many_teams ha τ hK 3] with n cn ns nb na three
  intro r header copied w slots u k o b D hr hs enough short N V arena team procs entries fields width lit
    hdr packet wide hb hw data fresh stop
  have ci : (CoverScale.sites I 1 : ℝ) ≤ (r:ℝ)*(n:ℝ)^(9/10:ℝ) := by
    rw [Real.rpow_zero,mul_one] at cn
    exact cn.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hr))
  have cap := (CoverScale.initial_sites I ci).2
  obtain ⟨gpos,blockFits,_,_⟩ := nb r hr slots hs short
  have a := na r N header copied w hr three hdr packet wide
  have cost := ns r V arena.next u k o b w D team procs entries fields (width ▸ gpos)
    (lit ▸ (enough.trans (width ▸ blockFits))) (by simpa only [one_mul] using cap) hb hw data
  refine ⟨?_,rfl,cost.1,cost.2 positive a.2⟩
  dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
  omega

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderInstallExtension
section
/-! # Pinned operands for the cube's secondary-header constructor

The additional three scalar words in the ordinary 81-word extension hold
the block count, the length of the geometry profile, and the physical
declaration cap. The cube uses its existing alphabet, dimension, block
width and header-pointer words. The geometry reader installs its own
disjoint fields on the same extension.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM DiagonalResidueRAM TeamContraction.JointHeader
open TeamContraction.ProcessorSlots

/-- Scalar values used by the secondary header bootstrap, indexed by their
absolute primary frame field. -/
def operand (header d a bc blocks profile cap field : ℕ) : Option ℕ :=
  match field with
  | 59 => some d
  | 60 => some a
  | 61 => some bc
  | 63 => some header
  | 109 => some blocks
  | 110 => some profile
  | 111 => some cap
  | _ => none

/-- Fill the seven cube scalar fields, retaining all other physical operands
including the power table in field 62. -/
def pinFields {w : ℕ} (old : Fin 81 → Word w) (header d a bc blocks profile cap : ℕ)
    (j : Fin 81) : Word w :=
  match operand header d a bc blocks profile cap (j.val+31) with
  | some v => word w v
  | none => old j

/-- All other extension slots, including the power table and placement arrays,
retain the values supplied by the caller. -/
theorem pinFields_other {w : ℕ} (old : Fin 81 → Word w) (header d a bc blocks profile cap : ℕ)
    (j : Fin 81) (outside : j.val+31 ∉ [59,60,61,63,109,110,111]) :
    pinFields old header d a bc blocks profile cap j = old j := by
  have h : operand header d a bc blocks profile cap (j.val+31) = none := by
    unfold operand
    split <;> simp_all
  simp [pinFields,h]

/-- Put the secondary header immediately after the geometry allocation and
fill both parts of the actual processor's extended frame. -/
def jointFields {w : ℕ} (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    (d n blocks b h s : ℕ) : Fin 81 → Word w :=
  GeometryAdvice.Allocation.fields
    (pinFields old (GeometryAdvice.Allocation.stop fresh profile gates outputs width w)
      d (n+1) (h*b) blocks profile (Cube.Physical.declarationCap n d blocks b h s))
    fresh profile gates outputs width off ell

/-- Any resident copy of the chosen joint extension supplies the prescribed cube scalars. -/
theorem resident_operand_at {w : ℕ} (pub : Arg → Word w) (m : Memory w)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h s : ℕ)
    {field value : ℕ}
    (installed : ∀ j : Fin 81, 31+j.val=field → m ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j)
    (chosen : operand (GeometryAdvice.Allocation.stop fresh profile gates outputs width w)
      d (n+1) (h*b) blocks profile (Cube.Physical.declarationCap n d blocks b h s) field = some value)
    (fit : value < 2^w) : readings m ((pub 0).val+field) = value := by
  have hfield : field ∈ [59,60,61,63,109,110,111] := by
    unfold operand at chosen
    split at chosen <;> simp_all
  have fieldBounds : 31 ≤ field ∧ field ≤ 111 := by simp at hfield; omega
  let j : Fin 81 := ⟨field-31,by omega⟩
  have e : j.val+31 = field := by dsimp [j]; omega
  have hgeo : j.val+31 ∉ [96,97,98,99,100,101,104,105,106,107,108] := by
    simp [e] at hfield ⊢
    omega
  have raw := installed j (by omega)
  unfold jointFields at raw
  rw [GeometryAdvice.Allocation.fields_other _ _ _ _ _ _ _ _ j hgeo] at raw
  simp only [pinFields,e,chosen] at raw
  have eqn : (pub 0).val+31+j.val = (pub 0).val+field := by omega
  rw [eqn] at raw
  exact (congrArg Fin.val raw).trans (word_val w value fit)

/-- Read from a complete freshly installed extension. -/
theorem resident_operand {w : ℕ} (pub : Arg → Word w) (m : Memory w)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h s : ℕ)
    (installed : ∀ j : Fin 81, m ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j)
    {field value : ℕ} (chosen : operand (GeometryAdvice.Allocation.stop fresh profile gates outputs width w)
      d (n+1) (h*b) blocks profile (Cube.Physical.declarationCap n d blocks b h s) field = some value)
    (fit : value < 2^w) : readings m ((pub 0).val+field) = value :=
  resident_operand_at pub m old fresh profile gates outputs width off ell d n blocks b h s (fun j _ => installed j) chosen fit

/-- Readback of any pinned cube scalar from the real processor startup,
after the residue, reference and geometry extensions have been jointly installed. -/
theorem boot_operand {w D : ℕ} {L : Pins.Layout} {F : Pins.ProcessorFields L}
    {f : BroadcastFrame} {A : AdviceLayout} {p : ReferencePacket w D}
    {pub : Arg → Word w} {bits : List Bool} {reg : Bank w} {m : Memory w}
    (boot : BootHeaderState F f A p pub bits reg m)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h s : ℕ)
    (pins : p.extension = jointFields old fresh profile gates outputs width off ell d n blocks b h s)
    {field value : ℕ} (chosen : operand (GeometryAdvice.Allocation.stop fresh profile gates outputs width w)
      d (n+1) (h*b) blocks profile (Cube.Physical.declarationCap n d blocks b h s) field = some value)
    (fit : value < 2^w) : readings m ((pub 0).val+field) = value := by
  exact resident_operand pub m old fresh profile gates outputs width off ell d n blocks b h s
    (fun j => (boot.extension j).trans (congrFun pins j)) chosen fit

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderInstallBoot
section
/-! # Physical cube-header inputs at the end of the booted geometry allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM TeamContraction.JointHeader TeamContraction.ProcessorSlots

/-- Place the cube's secondary header after every geometry gate, gathered
output, deinterleaved bit, and packed program word. -/
def geometryInputs (fresh profile gates outputs width w d n blocks b h s : ℕ) : Inputs :=
  ⟨GeometryAdvice.Allocation.stop fresh profile gates outputs width w, d, n+1, blocks,
    profile, Cube.Physical.declarationCap n d blocks b h s⟩

/-- The loaded constructor state from the jointly placed 81-word extension. -/
theorem resident_inputs {w : ℕ} (pub : Arg → Word w) (m : Memory w)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h s : ℕ)
    (installed : ∀ j : Fin 81, m ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j)
    {selectorBits : ℕ} (room : (geometryInputs fresh profile gates outputs width w d n blocks b h s).Fits
      w n selectorBits (pub 0).val)
    (profileFit : profile < 2^w) (blockFit : h*b < 2^w) :
    (geometryInputs fresh profile gates outputs width w d n blocks b h s).Loaded (readings pub) (readings m) ∧
    frameField (readings pub) (readings m) 61 = h*b := by
  let l := geometryInputs fresh profile gates outputs width w d n blocks b h s
  have h0 : l.header < 2^w := by have := room.bank; dsimp only [Inputs.packetBase] at this; exact (by dsimp [l]; omega)
  have hD : d < 2^w := by
    have hs : d*d < 2^w := room.square
    by_cases hd : d = 0
    · simp [hd]
    · exact (Nat.le_mul_of_pos_right d (Nat.zero_lt_of_ne_zero hd)).trans_lt hs
  have ha : n+1 < 2^w := by
    have ha := room.bank
    dsimp [Inputs.packetBase,geometryInputs] at ha
    omega
  have hb : blocks < 2^w := by
    have hh : 2*blocks*max 1 (d.choose 2^n) < 2^w := room.packets
    have := Nat.le_mul_of_pos_right (2*blocks) (show 0 < max 1 (d.choose 2^n) by omega)
    omega
  have hc : Cube.Physical.declarationCap n d blocks b h s < 2^w := Nat.lt_of_succ_lt room.cap
  have take (field value : ℕ) := resident_operand pub m old fresh profile gates outputs width off ell d n blocks b h s installed (field := field) (value := value)
  constructor
  · exact ⟨take 63 _ rfl h0, take 59 _ rfl hD,
      take 60 _ rfl ha,take 109 _ rfl hb,
      take 110 _ rfl profileFit,take 111 _ rfl hc⟩
  · exact take 61 _ rfl blockFit

/-- All six native constructor inputs, and the physical scalar-block width,
come from the actual pin-decoded processor extension. -/
theorem boot_inputs {w D : ℕ} {L : Pins.Layout} {F : Pins.ProcessorFields L}
    {f : BroadcastFrame} {A : AdviceLayout} {p : ReferencePacket w D}
    {pub : Arg → Word w} {bits : List Bool} {reg : Bank w} {m : Memory w}
    (boot : BootHeaderState F f A p pub bits reg m)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h s : ℕ)
    (pins : p.extension = jointFields old fresh profile gates outputs width off ell d n blocks b h s)
    {selectorBits : ℕ} (room : (geometryInputs fresh profile gates outputs width w d n blocks b h s).Fits
      w n selectorBits (pub 0).val)
    (profileFit : profile < 2^w) (blockFit : h*b < 2^w) :
    (geometryInputs fresh profile gates outputs width w d n blocks b h s).Loaded (readings pub) (readings m) ∧
    frameField (readings pub) (readings m) 61 = h*b := by
  exact resident_inputs pub m old fresh profile gates outputs width off ell d n blocks b h s
    (fun j => (boot.extension j).trans (congrFun pins j)) room profileFit blockFit

/-- The initialized shared-list prefix is the exact physical selector count
for a distinct symbol row. -/
theorem geometry_selector_length (fresh profile gates outputs width w d n blocks b h s K : ℕ)
    (i : Fin (n+1)) (pair : Cube.Symbols d) :
    (geometryInputs fresh profile gates outputs width w d n blocks b h s).volume n
      (VPVNP.MotifWidths.selectorBits K (Fintype.card (Cube.Edge (n+1))) h) =
    Cube.Physical.rowSelectorBits n d blocks K h i (Sym2.mk pair.val.1 pair.val.2) :=
  (Cube.Physical.Owned.strict_rowSelectorBits K h i pair).symm

/-- The full packet bank and its end sentinel lie beyond both square row
arrays and the directional totals. -/
def bankStop (l : Inputs) (n bankWidth : ℕ) : ℕ :=
  l.packetBase + (l.d*l.d)^(n+1)*2*l.blocks*bankWidth

/-- All global packet-bank blocks use addresses in this one fixed allocation. -/
theorem bankAt_room (l : Inputs) {n w bankWidth : ℕ} (i : Fin (n+1)) (pair : Cube.Symbols l.d)
    (t : Fin (Cube.Physical.Owned.packetTrials n l.d l.blocks)) (positive : 0 < bankWidth)
    (room : bankStop l n bankWidth ≤ 2^w) :
    l.packetBase + Cube.Physical.Owned.trialPacketIndex l.d ((l.d*l.d)^i.val) l.blocks
      pair.val.1.val pair.val.2.val t.val * bankWidth < 2^w :=
  Cube.Physical.Owned.trialPacketBase_lt i pair t positive room

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowGeometrySpace
section
/-! # Native row workspace and arithmetic bounds from the actual geometric arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Tally CubeHeaderInstall

/-- Row setup fields after the secondary header installation and power-table boot. -/
def rowLayout (stat : Inputs) (b h power : ℕ) : OwnedRowSetup.Layout :=
  ⟨stat.d,stat.blocks,h*b,power,stat.header,stat.packetBase⟩

/-- All fixed scalar template words that must fit regardless of the length-dependent geometry. -/
def templateLimit (n b h K s : ℕ) : ℕ :=
  max (max (n+1) s) (max (bankWidth n b h K s) (max (Fintype.card (Selector n K h)) (Fintype.card (Edge (n+1)))))

theorem payload_room (n b h K s : ℕ) : h*b ≤ bankWidth n b h K s ∧ h*s ≤ bankWidth n b h K s := by
  have ep : 0 < Fintype.card (Ends n) := Fintype.card_pos
  have eg : 0 < Fintype.card (Edge (n+1)) := Fintype.card_pos
  have eb := Nat.mul_le_mul_right (h*b) ep
  have es := Nat.mul_le_mul_right (h*s) eg
  change 1*(h*b) ≤ _ at eb
  change 1*(h*s) ≤ _ at es
  rw [one_mul] at eb es
  unfold bankWidth supplyBase
  omega

/-- The complete concrete bank reservation and its scratch sentinel dominate
the variable machine counters, the full label count, and the padded selector
tally. The only additional numeric bound concerns the fixed cube template. -/
theorem space_of_bankStop (stat : Inputs) (w n b h K s power frame : ℕ)
    (axes : stat.a = n+1) (alphabet : 0 < stat.d) (blocks : 0 < stat.blocks)
    (primary : frame+63 < stat.header) (powerEnd : power+n < 2^w)
    (endRoom : bankStop stat n (bankWidth n b h K s)+8+h < 2^w)
    (fixedFit : templateLimit n b h K s < 2^w) (positive : 0 < bankWidth n b h K s) :
    let l := rowLayout stat b h power
    Space l w n b h K s frame (stat.header+13) (stat.header+13+stat.entries) ∧
    stat.d^(n+1) < 2^w ∧ packetTrials n stat.d stat.blocks*(h*s) < 2^w := by
  intro l
  let stride := bankWidth n b h K s
  let radix := stat.d*stat.d
  let cells := radix^(n+1)
  let volume := cells*2*stat.blocks*stride
  have hp : 0 < radix := Nat.mul_pos alphabet alphabet
  have hp' : 0 < cells := pow_pos hp _
  have dims : n+1 < 2^w ∧ s < 2^w ∧ stride < 2^w ∧
      Fintype.card (Selector n K h) < 2^w ∧ Fintype.card (Edge (n+1)) < 2^w := by
    unfold templateLimit at fixedFit
    dsimp only [stride]
    omega
  have arena : stat.packetBase+volume+8+h < 2^w := endRoom
  have volumeFit : volume < 2^w := by omega
  have cellsBound : cells ≤ volume := by
    change cells ≤ cells*2*stat.blocks*stride
    calc cells ≤ cells*2 := by omega
         _ ≤ cells*2*stat.blocks := Nat.le_mul_of_pos_right _ blocks
         _ ≤ cells*2*stat.blocks*stride := Nat.le_mul_of_pos_right _ positive
  have radices : radix^n ≤ cells := Nat.pow_le_pow_right hp (Nat.le_succ _)
  have raw : packetTrials n stat.d stat.blocks ≤ cells*2*stat.blocks :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ radices)
  have allPackets : cells*2*stat.blocks ≤ volume := Nat.le_mul_of_pos_right _ positive
  have bCount : stat.blocks ≤ cells*2*stat.blocks := by
    have u : 1 ≤ cells*2 := by omega
    simpa only [one_mul] using Nat.mul_le_mul_right stat.blocks u
  have fitsB := (Nat.mul_le_mul bCount (payload_room n b h K s).1).trans_lt volumeFit
  have fitsS := (Nat.mul_le_mul raw (payload_room n b h K s).2).trans_lt volumeFit
  have square : radix ≤ cells := by simpa only [pow_one] using Nat.pow_le_pow_right hp (by omega : 1 ≤ n+1)
  have tail : stat.d^n*stat.d^n < 2^w := by
    rw [← mul_pow]
    exact radices.trans_lt (cellsBound.trans_lt volumeFit)
  have hd : stat.d ≤ radix := Nat.le_mul_of_pos_right _ alphabet
  have label : stat.d^(n+1) < 2^w :=
    (Nat.pow_le_pow_left hd (n+1)).trans_lt (cellsBound.trans_lt volumeFit)
  have countA : n+1 ≤ stat.entries := by
    have hh : 1*(n+1) ≤ radix*(n+1) := Nat.mul_le_mul_right (n+1) hp
    simpa only [Inputs.entries,axes,one_mul,radix] using hh
  have afterHead : stat.header+13 ≤ stat.packetBase := by unfold Inputs.packetBase; omega
  have low : stat.header+8 < 2^w := by omega
  have fits : l.Fits w n frame := ⟨by omega,low,powerEnd,square.trans_lt (cellsBound.trans_lt volumeFit),tail,fitsB⟩
  refine ⟨⟨fits,primary,by dsimp only [l,rowLayout]; omega,by omega,?_,?_,
    raw.trans_lt (allPackets.trans_lt volumeFit),(selector_room n b h K s).trans_lt dims.2.2.1,
    dims.2.2.2.1,dims.2.2.1,positive,dims.2.2.2.2,dims.1,dims.2.1⟩,label,fitsS⟩
  · change stat.header+13+stat.entries+stat.d*stat.d*(n+1) ≤ stat.packetBase
    have eq : stat.d*stat.d*(n+1) = stat.entries := by simp only [Inputs.entries,axes]
    rw [eq]
    unfold Inputs.packetBase
    omega
  · rw [head_eq]
    exact endRoom

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeArena
section
/-! # One length-only address allocation for the public and routed cube computation

The secondary header starts at the end of the emitted geometry. The packet and
singleton bits and the directory of owned vertex triples precede all public
tables and ordered pair views. The sparse receiving cell banks follow the
transmission directory and the pair views. Reservation of an unused word
incurs no time cost in the sparse RAM model.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

/-- Length-only cube, geometric directory, and physical receiving-bank dimensions. -/
structure Layout where
  /-- Secondary header placed by the geometry allocator. -/
  header : CubeHeaderInstall.Inputs
  /-- One fewer than the fixed cube dimension. -/
  n : ℕ
  /-- Physical base demand width. -/
  b : ℕ
  /-- Number of edge slots in the fixed identity. -/
  h : ℕ
  /-- Fixed library of cube selectors. -/
  K : ℕ
  /-- Fixed relative supply width. -/
  s : ℕ
  /-- Number of allocated packed cell rows. -/
  cells : ℕ
  /-- Number of geometric cable slots, including empty rows. -/
  cables : ℕ
  /-- Capacity for emitted data and shared-range descriptors. -/
  maxRows : ℕ
  /-- Number of actual communicating teams. -/
  teams : ℕ
  /-- Spacing between the physical cell-input banks. -/
  cellStride : ℕ

/-- Product alphabet cardinality. -/
def Layout.alphabet (l : Layout) := l.header.d^(l.n+1)

/-- The high-water word of the native packet bank, including unused trials. -/
def Layout.packetEnd (l : Layout) :=
  CubeHeaderInstall.bankStop l.header l.n (bankWidth l.n l.b l.h l.K l.s)

/-- Raw singleton bits begin after the row checker’s descriptor and its edge-digit workspace. -/
def Layout.singleBank (l : Layout) := l.packetEnd+8+l.h

/-- Address of the directory of local packet vertices. -/
def Layout.vertexBase (l : Layout) :=
  l.singleBank+l.alphabet^2*(l.header.blocks*(l.h*l.b))

/-- The directory reserves every packet candidate at each outer role and
every binary corner. The accepted traversal writes only owned, valid triples. -/
def Layout.vertexCap (l : Layout) :=
  l.header.d^2*Physical.Owned.packetTrials l.n l.header.d l.header.blocks*2^(l.n+1)

/-- Base of the native label chooser's six arrays, after the vertex triples. -/
def Layout.publicBase (l : Layout) := l.vertexBase+3*l.vertexCap

/-- Head pointers in the public sparse cable incidence lists. -/
def Layout.heads (l : Layout) := l.publicBase+l.cells

/-- Two four-word adjacency nodes per cable slot. -/
def Layout.nodes (l : Layout) := l.heads+l.cells

/-- Delivery totals at each actual receiving cell. -/
def Layout.demands (l : Layout) := l.nodes+8*l.cables

/-- Ordered-pair mean accumulators used in the label chooser. -/
def Layout.cableMean (l : Layout) := l.demands+l.cells

/-- One mean for incoming literal width per label. -/
def Layout.dataMean (l : Layout) := l.cableMean+l.alphabet^2

/-- Directed label-pair widths computed from the chosen labels and physical cables. -/
def Layout.widthBase (l : Layout) := l.dataMean+l.alphabet

/-- One ordinal within a directed pair per geometric cable. -/
def Layout.ordinalBase (l : Layout) := l.widthBase+l.alphabet^2

/-- Little-endian digit place values for each axis. -/
def Layout.powerBase (l : Layout) := l.ordinalBase+l.cables

/-- Team-load histogram starts after the powers. -/
def Layout.groupWeights (l : Layout) := l.powerBase+(l.n+1)

/-- Accumulated group weights for each team. -/
def Layout.teamTotals (l : Layout) := l.groupWeights+l.header.d

/-- Greedy owner numbers for each grouping symbol. -/
def Layout.ownerBase (l : Layout) := l.teamTotals+l.teams

/-- Classification and packet family index of every ordered pair of product labels. -/
def Layout.pairDirectory (l : Layout) := l.ownerBase+l.header.d

/-- Two-word rows giving each cell's assigned team and absolute physical bank. -/
def Layout.hostDirectory (l : Layout) := l.pairDirectory+3*l.alphabet^2

/-- Seven-word transmission rows begin after the physical receiving-cell directory. -/
def Layout.records (l : Layout) := l.hostDirectory+2*l.cells

/-- View of the actual routing table at a particular realized row count. -/
def Layout.table (l : Layout) (frame count : ℕ) :=
  TableLayout.reserve frame l.records l.teams l.maxRows count

/-- Pair views start after all four compiled routing-address arrays. -/
def Layout.pairBase (l : Layout) := TableLayout.reserveEnd l.records l.teams l.maxRows

/-- Each oriented group-pair view has room for its entire transmitted selector
prefix and the largest legal declared crossing suffix. -/
def Layout.pairStride (l : Layout) :=
  l.header.volume l.n (selectorWidth l.n l.K l.h)+l.header.cap+1

/-- First opaque receiving-cell bank. -/
def Layout.cellBank (l : Layout) := l.pairBase+l.header.d^2*l.pairStride

/-- First free address available for the static cube tables or subsequent tasks. -/
def Layout.stop (l : Layout) := l.cellBank+l.cells*l.cellStride

/-- The bounds between the actual computation, singleton bits, vertex triples,
public tables, and ordered streams hold for all dimensions and lengths. -/
theorem Layout.separated (l : Layout) :
    l.packetEnd+8+l.h = l.singleBank ∧ l.singleBank ≤ l.vertexBase ∧
    l.vertexBase+3*l.vertexCap = l.publicBase ∧ l.publicBase ≤ l.pairBase ∧
    l.pairBase+l.header.d^2*l.pairStride = l.cellBank ∧ l.cellBank ≤ l.stop := by
  refine ⟨rfl,Nat.le_add_right ..,rfl,?_,rfl,Nat.le_add_right ..⟩
  simp only [pairBase,TableLayout.reserveEnd,records,hostDirectory,pairDirectory,ownerBase,teamTotals,
    groupWeights,powerBase,ordinalBase,widthBase,dataMean,cableMean,demands,nodes,heads,Nat.add_assoc]
  exact Nat.le_add_right ..

/-- The true routing allocation uses exactly the announced pointers and lies
completely below every ordered pair view. -/
theorem Layout.table_allocated (l : Layout) {w frame count : ℕ} (R : 2 < l.teams)
    (low : frame+31 ≤ l.records) (rows : count ≤ l.maxRows) (high : l.stop < 2^w) :
    (l.table frame count).Allocated w ∧
      (l.table frame count).ordinals+(l.table frame count).count ≤ l.pairBase := by
  have near : l.pairBase ≤ l.stop := by unfold stop cellBank; omega
  exact ⟨TableLayout.reserve_allocated R low rows (near.trans_lt high),TableLayout.reserve_extent rows⟩

/-- Upper bound for every bit in a valid ordered pair view, including a
selector-length prefix and a declared crossing count. -/
theorem Layout.view_lt_cellBank (l : Layout) (x y : Fin l.header.d) {j : ℕ}
    (hj : j < l.pairStride) :
    l.pairBase+l.pairStride*(x.val*l.header.d+y.val)+j < l.cellBank := by
  have ix := x.isLt
  have iy := y.isLt
  have row : x.val*l.header.d+y.val < l.header.d^2 := by
    calc
      _ < (x.val+1)*l.header.d := by rw [Nat.add_mul]; omega
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ ix
  have step := Nat.mul_le_mul_left l.pairStride row
  unfold cellBank
  rw [Nat.mul_comm (l.header.d^2) l.pairStride]
  rw [Nat.mul_succ] at step
  omega

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeArenaPreserve
section
/-! # Reading the original cube tables after emitting and routing physical rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM Transmission Evaluator

/-- The actual cube allocation places the shared views before the opaque
cell inputs. Both lie above every word of the live scheduler and its sources. -/
theorem Layout.bank_bounds (a : Layout) (frame count w : ℕ) (pins : Pins.Layout)
    (rows : count ≤ a.maxRows) (input : pins.processors*pins.stride ≤ a.pairBase)
    (sub : pins.ibase+pins.count ≤ a.pairBase) (fit : a.stop ≤ 2^w) :
    a.pairBase+a.pairStride*a.header.d^2 ≤ a.cellBank ∧
    a.cellBank+a.cells*a.cellStride ≤ 2^w ∧
    (a.table frame count).readExtent pins ≤ a.pairBase := by
  have table := TableLayout.reserve_extent (frame := frame) (records := a.records)
    (R := a.teams) rows
  refine ⟨?_,fit,?_⟩
  · unfold Layout.cellBank
    rw [Nat.mul_comm]
  · change max ((a.table frame count).ordinals+count)
      (max (pins.processors*pins.stride) (pins.ibase+pins.count)) ≤ a.pairBase
    exact max_le table (max_le input sub)

/-- Both true native row writers preserve every earlier word except the
single frame field where they publish the evolving transmission count. -/
theorem emitted_before_records {w : ℕ} (emit : DataWriter.Layout) (pub : Arg → Word w) (m : Memory w)
    {g : BorderVNP.Cube.SharedRows.Layout} {after : ℕ → ℕ}
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) after)
    (frame : g.frame=(pub 0).val) (records : g.records=emit.output) (x : ℕ)
    (lo : x < emit.output) (field : x ≠ (pub 0).val+13) : after x = readings m x := by
  rw [shared.outside x (frame ▸ field) (Or.inl (by unfold BorderVNP.Cube.SharedRows.Layout.address; omega))]
  exact congrArg Fin.val (show DataWriter.publish emit pub m x = m x by
    rw [DataWriter.publish,Function.update_of_ne field,Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl lo)])

/-- Each actual selected transfer protects all words preceding the public
records, including in the shared-first physical allocation. -/
theorem routeRanges_before_records {w : ℕ} {tab : TableLayout} {pub : Arg → Word w} {mt : Memory w}
    (ordered : tab.Ordered) (ranges : RouteRanges tab pub mt) {x i : ℕ} (hx : x < tab.records)
    (hi : i < tab.count) : (tableRange tab mt i).protectsCell (directoryFrame pub mt 0) x := by
  intro mode hs reg hd
  obtain ⟨lo,fit⟩ := ranges.destinations i hi mode hs reg hd
  obtain ⟨_,rec,ws,off,use⟩ := ordered
  exact ⟨fit,Or.inl (by omega)⟩

/-- Preservation for an arbitrary real return of the four-stage native
program. The scheduler image and the sequence of writes are obtained
from the return itself. -/
theorem route_before_records {w : ℕ} (tab : TableLayout) (row : ℕ → TableRow) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (before : Memory w)
    (al : tab.Allocated w) (ordered : tab.Ordered) (rowFit : tab.RowsFit w row)
    (base : (pub 0).val=tab.frame) (fields : tab.frameFields (readings before))
    (records : tab.recordsMatch row (readings before)) (f : BroadcastFrame)
    (im : f.At (readings pub) (readings before)) (fit : f.Fits w (pub 0).val)
    (teams : f.teams=tab.teams) (cap : ∀ u v, f.header+
      Routing.legLoad al.teamCount (tab.widthMatrix row) u v+
      Routing.legLoad al.teamCount (tab.widthMatrix row) v u ≤ f.capacity)
    (safe : ∀ mt, tab.Image row (readings before) (readings mt) → RouteRanges tab pub mt)
    (z : Returns route pub mac s before) {x : ℕ} (hx : x < tab.records) :
    z.val.2.2 x = before x := by
  obtain ⟨h,hpub,_,rows,count,image,_,final,_⟩ := route_history_of_return tab row pub mac s before
    al ordered rowFit base fields records f im fit teams cap safe z
  have written := safe h.initial image
  rw [← final,h.output]
  apply (tableMemory_protected h.rows h.team h.pub h.initial _ h.count x ?_).trans
    (Fin.ext (image.before_records ordered hx))
  intro i hi
  rw [rows]
  change (tableRange tab h.initial i).protectsCell (directoryFrame h.pub h.initial 0) x
  rw [hpub]
  exact routeRanges_before_records ordered written hx (count ▸ hi)

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeArenaFields
section
/-! # Length-only literal fields for the joint cube, routing and lookup allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

/-- Scalar installed at an absolute extended-frame position. The geometric
reconstruction fields, actual header and report-scan controls have their own
encoders and remain available through the caller's vector. -/
noncomputable def Layout.operand (l : Layout) : ℕ → Option ℕ
  | 47 => some (CubeConstants.idBase l.stop l.n l.b l.h l.K l.s)
  | 48 => some l.publicBase
  | 49 => some l.heads
  | 50 => some l.nodes
  | 51 => some l.demands
  | 52 => some l.cableMean
  | 53 => some l.dataMean
  | 56 => some l.alphabet
  | 57 => some l.widthBase
  | 58 => some l.ordinalBase
  | 62 => some l.powerBase
  | 72 => some l.hostDirectory
  | 74 => some l.header.d
  | 75 => some l.groupWeights
  | 76 => some l.teamTotals
  | 77 => some l.ownerBase
  | 78 => some l.vertexBase
  | 79 => some (l.stop+2)
  | 81 => some l.stop
  | 82 => some (l.stop+1)
  | 83 => some (argumentWidth l.n l.b l.h l.K l.s)
  | 84 => some (Fintype.card (Vertex (l.n+1)))
  | 85 => some l.pairBase
  | 86 => some l.pairStride
  | 88 => some l.singleBank
  | 91 => some l.pairDirectory
  | 93 => some (bankWidth l.n l.b l.h l.K l.s)
  | 94 => some (selectorWidth l.n l.K l.h)
  | _ => none

/-- Pack the address choices into the true 81-word literal extension. -/
noncomputable def Layout.extension {w : ℕ} (l : Layout) (old : Fin 81 → Word w) (j : Fin 81) : Word w :=
  (l.operand (31+j.val)).elim (old j) (TeamTapeInputEmit.word w)

/-- The actual memory left by the distributed literal copy and native unpacking
contains the intended operand, provided this particular scalar fits. -/
theorem Layout.read_operand {w : ℕ} (l : Layout) (old : Fin 81 → Word w)
    (m : ℕ → ℕ) (frame : ℕ) (resident : ∀ i : Fin 81, m (frame+31+i.val) = (l.extension old i).val)
    {k x : ℕ} (bounds : 31 ≤ k ∧ k ≤ 111) (operand : l.operand k=some x) (fit : x<2^w) :
    m (frame+k)=x := by
  let i : Fin 81 := ⟨k-31,by omega⟩
  have eq : 31+i.val=k := by dsimp [i]; omega
  have r := resident i
  rw [Nat.add_assoc,eq] at r
  simpa [extension,eq,operand,TeamTapeInputEmit.word,Nat.mod_eq_of_lt fit] using r

/-- Fields outside the joint cube allocation still come from their own
geometry, tally or host-task address vector. -/
theorem Layout.extension_other {w : ℕ} (l : Layout) (old : Fin 81 → Word w) (i : Fin 81)
    (h : l.operand (31+i.val)=none) : l.extension old i = old i := by
  simp [extension,h]

/-- Ordinary public operands controlling the actual contiguous routing table.
A native table starts at its true frame-12 pointer and computes its row count
before using these four address banks. -/
def Layout.bootOperand (l : Layout) (frame : ℕ) : ℕ → Option ℕ
  | 13 => some l.records
  | 14 => some 0
  | 17 => some (l.table frame 0).widths
  | 18 => some (l.table frame 0).offsets
  | 19 => some (l.table frame 0).used
  | 21 => some (l.table frame 0).ordinals
  | _ => none

/-- The six operand values are length-only, including when the emitted
descriptor count differs from the reserved row capacity. -/
theorem Layout.boot_table (l : Layout) (frame count : ℕ) :
    l.bootOperand frame 13=some (l.table frame count).records ∧
    l.bootOperand frame 14=some 0 ∧
    l.bootOperand frame 17=some (l.table frame count).widths ∧
    l.bootOperand frame 18=some (l.table frame count).offsets ∧
    l.bootOperand frame 19=some (l.table frame count).used ∧
    l.bootOperand frame 21=some (l.table frame count).ordinals := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowArena
section
/-! # Local declaration workspace within the full concrete evaluation arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Tally CubeHeaderInstall

/-- The power-table extent follows the entire local checker and lies within
the actual post-geometry cube allocation. -/
theorem arenaExtents (a : CubeArena.Layout) :
    a.header.packetBase ≤ a.packetEnd ∧ a.singleBank ≤ a.powerBase ∧
    a.powerBase+(a.n+1) ≤ a.stop := by
  refine ⟨by simp [CubeArena.Layout.packetEnd,bankStop],?_,?_⟩
  · dsimp [CubeArena.Layout.powerBase,CubeArena.Layout.ordinalBase,CubeArena.Layout.widthBase,
      CubeArena.Layout.dataMean,CubeArena.Layout.cableMean,CubeArena.Layout.demands,
      CubeArena.Layout.nodes,CubeArena.Layout.heads,CubeArena.Layout.publicBase,CubeArena.Layout.vertexBase]
    omega
  · dsimp [CubeArena.Layout.stop,CubeArena.Layout.cellBank,CubeArena.Layout.pairBase,
      TableLayout.reserveEnd,CubeArena.Layout.records,CubeArena.Layout.hostDirectory,
      CubeArena.Layout.pairDirectory,CubeArena.Layout.ownerBase,CubeArena.Layout.teamTotals,
      CubeArena.Layout.groupWeights]
    omega

/-- A single high-water word bound and the fixed-template fit place all local
roles. The same bound covers both the fixed selector loops and the variable
product-label endpoint and trial counters. -/
theorem space_of_arena (a : CubeArena.Layout) (w frame : ℕ)
    (axes : a.header.a = a.n+1) (alphabet : 0 < a.header.d) (blocks : 0 < a.header.blocks)
    (primary : frame+63 < a.header.header) (endRoom : a.stop < 2^w)
    (fixedFit : templateLimit a.n a.b a.h a.K a.s < 2^w)
    (positive : 0 < bankWidth a.n a.b a.h a.K a.s) :
    let stat := a.header
    let l := rowLayout stat a.b a.h a.powerBase
    Space l w a.n a.b a.h a.K a.s frame (stat.header+13) (stat.header+13+stat.entries) ∧
    stat.d^(a.n+1) < 2^w ∧ packetTrials a.n stat.d stat.blocks*(a.h*a.s) < 2^w := by
  obtain ⟨_,ab,high⟩ := arenaExtents a
  apply space_of_bankStop a.header w a.n a.b a.h a.K a.s a.powerBase frame axes alphabet blocks primary
    (by omega)
  · change a.singleBank < 2^w
    omega
  · exact fixedFit
  · exact positive

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostSource
section
/-! # Packed ordinal and source addresses of an owned host-scatter row

A positive-width cable with distinct endpoints has a unique location among the
physical crossings, even when the cable table has holes. Its last occupied slot
bounds the entire copied interval. Every individual source lies in the packet
or singleton allocation below the first vertex triple.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open BorderVNP.Cube BorderVNP.Crossing Physical Physical.Owned NativeIntervals Tally
open HostAddress RoutingISA VPVNP.MotifBase


variable (a : CubeArena.Layout)
variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
variable {N : Network D P bits} {cell : N.Site → Cell} {l : HostScatter.Layout}
variable {il : NativeIntervals.Layout} {before dir mem : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin m ↪o Fin il.count} {cells : Cell ↪ ℕ} {label : Cell → Label (a.n+1) a.header.d}
variable {hz : a.header.d^(a.n+1) = il.alphabet}
variable (data : HostScatter.ResidentRows l il before dir mem a.n a.header.d a.header.blocks a.b a.h a.K a.s)
variable (rows : PhysicalRows N cell il before ord row cells label (productCode a.n a.header.d il.alphabet hz))
variable (img : il.Image before il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
    (crossWidth N cell ∘ ord.symm) u ≤ a.header.blocks*(a.h*a.b))

include data rows in
private theorem owned_crossing {i : ℕ} (hi : i < l.count) {side : Bool} (own : l.Owned mem i side) :
    ∃ e : N.CrossingEdge cell, (row (ord e)).val = i ∧ l.width mem i = N.width e.val := by
  let r : Fin il.count := ⟨i,data.count ▸ hi⟩
  obtain ⟨src,dst,width⟩ := data.endpoints r
  have active : ¬ (il.src before r = il.dst before r ∨ il.width before r = 0) :=
    fun h => h.elim (fun same => own.2.1 (src.trans (same.trans dst.symm)))
      (fun zero => own.1 (width.trans zero))
  have present : r ∈ Set.range row := by
    by_contra missing
    exact active (rows.holes r missing)
  obtain ⟨k,hk⟩ := present
  have columns := rows.cable k
  rw [hk] at columns
  refine ⟨ord.symm k,?_,width.trans ((columns.resolve_right (fun empty => active empty.1)).2.2)⟩
  rw [ord.apply_symm_apply, hk]

include data rows img cap in
/-- The last bit of each positive-width owned crossing is in its padded label-pair interval. -/
theorem host_ordinal (i : ℕ) (hi : i < l.count) (side : Bool) (own : l.Owned mem i side) :
    mem (l.ordinals+i)+l.width mem i ≤ l.blocks*l.bc := by
  obtain ⟨e,atRow,width⟩ := owned_crossing a data rows hi own
  have live : N.width e.val ≠ 0 := width ▸ own.1
  let last : Fin (N.width e.val) := ⟨N.width e.val-1,by omega⟩
  let slot := packedSlotEmbedding N cell ord label a.header.blocks (a.h*a.b) cap ⟨e,last⟩
  have off : slot.2.val = dir (il.ordinals+(row (ord e)).val)+last.val :=
    (rows.packedSlot img _ _ cap e last).2
  have word := data.ordinals (row (ord e))
  rw [atRow] at off word
  have lim := slot.2.isLt
  change slot.2.val < a.header.blocks*(a.h*a.b) at lim
  rw [data.bankShape.1,data.bankShape.2.1,width,word]
  dsimp only [last] at off
  omega

/-- Each packed endpoint address is strictly below the vertex-triple directory. -/
theorem host_address_lt (u v : Label (a.n+1) a.header.d)
    (j : Fin (a.header.blocks*(a.h*a.b))) (side : Bool) :
    address a.header.d (a.n+1) a.header.blocks (a.h*a.b) a.header.packetBase
      (bankWidth a.n a.b a.h a.K a.s) (selectorWidth a.n a.K a.h)
      a.singleBank (code u) (code v) j.val side < a.vertexBase := by
  rw [address_eq_split]
  cases splitSlot a.n a.header.d a.header.blocks (a.h*a.b) ((u,v),j) with
  | inr single =>
    have lim := Nat.mul_le_mul_right (a.header.blocks*(a.h*a.b))
      (Cube.Padding.key_lt single.1.val.1 single.1.val.2)
    rw [Nat.succ_mul] at lim
    have within := single.2.isLt
    simp only [CubeArena.Layout.vertexBase,CubeArena.Layout.alphabet,pow_two]
    omega
  | inl z =>
    obtain ⟨p,x,k⟩ := z
    have lim := Nat.mul_le_mul_right (bankWidth a.n a.b a.h a.K a.s) (LocalRow.index_lt p)
    rw [Nat.succ_mul] at lim
    have slot := (demandOffset_range (K := a.K) (x,side) k).2
    have within : demandOffset a.n a.b a.h a.K (x,side) k < bankWidth a.n a.b a.h a.K a.s := by
      unfold bankWidth
      omega
    have past : a.packetEnd ≤ a.vertexBase := by
      have gap := a.separated
      omega
    unfold CubeArena.Layout.packetEnd CubeHeaderInstall.bankStop at past
    simp only
    omega

include data rows img cap in
/-- Every source bit of the native host copy lies strictly below the first vertex triple. -/
theorem host_source (packet : l.packets = a.header.packetBase) (single : l.singles = a.singleBank)
    (i : ℕ) (hi : i < l.count) (side : Bool) (own : l.Owned mem i side)
    (j : ℕ) (hj : j < l.width mem i) : l.source mem i side j < a.vertexBase := by
  obtain ⟨e,atRow,width⟩ := owned_crossing a data rows hi own
  let bit : Fin (N.width e.val) := ⟨j,width ▸ hj⟩
  have src := data.source_eq rows img cap e bit side
  dsimp only at src
  rw [atRow,packet,single] at src
  exact src.trans_lt (host_address_lt a _ _ _ side)

end FiniteEvaluator.CubeAllocation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAFragmentArena
section
/-! # Address reservations for sparse external-input transport

The emitted quad rows comprise both ends of each geometric cable plus the
genuine surviving free-data intervals. The native bucket groups them by
receiving cell and preserves their order. The length-only compact output
windows may be larger than the streams actually written.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentArena

/-- Scalar input sizes, all fixed before decoding a geometry history. -/
structure Layout where
  /-- First free address after the immutable cube tables. -/
  start : ℕ
  /-- Number of geometric cable slots. -/
  cables : ℕ
  /-- Upper bound on raw literal delivery rows. -/
  deliveries : ℕ
  /-- Number of possible receiving cells. -/
  cells : ℕ
  /-- Address stride between two compressed external streams. -/
  stride : ℕ

/-- Capacity for both cable ends, all literal delivery spans and a terminal word. -/
def Layout.capacity (l : Layout) := 2*l.cables+l.deliveries+1

/-- Absolute address of each physical region, in allocation order. -/
def Layout.quads (l : Layout) := l.start

/-- Two grouping prefix words per cell, after the four-word emitted descriptors. -/
def Layout.pairs (l : Layout) := l.quads+4*l.capacity

/-- Compacted logical-start, actual-source and width triples. -/
def Layout.triples (l : Layout) := l.pairs+2*l.cells

/-- Grouped insertion cursors for the stable bucket pass. -/
def Layout.cursors (l : Layout) := l.triples+3*l.capacity

/-- One variable-length compressed output at each fixed-stride start. -/
def Layout.external (l : Layout) := l.cursors+l.cells

/-- Actual compressed bit count for each owned cell. -/
def Layout.counts (l : Layout) := l.external+l.cells*l.stride

/-- First subsequent memory reservation. -/
def Layout.limit (l : Layout) := l.counts+l.cells+1

/-- Actual scalar words reconstructed at frame-92 controls 28 through 36.
The emitter replaces the initial capacity by the populated row count. -/
def Layout.controls (l : Layout) (old : ℕ → ℕ) : ℕ → ℕ
  | 28 => l.quads | 29 => l.capacity | 30 => l.cells | 31 => l.pairs | 32 => l.triples
  | 33 => l.cursors | 34 => l.external | 35 => l.stride | 36 => l.counts | i => old i

/-- The complete numerical memory span. -/
theorem Layout.footprint (l : Layout) : l.limit = l.start+7*l.capacity+4*l.cells+l.cells*l.stride+1 := by
  simp only [limit,counts,external,cursors,triples,pairs,quads]
  ring

/-- The address allocation, including all unfilled per-cell windows, is
polynomial in the length-only scalar maxima. -/
theorem Layout.polynomial_room (l : Layout) {q : ℕ} (m : l.cables ≤ q) (d : l.deliveries ≤ q)
    (c : l.cells ≤ q) (s : l.stride ≤ q) : l.limit ≤ l.start+32*(q+1)^2 := by
  rw [l.footprint,capacity]
  have prod := Nat.mul_le_mul c s
  nlinarith

end RoutingISA.FragmentArena

end BorderVNP
end Computability
end OAI
end
end
end
