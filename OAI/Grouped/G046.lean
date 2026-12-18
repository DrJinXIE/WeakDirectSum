module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G034
public import OAI.Grouped.G014
public import OAI.Grouped.G039
public import OAI.Grouped.G035
public import OAI.Grouped.G041
public import OAI.Grouped.G040
public import OAI.Fused.W0019
public import OAI.Grouped.G042
public import OAI.Grouped.G037
public import OAI.Grouped.G033
public import OAI.Grouped.G036
public import OAI.Grouped.G006
public import OAI.Grouped.G016
public import OAI.Grouped.G030
public import OAI.Grouped.G018
public import OAI.Fused.B0357
public import OAI.Fused.B0324
public import OAI.Grouped.G032
public import OAI.Fused.B0325
public import OAI.Compact.P051

@[expose] public section

-- CLEAN MODULE OAI.Compact.P071
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubeLabelNetworkRun
section


/-! # Lemma 8.2 on the actual public memory of a packed network

The deterministic program reads the compressed cable and delivery arrays and writes a label
word for each cell. Decoding those words gives the two capacity bounds needed for packet routing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP.BurstRAM RoutingISA Crossing MeanChoice LabelIndex Finset

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)
variable {A : Type*} [Fintype A] (recv : A → Cell) (dataWidth : A → ℕ)

/-- Decode the product label stored at a cell's real output address. -/
def memoryLabel {w k : ℕ} (mt : Memory w) (lab : ℕ) (cells : Cell ≃ Fin k)
    (a d : ℕ) (hd : 0 < d) (c : Cell) : Label (a+1) d :=
  decodeProduct a d hd (Fin.ofNat (d^(a+1)-1+1) (mt (lab+(cells c).val)).val)

/-- Correctness of the complete fixed program on the actual network. Both traffic bounds
apply to the product labels decoded from its output words, and those words are precisely the
chosen numeric labels. -/
theorem native_packed_labels {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (a d : ℕ) (hd : 0 < d) (reg : Bank w) (mem : Memory w) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv dataWidth W M (d^(a+1))) :
    let m := readings mem
    let base := (pub 0).val
    let l := layout base m
    let lab := m (base+48)
    ∀ (ep : Endpoints l m) (cells : Cell ≃ Fin l.cells)
      (edgeOrd : N.CrossingEdge cell ↪ Fin l.cableCount) (dataOrd : A ↪ Fin l.deliveryCount),
      RowPlacement (networkRows N cell recv dataWidth) (fromTables l m ep) cells (edgeOrd.sumMap dataOrd) →
      Allocated l → l.labels = d^(a+1) → lab+l.cells ≤ l.heads → base+56 < l.heads →
      l.dataMean+l.labels ≤ 2^w → wordEnvelope l.labels (inputWidth l m) < 2^w →
      ∃ tr out mt, Runs pub macros directoryProgram reg mem tr out mt ∧
        traceCost tr ≤ directoryTicks l (d^(a+1)-1) m ∧
        (∀ c, (mt (lab+(cells c).val)).val = (meanPackedCodes N cell recv dataWidth
          ((List.finRange l.cells).map cells.symm) (d^(a+1)-1) c).val) ∧
        (∀ u v, Balancing.load (Balancing.cable (fun b : LiveBit N cell => crossSrc N cell b.1)
          (fun b : LiveBit N cell => crossDst N cell b.1) u v) (memoryLabel mt lab cells a d hd) ≤ 4*W/(d^(a+1) : ℕ)^2) ∧
        (∀ u, Balancing.load (Balancing.datum (fun b : Balancing.Bits dataWidth => recv b.1) u)
          (memoryLabel mt lab cells a d hd) ≤ 4*W/(d^(a+1) : ℕ)) ∧ ∀ addr < lab, mt addr = mem addr := by
  intro m base l lab ep cells edgeOrd dataOrd place al hz sep frame addresses cap
  let z := d^(a+1)-1
  have positive := pow_pos hd (a+1)
  have alphabet : l.labels = z+1 := by dsimp [z]; omega
  obtain ⟨tr,out,mt,run,cost,_,labels,off⟩ := native_table_codes pub macros z reg mem ep al alphabet sep frame addresses cap
  change ∀ c : Fin l.cells, (mt (lab+c.val)).val = (tableCodes l m ep z c).val at labels
  have numbers : tableCodes l m ep z = meanPackedCodes N cell recv dataWidth ((List.finRange l.cells).map cells.symm) z ∘ cells.symm := tableCodes_eq_meanPackedCodes N cell recv dataWidth l m ep cells place z
  have trueLabel : memoryLabel mt lab cells a d hd = fun c => decodeProduct a d hd (tableCodes l m ep z (cells c)) := by
    funext c
    unfold memoryLabel
    apply congrArg (decodeProduct a d hd)
    apply Fin.ext
    change (mt (lab+(cells c).val)).val%(z+1) = (tableCodes l m ep z (cells c)).val
    rw [labels (cells c),Nat.mod_eq_of_lt (tableCodes l m ep z (cells c)).isLt]
  obtain ⟨cable,data⟩ := tableCodes_balanced N cell recv dataWidth l m ep cells place a d hd budget
  refine ⟨tr,out,mt,run,cost,?_,trueLabel ▸ cable,trueLabel ▸ data,off⟩
  intro c
  simpa only [numbers,Function.comp_apply,Equiv.symm_apply_apply] using labels (cells c)

/-- The native initialization, trial, and commit clock is strictly below the bound in Lemma
8.2 at the sparse cell and descriptor scales. The threshold is independent of the public
array contents, the team size, and every allocation within the displayed caps. -/
theorem eventually_native_label_ticks {α : ℝ} (hα : 0 < α) (a : ℕ) (small : α*a < 1/10^6)
    (B C : ℕ) : ∀ᶠ n : ℕ in Filter.atTop, ∀ (r degree z : ℕ) (l : Layout) (m : ℕ → ℕ), 1 ≤ r →
      (l.cells : ℝ) ≤ C*r*(n : ℝ)^(9/10 : ℝ) → (degree : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(l.cells+1)*(degree+1) →
      l.labels = labelCount α a n → l.labels = z+1 → (directoryTicks l z m : ℝ) < r*(n : ℝ)^(95/100 : ℝ) := by
  filter_upwards [eventually_scanEnvelope hα a small (600*B) C] with n bound
  intro r degree z l m hr cells sparse counts hlabel hz
  have ticks := directoryTicks_le_envelope l m z B degree hz counts
  rw [hlabel] at ticks
  exact (Nat.cast_le.mpr ticks).trans_lt (bound r l.cells degree hr cells sparse)

end Cube.Physical

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedNativeDemandImage
section


/-! # The geometry invocation installs the fixed signed packet's balancing inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Shortening CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA VPVNP.BurstRAM
open BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

variable {D s n d k w : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}

/-- The actual placement and publication leave the chooser reading the
fixed history's exact incoming rows, physical cell numbers and sparse cable IDs. -/
theorem published_placement {W : ℕ} (l : LabelIndex.Layout) (N : Network D P bits)
    (cell : N.Site → Fin l.cells) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin l.cableCount) (portID : P ↪ Fin n)
    (F : Fields s l.cableCount n l.cells d k w σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (hk : k ≤ w) (wFit : w ≤ W) (cells : 0 < l.cells)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (width : ∀ p, bits (live p) = dir.block) (bounds : dir.DestinationBounds)
    (head gap : ℕ) (before : ℕ → ℕ) (mid : Memory W) :
    let q := privateLayout head l.cables l.cableCount l.cells dir.entries dir.description gap
    let list := rows N cell edgeID portID dir old live gap
    let recv := receiver N cell edgeID portID dir old live gap bounds
    let mem := readings (Directory.ISA.publish mid head l.deliveries list)
    Image F (siteID ∘ old) (portID ∘ live ∘ finProdFinEquiv.symm) x l.cables before →
    q.Image before dir.entries (readings mid) → q.Fits W before →
    list.length = l.deliveryCount → head+9 < l.cables → head+9 < l.deliveries →
    (l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*l.deliveryCount ≤ l.cables) →
    (∀ i : Fin list.length, ∀ b ∈ list[i.val].words, b < 2^W) →
    ∃ (ep : Endpoints l mem) (dataOrd : Fin list.length ≃ Fin l.deliveryCount),
      RowPlacement (networkRows N cell recv (fun i => list[i.val].width)) (fromTables l mem ep)
        (Equiv.refl _) ((CableTriples.wireOrd N cell edgeID).sumMap dataOrd.toEmbedding) := by
  intro q list recv mem img run room count first second clear rawFit
  let ptr := bases l.cables l.cableCount l.cells dir.entries
  let published := dir.directory (Directory.ISA.placement (readings mid) ptr.privatePairs)
    (Directory.ISA.placement (readings mid) ptr.livePairs)
  have eq : list = published := rows_eq_native N cell edgeID portID dir old live gap aux siteID F x head l.cables
    before (readings mid) net code fit bounds width img run room
  let wordsFit (rs : List Directory.Row) := ∀ i : Fin rs.length, ∀ b ∈ rs[i.val].words, b < 2^W
  let image (rs : List Directory.Row) := ∃ r : Fin rs.length → Fin l.cells, (∀ i, (r i).val = rs[i.val].cell) ∧
    ∃ (ep : Endpoints l (readings (Directory.ISA.publish mid head l.deliveries rs)))
      (dataOrd : Fin rs.length ≃ Fin l.deliveryCount), RowPlacement (networkRows N cell r (fun i => rs[i.val].width))
        (fromTables l _ ep) (Equiv.refl _) ((CableTriples.wireOrd N cell edgeID).sumMap dataOrd.toEmbedding)
  have result : image published := after_private_placement l N cell aux siteID edgeID portID F x net code fit hk wFit cells
    dir old live width bounds head gap before mid img run room ((congrArg List.length eq).symm.trans count)
    first second clear ((congrArg wordsFit eq).mp rawFit)
  obtain ⟨r,atRow,ep,ord,models⟩ := (congrArg image eq).mpr result
  have same : r = recv := funext fun i => Fin.ext ((atRow i).trans (receiver_val N cell edgeID portID dir old live gap bounds i).symm)
  exact ⟨ep,ord,same ▸ models⟩


section Chooser

open Diagonal Diagonal.CellEntries

variable {ne np r : ℕ} {K Team : Type} [Field K]
    (l : LabelIndex.Layout) (N : Network D P bits) (cell : N.Site → Fin l.cells)
    (edge : N.Edge ↪ Fin l.cableCount) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (bounds : dir.DestinationBounds) (cube : FixedCube K) (team : Fin (r+1) ≃ Team)
    {d : ℕ} (hd : 0 < d) {volume : ℝ} {cap : ℕ}
local notation "list" => rows N cell edge port dir old live gap
local notation3 (prettyPrint := false) "widths" => fun i : Fin (list).length => (list)[i.val].width
local notation "recv" => receiver N cell edge port dir old live gap bounds

/-- Any chooser pass on the true published row image writes exactly the label
of the fixed signed packet at each physical cell address. -/
theorem packet_label_stored (budget : PackedLabelBudget N cell recv widths volume cap (d^(cube.pred+1)))
    {before : ℕ → ℕ} (ep : Endpoints l before) {dataOrd : Fin (list).length ≃ Fin l.deliveryCount}
    (placed : RowPlacement (networkRows N cell recv widths) (fromTables l before ep) (Equiv.refl _)
      ((CableTriples.wireOrd N cell edge).sumMap dataOrd.toEmbedding))
    {w : ℕ} (mem : Memory w) (lab : ℕ)
    (written : ∀ c : Fin l.cells, (mem (lab+c.val)).val = (tableCodes l before ep (d^(cube.pred+1)-1) c).val)
    (c : Fin l.cells) :
    memoryLabel mem lab (Equiv.refl _) cube.pred d hd c =
      (packet N cell edge port dir old live gap bounds cube team hd budget).label c := by
  have read := decoded_tableCodes N cell recv widths l before ep (Equiv.refl _) placed cube.pred d hd c
  have code : Fin.ofNat (d^(cube.pred+1)-1+1) (mem (lab+c.val)).val =
      tableCodes l before ep (d^(cube.pred+1)-1) c := by
    apply Fin.ext
    rw [Fin.val_ofNat,written,Nat.mod_eq_of_lt (Fin.isLt _)]
  change decodeProduct cube.pred d hd _ = meanPackedLabel N cell recv widths (List.finRange l.cells) cube.pred d hd c
  rw [show Fin.ofNat (d^(cube.pred+1)-1+1) (mem (lab+((Equiv.refl (Fin l.cells)) c).val)).val =
    tableCodes l before ep (d^(cube.pred+1)-1) c from code]
  simpa using read

end Chooser
end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedNativeDemandIntervals
section


/-! # Physical directed interval reads on the same history-only packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Diagonal Diagonal.CellEntries BorderVNP.Cube Cube.Physical Cube.NativeIntervals
open scoped Classical

/-- Every sparse chooser return aligned to these cable addresses uses the
history's fixed increasing enumeration, even across empty address slots. -/
theorem cableOrder_eq_of_aligned {D C ne : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (ord : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)))
    (row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin ne) (aligned : ∀ e, row (ord e) = edge e.val) :
    ord = cableOrder N cell edge := by
  let occupied := Finset.univ.map ((Function.Embedding.subtype (fun e : N.Edge => cell (N.src e) ≠ cell (N.dst e))).trans edge)
  have size : occupied.card = Fintype.card (N.CrossingEdge cell) := by simp [occupied]
  have unique (o : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)))
      (s : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin ne) (agree : ∀ e, s (o e) = edge e.val) :
      s = occupied.orderEmbOfFin size := by
    apply Finset.orderEmbOfFin_unique' size
    intro i
    obtain ⟨e,rfl⟩ := o.surjective i
    rw [agree]
    exact Finset.mem_map.mpr ⟨e,Finset.mem_univ _,rfl⟩
  obtain ⟨r,stored⟩ := cableOrder_stored N cell edge
  have same : row = r := (unique ord row aligned).trans (unique _ r stored).symm
  subst r
  exact Equiv.ext fun e => row.injective ((aligned e).trans (stored e).symm)

variable {D C np r : ℕ} {P Team K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (l : NativeIntervals.Layout)
    (edge : N.Edge ↪ Fin l.count) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (bounds : dir.DestinationBounds)
    (cube : FixedCube K) (teams : Fin (r+1) ≃ Team) {d : ℕ} (hd : 0<d) {volume : ℝ} {cap : ℕ}

local notation "list" => rows N cell edge port dir old live gap
local notation "recv" => receiver N cell edge port dir old live gap bounds
local notation3 (prettyPrint := false) "cost" => fun i : Fin (list).length => (list)[i.val].width
variable (budget : PackedLabelBudget N cell (receiver N cell edge port dir old live gap bounds)
    (fun i : Fin (rows N cell edge port dir old live gap).length => (rows N cell edge port dir old live gap)[i.val].width)
    volume cap (d^(cube.pred+1)))
local notation3 (prettyPrint := false) "packet₀" => packet N cell edge port dir old live gap bounds cube teams hd budget

/-- Both physical end labels and the exact offset stored by the prefix scan
are the address of the very packet used in the signed expansion. -/
theorem packet_interval {before mem : ℕ → ℕ} (ord : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)))
    (row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin l.count) (aligned : ∀ e, row (ord e) = edge e.val)
    (code : Fin C ↪ ℕ) (enc : Label (cube.pred+1) d ↪ Fin l.alphabet)
    (physical : PhysicalRows N cell l before ord row code (meanPackedLabel N cell recv cost (List.finRange C) cube.pred d hd) enc)
    (image : l.Image before l.count mem) (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let s := (packet₀).slot ⟨e,j⟩
    l.key before (edge e.val) = pairCode enc s.1 ∧ s.2.val = mem (l.ordinals+(edge e.val).val)+j.val := by
  obtain rfl := (cableOrder_eq_of_aligned N cell edge ord row aligned).symm
  rw [←aligned e]
  exact PhysicalRows.meanPackedSlot recv cost (List.finRange C) (List.nodup_finRange _) (by ext; simp)
    hd cube.block_pos budget physical image e j

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0035
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockWindows
section
/-! # One set of integer phase windows shared by all evaluating histories

Rounding the uniform public and local scales before selecting a geometry
history allows the pre-call and post-call maxima to be reached on different
private choices. The resulting sum still fits the physical global clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open TeamScales Filter

/-- History-independent integer windows at the exact points used by the
signed body. The two uses of the batch-sized residue allowance bound the
rectangular tally work and the lead reader independently. -/
def uniformWindows (r R X P L K fixed F H : ℕ) : PhaseCharges :=
  ⟨2048*(X+(R+1)^3+2*P+r+1),
    4096*P+K*L,
    (8192+fixed)*P+(1400001000+2*F)*L,
    65*P+(64+2*F+128*H)*L+r,r⟩

/-- All five finite phase allowances of any one physical layout fit the
same five integer windows. The hypotheses bound the inputs, loops and
physical field counts and apply unchanged on other accepted layouts. -/
theorem phaseCharges_le_uniform {r R X P L K fixed F H : ℕ}
    {core geometry V entries cells bundles output desc decl cables U w words powers rectangle reader : ℕ}
    (publicPos : 1 ≤ P) (coreFit : core ≤ 2048*(X+(R+1)^3+2*P+r+1))
    (geometryFit : geometry ≤ P) (reserve : R*V ≤ P) (privateRows : entries ≤ R*V)
    (cellFit : cells ≤ output) (bundlesFit : bundles ≤ output) (outFit : output ≤ P)
    (descFit : desc ≤ P) (declFit : decl ≤ K*L) (cableFit : 82*cables ≤ 4*P)
    (cubeFit : U ≤ 2*L) (wordFit : (w+1)*words ≤ P) (exteriorFit : (w+1)*X ≤ 2*L)
    (powerFit : powers ≤ L) (rectFit : rectangle ≤ r) (readerFit : reader ≤ r) :
    let c := phaseCharges core geometry fixed R V entries cells bundles desc decl cables U F H w words powers X rectangle reader
    let u := uniformWindows r R X P L K fixed F H
    c.core ≤ u.core ∧ c.before ≤ u.before ∧ c.argumentsCalls ≤ u.argumentsCalls ∧ c.finish ≤ u.finish ∧ c.reader ≤ u.reader := by
  dsimp only [phaseCharges,uniformWindows]
  have h := directoryWork_le privateRows cellFit bundlesFit
  have split : directoryWork R V entries cells bundles =
      beforeDirectory R V entries+argumentDirectory cells bundles := by
    unfold directoryWork beforeDirectory argumentDirectory
    omega
  rw [split] at h
  have dir : beforeDirectory R V entries+argumentDirectory cells bundles ≤ 3072*P := by omega
  have base : words ≤ P := (show words ≤ (w+1)*words from Nat.le_mul_of_pos_left _ (by omega)).trans wordFit
  have const := Nat.le_mul_of_pos_right fixed publicPos
  have f := Nat.mul_le_mul_left F cubeFit
  have h' := Nat.mul_le_mul_left H cubeFit
  have ff : F*(2*L) = 2*F*L := by ring
  have hh : H*(2*L) = 2*H*L := by ring
  rw [ff] at f
  rw [hh] at h'
  unfold cellWork
  simp only [Nat.add_mul,Nat.mul_assoc,one_mul] at wordFit exteriorFit f h' ⊢
  omega

/-- The exact rounded windows precede the geometry, choice tape, and
per-cell inputs. Their sum fits the single tick bound uniformly in the
allowed batch and team counts. -/
theorem eventually_uniformWindows (a D K fixed F H : ℕ) (ha : 1 ≤ a) {α ξ : ℝ}
    (hα : 0 ≤ α) (small : α*a < 1/10^6) (hξ : 0 < ξ) (hξ' : ξ < 1/25) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r R : ℕ, 1 ≤ r → 1 ≤ R →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → (R:ℝ) ≤ (n:ℝ)^(2*α) →
      let c := uniformWindows r R (exterior ξ r n) ⌈publicWork a α r n R⌉₊
        ⌈localWork a D α ξ r n R⌉₊ K fixed F H
      c.core+c.before+c.argumentsCalls+c.finish+c.reader ≤ ticks ξ r n := by
  obtain ⟨ω,hω,h⟩ := eventually_mixedClock a D ha hα small hξ hξ'
  let C : ℝ := 3000000000+2*K+2*fixed+8*F+256*H
  refine ⟨ω,hω,?_⟩
  filter_upwards [h 4 C (by norm_num) (by dsimp [C]; positivity),eventually_ge_atTop 1] with n clock hn
  intro r R hr hR batch teams c
  let P := publicWork a α r n R
  let L := localWork a D α ξ r n R
  have npos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rpos : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have Rpos : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have rP : (r:ℝ) ≤ P := by
    have b := mul_le_mul_of_nonneg_left (Real.one_le_rpow npos (by norm_num : 0≤(19/20:ℝ))) (Nat.cast_nonneg r)
    rw [mul_one] at b
    dsimp [P,publicWork]; linarith [show 0 ≤ ((Routing.labelCount a α n:ℝ)+R)^10 by positivity]
  have oneP := rpos.trans rP
  have oneL : 1 ≤ L := by
    have table := one_le_pow₀ (n:=10) (show 1 ≤ (Routing.labelCount a α n:ℝ)+R by
      linarith [Nat.cast_nonneg (α:=ℝ) (Routing.labelCount a α n)])
    exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) (exterior ξ r n)])
      (one_le_pow₀ (by exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1))
  have ceil (x : ℝ) (hx : 1 ≤ x) : (⌈x⌉₊:ℝ) ≤ 2*x := by
    have b := Nat.ceil_lt_add_one (zero_le_one.trans hx); linarith
  have pcap := ceil P oneP
  have lcap := ceil L oneL
  let pC : ℝ := 4096+8192+fixed+65
  let lC : ℝ := K+(1400001000+2*F)+(64+2*F+128*H)
  have pc := mul_le_mul_of_nonneg_left pcap (show 0 ≤ pC by dsimp [pC]; positivity)
  have lc := mul_le_mul_of_nonneg_left lcap (show 0 ≤ lC by dsimp [lC]; positivity)
  apply clock r R (2*⌈P⌉₊) c.core _ hr hR batch teams (by rfl)
  · change ((2*⌈P⌉₊:ℕ):ℝ) ≤ 4*P
    push_cast; linarith
  · push_cast
    change (c.core+c.before+c.argumentsCalls+c.finish+c.reader:ℝ) ≤ c.core+C*(P+L)
    have shape : (c.before+c.argumentsCalls+c.finish+c.reader:ℝ) =
        pC*(⌈P⌉₊:ℝ)+lC*(⌈L⌉₊:ℝ)+2*r := by
      dsimp [c,uniformWindows,P,L,pC,lC]; push_cast; ring
    have pCoeff : 2*pC+2 ≤ C := by dsimp [pC,C]; linarith [Nat.cast_nonneg (α:=ℝ) K,Nat.cast_nonneg (α:=ℝ) F,Nat.cast_nonneg (α:=ℝ) H]
    have lCoeff : 2*lC ≤ C := by dsimp [lC,C]; linarith [Nat.cast_nonneg (α:=ℝ) fixed]
    have pMax := mul_le_mul_of_nonneg_right pCoeff (zero_le_one.trans oneP)
    have lMax := mul_le_mul_of_nonneg_right lCoeff (zero_le_one.trans oneL)
    linarith only [shape,pc,lc,rP,pMax,lMax]

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockSourceWindows
section
/-! # Actual source layouts inside the common integer phase windows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube TeamScales Filter VPVNP CellPacketGeometry

theorem nat_le_ceiling {j : ℕ} {x : ℝ} (h : (j:ℝ) ≤ x) : j ≤ ⌈x⌉₊ :=
  (Nat.cast_le (α:=ℝ)).mp (h.trans (Nat.le_ceil x))

theorem nat_le_multiple_ceiling {j K : ℕ} {x : ℝ} (h : (j:ℝ) ≤ K*x) : j ≤ K*⌈x⌉₊ := by
  have b := h.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil x) (Nat.cast_nonneg K))
  exact_mod_cast b

/-- Compare all five actual phase charges with the length-only windows. The
public subtotal words and output rows are measured separately, so this also
covers the signed scanner's sparse report payload. -/
theorem eventually_measuredSourceWindows {α ξ τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (hξ : ξ ≤ 1)
    (a D bits B C fixed F H : ℕ) (small : α*a < 1/10^6) (alphaCap : α ≤ 1/1000)
    (hD : 1 ≤ D) (G K : ℕ) (hG : 1 ≤ G) (hK : 1 ≤ K)
    (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R V z w words k u o b entries cells bundles core powers rectangle reader : ℕ)
      (l : LabelIndex.Layout) (m : ℕ → ℕ) (g : GroupWeights.Layout) (t : TeamNative.Layout) (header : HeaderDecode.Layout),
      let M := max (G^epochs τ n) (teams α τ K n)
      let Z := Routing.labelCount a α n
      let X := exterior ξ r n
      let P := publicWork a α r n R
      let L := localWork a D α ξ r n R
      let geo := GeometryAdviceRate.ticks k u o b w
      let source := phaseCharges core geo fixed R V entries cells bundles (descriptorTicks l m z a g t)
        (declarationTicks header (a-1) bits) l.cableCount (Z^2+X+1) F H w words powers X rectangle reader
      let windows := uniformWindows r R X ⌈P⌉₊ ⌈L⌉₊ (512*(a+bits+1)) fixed F H
      1 ≤ r → 1 ≤ R → R ≤ M → (V:ℝ) ≤ C*r*(n:ℝ)^(9/10:ℝ) →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1) → l.labels=Z → l.labels=z+1 →
      g.cells=l.cells → t.groups=g.groups → t.r+1 ≤ g.groups → g.groups ≤ l.labels →
      header.d=g.groups → header.a=a → header.cw ≤ w → header.rw ≤ w → w ≤ logWidth r n^D →
      (w+1)*words ≤ ⌈P⌉₊ → o ≤ ⌈P⌉₊ → (geo:ℝ) ≤ P →
      entries ≤ R*V → cells ≤ o → bundles ≤ o → powers ≤ r*logWidth r n → rectangle+reader ≤ r →
      core ≤ 2048*(X+(R+1)^3+(l.deliveryCount+g.groups.choose 2)+r+1) →
      source.core ≤ windows.core ∧ source.before ≤ windows.before ∧ source.argumentsCalls ≤ windows.argumentsCalls ∧
        source.finish ≤ windows.finish ∧ source.reader ≤ windows.reader := by
  filter_upwards [eventually_scheduleTicks (ξ:=ξ) hα a bits B C D small,
    MeanChoice.eventually_scanEnvelope hα a small 1 C,eventually_ge_atTop 1] with n rate grid hn
  intro r R V z w words k u o b entries cells bundles core powers rectangle reader l m g t header M Z X P L geo source windows
    hr hR RM Vcap rows ZZ hz cellsN groups team groupCount dEq axes cw rw word wordCharge out geom privateRows cellFit bundlesFit
    slots both coreCap
  have MCap := LabelIndex.multiplicity_le hn hτ alphaCap hG hK growth fan
  obtain ⟨desc,decl⟩ := rate r R V M z w l m g t header hr hR Vcap MCap rows ZZ hz cellsN groups team groupCount dEq axes cw rw word
  have descP := nat_le_ceiling desc
  change descriptorTicks l m z a g t ≤ ⌈P⌉₊ at descP
  have npos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rpos : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have Rpos : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have baseP : (r:ℝ)*(n:ℝ)^(19/20:ℝ) ≤ P := le_add_of_nonneg_right (by positivity)
  have oneP : 1 ≤ ⌈P⌉₊ := by
    apply nat_le_ceiling
    rw [Nat.cast_one]
    exact (one_le_mul_of_one_le_of_one_le rpos (Real.one_le_rpow npos (by norm_num : 0≤(19/20:ℝ)))).trans baseP
  have rv : R*V ≤ MeanChoice.scanEnvelope 1 V M Z := by
    have h := Nat.mul_le_mul (RM.trans (Nat.le_succ M)) (Nat.le_succ V)
    simp only [MeanChoice.scanEnvelope,one_mul]
    rw [Nat.mul_comm (V+1)]
    exact h.trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.zero_lt_succ _) _))
  have rvP := nat_le_ceiling (((Nat.cast_le (α:=ℝ)).mpr rv).trans ((grid r V M hr Vcap MCap).le.trans
    (by norm_num1; exact baseP)))
  have gP := nat_le_ceiling geom
  have tableP : l.labels^2 ≤ ⌈P⌉₊ := by
    have a₀ : (Z:ℝ) ≤ (Z:ℝ)+R := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have a₁ := (pow_le_pow_left₀ (Nat.cast_nonneg _) a₀ 2).trans
      (pow_le_pow_right₀ (show 1≤(Z:ℝ)+R by linarith [Nat.cast_nonneg (α:=ℝ) Z]) (by decide : 2≤10))
    rw [ZZ]
    apply nat_le_ceiling
    push_cast
    exact a₁.trans (le_add_of_nonneg_left (by positivity))
  have data : l.deliveryCount ≤ descriptorTicks l m z a g t := by
    unfold descriptorTicks; change _ ≤ _+(41+l.deliveryCount*43+5)+_; omega
  have shared : g.groups.choose 2 ≤ l.labels^2 := by
    rw [Nat.choose_two_right,pow_two]
    exact (Nat.div_le_self ..).trans (Nat.mul_le_mul groupCount ((Nat.sub_le ..).trans groupCount))
  have capCore : core ≤ 2048*(X+(R+1)^3+2*⌈P⌉₊+r+1) := by
    have dat := data.trans descP
    have sh := shared.trans tableP
    omega
  have cU : Z^2+X+1 ≤ 2*⌈L⌉₊ := by
    apply nat_le_multiple_ceiling
    push_cast
    exact cubeUnits_le_localWork (a:=a) (D:=D) (α:=α) (ξ:=ξ) hn hr hR
  let Q := logWidth r n^D
  have qw : 1 ≤ Q := Nat.one_le_pow _ _ (GeometryAdviceRate.indexWidths hr hn).1
  have XQ : X*Q ≤ ⌈L⌉₊ := by
    apply nat_le_ceiling
    dsimp only [Q,L,localWork,X]
    push_cast
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  have xword : (w+1)*X ≤ 2*⌈L⌉₊ := by
    have bound : w+1 ≤ 2*Q := by change w ≤ Q at word; omega
    calc
      _ ≤ (2*Q)*X := Nat.mul_le_mul_right _ bound
      _ = 2*(X*Q) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 XQ
  have logQ : logWidth r n ≤ Q := by
    simpa only [pow_one] using Nat.pow_le_pow_right (GeometryAdviceRate.indexWidths hr hn).1 hD
  have rX : r ≤ X := Nat.le_mul_of_pos_right _ (Nat.le_floor (by simpa using Real.one_le_rpow npos (sub_nonneg.mpr hξ)))
  exact phaseCharges_le_uniform oneP capCore gP rvP privateRows cellFit bundlesFit out descP
    (nat_le_multiple_ceiling decl) ((cableSweep_le ..).trans (Nat.mul_le_mul_left 4 descP)) cU wordCharge
    xword (slots.trans ((Nat.mul_le_mul rX logQ).trans XQ)) (by omega) (by omega)

/-- Convert the physical source scales into the five length-only windows,
including history-dependent widths, counts and allocations. The cost of
the live geometry interpreter is supplied by its gate/bit complexity
theorem and may include output columns beyond the two typed sections. -/
theorem eventually_sourceWindows {α ξ τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (hξ : ξ ≤ 1)
    (a D bits B C fixed F H : ℕ) (small : α*a < 1/10^6) (alphaCap : α ≤ 1/1000)
    (hD : 1 ≤ D) (G K : ℕ) (hG : 1 ≤ G) (hK : 1 ≤ K)
    (growth : τ*Real.logb 2 G ≤ α/10) (fan : τ*Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R V z w p d k u o b entries cells bundles core powers rectangle reader : ℕ)
      (l : LabelIndex.Layout) (m : ℕ → ℕ) (g : GroupWeights.Layout) (t : TeamNative.Layout) (header : HeaderDecode.Layout),
      let M := max (G^epochs τ n) (teams α τ K n)
      let Z := Routing.labelCount a α n
      let X := exterior ξ r n
      let P := publicWork a α r n R
      let L := localWork a D α ξ r n R
      let geo := GeometryAdviceRate.ticks k u o b w
      let source := phaseCharges core geo fixed R V entries cells bundles (descriptorTicks l m z a g t)
        (declarationTicks header (a-1) bits) l.cableCount (Z^2+X+1) F H w (2^p+2^d) powers X rectangle reader
      let windows := uniformWindows r R X ⌈P⌉₊ ⌈L⌉₊ (512*(a+bits+1)) fixed F H
      1 ≤ r → 1 ≤ R → R ≤ M → (V:ℝ) ≤ C*r*(n:ℝ)^(9/10:ℝ) →
      1+l.cells+l.cableCount+l.deliveryCount ≤ B*(V+1)*(M+1) → l.labels=Z → l.labels=z+1 →
      g.cells=l.cells → t.groups=g.groups → t.r+1 ≤ g.groups → g.groups ≤ l.labels →
      header.d=g.groups → header.a=a → header.cw ≤ w → header.rw ≤ w → w ≤ logWidth r n^D →
      1 ≤ w → 1 ≤ b → Total p d ≤ o → (geo:ℝ) ≤ P →
      entries ≤ R*V → cells ≤ o → bundles ≤ o → powers ≤ r*logWidth r n → rectangle+reader ≤ r →
      core ≤ 2048*(X+(R+1)^3+(l.deliveryCount+g.groups.choose 2)+r+1) →
      source.core ≤ windows.core ∧ source.before ≤ windows.before ∧ source.argumentsCalls ≤ windows.argumentsCalls ∧
        source.finish ≤ windows.finish ∧ source.reader ≤ windows.reader := by
  filter_upwards [eventually_measuredSourceWindows hα hτ hξ a D bits B C fixed F H small alphaCap hD G K hG hK
    growth fan] with n charge
  intro r R V z w p d k u o b entries cells bundles core powers rectangle reader l m g t header M Z X P L geo source windows
    hr hR RM Vcap rows ZZ hz cellsN groups team groupCount dEq axes cw rw word hw hb emitted geom
  obtain ⟨wordCost,out⟩ := geometrySubarrays_le (k:=k) (u:=u) hw hb emitted
  have bound := nat_le_ceiling geom
  exact charge r R V z w (2^p+2^d) k u o b entries cells bundles core powers rectangle reader l m g t header
    hr hR RM Vcap rows ZZ hz cellsN groups team groupCount dEq axes cw rw word (wordCost.trans bound) (out.trans bound) geom

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockFinish
section
/-! # The post-call window on an actual returning signed trace

The tally of one team can return on a noncanonical global guess. The
trace bound uses only this team's checked row, obtained by inverting its
own run. This gives the same uniform finish window prior to proving global
agreement of the common fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM DiagonalTallyRAM DiagonalTallyMaterialize DiagonalTallyCellReports
open BorderVNP.Cube BorderVNP.Cube.Tally

variable {w n b h K s : ℕ}

/-- Physical inputs to the selected-ID writer at the actual private-call return. -/
structure IDInputs (pub : Arg → Word w) (m : Memory w) (id : TableEntry n b h K s → ℕ)
    (f : DiagonalTallyPacketEmit.Frame) (v : Fin f.count → DiagonalTallyPacketEmit.Visit n b h K s)
    (table dst : ℕ) : Prop where
  resident : f.resident (readings pub) (readings m)
  fit : f.Fits (readings m) w (pub 0).val
  recipe : f.recipeAt (readings m) n b h K s
  triples : ∀ i, (v i).tripleAt (readings m) (f.triples+3*i.val)
  banks : ∀ i, VertexAt m (v i).base (v i).selector (v i).vertex (v i).ends (v i).supply
  zero : (m f.zeroAddr).val=0
  one : (m f.oneAddr).val=1
  below : ∀ i, ∀ r ∈ Cube.Tally.recipe (v i).selector (v i).vertex b s,
    r.address (v i).base f.zeroAddr f.oneAddr < f.descriptors
  tableWord : (m ((pub 0).val+47)).val=table
  dstWord : (m ((pub 0).val+71)).val=dst
  deck : ∀ k < 2^argumentWidth n b h K s,
    (m (table+k)).val=idTable (selectorOrder n K h) (vertexOrder _) id k
  tableRoom : table+2^argumentWidth n b h K s ≤ f.descriptors
  apart : f.refs+f.count*f.width ≤ dst
  dstRoom : dst+f.count < 2^w

private theorem aligned_cost (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    {s m es t mt} (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (ready : AlignedAllocationInput a pub m os xs p) (run : Runs pub mac alignedAllocateAndEvaluate s m es t mt) :
    traceCost es ≤ alignTallies.slots+allocateTallies.slots+a.work w os := by
  have matchRow := alignedAllocateAndEvaluate_sound a pub mac s m os xs p ready run
  obtain ⟨e₀,r₀,m₀,align,c₀,image,_⟩ := alignTallies_runs pub mac s m _ _ ready.seed.2.1 ready.seed.2.2.1
    (by have := ready.frameFit; omega) (Nat.le_add_left _ _)
  change readings m₀ = Function.update (readings m) ((pub 0).val+34) (a.fresh+2*a.count-2*a.count) at image
  rw [Nat.add_sub_cancel] at image
  have input := ready.after_align image
  obtain ⟨e₁,r₁,m₁,alloc,c₁,mem,dir,frame,ptr⟩ := allocateTallies_runs a pub mac r₀ m₀ p input.seed input.fit input.frameFit
  have source := a.source_after_allocation pub m₀ m₁ os xs p input.fit mem dir frame ptr input.operands input.operandsDisjoint
    input.broadcastDisjoint input.count input.coords input.sums input.raw input.number input.lengths
  obtain ⟨e₂,r₂,m₂,ev,c₂,_,_⟩ := evaluateTallies_runs a pub mac r₁ m₁ os xs p source matchRow
  have assembled : Runs pub mac alignedAllocateAndEvaluate s m (e₀++(e₁++e₂)) r₂ m₂ := align.seq (alloc.seq ev)
  obtain ⟨eq,_,_⟩ := run.unique_of_deterministic (by decide) assembled
  rw [eq]
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at c₀ c₁ c₂ ⊢
  omega

/-- The ID lookup, cube suffix and aligned tallies incur the explicit
post-call allowance. The source following the suffix is the real native
memory image. No cost or successful global row equality is assumed. -/
theorem finish_traceCost (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (id : TableEntry n b h K s → ℕ) (f : DiagonalTallyPacketEmit.Frame)
    (visits : Fin f.count → DiagonalTallyPacketEmit.Visit n b h K s) (table dst demand : ℕ)
    (a : Arena) {l : ReportLayout} (cells : List (ReportCell l)) (q : ReportCursor)
    (sf : DiagonalTallyCubeSuffix.Frame) (same : sf.count=f.count)
    (trueAddr : ℕ) (ids : Fin sf.count → ℕ) (xs : List (List Bool)) (ptr pubWords powers : ℕ)
    (countFields : cells.length*(l.gadgets+l.gadgets*l.countWidth) ≤ pubWords) (use : teamWeighted cells ≤ powers)
    (s₀ : Bank w) (m : Memory w) (load : IDInputs pub m id f visits table dst)
    (suffix : ∀ mu : Memory w, (∀ i : Fin f.count,(mu (dst+i.val)).val=id ((visits i).entry demand)) →
      (∀ j,j<f.descriptors ∨ dst+f.count≤j → mu j=m j) → sf.resident (pub 0).val (readings mu))
    (dirRoom : (pub 0).val+95<2^w) (rowRoom : sf.start+5*sf.count<2^w) (idRoom : sf.ids+sf.count<2^w)
    (ready : ∀ mu mv : Memory w, (∀ i : Fin f.count,(mu (dst+i.val)).val=id ((visits i).entry demand)) →
      (∀ j,j<f.descriptors ∨ dst+f.count≤j → mu j=m j) →
      readings mv=sf.image (pub 0).val (readings mu) →
      AlignedAllocationInput a pub mv (cellOperands cells q++sf.packetOperands (pub 0).val trueAddr ids) xs ptr)
    {es t mt} (run : Runs pub mac (finishExpansion signedOccurrences) s₀ m es t mt) :
    traceCost es ≤ packetIDTicks f.count f.width+
      (64*(pubWords+powers+f.count)+512*(a.teams+1)*(a.dim+1)*(w+1)) := by
  obtain ⟨_,_,es₀,es₁,rfl,rOcc,rComp⟩ := Runs.seq_iff.mp run
  obtain ⟨u,mu,ei,er,rfl,rID,rNext⟩ := Runs.seq_iff.mp rOcc
  obtain ⟨v,mv,esf,ea,rfl,rSuffix,rAlign⟩ := Runs.seq_iff.mp rNext
  obtain ⟨ys,uy,my,found,bid,values,keep,_⟩ := DiagonalTallyPacketEmit.producePacketIDs_runs_separated pub mac s₀ m
    f visits id table dst demand load.resident load.fit load.recipe load.triples load.banks load.zero load.one
    load.below load.tableWord load.dstWord load.deck load.tableRoom load.apart load.dstRoom
  obtain ⟨he,hu,hm⟩ := found.unique_of_deterministic (by decide) rID
  subst ys
  subst uy
  subst my
  obtain ⟨zs,vz,mz,store,bsuf,image,_⟩ := DiagonalTallyCubeSuffix.appendCubeOperands_runs sf pub mac u mu
    (suffix mu values keep) dirRoom rowRoom idRoom
  obtain ⟨hz,hv,hmem⟩ := store.unique_of_deterministic (by decide) rSuffix
  subst zs
  subst vz
  subst mz
  have source := ready mu mv values keep image
  have joined := alignedAllocateAndEvaluate_iff_finish.mpr (rAlign.seq rComp)
  have ba := aligned_cost a pub mac _ _ ptr source joined
  have sparse := alignedWork_le a cells q sf.count
    (fun i => packetOperand sf.parameters (sf.ids+i.val) sf.zeroAddr ((pub 0).val+82) trueAddr (ids i))
    (fun _ => rfl) pubWords powers w countFields use source.count.symm source.fit.width
  change _ ≤ 64*(pubWords+powers+sf.count)+512*(a.teams+1)*(a.dim+1)*(w+1) at sparse
  have c := ba.trans sparse
  rw [same] at c bsuf
  unfold packetIDTicks
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at bid bsuf c ⊢
  omega

/-- The explicit native finish charge is at most its length-only phase
allowance when the reported vertex count comes from the owned row traversal. -/
theorem finish_window {n b h K s width pubWords powers vertices units teams dim w : ℕ}
    (positive : 1 ≤ units)
    (visited : vertices ≤ TeamRowClock.physicalCoefficient n b h K s*units) :
    packetIDTicks vertices width+(64*(pubWords+powers+vertices)+512*(teams+1)*(dim+1)*(w+1)) ≤
      cubeCoefficient n b h K s width*units+
        64*(pubWords+powers+TeamRowClock.physicalCoefficient n b h K s*units)+512*(teams+1)*(dim+1)*(w+1) := by
  have q := packetID_window n b h K s width vertices units positive visited
  omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockRawGroup
section
/-! # The native owned-group clock on one processor's actual receiving intervals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube BorderVNP.Cube.Tally Physical Physical.Owned Scatter Padding.Banks
open TeamRows TeamRowSources TeamRowClock RoutingISA.CubeArena RoutingISA.OwnedStages VPVNP.BurstRAM


variable {a : CubeArena.Layout} {w frame team : ℕ} {decl : LengthDeclaration a.n a.header.d} {copies : 1 ≤ a.K}
variable {owner : Fin a.header.d → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {original m mt : Memory w} {r t : Bank w} {es : List (TeamRAM.Event w)}

set_option maxHeartbeats 1600000

/-- Measure the callback selected by the genuine quotient and remainder,
including its stores and the three cursor values required by the row induction. -/
theorem rawVisit_measured (P : a.RawInputs frame team decl copies owner pub original)
    (views : LocalReceived a frame team decl owner original) (q : Fin (a.header.d*a.header.d)) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    let src := source l a.powerBase a.n
    wordOwner owner (q.val/l.d) = team → (∀ x ∈ src, m x = original x) →
    readings r 7 = a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q.val →
    TeamRowPrepare.ReadyRow l (readings m) q.val (.ofWords r m) →
    Runs pub mac (if q.val/l.d = q.val%l.d then diagonalRole a.n a.b a.h a.K a.s else strictRole a.n a.b a.h a.K a.s) r m es t mt →
    traceCost es ≤ physicalCostAt l a.header.blocks a.b a.h a.K a.s decl.1 q.val ∧
      (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7+(if q.val/l.d = q.val%l.d then 0 else 3*strictVertices a.n l.d a.header.blocks) ∧
      readings t 22 = q.val ∧ readings t 23 = l.d*l.d := by
  intro l src owned same cursor prep run
  let v := pairAt a.header.d q
  have keyAt : key v = q.val := congrArg Fin.val (finProdFinEquiv.apply_symm_apply q)
  have digits := key_digits v
  rw [keyAt] at digits
  change wordOwner owner (q.val/a.header.d) = team at owned
  have owns : owner v.1 = team := by simpa only [digits.1,wordOwner,dite_eq_left v.1.isLt] using owned
  have equal : q.val/l.d = q.val%l.d ↔ v.1 = v.2 := by
    change q.val/a.header.d = q.val%a.header.d ↔ _
    rw [digits.1,digits.2]
    exact ⟨Fin.ext,congrArg Fin.val⟩
  rw [physicalCostAt_pair l a.header.blocks a.b a.h a.K a.s decl.1 q]
  change traceCost es ≤ physicalRoleTicks a.header.blocks a.b a.h a.K a.s decl.1 v.1 v.2 ∧ _
  have strict (p : Symbols a.header.d) (high : Bool) (order : oriented p high = v) (different : v.1 ≠ v.2) :
      traceCost es ≤ physicalRoleTicks a.header.blocks a.b a.h a.K a.s decl.1 v.1 v.2 ∧
        (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7+3*strictVertices a.n l.d a.header.blocks ∧
        readings t 22 = q.val ∧ readings t 23 = l.d*l.d := by
    have ho := order.symm ▸ owns
    have k : key (oriented p high) = q.val := (congrArg key order).trans keyAt
    have path := (ite_eq_right (different ∘ equal.mp)) ▸ run
    obtain ⟨cost,keep,endAt,next,limit⟩ := rawStrictRole_measured P views p high ho same (k.symm ▸ cursor) (k.symm ▸ prep) path
    rw [order] at cost
    exact ⟨cost,keep,endAt,next.trans k,limit⟩
  rcases lt_trichotomy v.1 v.2 with lo | eq | hi
  · rw [ite_eq_right (lo.ne ∘ equal.mp)]
    exact strict ⟨v,lo⟩ false rfl lo.ne
  · simp only [ite_eq_left (equal.mpr eq),Nat.add_zero]
    have k : key (v.1,v.1) = q.val := by rw [eq,show (v.2,v.2) = v from Prod.ext eq.symm rfl]; exact keyAt
    have path := (ite_eq_left (equal.mpr eq)) ▸ run
    have cost := rawDiagonalRole_cost P v.1 same (k.symm ▸ prep) path
    obtain ⟨keep,endAt,next,limit⟩ := diagonalRoleReturn P v.1 same (k.symm ▸ prep) path
    exact ⟨by rwa [← eq],keep,endAt,next.trans k,limit⟩
  · rw [ite_eq_right (hi.ne' ∘ equal.mp)]
    exact strict ⟨v.swap,hi⟩ true rfl hi.ne'

/-- Every returning native traversal at this team fits its schedule's allowance,
even when other teams' packet selectors, row claims, or histories are invalid. -/
theorem rawOwnedGroups_traceCost (P : a.RawInputs frame team decl copies owner pub original)
    (views : LocalReceived a frame team decl owner original)
    (run : Runs pub mac (ownedGroups a.n a.b a.h a.K a.s) r original es t mt) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    traceCost es ≤ 4+(TeamRows.ticks l (wordOwner owner) (physicalCostAt l a.header.blocks a.b a.h a.K a.s decl.1)+11) := by
  intro l
  let old (m : Memory w) := ∀ x ∈ source l a.powerBase a.n, m x = original x
  let I (q : ℕ) (v : Word w) (m : Memory w) :=
    old m ∧ v.val = a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q
  have inv (m : Memory w) (same : old m) :=
    source_inventory (l := l) P.fields P.directory P.owners same
  have visit (q : ℕ) (hq : q < l.d*l.d)
      (owned : wordOwner owner (q/l.d) = l.teamID) (u : Bank w) (mu : Memory w) (same : old mu)
      (cursor : readings u 7 = a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q)
      (prep : TeamRowPrepare.ReadyRow l (readings mu) q (.ofWords u mu)) (ys v mv)
      (path : Runs pub mac (if q/l.d=q%l.d then diagonalRole a.n a.b a.h a.K a.s else strictRole a.n a.b a.h a.K a.s) u mu ys v mv) :=
    rawVisit_measured P views ⟨q,hq⟩ owned same cursor prep path
  obtain ⟨H,zero,_⟩ := ownedGroups_return_induction a.n a.header.blocks a.b a.h a.K a.s l (wordOwner owner)
    (fun _ => old) a.vertexBase P.fits P.seed.frame (fun _ _ => rfl) (fun _ => inv) (fun _ _ _ _ same => same)
    (fun q hq owned u mu same cursor prep ys v mv path => by
      obtain ⟨_,keep,ret⟩ := visit q hq owned u mu same cursor prep ys v mv path
      exact ⟨fun x hx => (keep x hx).trans (same x hx),ret⟩) run
  apply ownedHistory_traceCost (wordOwner owner) (physicalCostAt l a.header.blocks a.b a.h a.K a.s decl.1) H I
  · exact ⟨fun _ _ => rfl,by simpa only [vertexPrefix,Finset.range_zero,Finset.sum_empty,Nat.mul_zero,Nat.add_zero,readings] using zero⟩
  · intro j _ k mem h miss
    exact ⟨h.1,by simpa only [vertexPrefix,Finset.sum_range_succ,miss,false_and,ite_false,Nat.add_zero] using h.2⟩
  · intro j hj k mem h
    exact (inv mem h.1).2.2 _ (pairAt l.d ⟨j,hj⟩).1.isLt
  · intro j hj u mu ys v mv h owned prep path
    obtain ⟨cost,keep,out,_⟩ := visit j hj owned u mu h.1 h.2 prep ys v mv path
    refine ⟨cost,fun x hx => (keep x hx).trans (h.1 x hx),?_⟩
    change readings v 7 = _
    have cur : readings u 7 = _ := h.2
    change readings v 7 = readings u 7+(if j/l.d=j%l.d then 0 else 3*strictVertices a.n l.d a.header.blocks) at out
    rw [out,cur]
    by_cases eqn : j/l.d=j%l.d <;> simp [vertexPrefix,Finset.sum_range_succ,owned,eqn,Nat.mul_add,Nat.add_assoc]

/-- Raw words on the incident sides and an installed finite arena suffice for
the measured physical row clock. The lengths are needed only at owned sides. -/
theorem rawOwnedGroups_of_words (a : CubeArena.Layout) (frame team : ℕ) (decl : LengthDeclaration a.n a.header.d)
    (copies : 1 ≤ a.K) (owner : Fin a.header.d → ℕ) (room : a.ReplayRoom w frame)
    (words : a.ScannerWords frame team decl.1.val owner (readings pub) (readings original) decl.2)
    (views : LocalReceived a frame team decl owner original)
    (run : Runs pub mac (ownedGroups a.n a.b a.h a.K a.s) r original es t mt) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    traceCost es ≤ 4+(TeamRows.ticks l (wordOwner owner) (physicalCostAt l a.header.blocks a.b a.h a.K a.s decl.1)+11) :=
  rawOwnedGroups_traceCost (a.rawInputs_of_words frame team decl copies owner pub original
    room.axes room.alphabet room.payload room.positive room.primary room.stopFit room.fixedFit room.capFit words) views run

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockControls
section
/-! # The owned and control prefix at one returning processor

The scheduling guard bounds the incidence and declared tails actually seen
by this team. Its native owned rows are charged using the received bits, and
the subsequent padding, cable scatter, bundle and control passes begin at
the same returned memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube Physical TeamRowClock TeamRowSources Finset VPVNP.BurstRAM
open BorderVNP.FiniteEvaluator.OpenSuffix


/-- The owned loop consults the owner word only at a valid symbol ordinal. -/
theorem ownerTicks_congr (l : TeamRowPrepare.Layout) (owner other cost : ℕ → ℕ)
    (agree : ∀ u : Fin l.d, owner u.val=other u.val) : TeamRows.ticks l owner cost=TeamRows.ticks l other cost := by
  unfold TeamRows.ticks
  congr 2
  apply sum_congr rfl
  intro j hj
  let q : Fin (l.d*l.d) := ⟨j,mem_range.mp hj⟩
  have eq := agree q.divNat
  change owner (j/l.d)=other (j/l.d) at eq
  rw [eq]

variable {w r X width : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {a : CubeArena.Layout} {orig assigned : ℕ → ℕ} {D : LengthDeclaration a.n a.header.d} {team : Fin (r+1)}
    {A : Type*} [Fintype A] {label : Fin a.cells → Label (a.n+1) a.header.d} {recv : A → Fin a.cells} {incoming : A → ℕ}
    {initial middle final : Memory w} {s u t : Bank w} {es fs : List (TeamRAM.Event w)}

set_option quotPrecheck false

local notation "head" => (pub 0).val
local notation "weights" => LocalRow.weightLayout a head D.1.val
local notation "teams" => LocalRow.teamLayout a r
local notation "owner" => (fun z : Fin a.header.d => assigned (a.ownerBase+z.val))
local notation "host" => HostScatter.Layout.fromFrame head (readings middle)
local notation "pad" => Padding.Layout.fromFrame head (readings middle)

/-- The two real returning fragments fit the local cube window, plus the
public six-word bundle and owned-control arrays. The source premises concern
only this processor's incoming intervals and the public schedule. -/
theorem ownedControls_charge (copies : 1 ≤ a.K) (room : a.ReplayRoom w head)
    (words : a.ScannerWords head team.val D.1.val owner (readings pub) (readings initial) D.2)
    (views : LocalReceived a head team.val D owner initial)
    (schedule : GroupWeights.ScheduleResult weights teams orig assigned)
    (image : GroupWeights.PhysicalImage weights orig a.header.blocks a.b a.K a.h D label recv incoming)
    (positive : 0 < a.h*a.b) (alphabet : 0 < a.header.d)
    (pass : (TeamBudget.Layout.mk (r+1) X a.teamTotals).Passes assigned) (used : ℕ → ℕ)
    (tail : Padding.TailHeader D.1 owner (Function.Embedding.refl ℕ) team.val pad (readings middle) used
      a.header.blocks a.b a.h a.K a.s)
    (site : (host).team=team.val) (cables : (host).ScheduledCables (readings middle) (a.header.blocks*(a.h*a.b)) D.1 owner)
    (H : Inputs) (ready : Ready H head (readings middle) w)
    (groups : Runs pub mac (TeamRows.ownedGroups a.n a.b a.h a.K a.s) s initial es u middle)
    (control : Runs pub mac code u middle fs t final) :
    traceCost es+traceCost fs ≤
      82*(host).count+cubeCoefficient a.n a.b a.h a.K a.s width*(a.alphabet^2+X+1)+
        (Packing.BundleDirectory.setup.slots+16*H.bundles.cells+30*H.bundles.bundles+1)+
        (CellControlRows.setup.slots+H.control.cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots) ∧
      readings final=H.image head (readings middle) := by
  let l := a.scanner head team.val D.1.val a.rowSelectorBits
  let role := TeamRows.physicalCostAt l a.header.blocks a.b a.h a.K a.s D.1
  have owned := rawOwnedGroups_of_words a head team.val D copies owner room words views groups
  change traceCost es ≤ 4+(TeamRows.ticks l (TeamRows.wordOwner owner) role+11) at owned
  have same := ownerTicks_congr l (TeamRows.wordOwner owner) (fun j => assigned (a.ownerBase+j)) role
    (fun j => by have hj : j.val < a.header.d := j.isLt; simp only [TeamRows.wordOwner,dite_eq_left hj])
  rw [same] at owned
  have native := BorderVNP.FiniteEvaluator.OpenSuffix.run H (pub:=pub) (mac:=mac) (s:=u) ready
  have cap := returning_test_cost native (by decide) control
  have body := cubeTicks_le schedule image team l rfl rfl X a.s width positive alphabet pass pad (readings middle) used tail
    host (readings middle) site cables
  dsimp only at body
  rw [HostScatter.program_ticks] at body
  change 4+(TeamRows.ticks l (fun j => assigned (a.ownerBase+j)) role+11)+(pad).budget (readings middle)+
    (68+82*(host).count+22*(host).incident (readings middle))+_+_ ≤
    82*(host).count+cubeCoefficient a.n a.b a.h a.K a.s width*(a.alphabet^2+X+1) at body
  dsimp only [Inputs.cost] at cap
  exact ⟨by omega,(native.sound control).2⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepReportAllocation
section
/-! # Native report returns from the original physical allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyAllocation


variable {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}

/-- Construct the finite tape bijection's physical input from the original grouped
headers, incoming private site strings, allocation and published frame words. -/
theorem ReportAllocation.preparedInput (alloc : ReportAllocation pre post banks l cs q)
    (fp : (pub 0).val=l.frame) (seeded : l.seed q cs.length (readings m))
    (data : ReportDirectory.InputData cs w description pre.bound.bundles (readings m))
    (site : SiteIntervals cs description banks.stride) (ctl : l.control+28 ≤ banks.bankStart)
    (privateEnd : ∀ c∈cs, c.privateWires+c.supplied+c.tailWidth<2^w)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets < 2^w)
    (raw : l.fieldWidth+l.bodyCap < 2^w) (space : post.fresh < 2^w) :
    PreparedReportInput pub m cs q description := by
  have frame := alloc.frameBefore
  have banksBelow := alloc.bankBefore
  have before := alloc.preBefore
  have own := alloc.owned_le
  have low : pre.start ≤ pre.limit := by rw [pre.footprint]; omega
  have high : post.start ≤ post.fresh := by
    simp only [AfterTasks.fresh,AfterTasks.descriptors,AfterTasks.refs,AfterTasks.packed,
      AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
  have head : l.headers+6*cs.length ≤ pre.limit := by
    rw [alloc.headers,BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges]
    omega
  exact ⟨fp,alloc.initial ▸ rfl,seeded,by omega,by omega,by omega,raw,
    fun a => alloc.cellInputs_tape w description (readings m) data site ctl privateEnd width coords space a 0⟩

private theorem cell_bitWrite {l : ReportLayout} (cs : List (ReportCell l)) (c : ReportCell l)
    (hc : c∈cs) (q : ReportCursor) :
    ⟨c.external+c.supplied,c.bits.map Bool.toNat⟩ ∈ cellWrites cs q := by
  induction cs generalizing q with
  | nil => simp at hc
  | cons d ds ih =>
    rcases List.mem_cons.mp hc with rfl | tail
    · simp [cellWrites,ReportCell.writes,ReportCell.finalWrites]
    · exact List.mem_append_right _ (ih tail (d.after q))

variable (alloc : ReportAllocation pre post banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (mac : TeamOpcode.Macros w 8) (s : Bank w)

include alloc

/-- For every decoded owned cell, the returned memory supplies its actual count digits
and per-copy use flags to the private checker at the assigned physical addresses. -/
theorem reportReturnEquiv_cellBits (tape : ReportTape cs) :
    let mt := (reportReturnEquiv seed mac s tape).val.2.2
    ∀ c ∈ cellsOfTape cs tape,
      (∀ g j, (mt (c.external+c.supplied+g.val*l.countWidth+j.val)).val=(c.counts g j).toNat) ∧
      useBitsAt (readings mt) (c.external+c.supplied+l.gadgets*l.countWidth) c.bundles := by
  have image := (reportReturnEquiv_spec seed mac s tape).2.2
  rw [prepareWrites_image] at image
  have assigned : ReportAllocation pre post banks l (cellsOfTape cs tape) q := alloc.tape _ _
  dsimp only
  intro c hc
  apply c.readBits (readings (reportReturnEquiv seed mac s tape).val.2.2)
  unfold literalBitsAt
  rw [image]
  exact writes_readback _ _ assigned.prepareWrites_pairwise _
    (List.mem_append_left _ (cell_bitWrite _ c hc q))

/-- The same returned memory supplies the consecutive five-word descriptor array,
its indirect count and use operands, and the addressed literals consumed by tallying. -/
theorem reportReturnEquiv_supplied (tape : ReportTape cs)
    (zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr) (zeroHi : l.zeroAddr<pre.start)
    (zero : (m l.zeroAddr).val=0) (wpos : 0<w) (dim : l.parameters+l.gadgets ≤ 2^w) (width : l.countWidth ≤ w)
    (source : ∀ c∈cs, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w) :
    let mt := (reportReturnEquiv seed mac s tape).val.2.2
    let rows := cellsOfTape cs tape
    DiagonalTallyMaterialize.supplied mt (cellEnd rows q) q.descriptors (cellOperands rows q) := by
  have assigned : ReportAllocation pre post banks l (cellsOfTape cs tape) q := alloc.tape _ _
  apply assigned.supplied _ _ (reportReturnEquiv_spec seed mac s tape).2.2 zeroLo zeroHi zero wpos dim width
  intro c hc b hb p hp
  obtain ⟨d,hd,j,rfl⟩ := from_cells _ cs 0 hc
  obtain ⟨t,ht,k,rfl⟩ := from_bundles _ d.bundles _ hb
  exact source d hd t ht p hp

omit alloc in
theorem tapeOriginal (a : ℕ → Bool) (bs : List ReportBundle) (p : ℕ) :
    originalFields (tapeBundles a p bs)=originalFields bs := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    simp only [tapeBundles,originalFields,List.map_cons,List.sum_cons]
    exact congrArg (fun n => 1+b.positions.length+n) (ih _)

omit alloc in
/-- A single clock, computed from the original owner metadata before any guesses,
bounds every report return. It charges the actual expanded marked occurrences. -/
theorem reportReturnEquiv_clock (tape : ReportTape cs) :
    traceCost (reportReturnEquiv seed mac s tape).val.1 ≤
      54+(79+105*l.gadgets+16*(l.gadgets*l.countWidth))*cs.length+
        129*teamOriginal cs*(l.fieldWidth+1)+131*teamWeighted cs := by
  have clock := (reportReturnEquiv_weight_cost seed mac s tape).2
  let a := fun i => if h : i < (reportBits cs).length then tape ⟨i,h⟩ else false
  change traceCost _ ≤ 54+(79+105*l.gadgets+16*(l.gadgets*l.countWidth))*(tapeCells a 0 cs).length+
    129*teamOriginal (tapeCells a 0 cs)*(l.fieldWidth+1)+131*teamWeighted (tapeCells a 0 cs) at clock
  simpa only [tapeCells_length,teamOriginal,teamWeighted,
    tape_map a (fun c => originalFields c.bundles) (fun c j => tapeOriginal _ _ _) cs 0,
    tape_map a (fun c => weightedCopies c.bundles)
      (fun c j => by simp [ReportCell.withTape,weightedCopies]) cs 0] using clock

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepReportDirectory
section
/-! # Seeding the native report tape from the two physical owner directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open RoutingISA DiagonalTallyAllocation VPVNP.BurstRAM


variable {w description : ℕ} {pub : Arg → Word w} {m : Memory w}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {l : ReportLayout} {q : ReportCursor}
    (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout)
    (owner : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)
    (raw : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)

private theorem publishedSeed (bind : Bindings pre d rows l) (seed : l.seed q (raw (l.frame+90)) raw)
    (controlBefore : l.control+28 ≤ banks.bankStart) (controlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (frameBefore : l.frame+96 ≤ banks.bankStart) (bankBefore : banks.bankStart ≤ pre.start) :
    let middle := grouped d owner source raw
    let cs := directoryCells d rows l owner source middle counts
    l.seed q cs.length (rows.published middle) := by
  intro middle cs
  have cuts := data_banks d rows l bind
  have keep (a : ℕ) (ha : a<pre.start) (ne : a≠l.frame+90) : rows.published middle a=raw a := by
    rw [published_read _ _ _ (by simp only [CellControlRows.Layout.outputs,bind.frame]; omega)]
    exact d.image_outside _ raw d.cells a (.inl (by omega)) (.inl (by omega))
  have fr (j : ℕ) (hj : j<96) (hn : j≠90) := keep (l.frame+j) (by omega) (by omega)
  have ct (j : ℕ) (hj : j<28) := keep (l.control+j) (by omega) (by omega)
  obtain ⟨p92,_,p95,p81,p44,c17,c19,c22,c23,c24,c25,c26,c27⟩ := seed
  refine ⟨(fr 92 (by decide) (by decide)).trans p92,?_,(fr 95 (by decide) (by decide)).trans p95,
    (fr 81 (by decide) (by decide)).trans p81,(fr 44 (by decide) (by decide)).trans p44,
    (ct 17 (by decide)).trans c17,(ct 19 (by decide)).trans c19,(ct 22 (by decide)).trans c22,
    (ct 23 (by decide)).trans c23,(ct 24 (by decide)).trans c24,(ct 25 (by decide)).trans c25,
    (ct 26 (by decide)).trans c26,(ct 27 (by decide)).trans c27⟩
  simp [CellControlRows.Layout.published,bind.frame,cs,directoryCells]

/-- The original frame pointers and private site receipts give the native tape
bijection at the end of stable bundle grouping and compact owned-row publication.
Slot 90 is obtained from the actual number of owned cells at this return. -/
theorem preparedInput_owned (bind : Bindings pre d rows l) (fp : (pub 0).val=l.frame)
    (seed : l.seed q (raw (l.frame+90)) raw) (rowRoom : rows.Room w) (ctl : l.ScannerControls raw)
    (controlBefore : l.control+28 ≤ banks.bankStart) (controlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (receipt : ∀ j, (∃ c∈directoryCells d rows l owner source (grouped d owner source raw) counts, (owner j).val=c.number) →
      (source j).delivered l description raw ∧ (source j).SiteRoom l w description)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets<2^w)
    (rawRoom : l.fieldWidth+l.bodyCap<2^w) (space : post.fresh<2^w) :
    let middle := grouped d owner source raw
    let cs := directoryCells d rows l owner source middle counts
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
      (∀ c∈cs, c.privateWires+c.supplied+c.tailWidth<2^w) →
      readings m=rows.published middle → PreparedReportInput pub m cs q description := by
  intro middle cs alloc slots privateEnd image
  have data := physicalInput_owned d rows l owner source bind w description raw counts rowRoom ctl controlBefore
    controlFrame receipt alloc slots
  have ready := publishedSeed d rows owner source raw counts bind seed controlBefore controlFrame alloc.frameBefore
    (Nat.le_trans (Nat.le_add_right ..) alloc.bankBefore)
  exact alloc.preparedInput fp (image ▸ ready) (image ▸ data) slots controlBefore privateEnd width coords rawRoom space

/-- The seed also applies to a memory carrying the full site catalog. -/
theorem preparedInput (bind : Bindings pre d rows l) (fp : (pub 0).val=l.frame)
    (seed : l.seed q (raw (l.frame+90)) raw) (rowRoom : rows.Room w) (ctl : l.ScannerControls raw)
    (controlBefore : l.control+28 ≤ banks.bankStart) (controlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (receipt : ∀ j, (source j).delivered l description raw ∧ (source j).SiteRoom l w description)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets<2^w)
    (rawRoom : l.fieldWidth+l.bodyCap<2^w) (space : post.fresh<2^w) :
    let middle := grouped d owner source raw
    let cs := directoryCells d rows l owner source middle counts
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
      (∀ c∈cs, c.privateWires+c.supplied+c.tailWidth<2^w) →
      readings m=rows.published middle → PreparedReportInput pub m cs q description :=
  preparedInput_owned d rows owner source raw counts bind fp seed rowRoom ctl controlBefore controlFrame
    (fun j _ => receipt j) width coords rawRoom space

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentTaskReportWidths
section
/-! # Typed task-source extents in the actual returned report memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyAllocation



variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {w : ℕ}
    (alloc : ReportAllocation pre post banks l cs q)

private theorem tail_write (r : ReportCell l) (owned : r ∈ cs) (q : ReportCursor) :
    ⟨l.tailWidths+r.number,[r.tailWidth]⟩ ∈ cellWrites cs q := by
  induction cs generalizing q with
  | nil => simp at owned
  | cons d ds ih =>
    rcases List.mem_cons.mp owned with rfl | rest
    · simp [cellWrites,ReportCell.writes,ReportCell.finalWrites,r.external_end]
    · exact List.mem_append_right _ (ih rest _)

variable {old out : Memory w}
    (image : readings out=applyWrites (readings old) (prepareWrites cs q))

include alloc image in
/-- Read the genuine guessed width published for an owned cell. -/
theorem ReportAllocation.owned_tail_width (r : ReportCell l) (owned : r ∈ cs) :
    readings out (pre.tailWidths+r.number)=r.tailWidth := by
  rw [image,← alloc.widths]
  have rd := writes_readback (readings old) (prepareWrites cs q) alloc.prepareWrites_pairwise
    ⟨l.tailWidths+r.number,[r.tailWidth]⟩ (List.mem_append_left _ (tail_write r owned q))
  simpa only [Nat.add_zero,List.getElem_cons_zero] using rd ⟨0,by simp⟩

include alloc image in
/-- No guessed report from another cell changes an unowned cell's old width.
This includes the packed streams, supplemental rows, guessed bits and frame count. -/
theorem ReportAllocation.unowned_tail_width (c : Fin banks.cells)
    (unowned : ∀ r ∈ cs, r.number≠c.val) :
    readings out (pre.tailWidths+c.val)=readings old (pre.tailWidths+c.val) := by
  have parts := partitions alloc
  have lower := alloc.frameBefore
  have index := c.isLt.trans_le alloc.bankCells
  have address : pre.tailWidths+c.val < pre.supplement := Nat.add_lt_add_left index _
  have base : pre.start ≤ pre.tailWidths+c.val := Nat.le_add_right ..
  rw [image]
  apply writes_outside
  intro s hs
  rcases List.mem_append.mp hs with writes | finish
  · rcases cellWrites_range cs q s writes with stream | ⟨r,owned,inside⟩
    · simp only [cursorRange,ReportWrite.within,alloc.initial] at stream
      left; omega
    · have sep := unowned r owned
      have bankEnd := bank_past_le alloc owned
      have fits := (alloc.receiving r owned).2
      simp only [cellRange,ReportWrite.within,alloc.supplement,alloc.counters,alloc.widths] at inside
      omega
  · obtain rfl := List.mem_singleton.mp finish
    right; simp only [List.length_singleton]; omega

include alloc image in
/-- The report traversal never writes in the low public supplied-width directory. -/
theorem ReportAllocation.supply_count (a : ℕ) (frame : l.frame+35 < a) (bank : a < banks.bankStart) :
    readings out a=readings old a := by
  rw [image]
  apply writes_outside
  intro s hs
  rcases List.mem_append.mp hs with cell | finish
  · exact .inl (bank.trans_le (alloc.aboveBankStart s cell))
  · obtain rfl := List.mem_singleton.mp finish
    exact .inr frame

include alloc image in
/-- The returned task sources fit the physical receive stride at every global
cell. On owned cells the report writer supplies the new width. On unowned cells
the already initialized width and the public supplied count survive exactly. -/
theorem ReportAllocation.post_report_extents (supply : ℕ)
    (frame : l.frame+35 < supply) (below : supply+banks.cells ≤ banks.bankStart)
    (counts : ∀ r ∈ cs, readings old (supply+r.number)=r.supplied)
    (unowned : ∀ c : Fin banks.cells, (∀ r ∈ cs, r.number≠c.val) →
      readings old (supply+c.val)+readings old (pre.tailWidths+c.val) ≤ banks.stride) (c : Fin banks.cells) :
    readings out (supply+c.val)+readings out (pre.tailWidths+c.val) ≤ banks.stride := by
  have below' := Nat.add_lt_add_left c.isLt supply
  rw [alloc.supply_count image _ (by omega) (below'.trans_le below)]
  by_cases owner : ∃ r ∈ cs, r.number=c.val
  · obtain ⟨r,hr,num⟩ := owner
    rw [← num,alloc.owned_tail_width image r hr,counts r hr]
    exact (alloc.receiving r hr).2
  · have absent (r : ReportCell l) (hr : r ∈ cs) : r.number≠c.val := fun eq => owner ⟨r,hr,eq⟩
    rw [alloc.unowned_tail_width image c absent]
    exact unowned c absent

variable {arena : SignedTaskArena.Layout} {pub : Arg → Word w} {description : ℕ}

/-- For every genuinely returned tape, the task builder's source extents fit
the signed arena. Only the pre-report high bank needs to start at zero on cells
this team does not own. The original geometry supplies every public count. -/
theorem reportReturnEquiv_task_extents (assigned : ReportAllocation arena.before arena.after banks l cs q)
    (seed : PreparedReportInput pub old cs q description) (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (tape : ReportTape cs) (offsets : ℕ)
    (cells : banks.cells=arena.cube.cells) (stride : banks.stride=arena.cube.cellStride)
    (frame : l.frame+35 < offsets+2*arena.cube.cables)
    (below : offsets+2*arena.cube.cables+arena.cube.cells ≤ banks.bankStart)
    (counts : ∀ r ∈ cs, readings old (offsets+2*arena.cube.cables+r.number)=r.supplied)
    (full : ∀ c : Fin banks.cells, readings old (offsets+2*arena.cube.cables+c.val)≤banks.stride)
    (blank : ∀ c : Fin banks.cells, readings old (arena.before.tailWidths+c.val)=0)
    (c : ℕ) (hc : c < arena.cube.cells) :
    let mem := readings (reportReturnEquiv seed mac reg tape).val.2.2
    mem (offsets+2*arena.cube.cables+c)+mem (arena.before.tailWidths+c) ≤ arena.cube.cellStride := by
  intro mem
  have image := (reportReturnEquiv_spec seed mac reg tape).2.2
  rw [prepareWrites_image] at image
  let actual : ReportAllocation arena.before arena.after banks l (cellsOfTape cs tape) q := assigned.tape _ _
  rw [← stride]
  apply actual.post_report_extents image _ frame (cells ▸ below) _ _ ⟨c,cells ▸ hc⟩
  · intro r hr
    obtain ⟨d,hd,j,rfl⟩ := from_cells _ cs 0 hr
    exact counts d hd
  · intro c _
    simpa only [blank,Nat.add_zero] using full c

/-- At the native report return, bound a cell precisely when the retained
physical owner word assigns that cell to this team. Every such cell has its
own report, whose supplied and tail widths fit the receiving bank. -/
theorem reportReturnEquiv_owned_extents (assigned : ReportAllocation arena.before arena.after banks l cs q)
    (seed : PreparedReportInput pub old cs q description) (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (tape : ReportTape cs) (offsets team : ℕ)
    (stride : banks.stride=arena.cube.cellStride)
    (frame : l.frame+35 < offsets+2*arena.cube.cables)
    (below : offsets+2*arena.cube.cables+arena.cube.cells ≤ banks.bankStart)
    (hostLow : l.frame+35 < arena.cube.hostDirectory)
    (hostEnd : arena.cube.hostDirectory+2*arena.cube.cells ≤ banks.bankStart)
    (counts : ∀ r ∈ cs, readings old (offsets+2*arena.cube.cables+r.number)=r.supplied)
    (roster : ∀ c<arena.cube.cells, readings old (arena.cube.hostDirectory+2*c)=team →
      ∃ r∈cs,r.number=c) (c : ℕ) (hc : c<arena.cube.cells) :
    let mem := readings (reportReturnEquiv seed mac reg tape).val.2.2
    mem (arena.cube.hostDirectory+2*c)=team →
      mem (offsets+2*arena.cube.cables+c)+mem (arena.before.tailWidths+c) ≤ arena.cube.cellStride := by
  intro mem owns
  have image := (reportReturnEquiv_spec seed mac reg tape).2.2
  rw [prepareWrites_image] at image
  let actual : ReportAllocation arena.before arena.after banks l (cellsOfTape cs tape) q := assigned.tape _ _
  have oldOwner := (actual.supply_count image (arena.cube.hostDirectory+2*c) (by omega) (by omega)).symm.trans owns
  obtain ⟨s,hs,number⟩ := roster c hc oldOwner
  have same : (cellsOfTape cs tape).map ReportCell.number=cs.map ReportCell.number :=
    tape_map _ _ (fun _ _ => rfl) cs 0
  have numbered : c ∈ (cellsOfTape cs tape).map ReportCell.number := same ▸ List.mem_map.mpr ⟨s,hs,number⟩
  obtain ⟨r,hr,atCell⟩ := List.mem_map.mp numbered
  have supply : readings old (offsets+2*arena.cube.cables+r.number)=r.supplied := by
    obtain ⟨d,hd,j,rfl⟩ := from_cells _ cs 0 hr
    exact counts d hd
  dsimp only [mem]
  rw [←atCell,actual.supply_count image _ (by omega) (by omega),actual.owned_tail_width image r hr,supply,←stride]
  exact (actual.receiving r hr).2

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowLabelPublished
section
/-! # Label scratch on the compact directory produced by the native geometry

Both incoming sparse tables have their physical widths and valid endpoint
names after the private placement and compact publication. The transmitted
pin vector supplies the chooser's output arrays on that same memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open Crossing Packing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical
open VPVNP.BurstRAM BorderVNP.Cube CubeHeaderInstall

/-- The actual memory returned by the delivery writer meets all requirements
of the two public label passes, using the physical intercell volume and the
maximum literal demand of all teams for the arithmetic envelope. -/
theorem labelPrefixFits_published {W D s n d k b : ℕ} {pub : Arg → Word W} {f : BroadcastFrame}
    {raw : List Bool} (a : CubeArena.Layout) (old : Fin 81 → Word W)
    (fresh profile gates outputs width off ell : ℕ) (start mid : Memory W)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw start)
    {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin a.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin n)
    {σ : Type*} [Fintype σ] (F : Fields s a.cables n a.cells d k b σ) {x : σ → Bool}
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (small : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (hb : b ≤ W) (positive : 0 < a.cells)
    (dir : Directory.Layout) (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (block : ∀ key, bits (live key) = dir.block) (bounds : dir.DestinationBounds)
    (fields : 0 < dir.fields) (tails : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    (origin dest gap : ℕ)
    (img : RoutingOutputs.Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings start))
    (header : RoutingOutputs.Header (pub 0).val origin a.cables a.cells dir.entries (readings start))
    (demand : readings start ((pub 0).val+8) = dest)
    (prior : (pub 0).val+112 ≤ dest) (copy : f.dst+raw.length ≤ dest)
    (clear : (pub 0).val+9 < f.dst ∨ f.dst+raw.length ≤ (pub 0).val+9)
    (cables : origin+a.cables*3 ≤ a.publicBase) (frame : (pub 0).val+58 < a.header.header)
    (alpha : 0 < a.header.d) (top : a.stop < 2^W)
    (envelope : LabelIndex.wordEnvelope a.alphabet (Diagonal.ExternalSew.intercellWidth N cell +
      dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^W) :
    let base := (pub 0).val
    let q := RoutingOutputs.privateLayout base origin a.cables a.cells dir.entries dir.description gap
    let tables := RoutingOutputs.bases origin a.cables a.cells dir.entries
    let pp := Directory.ISA.placement (readings mid) q.raw
    let lp := Directory.ISA.placement (readings mid) tables.livePairs
    let rows := dir.directory pp lp
    let result := Directory.ISA.publish mid base dest rows
    q.Image (readings start) dir.entries (readings mid) → q.Fits W (readings start) →
    dest+7*rows.length ≤ origin → rows.length < 2^W →
    (∀ i : Fin rows.length, ∀ v ∈ rows[i.val].words, v < 2^W) →
    LabelPrefixFits base W (readings result) := by
  intro base q tables pp lp rows result placed room sep cnt rawFit
  let t := LabelIndex.layout base (readings result)
  obtain ⟨co,cc,loc,rc,cn⟩ := RoutingOutputs.chooser_header (readings start) mid rows header demand
    (show base+11 < origin by omega) (show base+11 < dest by omega) placed cnt
  change t.cables = origin at co
  change t.cableCount = a.cables at cc
  change t.deliveries = dest at loc
  change t.deliveryCount = rows.length at rc
  change t.cells = a.cells at cn
  let l : LabelIndex.Layout := { t with
    cables := origin
    cableCount := a.cables
    deliveries := dest
    deliveryCount := rows.length
    cells := a.cells }
  have same : l = t := by dsimp only [l]; rw [← co,← cc,← loc,← rc,← cn]
  obtain ⟨_,_,ep,_⟩ := RoutingOutputs.after_private_placement l N cell aux siteID edgeID portID F x
    net code small hk hb positive dir original live block bounds base gap (readings start) mid
    img placed room rfl (by change base+9 < origin; omega) (by change base+9 < dest; omega)
    (.inr sep) rawFit
  have volume := CableTriples.published_inputWidth l N cell aux siteID edgeID portID F x net code hk le_rfl hb mid
    (img.cable_after_private F hk hb _ _ base origin dir.description gap (readings start) mid placed)
    dir pp lp base bounds.processors fields bounds.block tails rfl (by change base+9 < dest; omega)
    (by change base+9 < origin; omega) (.inr sep) rawFit
  change LabelIndex.Endpoints l (readings result) at ep
  change LabelIndex.inputWidth l (readings result) ≤ _ at volume
  rw [same] at ep volume
  have finalPins := pins.placedDirectory origin a.cables a.cells dir.entries dir.description gap dest rows
    placed (by omega) (by omega) prior copy clear
  apply finalPins.labelPrefixFits a old fresh profile gates outputs width off ell ep cc cn
    (show t.cables+t.cableCount*3 ≤ a.publicBase by omega)
    (show t.deliveries+t.deliveryCount*7 ≤ a.publicBase by omega) frame alpha top
  change LabelIndex.wordEnvelope a.alphabet (LabelIndex.inputWidth t (readings result)) < 2^W
  apply lt_of_le_of_lt _ envelope
  unfold LabelIndex.wordEnvelope
  gcongr

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicDenseReceipt
section
/-!
# The selected dense receipt and its saved physical successor on one circuit

A fixed Boolean circuit consumes the separate old pack rectangles and the
physical profile count guesses. Its chosen stage is fixed by the old wires
before any guessed count is read. On every accepted count tuple it produces
the full occupied public table of the actual saved dense successor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Catalog StaticRows CombiningStep
open PreparedBins Framed PublicSegments PublicRelative PublicPopulation PublicParallel
open Packing DirectoryCircuit PublicDirectory BankCircuit VPVNP.VerifierNetwork ParseBatchSort
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)

/-- The common stage is chosen using only the physical child tables. It
works for every word tuple on those same tables. -/
def NodeReads {lev d copies V E seeds w : ℕ} {Data P : Type} [Fintype Data] {bits : P → ℕ}
    (level : lev+1=d+2*src.word) (hk : 0<copies)
    (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*src.word))
    (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (x : Fin copies × (Fin E ⊕ Raw Data V E w w) → Bool)
    (f : Frame ((Fin copies × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (Seed src.bins lev) e.count w)
      (Result src.bins e d src.word copies V E seeds w)) : Prop :=
  let old := parallelName site
  let slot := parallelName row
  let physSeed := (seedLevel level).trans seed
  let hole := nextDummy e (raw child) slot (parallelDummy dummy) physSeed
  ∃ (L : Labels src.bins (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) src.word)
    (g : src.bins.DensePlacement child L ω slot m),
    let s := src.bins.densePlacedStep child L ω slot g
    src.bins.SampleDeviation child L ω hk src.motion ∧
    Nonempty (src.bins.DenseReceipt e child L ω slot s hk H ν src.mean src.motion src.record) ∧
    ∀ z : Words (Seed src.bins lev) e.count w → Bool,
      let y := f.eval (Sum.elim x z)
      (y (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
      ∀ hist : s.Index e, (∀ a t, (hist a).val t = value (fun j => z (a,t,j))) →
        (s.directory e old physSeed.toEmbedding hole hist).dense.Reads (src.bins.successorSites src.word e)
          (segmentField (factorEnum D) (src.bins.successorSites src.word e) level) (y ∘ Sum.inl)

set_option maxHeartbeats 2100000 in
/-- Compile a complete measured combining node. All constants precede its
level, fan-in, name capacities, port type and count width. The same selected
dense receipt covers every accepted profile from this input. -/
theorem selectedReceipt_frames (hm : 0 < m) :
    ∃ P₀ cut : ℕ, ∃ front : FrontCosts, ∃ C p F s : ℕ, 0<P₀ ∧
      ∀ {P : Type} {bits : P → ℕ} (lev d copies : ℕ) (_ : src.floor ≤ lev) (_ : 1 ≤ d)
        (level : lev+1=d+2*src.word) (hk : 0<copies) (_ : cut ≤ lev+1+2*src.word)
        {Data : Type} [Fintype Data] (V E seeds W w : ℕ)
        (field : FieldBit (↥S) (Cube D) (lev+2*src.word+1) → Data)
        (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds),
        let vol := Fintype.card (Cube D → Deck (lev+1))
        let q := Fintype.card (Cube D)
        P₀ < 2^w → W < 2^w → packRunWidth vol P₀ copies W ≤ w →
        copies*V ≤ 2^w → seeds ≤ 2^w → siteCapacity e (copies*V) seeds ≤ 2^w → edgeCapacity e (copies*E) seeds ≤ 2^w →
        Nat.clog 2 (widthMultiplier e*(copies*W)+1) ≤ w →
        ∃ f : Frame ((Fin copies × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (Seed src.bins lev) e.count w)
          (Result src.bins e d src.word copies V E seeds w),
          (∀ T l, copies*E ≤ T → w ≤ Nat.clog 2 (T+1) → d+1 ≤ l →
            Nat.clog 2 (seeds+copies*E)+(Nat.clog 2 (Fintype.card src.bins.Bin)+keyWidth q (d+2*src.word))+w+1 ≤ l →
            w+Nat.clog 2 (e.count+1)+1 ≤ l →
            f.size ≤ front.bound copies V E w (Fintype.card Data) (Fintype.card src.bins.types) q
              (lev+1) src.word vol T +
              ((1+copies*E*(C*(d+1)^p)+copies*E*Nat.clog 2 (Fintype.card src.bins.Bin)*(2*Fintype.card src.bins.Bin+1)+1) +
                seeds*((sitePattern (n := src.word) src.bins).bins+90*q*(d+2*src.word+1)) +
                (copies*V+copies*E+seeds+1)*F*l^s)) ∧
          ∀ (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*src.word))
            (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
            (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
            (x : Fin copies × (Fin E ⊕ Raw Data V E w w) → Bool),
            (∀ i, Catalog.PlacedAt S h (child i)) →
            (∀ i j, x (i,.inl j) = true ↔ j ∈ Set.range (row i)) →
            (∀ i, SegmentReady S (child i).pack.layout (site i) (row i) (dummy i) (child i).site field
              (child i).charged (fun j => x (i,.inr j))) →
            (∀ i, (∑ c, (child i).pack.layout.width c) ≤ W) →
            NodeReads src level hk seed child site row dummy x f := by
  obtain ⟨P₀,cut,cost,C,p,F,s,hP,build⟩ := selectedOperands_frames src hm
  refine ⟨P₀,cut,cost,C,p,F,s,hP,?_⟩
  intro P bits lev d copies hd hr level hk hc Data instData V E seeds W w field seed vol q den fit run fitV hn hs he wfits
  obtain ⟨_,f,_,_,size,sem⟩ := build (P:=P) (bits:=bits) lev d copies hd hr level hk hc
    V E seeds W w field seed den fit run fitV hn hs he wfits
  refine ⟨f,size,?_⟩
  intro child site row dummy x good present ready cap
  obtain ⟨L,ω,g,dev,receipt,_,output⟩ := sem child site row dummy x good present ready cap
  exact ⟨L,ω,g,dev,receipt,output⟩

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryNamedReceipt
section
/-! # Installing the genuinely selected public pass on its assigned child states

The child's stored directory, exact pin assignment and measured tensor are
read together. One execution of the selector fixes the labels, samples and
sorted input before any histogram word. For each attained histogram the
saved dense physical pack and the actual kernel output satisfy the next
directory and catalog contracts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.NamedReceipt

open Cover Cover.Frame Cover.AddressCircuit Crossing Packing Shortening StaticRows CombiningStep
open Epoch Catalog PreparedBins PublicDenseReceipt PublicSegments PublicParallel PublicDirectory
open PublicRelative ParseBatchSort BankCircuit VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)
    {lev d k V E seeds w : ℕ} {Data P : Type} [Fintype Data] {bits : P → ℕ} {Extra : Type*}

/-- All named predecessor data of the selected kernel, including its immutable local payload. -/
abbrev Child := NamedState D P bits K (lev+2*src.word) V E (Fin E ⊕ Raw Data V E w w) Extra

/-- Raw boolean coordinates of the canonical histogram for the sorted physical stage. -/
noncomputable def word {I Bin : Type} [Fintype I] [Fintype Bin] {level old : ℕ}
    {child : Fin k → PlacedPack D P bits K I old} (stage : Stage m Bin level child)
    (room : ∀ a, stage.matched a < 2^w) (hist : stage.Index e) :
    Words ((I → Deck (level+1)) × Bin) e.count w → Bool :=
  let raw := ((branches e stage.matched room).symm hist).val
  fun z => raw z.1 z.2.1 z.2.2

/-- The selected histogram is recovered at every physical seed and term. -/
theorem word_value {I Bin : Type} [Fintype I] [Fintype Bin] {level old : ℕ}
    {child : Fin k → PlacedPack D P bits K I old} (stage : Stage m Bin level child)
    (room : ∀ a, stage.matched a < 2^w) (hist : stage.Index e) (a : (I → Deck (level+1)) × Bin) (t : Fin e.count) :
    (hist a).val t = value (fun j => word stage room hist (a,t,j)) := by
  let E := branches e stage.matched room
  let g := E.symm hist
  have hv := branches_count e stage.matched room g a t
  change (E g a).val t = _ at hv
  rw [show E g = hist from E.apply_symm_apply hist] at hv
  exact hv

omit [Field K] in
/-- Uniform room for the matched-size words at any installed physical step,
derived from the true expanded cable widths of its input children. -/
theorem room_of_total {I Bin : Type} [Fintype I] [Fintype Bin] {level old : ℕ}
    {child : Fin k → PlacedPack D P bits K I old} (stage : Stage m Bin level child)
    (hm : 0 < m) (W : ℕ) (widths : ∀ i, (∑ z, (child i).pack.layout.width z) ≤ W)
    (fits : k*W < 2^w) : ∀ a, stage.matched a < 2^w := by
  have total : (∑ c, (Normalized.raw child).layout.width c) ≤ k*W := by
    change (∑ c : Σ i, (child i).pack.layout.Edge, (child c.1).pack.layout.width c.2) ≤ _
    rw [Fintype.sum_sigma]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => widths i)
  intro a
  rw [Stage.matched_eq]
  apply (blocks_le_donor _ _ _ hm a).trans_lt
  rw [SeedIntervals.count_eq_sum]
  apply lt_of_le_of_lt _ (total.trans_lt fits)
  exact Finset.sum_le_sum fun z _ => by split <;> first | exact le_rfl | exact Nat.zero_le _

set_option maxHeartbeats 1500000 in
/-- Choose the certified stage at one fixed array of named inputs. The returned
flag and next directory work for all guesses at those very inputs, and each saved
state uses the actual output words. The closure and stage receipts refer to this
same chosen crossing, with the sparse row IDs of the actual child states. -/
theorem install_at_named (hm : 0 < m) (level : lev+1=d+2*src.word) (hk : 0<k)
    (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    (child : Fin k → Child (src := src) (P := P) (bits := bits) (Data := Data)
      (lev := lev) (V := V) (E := E) (w := w) (Extra := Extra))
    (f : Frame ((Fin k × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (PublicDenseReceipt.Seed src.bins lev) e.count w)
      (PublicDenseReceipt.Result src.bins e d src.word k V E seeds w))
    (read : NodeReads src level hk seed (fun i => (child i).placed) (fun i => (child i).names.sites)
      (fun i => (child i).names.cables) (fun i => (child i).names.dummy) (fun z => (child z.1).words z.2) f)
    (W : ℕ) (widths : ∀ i, (∑ z, (child i).placed.pack.layout.width z) ≤ W) (fits : k*W < 2^w) :
    let input := fun i => (child i).placed
    let oldWords := fun z : Fin k × (Fin E ⊕ Raw Data V E w w) => (child z.1).words z.2
    let slot := parallelName (fun i => (child i).names.cables)
    ∃ (sel : src.SelectionAt (d := lev) rfl input hk) (stage : Stage m src.bins.Bin lev input)
      (names : ∀ hist : stage.Index e, Directory (stage.result e hist)
        (siteCapacity e (k*V) seeds) (edgeCapacity e (k*E) seeds)),
      src.ReceiptAt rfl input hk sel ⟨k*E,slot⟩ stage ∧
      (∀ hist, (names hist).sites = siteRows e stage.input (parallelName fun i => (child i).names.sites)
        ((seedLevel level).trans seed).toEmbedding) ∧
      (∀ hist z, ((names hist).cables z).val = stage.cableNumber e ((seedLevel level).trans seed).toEmbedding hist z) ∧
      ∃ room : ∀ a, stage.matched a < 2^w,
        (∀ z, f.eval (Sum.elim oldWords z) (.inr ()) = true ↔ Accepted e stage.matched (fun a t j => z (a,t,j))) ∧
        ∀ hist : stage.Index e,
          let dir := names hist
          let bits' := f.eval (Sum.elim oldWords (word stage room hist)) ∘ Sum.inl
          dir.dense.Reads (src.bins.successorSites src.word e)
            (segmentField (factorEnum D) (src.bins.successorSites src.word e) level) bits' ∧
          PlacedAt (src.bins.successorSites src.word e) h ((stage.result e hist).dense dir.cables) := by
  intro input oldWords slot
  obtain ⟨L,ω,g,dev,⟨R⟩,run⟩ := read
  let stage := src.bins.densePlacedStep input L ω slot g
  let id := (seedLevel level).trans seed
  let dummy := nextDummy e (Normalized.raw input) slot (parallelDummy fun i => (child i).names.dummy) id
  let dir := stage.directory e (parallelName fun i => (child i).names.sites) id.toEmbedding dummy
  let sel : src.Selection input hk := ⟨L,ω,dev⟩
  let room := room_of_total stage hm W widths fits
  refine ⟨sel,stage,dir,⟨R⟩,fun _ => rfl,fun _ _ => rfl,room,fun z => (run z).1,?_⟩
  intro hist
  exact ⟨(run (word stage room hist)).2 hist (word_value stage room hist),
    (R.closure hist).dense (dir hist).cables⟩

set_option maxHeartbeats 1500000 in
/-- The selected histogram guard and saved geometric state on the literal predecessor pins. -/
theorem install_at (hm : 0 < m) (level : lev+1=d+2*src.word) (hk : 0<k)
    (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    (child : Fin k → Child (src := src) (P := P) (bits := bits) (Data := Data)
      (lev := lev) (V := V) (E := E) (w := w) (Extra := Extra))
    (f : Frame ((Fin k × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (PublicDenseReceipt.Seed src.bins lev) e.count w)
      (PublicDenseReceipt.Result src.bins e d src.word k V E seeds w))
    (read : NodeReads src level hk seed (fun i => (child i).placed) (fun i => (child i).names.sites)
      (fun i => (child i).names.cables) (fun i => (child i).names.dummy) (fun z => (child z.1).words z.2) f)
    (W : ℕ) (widths : ∀ i, (∑ z, (child i).placed.pack.layout.width z) ≤ W) (fits : k*W < 2^w) :
    let input := fun i => (child i).placed
    let oldWords := fun z : Fin k × (Fin E ⊕ Raw Data V E w w) => (child z.1).words z.2
    let slot := parallelName (fun i => (child i).names.cables)
    ∃ (sel : src.SelectionAt (d := lev) rfl input hk) (stage : Stage m src.bins.Bin lev input)
      (names : ∀ hist : stage.Index e, Directory (stage.result e hist)
        (siteCapacity e (k*V) seeds) (edgeCapacity e (k*E) seeds)),
      src.ReceiptAt rfl input hk sel ⟨k*E,slot⟩ stage ∧
      ∃ room : ∀ a, stage.matched a < 2^w,
        (∀ z, f.eval (Sum.elim oldWords z) (.inr ()) = true ↔ Accepted e stage.matched (fun a t j => z (a,t,j))) ∧
        ∀ hist : stage.Index e,
          let dir := names hist
          let bits' := f.eval (Sum.elim oldWords (word stage room hist)) ∘ Sum.inl
          dir.dense.Reads (src.bins.successorSites src.word e)
            (segmentField (factorEnum D) (src.bins.successorSites src.word e) level) bits' ∧
          PlacedAt (src.bins.successorSites src.word e) h ((stage.result e hist).dense dir.cables) := by
  obtain ⟨sel,stage,names,receipt,_,_,rest⟩ := install_at_named src hm level hk seed child f read W widths fits
  exact ⟨sel,stage,names,receipt,rest⟩

end PackedHistoryCircuit.Normalized.NamedReceipt

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P075
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubeGroupDirectoryBalances
section


/-! # Balanced incoming loads on the native seven-word delivery array

Sparse row placement may introduce holes and move zero-width entries to dummy
destinations. After decoding the chosen label words, every actual delivery
still contributes its exact width to the same bin as the original network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Crossing Physical MeanChoice LabelIndex Finset

variable {l : GroupWeights.Layout} {dir : LabelIndex.Layout} {before : ℕ → ℕ} {ep : Endpoints dir before}
variable {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {A : Type*} [Fintype A]

/-- The grouped directory's incoming-label bound follows from the physical
packed network and the actual sparse cable and delivery row placement. -/
theorem directory_data_balanced (N : Network D P bits) (cell : N.Site → Cell)
    (recv : A → Cell) (w : A → ℕ) (cellNum : Cell ≃ Fin dir.cells)
    {edgeOrd : N.CrossingEdge cell ↪ Fin dir.cableCount} {dataOrd : A ↪ Fin dir.deliveryCount}
    (placement : RowPlacement (networkRows N cell recv w) (fromTables dir before ep)
      cellNum (edgeOrd.sumMap dataOrd)) (cells : l.cells = dir.cells)
    (n : ℕ) (hd : 0 < l.groups) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv w W M (l.groups^(n+1))) (u : Label (n+1) l.groups) :
    let widths := fun j : Fin dir.deliveryCount => (deliveryAt dir before j.val).2
    Balancing.load (Balancing.datum (fun j : Balancing.Bits widths => directoryRecv cells ep j.1) u)
      (directoryLabel cells hd ep n) ≤ 4*W/((l.groups^(n+1) : ℕ) : ℝ) := by
  intro widths
  let label := fun c : Cell => decodeProduct n l.groups hd
    (tableCodes dir before ep (l.groups^(n+1)-1) (cellNum c))
  have trueBound := (tableCodes_balanced N cell recv w dir before ep cellNum placement n l.groups hd budget).2 u
  have shift : (∑ a, if label (recv a) = u then (w a : ℝ) else 0) =
      ∑ j, if directoryLabel cells hd ep n (directoryRecv cells ep j) = u then (widths j : ℝ) else 0 := by
    apply Fintype.sum_of_injective dataOrd dataOrd.injective
    · intro j miss
      have unused := placement.unused (.inr j) (by
        rintro ⟨e|a,eq⟩
        · contradiction
        · exact miss ⟨a,Sum.inr.inj eq⟩)
      change widths j = 0 at unused
      simp [unused]
    · intro a
      have atRow := placement.live (.inr a)
      change rowEquivalent (.delivery ⟨(deliveryAt dir before (dataOrd a).val).1,_⟩ (widths (dataOrd a)))
        (.delivery (cellNum (recv a)) (w a)) at atRow
      rcases atRow with eq | ⟨zrow,zorig⟩
      · obtain ⟨cellEq,widthEq⟩ := Traffic.delivery.inj eq
        have he : finCongr cells (directoryRecv cells ep (dataOrd a)) = cellNum (recv a) :=
          Fin.ext (congrArg Fin.val cellEq)
        simp only [directoryLabel,he,widthEq,label]
      · change widths (dataOrd a) = 0 at zrow
        change w a = 0 at zorig
        simp [zrow,zorig]
  rw [datum_load_eq_widths (directoryLabel cells hd ep n) (directoryRecv cells ep) widths u,← shift]
  rw [← datum_load_eq_widths label recv w u]
  exact trueBound

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubeTeamOwnedLabelWords
section


/-! # Winning labels and incoming demands in the actual two-stage native return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical

/-- Recover both per-cell tables from the actual label/interval return. Its
second pass writes the directed-pair widths and cable ordinals above both
of these earlier arrays. -/
theorem labelDirectoryWords_of_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {es out final}
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) s m es out final)
    (fit : LabelPrefixFits (pub 0).val w (readings m)) :
    let before := readings m
    let base := (pub 0).val
    let dir := LabelIndex.layout base before
    let lab := before (base+48)
    dir.data+dir.cells ≤ before (base+57) →
      GroupWeights.DirectoryWords dir before fit.endpoints (dir.labels-1) lab (readings final) := by
  intro before base dir lab demandsLow
  obtain ⟨u,mid,fs,gs,_,chooser,intervals⟩ := Runs.seq_iff.mp run
  let l := NativeIntervals.chooserLayout dir base lab (before (base+57)) (before (base+58))
  have positive : 0 < dir.labels := fit.positive
  have frame : base+58 < lab := fit.frame
  have heads : lab+dir.cells ≤ dir.heads := fit.heads
  have hz : dir.labels = (dir.labels-1)+1 := by omega
  have tables := GroupWeights.native_directory_words pub mac (dir.labels-1) s m fit.endpoints fit.allocated hz
    heads (by omega : base+56 < dir.heads) fit.means fit.envelope
  have words := ((tables.asTest LabelIndex.directoryProgram_deterministic).sound chooser).2
  obtain ⟨log,t,mt,computed,_,_,_,below⟩ := LabelIndex.native_table_codes pub mac (dir.labels-1) s m
    fit.endpoints fit.allocated hz heads (by omega : base+56 < dir.heads) fit.means fit.envelope
  obtain ⟨_,_,eq⟩ := chooser.unique_of_deterministic LabelIndex.directoryProgram_deterministic computed
  have keep (x : ℕ) (hx : x < lab) : readings mid x = before x := by
    rw [eq]
    exact congrArg Fin.val (below x hx)
  have bound (j : Fin dir.cells) : readings mid (lab+j.val) < dir.labels := by
    have h := words.labels j
    change readings mid (lab+j.val) = _ at h
    rw [h]
    exact (tableCodes dir before fit.endpoints (dir.labels-1) j).isLt.trans_le (by omega)
  have room := NativeIntervals.chooser_interval_fits dir before (readings mid) base lab l.widths l.ordinals w
    fit.endpoints keep bound positive fit.cables frame fit.widths fit.ordinals fit.space fit.envelope
  have field (j : ℕ) (hj : j ≤ 58) := keep (base+j) (by omega)
  have fields : l.Fields (readings mid) := ⟨field 6 (by decide),field 7 (by decide),field 48 (by decide),
    field 56 (by decide),field 57 (by decide),field 58 le_rfl⟩
  obtain ⟨trace,z,last,actual,_,_,image⟩ := NativeIntervals.run_prepare pub mac l u mid room rfl fields
  obtain ⟨_,_,res⟩ := intervals.unique_of_deterministic (by decide) actual
  rw [res]
  have result : l.Image (readings mid) l.count (readings last) := image
  have ord : l.widths+dir.labels^2 ≤ l.ordinals := fit.ordinals
  have labelsLow : lab+dir.cells ≤ l.widths := fit.widths
  change dir.data+dir.cells ≤ l.widths at demandsLow
  apply words.congr
  · intro c
    have hc : c.val < dir.cells := c.isLt
    exact result.outside (lab+c.val) (by omega) (by omega)
  · intro c
    have hc : c.val < dir.cells := c.isLt
    exact result.outside (dir.data+c.val) (by omega) (by omega)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubeLabelCommonTeams
section


/-! # The same physical label and demand at all teams

The native chooser and interval pass read each team's own local RAM. Equal original
traffic and public cell numbering give the same chosen label and incoming width in
every returned memory, even with relocated sparse rows and different dummy endpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open VPVNP.BurstRAM RoutingISA RoutingISA.LocalRow Crossing Physical MeanChoice LabelIndex Finset
open scoped BigOperators Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell] {A : Type*} [Fintype A]
variable (N : Network D P bits) (cell : N.Site → Cell) (recv : A → Cell) (width : A → ℕ)

/-- Read back the mathematical label and total incoming original delivery width from
one actual pair of output arrays. Empty inserted rows and zero-width originals contribute zero. -/
theorem DirectoryWords.network {dir : LabelIndex.Layout} {before after : ℕ → ℕ} {ep : Endpoints dir before}
    {z lab : ℕ} (out : DirectoryWords dir before ep z lab after) (cells : Cell ≃ Fin dir.cells)
    {edges : N.CrossingEdge cell ↪ Fin dir.cableCount} {data : A ↪ Fin dir.deliveryCount}
    (place : RowPlacement (networkRows N cell recv width) (fromTables dir before ep) cells (edges.sumMap data))
    (c : Cell) :
    after (lab+(cells c).val) = (meanPackedCodes N cell recv width ((List.finRange dir.cells).map cells.symm) z c).val ∧
    after (dir.data+(cells c).val) = ∑ j, if recv j=c then width j else 0 := by
  refine ⟨?_,?_⟩
  · rw [out.labels,tableCodes_eq_meanPackedCodes N cell recv width dir before ep cells place]
    simp
  · rw [out.demands]
    symm
    apply Fintype.sum_of_injective data data.injective
    · intro j miss
      have unused := place.unused (.inr j) (by
        rintro ⟨e|a,eq⟩
        · contradiction
        · exact miss ⟨a,Sum.inr.inj eq⟩)
      change (deliveryAt dir before j.val).2 = 0 at unused
      simp [unused]
    · intro a
      have row := place.live (.inr a)
      change rowEquivalent (.delivery ⟨(deliveryAt dir before (data a).val).1,_⟩ (deliveryAt dir before (data a).val).2)
        (.delivery (cells (recv a)) (width a)) at row
      rcases row with eq | ⟨left,right⟩
      · obtain ⟨loc,sz⟩ := Traffic.delivery.inj eq
        have key := congrArg Fin.val loc
        change (deliveryAt dir before (data a).val).1 = (cells (recv a)).val at key
        have same : (cells (recv a)).val=(cells c).val ↔ recv a=c := ⟨fun h => cells.injective (Fin.ext h),fun h => h ▸ rfl⟩
        simp only [key,sz,same]
      · change (deliveryAt dir before (data a).val).2 = 0 at left
        change width a = 0 at right
        simp [left,right]

/-- Identical results of the actual two-stage assembly on arbitrary teams that share
one original packed network, delivery placement and ascending public cell order. -/
theorem common_selected_words {T : Type*} {w : ℕ} (pub : T → Arg → Word w) (mac : T → TeamOpcode.Macros w 8)
    (bank : T → Bank w) (mem selected : T → Memory w) (events : T → List (TeamRAM.Event w)) (post : T → Bank w)
    (run : ∀ t, Runs (pub t) (mac t) (.seq LabelIndex.directoryProgram NativeIntervals.prepare)
      (bank t) (mem t) (events t) (post t) (selected t))
    (fit : ∀ t, LabelPrefixFits (pub t 0).val w (readings (mem t))) (z : ℕ) (order : List Cell) :
    let dir := fun t => LabelIndex.layout (pub t 0).val (readings (mem t))
    let lab := fun t => readings (mem t) ((pub t 0).val+48)
    ∀ (cells : ∀ t, Cell ≃ Fin (dir t).cells) (edges : ∀ t, N.CrossingEdge cell ↪ Fin (dir t).cableCount)
      (data : ∀ t, A ↪ Fin (dir t).deliveryCount),
      (∀ t, RowPlacement (networkRows N cell recv width) (fromTables (dir t) (readings (mem t)) (fit t).endpoints)
        (cells t) ((edges t).sumMap (data t))) →
      (∀ t, (List.finRange (dir t).cells).map (cells t).symm = order) →
      (∀ t, (dir t).labels-1 = z) → (∀ t, (dir t).data+(dir t).cells ≤ readings (mem t) ((pub t 0).val+57)) →
      ∀ t u c, readings (selected t) (lab t+(cells t c).val) = readings (selected u) (lab u+(cells u c).val) ∧
        readings (selected t) ((dir t).data+(cells t c).val) = readings (selected u) ((dir u).data+(cells u c).val) := by
  intro dir lab cells edges data placement ascending symbols room t u c
  have one (i : T) := (labelDirectoryWords_of_run (pub i) (mac i) (bank i) (mem i) (run i) (fit i) (room i)).network
    N cell recv width (cells i) (placement i) c
  have get (i : T) : readings (selected i) (lab i+(cells i c).val) = (meanPackedCodes N cell recv width order z c).val ∧
      readings (selected i) ((dir i).data+(cells i c).val) = ∑ j, if recv j=c then width j else 0 := by
    have h := one i
    change readings (selected i) (lab i+(cells i c).val) =
      (meanPackedCodes N cell recv width ((List.finRange (dir i).cells).map (cells i).symm) ((dir i).labels-1) c).val ∧ _ at h
    rwa [ascending,symbols] at h
  exact ⟨(get t).1.trans (get u).1.symm,(get t).2.trans (get u).2.symm⟩

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0382x1
section


-- SOURCE OAI.Computability.BorderVNP.CubeScatterCoownedTape
section
/-! # The local transmission tape determined by the four public descriptor fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing


/-- List the assigned bits of each shared row whose two endpoints are the current team,
in native row order and then in increasing offset order. -/
def coownedStream {N : ℕ} (tab : TableLayout) (row : ℕ → TableRow) (u : Fin N)
    (bits : ℕ → ℕ → Bool) : List Bool :=
  (List.range tab.count).flatMap fun i =>
    if (row i).kind=0 ∧ (row i).first=u.val ∧ (row i).second=u.val then
      List.ofFn (fun j : Fin (row i).width => bits i j.val)
    else []

private theorem sharedHere_iff {w : ℕ} (r : Range w) (self : Word w) :
    r.selected self = some (some .sharedHere) ↔ r.kind = 0 ∧ self = r.teamA ∧ r.teamA = r.teamB := by
  refine ⟨sharedHere_fields,?_⟩
  rintro ⟨tag,localTeam,same⟩
  simp [Range.selected,Range.bank,decision,Decision.role,tag,localTeam,same]

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}

/-- In any returned delivery, the complete local word for an assignment agrees with the
layout-defined stream. It depends only on the public record columns and the assigned bits. -/
theorem ReturnedDelivery.tableChoiceBits_eq_coownedStream
    (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins)
    (u : Fin (R+1)) (bits : ℕ → ℕ → Bool) :
    tableChoiceBits (H u).rows (H u).team bits (H u).count = coownedStream f.table f.row u bits := by
  let take (i : ℕ) := if (f.row i).kind=0 ∧ (f.row i).first=u.val ∧ (f.row i).second=u.val then
      List.ofFn (fun j : Fin (f.row i).width => bits i j.val) else []
  have atRow (i : ℕ) (hi : i < f.table.count) : ((H u).rows i).choiceBits (H u).team (bits i) = take i := by
    obtain ⟨tag,first,second,len,_⟩ := tableRange_fields (f.image u) f.allocated (f.records u) hi
    rw [← f.ranges u] at tag first second len
    have here := (f.bank u).team
    have sel : ((H u).rows i).selected (H u).team = some (some .sharedHere) ↔
        (f.row i).kind = 0 ∧ (f.row i).first = u.val ∧ (f.row i).second = u.val := by
      rw [sharedHere_iff]
      simp only [Fin.ext_iff,Fin.val_zero,tag,here,first,second]
      omega
    by_cases localPair : (f.row i).kind=0 ∧ (f.row i).first=u.val ∧ (f.row i).second=u.val
    · simp only [Range.choiceBits,sel.mpr localPair,ite_true,take,localPair]
      exact congrArg (fun z => List.ofFn (fun j : Fin z => bits i j.val)) len
    · simp only [Range.choiceBits,sel.not.mpr localPair,ite_false,take,localPair]
  have earlier (k : ℕ) (hk : k ≤ f.table.count) :
      tableChoiceBits (H u).rows (H u).team bits k = (List.range k).flatMap take := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [tableChoiceBits,List.range_succ,List.flatMap_append,ih (by omega),atRow k hk]
      simp
  rw [f.fullCount]
  exact earlier _ le_rfl

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterTransmissionFiber
section
/-! # Multiplicity one for the physical transmission of a cube term

The family of local tapes depends only on the original public record columns
and the prescribed cube words. Its complete physical exterior is constructed
from the forced data, the common header and those same cube words. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w}
variable {before : Fin (R+1) → Memory w} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}
variable {a q blocks K h : ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

/-- Exterior assignment of a term carrying the given full binary header and
the original compact data and shared rows of its public schedule. -/
noncomputable def cubeExterior (G : Wiring R r t d link inner n Edge) (L : WireLayout (R+1) r link)
    (tab : TableLayout) (row : ℕ → TableRow) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (guess : Fin (R+1) → ℕ → Bool) (g : SharedRows.Layout) (raw : Symbols q → List Bool)
    (header : List Bool) (length : header.length = L.header) : Exterior R r link → Bool :=
  JointHeader.exterior L header length (tab.recordPayload row (G.assignedRows guess D pp lp
    (fun i => assignedShared g raw i.val)))

/-- Exactly one family of full native route returns carries the term's prescribed
local tapes. This is a statement on genuine returning event histories from each
team's populated input RAM. It permits arbitrary co-ownership and zero-width
rows and imposes no additional exterior check on the given canonical input. -/
theorem unique_assigned_routes (header : List Bool) (len : header.length = L.header)
    (raw : Symbols q → List Bool) (lengths : ∀ p, (raw p).length = SharedRows.reserved blocks K h decl p)
    (input : SharedRoutePrepared G pin (cubeExterior G L tab row D pp lp guess g raw header len) L D pp lp
      owner origin stride tab row pub before dst ib hb sb guess)
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (regs : Fin (R+1) → Bank w)
    (emitted : ∀ u, g.Emitted (src u) (readings (before u))) (fitted : ∀ u, g.Fits w (src u))
    (records : tab.records = g.records) (count : tab.count = g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length = g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) (fixed : Block (R+1)) :
    ∃! z : ∀ u, Returns route (pub u) (mac u) (regs u) (before u),
      ∀ u, (z u).val.1.flatMap TeamRAM.Event.choices = coownedStream tab row u (assignedShared g raw) := by
  let pay := tab.recordPayload (N := R+1) row (G.assignedRows guess D pp lp fun i => assignedShared g raw i.val)
  let ext := cubeExterior G L tab row D pp lp guess g raw header len
  have checked := (JointHeader.exterior_unique L fixed header len (fun _ _ _ => false) pay ext).mpr rfl
  obtain ⟨z,H,f,ft,fr,_,_,all⟩ := input.realize mac regs emitted fitted records count dataCount room frame raw lengths checked
  have tape (u : Fin (R+1)) : (z u).val.1.flatMap TeamRAM.Event.choices = coownedStream tab row u (assignedShared g raw) :=
    (all u).2.1.trans ((f.tableChoiceBits_eq_coownedStream u _).trans (by rw [ft,fr]))
  refine ⟨z,tape,?_⟩
  intro alt same
  funext u
  exact (all u).2.2.1 (alt u) ((same u).trans (tape u).symm)

/-- Every family of actual returned header copies and routes yields precisely
its layout-defined local tapes and canonical exterior, so the two sides of the
multiplicity statement name exactly the same assignment. -/
theorem recovered_route_fiber {ext : Exterior R r link → Bool}
    (input : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (header : ReturnedHeaders G pin ext L w) (fixed : Block (R+1))
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (regs : Fin (R+1) → Bank w)
    (z : ∀ u, Returns route (pub u) (mac u) (regs u) (before u))
    (emitted : ∀ u, g.Emitted (src u) (readings (before u))) (fitted : ∀ u, g.Fits w (src u))
    (records : tab.records = g.records) (count : tab.count = g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length = g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) :
    ∃ (H : Fin (R+1) → TeamHistory w)
      (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H (fun u => G.pinLayout u (ib u) (hb u) (sb u))),
      f.table = tab ∧ f.row = row ∧ SharedWriters f g src ∧
      ext = cubeExterior G L tab row D pp lp guess g (f.receivedRows g group) (JointHeader.observed L ext fixed)
        (JointHeader.observed_length ..) ∧ ∀ u, (H u).history.val.2 = (z u).val.2 ∧
        JointHeader.FlatAt (header.returned u).val.2.2 (header.dest u) (JointHeader.observed L ext fixed) ∧
        (z u).val.1.flatMap TeamRAM.Event.choices = coownedStream tab row u (assignedShared g (f.receivedRows g group)) := by
  obtain ⟨H,f,ft,fr,writer,he,all⟩ := input.recover header fixed mac regs z emitted fitted records count dataCount room frame
  let raw := f.receivedRows g group
  have target : ext = cubeExterior G L f.table f.row D pp lp guess g raw (JointHeader.observed L ext fixed)
      (JointHeader.observed_length ..) := he
  rw [ft,fr] at target
  refine ⟨H,f,ft,fr,writer,target,?_⟩
  intro u
  exact ⟨(all u).1,(all u).2.1,(all u).2.2.trans ((f.tableChoiceBits_eq_coownedStream u _).trans (by rw [ft,fr]))⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepRouteFiber
section
/-! # The joint route fiber on an actual observed exterior

Read every shared row from the lower symbol's physical destination bank. On
the observed exterior, these row words index all and only the simultaneous
returns of the native route, including slots whose two owners coincide.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w}
    {before : Fin (R+1) → Memory w} {dst ib hb sb : Fin (R+1) → ℕ} {guess : Fin (R+1) → ℕ → Bool}
    {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {a q blocks K h : ℕ}
    {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)

variable (input : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (header : ReturnedHeaders G pin ext L w) (fixed : Block (R+1))
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (regs : Fin (R+1) → Bank w)

abbrev JointRoutes := ∀ u : Fin (R+1), Returns route (pub u) (mac u) (regs u) (before u)
local notation "Routes" => JointRoutes (pub := pub) (before := before) mac regs

/-- Physical decoder of all the shared words from the actual returned states. -/
def readRouteRows (row : ℕ → TableRow) (g : SharedRows.Layout) (group : Fin q → Fin (R+1))
    (mem : Fin (R+1) → Memory w) (p : Symbols q) : List Bool :=
  receivedWord (mem (group p.val.1)) (g.view p.val.1 p.val.2) (row (sharedIndex g p)).width

theorem readback {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins) (z : Routes)
    (fr : f.row = row) (returned : ∀ u, (H u).history.val.2 = (z u).val.2) :
    f.receivedRows g group = readRouteRows row g group (fun u => (z u).val.2.2) := by
  funext p
  simp only [ReturnedDelivery.receivedRows,readRouteRows,sharedIndex,fr,
    show (H (group p.val.1)).history.val.2.2 = (z (group p.val.1)).val.2.2 from congrArg Prod.snd (returned _)]

variable (emitted : ∀ u, g.Emitted (src u) (readings (before u))) (fitted : ∀ u, g.Fits w (src u))
    (records : tab.records = g.records) (count : tab.count = g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length = g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)

include input emitted fitted records count dataCount room frame in
theorem returned_stream (z : Routes) (sched : Fin (R+1) → Memory w)
    (scheduled : ∀ u, ∃ log t, Runs (pub u) (mac u) scheduleTable (regs u) (before u) log t (sched u)) :
    ∀ u, (z u).val.1.flatMap TeamRAM.Event.choices =
      tableChoiceBits (tableRange tab (sched u)) (directoryFrame (pub u) (sched u) 0)
        (assignedShared g (readRouteRows row g group (fun v => (z v).val.2.2))) tab.count := by
  obtain ⟨H,f,ft,fr,fb,real⟩ := exists_delivery_of_routes tab row pub mac regs before _ z input.allocated input.ordered
    input.rowFit input.teams input.widths input.base input.fields input.records dst ib hb sb input.frame input.fit
    input.capacity input.physical input.inputBefore input.written
  have writer : SharedWriters f g src := ⟨fun u => fb ▸ emitted u,fitted,ft ▸ records,ft ▸ count,room⟩
  have reads := readback (g := g) (group := group) mac regs f z fr (fun u => (real u).1)
  intro u
  obtain ⟨es,bank,run⟩ := (real u).2.2.2.2.2.2.1
  obtain ⟨fs,bank',run'⟩ := scheduled u
  have mem := (run.unique_of_deterministic (by decide) run').2.2
  have tape := (real u).2.1.symm.trans (writer.recovered_local_tape frame dataCount u)
  simpa only [reads,TeamHistory.team,(real u).2.2.2.1,(real u).2.2.2.2.1,mem,
    f.fullCount u,ft] using tape

/-- The free row words must fit their declared lengths and place the exact observed
exterior, with all source deliveries, relay copies and padding bits. -/
def RouteWords (raw : Symbols q → List Bool) : Prop :=
  (∀ p, (raw p).length = SharedRows.reserved blocks K h decl p) ∧
    ext = JointHeader.exterior L (JointHeader.observed L ext fixed) (JointHeader.observed_length ..)
      (tab.recordPayload row (G.assignedRows guess D pp lp (fun i => assignedShared g raw i.val)))

set_option maxRecDepth 10000 in
include input header emitted fitted records count dataCount room frame in
/-- An explicit bijection on the full joint native route domain. Its forward
map reads physical destination banks. Its inverse replays every local slot of
each prescribed raw word on its real word-RAM input. -/
noncomputable def SharedRoutePrepared.routeWordsEquiv :
    Routes ≃ {raw : Symbols q → List Bool //
      RouteWords (G := G) (ext := ext) (L := L) (D := D) (pp := pp) (lp := lp) (guess := guess)
        (tab := tab) (row := row) (g := g) (blocks := blocks) (K := K) (h := h) (decl := decl) fixed raw} := by
  let read (z : Routes) := readRouteRows row g group (fun v => (z v).val.2.2)
  have passed (z : Routes) : RouteWords (G := G) (ext := ext) (L := L) (D := D) (pp := pp) (lp := lp)
      (guess := guess) (tab := tab) (row := row) (g := g) (blocks := blocks) (K := K) (h := h)
      (decl := decl) fixed (read z) := by
    obtain ⟨H,f,ft,fr,writer,physical,real⟩ := input.recover header fixed mac regs z emitted fitted records count dataCount room frame
    have rb := readback (g := g) (group := group) mac regs f z fr (fun u => (real u).1)
    refine ⟨fun p => ?_,?_⟩
    · rw [show read z = f.receivedRows g group from rb.symm]
      exact (writer.declaredRows frame p).2.2.1
    · unfold read
      let canonical (t : TableLayout) (rs : ℕ → TableRow) (raw : Symbols q → List Bool) :=
        JointHeader.exterior L (JointHeader.observed L ext fixed) (JointHeader.observed_length ..)
          (t.recordPayload rs (G.assignedRows guess D pp lp (fun i => assignedShared g raw i.val)))
      change ext = canonical f.table f.row (f.receivedRows g group) at physical
      change ext = canonical tab row _
      exact physical.trans (by rw [ft,fr,rb])
  refine Equiv.ofBijective (fun z => ⟨read z,passed z⟩) ⟨?_,?_⟩
  · intro x y eq
    have rx : read x = read y := congrArg Subtype.val eq
    choose es endBank sched runs _cost _rest _image using fun u =>
      scheduleTable_image (pub u) (mac u) (regs u) (before u) tab row input.allocated input.rowFit
        (input.base u) (input.fields u) (input.records u)
    have supplied (u : Fin (R+1)) : ∃ log t, Runs (pub u) (mac u) scheduleTable (regs u) (before u) log t (sched u) := ⟨es u,endBank u,runs u⟩
    have tx := returned_stream input mac regs emitted fitted records count dataCount room frame x sched supplied
    have ty := returned_stream input mac regs emitted fitted records count dataCount room frame y sched supplied
    funext u
    have same : (x u).val.1.flatMap TeamRAM.Event.choices = (y u).val.1.flatMap TeamRAM.Event.choices := by
      rw [tx,ty]
      exact congrArg (fun bs => tableChoiceBits _ _ (assignedShared g bs) _) rx
    obtain ⟨h1,h2,h3⟩ := DiagonalResidueRAM.unique_returns (c := route) (route.program_tag_native (by decide)) (x u).property (y u).property
      (tail := []) (tail' := []) (by simpa using same)
    exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))
  · rintro ⟨raw,hlen,hext⟩
    let high (_ _ : Fin (R+1)) (_ : ℕ) := false
    have checks := (JointHeader.exterior_unique L fixed _ (JointHeader.observed_length ..) high _ ext).mpr hext
    obtain ⟨z,H,f,_ft,fr,_writer,rb,real⟩ := input.realize mac regs emitted fitted records count dataCount room frame raw hlen checks
    exact ⟨z,Subtype.ext ((readback (g := g) (group := group) mac regs f z fr (fun u => (real u).1)).symm.trans rb)⟩

/-- The decoder in the bijection reads exactly the actual returned destination words. -/
theorem SharedRoutePrepared.routeWordsEquiv_apply (z : Routes) :
    (input.routeWordsEquiv header fixed mac regs emitted fitted records count dataCount room frame z).val =
      readRouteRows row g group (fun u => (z u).val.2.2) := rfl

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveExteriorRoutes
section
/-! # Eliminating the entire physical exterior at a fixed positive source header

The common header occupies every unordered block. The incoming deliveries, relay
legs, co-owned route choices and unused zeros are then forced by the actual shared
row words. The equivalence retains these words even when a subsequent stage returns
field or signed value zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge) (L : WireLayout (R+1) r link)
variable (tab : TableLayout) (row : ℕ → TableRow) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
variable (guess : Fin (R+1) → ℕ → Bool) (g : SharedRows.Layout)
variable {axes groups blocks K h : ℕ} (decl : LengthDeclaration axes groups)
variable (fixed : Block (R+1)) (header : List Bool) (len : header.length = L.header)

/-- Exterior assignments on which every block carries the specified exact list. -/
abbrev HeaderExterior (L : WireLayout (R+1) r link) (header : List Bool) :=
  {ext : Exterior R r link → Bool // ∀ b, JointHeader.observed L ext b = header}

/-- The full list observed at every block of the constructed canonical exterior. -/
theorem observed_exterior (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) (b : Block (R+1)) :
    JointHeader.observed L (JointHeader.exterior L header len payload) b = header := by
  unfold JointHeader.observed
  rw [JointHeader.exterior_header]
  apply List.ext_getElem (by simp [len])
  intro j hj _
  simp only [List.getElem_ofFn,JointHeader.headerBits]

theorem exterior_congr {xs ys : List Bool} {hx : xs.length = L.header} {hy : ys.length = L.header}
    (eq : xs=ys) (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) :
    JointHeader.exterior L xs hx payload = JointHeader.exterior L ys hy payload := by subst ys; rfl

set_option quotPrecheck false in
local notation "Raw" => {z : Symbols groups → List Bool // ∀ p, (z p).length = SharedRows.reserved blocks K h decl p}
set_option quotPrecheck false in
local notation "Admitted" x => {z : Symbols groups → List Bool // RouteWords (G:=G) (ext:=Subtype.val x) (L:=L)
  (D:=D) (pp:=pp) (lp:=lp) (guess:=guess) (tab:=tab) (row:=row) (g:=g) (blocks:=blocks) (K:=K) (h:=h) (decl:=decl) fixed z}

/-- Exactly one exterior can carry a fixed family of routed shared words. Summing
over all complete exteriors with this source header therefore introduces no factor. -/
noncomputable def exteriorRouteWordsEquiv (len : header.length = L.header) :
    (Σ x : HeaderExterior L header, Admitted x) ≃ Raw := by
  let payload := fun (z : Symbols groups → List Bool) => tab.recordPayload (N:=R+1) row
    (G.assignedRows guess D pp lp fun i => assignedShared g z i.val)
  let ext := fun z : Raw => JointHeader.exterior L header len (payload z.val)
  have common (z : Raw) : ∀ b, JointHeader.observed L (ext z) b = header :=
    observed_exterior L header len (payload z.val)
  let choose := fun z : Raw => (⟨ext z,common z⟩ : HeaderExterior L header)
  let embed (z : Raw) : Admitted (choose z) := by
    refine ⟨z.val,z.property,?_⟩
    change JointHeader.exterior L header len (payload z.val) = JointHeader.exterior L
      (JointHeader.observed L (ext z) fixed) _ (payload z.val)
    exact (exterior_congr L (common z fixed) (payload z.val)).symm
  refine { toFun := fun a => ⟨a.2.val,a.2.property.1⟩
           invFun := fun z => ⟨choose z,embed z⟩
           left_inv := ?_
           right_inv := fun _ => rfl }
  rintro ⟨x,z⟩
  have forced := z.property.2
  change x.val = JointHeader.exterior L (JointHeader.observed L x.val fixed) _ (payload z.val) at forced
  have same : choose ⟨z.val,z.property.1⟩ = x := Subtype.ext ((forced.trans (exterior_congr L (x.property fixed) (payload z.val))).symm)
  apply Sigma.ext same
  let raw : Raw := ⟨z.val,z.property.1⟩
  change HEq (embed raw) z
  apply (Subtype.heq_iff_coe_eq (a1:=embed raw) (a2:=z) ?_).mpr
  · rfl
  · intro word
    rw [show choose raw = x from same]

/-- The inverse constructs the entire literal shared assignment from the source
header and all scheduled data, including zero padding and both relay legs. -/
theorem exteriorRouteWordsEquiv_symm (z : Raw) :
    ((exteriorRouteWordsEquiv G L tab row D pp lp guess g decl fixed header len).symm z).1.val =
      cubeExterior G L tab row D pp lp guess g z.val header len := rfl

/-- A length-correct list of shared row words has the finite cardinality of the
specified binary positions, including empty rows. -/
@[instance_reducible] noncomputable def routeRowWordFintype : Fintype Raw := by
  let positions := (p : Symbols groups) → Fin (SharedRows.reserved blocks K h decl p) → Bool
  let e : Raw ≃ positions := {
    toFun := fun z p j => (z.val p)[j.val]'(j.isLt.trans_eq (z.property p).symm)
    invFun := fun z => ⟨fun p => List.ofFn (z p),fun _ => List.length_ofFn⟩
    left_inv := fun z => Subtype.ext (funext fun p => by
      apply List.ext_getElem (List.length_ofFn.trans (z.property p).symm)
      intro i _ _
      simp only [List.getElem_ofFn])
    right_inv := fun z => funext fun p => funext fun i => by simp only [List.getElem_ofFn] }
  exact Fintype.ofEquiv positions e.symm

/-- After the actual native programs are initialized on their own exterior, all
joint route traces at this header are indexed by the raw selector/crossing words.
The inverse is the real simultaneous native replay, including all co-owned choices. -/
noncomputable def exteriorNativeRoutesEquiv (len : header.length = L.header) {pin : Fin d → Bool} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {dst ib hb sb : Fin (R+1) → ℕ} {src : HeaderExterior L header → Fin (R+1) → ℕ → ℕ}
    {group : Fin groups → Fin (R+1)} {anchor : Fin (R+1)}
    (pub : HeaderExterior L header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8)
    (regs : HeaderExterior L header → Fin (R+1) → Bank w) (before : HeaderExterior L header → Fin (R+1) → Memory w)
    (initialized : ∀ x : HeaderExterior L header, SharedRoutePrepared G pin x.val L D pp lp owner origin stride tab row (pub x) (before x) dst ib hb sb guess)
    (copies : ∀ x : HeaderExterior L header, ReturnedHeaders G pin x.val L w) (emitted : ∀ x u, g.Emitted (src x u) (readings (before x u)))
    (fitted : ∀ x u, g.Fits w (src x u)) (records : tab.records = g.records)
    (count : tab.count = g.dataCount+g.groups.choose 2) (dataCount : (D.directory pp lp).length = g.dataCount)
    (room : g.banks+g.stride*g.groups^2 ≤ 2^w) (frame : ∀ x, SymbolFrame g (src x anchor) blocks K h decl group) :
    (Σ x : HeaderExterior L header, ∀ u, Returns route (pub x u) (mac x u) (regs x u) (before x u)) ≃ Raw :=
  (Equiv.sigmaCongrRight fun x => (initialized x).routeWordsEquiv (copies x) fixed (mac x) (regs x)
    (emitted x) (fitted x) records count dataCount room (frame x)).trans
    (exteriorRouteWordsEquiv G L tab row D pp lp guess g decl fixed header len)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedRouteState
section
/-! # The returned route's named records, frames and destination rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube Physical Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w}
    {before : Fin (R+1) → Memory w} {dst ib hb sb : Fin (R+1) → ℕ}
    {guess : Fin (R+1) → ℕ → Bool}
    (input : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (regs : Fin (R+1) → Bank w)
    (z : ∀ u, Returns route (pub u) (mac u) (regs u) (before u))
    {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}

include input in
/-- Keep the RAM, opcode library and register files of the very same
returning route when installing its delivered physical words. The row
decoder is evaluated on its actual destination memory. -/
theorem SharedRoutePrepared.ownedDelivery
    (emitted : ∀ u, g.Emitted (src u) (readings (before u))) (fitted : ∀ u, g.Fits w (src u))
    (records : tab.records=g.records) (count : tab.count=g.dataCount+g.groups.choose 2)
    (room : g.banks+g.stride*g.groups^2≤2^w) :
    ∃ (H : Fin (R+1) → TeamHistory w) (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H
        (fun u => G.pinLayout u (ib u) (hb u) (sb u))),
      f.table=tab ∧ f.row=row ∧ f.before=(fun u => readings (before u)) ∧ SharedWriters f g src ∧
      (∀ u, (H u).pub=pub u ∧ (H u).macros=mac u ∧ (H u).history.val.2=(z u).val.2) ∧
      (∀ u, Pins.SubstitutionAt (G.pinLayout u (ib u) (hb u) (sb u)) (guess u) (H u).initial) ∧
      ∀ {a : ℕ} (group : Fin a → Fin (R+1)), f.receivedRows g group =
        readRouteRows row g group (fun u => (z u).val.2.2) := by
  obtain ⟨H,f,ft,fr,fb,real⟩ := exists_delivery_of_routes tab row pub mac regs before _ z
    input.allocated input.ordered input.rowFit input.teams input.widths input.base input.fields input.records
    dst ib hb sb input.frame input.fit input.capacity input.physical input.inputBefore input.written
  have writer : SharedWriters f g src :=
    ⟨fun u => fb ▸ emitted u,fitted,ft ▸ records,ft ▸ count,room⟩
  have pinned (u : Fin (R+1)) :
      Pins.SubstitutionAt (G.pinLayout u (ib u) (hb u) (sb u)) (guess u) (H u).initial := by
    intro j hj
    change j < (G.pinLayout u (ib u) (hb u) (sb u)).count at hj
    have bound := input.subBefore u
    have same := (real u).2.2.1.before_records input.ordered (by omega : ib u+j < tab.records)
    exact (Fin.ext same).trans (input.substituted u j hj)
  refine ⟨H,f,ft,fr,fb,writer,fun u => ⟨(real u).2.2.2.2.1,(real u).2.2.2.2.2.1,(real u).1⟩,pinned,?_⟩
  intro a group
  funext i
  simp only [ReturnedDelivery.receivedRows,readRouteRows,sharedIndex,fr,
    show (H (group i.val.1)).history.val.2.2=(z (group i.val.1)).val.2.2 from congrArg Prod.snd (real _).1]

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCommonHeaderExtent
section
/-! # Common header positions across different scheduled relay widths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Diagonal.Layout Routing JointHeader

variable {R r link : ℕ} (L M : WireLayout (R+1) r link) (size : M.header=L.header)

include size

/-- The header is the literal prefix of each exterior block. Two schedules
may assign different lengths to both relay legs and still read the same
header from every physical exterior. -/
theorem observed_eq_of_header_length (ext : Exterior R r link → Bool) (b : Block (R+1)) :
    observed M ext b = observed L ext b := by
  apply List.ext_getElem (by simpa only [observed_length] using size)
  intro i hi hj
  let x : Fin M.header := ⟨i,hi.trans_eq (observed_length ..)⟩
  let y : Fin L.header := ⟨i,hj.trans_eq (observed_length ..)⟩
  have hp : M.position b (.inl x) = L.position b (.inl y) := Fin.ext rfl
  have same := congrArg (fun a : Fin (r*link) => ext (b,finProdFinEquiv.symm a)) hp
  exact (congrFun (observed_bits M ext b) x).trans (same.trans (congrFun (observed_bits L ext b) y).symm)

/-- Change the scheduled widths at a fixed physical header without touching
any of the raw wires, including wire bits outside the header. -/
def HeaderExterior.changeLayout (header : List Bool) : HeaderExterior L header ≃ HeaderExterior M header where
  toFun x := ⟨x.val,fun b => (observed_eq_of_header_length L M size x.val b).trans (x.property b)⟩
  invFun x := ⟨x.val,fun b => (observed_eq_of_header_length L M size x.val b).symm.trans (x.property b)⟩
  left_inv _ := rfl
  right_inv _ := rfl

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockFiniteIncidence
section
/-! # Endpoint widths in the finite field processor's actual routing scan

The native scan consumes even a co-located row. A data row can be charged to
its sender's literal allocation or its receiving group. Each shared row can be
charged to the owning group of an incident symbol.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.RouteRecords Transmission TeamContraction Finset Packing.Directory


/-- Number of data or shared bits processed by a team in one scheduled row. -/
def endpointWidth (r : TableRow) (team : ℕ) := if r.first=team ∨ r.second=team then r.width else 0

set_option maxHeartbeats 900000 in
theorem endpointWidths_le {n q R : ℕ} (data : List Row) (owner : ℕ → Fin (R+1)) (blocks K h : ℕ)
    (D : LengthDeclaration n q) (group : Fin q → Fin (R+1)) (recv : Fin data.length → Fin q)
    (matchOwner : ∀ i : Fin data.length, owner data[i.val].cell=group (recv i)) (u : Fin (R+1)) :
    (∑ i ∈ range (data.length+q.choose 2), endpointWidth (combinedRow data owner blocks K h D group i) u.val) ≤
      (data.map (fun r => if r.team=u.val then r.width else 0)).sum +
      ∑ x : Fin q, if group x=u then SharedRows.incident blocks K h D x+
        (∑ j : Fin data.length, if recv j=x then data[j.val].width else 0) else 0 := by
  let sent (j : Fin data.length) := if data[j.val].team=u.val then data[j.val].width else 0
  let received (j : Fin data.length) (x : Fin q) := if group x=u ∧ recv j=x then data[j.val].width else 0
  let shared (p : Symbols q) (x : Fin q) := if group x=u ∧ (x=p.val.1 ∨ x=p.val.2) then SharedRows.reserved blocks K h D p else 0
  have d (j : Fin data.length) : endpointWidth (dataRow owner data[j.val]) u.val ≤ sent j + ∑ x, received j x := by
    by_cases outgoing : data[j.val].team=u.val
    · simp [endpointWidth,dataRow,sent,outgoing]
    · by_cases incoming : group (recv j)=u
      · have here := single_le_sum (f:=received j) (fun _ _ => Nat.zero_le _) (mem_univ (recv j))
        simpa only [endpointWidth,dataRow,matchOwner,incoming,or_true,ite_true,sent,ite_eq_right outgoing,
          Nat.zero_add,received,true_and] using here
      · simp [endpointWidth,dataRow,matchOwner,Fin.val_inj,outgoing,incoming]
  have sh (p : Symbols q) : endpointWidth (sharedRow blocks K h D group p) u.val ≤ ∑ x, shared p x := by
    by_cases first : group p.val.1=u
    · have here := single_le_sum (f:=shared p) (fun _ _ => Nat.zero_le _) (mem_univ p.val.1)
      simpa [endpointWidth,sharedRow,first,shared] using here
    · by_cases second : group p.val.2=u
      · have here := single_le_sum (f:=shared p) (fun _ _ => Nat.zero_le _) (mem_univ p.val.2)
        simpa [endpointWidth,sharedRow,second,shared] using here
      · simp [endpointWidth,sharedRow,Fin.val_inj,first,second]
  let f (e : Fin data.length ⊕ Symbols q) := endpointWidth (e.elim (fun j => dataRow owner data[j.val]) (sharedRow blocks K h D group)) u.val
  have sends : (∑ j, sent j)=(data.map (fun r => if r.team=u.val then r.width else 0)).sum := by
    conv_rhs => rw [←List.ofFn_get data,List.map_ofFn,List.sum_ofFn]
    rfl
  rw [←Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ e, f e := ((ordinal data.length q).sum_comp _).symm.trans (sum_congr rfl (fun e _ =>
      congrArg (fun r => endpointWidth r u.val) (atOrdinal ..)))
    _ = _ := Fintype.sum_sum_type f
    _ ≤ (∑ j, (sent j+∑ x, received j x))+(∑ p, ∑ x, shared p x) :=
      Nat.add_le_add (sum_le_sum (fun j _ => d j)) (sum_le_sum (fun p _ => sh p))
    _ = _ := by
      rw [sum_add_distrib,sends,sum_comm (f:=received),sum_comm (f:=shared),Nat.add_assoc,←sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro x _
      by_cases own : group x=u <;> simp [shared,received,own,SharedRows.incident,Nat.add_comm]

/-- The genuine public routing table fits this team's outgoing literal quota
plus the shared and incoming volume allowed by the physical group budget. -/
theorem scheduled_endpointWidths {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}
    (schedule : GroupWeights.ScheduleResult l teams orig assigned)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv width)
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (order : Fin (dir.directory pp lp).length ≃ A)
    (sizes : ∀ j : Fin (dir.directory pp lp).length, (dir.directory pp lp)[j.val].width=width (order j))
    (owner : ℕ → Fin (teams.r+1)) (group : Fin l.groups → Fin (teams.r+1))
    (cells : ∀ j : Fin (dir.directory pp lp).length, owner (dir.directory pp lp)[j.val].cell=group (label (recv (order j)) D.1))
    (owners : ∀ x : Fin l.groups, assigned (teams.owners+x.val)=(group x).val)
    (procs : 0<dir.processors) (fields : 0<dir.fields) (block : 0<dir.block) (X : ℕ) (u : Fin (teams.r+1))
    (cap : TeamNative.unscale (assigned (teams.totals+u.val)) ≤ (X:ℚ)/256) :
    let data := dir.directory pp lp
    (∑ i ∈ range (data.length+l.groups.choose 2), endpointWidth (combinedRow data owner blocks K h D group i) u.val) ≤
      (dir.fields+1)*(dir.processors*dir.literal)+X/256 := by
  intro data
  apply (endpointWidths_le data owner blocks K h D group (fun j => label (recv (order j)) D.1) cells u).trans
  apply Nat.add_le_add (dir.populated_outgoing pp lp u.val procs fields block)
  simp_rw [incoming_compact data order label recv width sizes D.1]
  exact charge_le_teamLimit schedule image group owners u X cap

/-- Read back both endpoint numbers and the width of each row from the
concrete scheduler postimage passed to the finite transmission loop. -/
theorem returned_endpointWidths {R r lit k link inner n w : ℕ} {Edge : Type}
    {G : Wiring R r lit k link inner n Edge} {pin : Fin k → Bool} {ext : Exterior R r link → Bool}
    {L : Routing.WireLayout (R+1) r link} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {owner : ℕ → Fin (R+1)} {origin stride : ℕ} {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins) (u : Fin (R+1)) :
    (∑ i ∈ range f.table.count, ((H u).rows i).incident (H u).team)=
      ∑ i ∈ range f.table.count, endpointWidth (f.row i) u.val := by
  apply sum_congr rfl
  intro i hi
  obtain ⟨_,ha,hb,width,_⟩ := tableRange_fields (f.image u) f.allocated (f.records u) (mem_range.mp hi)
  rw [←f.ranges u] at ha hb width
  simp only [Range.incident,endpointWidth,←Fin.val_inj,(f.bank u).team,ha,hb,width,eq_comm]

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedNativeDemandPlacement
section


/-! # Reference bank of a sewn history's delivered words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Directory Directory.PrivateBank
open scoped Classical

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
    (width : ∀ j, bits (live j) = dir.block)

local notation3 (prettyPrint := false) "pp" => privatePair N cell edges ports dir old live gap
local notation3 (prettyPrint := false) "lp" => livePair N cell edges ports dir old live gap
local notation3 (prettyPrint := false) "owner" => Sum.elim
  (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin C → Fin C)) (cell ∘ old)
local notation3 (prettyPrint := false) "index" => numbered (reserveID (C:=C) (suppliedID N cell edges ports))
local notation3 (prettyPrint := false) "size" => Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap))
  (fun _ : Fin dir.entries => dir.description)

/-- Place the original description and live inputs of the fixed network in
their typed native slots before any profile or writer execution. -/
noncomputable def referenceBank : Directory.BankPlacement dir pp lp _ owner index size where
  key := { toFun := Sum.elim Sum.inr (fun j => Sum.inl (Sum.inl (suppliedPort N cell (live j))))
           inj' := by
             rintro (a|j) (b|k) h
             · exact congrArg Sum.inl (Sum.inr.inj h)
             · cases h
             · cases h
             · exact congrArg Sum.inr (live.injective ((suppliedPort N cell).injective (Sum.inl.inj (Sum.inl.inj h)))) }
  width_eq := by rintro (j|j); exacts [rfl,width j]
  entry := keyPair N cell edges ports dir old live gap

/-- The reference-bank keys are exactly the original metadata ordinal and
the actual supplied-port ordinal used by the native writer. -/
theorem referenceBank_key (j : dir.DestinationKey) :
    (referenceBank N cell edges ports dir old live gap width).key j =
      j.elim Sum.inr (fun z => Sum.inl (Sum.inl (suppliedPort N cell (live z)))) := rfl

/-- Every returned native private placement on this history has the same
physical word key as the reference bank, including at every live input. -/
theorem networkPlacement_key_reference {s d k b w : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ)
    (ids : N.Site ↪ Fin s) (F : Fields s ne np C d k b σ) (x : σ → Bool)
    (net : Represents N cell aux ids edges ports F x) (code : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (head origin : ℕ) (before after : ℕ → ℕ)
    (pub : Image F (ids ∘ old) (ports ∘ live ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout head origin ne C dir.entries dir.description gap).Image before dir.entries after)
    (room : (privateLayout head origin ne C dir.entries dir.description gap).Fits w before) (j : dir.DestinationKey) :
    (pub.networkPlacement N cell aux ids edges ports F net code fit dir old live width head origin gap
      before after run room).key j = (referenceBank N cell edges ports dir old live gap width).key j := by
  cases j <;> rfl

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0039
section


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedScheduledWords
section
/-! # Scanner metadata in the returned native group schedule

The decoder writes the claimed row array and its chosen coordinate. The
minimum check is read-only. The group schedule writes only the three arrays
beginning at the end of the powers table. Consequently every earlier
scanner operand retains its decoded or pinned value, and the owner array
contains exactly the schedule's greedy owners.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open LocalRow CubeHeaderInstall TeamContraction.ProcessorSlots

/-- Addresses below the weight array precede each of the three arrays written
by the native group schedule. -/
theorem Layout.schedule_before (a : Layout) {wl : GroupWeights.Layout} {tl : TeamNative.Layout}
    {before after : ℕ → ℕ} (run : GroupWeights.ScheduleResult wl tl before after)
    (weights : wl.weights = a.groupWeights) (totals : tl.totals = a.teamTotals)
    (owners : tl.owners = a.ownerBase) {x : ℕ} (hx : x < a.groupWeights) : after x = before x := by
  have ht : a.groupWeights ≤ a.teamTotals := Nat.le_add_right ..
  have ho : a.teamTotals ≤ a.ownerBase := Nat.le_add_right ..
  apply run.other
  · intro k _; rw [weights]; omega
  · intro k; rw [totals]; omega
  · intro k _; rw [owners]; omega

private theorem primary_image (a : Layout) (saved : ℕ) (orig : ℕ → ℕ) {x : ℕ}
    (hx : x < a.header.header) : powerHeaderImage a saved orig x = orig x := by
  have ex := arenaExtents a
  have hp : a.header.header ≤ a.header.packetBase := by unfold Inputs.packetBase; omega
  have bank : a.header.packetBase ≤ a.packetEnd := ex.1
  have power : a.packetEnd+8+a.h ≤ a.powerBase := ex.2.1
  unfold powerHeaderImage
  rw [headerImage_outside _ _ _ _ _ _ (.inl hx)]
  simp [CubePowers.image,show ¬ a.powerBase ≤ x by omega]

/-- The exact native boot postcondition and the subsequent minimum and group
schedule returns supply every word needed by the team scanner. Rows and coordinate
are the actual raw broadcast readings, even before identifying a passing tuple. -/
theorem Layout.scannerWords_of_schedule {w : ℕ} (a : Layout) (pub : Arg → Word w)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    {bits : List Bool} {orig : Memory w}
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits orig)
    (decl : Broadcast a.n a.header.d a.header.cap)
    {bootRegs : Bank w} {bootMem : Memory w}
    (decoded : DecodedRows a (readings pub) f.dst decl (readings orig) (.ofWords bootRegs bootMem))
    {mac : TeamOpcode.Macros w 8} {es minRegs minMem}
    (minimum : Runs pub mac CubeLengths.minimum bootRegs bootMem es minRegs minMem)
    (wl : GroupWeights.Layout) (tl : TeamNative.Layout) {final : ℕ → ℕ}
    (scheduled : GroupWeights.ScheduleResult wl tl (readings minMem) final)
    (groups : wl.groups = a.header.d) (weights : wl.weights = a.groupWeights)
    (totals : tl.totals = a.teamTotals) (owners : tl.owners = a.ownerBase)
    (axes : a.header.a = a.n+1) (primary : (pub 0).val+112 ≤ a.header.header)
    (positive : 0 < a.header.d) (stopFit : a.stop < 2^w) (labelsFit : a.alphabet < 2^w) :
    a.ScannerWords (readings pub 0) f.team (readCode (a.n+1) decl.1)
      (fun g => (TeamNative.owner tl.r (wl.weight (readings minMem)) g.val).val) (readings pub) final
      (fun p j => readCode (a.header.cap+1) (decl.2 p j)) := by
  have same : minMem = bootMem := minimum.memory_eq_of_storeFree (by decide)
  subst minMem
  obtain ⟨image,loaded,actual,claimed,axis,rows,_⟩ := decoded
  change readings bootMem = powerHeaderImage a f.dst (readings orig) at image
  have keep (x : ℕ) (hx : x < a.groupWeights) : final x = readings bootMem x :=
    a.schedule_before scheduled weights totals owners hx
  have dec := a.declaration_before_schedule axes
  have denseEnd : a.header.header+13+a.header.entries+a.header.d*a.header.d*(a.n+1) ≤ a.groupWeights :=
    dec.trans (min_le_left ..)
  have primaryKeep (k : ℕ) (hk : k < 112) : final ((pub 0).val+k) = readings bootMem ((pub 0).val+k) :=
    keep _ (by omega)
  have fieldKeep (k : ℕ) (hk : k < 13) : final (a.header.header+k) = readings bootMem (a.header.header+k) :=
    keep _ (by omega)
  have prim (k : ℕ) (hk : k < 112) : final ((pub 0).val+k) = readings orig ((pub 0).val+k) := by
    rw [primaryKeep k hk,image]
    exact primary_image _ _ _ (by omega)
  obtain ⟨_,single,vertex,publicLe,cell,stop⟩ := a.separated
  have vpub : a.vertexBase ≤ a.publicBase := Nat.le_add_right ..
  have views : a.pairBase ≤ a.stop := (Nat.le_add_right ..).trans (cell ▸ stop)
  have own : a.ownerBase ≤ a.pairBase := (Nat.le_add_right ..).trans a.source_order.2.2
  have strideBound : a.pairStride ≤ a.stop := by
    have lo := Nat.le_mul_of_pos_right a.pairStride (pow_pos positive 2)
    exact lo.trans ((Nat.le_add_left ..).trans a.orderedViews_before_tables)
  have pinned (k v : ℕ) (hk : k < 112) (operand : a.operand k = some v) (fits : v < 2^w) :
      final ((pub 0).val+k) = v := (prim k hk).trans
    (pins.arenaOperand a old fresh profile gates outputs width off ell operand fits)
  have setup : (rowLayout a.header a.b a.h a.powerBase).Loaded a.n (readings pub) final :=
    ⟨(primaryKeep 59 (by decide)).trans loaded.d,(primaryKeep 60 (by decide)).trans loaded.axes,
      (primaryKeep 61 (by decide)).trans loaded.bc,(primaryKeep 62 (by decide)).trans loaded.power,
      (primaryKeep 63 (by decide)).trans loaded.header,(fieldKeep 7 (by decide)).trans loaded.blocks,
      (fieldKeep 8 (by decide)).trans loaded.bank,fun j hj => (keep (a.powerBase+j) (by
        change a.powerBase+j < a.powerBase+(a.n+1); omega)).trans (loaded.powers j hj)⟩
  have static : readings bootMem (a.header.header+6) = a.rowSelectorBits := by
    rw [image,powerHeaderImage,headerImage_field _ _ _ _ _ _ (by decide) (by decide)]
    rfl
  refine ⟨rfl,setup,(fieldKeep 0 (by decide)).trans actual,(fieldKeep 1 (by decide)).trans claimed,?_,
    (prim 0 (by decide)).trans pins.team,pinned 56 _ (by decide) rfl labelsFit,
    pinned 77 _ (by decide) rfl (own.trans_lt (views.trans_lt stopFit)),
    pinned 78 _ (by decide) rfl ((vpub.trans publicLe).trans_lt (views.trans_lt stopFit)),
    pinned 85 _ (by decide) rfl (views.trans_lt stopFit),pinned 86 _ (by decide) rfl (strideBound.trans_lt stopFit),
    pinned 88 _ (by decide) rfl ((single.trans (vpub.trans publicLe)).trans_lt (views.trans_lt stopFit)),
    (fieldKeep 5 (by decide)).trans axis,(fieldKeep 6 (by decide)).trans static,?_⟩
  · intro x y j
    let k := (CubeLengths.entryOrder a.header.d (a.n+1) ((x,y),j)).val
    have hk : k < a.header.d*a.header.d*(a.n+1) := (CubeLengths.entryOrder _ _ ((x,y),j)).isLt
    exact (keep (a.header.header+13+a.header.entries+k) (by omega)).trans (rows x y j)
  · intro g
    rw [← owners]
    exact scheduled.owners g.val (g.isLt.trans_le groups.ge)



theorem canonicalRead {n d blocks b h K s cap : ℕ}
    (select : Packet n d blocks → Selector n K h) (decl : Broadcast n d cap)
    (size : cap = declarationCap n d blocks b h s)
    (spelling : (size ▸ decl : Broadcast n d (declarationCap n d blocks b h s)) = broadcast b s select) :
    readCode (n+1) decl.1 = (chosen b s select).val ∧
    (fun p j => readCode (cap+1) (decl.2 p j)) = subtotals itemRow (crossCount b s select) (chosen b s select) := by
  subst cap
  change decl = broadcast b s select at spelling
  subst decl
  simp only [broadcast,read_write,and_self]

/-- On the canonical passing broadcast, the words available at the end of scheduling
give the physical chosen coordinate and the complete array of true subtotals. -/
theorem Layout.ScannerWords.of_canonicalBroadcast (a : Layout) {frame team : ℕ}
    {owner : Fin a.header.d → ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (select : Packet a.n a.header.d a.header.blocks → Selector a.n a.K a.h)
    (decl : Broadcast a.n a.header.d a.header.cap)
    (size : a.header.cap = declarationCap a.n a.header.d a.header.blocks a.b a.h a.s)
    (spelling : (size ▸ decl : Broadcast a.n a.header.d
      (declarationCap a.n a.header.d a.header.blocks a.b a.h a.s)) = broadcast a.b a.s select)
    (words : a.ScannerWords frame team (readCode (a.n+1) decl.1) owner pub mem
      (fun p j => readCode (a.header.cap+1) (decl.2 p j))) :
    a.ScannerWords frame team (Physical.chosen a.b a.s select).val owner pub mem
      (subtotals itemRow (crossCount a.b a.s select) (Physical.chosen a.b a.s select)) := by
  obtain ⟨axis,rows⟩ := canonicalRead select decl size spelling
  rwa [axis,rows] at words

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedCheckedWords
section
/-! # Capacity and scanner metadata on the actual checked schedule

The physical histogram, greedy owner writes and native capacity comparisons
all run on the memory returned by the minimum check. Their returning traces
supply both the scheduled arrays and the scanner's public operands.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM

/-- From an actual checked frame, the native schedule returns precisely when
the loads it computes meet the per-team and aggregate limits. -/
theorem checked_test_of_frame {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (wl : Layout) (tl : TeamNative.Layout) (X : ℕ)
    (base : readings pub 0 = wl.frame) (frame : CheckedFrame wl tl (readings m) w X)
    (sumFits : ∑ k ∈ Finset.range wl.groups, wl.weight (readings m) k < 2^w) :
    let budget : TeamBudget.Layout := ⟨tl.r+1,X,tl.totals⟩
    TestRun pub mac checkedSchedule r m
      (ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(tl.r+1)*(TeamBudget.row.slots+1)+1))
      ((∀ j, TeamNative.loads tl.r (wl.weight (readings m)) wl.groups j ≤ budget.teamLimit) ∧
        (∑ k ∈ Finset.range wl.groups, wl.weight (readings m) k) ≤ budget.totalLimit)
      (fun z => ScheduleResult wl tl (readings m) z.mem) := by
  intro budget
  have scheduled := run_schedule pub mac wl tl r m base frame.fields frame.setup frame.fits frame.allocated
    frame.frameFit frame.frame frame.groups frame.weights frame.keepAssign sumFits
  exact checked_test pub mac wl tl r m X scheduled budget rfl
    (base ▸ frame.budgetFields) (base ▸ frame.budgetFits) (base ▸ frame.keepBudget)

end Cube.GroupWeights

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical LocalRow CubeHeaderInstall TeamContraction.ProcessorSlots

/-- Every returning checked schedule produces its real greedy owner array and all
scanner words for this team. Conversely, meeting the two native capacity limits
gives an execution with these same outputs at the indicated clock bound. -/
theorem Layout.checkedScanner_test {w : ℕ} (a : Layout) (pub : Arg → Word w)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    {bits : List Bool} {orig : Memory w}
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits orig)
    (decl : Broadcast a.n a.header.d a.header.cap)
    {bootRegs : Bank w} {bootMem : Memory w}
    (decoded : DecodedRows a (readings pub) f.dst decl (readings orig) (.ofWords bootRegs bootMem))
    {mac : TeamOpcode.Macros w 8} {es minRegs minMem}
    (minimum : Runs pub mac CubeLengths.minimum bootRegs bootMem es minRegs minMem)
    (wl : GroupWeights.Layout) (tl : TeamNative.Layout) (X : ℕ)
    (base : readings pub 0 = wl.frame) (frame : GroupWeights.CheckedFrame wl tl (readings minMem) w X)
    (sumFits : ∑ k ∈ Finset.range wl.groups, wl.weight (readings minMem) k < 2^w)
    (groups : wl.groups = a.header.d) (weights : wl.weights = a.groupWeights)
    (totals : tl.totals = a.teamTotals) (owners : tl.owners = a.ownerBase)
    (axes : a.header.a = a.n+1) (primary : (pub 0).val+112 ≤ a.header.header)
    (positive : 0 < a.header.d) (stopFit : a.stop < 2^w) (labelsFit : a.alphabet < 2^w) :
    let budget : TeamBudget.Layout := ⟨tl.r+1,X,tl.totals⟩
    TestRun pub mac GroupWeights.checkedSchedule minRegs minMem
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(tl.r+1)*(TeamBudget.row.slots+1)+1))
      ((∀ j, TeamNative.loads tl.r (wl.weight (readings minMem)) wl.groups j ≤ budget.teamLimit) ∧
        (∑ k ∈ Finset.range wl.groups, wl.weight (readings minMem) k) ≤ budget.totalLimit)
      (fun z => GroupWeights.ScheduleResult wl tl (readings minMem) z.mem ∧
        a.ScannerWords (readings pub 0) f.team (readCode (a.n+1) decl.1)
          (fun g => (TeamNative.owner tl.r (wl.weight (readings minMem)) g.val).val)
          (readings pub) z.mem (fun p j => readCode (a.header.cap+1) (decl.2 p j))) := by
  intro budget
  apply (GroupWeights.checked_test_of_frame pub mac minRegs minMem wl tl X base frame sumFits).mono le_rfl Iff.rfl
  exact fun z hz => ⟨hz,a.scannerWords_of_schedule pub f old fresh profile gates outputs width off ell
    pins decl decoded minimum wl tl hz groups weights totals owners axes primary positive stopFit labelsFit⟩

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedPublicPrefix
section
/-! # Public preparation through the actual checked greedy group schedule

The seven consecutive native stages compute the physical label table, its
intervals, powers, declaration, minimum, and team owners. A passing path
produces the actual scalar and declaration words consumed by the subsequent
writers and by the owned-row machine.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader

private theorem sequenceWithRun {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {a b : Code} {r : Bank w} {m : Memory w} {ca cb : ℕ} {oa ob : Prop} {P Q : NatState → Prop}
    (first : TestRun pub mac a r m ca oa P)
    (next : ∀ es u mu, Runs pub mac a r m es u mu → P (.ofWords u mu) → TestRun pub mac b u mu cb ob Q) :
    TestRun pub mac (.seq a b) r m (ca+cb) (oa ∧ ob) Q := by
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨es,u,mu,ra,wa,pa⟩ := first.complete p
    obtain ⟨fs,v,mv,rb,wb,pb⟩ := (next es u mu ra pa).complete q
    exact ⟨_,v,mv,ra.seq rb,(by rw [traceCost,VPVNP.RAMBuckets.cost_append]; exact Nat.add_le_add wa wb),pb⟩
  · intro es u mu run
    obtain ⟨v,mv,fs,gs,_,ra,rb⟩ := Runs.seq_iff.mp run
    have ha := first.sound ra
    have hb := (next fs v mv ra ha.2).sound rb
    exact ⟨⟨ha.1,hb.1⟩,hb.2⟩

private theorem joinBlocks {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (a b : List Code) (ha : a ≠ []) (hb : b ≠ []) {r : Bank w} {m : Memory w}
    {ticks : ℕ} {ok : Prop} {P : NatState → Prop}
    (ret : TestRun pub mac (.seq (.block a) (.block b)) r m ticks ok P) :
    TestRun pub mac (.block (a++b)) r m ticks ok P := by
  constructor
  · intro passed
    obtain ⟨es,t,mt,run,cost,p⟩ := ret.complete passed
    exact ⟨es,t,mt,(Runs.block_append_iff ha hb).mpr run,cost,p⟩
  · intro es t mt run
    exact ret.sound ((Runs.block_append_iff ha hb).mp run)

/-- Actual seven-stage prefix of the evaluator's public group scheduler. -/
def groupPrefix (n width : ℕ) : Code := .block [LabelIndex.directoryProgram,NativeIntervals.prepare,
  CubePowers.install,install n width,HeaderDecode.program,CubeLengths.minimum,GroupWeights.checkedSchedule]

/-- The two numerical acceptance conditions of the native checked group assignment. -/
def capacities (wl : GroupWeights.Layout) (tl : TeamNative.Layout) (X : ℕ) (input : ℕ → ℕ) : Prop :=
  let budget : TeamBudget.Layout := ⟨tl.r+1,X,tl.totals⟩
  (∀ j, TeamNative.loads tl.r (wl.weight input) wl.groups j ≤ budget.teamLimit) ∧
    (∑ j ∈ Finset.range wl.groups, wl.weight input j) ≤ budget.totalLimit

/-- Reached RAM after the real label and interval phase determines the entire
scheduler input. All further successful returns have the true checked owner
and declaration arrays. The three success predicates use the actual parsed
fields, least-minimizer convention and load budget. -/
theorem groupPrefix_pinned {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ)
    (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap) :
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s
    let labelTicks := labelPrefixCost (pub 0).val (readings m)
    BootPins pub f ext raw m → a.header = physical → (pub 0).val+112 ≤ a.header.header →
      f.dst+raw.length ≤ a.header.header → 0 < a.header.d → 0 < a.header.blocks →
      0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits (pub 0).val w (readings m) →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) r m tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ BootPins pub f ext raw selected ∧
        ∀ (wl : GroupWeights.Layout) (tl : TeamNative.Layout) (X : ℕ),
        let input := powerHeaderImage a f.dst (readings selected)
        let groupNo := fun g : Fin a.header.d => (TeamNative.owner tl.r (wl.weight input) g.val).val
        let rows := fun p j => readCode (a.header.cap+1) (decl.2 p j)
        readings pub 0 = wl.frame → GroupWeights.CheckedFrame wl tl input w X →
          (∑ k ∈ Finset.range wl.groups, wl.weight input k) < 2^w → wl.groups = a.header.d →
          wl.weights = a.groupWeights → tl.totals = a.teamTotals → tl.owners = a.ownerBase →
          TestRun pub mac (groupPrefix a.n (selectorWidth a.n a.K a.h)) r m
            ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
              (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
                (TeamBudget.setup.slots+(tl.r+1)*(TeamBudget.row.slots+1)+1))))
            (declarationInRange decl ∧ declaredMinimum decl ∧ capacities wl tl X input)
            (fun z => GroupWeights.ScheduleResult wl tl input z.mem ∧
              a.ScannerWords (readings pub 0) f.team (readCode (a.n+1) decl.1) groupNo (readings pub) z.mem rows ∧
              ∀ x < a.header.header, z.mem x = readings m x) := by
  intro raw physical ext labelTicks pins phys primary copied alphabet blocks stride high fitted
  obtain ⟨es,t,mt,label,cost,belowLabel,atLabel,first⟩ := labelBoot_pinned pub f a old fresh gates outputs width off ell
    mac r m G claims pad decl pins phys primary copied alphabet blocks stride high fitted
  refine ⟨es,t,mt,label,cost,atLabel,?_⟩
  intro wl tl X input groupNo rows base frame sumFit groups weights totals owners
  let firstFive := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
    install a.n (selectorWidth a.n a.K a.h),HeaderDecode.program]
  let finalTwo := [CubeLengths.minimum,GroupWeights.checkedSchedule]
  have axes : a.header.a = a.n+1 := by rw [phys]; rfl
  have labelsFit : a.alphabet < 2^w := by
    have ch := LocalRow.arenaExtents a
    have above : a.alphabet ≤ a.packetEnd := by
      have low : a.header.d ≤ a.header.d*a.header.d := Nat.le_mul_of_pos_right _ alphabet
      have cells := Nat.pow_le_pow_left low (a.n+1)
      have raw : (a.header.d*a.header.d)^(a.n+1) ≤ (a.header.d*a.header.d)^(a.n+1)*2*a.header.blocks*
          bankWidth a.n a.b a.h a.K a.s := by
        calc _ ≤ _*2 := by omega
             _ ≤ _*a.header.blocks := Nat.le_mul_of_pos_right _ blocks
             _ ≤ _*bankWidth a.n a.b a.h a.K a.s := Nat.le_mul_of_pos_right _ stride
      exact cells.trans (raw.trans (Nat.le_add_left _ _))
    have en : a.packetEnd+8+a.h ≤ a.powerBase := ch.2.1
    omega
  change TestRun pub mac (.block (firstFive++finalTwo)) r m _ _ _
  apply joinBlocks firstFive finalTwo (by simp [firstFive]) (by simp [finalTwo])
  apply first.seq
  intro bootRegs bootMem decoded
  have guard := DecodedRows.minimum_run pub mac a f.dst decl (readings mt) bootRegs bootMem decoded axes primary high
  apply sequenceWithRun guard
  intro fs minRegs minMem minimum kept
  have image : readings minMem = input := kept.1.trans decoded.1
  have actual := a.checkedScanner_test pub f old fresh G.length gates outputs width off ell atLabel decl
    decoded minimum wl tl X base (image ▸ frame) (image ▸ sumFit) groups weights totals owners axes
    primary alphabet high labelsFit
  have classified := actual
  rw [image] at classified
  apply classified.mono le_rfl Iff.rfl
  rintro z ⟨schedule,words⟩
  refine ⟨schedule,words,?_⟩
  intro x hx
  have hb := header_le_publicBase a
  have hp := a.source_order.1
  have wg : a.powerBase ≤ a.groupWeights := Nat.le_add_right _ _
  have tt : a.groupWeights ≤ a.teamTotals := Nat.le_add_right _ _
  have ow : a.teamTotals ≤ a.ownerBase := Nat.le_add_right _ _
  have final := schedule.other x (fun j _ => by rw [weights]; omega)
    (fun j => by rw [totals]; omega) (fun j _ => by rw [owners]; omega)
  rw [final]
  change headerImage a.header a.n _ _ (CubePowers.image a.header.d a.powerBase (a.n+1) (readings mt)) x = _
  rw [headerImage_outside _ _ _ _ _ _ (.inl hx)]
  have skip : ¬ a.powerBase ≤ x := by omega
  simp only [CubePowers.image,skip,false_and,ite_false]
  exact belowLabel x (hx.trans_le hb)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedPhysicalCapacity
section
/-! # Capacity of the greedy teams with the actual public label and delivery arrays

The public label optimizer bounds the incoming group load of each physical
seven-word row. Its total width is bounded by the original compact processor
and live-field inventory. At the rounded paper dimensions, the native group
histogram fits a word and satisfies both actual checked limits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Crossing Physical MeanChoice LabelIndex TeamScales Filter RoutingISA VPVNP.BurstRAM

universe u v t

/-- Uniform eventual bounds for the true label-coded histogram on the actual
published directory. The second assertion uses the real unchecked schedule to
identify the arithmetic greedy loads and then proves both checks on them. -/
theorem PacketFormat.eventually_directory_capacity {F : Type u} [Field F] {n : ℕ} {η α ξ : ℝ}
    (p : PacketFormat F n η) (hη : 0 < η) (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (hα : 0 < α) (hξ : ξ < α/3) (hgap : 8*α*(n+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ {netDim : ℕ} {P : Type v} {bits : P → ℕ} {Cell : Type}
      [Fintype Cell] [DecidableEq Cell] {A : Type t} [Fintype A] (r w : ℕ) (l : GroupWeights.Layout) (teams : TeamNative.Layout)
      (blocks : ℕ) (dir : LabelIndex.Layout) (producer : Packing.Directory.Layout)
      (pp lp : ℕ → ℕ × ℕ) (head : ℕ) (initial : Memory w)
      (N : Network netDim P bits) (cell : N.Site → Cell) (recv : A → Cell) (size : A → ℕ)
      (cellNum : Cell ≃ Fin dir.cells) (edgeOrd : N.CrossingEdge cell ↪ Fin dir.cableCount)
      (dataOrd : A ↪ Fin dir.deliveryCount) (M : ℕ)
      (D : LengthDeclaration n l.groups) (select : Packet n l.groups blocks → Selector n p.K p.h)
      (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (regs : Bank w) (mem : Memory w),
      let old := readings (Packing.Directory.ISA.publish initial head dir.deliveries (producer.directory pp lp))
      let X := exterior ξ r k
      ∀ (ep : Endpoints dir old) (cells : l.cells = dir.cells) (hd : 0 < l.groups),
        RowPlacement (networkRows N cell recv size) (fromTables dir old ep) cellNum (edgeOrd.sumMap dataOrd) →
        PackedLabelBudget N cell recv size ((X*(teams.r+1) : ℕ) : ℝ) M (l.groups^(n+1)) →
        producer.teams = teams.r+1 → producer.processors = r → producer.literal = literal α k →
        0 < producer.fields → 0 < producer.block → producer.fields ≤ 2 →
        producer.entries*producer.description ≤ producer.teams*producer.processors*(producer.literal/2) →
        dir.deliveryCount = (producer.directory pp lp).length → head+9 < dir.deliveries →
        (∀ j : Fin (producer.directory pp lp).length, ∀ t ∈ (producer.directory pp lp)[j.val].words, t < 2^w) →
        1 ≤ r → (teams.r+1 : ℝ) ≤ (k : ℝ)^(2*α) → l.groups = alphabet α k →
        blocks = blocksFor (X*(teams.r+1) : ℕ) (p.h*p.b) (l.groups^(n+1)) →
        passesLengths p.b p.s select D →
        PhysicalImage l (readings mem) blocks p.b p.K p.h D (directoryLabel cells hd ep n)
          (directoryRecv cells ep) (fun j => (deliveryAt dir old j.val).2) →
        readings pub 0 = l.frame →
        (⟨teams.r+1,X,teams.totals⟩ : TeamBudget.Layout).Fits l.frame w →
        ((∑ j ∈ Finset.range l.groups, l.weight (readings mem) j) < 2^w → CheckedFrame l teams (readings mem) w X) →
        (∑ j ∈ Finset.range l.groups, l.weight (readings mem) j) < 2^w ∧
          LocalRow.capacities l teams X (readings mem) := by
  have gap : 8*α*((n+1 : ℕ) : ℝ) < 1-ξ := by simpa only [Nat.cast_add,Nat.cast_one] using hgap
  filter_upwards [p.eventually_budget_passes hη fixed hα hξ hgap,
    eventually_group_charge_room hα hξ (n+1) (p.h*p.b) p.expansion p.blockPositive gap] with k caps room
  intro netDim P bits Cell _ _ A _ r w l teams blocks dir producer pp lp head initial N cell recv size cellNum edgeOrd dataOrd M D select pub mac regs mem
    old X ep cells hd place labelBudget nteams proc lit fields block f2 tails count after fitted hr hR groups blockCount
    pass image base budgetFit mkFrame
  let widths := fun j : Fin dir.deliveryCount => (deliveryAt dir old j.val).2
  let label := directoryLabel cells hd ep n
  let dst := directoryRecv cells ep
  have balanced (u : Label (n+1) l.groups) :
      Balancing.load (Balancing.datum (fun j : Balancing.Bits widths => dst j.1) u) label ≤
      4*((X*(teams.r+1) : ℕ) : ℝ)/((l.groups^(n+1) : ℕ) : ℝ) :=
    directory_data_balanced N cell recv size cellNum place cells n hd labelBudget u
  have pos : 0 < producer.processors := proc ▸ hr
  have width := Packing.CableTriples.published_deliveryWidth_le dir initial producer pp lp head pos fields block f2 tails
    count after fitted
  have volume : (∑ j, widths j) ≤ 3*(teams.r+1)*r*literal α k := by
    simpa only [widths,old,nteams,proc,lit] using width
  obtain ⟨small,_,pad,charges⟩ := room r (teams.r+1) hr (by omega) (by exact_mod_cast hR)
  rw [← groups] at small pad
  rw [← blockCount] at pad
  have total := sum_jointCost_le_volume (label := label) (recv := dst) p.s select pass
    (X*(teams.r+1)) hd η hη.le fixed p.width p.selector
    (by simpa only [Nat.cast_add,Nat.cast_one] using small) pad (charges _ volume)
  have sumFits := histogram_sum_fits image total budgetFit
  have frame := mkFrame sumFits
  obtain ⟨_,_,_,_,_,result⟩ := run_schedule pub mac l teams regs mem base frame.fields frame.setup frame.fits frame.allocated
    frame.frameFit frame.frame frame.groups frame.weights frame.keepAssign sumFits
  exact ⟨sumFits,(result.passes_iff X).mp (caps r l teams blocks (readings mem) _ (Fin dir.deliveryCount)
    D select label dst widths hr hR groups blockCount result image pass balanced volume)⟩

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedGroupImage
section
/-! # Physical load image from the chosen native labels and the actual decoded row table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open GroupWeights CubeHeaderInstall TeamContraction.JointHeader

/-- The packed label table and incoming demand array precede the powers.
The power and header writes consequently retain both chooser outputs. -/
theorem arena_label_arrays (a : CubeArena.Layout) : a.header.packetBase ≤ a.publicBase ∧
    a.publicBase+a.cells ≤ a.powerBase ∧ a.publicBase ≤ a.demands ∧
    a.demands+a.cells ≤ a.widthBase ∧ a.widthBase ≤ a.powerBase := by
  have s := a.separated
  have e : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right _ _
  simp only [CubeArena.Layout.powerBase,CubeArena.Layout.ordinalBase,CubeArena.Layout.widthBase,
    CubeArena.Layout.dataMean,CubeArena.Layout.cableMean,CubeArena.Layout.demands,CubeArena.Layout.nodes,
    CubeArena.Layout.heads,CubeArena.Layout.publicBase,CubeArena.Layout.vertexBase,CubeArena.Layout.singleBank] at *
  omega

/-- The addressed winning cell codes and incoming widths in the seven-stage
prefix input equal the actual native chooser's mathematical outputs. -/
theorem directoryImage_pinned {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (f : BroadcastFrame) (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    {bits : List Bool} (r : Bank w) (m : Memory w) {es mid selected}
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits m)
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) r m es mid selected)
    (fitted : LabelPrefixFits (pub 0).val w (readings m)) (endRoom : a.stop < 2^w) (labelFit : a.alphabet < 2^w)
    (cells : readings m ((pub 0).val+11) = a.cells) :
    let dir := LabelIndex.layout (pub 0).val (readings m)
    let input := powerHeaderImage a f.dst (readings selected)
    a.cells = dir.cells ∧ a.demands = dir.data ∧
      DirectoryWords dir (readings m) fitted.endpoints (a.alphabet-1) a.publicBase input := by
  intro dir input
  have ar := arena_label_arrays a
  have pe := (arenaExtents a).2.2
  have lim : a.powerBase < 2^w := by omega
  have p48 := pins.arenaOperand a old fresh profile gates outputs width off ell (k := 48) rfl (by omega : a.publicBase < 2^w)
  have p51 := pins.arenaOperand a old fresh profile gates outputs width off ell (k := 51) rfl (by omega : a.demands < 2^w)
  have p56 := pins.arenaOperand a old fresh profile gates outputs width off ell (k := 56) rfl labelFit
  have p57 := pins.arenaOperand a old fresh profile gates outputs width off ell (k := 57) rfl (by omega : a.widthBase < 2^w)
  have ed : dir.data = a.demands := p51
  have ec : dir.cells = a.cells := cells
  have ez : dir.labels = a.alphabet := p56
  change readings m ((pub 0).val+48) = a.publicBase at p48
  change readings m ((pub 0).val+57) = a.widthBase at p57
  have fromLabel := labelDirectoryWords_of_run pub mac r m run fitted (by change dir.data+dir.cells ≤ _; rw [ed,ec,p57]; exact ar.2.2.2.1)
  change DirectoryWords dir (readings m) fitted.endpoints (dir.labels-1) (readings m ((pub 0).val+48)) (readings selected) at fromLabel
  rw [ez,p48] at fromLabel
  have keep (x : ℕ) (after : a.publicBase ≤ x) (before : x < a.powerBase) : input x = readings selected x := by
    change headerImage a.header a.n _ _ (CubePowers.image a.header.d a.powerBase (a.n+1) (readings selected)) x = _
    rw [headerImage_outside _ _ _ _ _ _ (.inr (ar.1.trans after))]
    simp [CubePowers.image,show ¬ a.powerBase ≤ x by omega]
  refine ⟨ec.symm,ed.symm,fromLabel.congr (fun j => ?_) (fun j => ?_)⟩
  · have hj := j.isLt
    exact keep _ (by omega) (by omega)
  · have hj := j.isLt
    exact keep _ (by omega) (by omega)

/-- Real public label and interval execution and genuine native declaration
decoding furnish the complete histogram input image for the actual cells and
every seven-word delivery. -/
theorem groupImage_pinned {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (f : BroadcastFrame) (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    {bits : List Bool} (r : Bank w) (m : Memory w) {es mid selected}
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits m)
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) r m es mid selected)
    (fitted : LabelPrefixFits (pub 0).val w (readings m)) (endRoom : a.stop < 2^w) (labelFit : a.alphabet < 2^w)
    (cells : readings m ((pub 0).val+11) = a.cells) (positive : 0 < a.header.d) (i : Fin (a.n+1))
    (decl : Broadcast a.n a.header.d a.header.cap) (z : NatState)
    (decoded : DecodedRows a (readings pub) f.dst decl (readings selected) z) :
    let dir := LabelIndex.layout (pub 0).val (readings m)
    let wl := weightLayout a (pub 0).val i.val
    let D : LengthDeclaration a.n a.header.d := (i,fun p j => readCode (a.header.cap+1) (decl.2 p j))
    let label := directoryLabel (l := wl) (dir := dir) (before := readings m) cells.symm positive fitted.endpoints a.n
    let recv := directoryRecv (l := wl) (dir := dir) (before := readings m) cells.symm fitted.endpoints
    let widthAt := fun j : Fin dir.deliveryCount => (LabelIndex.deliveryAt dir (readings m) j.val).2
    PhysicalImage wl (powerHeaderImage a f.dst (readings selected)) a.header.blocks a.b a.K a.h D label recv widthAt := by
  intro dir wl D label recv widthAt
  obtain ⟨ec,ed,words⟩ := directoryImage_pinned pub mac f a old fresh profile gates outputs width off ell r m pins run fitted
    endRoom labelFit cells
  have stored : CubeLengths.StoredRows (powerHeaderImage a f.dst (readings selected)) wl.rows D.2 :=
    decoded.1 ▸ decoded.2.2.2.2.2.1
  apply DirectoryWords.toPhysicalImage (l := wl) (dir := dir) (before := readings m) (ep := fitted.endpoints) (n := a.n) (blocks := a.header.blocks) (b := a.b) (K := a.K) (h := a.h) D positive ec ed words rfl rfl stored
  · exact a.rowSelectorBits_eq
  · rfl
  · rfl
  · rfl

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteDataFields
section
/-! # Public fields for the cell-bank and pair writers at the checked group return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube LocalRow VPVNP.BurstRAM CubeHeaderInstall

/-- The checked scheduler supplies the selected coordinate and divisor, labels,
cell count, group count and owner array. The two output pointers and the three
control-directory words are the other reads of the following native writers. -/
theorem Layout.writer_fields (a : Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    {R w X : ℕ} {orig scheduled : ℕ → ℕ}
    (checked : GroupWeights.CheckedFrame (weightLayout a frame axis.val) (teamLayout a R) orig w X)
    (out : GroupWeights.ScheduleResult (weightLayout a frame axis.val) (teamLayout a R) orig scheduled)
    (frameLow : frame+112 ≤ a.header.header)
    (host : scheduled (frame+72)=a.hostDirectory) (pair : scheduled (frame+91)=a.pairDirectory)
    (controlsAt : scheduled (frame+92)=controls) (banks : scheduled (controls+9)=a.cellBank)
    (stride : scheduled (controls+10)=a.cellStride) :
    (a.cellWriter frame controls axis).Fields scheduled ∧ (a.pairWriter frame).Fields scheduled := by
  obtain ⟨head,_,_,_,_,_,_,_⟩ := a.writer_order
  obtain ⟨_,_,_,_,_,_,pw,gw,gt,tot,_⟩ := a.group_order
  have keep (x : ℕ) (hx : x < a.groupWeights) : scheduled x = orig x := by
    apply out.other
    · change ∀ j < a.header.d, x ≠ a.groupWeights+j; omega
    · change ∀ j : Fin (R+1), x ≠ a.teamTotals+j.val; omega
    · change ∀ j < a.header.d, x ≠ a.ownerBase+j; omega
  have primary (k : ℕ) (hk : k < 112) := keep (frame+k) (by omega)
  have secondary (k : ℕ) (hk : k < 13) := keep (a.header.header+k) (by omega)
  have power := keep (a.powerBase+axis.val) (by have := axis.isLt; omega)
  have f := checked.fields
  constructor
  · exact ⟨(primary 11 (by decide)).trans f.cells,(primary 74 (by decide)).trans checked.frame.groupCount,
      (primary 48 (by decide)).trans f.labels,(primary 77 (by decide)).trans checked.frame.ownerBase,host,
      (primary 62 (by decide)).trans f.powers,(primary 63 (by decide)).trans f.header,controlsAt,
      (secondary 5 (by decide)).trans f.axis,power.trans f.place,banks,stride⟩
  · exact ⟨(primary 56 (by decide)).trans f.alphabet,(primary 59 (by decide)).trans f.groups,
      (primary 60 (by decide)).trans f.axes,(primary 63 (by decide)).trans f.header,
      (secondary 7 (by decide)).trans f.blocks,pair⟩

/-- Read the destination and pair-directory pointers from the actual 81-word boot
extension. The genuine geometry return supplies the controls pointer and the two
fixed cell-bank words in the lower region before the group prefix starts. -/
theorem Layout.writer_fields_from_boot {w : ℕ} (a : Layout) (pub : Arg → Word w) (f : BroadcastFrame)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    {bits : List Bool} {entry : Memory w}
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits entry)
    (controls : ℕ) (axis : Fin (a.n+1)) {R X : ℕ} {orig scheduled : ℕ → ℕ}
    (checked : GroupWeights.CheckedFrame (weightLayout a (pub 0).val axis.val) (teamLayout a R) orig w X)
    (out : GroupWeights.ScheduleResult (weightLayout a (pub 0).val axis.val) (teamLayout a R) orig scheduled)
    (frameLow : (pub 0).val+112 ≤ a.header.header) (ctrlLow : controls+10 < a.header.header)
    (room : a.stop < 2^w) (kept : ∀ x < a.header.header, scheduled x = readings entry x)
    (controlsAt : readings entry ((pub 0).val+92)=controls)
    (banks : readings entry (controls+9)=a.cellBank) (stride : readings entry (controls+10)=a.cellStride) :
    (a.cellWriter (pub 0).val controls axis).Fields scheduled ∧ (a.pairWriter (pub 0).val).Fields scheduled := by
  obtain ⟨_,_,_,_,ph,hr,rp,ps⟩ := a.writer_order
  have hostFit : a.hostDirectory < 2^w := by omega
  have pairFit : a.pairDirectory < 2^w := by omega
  exact a.writer_fields (pub 0).val controls axis checked out frameLow
    ((kept _ (by omega)).trans (pins.arenaOperand a old fresh profile gates outputs width off ell rfl hostFit))
    ((kept _ (by omega)).trans (pins.arenaOperand a old fresh profile gates outputs width off ell rfl pairFit))
    ((kept _ (by omega)).trans controlsAt) ((kept _ (by omega)).trans banks) ((kept _ ctrlLow).trans stride)

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteDirectoryPass
section
/-! # Native assignment of each receiving cell followed by the complete label-pair directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube VPVNP.BurstRAM LocalRow

variable (ar : Layout) (frame controls : ℕ) (axis : Fin (ar.n+1)) (R : ℕ)
local notation "banks" => ar.cellWriter frame controls axis
local notation "pairs" => ar.pairWriter frame
local notation "wl" => LocalRow.weightLayout ar frame axis.val
local notation "tl" => LocalRow.teamLayout ar R

/-- Select the first least-loaded physical team for the grouping digit of this cell's real label. -/
def Layout.receivingOwner (input : ℕ → ℕ) (c : ℕ) : Fin (R+1) :=
  TeamNative.owner R ((wl).weight input) ((wl).symbol input c)

/-- The postcondition of the two native directory stages, with all raw demand and pin words retained. -/
structure DirectoryImage (input scheduled after : ℕ → ℕ) : Prop where
  /-- The three-word label-pair directory, including all of its outside words. -/
  pairRows : PairDirectory.Image pairs ((banks).written scheduled (banks).cells) (pairs).count after
  /-- The physical owner and bank address for every placed cell. -/
  hostRows : ∀ c < ar.cells, after (ar.hostDirectory+c*2) = (ar.receivingOwner frame axis R input c).val ∧
    after (ar.hostDirectory+c*2+1) = ar.cellBank+c*ar.cellStride
  /-- All words below the secondary header remain as they were at the grouping exit. -/
  beforeHeader : ∀ j < ar.header.header, after j=scheduled j

private theorem Layout.pair_fields_after_cells (m : ℕ → ℕ)
    (old : (pairs).Fields m) (low : frame+112 ≤ ar.header.header) : (pairs).Fields ((banks).written m (banks).cells) := by
  obtain ⟨head,lab,grp,own,pair,host,rec,stop⟩ := ar.writer_order
  have earlier (j : ℕ) (h : j < ar.hostDirectory) :=
    (banks).written_outside m (banks).cells j (Or.inl h)
  constructor <;> first | exact (earlier _ (by change frame+56 < _; omega)).trans old.alphabet |
    exact (earlier _ (by change frame+59 < _; omega)).trans old.symbols |
    exact (earlier _ (by change frame+60 < _; omega)).trans old.axes |
    exact (earlier _ (by change frame+63 < _; omega)).trans old.header |
    exact (earlier _ (by change ar.header.header+7 < _; omega)).trans old.blocks |
    exact (earlier _ (by change frame+91 < _; omega)).trans old.table

/-- The group assignment's stored owners and actual chosen label words determine every receiving-team lookup. -/
theorem Layout.receivingOwner_eq (input scheduled : ℕ → ℕ)
    (res : GroupWeights.ScheduleResult wl tl input scheduled) (pos : 0 < ar.header.d)
    (c : ℕ) (hc : c < ar.cells) : (banks).owner scheduled c = (ar.receivingOwner frame axis R input c).val := by
  obtain ⟨_,lab,grp,_,_,_,_,_⟩ := ar.writer_order
  have ts : ar.groupWeights ≤ ar.teamTotals := Nat.le_add_right ..
  have keep := res.other (ar.publicBase+c)
    (fun _ _ => by change _ ≠ ar.groupWeights+_; omega)
    (fun _ => by change _ ≠ ar.teamTotals+_; omega)
    (fun _ _ => by change _ ≠ ar.ownerBase+_; omega)
  change scheduled (ar.ownerBase+(scheduled (ar.publicBase+c)/ar.header.d^axis.val)%ar.header.d) = _
  rw [keep]
  exact res.owners ((wl).symbol input c) (Nat.mod_lt _ pos)

/-- A true run of the cell-bank installer and the pair writer. Its cost is linear in the
number of cells plus the number of ordered label pairs times their dimension. -/
theorem Layout.directoryPass_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (input : ℕ → ℕ) (res : GroupWeights.ScheduleResult wl tl input (readings m))
    (base : (pub 0).val = frame) (cf : (banks).Fields (readings m)) (pf : (pairs).Fields (readings m))
    (two : 2 ≤ ar.header.d) (bank : 0 < Cube.Tally.bankWidth ar.n ar.b ar.h ar.K ar.s)
    (low : frame+112 ≤ ar.header.header) (ctl : controls+10 < ar.header.header) (room : ar.stop < 2^w) :
    BoundedRun pub mac (.seq CellBanks.install PairDirectory.directory) s m
      ((CellBanks.setup.slots+ar.cells*15+1)+(30+(pairs).count*(24+27*(ar.n+1))))
      (fun z => DirectoryImage ar frame controls axis R input (readings m) z.mem) := by
  have pos : 0 < ar.header.d := by omega
  have pairFit := ar.pairWriter_fits frame two bank low room
  have first := CellBanks.install_run pub mac banks s m base cf (ar.cellWriter_fits frame controls axis pos low ctl room)
  apply first.seq
  intro t mt hm
  change readings mt = (banks).written (readings m) (banks).cells at hm
  have fs := ar.pair_fields_after_cells frame controls axis (readings m) pf low
  rw [← hm] at fs
  obtain ⟨es,u,mu,run,_,_⟩ := PairDirectory.run_directory pub mac pairs t mt pairFit base fs
  obtain ⟨cost,im⟩ := PairDirectory.directory_image_of_run pub mac pairs pairFit base fs run
  have image := im.image
  change PairDirectory.Image pairs (readings mt) (pairs).count (readings mu) at image
  rw [hm] at image
  refine ⟨es,u,mu,run,cost,image,?_,?_⟩
  · intro c hc
    have h := (banks).written_at (readings m) (i:=(banks).cells) (c:=c) hc
    have start : (pairs).table+3*(pairs).count = ar.hostDirectory := by
      change ar.pairDirectory+3*(ar.alphabet*ar.alphabet) = ar.pairDirectory+3*ar.alphabet^2
      rw [pow_two]
    have word₀ := image.outside (ar.hostDirectory+c*2) (.inr (by omega))
    have word₁ := image.outside (ar.hostDirectory+c*2+1) (.inr (by omega))
    rw [Nat.mul_comm c 2] at word₀ word₁ ⊢
    exact ⟨word₀.trans (h.1.trans (ar.receivingOwner_eq frame controls axis R input _ res pos c hc)),word₁.trans h.2⟩
  · intro j hj
    obtain ⟨hh,lab,grp,own,pair,_,_,_⟩ := ar.writer_order
    exact (image.outside j (.inl (by change j < ar.pairDirectory; omega))).trans
      ((banks).written_outside _ _ j (.inl (by change j < ar.hostDirectory; omega)))

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostDest
section
/-! # Owned host scatter destinations in the allocated receiving-cell banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open BorderVNP.Cube RoutingISA Packing Crossing

variable (a : CubeArena.Layout) (frame : ℕ) (mem : ℕ → ℕ)

local notation "H" => HostScatter.Layout.fromFrame frame mem

/-- Every owned endpoint interval stays in the receiving allocation when its decoded
cell and relative interval fit the physical two-word cell directory. -/
theorem host_dest (ptr : mem (frame+72) = a.hostDirectory)
    (bank : ∀ c < a.cells, mem (a.hostDirectory+2*c+1) = a.cellBank+c*a.cellStride)
    (ends : ∀ i < (H).count, ∀ side, (H).Owned mem i side →
      (H).cell mem i side < a.cells ∧ mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ a.cellStride) :
    ∀ i < (H).count, ∀ side, (H).Owned mem i side →
      a.cellBank ≤ (H).dest mem i side ∧ (H).dest mem i side+(H).width mem i ≤ a.stop := by
  intro i hi side owned
  obtain ⟨hc, hr⟩ := ends i hi side owned
  let c := (H).cell mem i side
  have step := Nat.mul_le_mul_right a.cellStride (Nat.succ_le_of_lt hc)
  change (c+1)*a.cellStride ≤ a.cells*a.cellStride at step
  rw [Nat.succ_mul] at step
  change a.cellBank ≤ mem (mem (frame+72)+2*c+1) + mem ((H).relative+2*i+side.toNat) ∧
    mem (mem (frame+72)+2*c+1) + mem ((H).relative+2*i+side.toNat) + (H).width mem i ≤
      a.cellBank+a.cells*a.cellStride
  rw [ptr,bank c hc]
  omega

/-- A preserved bank-pointer column of the actual cell writer gives all absolute
destination bases consumed by the host scatter. -/
theorem host_banks_written (controls : ℕ) (axis : Fin (a.n+1)) (old : ℕ → ℕ)
    (keep : ∀ c < a.cells, mem (a.hostDirectory+2*c+1) =
      (a.cellWriter frame controls axis).written old a.cells (a.hostDirectory+2*c+1)) :
    ∀ c < a.cells, mem (a.hostDirectory+2*c+1) = a.cellBank+c*a.cellStride := by
  intro c hc
  exact (keep c hc).trans ((a.cellWriter frame controls axis).written_at old hc).2

open CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs

/-- On the published sparse geometry, every positive-width row comes from a true crossing edge.
Its actual endpoint and last lane lie in that cell's supplied input prefix. -/
theorem host_ends_supplied {D s m n d k w J A origin : ℕ} {P σ : Type*} [Fintype P] [Fintype σ]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin a.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n a.cells d k w σ) {x : σ → Bool} {old : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)
    {geo : ℕ → ℕ}
    (hdr : RoutingOutputs.Header frame origin m a.cells J mem) (img : RoutingOutputs.Image F old ports x origin geo)
    (keep : ∀ z, origin ≤ z → z < origin+5*m → mem z = geo z) :
    ∀ i < (H).count, ∀ side, (H).width mem i ≠ 0 →
      ∃ c : Fin a.cells, (H).cell mem i side=c.val ∧
        mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ suppliedSize N cell c := by
  intro i hi side nz
  have count : (H).count = m := hdr.edges
  let j : Fin m := ⟨i, count ▸ hi⟩
  have cable : (H).cables = origin := hdr.cables
  have relative : (H).relative = (bases origin m a.cells J).ends := hdr.ends
  have col (u : Fin 3) : mem ((H).cables+3*i+u.val) = CableTriples.get (CableTriples.row F x j) u := by
    rw [cable,Nat.mul_comm 3 i]
    have him : i < m := j.isLt
    have hu := u.isLt
    rw [keep _ (by omega) (by omega)]
    exact img.cable j u
  have wid : (H).width mem i = (CableTriples.row F x j).width := col 2
  rw [wid] at nz
  have found : j ∈ Set.range (CableTriples.wireOrd N cell edgeID) := by
    by_contra missing
    exact nz (congrArg Cube.LabelIndex.Cable.width (CableTriples.row_unused N cell aux siteID edgeID portID F rep codes j missing))
  obtain ⟨e, he⟩ := found
  have row := CableTriples.row_crossing N cell aux siteID edgeID portID F rep codes e
  rw [he] at row
  have positive : N.width e.val ≠ 0 := by
    intro zero
    rw [ite_eq_left zero] at row
    exact nz (congrArg Cube.LabelIndex.Cable.width row)
  rw [ite_eq_right positive] at row
  have actual := wid.trans (congrArg Cube.LabelIndex.Cable.width row)
  let last : Fin (N.width e.val) := ⟨N.width e.val-1,by omega⟩
  have offset (u : Fin 2) : mem ((H).relative+2*i+u.val) =
      ParseBatchSort.value (fun b => (SuppliedOffsets.frame F).eval x (.inl (endpoint (edgeID e.val) u),b)) := by
    rw [relative,Nat.mul_comm 2 i]
    have him : i < m := j.isLt
    have hu := u.isLt
    rw [keep _ (by dsimp [bases]; omega) (by dsimp [bases]; omega)]
    have eq : edgeID e.val = j := he
    rw [eq]
    exact img.endAt j u
  have lastEnd (off : ℕ) (c : Fin a.cells) (small : off+last.val < suppliedSize N cell c) :
      off+(H).width mem i ≤ suppliedSize N cell c := by
    change (H).width mem i = N.width e.val at actual
    dsimp only [last] at small
    omega
  cases side with
  | false =>
    have src : (H).cell mem i false = (cell (N.src e.val)).val :=
      (col 0).trans (congrArg (fun z => CableTriples.get z 0) row)
    refine ⟨cell (N.src e.val),src, lastEnd _ (cell (N.src e.val)) ?_⟩
    change mem ((H).relative+2*i+(0 : Fin 2).val)+last.val < _
    rw [offset 0]
    have lane := SuppliedOffsets.source_lane N cell aux siteID edgeID portID F rep fit e last
    exact lane.trans_lt (suppliedOrdinal N cell _ edgeID portID (.inl ⟨e,.inl rfl⟩) last).isLt
  | true =>
    have dst : (H).cell mem i true = (cell (N.dst e.val)).val :=
      (col 1).trans (congrArg (fun z => CableTriples.get z 1) row)
    refine ⟨cell (N.dst e.val),dst, lastEnd _ (cell (N.dst e.val)) ?_⟩
    change mem ((H).relative+2*i+(1 : Fin 2).val)+last.val < _
    rw [offset 1]
    have lane := SuppliedOffsets.dest_lane N cell aux siteID edgeID portID F rep fit e last
    exact lane.trans_lt (suppliedOrdinal N cell _ edgeID portID (.inl ⟨e,.inr rfl⟩) last).isLt

/-- On the published sparse geometry, every positive-width row comes from a true crossing edge.
Its last supplied lane fits the stride of the physical endpoint's cell. -/
theorem host_ends_positive {D s m n d k w J A origin : ℕ} {P σ : Type*} [Fintype P] [Fintype σ]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin a.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n a.cells d k w σ) {x : σ → Bool} {old : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)
    (room : ∀ c, suppliedSize N cell c ≤ a.cellStride) {geo : ℕ → ℕ}
    (hdr : RoutingOutputs.Header frame origin m a.cells J mem) (img : RoutingOutputs.Image F old ports x origin geo)
    (keep : ∀ z, origin ≤ z → z < origin+5*m → mem z = geo z) :
    ∀ i < (H).count, ∀ side, (H).width mem i ≠ 0 →
      (H).cell mem i side < a.cells ∧ mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ a.cellStride := by
  intro i hi side nz
  obtain ⟨c,hc,bound⟩ := host_ends_supplied a frame mem N cell aux siteID edgeID portID F
    rep codes fit hdr img keep i hi side nz
  exact ⟨hc ▸ c.isLt,bound.trans (room c)⟩

/-- On the published sparse geometry, every owned row comes from a true crossing edge.
Its last supplied lane fits the stride of the physical endpoint's cell. -/
theorem host_ends_geometry {D s m n d k w J A origin : ℕ} {P σ : Type*} [Fintype P] [Fintype σ]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin a.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n a.cells d k w σ) {x : σ → Bool} {old : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)
    (room : ∀ c, suppliedSize N cell c ≤ a.cellStride) {geo : ℕ → ℕ}
    (hdr : RoutingOutputs.Header frame origin m a.cells J mem) (img : RoutingOutputs.Image F old ports x origin geo)
    (keep : ∀ z, origin ≤ z → z < origin+5*m → mem z = geo z) :
    ∀ i < (H).count, ∀ side, (H).Owned mem i side →
      (H).cell mem i side < a.cells ∧ mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ a.cellStride :=
  fun i hi side owned => host_ends_positive a frame mem N cell aux siteID edgeID portID F rep codes fit room hdr img keep i hi side owned.1

/-- Containment for the real post-directory host pass. Later stages need only retain
the emitted geometry's cable and offset columns and the writer's bank-pointer column. -/
theorem host_dest_of_publication {D s m n d k w J A origin controls R : ℕ} {P σ : Type*}
    [Fintype P] [Fintype σ] {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin a.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n a.cells d k w σ) {x : σ → Bool} {old : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)
    (room : ∀ c, suppliedSize N cell c ≤ a.cellStride) {geo input scheduled written : ℕ → ℕ}
    (hdr : RoutingOutputs.Header frame origin m a.cells J mem) (img : RoutingOutputs.Image F old ports x origin geo)
    (keepGeo : ∀ z, origin ≤ z → z < origin+5*m → mem z = geo z) (axis : Fin (a.n+1))
    (pub : CubeArena.DirectoryImage a frame controls axis R input scheduled written)
    (ptr : mem (frame+72) = a.hostDirectory)
    (keepBank : ∀ c < a.cells, mem (a.hostDirectory+c*2+1) = written (a.hostDirectory+c*2+1)) :
    ∀ i < (H).count, ∀ side, (H).Owned mem i side →
      a.cellBank ≤ (H).dest mem i side ∧ (H).dest mem i side+(H).width mem i ≤ a.stop := by
  apply host_dest a frame mem ptr _ (host_ends_geometry a frame mem N cell aux siteID edgeID portID
    F rep codes fit room hdr img keepGeo)
  intro c hc
  rw [Nat.mul_comm 2 c,keepBank c hc]
  exact (pub.hostRows c hc).2

end FiniteEvaluator.CubeAllocation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRoutePreparedEntry
section
/-! # The checked group prefix and the genuine native transmission-data entry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open BorderVNP.Cube CubeHeaderInstall LocalRow CubeArena VPVNP.BurstRAM Transmission Packing.Directory

variable {w R X ticks width : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {s : Bank w} {m : Memory w} {ok : Prop}

/-- All five remaining operands for the cell and pair writers, measured at the raw directory publication. -/
structure DirectoryPointers (a : CubeArena.Layout) (frame controls : ℕ) (m : ℕ → ℕ) : Prop where
  host : m (frame+72)=a.hostDirectory
  pair : m (frame+91)=a.pairDirectory
  controlsAt : m (frame+92)=controls
  bank : m (controls+9)=a.cellBank
  stride : m (controls+10)=a.cellStride

/-- The two actual fixed public operands are read from the joint boot extension. The control
pointer and its two target words are supplied by the published geometry output. -/
theorem DirectoryPointers.of_boot (a : CubeArena.Layout) (old : Fin 81 → Word w)
    (fresh profile gates outputs bits off ell controls : ℕ) {f : BroadcastFrame} {raw : List Bool}
    (h : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs bits off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw m)
    (control : readings m ((pub 0).val+92)=controls ∧ readings m (controls+9)=a.cellBank ∧
      readings m (controls+10)=a.cellStride) (room : a.stop < 2^w) :
    DirectoryPointers a (pub 0).val controls (readings m) := by
  obtain ⟨_,_,_,_,pair,host,rec,stop⟩ := a.writer_order
  exact ⟨h.arenaOperand a old fresh profile gates outputs bits off ell rfl (by omega),
    h.arenaOperand a old fresh profile gates outputs bits off ell rfl (by omega),control.1,control.2.1,control.2.2⟩

/-- The two native directory runs preserve the reached schedule and its exact relation
to the original raw rows, including the physical receiving teams and absolute cell addresses. -/
structure NativeEntry (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1)) (R : ℕ)
    (input original after : ℕ → ℕ) : Prop where
  /-- Actual owner and label-pair images of an intermediate team schedule. -/
  image : ∃ scheduled, GroupWeights.ScheduleResult (weightLayout a frame axis.val) (teamLayout a R) input scheduled ∧
    DirectoryImage a frame controls axis R input scheduled after
  /-- Every protected raw demand and public scalar word comes from the original memory. -/
  low : ∀ j < a.header.header, after j=original j

/-- Both intermediate word memories of the physical directory installers, retaining
the verified property of the checked schedule's returned memory. -/
def DirectorySources (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    (P : (ℕ → ℕ) → Prop) (w : ℕ) (after : ℕ → ℕ) : Prop :=
  let banks := a.cellWriter frame controls axis
  let pairs := a.pairWriter frame
  ∃ scheduled cells : Memory w, P (readings scheduled) ∧
    readings cells=banks.written (readings scheduled) banks.cells ∧
    PairDirectory.Image pairs (readings cells) pairs.count after

/-- Compose the actual seven-stage checked grouping program with the two directory programs.
The nine-stage code is exactly the prefix executed by the signed evaluator. -/
theorem beforeWriters_test (a : CubeArena.Layout) (controls : ℕ) (axis : Fin (a.n+1)) (input : ℕ → ℕ) (P : (ℕ → ℕ) → Prop)
    (checked : GroupWeights.CheckedFrame (weightLayout a (pub 0).val axis.val) (teamLayout a R) input w X)
    (first : TestRun pub mac (groupPrefix a.n width) s m ticks ok (fun z =>
      GroupWeights.ScheduleResult (weightLayout a (pub 0).val axis.val) (teamLayout a R) input z.mem ∧
      P z.mem ∧ ∀ x < a.header.header, z.mem x=readings m x))
    (pointers : DirectoryPointers a (pub 0).val controls (readings m))
    (two : 2 ≤ a.header.d) (bank : 0 < Cube.Tally.bankWidth a.n a.b a.h a.K a.s)
    (low : (pub 0).val+112 ≤ a.header.header) (ctl : controls+10 < a.header.header) (room : a.stop < 2^w) :
    TestRun pub mac (.block (beforeWriters a.n width)) s m
      (ticks+((CellBanks.setup.slots+a.cells*15+1)+(30+(a.pairWriter (pub 0).val).count*(24+27*(a.n+1)))))
      ok (fun z => NativeEntry a (pub 0).val controls axis R input (readings m) z.mem ∧
        DirectorySources a (pub 0).val controls axis P w z.mem) := by
  let codes := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,CubeHeaderInstall.install a.n width,
    HeaderDecode.program,CubeLengths.minimum,GroupWeights.checkedSchedule]
  let tail := [CellBanks.install,PairDirectory.directory]
  let post := fun z : NatState => NativeEntry a (pub 0).val controls axis R input (readings m) z.mem
    ∧ DirectorySources a (pub 0).val controls axis P w z.mem
  have combined := first.seq (b:=Code.block tail) (ob:=True) (Q:=post) (fun t mt hs => by
    obtain ⟨schedule,property,keep⟩ := hs
    have fs := a.writer_fields (pub 0).val controls axis checked schedule low
      ((keep _ (by omega)).trans pointers.host) ((keep _ (by omega)).trans pointers.pair)
      ((keep _ (by omega)).trans pointers.controlsAt) ((keep _ (by omega)).trans pointers.bank)
      ((keep _ ctl).trans pointers.stride)
    have written := a.directoryPass_run (pub 0).val controls axis R pub mac t mt input schedule rfl fs.1 fs.2 two bank low ctl room
    obtain ⟨es,u,mu,run,cost,img⟩ := written
    obtain ⟨c,mc,_,_,_,rc,rp⟩ := Runs.seq_iff.mp run
    have cell := ((CellBanks.install_run pub mac (a.cellWriter (pub 0).val controls axis) t mt rfl fs.1
      (a.cellWriter_fits (pub 0).val controls axis (by omega) low ctl room)).asTest (by decide)).sound rc
    have im := img.pairRows
    have cm := cell.2
    change readings mc = _ at cm
    rw [← cm] at im
    have bounded : BoundedRun pub mac (.block tail) t mt _ post :=
      ⟨es,u,mu,run,cost,⟨⟨readings mt,schedule,img⟩,fun j hj => (img.beforeHeader j hj).trans (keep j hj)⟩,
        mt,mc,property,cm,im⟩
    exact bounded.asTest (by decide))
  change TestRun pub mac (.block (codes++tail)) s m _ ok post
  constructor
  · intro good
    obtain ⟨es,t,mt,run,cost,out⟩ := combined.complete ⟨good,trivial⟩
    exact ⟨es,t,mt,(Runs.block_append_iff (by simp [codes]) (by simp [tail])).mpr run,cost,out⟩
  · intro es t mt run
    obtain ⟨h,out⟩ := combined.sound ((Runs.block_append_iff (by simp) (by simp [tail])).mp run)
    exact ⟨h.1,out⟩

/-- The actual input state of any returning nine-stage prefix satisfies the native data compiler's
complete arithmetic and column specification. The same statement applies to the forward return. -/
theorem NativeEntry.demand (a : CubeArena.Layout) (controls : ℕ) (axis : Fin (a.n+1)) (input : ℕ → ℕ)
    (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (L : Pins.Layout) (slotted entry : Memory w) (base : ℕ)
    (native : NativeEntry a (pub 0).val controls axis R input
      (readings (Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp))) (readings entry))
    (pinFrame : Pins.Frame L (readings pub) (readings slotted))
    (pointers : readings slotted ((pub 0).val+8) = base ∧ readings slotted ((pub 0).val+12) = a.records ∧
      readings slotted ((pub 0).val+72) = a.hostDirectory)
    (low : (pub 0).val+112 ≤ base) (endRaw : base+(D.directory pp lp).length*7 ≤ a.header.header)
    (sameTeams : D.teams=L.teams) (fields : 0<D.fields) (tails : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (rows : (D.directory pp lp).length ≤ a.maxRows) (room : a.stop < 2^w)
    (teams : 0 < L.teams) (processors : D.processors = L.processors) (literal : D.literal = L.literal)
    (inputLow : L.processors*L.stride ≤ a.pairBase) (sub : L.ibase+L.count ≤ a.pairBase)
    {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {widths : I → ℕ}
    (place : BankPlacement D pp lp I cell id widths) (bound : D.DestinationBounds)
    (fitBank : ∀ c, DataSlabs.size cell widths c ≤ a.cellStride) :
    DemandInput a D pp lp (a.receivingOwner (pub 0).val axis R input) pub entry ∧
    (DataWriter.layout (readings pub) (readings entry)).pins=L := by
  obtain ⟨_,_,actual⟩ := native.image
  exact DemandInput.of_publication a L slotted entry base _ pinFrame pointers native.low actual.hostRows low endRaw
    sameTeams fields tails rows room teams processors literal inputLow sub place bound fitBank

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeOriginalDirectory
section
/-! # Retained original-description pairs at the entered signed writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM _root_.OAI.Computability.BorderVNP.Cube Packing RoutingOutputs

/-- After grouping and host installation, each compact private pair retains
both original words, and every host entry gives its complete cell bank. -/
theorem NativeEntry.original_directory {w frame ctl R next origin : ℕ} {ar : CubeArena.Layout}
    {axis : Fin (ar.n+1)} {input after : ℕ → ℕ} (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (mid : Memory w)
    (entry : NativeEntry ar frame ctl axis R input (readings (Directory.ISA.publish mid frame next (D.directory pp lp))) after)
    (start : frame+112≤next) (scratch : next+7*D.candidates≤origin)
    (low : controlsBase origin ar.cables ar.cells D.entries (D.teams*D.sites)≤ar.header.header) :
    (∀ j : Fin D.entries, let raw := (bases origin ar.cables ar.cells D.entries).privatePairs
      after (raw+2*j.val)=readings mid (raw+2*j.val) ∧ after (raw+2*j.val+1)=readings mid (raw+2*j.val+1)) ∧
    ∀ c : Fin ar.cells, after (ar.hostDirectory+2*c.val+1)=ar.cellBank+c.val*ar.cellStride := by
  have preserved (z : ℕ) (lo : origin≤z) (hi : z<ar.header.header) : after z=readings mid z := by
    have length := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
    exact (entry.low z hi).trans (congrArg Fin.val (CableTriples.published_outside mid frame next (D.directory pp lp) z
      (by omega) (.inr (by omega))))
  constructor
  · intro j raw
    dsimp only [controlsBase,bases] at raw low
    have hj := j.isLt
    dsimp only [raw,bases]
    exact ⟨preserved _ (by omega) (by omega),preserved _ (by omega) (by omega)⟩
  · intro c
    obtain ⟨_,_,directory⟩ := entry.image
    simpa only [Nat.mul_comm 2 c.val] using (directory.hostRows c.val c.isLt).2

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenReadback
section
/-! # Opening the physical cube evaluator on the returned private word

The native owner traversal publishes the true directory count and packet
banks. The four following stages use the actual receiving-cell bank and
packed cable widths. The same cube lookup is ready at the end of the open
phase on every returning path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OpenSuffix

open VPVNP.BurstRAM BorderVNP.Cube RoutingISA

/-- Exact decomposition of the finite evaluator's opening code. -/
theorem openCells_eq {n b h K s : ℕ} {F : Type*} [Fintype F] (table : TableEntry n b h K s → F) :
    openCells table = .seq (CubeDeck.install table) (.seq (TeamRows.ownedGroups n b h K s) code) := rfl

/-- All four suffix stages run without consuming further private choices or sign bits. -/
theorem unsigned : code.unsigned = true := by decide

/-- Readable numerical controls for the receiving cells and compact output arrays. -/
structure Placement (H : Inputs) (a : CubeArena.Layout) (allocated : DiagonalTallyAllocation.BeforeTasks)
    (base : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Frame word 72 points to the real two-word receiving-cell directory. -/
  pointer : mem (base+72) = a.hostDirectory
  /-- Each second directory word is the address of its actual receiving-cell bank. -/
  bank : ∀ c < a.cells, mem (a.hostDirectory+2*c+1)=a.cellBank+c*a.cellStride
  /-- Every owned endpoint of a delivered cable fits the assigned receiving-cell stride. -/
  ends : let host := HostScatter.Layout.fromFrame base mem
    ∀ i < host.count, ∀ side, host.Owned mem i side →
      host.cell mem i side < a.cells ∧ mem (host.relative+2*i+side.toNat)+host.width mem i ≤ a.cellStride
  /-- Compacted per-cell range directory in the report reservation. -/
  ranges : H.bundles.ranges = allocated.ranges
  /-- Six-word bundle rows in the same report reservation. -/
  bundles : H.bundles.output = allocated.bundleTable
  /-- Four-word owned-cell control array. -/
  four : H.control.four = allocated.four
  /-- Six-word owned-cell control array. -/
  six : H.control.six = allocated.six

variable {w n b h K d : ℕ} {F : Type*} (H : Inputs) (a : CubeArena.Layout)
variable (allocated : DiagonalTallyAllocation.BeforeTasks) (deckEnd : ℕ)
variable (P : CubePacket.Inputs n b h K d F) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r z : Bank w} {mem out : Memory w} {es : List (TeamRAM.Event w)}

/-- Physical receiving-cell geometry and a report reservation anywhere past the
field deck suffice for all the addressed inputs, including on the signed task arena. -/
theorem placed_words (ready : Ready H (pub 0).val (readings mem) w)
    (placed : Placement H a allocated (pub 0).val (readings mem))
    (returned : Runs pub mac code r mem es z out)
    (low : (pub 0).val+112 ≤ a.header.packetBase) (past : a.stop ≤ deckEnd) (start : deckEnd ≤ allocated.start)
    (location : ∀ x, CubePacket.ReadAt P pub x → (∃ j ∈ CubePacket.frameWords, x=(pub 0).val+j) ∨
      (a.header.packetBase ≤ x ∧ x<a.cellBank) ∨ (a.stop ≤ x ∧ x<deckEnd)) :
    ∀ x, CubePacket.ReadAt P pub x → out x=mem x :=
  cube_words H P a deckEnd ready returned low past location
    (CubeAllocation.host_dest a (pub 0).val (readings mem) placed.pointer placed.bank placed.ends)
    (afterDeck_of_allocation H allocated start placed.ranges placed.bundles placed.four placed.six)

/-- On the genuine memory from the owned traversal the padding test supplies
the precise success condition. The remainder uses no private choices, and
its final memory retains the complete lookup. -/
theorem placed_run [Fintype F] (original : CubePacket.Prepared P pub mem)
    (ready : Ready H (pub 0).val (readings mem) w)
    (placed : Placement H a allocated (pub 0).val (readings mem))
    (valid : (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem))
    (low : (pub 0).val+112 ≤ a.header.packetBase) (past : a.stop ≤ deckEnd) (start : deckEnd ≤ allocated.start)
    (location : ∀ x, CubePacket.ReadAt P pub x → (∃ j ∈ CubePacket.frameWords, x=(pub 0).val+j) ∨
      (a.header.packetBase ≤ x ∧ x<a.cellBank) ∨ (a.stop ≤ x ∧ x<deckEnd)) :
    Owned.TraceRun pub mac code r mem [] (H.cost (pub 0).val (readings mem))
      (fun _ mt => readings mt=H.image (pub 0).val (readings mem) ∧ CubePacket.Prepared P pub mt) := by
  obtain ⟨events,last,mt,path,ok,cost,image⟩ := Owned.traceRun_unsigned ((run H ready).complete valid) unsigned
  exact ⟨events,last,mt,path,ok,cost,image,original.transfer P
    (placed_words H a allocated deckEnd P ready placed path low past start location)⟩

end FiniteEvaluator.OpenSuffix

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (t : Fin (R+1))
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (B : DiagonalTallyAllocation.Bounds) (l : TypedTaskBuilder.Layout) (sw bw : ℕ)
variable (pub : Arg → Word w)

local notation "arena" => planArena L R header profile cells cables maxRows stride
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "number" => Fin.val ∘ V.owners R (Sigma.fst (Prod.fst raw))
local notation "packet" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header arena)
local notation "single" => CubeArena.Layout.singleBank arena
local notation "A" => bankData V R raw packet single
local notation "scan" => CubeArena.Layout.scanner arena (Fin.val (pub 0)) (Fin.val t) (Fin.val axis) (CubeArena.Layout.rowSelectorBits arena)
local notation "vbase" => CubeArena.Layout.vertexBase arena
local notation "stop" => CubeArena.Layout.publicBase arena
local notation "power" => CubeArena.Layout.powerBase arena
local notation "fresh" => CubeArena.Layout.stop arena
local notation "f" => CubeAllocation.frame arena table B l sw bw (List.length (teamPairs V R raw t))
local notation "dst" => DiagonalTallyAllocation.AfterTasks.ids (CubeAllocation.after arena table B l sw bw)
local notation "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "Y" => cubeInputs V R raw t packet f rfl table fresh dst
local notation "deckEnd" => CubeConstants.arenaEnd fresh (CubeDeck.entry table)
local notation "reports" => CubeAllocation.before arena table B

variable (H : OpenSuffix.Inputs)
variable {mac : TeamOpcode.Macros w 8} {r z : Bank w} {es : List (TeamRAM.Event w)} {mem out : Memory w}

/-- Every word needed for the actual routed lookup survives all four stages of
the opening suffix, using the word addresses of its assigned host and report banks. -/
theorem open_cube_words (first : (pub 0).val+112 ≤ header)
    (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
    (placed : OpenSuffix.Placement H arena reports (pub 0).val (readings mem))
    (returned : Runs pub mac OpenSuffix.code r mem es z out) :
    ∀ x, CubePacket.ReadAt Y pub x → out x = mem x := by
  have low : (pub 0).val+112 ≤ packet := first.trans (by unfold CubeHeaderInstall.Inputs.packetBase; change header ≤ header+13+2*_+_; omega)
  have past : fresh ≤ deckEnd := by unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  exact OpenSuffix.placed_words H arena reports deckEnd Y ready placed returned low past le_rfl
    (fun _ read => V.cubeRead_location R raw t header profile cells cables maxRows stride table B l sw bw pub read)

/-- The end of the actual owned-group scan and any return through all remaining
opening instructions together supply the complete pre-cell lookup in its final
word memory. All operand addresses are recovered from the given routed word. -/
theorem cube_ready_after_open (initial : Memory w)
    (observed : CubeTriple.Readback (l:=scan) A number power vbase stop initial mem)
    (boot : CubeDeck.At table f fresh (readings initial))
    (initialFrame : Frame.resident {f with count:=readings initial ((pub 0).val+46)} (readings pub) (readings initial))
    (tableWord : readings initial ((pub 0).val+47)=ptr) (dstWord : readings initial ((pub 0).val+71)=dst)
    (first : (pub 0).val+112 ≤ header) (word : (CubeAllocation.after arena table B l sw bw).packed ≤ 2^w)
    (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
    (placed : OpenSuffix.Placement H arena reports (pub 0).val (readings mem))
    (returned : Runs pub mac OpenSuffix.code r mem es z out) :
    CubePacket.Prepared Y pub out ∧ CubePacket.Sources Y (CubeAllocation.tasks arena table B l sw bw) := by
  obtain ⟨original,sources⟩ := V.cube_ready_of_readback R raw t header profile cells cables maxRows stride table B l sw bw
    pub initial mem observed boot initialFrame tableWord dstWord first word
  exact ⟨original.transfer Y (V.open_cube_words R raw t header profile cells cables maxRows stride table B l sw bw
    pub H first ready placed returned),sources⟩

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0029
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeArenaGuardFrame
section
/-! # Protected primary, secondary and powers words of the real padding invocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM Transmission Evaluator BorderVNP.Cube BorderVNP.Cube.Tally
open BorderVNP.Cube.Padding BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources

/-- Every literal header word below the substitution and live scratch arrays survives
pin preparation, the actual geometric reconstruction, private-slot placement and
the native publication of the raw delivery directory. -/
theorem epoch_word {w o : ℕ} (pins : Pins.Layout) (guess : ℕ → Bool) (before : Memory w)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s t : Bank w} {fresh dest clock : ℕ}
    {out : Fin o → ℕ} {es geom slotted}
    (geometry : PackedHistoryCircuit.GeometryReturn pub mac s (Pins.preparedMemory pins guess before pins.count)
      fresh dest clock out es t geom)
    (l : PrivatePlacement.Layout) (image : l.Image (readings geom) l.entries (readings slotted))
    (base : ℕ) (rows : List Packing.Directory.Row) {x : ℕ}
    (inputs : x < pins.ibase ∧ x < pins.hbase) (hg : x < fresh)
    (privateSlot : x < l.raw ∧ x < l.scratch) (raw : x < base) (cnt : x ≠ (pub 0).val+9) :
    Packing.Directory.ISA.publish slotted (pub 0).val base rows x = before x := by
  rw [Packing.Directory.ISA.publish,Function.update_of_ne cnt,
    Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl raw)]
  apply (Fin.ext (image.outside x (fun _ _ => by omega) (Or.inl privateSlot.2))).trans
  exact (geometry.preserved x hg).trans
    (Pins.preparedMemory_other pins guess before pins.count x (fun _ _ => by omega) (fun _ _ _ => by omega))

/-- The initial packet bank and all decoder writes end before the public group tables. -/
theorem Layout.packet_before_public (L : Layout) : L.header.packetBase ≤ L.publicBase := by
  dsimp only [Layout.publicBase,Layout.vertexBase,Layout.singleBank,Layout.packetEnd,CubeHeaderInstall.bankStop]
  omega

/-- A word in the installed power table is still its true power after both stages
of declaration preparation and the complete greedy and directory passes. -/
theorem Layout.power_after_group (L : Layout) (input : ℕ → ℕ) (bits broadcast : ℕ)
    {g : GroupWeights.Layout} {team : TeamNative.Layout} {c : CellBanks.Layout} {p : PairDirectory.Layout}
    {scheduled final : ℕ → ℕ}
    (weights : GroupWeights.ScheduleResult g team ((L.header.decoder broadcast).finalImage
      (L.header.image L.n bits (CubePowers.image L.header.d L.powerBase (L.n+1) input))) scheduled)
    (pairs : PairDirectory.Image p (c.written scheduled c.cells) p.count final)
    (fields : g.weights=L.groupWeights ∧ team.totals=L.teamTotals ∧ team.owners=L.ownerBase ∧
      c.dest=L.hostDirectory ∧ p.table=L.pairDirectory) (i : Fin (L.n+1)) :
    final (L.powerBase+i.val) = CubePowers.image L.header.d L.powerBase (L.n+1) input (L.powerBase+i.val) := by
  obtain ⟨_,_,_,_,_,_,power,group,_⟩ := L.group_order
  have high := L.packet_before_public.trans power
  unfold CubeHeaderInstall.Inputs.packetBase at high
  rw [scheduled_before L weights pairs fields (by have := i.isLt; omega),(L.header.decoder broadcast).finalOutside]
  · simp only [CubeHeaderInstall.Inputs.image,ite_eq_right (show ¬(L.header.header ≤ L.powerBase+i.val ∧
      L.powerBase+i.val < L.header.header+13) by omega)]
  · change L.powerBase+i.val ≠ L.header.header+5; omega
  · right; change L.header.header+13+L.header.entries+L.header.entries ≤ L.powerBase+i.val; omega
  · right; change L.header.header+13+2*L.header.entries+L.header.a ≤ L.powerBase+i.val; omega

/-- All consumed primary literals and selected secondary/power words survive the
row writers, complete routing, immutable table installation and the physical owned
traversal. The resulting `Published` can be passed directly to `Published.decode`. -/
theorem Layout.padding_published {w : ℕ} (L : Layout) (pub : Arg → Word w) (emit : DataWriter.Layout)
    {g : SharedRows.Layout} {m preRoute postRoute installed final : Memory w}
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) (readings preRoute))
    (primaryFrame : g.frame=(pub 0).val) (records : g.records=emit.output) (arena : emit.output=L.records)
    (routed : ∀ x < L.records, postRoute x=preRoute x)
    (f : DiagonalTallyPacketEmit.Frame) (id : TableEntry L.n L.b L.h L.K L.s → ℕ)
    (written : readings installed = CubeConstants.image (CubeConstants.inArena f L.stop L.n L.b L.h L.K L.s)
      (CubeConstants.idBase L.stop L.n L.b L.h L.K L.s) id (readings postRoute))
    (team : ℕ) (axis : Fin (L.n+1)) (selectors : ℕ)
    {A : Data L.n L.header.d L.header.blocks L.b L.h L.K L.s} {owner : Fin L.header.d → ℕ}
    (returned : FiniteEvaluator.CubeTriple.Readback (l := L.scanner (pub 0).val team axis.val selectors)
      A owner L.powerBase L.vertexBase L.publicBase installed final)
    (B : Bootstrap w)
    (header : B.stat L.header.d L.n L.header.blocks L.b L.h L.s = L.header)
    (pre : Published (arenaPointers L) B pub m team axis L.header.d L.header.blocks L.b L.h L.K L.s)
    (low : (pub 0).val+112 ≤ L.header.header) :
    Published (arenaPointers L) B pub final team axis L.header.d L.header.blocks L.b L.h L.K L.s := by
  let scanner := L.scanner (pub 0).val team axis.val selectors
  obtain ⟨_,_,_,_,_,_,pw,gw,gt,tot,od,ph,hr⟩ := L.group_order
  have headLo := L.packet_before_public
  unfold CubeHeaderInstall.Inputs.packetBase at headLo
  have keep (x : ℕ) (below : x < L.records) (ct : x ≠ (pub 0).val+13)
      (src : x ∈ source scanner L.powerBase L.n) (pubCt : x ≠ (pub 0).val+46) :
      final x = m x :=
    L.padding_word pub emit shared primaryFrame records arena routed f id written returned below ct (Or.inl ⟨src,pubCt⟩)
  have fixed (k : ℕ) (hk : k=0 ∨ k∈fixedFields) : final ((pub 0).val+k) = m ((pub 0).val+k) := by
    obtain ⟨src,ct46,ct13⟩ := primary_padding_read (scanner:=scanner) (power:=L.powerBase) (n:=L.n) hk
    have under : k < 112 := by rcases hk with rfl | h; decide; simp [fixedFields] at h; omega
    exact keep _ (by omega) ct13 src ct46
  have secondary (j : ℕ) (hj : j < 13) : final (L.header.header+j) = m (L.header.header+j) := by
    apply keep _ (by omega) (by omega) _ (by omega)
    exact Or.inr (Or.inl (Or.inl (Or.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩)))
  have power : final (L.powerBase+axis.val) = m (L.powerBase+axis.val) := by
    have ix := axis.isLt
    apply keep _ (by omega) (by omega) _ (by omega)
    exact Or.inr (Or.inl (Or.inr ⟨Nat.le_add_right ..,by change L.powerBase+axis.val < L.powerBase+L.n+1; omega⟩))
  constructor
  · have h : final ((pub 0).val) = m ((pub 0).val) := by simpa only [Nat.add_zero] using fixed 0 (Or.inl rfl)
    exact (congrArg Fin.val h).trans pre.core
  · intro j hj
    have h : final ((pub 0).val+31+j.val) = m ((pub 0).val+31+j.val) := by
      simpa only [Nat.add_assoc] using fixed (31+j.val) (Or.inr hj)
    exact h.trans (pre.extended j hj)
  · exact pre.literal
  · have h := secondary 5 (by decide)
    rw [← header] at h
    exact (congrArg Fin.val h).trans pre.axisWord
  · obtain ⟨dst,old,hs⟩ := pre.secondary
    refine ⟨dst,old,fun j hj => ?_⟩
    have read := hs j hj
    have keepH := secondary j (by simp at hj; omega)
    rw [← header] at keepH
    exact (congrArg Fin.val keepH).trans read
  · obtain ⟨input,h⟩ := pre.power
    exact ⟨input,(congrArg Fin.val power).trans h⟩

end RoutingISA.CubeArena

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator Routing

/-- Each genuine complete native return preserves the original public prefix.
All safety and capacity premises come from the common prepared table. -/
theorem SharedRoutePrepared.before_records {R r t d link inner n w : ℕ} {Edge : Type}
    {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool} {ext : Exterior R r link → Bool}
    {L : WireLayout (R+1) r link} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {owner : ℕ → Fin (R+1)} {origin stride : ℕ} {tab : TableLayout} {row : ℕ → TableRow}
    {pub : Fin (R+1) → Arg → Word w} {before : Fin (R+1) → Memory w} {dst ib hb sb : Fin (R+1) → ℕ}
    {guess : Fin (R+1) → ℕ → Bool}
    (h : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (u : Fin (R+1)) {mac : TeamOpcode.Macros w 8} {s : Bank w}
    (z : Returns route (pub u) mac s (before u)) (a : ℕ) (ha : a < tab.records) :
    z.val.2.2 a = before u a :=
  CubeArena.route_before_records tab row (pub u) mac s (before u) h.allocated h.ordered h.rowFit
    (h.base u) (h.fields u) (h.records u) _ (h.frame u) (h.fit u) h.teams (h.capacity u) (h.written u).route z ha

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockArguments
section
/-! # Finite argument and probe charges at every actual preparing return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

private theorem constantField_slots (f : Word 8) (xs : List ℕ) : (Constants.atField f xs).unitCostPath=true := by
  have literal (bs : List Bool) : (Constants.literal bs).unitCostPath=true := by
    induction bs with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [Constants.literal,Code.unitCostPath,ih]
  have words : (Constants.emitWords xs).unitCostPath=true := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [Constants.emitWords,Constants.emitWord,Code.unitCostPath,literal,ih,Bool.and_self]
  change (true && (true && (Constants.emitWords xs).unitCostPath))=true
  rw [words]; rfl

/-- Installing the fixed cube lookup table uses its static number of
instructions, even before making any assertion about the data words. -/
theorem constants_charge {w n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r m es t mt}
    (run : Runs pub mac (CubeConstants.install id) r m es t mt) :
    traceCost es ≤ (CubeConstants.install id).slots :=
  run.cost_le_slots (by simp only [CubeConstants.install,Code.block,Code.unitCostPath,constantField_slots,Bool.and_self])

open CellPacket.Supplement.Batch CellDispatch CompactMachine CellSparse

/-- The probes budgeted for the *next* private call directory is already
controlled by the physical argument lengths in this return, even when
a later private call rejects. This is the bound required before the
private histories are enumerated. -/
theorem preparedDirectory_charge {w count table controls n : ℕ} {Site : Type}
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (owned : ℕ → Owned Site) (cells : ℕ → CellInput) (frame : (pub 0).val+92 < 2^w)
    (pointer : readings m ((pub 0).val+92)+11 < 2^w)
    (width : readings m ((pub 0).val+30)=w) (len : readings m ((pub 0).val+90)=count)
    (base : readings m ((pub 0).val+89)=table) (ctrl : readings m (readings m ((pub 0).val+92)+11)=controls)
    (taskFit : table+7*count ≤ 2^w) (controlFit : controls+4*count ≤ 2^w)
    (init : ∀ i < count, Initial (owned i) table controls i m)
    (alloc : Allocation (pub 0).val table controls count w owned) :
    let rows := fun i => (owned i).typed
    let patched := written m (fun i => (owned i).cell) count
    let f := Frame.ofMemory pub patched
    TypedBatch.PlacedRows pub patched rows count n cells → TypedBatch.ControlLayout pub patched rows count →
    ∀ {es t mt}, Runs pub mac prepareArguments s m es t mt →
      traceCost es+privateDirectoryTicks pub mt ≤ nativeCharge owned f mt count := by
  intro rows patched f placed control es t mt run
  obtain ⟨fs,u,first,cost,_,_⟩ := prepareArguments_run (pub:=pub) (mac:=mac) s m owned frame pointer width len base ctrl
    taskFit controlFit init alloc
  obtain ⟨events,_,image⟩ := run.unique_of_deterministic (by decide) first
  subst mt
  rw [events]
  have burst := placed.total_burst_le alloc.typed (fun i hi => (init i hi).typedRoom.2) control
  have survives := control.survives.1
  unfold privateDirectoryTicks
  change traceCost fs + (17+7*(Frame.ofMemory pub (TypedBatch.written patched rows count)).count+
    4*((Frame.ofMemory pub (TypedBatch.written patched rows count)).ownedRows _ 0
      (Frame.ofMemory pub (TypedBatch.written patched rows count)).count).length+
    (_ : List ℕ).sum) ≤ _
  rw [survives]
  exact Nat.add_le_add cost (Nat.add_le_add_left burst _)

/-- The preparing windows contain all public bundle and task directory
instructions, local cube work, reports and subsequent private probes. -/
theorem argument_window {w p d X R params expWidth global localCount units prep reports
    fixed owned pad host bundle controls taskDir bundles cables F U : ℕ}
    (cube : owned+pad+host ≤ 82*cables+F*U)
    (bundleCap : bundle ≤ Packing.BundleDirectory.setup.slots+16*global+30*bundles+1)
    (controlsCap : controls ≤ CellControlRows.setup.slots+global*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots)
    (tasksCap : taskDir ≤ TypedTaskBuilder.setup.slots+global*(TypedTaskBuilder.body.slots+1)+2)
    (globalFit : global ≤ 2^p) (localFit : localCount ≤ global)
    (unitFit : units ≤ 2*(w+1)*(2^p+2^d)+18*(w+1)*X+3*X+2*(1000000*X/256)+R*(params*expWidth))
    (preparing : prep ≤ 64+11*global+100*localCount+308*units)
    (report : reports ≤ 54+79*localCount+105*2^p+516*X+131*(R*(params*expWidth))) :
    fixed+owned+pad+host+bundle+controls+reports+taskDir+prep ≤
      fixed+argumentDirectory global bundles+(82*cables+F*U)+cellWork w (2^p+2^d) (R*(params*expWidth)) X := by
  have cell := signed_cell_charge globalFit localFit unitFit preparing report
  unfold argumentDirectory cellWork
  omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockSparseCalls
section
/-! # Native argument and directory charges after sparse exterior encoding

The supplemental descriptor writer executes first. The exterior encoder reads
its output and replaces the external pointer and length of each owned task.
The last initializer reads these replacements and publishes the actual bursts
in the private directory. The charge applies at the end of initialization,
including paths whose subsequent private calls reject.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CompactMachine CellSparse Finset

/-- The typed entry's instruction count plus the private directory traversals
and reads of the published packed arguments. -/
def typedDirectoryTicks {w : ℕ} (tasks : ℕ → TypedBatch.Task) (f : Frame) (mt : Memory w) (count : ℕ) :=
  TypedBatch.loadDirectory.slots+TypedBatch.setup.slots+
    (∑ i ∈ range count, TypedBatch.rowCharge (fun j => (tasks j).cell.cost w) i)+1+
    (17+7*f.count+4*(f.ownedRows mt 0 f.count).length+∑ i ∈ range count, ((tasks i).cell.burst w).length)

/-- At any return from the physical typed entry the cost of its event stream
and the probe lengths in its resulting directory are bounded together. -/
theorem typedDirectory_charge {w table count n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} {tasks : ℕ → TypedBatch.Task} {cells : ℕ → CellInput}
    (input : TypedDirectoryInput pub m table count n tasks cells) (run : Runs pub mac TypedBatch.entry s m es t mt) :
    traceCost es+privateDirectoryTicks pub mt ≤ typedDirectoryTicks tasks (Frame.ofMemory pub m) mt count := by
  obtain ⟨fs,u,first,cost,_⟩ := TypedBatch.entry_run pub mac s m tasks input.frame input.width input.base input.length
    input.space input.allocated input.stored input.room
  obtain ⟨events,_,image⟩ := run.unique_of_deterministic (by decide) first
  subst mt
  rw [events]
  have burst := input.placed.total_burst_le input.allocated (fun i hi => (input.room i hi).2) input.control
  unfold privateDirectoryTicks typedDirectoryTicks
  simp only [input.control.survives.1]
  exact Nat.add_le_add cost (Nat.add_le_add_left burst _)

open CellPacket.Supplement.Batch

/-- The instruction allowance of the consecutive supplemental and sparse passes,
plus the typed and private argument-directory charge on their real output. -/
def sparseCallTicks {w : ℕ} (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned)
    (tasks : ℕ → TypedBatch.Task) (f : Frame) (mt : Memory w) (count : ℕ) :=
  (17+62*count)+(SparseExterior.setup.slots+(∑ i ∈ range l.count, (owned i).charge w)+1)+
    typedDirectoryTicks tasks f mt count

/-- The actual compressed initializer charge is the supplemental native
charge for those rewritten placements together with the exterior pass. -/
theorem sparseCallTicks_eq_nativeCharge {w : ℕ} {Site : Type} (l : SparseExterior.Layout)
    (os : ℕ → SparseExterior.Owned) (source : ℕ → Owned Site) (f : Frame) (mt : Memory w) (count : ℕ) :
    sparseCallTicks l os (fun i => (os i).typed l (source i).typed) f mt count =
      nativeCharge (fun i => (os i).supplemental l (source i)) f mt count+
      (SparseExterior.setup.slots+(∑ i ∈ range l.count, (os i).charge w)+1) := by
  dsimp only [sparseCallTicks,typedDirectoryTicks,nativeCharge,SparseExterior.Owned.supplemental_typed]
  omega

/-- Replay the three native programs in their actual order. The sparse pass
reads the descriptor-writer output and the typed initializer uses the rewritten
task table in the exterior writer's precise memory image. -/
theorem sparse_preparedDirectory_charge {w table controls count n : ℕ} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s m es t mt} (merge : ℕ → CellPacket.Supplement.Batch.Cell)
    (frame : (pub 0).val+92 < 2^w) (pointer : readings m ((pub 0).val+92)+11 < 2^w)
    (len : readings m ((pub 0).val+90)=count) (base : readings m ((pub 0).val+89)=table)
    (ctrl : readings m (readings m ((pub 0).val+92)+11)=controls) (space : table+7*count ≤ 2^w)
    (controlSpace : controls+4*count ≤ 2^w)
    (source : ∀ i < count, Stored (merge i) table controls i m ∧ Room (merge i) w)
    (apart : ∀ i < count, ∀ j < i, ∀ a ∈ (merge i).sources table controls i, (merge j).Outside a)
    (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned) (tasks : ℕ → TypedBatch.Task)
    (cells : ℕ → CellInput) (fp : (pub 0).val=l.frame) (header : l.control+36 < 2^w) :
    let patched := written m merge count
    l.Loaded (readings patched) → (∀ i < l.count, (owned i).Initial l i patched) →
    (∀ i < l.count, ∀ j < i, ∀ a, (owned i).Source l i a → (owned j).Outside l j a) →
    ∀ (compressed : Memory w), readings compressed=SparseExterior.written l owned (readings patched) l.count →
      TypedDirectoryInput pub compressed table count n tasks cells →
      Runs pub mac (.block [entry,SparseExterior.prepare,TypedBatch.entry]) s m es t mt →
      traceCost es+privateDirectoryTicks pub mt ≤ sparseCallTicks l owned tasks (Frame.ofMemory pub compressed) mt count := by
  intro patched loaded initial safe compressed image typed run
  obtain ⟨xs,u,first,cx,_,_⟩ := entry_run (pub:=pub) (mac:=mac) s m merge frame pointer len base ctrl
    space controlSpace source apart
  obtain ⟨ys,v,mv,second,cy,updated,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) u patched l owned fp loaded
    (fp ▸ frame) header initial safe
  have actual : mv=compressed := funext fun a => Fin.ext (congrFun (updated.trans image.symm) a)
  subst mv
  obtain ⟨zs,z,last,_,_⟩ := TypedBatch.entry_run pub mac v compressed tasks typed.frame typed.width typed.base typed.length
    typed.space typed.allocated typed.stored typed.room
  have ct := typedDirectory_charge typed last
  have all := first.seq (second.seq last)
  obtain ⟨events,_,out⟩ := run.unique_of_deterministic (by decide) all
  rw [events,out]
  simp only [Transmission.cost_append,sparseCallTicks]
  omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorProgramCharge
section
/-! # The signed cell clock on the native sparse call and report programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open BorderVNP.Cube Cube.Physical Cube.TeamRowClock Crossing Packing.CellAddresses Packing.Directory
open CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacketGeometry
open DiagonalTallyCellReports Diagonal.ExternalSew.Fragments VPVNP.BurstRAM

/-- Identify the native compact task ordinals with the global cells selected by
the actual group-schedule owner words. -/
noncomputable def programOrder {C : ℕ} (l : CellControlRows.Layout) (mem : ℕ → ℕ)
    (owner : Fin C → ℕ) (team : ℕ) (cellCount : l.cells=C) (teamId : l.team=team)
    (owners : ∀ c : Fin C, l.owner mem c.val=owner c) :
    Fin (l.before mem l.cells) ≃ {c : Fin C // owner c=team} :=
  (TypedTaskBuilder.ownedOrder l.toLayout mem).symm.trans ((finCongr cellCount).subtypeEquiv
    (fun c => by change l.owner mem c.val=l.team ↔ owner (Fin.cast cellCount c)=team
                 rw [←owners,teamId]; rfl))

/-- The numeric ordinal used by the exterior encoder and the report scan is the
global cell returned by the seven-word row producer. -/
theorem programOrder_val {C : ℕ} (l : CellControlRows.Layout) (mem : ℕ → ℕ)
    (owner : Fin C → ℕ) (team : ℕ) (cellCount : l.cells=C) (teamId : l.team=team)
    (owners : ∀ c : Fin C, l.owner mem c.val=owner c) (i : Fin (l.before mem l.cells)) :
    ((programOrder l mem owner team cellCount teamId owners i).val).val =
      TypedTaskBuilder.globalCell l.toLayout mem i.val := by
  rw [TypedTaskBuilder.globalCell,dite_eq_left i.isLt]
  rfl

/-- Bound the three native argument passes, the probes of their published bursts,
and report preparation in the true compact cell order. All encoded and expanded
loads are charged to the crossing ends, installed deliveries and original power slots. -/
theorem programCharge_le {Site E I A P : Type} [Fintype A] [Fintype P]
    {s dim blocks b K h z ne np nc : ℕ} {bits : P → ℕ}
    {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
    {D : LengthDeclaration dim g.groups} {label : Fin g.cells → Label (dim+1) g.groups}
    {recv : A → Fin g.cells} {incoming : A → ℕ}
    (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (X w description : ℕ) (hw : 0 < w) (positive : 1 ≤ description)
    (pass : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256)
    (N : Network z P bits) (host : N.Site → Fin g.cells) (edgeID : N.Edge ↪ Fin ne)
    (portID : P ↪ Fin np) (ord : N.CrossingEdge host ≃ Fin nc)
    (cables : HostScatter.Layout) (bank supplied : ℕ → ℕ) (rows : List Row) (data : ℕ → ℕ → Bool)
    (rect : CableRows N host edgeID portID cables bank)
    (installed : RowLocations rows (Fin.val : Fin g.cells → ℕ) recv incoming)
    (cap : ∀ pair, load (cablePair ord (crossSrc N host) (crossDst N host) label)
      (crossWidth N host ∘ ord.symm) pair ≤ blocks*(h*b))
    (l : CellControlRows.Layout) (mem : ℕ → ℕ) (sl : Layout) (cells : ℕ → Owned)
    (places : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (cellCount : l.cells=g.cells) (teamId : l.team=team.val) (rowCount : sl.count=l.before mem l.cells)
    (source : ∀ c : Fin g.cells, assigned (teams.owners+(label c D.1).val)=team.val → (cells c.val).field.spans=spans (stream cables bank supplied rows) data c.val)
    (ordered : ∀ c : Fin g.cells, assigned (teams.owners+(label c D.1).val)=team.val → Ordered (cells c.val).field.width 0 (cells c.val).field.spans)
    (width : ∀ c : Fin g.cells, assigned (teams.owners+(label c D.1).val)=team.val → (cells c.val).field.width<2^w)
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
    (pub : Arg → Word w) (m mt : Memory w) (frameCount : (CellDispatch.Frame.ofMemory pub m).count=g.cells)
    (stored : ∀ i < l.before mem l.cells, (supplementalRow l mem sl cells places geom extra i).typed.cell.Stored m)
    (body : ∀ c < l.cells, l.owner mem c=l.team → ∀ j,
      (places c).headerWidth+(boxBody ((places c).factors j)).length ≤ description)
    (R H B : ℕ) (q : ReportCursor) (base : ℕ) (reportMem : ℕ → ℕ) :
    let owner := fun c : Fin g.cells => assigned (teams.owners+(label c D.1).val)
    ∀ owners : ∀ c : Fin g.cells, l.owner mem c.val=owner c,
    let order := programOrder l mem owner team.val cellCount teamId owners
    let reportRows := List.ofFn (fun i => r (order i).val)
    let os := fun i => cells (TypedTaskBuilder.globalCell l.toLayout mem i)
    let tasks := fun i => (supplementalRow l mem sl cells places geom extra i).typed
    (∀ c, owner c=team.val → extra c.val=bindingRows (r c).bundles (cursor c)) →
    (∀ c, owner c=team.val → bundleInputs w rl description (r c).bundles (cursor c) (bundleBase c) (memory c)) →
    (((c : {c : Fin g.cells // owner c=team.val}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) →
    cellInputs w description reportRows q base reportMem →
    Evaluator.ScheduleClock.sparseCallTicks sl os tasks (CellDispatch.Frame.ofMemory pub m) mt (l.before mem l.cells)+
      (prepareSetup.slots+cellTicks reportRows q+(writeFrame 32 60 61 35).slots) ≤
      5000*((w+1)*(2^p+2^d))+700000000*((w+1)*X)+500*(R*(H*B)) := by
  intro owner owners order reportRows os tasks bindings bundleInput original reportInput
  let field (c : Fin g.cells) := (cells c.val).field
  let volume := 2*(1000000*X/256)+X
  let limit := assignedSum owner team.val (fun c => (field c).prefix.length)
  have spansEq (c : Fin g.cells) (hc : owner c=team.val) : (field c).spans = _ := source c hc
  have active : assignedSum owner team.val (fun c => activeWidth (field c).spans) ≤ volume := by
    apply le_trans _ (active_load N host edgeID portID ord cables bank supplied rows data rect installed schedule image team X pass cap)
    rw [TypedBatch.assigned_eq_sum,TypedBatch.assigned_eq_sum]
    exact Finset.sum_le_sum fun c hc => (congrArg activeWidth (spansEq c (Finset.mem_filter.mp hc).2)).le
  have pos (c : Fin g.cells) (hc : owner c=team.val) (s : Span) (hs : s ∈ (field c).spans) : 0 < s.bits.length :=
    stream_positive cables bank supplied rows data c.val s (spansEq c hc ▸ hs)
  have prefixBound := team_prefix owner team.val w volume field ordered width pos active
  obtain ⟨publicWords,_⟩ := TypedBatch.real_geometry_counts_of_footprint T site arg fields places shape pf df owner team.val
  have tails : assignedSum owner team.val (fun c => (field c).tail.length) ≤ 2^p+R*(H*B) := by
    change assignedSum owner team.val (fun c => (cells c.val).field.tail.length) ≤ _
    apply le_trans _ (team_tails owner team.val order rl r (fun c => places c.val) rc digits publicWords original)
    rw [TypedBatch.assigned_eq_sum,TypedBatch.assigned_eq_sum]
    exact Finset.sum_le_sum fun c hc => (tail c (Finset.mem_filter.mp hc).2).le
  have rowFields (i : Fin (l.before mem l.cells)) : (os i.val).field=field (order i).val := by
    dsimp only [os,field]
    rw [programOrder_val l mem owner team.val cellCount teamId owners i]
  have compression := team_prepare owner team.val w volume (2^p+R*(H*B)) order field os rowFields pos active tails
  have native := prepared_nativeCharge_le schedule image team X w description hw positive pass l mem sl cells places geom
    extra cellCount teamId T site arg fields shape p d pf df rl r cursor bundleBase memory rc digits tail hidden bundles
    (CellDispatch.Frame.ofMemory pub m) m mt stored body limit R H B owners le_rfl bindings bundleInput original
  rw [frameCount] at native
  have incomingLoad := (assigned_input_bounds schedule image team X pass).1
  have reports := occurrence_charge owner team.val w description X positive order rl r recv incoming incomingLoad bundles
    (fun c => places c.val) publicWords rc digits R H B original q base reportMem reportInput
  have charged := Evaluator.sparse_cell_charge (by omega : g.cells≤2^p)
    ((l.before_le mem l.cells).trans_eq cellCount) prefixBound le_rfl native compression reports
  have actual : tasks = fun i => (os i).typed sl (Supplement.Batch.produced l mem places geom extra i).typed := rfl
  rw [actual,Evaluator.ScheduleClock.sparseCallTicks_eq_nativeCharge sl os (Supplement.Batch.produced l mem places geom extra),
    rowCount]
  exact charged

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowGroupFields
section
/-! # Reading all three group-scheduling frames after the actual declaration bootstrap -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally CubeHeaderInstall


/-- The three real frame loads see the installed cube dimensions, selected coordinate and power,
physical address literals, initial team count and exterior-budget word. The cell count is the
value published by the geometry prefix, preserved through its label and declaration passes. -/
theorem groupFields_of_decoded {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    (bits : List Bool) (selected m : Memory w) (regs : Bank w)
    (decl : Broadcast a.n a.header.d a.header.cap) (r X : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits selected)
    (decoded : DecodedRows a (readings pub) f.dst decl (readings selected) (.ofWords regs m))
    (axis : readCode (a.n+1) decl.1 < a.n+1) (base : (pub 0).val+112 ≤ a.header.header)
    (extent : f.dst+bits.length ≤ a.header.header) (count : readings selected ((pub 0).val+11) = a.cells)
    (teams : f.teams = r+1) (budget : (old 0).val = X) (high : a.stop < 2^w) :
    let frame := (pub 0).val
    let l := weightLayout a frame (readCode (a.n+1) decl.1)
    let t := teamLayout a r
    l.Fields (readings m) ∧ t.Frame frame (readings m) ∧
      (⟨r+1,X,a.teamTotals⟩ : TeamBudget.Layout).Fields frame (readings m) := by
  intro frame l t
  obtain ⟨image,loaded,_,claimed,chosen,_,_⟩ := decoded
  change readings m = powerHeaderImage a f.dst (readings selected) at image
  have atBoot := pins.powerHeader a image base extent
  have order := label_arena_order a
  have source := a.source_order
  have apart := a.separated
  have group : a.groupWeights ≤ a.teamTotals ∧ a.teamTotals ≤ a.ownerBase := ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
  have numeric (k v : ℕ) (hk : a.operand k = some v) (hv : v ≤ a.stop) : readings m (frame+k) = v :=
    atBoot.arenaOperand a old fresh profile gates outputs width off ell hk (hv.trans_lt high)
  have pubBase := numeric 48 a.publicBase rfl (by omega)
  have demand := numeric 51 a.demands rfl (by omega)
  have alphabet := numeric 56 a.alphabet rfl (by omega)
  have weights := numeric 75 a.groupWeights rfl (by omega)
  have totals := numeric 76 a.teamTotals rfl (by omega)
  have owners := numeric 77 a.ownerBase rfl (by omega)
  have size : readings m (frame+11) = a.cells := by
    rw [image]
    unfold powerHeaderImage
    rw [headerImage_outside _ _ _ _ _ _ (.inl (show frame+11 < a.header.header by dsimp only [frame]; omega))]
    simp only [CubePowers.image,show ¬ a.powerBase ≤ frame+11 by dsimp only [frame]; omega,false_and,ite_false]
    exact count
  have num := numeric 74 a.header.d rfl (by have := source.2.2; omega)
  have rows : readings m (a.header.header+6) = a.header.volume a.n (selectorWidth a.n a.K a.h) := by
    rw [image,powerHeaderImage,headerImage_field _ _ _ _ _ _ (by decide) (by decide)]
    rfl
  have nr : readings m (frame+1) = r+1 := atBoot.teams.trans teams
  exact ⟨⟨loaded.d,loaded.axes,loaded.header,weights,size,pubBase,demand,loaded.power,alphabet,
    loaded.bc,chosen,claimed,rows,loaded.blocks,loaded.powers _ (Nat.le_of_lt_succ axis)⟩,
    ⟨nr,num,weights,totals,owners⟩,⟨nr,(atBoot.budgetWord a old fresh profile gates outputs width off ell).trans budget,totals⟩⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowGroupCheckedFrame
section
/-! # Constructing the actual frame for the seventh public scheduling instruction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally CubeHeaderInstall
open TeamContraction.JointHeader Finset

/-- The computed histogram, greedy team assignment and capacity guard all start
from the physical header and the fixed arena. The word bounds concern the real
aggregate histogram and exterior volume. -/
theorem checkedFrame_of_decoded {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    (bits : List Bool) (selected m : Memory w) (regs : Bank w)
    (decl : Broadcast a.n a.header.d a.header.cap) (r X : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits selected)
    (decoded : DecodedRows a (readings pub) f.dst decl (readings selected) (.ofWords regs m))
    (axis : readCode (a.n+1) decl.1 < a.n+1) (axes : a.header.a = a.n+1)
    (primary : (pub 0).val+112 ≤ a.header.header) (extent : f.dst+bits.length ≤ a.header.header)
    (count : readings selected ((pub 0).val+11) = a.cells)
    (teams : f.teams = r+1) (reserved : a.teams = r+1) (budget : (old 0).val = X)
    (alpha : 0 < a.header.d) (high : a.stop < 2^w) (million : 1000000 < 2^w)
    (scaled : 1000000*X*(r+1) < 2^w) :
    let frame := (pub 0).val
    let l := weightLayout a frame (readCode (a.n+1) decl.1)
    (∑ i ∈ range a.header.d, l.weight (readings m) i) < 2^w →
      GroupWeights.CheckedFrame l (teamLayout a r) (readings m) w X := by
  intro frame l mass
  obtain ⟨hist,assign,guard⟩ := groupFields_of_decoded pub f a old fresh profile gates outputs width off ell
    bits selected m regs decl r X pins decoded axis primary extent count teams budget high
  have fit := weightFits_of_arena a w frame _ (readings m) axes alpha axis high mass
  have room := weightSetup_of_arena a w frame _ (readings m) primary axis high million fit
  have cap := budgetFits_of_arena a w frame r X reserved primary high million scaled
  have frameBound : frame+77 < 2^w := by
    have header := header_le_publicBase a
    have before := a.separated
    dsimp only [frame] at *
    omega
  refine ⟨hist,room,fit,teamAllocated_of_arena a w r reserved high,frameBound,assign,rfl,rfl,?_,guard,cap,?_⟩
  · intro k hk i _
    simp at hk
    exact (groupFrame_ne a frame primary k (by omega)).1 i
  · intro k hk
    simp at hk
    obtain ⟨one,two,three⟩ := groupFrame_ne a frame primary k (by omega)
    exact ⟨fun i _ => one i,fun j => two j.val,fun i _ => three i⟩

/-- From the actual return of the label and interval passes, execute the fitted powers
and declaration programs and recover the checked scheduling frame on their exact image.
The declaration needs only its intrinsic binary range checks here. -/
theorem checkedFrame_of_pins {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (selected : Memory w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap)
    (r X : ℕ) :
    let frame := (pub 0).val
    let l := weightLayout a frame (readCode (a.n+1) decl.1)
    let input := powerHeaderImage a f.dst (readings selected)
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    BootPins pub f (jointFields (a.extension old) fresh G.length gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw selected → a.header = physical →
    frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header → readings selected (frame+11) = a.cells →
    f.teams = r+1 → a.teams = r+1 → (old 0).val = X → 0 < a.header.d → 0 < a.header.blocks →
    0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w → 1000000 < 2^w → 1000000*X*(r+1) < 2^w →
    declarationInRange decl → (∑ i ∈ range a.header.d, l.weight input i) < 2^w →
    GroupWeights.CheckedFrame l (teamLayout a r) input w X := by
  intro frame l input raw physical pins eq primary extent count teams reserved budget alpha blocks stride high million scaled valid mass
  have check := publicBoot_pinned a old fresh gates outputs width off ell mac reg G claims pad decl
    pins eq primary extent alpha blocks stride high
  obtain ⟨_,out,m,_,_,decoded⟩ := check.complete valid
  have image : readings m = input := decoded.1
  rw [← image] at mass ⊢
  exact checkedFrame_of_decoded pub f a old fresh G.length gates outputs width off ell raw selected m out decl
    r X pins decoded valid.1 (congrArg Inputs.a eq) primary extent count teams reserved budget alpha high million scaled mass

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockArgumentVisits
section
/-! # Chronological clock of the arguments stage after report emission

The sparse public directory, owned task producer, and three consecutive
argument writers run on successive physical memories. Their combined
charge also includes the word lengths published for the following private
calls, whether or not those calls eventually succeed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CellSparse CompactMachine


variable {w : ℕ}

/-- The two consecutive public array layouts read by the fragment emitter
and stable bucket after the reports have been placed. -/
structure FragmentDirectoryInput (pub : Arg → Word w) (m : Memory w) where
  /-- The three input scans and their common output bank. -/
  layout : FragmentRows.Layout
  /-- The stable per-cell bucketing arrays. -/
  bucket : FragmentBucket.Layout
  /-- Address of the indirect scalar control table. -/
  control : ℕ
  /-- Actual frame words consumed by the emitter. -/
  loaded : layout=FragmentRows.Layout.fromFrame (readings pub 0) (readings m)
  /-- All source intervals and quadruple destinations fit. -/
  fit : layout.Fits w (readings m)
  /-- The stable sort reads the emitter's output base. -/
  base : bucket.quads=layout.quads
  /-- Its row count is precisely the number of emitted quadruples. -/
  rows : bucket.rows=(layout.stream (readings m)).length
  /-- Both programs use the same number of cell bins. -/
  cells : bucket.cells=layout.cells
  /-- The occupied sort inputs and output bins are disjoint. -/
  room : bucket.Fits w
  /-- The stable sort's inputs are loaded from the post-emission memory. -/
  header : bucket.Header (readings pub 0) control (layout.image (readings m))
  /-- The frame operand for the indirect control address fits. -/
  frame : readings pub 0+92 < 2^w
  /-- Every scalar input to the bucket pass fits. -/
  controlRoom : control+33 < 2^w

/-- Source rows and physical reservations for the supplemental, exterior
and typed passes. The compressed word memory is their intermediate native
image, before the last initializer. -/
structure SparseCallInput (pub : Arg → Word w) (m : Memory w) where
  /-- Seven-word task table. -/
  table : ℕ
  /-- Four-word supplemental controls. -/
  controls : ℕ
  /-- Number of tasks owned by this processor. -/
  count : ℕ
  /-- Input length determining the private burst cap. -/
  n : ℕ
  /-- The supplemental section of each compact row. -/
  merge : ℕ → CellPacket.Supplement.Batch.Cell
  /-- Addressable root frame and indirect supplemental pointer. -/
  frame : (pub 0).val+92 < 2^w
  /-- Indirect control row pointer fits. -/
  pointer : readings m ((pub 0).val+92)+11 < 2^w
  /-- The compact task count comes from the published owner scan. -/
  length : readings m ((pub 0).val+90)=count
  /-- The root frame addresses the original task table. -/
  base : readings m ((pub 0).val+89)=table
  /-- The indirect control table addresses the supplemental rows. -/
  indirect : readings m (readings m ((pub 0).val+92)+11)=controls
  /-- Seven words per owned task. -/
  taskRoom : table+7*count ≤ 2^w
  /-- Four control words per owned task. -/
  controlRoom : controls+4*count ≤ 2^w
  /-- The initial supplemental descriptor, sidecar counts and live sources. -/
  source : ∀ i < count, CellPacket.Supplement.Batch.Stored (merge i) table controls i m ∧
    CellPacket.Supplement.Batch.Room (merge i) w
  /-- Earlier supplemental writes preserve every later supplemental source. -/
  apart : ∀ i < count, ∀ j < i, ∀ a ∈ (merge i).sources table controls i, (merge j).Outside a
  /-- Address and length of the occupied sparse tables. -/
  layout : SparseExterior.Layout
  /-- Actual occupied spans and report tails. -/
  owned : ℕ → SparseExterior.Owned
  /-- The sparse writer shares the processor's root frame. -/
  root : (pub 0).val=layout.frame
  /-- Its last indirect scalar operand fits. -/
  header : layout.control+36 < 2^w
  /-- The real task and bucket pointers survive the preceding descriptor pass. -/
  loaded : layout.Loaded (readings (CellPacket.Supplement.Batch.written m merge count))
  /-- The addressed live bits, report tail and destinations satisfy the sparse writer. -/
  initial : ∀ i < layout.count, (owned i).Initial layout i (CellPacket.Supplement.Batch.written m merge count)
  /-- Earlier sparse writes preserve every later sparse source. -/
  independent : ∀ i < layout.count, ∀ j < i, ∀ a, (owned i).Source layout i a → (owned j).Outside layout j a
  /-- Real word memory after writing the encoded exterior and updating the pointers. -/
  compressed : Memory w
  /-- Exact native postimage of the two preceding passes. -/
  image : readings compressed=SparseExterior.written layout owned (readings (CellPacket.Supplement.Batch.written m merge count))
    layout.count
  /-- Typed task contents in the resulting physical memory. -/
  tasks : ℕ → TypedBatch.Task
  /-- Compact physical arguments named by the published call directory. -/
  cells : ℕ → CellInput
  /-- The final initializer reads these compacted sources and publishes their bursts. -/
  typed : TypedDirectoryInput pub compressed table count n tasks cells

abbrev fragmentProgram : Code := .seq FragmentRows.program FragmentBucket.program
abbrev sparseProgram : Code := .block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]

/-- The three successive native returns that comprise the actual arguments stage. -/
abbrev ArgumentVisits (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  Σ first : Returns fragmentProgram pub mac s m,
  Σ second : Returns TypedTaskBuilder.program pub mac first.val.2.1 first.val.2.2,
    Returns sparseProgram pub mac second.val.2.1 second.val.2.2

/-- Every actual return splits at the emitter/bucket and typed task producer boundaries. -/
noncomputable def argumentVisitsEquiv (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :
    ArgumentVisits pub mac s m ≃ Returns SignedPrep.arguments pub mac s m := by
  let a := [FragmentRows.program,FragmentBucket.program]
  let b := [TypedTaskBuilder.program,CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]
  exact (Equiv.sigmaCongrRight fun f : Returns fragmentProgram pub mac s m =>
    seqReturnEquiv TypedTaskBuilder.program sparseProgram pub mac f.val.2.1 f.val.2.2).trans
    ((seqReturnEquiv (.block a) (.block b) pub mac s m).trans
      (Equiv.subtypeEquivRight fun _ => (Runs.block_append_iff (a:=a) (b:=b) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).symm))

/-- Concatenation of the native events and the actual final bank and memory. -/
theorem argumentVisitsEquiv_val (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (v : ArgumentVisits pub mac s m) : (argumentVisitsEquiv pub mac s m v).val=
      (v.1.val.1++(v.2.1.val.1++v.2.2.val.1),v.2.2.val.2) := rfl

/-- The complete native argument return fits its three real loop allowances
and already pays for the private probes in its resulting call directory. -/
theorem arguments_source_charge {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m}
    (x : Returns SignedPrep.arguments pub mac s m) (fr : FragmentDirectoryInput pub m) :
    let parts := (argumentVisitsEquiv pub mac s m).symm x
    ∀ (b : TypedTaskBuilder.Layout), (pub 0).val=b.frame → b.Fields (readings parts.1.val.2.2) →
      b.Room (readings parts.1.val.2.2) w → ∀ src : SparseCallInput pub parts.2.1.val.2.2,
      traceCost x.val.1+privateDirectoryTicks pub x.val.2.2 ≤ fragmentDirectoryTicks fr.layout (readings m)+
        (TypedTaskBuilder.setup.slots+b.cells*(TypedTaskBuilder.body.slots+1)+2)+
        sparseCallTicks src.layout src.owned src.tasks (Frame.ofMemory pub src.compressed) x.val.2.2 src.count := by
  intro parts b fp fields room src
  have fragment := fragmentDirectory_return (fragmentDirectory_run pub mac s m fr.layout fr.bucket fr.control fr.loaded fr.fit
    fr.base fr.rows fr.cells fr.room fr.header fr.frame fr.controlRoom) parts.1.property
  have builder := bounded_cost parts.2.1.property (by decide) (TypedTaskBuilder.program_run pub mac parts.1.val.2.1
    parts.1.val.2.2 b fp fields room)
  have tail := sparse_preparedDirectory_charge src.merge src.frame src.pointer src.length src.base src.indirect src.taskRoom
    src.controlRoom src.source src.apart src.layout src.owned src.tasks src.cells src.root src.header src.loaded src.initial
    src.independent src.compressed src.image src.typed parts.2.2.property
  have same := argumentVisitsEquiv_val pub mac s m parts
  rw [show argumentVisitsEquiv pub mac s m parts=x from Equiv.apply_symm_apply ..] at same
  rw [same]
  simp only [Transmission.cost_append]
  omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepArguments
section
/-! # Realization of the complete sparse argument builder on physical data -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM ScheduleClock CellDispatch CompactMachine DiagonalTallyCellReports

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The supplemental splice, sparse exterior construction and typed serialization
all return on their actual chronological memory images. -/
theorem sparseCall_returns {s : Bank w} {m : Memory w} (src : SparseCallInput pub m) :
    Nonempty (Returns (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac s m) := by
  let patched := CellPacket.Supplement.Batch.written m src.merge src.count
  obtain ⟨xs,u,first,_,_,_⟩ := CellPacket.Supplement.Batch.entry_run (pub := pub) (mac := mac) s m src.merge
    src.frame src.pointer src.length src.base src.indirect src.taskRoom src.controlRoom src.source src.apart
  obtain ⟨ys,v,mv,second,_,updated,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) u patched
    src.layout src.owned src.root src.loaded (src.root ▸ src.frame) src.header src.initial src.independent
  have equal : mv=src.compressed := funext fun i => Fin.ext (congrFun (updated.trans src.image.symm) i)
  subst mv
  obtain ⟨zs,z,last,_,_⟩ := TypedBatch.entry_run pub mac v src.compressed src.tasks src.typed.frame src.typed.width
    src.typed.base src.typed.length src.typed.space src.typed.allocated src.typed.stored src.typed.room
  exact ⟨⟨(_,_,_),first.seq (second.seq last)⟩⟩

/-- Actual fitted public inputs of the argument writers, at the post-report memory.
The first phase publishes the bucket directory. The task builder reads from its
return and writes the pure published memory used by the three final stages. -/
structure ArgumentInput (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) where
  /-- The real sparse rows and stable bucket on the post-report memory. -/
  fragments : FragmentDirectoryInput pub m
  /-- The native seven-word task directory and arena addresses. -/
  tasks : TypedTaskBuilder.Layout
  frame : (pub 0).val=tasks.frame
  fields : ∀ x : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m, tasks.Fields (readings x.val.2.2)
  room : ∀ x : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m, tasks.Room (readings x.val.2.2) w
  /-- Supplemental and compressed task inputs on the published builder memory. -/
  sparse : ∀ x : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m, ∀ result : Memory w,
    readings result=tasks.published (readings x.val.2.2) → SparseCallInput pub result

/-- The native code, including the six sparse fragments, supplies the entire
serializer return from its actual numeric and memory conditions. -/
theorem arguments_returns {s : Bank w} {m : Memory w} (src : ArgumentInput pub mac s m) :
    Nonempty (Returns arguments pub mac s m) := by
  let fr := src.fragments
  obtain ⟨a,v,mv,ra,_,_⟩ := fragmentDirectory_run pub mac s m fr.layout fr.bucket fr.control fr.loaded fr.fit
    fr.base fr.rows fr.cells fr.room fr.header fr.frame fr.controlRoom
  let first : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m := ⟨(a,v,mv),ra⟩
  obtain ⟨b,z,mz,rb,_,im⟩ := TypedTaskBuilder.program_run pub mac v mv src.tasks src.frame (src.fields first) (src.room first)
  let second : Returns TypedTaskBuilder.program pub mac v mv := ⟨(b,z,mz),rb⟩
  obtain ⟨endRun⟩ := sparseCall_returns (s := z) (mac := mac) (src.sparse first mz im)
  exact ⟨argumentVisitsEquiv pub mac s m ⟨first,second,endRun⟩⟩

/-- On these physical allocations every report contributes exactly one preparation
return. The checked per-cell report fiber therefore needs no accepted-tail predicate. -/
noncomputable def fittedReportTailEquiv {s : Bank w} {m : Memory w} (d : Returns controls pub mac s m)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub d.val.2.2 cs q description)
    (fitted : ∀ rows : ReportAssignments cs, let r := assignedReportReturnEquiv seed mac d.val.2.1 rows
      ArgumentInput pub mac r.val.2.1 r.val.2.2) :
    LocalTail pub mac s m ≃ ReportAssignments cs :=
  allReportTailEquiv pub mac d seed fun rows => arguments_returns (fitted rows)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepJoint
section
/-! # The actual joint route inside the signed preparations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally


variable {dim b h K sym w : ℕ} (id : TableEntry dim b h K sym → ℕ)

noncomputable abbrev inputs := signedInputs id (TeamRows.ownedGroups dim b h K sym)

variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}

/-- At a valid fitted profile, erase its sole public return and separate the real
route from every subsequent local packet, report and private argument preparation. -/
noncomputable def fixedScheduleEquiv (p : Returns (schedule dim K h) pub mac s m)
    (empty : p.val.1.flatMap TeamRAM.Event.choices=[]) :
    (Σ r : Returns route pub mac p.val.2.1 p.val.2.2, Returns (inputs id) pub mac r.val.2.1 r.val.2.2) ≃
      Returns (prepared id) pub mac s m := by
  let go (v : Σ r : Returns route pub mac p.val.2.1 p.val.2.2, Returns (inputs id) pub mac r.val.2.1 r.val.2.2) :
      Returns (prepared id) pub mac s m :=
    ⟨(p.val.1++(v.1.val.1++v.2.val.1),v.2.val.2),
      (preparation_iff id pub mac).mpr (p.property.seq (v.1.property.seq v.2.property))⟩
  refine Equiv.ofBijective go ⟨?_,?_⟩
  · rintro ⟨r,z⟩ ⟨r',z'⟩ eq
    have same : (p.val.1++(r.val.1++z.val.1),z.val.2) = (p.val.1++(r'.val.1++z'.val.1),z'.val.2) :=
      congrArg Subtype.val eq
    obtain ⟨head,last⟩ := Prod.mk.inj same
    obtain ⟨rfl,h⟩ := cut pub mac r r' (List.append_cancel_left head)
    exact congrArg (Sigma.mk r) (Subtype.ext (Prod.ext h last))
  · rintro ⟨⟨es,z,mz⟩,run⟩
    obtain ⟨t,mt,a,rest,rfl,start,later⟩ := Runs.seq_iff.mp ((preparation_iff id pub mac).mp run)
    have same := congrArg Subtype.val (return_eq_of_empty pub mac (schedule_native ..) p ⟨(a,t,mt),start⟩ empty)
    change p.val = (a,t,mt) at same
    obtain ⟨u,mu,b,c,rfl,rt,localRun⟩ := Runs.seq_iff.mp later
    let routeReturn : Returns route pub mac p.val.2.1 p.val.2.2 :=
      ⟨(b,u,mu),by rw [same]; exact rt⟩
    let suffix : Returns (inputs id) pub mac routeReturn.val.2.1 routeReturn.val.2.2 := ⟨(c,z,mz),localRun⟩
    exact ⟨⟨routeReturn,suffix⟩,Subtype.ext (by change (p.val.1++(b++c),z,mz) = _; rw [same])⟩

/-- Reindex pointwise chosen routes and their continuations by one all-team
route family and one local continuation on each team's own post-route state. -/
def simultaneous {U : Type*} {Route : U → Type*} {Local : ∀ u, Route u → Type*} :
    ((u : U) → Σ r : Route u, Local u r) ≃ Σ r : (u : U) → Route u, (u : U) → Local u (r u) where
  toFun p := ⟨fun u => (p u).1,fun u => (p u).2⟩
  invFun p u := ⟨p.1 u,p.2 u⟩
  left_inv p := by funext u; rfl
  right_inv _ := rfl

variable {U : Type*} {pubs : U → Arg → Word w} {macs : U → TeamOpcode.Macros w 8}
    {banks : U → Bank w} {mems : U → Memory w}

/-- For each actually routed assignment, the remaining fibers contain exactly
the local owned-group and report paths on its physically realized memory. -/
noncomputable def jointRouteCut (publicRun : ∀ u, Returns (schedule dim K h) (pubs u) (macs u) (banks u) (mems u))
    (empty : ∀ u, (publicRun u).val.1.flatMap TeamRAM.Event.choices=[]) :
    ((u : U) → Returns (prepared id) (pubs u) (macs u) (banks u) (mems u)) ≃
      (Σ z : (u : U) → Returns route (pubs u) (macs u) (publicRun u).val.2.1 (publicRun u).val.2.2,
        (u : U) → Returns (inputs id) (pubs u) (macs u) (z u).val.2.1 (z u).val.2.2) :=
  (Equiv.piCongrRight fun u => (fixedScheduleEquiv id (publicRun u) (empty u)).symm).trans simultaneous

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveExteriorPrepare
section
/-! # The exterior and route cut on the original signed preparation program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Scatter Cube.Tally

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge) (L : WireLayout (R+1) r link)
variable (tab : TableLayout) (row : ℕ → TableRow) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
variable (guess : Fin (R+1) → ℕ → Bool) (g : SharedRows.Layout)
variable {axes groups blocks K h b symbols : ℕ} (decl : LengthDeclaration axes groups)
variable (fixed : Block (R+1)) (header : List Bool) (len : header.length = L.header)
variable (id : TableEntry axes b h K symbols → ℕ)

local notation "Input" => signedInputs id (TeamRows.ownedGroups axes b h K symbols)
local notation "Prepared" => prepareExpansion epochPlacement (scheduleGroups axes (selectorWidth axes K h)) Input
local notation "Domain" => HeaderExterior L header
set_option quotPrecheck false in
local notation "Raw" => {z : Symbols groups → List Bool // ∀ p, (z p).length = SharedRows.reserved blocks K h decl p}

/-- At a fixed source header, the complete joint signed preparation on every
physical exterior is equivalent to its shared row words and the remaining native
input builders on the unique routed exterior. All chronological branch and
post-route memory dependencies of the original signed program are retained. -/
noncomputable def exteriorPreparedEquiv {pin : Fin d → Bool} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {dst ib hb sb : Fin (R+1) → ℕ} {src : HeaderExterior L header → Fin (R+1) → ℕ → ℕ}
    {group : Fin groups → Fin (R+1)} {anchor : Fin (R+1)}
    (pub : Domain → Fin (R+1) → Arg → Word w) (mac : Domain → Fin (R+1) → TeamOpcode.Macros w 8)
    (bank : Domain → Fin (R+1) → Bank w) (mem : Domain → Fin (R+1) → Memory w)
    (schedule : ∀ x u, Returns (SignedPrep.schedule axes K h) (pub x u) (mac x u) (bank x u) (mem x u))
    (empty : ∀ x u, (schedule x u).val.1.flatMap TeamRAM.Event.choices = [])
    (initialized : ∀ x : Domain, SharedRoutePrepared G pin x.val L D pp lp owner origin stride tab row (pub x)
      (fun u => (schedule x u).val.2.2) dst ib hb sb guess)
    (copies : ∀ x : Domain, ReturnedHeaders G pin x.val L w)
    (emitted : ∀ x u, g.Emitted (src x u) (readings (schedule x u).val.2.2)) (fitted : ∀ x u, g.Fits w (src x u))
    (records : tab.records = g.records) (count : tab.count = g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length = g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : ∀ x, SymbolFrame g (src x anchor) blocks K h decl group) :
    let E := exteriorNativeRoutesEquiv G L tab row D pp lp guess g decl fixed header len pub mac
      (fun x u => (schedule x u).val.2.1) (fun x u => (schedule x u).val.2.2) initialized copies
      emitted fitted records count dataCount room frame
    (Σ x : Domain, ∀ u, Returns Prepared (pub x u) (mac x u) (bank x u) (mem x u)) ≃
      Σ z : Raw, let replay := E.symm z
        ∀ u, Returns Input (pub replay.1 u) (mac replay.1 u) (replay.2 u).val.2.1 (replay.2 u).val.2.2 := by
  intro E
  let routes (x : Domain) := ∀ u, Returns route (pub x u) (mac x u) (schedule x u).val.2.1 (schedule x u).val.2.2
  let rest (x : Domain) (z : routes x) := ∀ u, Returns Input (pub x u) (mac x u) (z u).val.2.1 (z u).val.2.2
  let cut := Equiv.sigmaCongrRight fun x : Domain => SignedPrep.jointRouteCut id (schedule x) (empty x)
  exact cut.trans ((Equiv.sigmaAssoc rest).symm.trans (Equiv.sigmaCongrLeft' E))

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedReaderImage
section
/-! # The chosen chart reader on the real signed post-tally memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {T r mult w pin : ℕ} (reader : ChosenReader chart (T+1) r mult w w pin)

local notation "par" => pairedTableParameters (k+1) s
local notation "J" => G.Entry ⊕ ι
local notation "query" => Board.Physical par pin w J
local notation "guess" => Guess (Fin par) reader.gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)
local notation "bits" => (par+2)*pin

/-- Derive the complete reader receipt from the original loaded gate literal,
the actual chronological pin-preparation return, the protected source reads,
and the native serializer's column sums. Specializing `tally` to the routed
path tally gives the formal monomial and gadget multiplicities directly. -/
noncomputable def readerImageOfPacketTally {sites t link inner length B : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (extension : Fin 81 → Word w)
    (W : Wiring T sites t bits link inner length Edge) (star : ℕ) (ext : Exterior T sites link → Bool)
    (row col : Fin bits → Bool) (f : BroadcastFrame) (off copied : ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (hdr : List Bool) (bank : Bank w) (boot out : Memory w)
    (selected : Pins.Return pub mac bank boot) (tape : selected.val.1.flatMap TeamRAM.Event.choices=List.ofFn row)
    (tally : Tally (Fin (T+1)) (Fin par) (Fin (Fintype.card J)) B) :
    let u := Fintype.card query
    let v := Fintype.card guess
    let start := l.entry w u v reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    let source := W.processorFields 0 col ext A.ibase A.hbase star
    let pins := W.pinLayout 0 A.ibase A.hbase star
    BootHeaderState source f ⟨off,copied,A.dense⟩ packet pub hdr bank boot →
    pub 20=word w start → (pub 0).val=A.frame → A.frame+30<2^w →
    pins.stride<2^w → sites*(W.program.length+t)<2^w → bits ≤ sites*(W.program.length+t) →
    Pins.LoopFits w pins → Pins.Separated pins →
    ReaderKept A packet.entry.length bits boot selected.val.2.2 out →
    A.ibase+bits ≤ l.tallyBits → A.hbase+bits ≤ l.tallyBits →
    A.dense+(6+3*reader.gates+u)*w ≤ l.tallyBits → l.endAddress w u v reader.gates < 2^w →
    (∀ c : Fin (par+Fintype.card J), ∀ j<w,
      out (l.tallyBits+(c.val*w+j)) = word w (((∑ a : Fin (T+1),DiagonalTallyRAM.tallyRow tally a c).testBit j).toNat)) →
      ReaderImage reader pub out row col tally.exponents (fun x ↦ ∑ a : Fin (T+1),tally.counts a (Fintype.equivFin J x)) := by
  intro u v start packet source pins loaded op frame fr stride total room fits sep kept rowRoom colRoom denseRoom endRoom sums
  have pklen : packet.entry.length = 6+3*reader.gates+u :=
    payload_length ..
  have small : readings pub 0+24<2^w := by change (pub 0).val+24<2^w; omega
  have pinSource := SignedTaskArena.lead_pin_words W col row ext A.ibase A.hbase star pub mac boot bank
    loaded.input loaded.frame.pins small stride total room fits sep selected tape
  have control := SignedTaskArena.reader_packet_after loaded op
    (fun k hk ↦ frame ▸ kept.control k (List.mem_cons_of_mem 0 hk)) (fun j hj ↦ kept.dense j hj)
  have addr := l.reader_layout (w:=w) (pin:=pin) (row:=A.ibase) (col:=A.hbase) (dense:=A.dense)
    (v:=v) (k:=reader.gates) gdim (by simpa only [pdim] using rowRoom) (by simpa only [pdim] using colRoom)
  rw [pdim] at addr
  refine ⟨l.valuation w,start,A.dense,A.ibase,A.hbase,l.tallyBits,extension,
    addr denseRoom endRoom,frame ▸ fr,pklen ▸ control.1,control.2,?_,?_,?_,?_⟩
  · intro j
    exact (kept.row j.val j.isLt).trans (pinSource.1 j)
  · intro j
    exact (kept.col j.val j.isLt).trans (pinSource.2 j)
  · intro i j
    have b := sums (Fin.castAdd (Fintype.card J) i) j.val j.isLt
    simpa only [Fin.val_castAdd,Nat.add_assoc,DiagonalTallyRAM.tallyRow_parameter,word,wordBit] using b
  · intro x j
    have b := sums (Fin.natAdd par (Fintype.equivFin J x)) j.val j.isLt
    simpa only [Fin.val_natAdd,Nat.add_assoc,DiagonalTallyRAM.tallyRow_gadget,word,wordBit] using b

/-- Specialization to the basic signed task extension. -/
noncomputable abbrev readerImageOfTally {sites t link inner length B : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (raw team subt : ℕ) (old : Fin 81 → Word w) :=
  readerImageOfPacketTally (sites := sites) (t := t) (link := link) (inner := inner) (length := length)
    (B := B) (Edge := Edge) reader l A pdim gdim (l.extension raw team subt old)

end Diagonal

end BorderVNP
end Computability
end OAI
end
end
end
