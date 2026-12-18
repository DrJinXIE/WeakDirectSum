module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G011
public import OAI.Grouped.G009
public import OAI.Grouped.G015
public import OAI.Compact.P025
public import OAI.Compact.P024
public import OAI.Compact.P032
public import OAI.Compact.P031
public import OAI.Grouped.G002
public import OAI.Grouped.G010
public import OAI.Grouped.G014

@[expose] public section

-- CLEAN MODULE OAI.Fused.B0243x0
section


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCubePlan
section
/-! # The fixed field cube and the deterministically balanced host labels -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldPacketPlan

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Diagonal
open scoped Classical

variable {D m d : ℕ} {P : Type*} {bits : P → ℕ} {F : Type*} [Field F]
  {Cell A : Type} [Fintype Cell] [DecidableEq Cell] [Fintype A]
  (N : Network D P bits) [DecidableEq N.Edge] (cell : N.Site → Cell)
  (recv : A → Cell) (dataWidth : A → ℕ)
  (ord : N.CrossingEdge cell ≃ Fin m)
  (cs : List Cell) (hcs : cs.toFinset = Finset.univ)
  (cube : FixedCube F) (hd : 0 < d) {W : ℝ} {M : ℕ}
  (budget : PackedLabelBudget N cell recv dataWidth W M (d^(cube.pred+1)))

/-- Build the actual plan from the finite-field cube, incoming operand loads
and the public search for balanced product labels. -/
noncomputable def publicPlan : FieldPacketPlan N F where
  Cell := Cell
  finiteCell := inferInstance
  decEqCell := inferInstance
  cell := cell
  dimension := cube.pred
  alphabet := d
  blocks := blocksFor W (cube.h*cube.b) (d^(cube.pred+1))
  bitWidth := cube.b
  copies := cube.h
  alternatives := cube.copies
  supply := cube.width
  count := m
  order := ord
  label := publicPackedLabel N cell recv dataWidth cs cube.pred d hd
  capacity := load_le_blocks ord (crossSrc N cell) (crossDst N cell) (crossWidth N cell) _
    (fun e => e.property) ((Nat.cast_nonneg _).trans budget.dataVolume) cube.block_pos
    (pow_pos hd _) (publicPackedLoads N cell recv dataWidth cs hcs cube.pred d hd budget).1
  table := fun _ => cube.table
  valid := fun _ => cube.valid

/-- Each bit is read at the same deterministic address as the real public
slot embedding in the packet geometry. -/
theorem publicPlan_slot :
    (publicPlan N cell recv dataWidth ord cs hcs cube hd budget).slot =
      publicPackedEmbedding N cell recv dataWidth ord cs hcs cube.pred d hd cube.block_pos budget := rfl

end FiniteDiagonal.FieldPacketPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanPlan
section
/-! # The finite-field packet plan produced by the actual native mean-label scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldPacketPlan

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Diagonal
open scoped Classical

variable {D m d : ℕ} {P : Type*} {bits : P → ℕ} {F : Type*} [Field F]
  {Cell A : Type} [Fintype Cell] [DecidableEq Cell] [Fintype A]
  (N : Network D P bits) (cell : N.Site → Cell)
  (recv : A → Cell) (dataWidth : A → ℕ) (ord : N.CrossingEdge cell ≃ Fin m)
  (cs : List Cell) (distinct : cs.Nodup) (cover : cs.toFinset = Finset.univ)
  (cube : FixedCube F) (hd : 0 < d) {W : ℝ} {M : ℕ}
  (budget : PackedLabelBudget N cell recv dataWidth W M (d^(cube.pred+1)))

/-- Every padded slot, including those on entirely vacant pairs, belongs to
this physical field plan. The assignment sum uses one fixed table for each
packet selected by the native conditional-mean placement. -/
noncomputable def meanPlan : FieldPacketPlan N F where
  Cell := Cell
  finiteCell := inferInstance
  decEqCell := inferInstance
  cell := cell
  dimension := cube.pred
  alphabet := d
  blocks := blocksFor W (cube.h*cube.b) (d^(cube.pred+1))
  bitWidth := cube.b
  copies := cube.h
  alternatives := cube.copies
  supply := cube.width
  count := m
  order := ord
  label := meanPackedLabel N cell recv dataWidth cs cube.pred d hd
  capacity := load_le_blocks ord (crossSrc N cell) (crossDst N cell) (crossWidth N cell) _
    (fun e => e.property) ((Nat.cast_nonneg _).trans budget.dataVolume) cube.block_pos
    (pow_pos hd _) (meanPackedLoads N cell recv dataWidth cs distinct cover cube.pred d hd budget).1
  table := fun _ => cube.table
  valid := fun _ => cube.valid

/-- The native scatter and the finite-field expansion use the same slot
embedding of the original live crossing bits. -/
theorem meanPlan_slot :
    (meanPlan N cell recv dataWidth ord cs distinct cover cube hd budget).slot =
      meanPackedEmbedding N cell recv dataWidth ord cs distinct cover cube.pred d hd cube.block_pos budget := rfl

/-- Including a vacant padded packet opens its true scalar identity, with all
selector words retained in the physical field contraction. -/
theorem meanPlan_table (p : Packet cube.pred d (blocksFor W (cube.h*cube.b) (d^(cube.pred+1)))) :
    (meanPlan N cell recv dataWidth ord cs distinct cover cube hd budget).table p = cube.table := rfl

end FiniteDiagonal.FieldPacketPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteCellCopiesScan
section
/-! # A unique joint field subtotal for every repeated site box

The prefix of the physical bank contains the original wires of every copy.
The suffix contains one binary word per scalar for the entire bottom bundle.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory.Copies

open Crossing CellSparse VPVNP.RAMSerialization
open scoped BigOperators Classical


variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Fintype F]

/-- Decode the suffix of the physical bit bank at its subtotal addresses. -/
def claimBits (w : ℕ) (c : Fin (Fintype.card F) → Fin w → Bool) (j : ℕ) : Bool :=
  if hj : j < w*Fintype.card F then
    let vi := finProdFinEquiv.symm (⟨j,hj⟩ : Fin (w*Fintype.card F))
    c vi.2 vi.1
  else false

theorem bank_claim {copies w : ℕ} (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) (v : Fin (Fintype.card F)) (i : Fin w) :
    bank N a x (claimBits w c) (claimAddress N copies w v i) = c v i := by
  simp only [bank,claimAddress,Nat.not_lt_of_ge (Nat.le_add_right ..),dite_false,Nat.add_sub_cancel_left,
    claimBits,(finProdFinEquiv (i,v)).isLt,dite_true,Fin.eta,Equiv.symm_apply_apply]

private theorem word_claim {copies w : ℕ} (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) (v : Fin (Fintype.card F)) :
    word (bank N a x (claimBits w c)) (List.ofFn (claimAddress N copies w v)) = ((wordBits w).symm (c v)).val := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · rw [word_digit _ _ _ (by simpa using hi)]
    simp only [List.getElem_ofFn,bank_claim]
    exact (congrFun ((wordBits w).apply_symm_apply (c v)) ⟨i,hi⟩).symm.trans (VPVNP.LiveHeader.testBit_wordBits _ _).symm
  · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w ≤ i)
    have hleft := word_bound (bank N a x (claimBits w c)) (List.ofFn (claimAddress N copies w v))
    rw [List.length_ofFn] at hleft
    rw [Nat.testBit_lt_two_pow (hleft.trans_le hpow),Nat.testBit_lt_two_pow (((wordBits w).symm (c v)).isLt.trans_le hpow)]

/-- A valid report contains the actual total across all copies, for every field element. -/
theorem counts_iff {copies : ℕ} (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    countsValid (bank N a x (claimBits w c)) (directory N sites table copies w).reportedCounts
      ((ids N sites table a x).map fun z => (false,some z)) ↔
      ∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val := by
  simp only [countsValid,(idFacts _).1,directory,List.length_ofFn]
  constructor
  · rintro ⟨_,h⟩ j
    have hj := h (Fin.cast (List.length_ofFn ..).symm j)
    simpa only [Fin.getElem_fin,List.getElem_ofFn,Fin.val_cast,word_claim] using hj
  · intro h
    refine ⟨?_,?_⟩
    · intro z hz
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
      exact Fin.isLt _
    · rintro ⟨v,hv⟩
      let j : Fin (List.ofFn fun i : Fin (Fintype.card F) => List.ofFn (claimAddress N copies w i)).length := ⟨v,hv⟩
      have hj := h (Fin.cast (List.length_ofFn ..) j)
      simpa only [j,Fin.cast_mk,Fin.getElem_fin,List.getElem_ofFn,word_claim] using hj

/-- The single joint report is uniquely forced, even when the visits select zero
entries or when the bundle is empty. -/
theorem unique_claims {copies : ℕ} (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (fits : copies * sites.length < 2^w) (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) :
    ∃! c : Fin (Fintype.card F) → Fin w → Bool,
      countsValid (bank N a x (claimBits w c)) (directory N sites table copies w).reportedCounts
        ((ids N sites table a x).map fun z => (false,some z)) := by
  let num (j : Fin (Fintype.card F)) : Fin (2^w) := ⟨(ids N sites table a x).count j.val,
    (List.count_le_length ..).trans_lt (by rwa [ids_length])⟩
  refine ⟨fun j => wordBits w (num j), (counts_iff ..).mpr (fun j => by simp [num]), ?_⟩
  intro c hc
  funext j
  apply (wordBits w).symm.injective
  apply Fin.ext
  simpa [num] using ((counts_iff ..).mp hc j).symm

/-- The field elements used by the physical subtotal scanner, indexed by their literal positions. -/
noncomputable def scalar (sites : List N.Site) (table : N.Tables F) (copies w : ℕ) :
    Fin (directory N sites table copies w).reportedCounts.length → F :=
  fun j => (Fintype.equivFin F).symm (Fin.cast (by simp [directory]) j)

variable [Field F]

/-- Apply the sparse directory validator and the concrete stack power scanner once
to the joint report for the whole bundle. -/
noncomputable def scan {copies : ℕ} (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) : F :=
  let B := directory N sites table copies w
  let b := bank N a x (claimBits w c)
  let counts := fun i : Fin B.reportedCounts.length => B.reportedCounts[i].map b
  (B.weight b : F) * FieldStack.productPaths (FieldPowers.program (scalar N sites table copies w))
    FieldPowers.factor (fun _ => 1) (1+∑ i, (2*(counts i).length+2)) (.visit (Fin.last _)) counts

/-- At an arbitrary tuple, the scanner returns the full product precisely at the
passing report, and zero elsewhere. -/
theorem scan_claims {copies : ℕ} (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    scan N sites table w a x c =
      if (∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val) then
        ∏ i : Fin copies, (sites.map (N.read table (a i) (x i))).prod else 0 := by
  unfold scan
  rw [FieldPowers.cell_weight,observations]
  let B := directory N sites table copies w
  let b := bank N a x (claimBits w c)
  have hbox : ∀ r ∈ B.records, r.Valid B.boxes b := by simp [B,directory,Record.Valid]
  change (if (∀ r ∈ B.records, r.Valid B.boxes b) ∧ countsValid b B.reportedCounts _ then _ else 0) = _
  by_cases hc : ∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val
  · rw [ite_eq_left ⟨hbox,(counts_iff ..).mpr hc⟩,ite_eq_left hc,(idFacts _).1,(idFacts _).2,← entries_prod]
    simp only [Bool.false_eq_true,ite_false,one_mul,ids,List.map_map]
    have he (z : F) : FieldPowers.entry (scalar N sites table copies w) (Fintype.equivFin F z).val = z := by
      have hz : (Fintype.equivFin F z).val < (directory N sites table copies w).reportedCounts.length := by
        simpa only [directory,List.length_ofFn] using (Fintype.equivFin F z).isLt
      rw [FieldPowers.entry,dite_eq_left hz,scalar]
      apply (Fintype.equivFin F).injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext rfl
    simp [Function.comp_def,he]
  · rw [ite_eq_right (fun h => ((counts_iff ..).mp h.2 |> hc)),ite_eq_right hc]

/-- Logarithmically many bits per scalar suffice for the unique joint report.
The bank uses one stride per copy and a single collection of count words. -/
theorem sum_scan {copies : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) :
    let w := Nat.clog 2 (copies*sites.length+1)
    (∑ c, scan N sites table w a x c) = ∏ i : Fin copies, (sites.map (N.read table (a i) (x i))).prod := by
  intro w
  obtain ⟨c₀,h₀,unique⟩ := unique_claims N sites table w (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)) a x
  let good (c : Fin (Fintype.card F) → Fin w → Bool) := ∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val
  have eqc c : good c ↔ c = c₀ := ⟨fun h => unique c ((counts_iff ..).mpr h),fun h => h ▸ (counts_iff ..).mp h₀⟩
  have eqv c : scan N sites table w a x c = if c = c₀ then ∏ i : Fin copies, (sites.map (N.read table (a i) (x i))).prod else 0 := by
    simpa only [← eqc] using scan_claims N sites table w a x c
  simp [eqv]

end FieldDirectory.Copies

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteCellCopiesContraction
section
/-! # Cellwise tensor contraction with shared site directories

At an original cell, every bottom copy uses the same literal site table.
Reindexing the independent internal wires and the actual assigned site lists
expresses the complete tensor power by one joint checked report per cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory.Copies

open Crossing
open scoped BigOperators Classical


variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Field F] [Fintype F] {copies : ℕ}

omit [Field F] in
/-- A degree-three site contributes its table once, even when the copy count is zero.
The expanded visit count determines only the width of the scalar reports. -/
theorem directory_layout (sites : List N.Site) (table : N.Tables F) (copies w : ℕ) :
    (directory N sites table copies w).boxes = [sites.map (factor N table)] ∧
    (directory N sites table copies w).records = [.box 0 0 copies (Fintype.card (Wire N))] ∧
    ((directory N sites table copies w).reportedCounts.map List.length).sum = Fintype.card F * w := by
  simp [directory,List.map_ofFn,Function.comp_def]

omit [Field F] in
/-- Every reported bit lies below the total linear lane bank plus the joint report
width, independent of the number of times any literal table is visited. -/
theorem claimAddress_lt (copies w : ℕ) (v : Fin (Fintype.card F)) (i : Fin w) :
    claimAddress N copies w v i < width N copies + Fintype.card F*w :=
  by simpa only [claimAddress,Nat.mul_comm w (Fintype.card F)] using Nat.add_lt_add_left (finProdFinEquiv (i,v)).isLt (width N copies)

variable {Cell : Type} [Fintype Cell] (cell : N.Site → Cell)

omit [Fintype Cell] in
/-- One joint report at a cell recovers the entries on exactly that cell's actual sites. -/
theorem sum_scan_cell (table : N.Tables F) (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (v : Cell) :
    let sites := siteList N cell v
    (∑ c, scan N sites table (Nat.clog 2 (copies*sites.length+1)) a x c) =
      ∏ i : Fin copies, ∏ s : {s : N.Site // cell s = v}, N.read table (a i) (x i) s.val := by
  intro sites
  rw [sum_scan]
  exact Finset.prod_congr rfl fun i _ => siteList_prod N cell table (a i) (x i) v

/-- The complete tensor power on independent external ports, summed over the actual
internal cable assignments with exactly one physically checked count tuple per cell. -/
theorem value_by_cells (table : N.Tables F) (x : Fin copies → Ports bits) :
    (∏ i : Fin copies, N.value table (x i)) =
      ∑ a : Fin copies → N.Assignment, ∏ v : Cell,
        let sites := siteList N cell v
        ∑ c, scan N sites table (Nat.clog 2 (copies*sites.length+1)) a x c := by
  unfold Network.value
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  calc
    _ = ∏ i : Fin copies, ∏ v : Cell, ∏ s : {s : N.Site // cell s = v}, N.read table (a i) (x i) s.val :=
      Finset.prod_congr rfl fun i _ => (Fintype.prod_fiberwise cell (N.read table (a i) (x i))).symm
    _ = ∏ v : Cell, ∏ i : Fin copies, ∏ s : {s : N.Site // cell s = v}, N.read table (a i) (x i) s.val :=
      Finset.prod_comm
    _ = _ := Finset.prod_congr rfl fun v _ => (sum_scan_cell N cell table a x v).symm

end FieldDirectory.Copies

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCellTracePower
section
/-! # A terminal field return for the cell multiplicity scanner

The scanner multiplies field factors along its deterministic count-bit loop.
The compiled finite control carries this accumulator into its sole possible
successful native terminal. At a nonzero output the consumed choice tape is empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace

open VPVNP.RAMTape CellMacro.StackTape TeamPrivateTape

private theorem deterministicLeaves {K Q : Type} [DecidableEq K] {V : Type*}
    (C : StackCode K Q) (weight : Q → V) (hd : ∀ q l r, C q ≠ .choose l r) (fuel : ℕ) (q : Q) (s : Stacks K) :
    FieldReplay.leaves C weight fuel q s = ∅ ∨ ∃ v, FieldReplay.leaves C weight fuel q s = {([],v)} := by
  classical
  induction fuel generalizing q s with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [FieldReplay.leaves]
    cases h : C q with
    | push | pop | goto => exact ih _ _
    | choose l r => exact (hd q l r h).elim
    | halt b => cases b <;> simp

private theorem nonzero_deterministic_return {K Q : Type} [DecidableEq K] {F : Type*} [Field F]
    (C : StackCode K Q) (weight : Q → F) (hd : ∀ q l r, C q ≠ .choose l r) (fuel : ℕ) (q : Q) (s : Stacks K)
    (bs : List Bool) {z : F} (hz : z ≠ 0) :
    (bs,z) ∈ FieldReplay.leaves C weight fuel q s ↔ bs = [] ∧ z = FieldStack.paths C weight fuel q s := by
  rw [FieldReplay.paths_eq_sum]
  rcases deterministicLeaves C weight hd fuel q s with h | ⟨v,h⟩ <;> simp [h,hz]

variable {F : Type*} [Field F] [Fintype F] {k : ℕ}

/-- The weighted scanner becomes a finite, deterministic program with an actual field ID
in its terminal state. The accumulator starts at the ID of one. -/
noncomputable def powerCode (v : Fin k → F) :=
  FieldStack.productCode (FieldPowers.program v) FieldPowers.factor

/-- Scalar emitted on the private machine's accepting terminal. -/
noncomputable def powerOutput (q : FieldStack.ProductState (FieldPowers.State k (Fintype.card F)) F) :=
  FieldStack.productOutput FieldPowers.factor (fun _ => 1) q

private theorem powerDeterministic (v : Fin k → F) (q l r) : powerCode v q ≠ .choose l r := by
  rcases q with ⟨q,a⟩
  cases q with
  | visit left => by_cases h : left.val = 0 <;> simp [powerCode,FieldStack.productCode,FieldPowers.program,h,StackOp.rename]
  | read | useBit => simp [powerCode,FieldStack.productCode,FieldPowers.program,StackOp.rename]

/-- At the physical two-tick compilation clock and fixed scalar table, exactly the empty
private tape can return a nonzero product, and the product equals the decoded field powers. -/
theorem power_native_return (v : Fin k → F) (t : Fin k → SymbolTape (Option Bool)) (bs : List Bool)
    {z : F} (hz : z ≠ 0) :
    let counts := values (Equiv.refl (Fin k)) t
    let fuel := 1 + ∑ i, (2*(counts i).length+2)
    let start : FieldStack.ProductState (FieldPowers.State k (Fintype.card F)) F :=
      (.visit (Fin.last k),Fintype.equivFin F 1)
    FieldSelect.nativeReturn (table (Equiv.refl (Fin k)) (powerCode v) (fun _ => false)) none
      (terminalOutput powerOutput) (2*fuel) (.ready start) t bs = some z ↔
      bs = [] ∧ z = ∏ i, v i ^ FieldPowers.digits (counts i) := by
  intro counts fuel start
  rw [nativeReturn_iff,nonzero_deterministic_return _ _ (powerDeterministic v) _ _ _ _ hz]
  have h := FieldStack.productCode_value (FieldPowers.program v) FieldPowers.factor (fun _ => 1)
    fuel (.visit (Fin.last k)) counts (1 : F)
  change FieldStack.paths (powerCode v) powerOutput fuel start counts = _ at h
  rw [one_mul, FieldPowers.evaluate] at h
  rw [h]

end FiniteDiagonal.CellTrace

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteLocalCellScan
section
/-! # Sparse finite-field scans on the actual one-cell network

The private wire bank contains exactly the internal cable words of this cell.
The crossing and original external words are supplied at its boundary. One
joint tuple of reported field multiplicities is summed for the whole bundle.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteLocalCell
open Crossing FieldDirectory
open scoped BigOperators Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {Cell : Type} [Fintype Cell] [DecidableEq Cell] (cell : N.Site → Cell) (c : Cell)

/-- The physical enumeration of every actual fine site inside this one public cell. -/
noncomputable def siteList : List (network N cell c).Site :=
  List.ofFn (Fintype.equivFin (network N cell c).Site).symm

omit [Fintype P] [Fintype Cell] in
/-- Site enumeration includes every local factor once, including when there are none. -/
theorem siteList_prod {A : Type*} [CommMonoid A] (f : (network N cell c).Site → A) :
    ((siteList N cell c).map f).prod = ∏ s, f s := by
  rw [siteList, List.map_ofFn, List.prod_ofFn]
  exact (Fintype.equivFin (network N cell c).Site).symm.prod_comp f

variable {F : Type*} [Field F] [Fintype F]
  (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (table : N.Tables F)

/-- At fixed boundary data, summing both the private wire assignments and the
literal finite-field report recovers the exact entry of the cell's tensor. -/
theorem sum_scan_cellTables (a : ∀ e : Boundary N cell c, Fin (N.width e.val.val) → Bool)
    (x : ∀ p : External N cell c, Fin (bits p.val) → Bool) :
    let sites := siteList N cell c
    let w := Nat.clog 2 (sites.length + 1)
    (∑ z : (network N cell c).Assignment, ∑ report : Fin (Fintype.card F) → Fin w → Bool,
      FieldDirectory.scan (network N cell c) sites (tables N cell c table) w z (ports N cell c a x) report) =
      N.cellTables cell position table c a x := by
  dsimp only
  rw [← value_eq_cellTables N cell c position table a x]
  unfold Network.value
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro z _
  exact (FieldDirectory.sum_scan _ _ _ _ (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)) z _).trans
    (siteList_prod N cell c _)

/-- Repeated copies share one physical directory and a single set of subtotal
words. Summing those words and all independent private assignments recovers
the product of the original cell entries on their supplied boundary data. -/
theorem sum_copies_scan_cellTables {copies : ℕ}
    (a : Fin copies → ∀ e : Boundary N cell c, Fin (N.width e.val.val) → Bool)
    (x : Fin copies → ∀ p : External N cell c, Fin (bits p.val) → Bool) :
    let sites := siteList N cell c
    let w := Nat.clog 2 (copies * sites.length + 1)
    (∑ z : Fin copies → (network N cell c).Assignment, ∑ report : Fin (Fintype.card F) → Fin w → Bool,
      Copies.scan (network N cell c) sites (tables N cell c table) w z
        (fun i => ports N cell c (a i) (x i)) report) =
      ∏ i : Fin copies, N.cellTables cell position table c (a i) (x i) := by
  dsimp only
  let M := network N cell c
  let T := tables N cell c table
  let X (i : Fin copies) := ports N cell c (a i) (x i)
  let f (i : Fin copies) (z : M.Assignment) := ∏ v : M.Site, M.read T z (X i) v
  calc
    _ = ∑ z : Fin copies → M.Assignment, ∏ i : Fin copies, f i (z i) := by
      apply Finset.sum_congr (Finset.ext fun _ => by simp)
      intro z _
      exact (Copies.sum_scan M _ T z X).trans (Finset.prod_congr rfl fun i _ => siteList_prod N cell c _)
    _ = ∏ i : Fin copies, ∑ z : M.Assignment, f i z := (Fintype.prod_sum f).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← value_eq_cellTables N cell c position table (a i) (x i)]
      unfold Network.value
      apply Finset.sum_congr (Finset.ext fun _ => by simp)
      intro z _
      apply Finset.prod_congr (Finset.ext fun _ => by simp)
      intro v _
      rfl

end FiniteLocalCell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteConsistencyMemory
section
/-! # Native memory correctness of the actual per-site sorting rows

The full bit-level input is concatenated once in real-processor order. Initial writes
use time zero, and all later guesses are checked against that same mutable memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape RAMSerialization TeamRAM TeamEventRecords
open BurstRAM (Word Memory)
open TeamProbeEmit (widen widenRecord widenAccess)
open TeamContraction.Wires TeamTapeSorting TeamTapeInputRoute.Verify
variable {w r k e : ℕ}

/-- All input words in chronological address order, including each processor's program
prefix and exterior pins. -/
def inputMemory (w : ℕ) (input : Fin r → List Bool) : Memory w :=
  let bits := (List.ofFn input).flatten
  RAMMemory.initialMemory bits.length (TeamTapeInputEmit.headerWord w bits)

/-- Actual native access sequence, zero-extended onto the doubled-phase sorter. -/
def actions (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) :
    List (TeamRecords.Access (Word (w+1))) :=
  let bits := (List.ofFn input).flatten
  (TeamTranscript.accesses Event.action bits.length (TeamTapeInputEmit.headerWord w bits)
    (List.ofFn blocks).flatten).map widenAccess

private theorem widen_probes (hw : 0 < w) (a : ℕ) (bits : List Bool) :
    (TeamTapeInputEmit.probes w a bits).map widenRecord = TeamTapeInputEmit.probes (w+1) a bits := by
  have hh : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
  have one (b : Bool) : widen (TeamTapeInputEmit.word w b.toNat) = TeamTapeInputEmit.word (w+1) b.toNat := by
    apply Fin.ext
    change b.toNat % 2^w = b.toNat % 2^(w+1)
    rw [Nat.mod_eq_of_lt (by have := b.toNat_le; omega), Nat.mod_eq_of_lt (by have := b.toNat_le; rw [pow_succ]; omega)]
  induction bits generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [TeamTapeInputEmit.probes,List.map_cons,ih]
    exact congrArg (· :: TeamTapeInputEmit.probes (w+1) (a+1) bs)
      (show widenRecord (TeamTapeInputEmit.probe w a b) = TeamTapeInputEmit.probe (w+1) a b from
        by exact congrArg (TeamRecords.Record.mk a 0 (0 : Word (w+1))) (one b))

private theorem chronological (hw : 0 < w) (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) :
    chronology input blocks =
      ((TeamTapeInputEmit.probes w 0 (List.ofFn input).flatten) ++ historyFields 1 (List.ofFn blocks).flatten).map widenRecord := by
  simp only [chronology,List.map_append,widen_probes hw]

/-- Every emitted field is an admissible claim for its own native access. The times of
the claims are exactly the ordered logical times, including all time-zero writes. -/
theorem chronology_spec {S : Type*} (hw : 0 < w) (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    {P : S → Instr w S} {s : S} (loc : Local P s (List.ofFn blocks).flatten) :
    TeamRecords.Matches (actions input blocks) (chronology input blocks) ∧ TeamRecords.Timed (actions input blocks) := by
  let bits := (List.ofFn input).flatten
  let es := (List.ofFn blocks).flatten
  let h := TeamTapeInputEmit.headerWord w bits
  rw [chronological hw, actions]
  refine ⟨TeamProbeEmit.matches_widen ?_,(TeamProbeEmit.timed_widen_iff _).mpr (TeamTranscript.accesses_timed ..)⟩
  change TeamRecords.Matches (TeamRecords.initialization bits.length h ++ TeamTranscript.probes Event.action 1 es) _
  rw [TeamTapeInputEmit.probes_initialization]
  exact List.rel_append (TeamRecords.matches_transcript ..) (history_spec 1 es (arity_of_local loc)).1

/-- A full widened transcript agrees with the proposed physical fields exactly when
the register path used the actual RAM words initialized by the real raw input. -/
theorem chronology_eq_transcript_iff {S : Type*} (hw : 0 < w) (input : Fin r → List Bool)
    (blocks : Fin r → List (Event w)) {P : S → Instr w S} {s : S}
    (loc : Local P s (List.ofFn blocks).flatten) :
    chronology input blocks = TeamRecords.transcript (fun _ => 0) (actions input blocks) ↔
      Correct (inputMemory w input) (List.ofFn blocks).flatten := by
  let bits := (List.ofFn input).flatten
  let es := (List.ofFn blocks).flatten
  let h := TeamTapeInputEmit.headerWord w bits
  rw [chronological hw,actions,TeamProbeEmit.widen_transcript_iff,TeamTranscript.accesses,
    TeamTapeInputEmit.probes_initialization,TeamRecords.transcript_initialization]
  have start := TeamRecords.transcript_initialization bits.length h []
  simp only [List.append_nil,TeamRecords.transcript] at start
  rw [start,List.append_right_inj]
  exact history_eq_transcript_iff loc _ _

/-- The complete interior bit assignment is unique for each locally valid path on
true memory and a fixed handoff chain. This uses the actual initialized and appended
physical rows, and all virtual sort blocks are checked on their real owners. -/
theorem unique_links_iff_native {S : Type*} (hr : 0 < r) (hw : 2 ≤ w+1)
    (hc : 2^(Nat.clog 2 r)*2^e < 2^(w+1)) (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (frames : Fin (r-1) → TeamTapeHandoff.Frame w k)
    (hi : ∀ j, 2*(TeamTapeInputEmit.rowStart input j + (input j).length) ≤ 2^(w+1))
    (hf : ∀ j, ∀ z ∈ rowFields input blocks j, ProbeFits z)
    (hfit : ∀ j, 2*(rowFields input blocks j).length ≤ 4*2^e)
    {P : S → Instr w S} {s : S} (loc : Local P s (List.ofFn blocks).flatten) :
    let x := rowInput e (padRows (realRows input blocks))
    (∃! links : Edge r k w e (w+1) → Bool,
      (∀ j, List.ofFn ((edgeEquiv links).1 j) = (frames j).bits) ∧
        ∀ j, ownerValid hw hc (edgeEquiv links).2 x (primary j) (secondary j)) ↔
      execute P s (inputMemory w input) ((List.ofFn blocks).flatten.map Event.choices) = some (List.ofFn blocks).flatten := by
  have positive : 0 < w := by omega
  have he : realRows input blocks = fun j => packRow (rowFields input blocks j) (hf j) := by
    funext j; exact realRows_eq_packRow _ _ _ (hi j) (hf j)
  obtain ⟨hm,ht⟩ := chronology_spec positive input blocks loc
  dsimp only
  have h := unique_interior_iff hr hw hc frames _ hf hfit hm ht (chronology_perm input blocks)
  dsimp only at h
  rw [he,h,
    chronology_eq_transcript_iff positive input blocks loc,execute_iff]
  exact ⟨fun correct => ⟨loc,correct,rfl⟩, fun h => h.2.1⟩

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteConsistencyInterior
section
/-! # Individual raw assignments of the team interior

All physical successor, sort-send and boundary bits of a locally replayed block trace
are tested on their real owners. The individual assignment passes exactly when it is
the native one and the trace uses true RAM memory at every guessed word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape RAMSerialization TeamRAM TeamContraction.Wires TeamTapeSorting TeamTapeInputRoute.Verify
open BurstRAM (Word Memory)
variable {w r k e : ℕ}

/-- The actual globally addressed physical sorting array of the emitted processor rows. -/
def array (e : ℕ) (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) :=
  rowInput e (padRows (realRows input blocks))

private theorem occupied_perm (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (hi : ∀ j, 2*(TeamTapeInputEmit.rowStart input j + (input j).length) ≤ 2^(w+1))
    (hf : ∀ j, ∀ z ∈ rowFields input blocks j, ProbeFits z)
    (size : ∀ j, (realRows input blocks j).length ≤ 4*2^e) :
    ((chronology input blocks).flatMap TeamRecords.pair).Perm
      (occupied ((2+e)+Nat.clog 2 r) (array e input blocks)) := by
  have cap (v) : (padRows (realRows input blocks) v).length ≤ 4*2^e := by
    by_cases h : v.val < r
    · simpa [padRows,h] using size ⟨v.val,h⟩
    · simp [padRows,h]
  have decode (j) : (realRows input blocks j).map WordRecord.record =
      (rowFields input blocks j).flatMap TeamRecords.pair := by
    rw [realRows_eq_packRow _ _ j (hi j) (hf j),packRow_decode]
  rw [array,occupied_rowInput _ cap,flatten_padRows,List.map_flatten]
  have flat : ((List.ofFn (rowFields input blocks)).flatten.flatMap TeamRecords.pair) =
      ((List.ofFn (realRows input blocks)).map (List.map WordRecord.record)).flatten := by
    simp only [List.flatMap_def,List.map_flatten,List.map_ofFn,Function.comp_def,decode,List.flatten_flatten]
  rw [←flat]
  exact (chronology_perm input blocks).flatMap fun _ _ => .refl _

/-- The predicate tested at all real owners for the physically shared edges of one
team, including the possible second virtual block. -/
def OwnerChecks (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 r)*2^e < 2^(w+1))
    (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (frames : Fin (r-1) → TeamTapeHandoff.Frame w k) (links : Edge r k w e (w+1) → Bool) : Prop :=
  (∀ j, List.ofFn ((edgeEquiv links).1 j) = (frames j).bits) ∧
    ∀ j, ownerValid hw hc (edgeEquiv links).2 (array e input blocks) (primary j) (secondary j)

/-- For an arbitrary assignment, the real owner checks determine *every* interior
bit and recover precisely the true native computation. The bounds are on the original
word clock and the actual inputs and emitted buffers. -/
theorem ownerChecks_iff_execute {S : Type*} (hr : 0 < r) (hw : 2 ≤ w+1)
    (hc : 2^(Nat.clog 2 r)*2^e < 2^(w+1)) (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (frames : Fin (r-1) → TeamTapeHandoff.Frame w k) (links : Edge r k w e (w+1) → Bool)
    {P : S → Instr w S} {s : S} (loc : Local P s (List.ofFn blocks).flatten)
    (time : 1+RAMBuckets.cost (fun z => z.action.extra) (List.ofFn blocks).flatten ≤ 2^w)
    (header : (List.ofFn input).flatten.length ≤ 2^w)
    (size : ∀ j, (realRows input blocks j).length ≤ 4*2^e) :
    OwnerChecks hw hc input blocks frames links ↔
      links = canonicalLinks hw frames (array e input blocks) ∧
      execute P s (inputMemory w input) ((List.ofFn blocks).flatten.map Event.choices) = some (List.ofFn blocks).flatten := by
  have positive : 0 < w := by omega
  obtain ⟨hm,ht⟩ := chronology_spec positive input blocks loc
  have perm := occupied_perm input blocks (row_input_size input header)
    (rowFields_fit input blocks loc time header) size
  rw [OwnerChecks,valid_links_iff hr hw hc frames _ hm ht perm links,
    chronology_eq_transcript_iff positive input blocks loc,execute_iff]
  tauto

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteLayout
section
/-! # Shared physical port layout of a signed processor

The raw input parser and the RAM callbacks use the same record buffer. Public words
are loaded directly into the ISA and meter destinations. Interior fields and the
first processor's public register frame are cut from their actual source streams.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Layout

open VPVNP BurstRAM RAMTape

variable {r k d w : ℕ}

/-- Physical port families of the entire processor, including both virtual sorting lanes. -/
inductive Port (r k d : ℕ) where
  | route (p : TeamTapeInputRoute.Verify.Port)
  | work (p : TeamSite.Port r k d)
  | incoming | outgoing | width | tag | pc | tmp | payload
  | frameWidth | unused
  deriving DecidableEq, Fintype

/-- Parser, initialization emitter and physical routing bank. -/
abbrev entry (p : TeamTapeInput.Entry.Port) : Port r k d := .route (.inr (.entry p))

/-- All initialized and runtime probe records share these exact stacks. -/
abbrev buffer (p : RecordBuffer.Port) : Port r k d := entry (.inr (.emit (.buffer p)))

/-- RAM simulation uses the input parser's buffer and separate registers everywhere else. -/
def site : TeamSite.Port r k d → Port r k d
  | .burst (.probe (.buffer p)) => buffer p
  | p => .work p

/-- Replacing the buffer by its physical alias preserves distinct work locations. -/
theorem site_injective : Function.Injective (site (r := r) (k := k) (d := d)) := by
  let back (p : Port r k d) : TeamSite.Port r k d := match p with
    | .route (.inr (.entry (.inr (.emit (.buffer i))))) => TeamSite.probe (.buffer i)
    | .work i => i
    | _ => .high
  apply Function.LeftInverse.injective (g := back)
  rintro (i|i|i|_|_|i) <;> first | rfl | (cases i <;> first | rfl | (rename_i j; cases j <;> rfl))

/-- The physical stream at the beginning of the local input tape. -/
abbrev input : Port r k d := entry (.inl (.cut .input))

/-- Remainder of the public literal before the exterior inputs and pin positions. -/
abbrev metadata : Port r k d := .route (.inr TeamTapeInputRoute.metadata)

/-- The unmodified team interior segment cut from the raw input. -/
abbrev incident : Port r k d := .route (.inr TeamTapeInputRoute.source)

/-- The eight words initialize the block and global caps, burst cap, persistent zero
registers, and the three literal meter registers. All belong to the pinned public prefix. -/
def headerWords (H limit max : Word w) : Fin 8 → Word w := ![H,limit,max,0,0,0,1,0]

/-- RAM parameters followed by the startup controller's public constants. -/
def parameters (pub : Fin k → Word w) (H limit max : Word w) : Fin (k+8) → Word w :=
  Fin.append pub (headerWords H limit max)

def clockPort (p : TeamLocalClock.Port r k) : Port r k d := .work (.clock p)

def headerPort : Fin 8 → Port r k d :=
  ![clockPort (.meter (.reg 0)),clockPort (.meter (.reg 1)),clockPort .maxBurst,
    clockPort (.isa .persistent),clockPort (.meter .persistent),clockPort (.meter (.reg 3)),
    clockPort (.meter (.reg 4)),clockPort (.meter (.reg 5))]

/-- Physical destinations of all the words read by the fixed startup routine. -/
def paramPort : Fin (k+8) → Port r k d :=
  Fin.append (fun i => clockPort (.isa (.pub i))) headerPort

/-- One physical installation of the literal-word decoder. -/
def publicPort : TeamPublicStartup.Port (k+8) → Port r k d
  | .inl p => entry p
  | .inr (.pub i) => paramPort i
  | .inr .input => .unused
  | .inr .width => .width
  | .inr .tmp => .tmp

private def backHeader (p : TeamLocalClock.Port r k) : Option (Fin (k+8)) :=
  match p with
  | .isa (.pub i) => some (i.castAdd 8)
  | .meter (.reg i) => some ((![0,1,0,5,6,7] i : Fin 8).natAdd k)
  | .maxBurst => some ((2 : Fin 8).natAdd k)
  | .isa .persistent => some ((3 : Fin 8).natAdd k)
  | .meter .persistent => some ((4 : Fin 8).natAdd k)
  | _ => none

/-- The physical decoder has exactly one destination per fixed public register. -/
theorem publicPort_injective : Function.Injective (publicPort (r := r) (k := k) (d := d)) := by
  let back (p : Port r k d) : TeamPublicStartup.Port (k+8) := match p with
    | .route (.inr (.entry q)) => .inl q
    | .width => .inr .width
    | .tmp => .inr .tmp
    | .work (.clock q) => (backHeader q).elim (.inr .input) (fun i => .inr (.pub i))
    | _ => .inr .input
  apply Function.LeftInverse.injective (g := back)
  rintro (p | p)
  · rfl
  · cases p with
    | pub i =>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [publicPort,paramPort,Fin.append,clockPort,back,backHeader]
      · fin_cases j <;> simp [publicPort,paramPort,Fin.append,headerPort,clockPort,back,backHeader]
    | _ => rfl

end TeamSite.Layout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteLayoutFrames
section
/-! # Cutting raw register handoffs from a signed processor tape

The first processor reads a pinned initial frame from the literal. Every later processor
reads its predecessor frame from the incident interior bits. Every processor with a
successor reads its proposed outgoing frame from the same stream. The sorter receives
the remaining bytes in their original order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Layout

open VPVNP BurstRAM RAMTape

variable {r k d w : ℕ}

/-- One tag and one word each for the PC, the registers, and the elapsed clock. -/
def frameSize (r w : ℕ) := 1+(r+2)*w

local notation "P" => Port r k d

def marks : ℕ → FiniteRoutine P
  | 0 => .ofRoutine { entry := (), code := fun _ => .push .frameWidth true none }
  | n+1 => (WordCopy.mapWord .tmp .frameWidth (fun _ => true) .width).followedBy (marks n)

private theorem marks_runs (n : ℕ) (s : Stacks P) (ht : s .tmp = []) :
    (marks n).Runs (n*(5*(s .width).length+2)+1) s
      (Function.update s .frameWidth (List.replicate (1+n*(s .width).length) true ++ s .frameWidth)) := by
  induction n generalizing s with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero, List.replicate_one, List.singleton_append]
    exact .cons (.push rfl) (.nil ..)
  | succ n ih =>
    let L := (s .width).length
    let mid := Function.update s .frameWidth (List.replicate L true ++ s .frameWidth)
    have h₁ : (WordCopy.mapWord .tmp .frameWidth (fun _ => true) .width).Runs (5*L+2) s mid := by
      simpa [mid,L,List.map_const'] using WordCopy.mapWord_run (.tmp : P) .frameWidth (fun _ => true)
        (show (Port.width : P) ≠ .tmp by intro e; cases e) (by intro e; cases e)
        (by intro e; cases e) s ht
    have h₂ := ih mid (by simpa [mid] using ht)
    change (marks n).Runs (n*(5*L+2)+1) mid
      (Function.update mid .frameWidth (List.replicate (1+n*L) true ++ mid .frameWidth)) at h₂
    change (marks (n+1)).Runs ((n+1)*(5*L+2)+1) s
      (Function.update s .frameWidth (List.replicate (1+(n+1)*L) true ++ s .frameWidth))
    rw [show (n+1)*(5*L+2)+1 = (5*L+2)+(n*(5*L+2)+1) by ring,
      show 1+(n+1)*L = (1+n*L)+L by ring, List.replicate_add, List.append_assoc]
    simpa only [marks,mid,Function.update_idem,Function.update_self] using h₁.followedBy h₂

/-- Prepare a reusable unary frame width from the measured logical word width. -/
def frameMarks : FiniteRoutine P := marks (r+2)

/-- The constructor uses one marker per tag or word bit, independent of all frame values. -/
theorem frameMarks_runs (s : Stacks P) (hw : (s .width).length = w)
    (hs : s .frameWidth = []) (ht : s .tmp = []) :
    frameMarks.Runs ((r+2)*(5*w+2)+1) s
      (Function.update s .frameWidth (List.replicate (frameSize r w) true)) := by
  simpa only [frameMarks,frameSize,hw,hs,List.append_nil] using marks_runs (r+2) s ht

/-- Whether a physical frame is supplied as public initialization, predecessor data,
or a candidate successor. -/
inductive FrameSource | literal | previous | next
  deriving DecidableEq

/-- The physical field supplying this frame. -/
def FrameSource.source : FrameSource → P
  | .literal => metadata
  | .previous | .next => incident

/-- The endpoint checker consumes predecessor and successor data on distinct stacks. -/
def FrameSource.dest : FrameSource → P
  | .literal | .previous => .incoming
  | .next => .outgoing

def wordPorts (f : FrameSource) : SuccessorFields.WordPort → P
  | .input => f.source
  | .width => .frameWidth
  | .tmp => .tmp
  | .out => f.dest

private theorem wordPorts_injective (f : FrameSource) : Function.Injective (wordPorts (r := r) (k := k) (d := d) f) := by
  intro i j h; cases f <;> cases i <;> cases j <;> simp_all [wordPorts,FrameSource.source,FrameSource.dest]

/-- Consume exactly one fixed-size raw frame. Its tags and canonicality are checked by the
endpoint machine after extraction. -/
def takeFrame (f : FrameSource) : FiniteRoutine P :=
  FiniteRoutine.ofStackCode SuccessorFields.wordCode (wordPorts f) .collect (fun q => decide (q = .done))

/-- The extracted frame preserves every bit, including invalid payloads, and the route
stream now begins with the next field. -/
theorem takeFrame_runs (f : FrameSource) (s : Stacks P) (data tail : List Bool)
    (hin : s f.source = data ++ tail) (hw : s .frameWidth = List.replicate data.length true)
    (ht : s .tmp = []) (he : s f.dest = []) :
    (takeFrame f).Runs (6*data.length+2) s
      (Function.update (Function.update s f.source tail) f.dest data) := by
  let small := s ∘ wordPorts f
  unfold takeFrame
  apply FiniteRoutine.runs_ofStackCode_framed (wordPorts_injective f)
    (src := SuccessorFields.wordCode) (normal := fun q => decide (q = .done)) (entry := .collect)
    (exit := .done) rfl rfl (fun q h => by obtain rfl := of_decide_eq_true h; rfl)
    (SuccessorFields.word_runs small data tail hin hw ht) (fun _ => rfl)
  · intro q
    cases f <;> cases q <;> simp_all [small,wordPorts,FrameSource.source,FrameSource.dest]
  · intro p h
    have hi := Ne.symm (h .input)
    have ho := Ne.symm (h .out)
    simp only [wordPorts] at hi ho
    simp [hi,ho]

end TeamSite.Layout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamPrivateMeterReset
section
/-! # Restoring the physical private clock at the beginning of each call

The caller retains one trusted unary template. The routine copies it into an empty
loader, restores the template, and spreads the encoded clock symbol across the
right stacks of the added native tape. The first clock symbol remains in finite control.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateMeterReset

open VPVNP RAMTape
variable {g : ℕ}

/-- The two copy ports and the existing first-symbol loader's ports. -/
inductive Port (g : ℕ) where
  | template
  | copyScratch
  | loader (p : TeamPrivateInput.Port g)
  deriving DecidableEq, Fintype

/-- Copy the number of trusted remaining steps and restore the original template. -/
def copy (g : ℕ) : FiniteRoutine (Port g) :=
  FiniteRoutine.ofRoutine (Tally.copyAdd .template (.loader .raw) .copyScratch)

def source (g N : ℕ) : Tally.State (Port g)
  | .template => N
  | _ => 0

/-- The initial physical port image for a fresh call, with all clock-private scratch empty. -/
def initial (g N : ℕ) : Stacks (Port g) := Tally.encode (source g N)

private def copied (g N : ℕ) : Stacks (Port g) :=
  Tally.encode (Function.update (source g N) (.loader .raw) N)

/-- The terminal physical stacks: the original template, empty scratch, and the encoded
right neighbors of the unary timer. The left timer stacks are outside this port set. -/
def filled (markBits : Fin g → Bool) (N : ℕ) : Stacks (Port g)
  | .template => List.replicate N true
  | .loader (.lane j) => List.replicate (N-1) (markBits j)
  | _ => []

/-- Fixed finite control that performs the copy followed by loading the unary symbols. -/
abbrev State (g : ℕ) := (copy g).State ⊕ TeamPrivateInput.State g

/-- On completion of the unary copy, the original clock-symbol input loader takes
control and records the first symbol in its finite state. -/
def code (markBits : Fin g → Bool) : StackCode (Port g) (State g)
  | .inl q => ((copy g).body.code q).rename id (Option.elim · (.inr .start) Sum.inl)
  | .inr q => (TeamPrivateInput.code (fun _ => markBits) q).rename Port.loader Sum.inr

/-- Entry to the native clock reset fragment. -/
def entry (g : ℕ) : State g := .inl (copy g).body.entry

/-- Exact physical reset steps, independent of the macro input and choices. -/
def steps (g N : ℕ) := (5*N+2) + ((g+4)*(N-1)+3)

private theorem copy_runs (g N : ℕ) : (copy g).Runs (5*N+2) (initial g N) (copied g N) := by
  have run := Tally.copyAdd_runs (.template : Port g) (.loader .raw) .copyScratch
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (source g N) rfl
  change (copy g).Runs (5*N+2) (initial g N) (Tally.encode (Function.update (source g N) (.loader .raw) (0+N))) at run
  simpa only [Nat.zero_add,copied] using run

/-- An elementary finite reset preserving the original trusted template, with a
correct initial head marker on both empty and positive budgets. -/
theorem runs (markBits : Fin g → Bool) (N : ℕ) :
    StackRuns (code markBits) (steps g N) (entry g) (initial g N)
      (.inr (.done (List.replicate N true).head?)) (filled markBits N) := by
  let label (z : Option (copy g).State) : State g := z.elim (.inr .start) Sum.inl
  have row (q) (hc : ((copy g).body.standalone q).returns = false) :
      code markBits (label q) = ((copy g).body.standalone q).rename id label := by
    cases q with
    | none => contradiction
    | some q => rfl
  have first := (copy_runs g N).lift id Function.injective_id label (initial g N) row
  have ident (s : Stacks (Port g)) : installStacks id (initial g N) s = s := by
    funext i; exact installStacks_at Function.injective_id ..
  rw [ident,ident] at first
  have inj : Function.Injective (@Port.loader g) := fun _ _ => Port.loader.inj
  let word := List.replicate N true
  have body := (TeamPrivateInput.runs (fun _ => markBits) word).lift Port.loader inj
    (target := code markBits) Sum.inr (copied g N) (fun _ _ => rfl)
  have before (i : TeamPrivateInput.Port g) : copied g N (.loader i) =
      TeamPrivateInput.store word [] (fun _ => []) i := by
    cases i <;> simp [copied,source,Tally.encode,TeamPrivateInput.store,word]
  have after (i : TeamPrivateInput.Port g) : filled markBits N (.loader i) =
      TeamPrivateInput.store [] [] (fun j => word.tail.map fun _ => markBits j) i := by
    cases i with
    | raw | scratch => rfl
    | lane j => cases N <;> simp [filled,TeamPrivateInput.store,word,List.replicate_succ]
  have outside (p : Port g) (hp : ∀ i, Port.loader i ≠ p) : filled markBits N p = copied g N p := by
    cases p with
    | template | copyScratch => rfl
    | loader i => exact (hp i rfl).elim
  rw [installStacks_eq inj _ _ before,installStacks_frame inj after outside] at body
  have size : TeamPrivateInput.steps g word = (g+4)*(N-1)+3 := by cases N <;> simp [TeamPrivateInput.steps,word,List.replicate_succ]
  rw [size] at body
  exact first.trans body

/-- Embed the reset in the true clock-wrapped site. Its three temporary stacks
are disjoint from the real burst input and from every original private tape. -/
def wired (reg k m g : ℕ) : Port g → TeamClocked.Port (TeamSite.Layout.Port reg k ((m+1)*g))
  | .template => .tally .fuel
  | .copyScratch => .reader .tmp
  | .loader .raw => .reader .input
  | .loader .scratch => .reader .size
  | .loader (.lane j) => .user (TeamSite.Layout.site (.track (finProdFinEquiv ((0 : Fin (m+1)),j),true)))

/-- Distinct reset ports are distinct actual site stacks. -/
theorem wired_injective (reg k m g : ℕ) : Function.Injective (wired reg k m g) := by
  rintro (_ | _ | (_ | _ | i)) (_ | _ | (_ | _ | j)) eq <;> simp_all [wired,TeamSite.Layout.site]

/-- A linked reset on the physical processor leaves all unrelated processor stacks
untouched and replaces exactly the timer lane values. -/
theorem runs_wired {reg k m : ℕ} {Q : Type} (markBits : Fin g → Bool) (N : ℕ)
    (target : StackCode (TeamClocked.Port (TeamSite.Layout.Port reg k ((m+1)*g))) Q) (label : State g → Q)
    (s : Stacks (TeamClocked.Port (TeamSite.Layout.Port reg k ((m+1)*g))))
    (ready : ∀ i, s (wired reg k m g i) = initial g N i)
    (rows : ∀ q, (code markBits q).returns = false →
      target (label q) = (code markBits q).rename (wired reg k m g) label) :
    StackRuns target (steps g N) (label (entry g)) s (label (.inr (.done (List.replicate N true).head?)))
      (installStacks (wired reg k m g) s (filled markBits N)) := by
  have run := (runs markBits N).lift _ (wired_injective reg k m g) label s rows
  rwa [installStacks_eq (wired_injective reg k m g) _ _ ready] at run

end TeamPrivateMeterReset

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Computability.BorderVNP.TeamSiteProcessor
section


/-! # A single signed universal program for one processor

The program begins with the raw input alone. It initializes the local memory records,
loads the fixed parameters, extracts the physical handoff fields, and runs the signed
RAM block. On a successful endpoint check it closes the same record buffer and verifies
both sorting lanes that the public metadata assigns to the processor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape Layout

variable {Q Γ : Type} {p r k a m g d : ℕ}

/-- The processor endpoint sees the initializer's record buffer through its normal RAM ports. -/
def endpoint : Endpoint.Port r k d → Layout.Port r k d
  | .site p => site p
  | .incoming => .incoming
  | .outgoing => .outgoing
  | .width => .width
  | .tag => .tag
  | .pc => .pc
  | .tmp => .tmp
  | .payload => .payload

/-- Frame scratch and RAM ports are all distinct after the processor installation. -/
theorem endpoint_injective : Function.Injective (endpoint (r := r) (k := k) (d := d)) := by
  intro i j h
  cases i with
  | site i =>
    cases j with
    | site j => exact congrArg _ (site_injective h)
    | _ =>
      cases i <;> first | contradiction | (rename_i u; cases u <;> first | contradiction |
        (rename_i v; cases v <;> contradiction))
  | _ =>
    cases j <;> first | rfl | contradiction | (rename_i i; cases i <;> first | contradiction |
      (rename_i u; cases u <;> first | contradiction | (rename_i v; cases v <;> contradiction)))

/-- The source of the incoming frame at the given role. -/
abbrev incomingSource (first : Bool) := if first then FrameSource.literal else FrameSource.previous

/-- Every phase and every branch label is independent of the word width and input length. -/
inductive Label (P : TeamOpcode.Program p r k a) (Q : Type) (m g : ℕ) where
  | initialize (q : TeamTapeInput.Entry.program.State)
  | parameters (q : (TeamPublicStartup.program (k+8)).State)
  | measure (q : (frameMarks (r := r) (k := k) (d := m*g)).State)
  | first
  | last (first : Bool)
  | incoming (first last : Bool) (q : (takeFrame (r := r) (k := k) (d := m*g) (incomingSource first)).State)
  | outgoing (q : (takeFrame (r := r) (k := k) (d := m*g) .next).State)
  | block (q : Endpoint.Label P Q m g)
  | close (sign : Option Bool) (q : RecordBuffer.close.State)
  | sort (sign : Option Bool) (q : Option TeamTapeInputRoute.Verify.processor.State)
  | reject

noncomputable instance (P : TeamOpcode.Program p r k a) [Fintype Q] : Fintype (Label P Q m g) := derive_fintype% _

/-- Enter the shared predecessor decoder even on the first site, where the decoded
frame comes from the fixed literal. -/
def beginBlock {P : TeamOpcode.Program p r k a} (last : Bool) : Label P Q m g :=
  .block (.startup last (TeamLocalClock.Startup.entry p r))

/-- After ingress the last owner begins its block directly. Other owners read the outgoing link. -/
def afterReceive {P : TeamOpcode.Program p r k a} (last : Bool) : Label P Q m g :=
  if last then beginBlock true else .outgoing (takeFrame .next).body.entry

/-- A legitimate zero-weight path still executes the physical verifier to its terminal
label. At its accepting sorter row the universal coefficient receives zero. -/
def withWeight {K S : Type} (sg : Option Bool) (C : StackCode K S) : StackCode K S :=
  fun q => match C q with
  | .halt valid => .halt (valid && sg.isSome)
  | op => op

/-- Fixed finite table of the complete local processor. Every sign is read from the
path's actual endpoint result and carried to both physical sorting lanes. -/
noncomputable def code (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) :
    StackCode (Layout.Port r k (m*g)) (Label P Q m g)
  | .initialize q => (TeamTapeInput.Entry.program.body.code q).rename entry
      (fun z => z.elim (.parameters (TeamPublicStartup.program (k+8)).body.entry) .initialize)
  | .parameters q => ((TeamPublicStartup.program (k+8)).body.code q).rename publicPort
      (fun z => z.elim (.measure frameMarks.body.entry) .parameters)
  | .measure q => (frameMarks.body.code q).rename id (fun z => z.elim .first .measure)
  | .first => .pop metadata (fun b => b.elim .reject .last)
  | .last first => .pop metadata (fun b => b.elim .reject (fun last =>
      .incoming first last (takeFrame (incomingSource first)).body.entry))
  | .incoming first last q => ((takeFrame (incomingSource first)).body.code q).rename id
      (fun z => z.elim (afterReceive last) (.incoming first last))
  | .outgoing q => ((takeFrame FrameSource.next).body.code q).rename id
      (fun z => z.elim (beginBlock false) .outgoing)
  | .block (.done sg) => .goto (.close sg RecordBuffer.close.body.entry)
  | .block q => (Endpoint.code P lib q).rename endpoint .block
  | .close b q => (RecordBuffer.close.body.code q).rename buffer
      (fun z => z.elim (.sort b (some TeamTapeInputRoute.Verify.processor.body.entry)) (.close b))
  | .sort b q => (withWeight b TeamTapeInputRoute.Verify.processor.body.standalone q).rename Layout.Port.route (.sort b)
  | .reject => .halt false

/-- The only successful halts lie in the final sorter. Each retains the accumulated sign. -/
def negative {P : TeamOpcode.Program p r k a} : Label P Q m g → Bool
  | .sort b _ => b.getD false
  | _ => false

/-- The raw initialization routine always executes first. -/
def start {P : TeamOpcode.Program p r k a} : Label P Q m g := .initialize TeamTapeInput.Entry.program.body.entry

/-- Signed universal tape program carried by the physical literal itself. -/
noncomputable def machine [Fintype Q] (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) :
    UniversalMachine.Program := TeamClocked.machine input 36 (code P lib) negative start

/-- The whole processor on its own prefix is physically clocked at the paper's
universal bound, even for a malformed register frame or sorting message. -/
theorem eventually_value [Fintype Q] (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ payload : List Bool,
      let raw := UniversalMachine.programPrefix (machine P lib) ++ payload
      raw.length = n → signedCount raw.get =
        TeamStack.paths (code P lib) negative (n^36) start (StackCompiler.labeledInput input raw) :=
  TeamClocked.eventually_prefix_value input 36 (by decide) (by decide) (code P lib) negative start

end TeamSite.Processor

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Compact.P054
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteMeter
section


/-! # Physical clock admission for actual adaptive RAM events

The extra cost is read from the pre-instruction architectural state. When a
native instruction supplies a valid action, its logical burst is exactly the
clock operand. Both countdowns and the cumulative tick have their integer values
without wraparound after a successful physical charge.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM TeamTapeHandoff RAMTape.PublicExprMachine

variable {w p r k a : ℕ}

/-- The processor's remaining block, remaining global ticks, elapsed ticks and burst cap. -/
structure Window (w : ℕ) where
  /-- Ticks still available at this processor. -/
  block : Word w
  /-- Ticks still available globally. -/
  global : Word w
  /-- Time of the last logical instruction. -/
  elapsed : Word w
  /-- Maximum private burst length. -/
  cap : Word w

/-- The current cumulative logical cap fits the timestamp word. -/
def Window.Safe (c : Window w) : Prop := c.elapsed.val+c.global.val < 2^w

/-- The current instruction and all its probes fit both countdowns. -/
def Window.Fits (c : Window w) (q : ℕ) : Prop := 1+q ≤ c.block.val ∧ 1+q ≤ c.global.val

/-- Update the countdowns and timestamp after an entire admitted instruction. -/
def Window.charge (c : Window w) (q : ℕ) : Window w :=
  ⟨packed w (c.block.val-(1+q)), packed w (c.global.val-(1+q)), packed w (c.elapsed.val+(1+q)), c.cap⟩

/-- Exact integer values of the physically stored words after an admitted charge. -/
theorem Window.charged_values (c : Window w) (q : ℕ) (safe : c.Safe) (fits : c.Fits q) :
    (c.charge q).block.val = c.block.val-(1+q) ∧
    (c.charge q).global.val = c.global.val-(1+q) ∧
    (c.charge q).elapsed.val = c.elapsed.val+(1+q) ∧ (c.charge q).Safe := by
  obtain ⟨hb,hg⟩ := fits
  change c.elapsed.val+c.global.val < 2^w at safe
  have b := c.block.isLt
  have t : c.elapsed.val+(1+q) < 2^w := by omega
  simp only [charge, Safe, packed, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : c.block.val-(1+q) < 2^w),
    Nat.mod_eq_of_lt (by omega : c.global.val-(1+q) < 2^w), Nat.mod_eq_of_lt t, true_and]
  omega

/-- The first timestamp of a successful ordinary or private call. -/
def Window.first (c : Window w) : Word w := packed w (c.elapsed.val+1)

/-- The first probe timestamp fits even for a burst using the last available ticks. -/
theorem Window.first_val (c : Window w) {q : ℕ} (safe : c.Safe) (fits : c.Fits q) :
    c.first.val = c.elapsed.val+1 := by
  obtain ⟨_,hg⟩ := fits
  change c.elapsed.val+c.global.val < 2^w at safe
  exact Nat.mod_eq_of_lt (by omega)

/-- The actual clock and register bank between instructions. -/
def Window.bank (c : Window w) (pub : Fin k → Word w) (s : TeamOpcode.State w p r) :=
  TeamLocalClock.bank pub s c.block c.global c.elapsed c.cap

/-- The staged register, clock and timestamp bank during a typed callback. -/
def Window.callbackBank (c : Window w) (pub : Fin k → Word w) (reg : Fin r → Word w)
    (tick : Word w) : Stacks (TeamLocalClock.Port r k) :=
  TeamLocalClock.banks pub (p := 1) ⟨0,0,reg,[]⟩ (chargeRegisters c.block c.global c.elapsed 0)
    c.cap (wordBits tick)

/-- The extra charge read before the instruction alters any register. -/
def opcodeBurst (P : TeamOpcode.Program p r k a) (s : TeamOpcode.State w p r) : Word w :=
  match P.tag s.pc with
  | .call _ _ len _ | .callReg _ _ len _ => s.reg len
  | _ => 0

private theorem native_extra {cb : ISA.Callback p r} (s : PrivateRAM.LogConfig w p r)
    {act : TeamTranscript.Action (Word w)}
    (h : (TeamOpcode.nativeAction (cb.action s)).action = some act) : act.extra = 0 := by
  cases cb <;> simp only [ISA.Callback.action, TeamOpcode.nativeAction, TeamRAM.Instr.action,
    Option.some.injEq, reduceCtorEq] at h <;> subst_vars <;> rfl

/-- Each successful action charges the same burst length in the finite ISA and the
abstract native RAM, including zero-length private calls. -/
theorem opcodeBurst_eq (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (s : TeamOpcode.State w p r) (act : TeamTranscript.Action (Word w))
    (ha : (P.fetch pub lib s).action = some act) : (opcodeBurst P s).val = act.extra := by
  rw [← TeamOpcode.prepare_action] at ha
  cases tag : P.tag s.pc with
  | sign b next =>
    simp only [TeamOpcode.prepare, tag, TeamOpcode.Exit.action, TeamRAM.Instr.action, Option.some.injEq] at ha
    subst act; simp [opcodeBurst, tag, TeamTranscript.Action.extra]
  | native =>
    simp only [TeamOpcode.prepare, tag] at ha
    split at ha
    · simpa [opcodeBurst, tag] using (native_extra _ ha).symm
    · simp [TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action, TeamRAM.Instr.action] at ha
  | call j addr len next =>
    simp only [TeamOpcode.prepare, tag, TeamOpcode.Exit.action, TeamRAM.Instr.action] at ha
    split at ha
    · cases ha; simp [opcodeBurst, tag, TeamTranscript.Action.extra, TeamOpcode.State.logged]
    · contradiction

  | callReg idReg addr len next =>
    cases hs : TeamOpcodeSelect.select a (s.reg idReg).val with
    | none => simp [TeamOpcode.prepare, tag, hs, TeamOpcode.selectedExit, TeamOpcode.Exit.action,
        TeamOpcode.nativeAction, ISA.Callback.action, TeamRAM.Instr.action] at ha
    | some j =>
      simp only [TeamOpcode.prepare, tag, hs, TeamOpcode.selectedExit, Option.elim_some,
        TeamOpcode.Exit.action, TeamRAM.Instr.action] at ha
      split at ha
      · cases ha; simp [opcodeBurst, tag, TeamTranscript.Action.extra, TeamOpcode.State.logged]
      · contradiction

/-- The prepared bank cannot expose a write log or a private persistent word. -/
theorem prepared_clean (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (s : TeamOpcode.State w p r) :
    (TeamOpcode.prepare P pub s).2.persistent = 0 ∧ (TeamOpcode.prepare P pub s).2.writes = [] := by
  cases tag : P.tag s.pc with
  | sign | call | callReg => simp [TeamOpcode.prepare, tag, TeamOpcode.State.logged]
  | native =>
    simp only [TeamOpcode.prepare, tag]
    split
    · rename_i ok
      cases hi : P.base.code s.pc <;> simp [ISA.post, TeamOpcode.State.logged]
      simp [hi, TeamOpcode.enabled, TeamOpcode.permitted] at ok
    · exact ⟨rfl,rfl⟩

/-- The unclocked accept instruction is exactly the kind intercepted by the physical
loop before it spends a tick. -/
theorem accept_iff (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (s : TeamOpcode.State w p r) :
    P.fetch pub lib s = .accept ↔ TeamLocalClock.Loop.kind P s.pc = .accept := by
  rw [← TeamOpcode.prepare_action]
  cases tag : P.tag s.pc with
  | sign | call => simp [TeamOpcode.prepare, tag, TeamOpcode.Exit.action, TeamLocalClock.Loop.kind]
  | callReg idReg addr len next =>
    cases hs : TeamOpcodeSelect.select a (s.reg idReg).val <;>
      simp [TeamOpcode.prepare,tag,hs,TeamOpcode.selectedExit,TeamOpcode.Exit.action,
        TeamLocalClock.Loop.kind,TeamOpcode.nativeAction,ISA.Callback.action]
  | native =>
    simp only [TeamOpcode.prepare, tag, TeamLocalClock.Loop.kind]
    split
    · cases hi : P.base.code s.pc <;>
        simp [ISA.exitFor, TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action]
    · rename_i disabled
      cases hi : P.base.code s.pc <;> simp [TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action]
      simp [hi, TeamOpcode.enabled, TeamOpcode.permitted, TeamOpcode.divisor] at disabled

/-- On a valid memory action below the private cap, the clock always executes its
normal local/global countdown guard with precisely the logical extra. -/
theorem result_action (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (s : TeamOpcode.State w p r) (c : Window w)
    (act : TeamTranscript.Action (Word w)) (ha : (P.fetch pub lib s).action = some act) (bound : act.extra ≤ c.cap.val) :
    TeamLocalClock.Loop.result P pub s c.block c.global c.elapsed c.cap =
      TeamLocalClock.Loop.afterGuard P pub s c.block c.global c.elapsed (opcodeBurst P s) c.cap := by
  have hb : opcodeBurst P s ≤ c.cap := by
    change (opcodeBurst P s).val ≤ c.cap.val
    rwa [opcodeBurst_eq P pub lib s act ha]
  cases tag : P.tag s.pc with
  | sign => simp [TeamLocalClock.Loop.result, TeamLocalClock.Loop.kind, tag, opcodeBurst]
  | call j addr len next | callReg j addr len next =>
    have hq : s.reg len ≤ c.cap := by simpa [opcodeBurst, tag] using hb
    simp [TeamLocalClock.Loop.result, TeamLocalClock.Loop.kind, tag, opcodeBurst, hq]
  | native =>
    rw [← TeamOpcode.prepare_action] at ha
    cases hi : P.base.code s.pc <;>
      simp [TeamLocalClock.Loop.result, TeamLocalClock.Loop.kind, tag, hi, opcodeBurst]
    all_goals simp [TeamOpcode.prepare, TeamOpcode.enabled, TeamOpcode.permitted, TeamOpcode.divisor,
          ISA.exitFor, TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action, tag, hi, TeamRAM.Instr.action] at ha

end TeamSite

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteWork
section


/-! # Work stacks at a team processor's instruction boundaries

The record emitter is shared by ordinary loads, stores and private bursts.
The same bank invariant applies while the ordered words of a burst are waiting
on the private input stack. All architectural and clock words have separate ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Work

open VPVNP BurstRAM RAMTape TeamPrivateFragment
open RAMSerialization (WordRecord)

variable {w H p r k d a m g : ℕ} {hw : 2 ≤ w+1} {Q Γ : Type}

/-- Additional workspace cleared when a new burst begins. -/
inductive Aux
  | reverse | marks | width | saved | high | guard (i : TeamBurstGuard.Port)

/-- Physical location of the guard, counter, and private-input assembly scratch. -/
def Aux.port : Aux → Port r k d
  | .reverse => .burst .privateReverse
  | .marks => .burst .marks
  | .width => .burst .width
  | .saved => .burst .saved
  | .high => .high
  | .guard i => .guard i

/-- A complete shared workspace at a callback boundary. The private input can be
occupied between a burst and the native routine to which it is passed. -/
structure Bank (hw : 2 ≤ w+1) (H : ℕ) (rs : List (WordRecord (w+1)))
    (input : List Bool) (s : Stacks (Port r k d)) : Prop where
  /-- The four old probe operands each fit one RAM word. -/
  short : ∀ i, (s (probe (.operand i))).length ≤ w
  /-- Shared widening and arithmetic scratch is available. -/
  scratch : s (probe .temp) = []
  /-- Four widened emitter words fit the sorting word width. -/
  lifted : ∀ i, (s (probe (.lifted i))).length ≤ w+1
  /-- Slots already serialized, with their exact order and remaining capacity. -/
  buffer : RecordBuffer.Holds hw H rs (s ∘ probe ∘ TeamProbeEmit.Port.buffer)
  /-- Reusable serializer fields fit one sorting word. -/
  fields : ∀ j, (s (probe (.buffer (.field j)))).length ≤ w+1
  /-- Remaining scratch discarded before a new burst takes at most a word per port. -/
  aux : ∀ i : Aux, (s i.port).length ≤ w
  /-- The real binary input supplied to the private call. -/
  raw : s (.burst .privateInput) = input
  /-- The private loader's other work stack is empty. -/
  temp : s .privateTemp = []
  /-- Native tapes start empty on every call. -/
  tracks : ∀ j, s (.track j) = []

/-- At an ordinary instruction boundary, the private input has also been cleared. -/
abbrev Ready (hw : 2 ≤ w+1) (H : ℕ) (rs : List (WordRecord (w+1))) (s : Stacks (Port r k d)) :=
  Bank hw H rs [] s

variable {rs : List (WordRecord (w+1))} {input : List Bool} {s : Stacks (Port r k d)}

/-- After raw input initialization the only occupied site ports belong to the
architectural clock and record buffer. Any such bank with the specified
serialized prefix is ready for the first instruction. -/
theorem initial_ready (s : Stacks (Port r k d))
    (empty : ∀ j, (∀ u, j ≠ .clock u) → (∀ u, j ≠ probe (.buffer u)) → s j = [])
    (holds : RecordBuffer.Holds hw H rs (s ∘ probe ∘ TeamProbeEmit.Port.buffer))
    (fields : ∀ j, (s (probe (.buffer (.field j)))).length ≤ w+1) : Ready hw H rs s := by
  have blank (j) (hc : ∀ u, j ≠ .clock u) (hb : ∀ u, j ≠ probe (.buffer u)) : s j = [] :=
    empty j hc hb
  refine ⟨?_,blank _ (by simp) (by simp),?_,holds,fields,?_,
    blank _ (by simp) (by simp),blank _ (by simp) (by simp),fun j => blank _ (by simp) (by simp)⟩
  · intro i; rw [blank _ (by simp) (by simp)]; simp
  · intro i; rw [blank _ (by simp) (by simp)]; simp
  · intro i; cases i <;> rw [blank _ (by simp [Aux.port]) (by simp [Aux.port])] <;> simp

/-- Replacing only clock and architecture stacks preserves the entire work invariant. -/
theorem Bank.installClock (h : Bank hw H rs input s) (c : Stacks (TeamLocalClock.Port r k)) :
    Bank hw H rs input (installStacks Port.clock s c) := by
  have burst (j) : installStacks Port.clock s c (.burst j) = s (.burst j) :=
    installStacks_outside _ _ (by simp)
  have pr : installStacks Port.clock s c ∘ probe = s ∘ probe := funext fun j => burst _
  have aux (i : Aux) : installStacks Port.clock s c i.port = s i.port := by
    cases i <;> apply installStacks_outside <;> simp [Aux.port]
  refine ⟨fun i => (burst _ ▸ h.short i), (burst _).trans h.scratch,
    fun i => (burst _ ▸ h.lifted i), ?_, fun j => (burst _ ▸ h.fields j),
    fun i => (aux i ▸ h.aux i), (burst _).trans h.raw, ?_, ?_⟩
  · change RecordBuffer.Holds hw H rs ((installStacks Port.clock s c ∘ probe) ∘ _)
    rw [pr]; exact h.buffer
  · exact (installStacks_outside _ _ (by simp)).trans h.temp
  · exact fun j => (installStacks_outside _ _ (by simp)).trans (h.tracks j)

/-- Clearing the previous probe's timestamp preserves the complete workspace. -/
theorem Bank.reset (h : Bank hw H rs input s) :
    Bank hw H rs input (Function.update s (.clock .stamp) []) := by
  have eq := installStacks_eq (fun _ _ he => Port.clock.inj he) s (s ∘ Port.clock) (fun _ => rfl)
  rw [← eq, installStacks_update (fun _ _ he => Port.clock.inj he)]
  exact h.installClock _

/-- The common bank gives all operands and scratch required by one ordinary opcode. -/
theorem Bank.memoryReady (h : Bank hw H rs input s) {pub : Fin k → Word w} {reg : Fin r → Word w}
    {tick : Word w} (registers : s ∘ isa = ISA.bank pub 0 reg [])
    (stamp : s (.clock .stamp) = wordBits tick) (scratch : s (.clock .copyScratch) = []) :
    TeamMemoryCallback.Ready hw H pub reg tick rs (s ∘ memory) :=
  ⟨registers,stamp,scratch,h.short,h.scratch,h.lifted,h.buffer,h.fields⟩

/-- The same blank-input bank can be used for any pair of private-call registers,
including equal registers. The burst cap is supplied by the separate clock bank. -/
theorem Bank.burstReady (h : Ready hw H rs s) (addr len : Fin r) {a q tick cap : Word w}
    (address : s (isa (.reg addr)) = wordBits a) (length : s (isa (.reg len)) = wordBits q)
    (stamp : s (.clock .stamp) = wordBits tick) (maxBurst : s (.clock .maxBurst) = wordBits cap) :
    TeamBurstCallbackSetup.Ready hw H addr len a q tick cap rs (s ∘ Loop.burstPort) := by
  refine ⟨address,length,stamp,maxBurst,?_,h.lifted,h.buffer,h.fields⟩
  intro i hi
  simp only [TeamBurstCallbackSetup.overwritten,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h' <;> subst i
  all_goals first
    | exact h.short _
    | exact h.aux .width
    | exact h.aux .saved
    | exact h.aux .marks
    | exact h.aux .reverse
    | exact h.aux .high
    | exact h.aux (.guard _)
    | (change (s (probe .temp)).length ≤ w; simp [h.scratch])
    | (change (s (.burst .privateInput)).length ≤ w; simp [h.raw])

/-- The physical view of an ordinary callback's returned local bank. -/
def withMemory (s : Stacks (Port r k d)) (b : Stacks (TeamMemoryCallback.Port r k)) : Stacks (Port r k d)
  | .clock (.isa j) => b (.inl j)
  | .clock .stamp => b (.inr (.inr false))
  | .clock .copyScratch => b (.inr (.inr true))
  | .burst (.probe j) => b (.inr (.inl j))
  | j => s j

/-- Mounting the ordinary callback changes precisely the stacks in its port map. -/
theorem installMemory (s : Stacks (Port r k d)) (b : Stacks (TeamMemoryCallback.Port r k)) :
    installStacks memory s b = withMemory s b := by
  apply installStacks_frame memory_injective
  · rintro (i | j | bit) <;> first | cases bit <;> rfl | rfl
  · intro i hi
    cases i with
    | clock j =>
      cases j with
      | isa j => exact (hi (.inl j) rfl).elim
      | stamp => exact (hi (.inr (.inr false)) rfl).elim
      | copyScratch => exact (hi (.inr (.inr true)) rfl).elim
      | _ => rfl
    | burst j =>
      cases j with
      | probe j => exact (hi (.inr (.inl j)) rfl).elim
      | _ => rfl
    | _ => rfl

/-- Ordinary loads and stores replace the emitter prefix and retain the full burst
and private workspace, so either kind of operation may follow. -/
theorem Bank.withMemory {rs' : List (WordRecord (w+1))} {pub : Fin k → Word w}
    {reg : Fin r → Word w} {tick : Word w} {b : Stacks (TeamMemoryCallback.Port r k)}
    (h : Bank hw H rs input s) (out : TeamMemoryCallback.Ready hw H pub reg tick rs' b) :
    Bank hw H rs' input (withMemory s b) := by
  refine ⟨out.short,out.scratch,out.lifted,out.buffer,out.fields,?_,h.raw,h.temp,h.tracks⟩
  intro j; have hj := h.aux j; cases j <;> exact hj


/-- The dispatcher's exit corresponding to a fixed ordinary memory operation. -/
def memoryExit (pc : Fin p) : TeamMemoryCallback.Op r → TeamOpcode.Exit p r a
  | .load dst addr => .native (.read dst addr pc)
  | .store addr src => .native (.write addr src pc)

/-- The real loop takes one ordinary memory instruction all the way to its common
resume label. It consumes the previous word's bits, emits the pair, commits the
new register file, and preserves every countdown and the probe timestamp. -/
theorem memory_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (pc : Fin p) (op : TeamMemoryCallback.Op r) (old : Word w) (suffix : List Bool)
    {s : Stacks (Port r k (m*g))} (h : Ready hw H rs s) (pub : Fin k → Word w)
    (state : TeamOpcode.State w p r) (meter : Fin 6 → Word w) (tick cap : Word w)
    (clock : s ∘ Port.clock = TeamLocalClock.banks pub state.logged meter cap (wordBits tick))
    (free : rs.length+2 ≤ 4*H) :
    ∃ t out, t ≤ 186*w+227 ∧ StackRuns (replay (Loop.code P lib)) t
      (.clock sg (.exit (.callback (memoryExit pc op))), (wordBits old).reverse ++ suffix) s
      (Loop.resume sg pc,suffix) out ∧ Ready hw H (rs ++ TeamMemoryCallback.pair op state.reg tick old) out ∧
      out ∘ Port.clock = TeamLocalClock.banks pub
        (TeamOpcode.State.logged ⟨pc,TeamMemoryCallback.registers op state.reg old⟩) meter cap (wordBits tick) := by
  have ready := h.memoryReady (pub := pub) (reg := state.reg) (tick := tick)
    (funext fun j => congrFun clock (.isa j)) (congrFun clock .stamp) (congrFun clock .copyScratch)
  obtain ⟨t,b,ht,run,out⟩ := TeamMemoryCallback.run op old suffix ready free
  let label := Loop.Label.memory (P := P) (Q := Q) (m := m) (g := g) sg pc op
  have path := TeamLink.replay_lift run (Loop.code P lib) memory memory_injective label s (by
    intro j hj; cases j <;> first | rfl | simp [TeamMemoryCallback.code] at hj)
  have first : StackRuns (replay (Loop.code P lib)) 1
      (.clock sg (.exit (.callback (memoryExit pc op))), (wordBits old).reverse ++ suffix) s
      (label (TeamMemoryCallback.entry op), (wordBits old).reverse ++ suffix) s := by
    cases op <;> exact .cons (.goto rfl) (.nil ..)
  have last : StackRuns (replay (Loop.code P lib)) 1 (label .done,suffix) (withMemory s b)
      (Loop.resume sg pc,suffix) (withMemory s b) := .cons (.goto rfl) (.nil ..)
  rw [installStacks_eq memory_injective s (s ∘ memory) (fun _ => rfl), installMemory] at path
  refine ⟨_,_,by omega,(first.trans path).trans last,h.withMemory out,?_⟩
  funext j
  cases j with
  | isa j => exact congrFun out.registers j
  | stamp => exact out.time
  | copyScratch => exact out.tmp
  | meter j => exact congrFun clock (.meter j)
  | maxBurst => exact congrFun clock .maxBurst

end TeamSite.Work

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteChunk
section


/-! # Charged local instruction paths before the handoff

A local execution records each fetched action, its complete old-word and choice
payload, and the native sign at its successor. The processor keeps these data
private. Its two countdowns, incoming control, and exact outgoing control are
sufficient to concatenate the executions of successive blocks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape TeamRAM TeamTapeHandoff

variable {w p r : ℕ}

/-- Each physical instruction reads its guessed old words first, followed by its
own RAM or private choices. -/
def eventBits (e : Event w) : List Bool := TeamBurstProbe.choices e.old ++ e.choices

/-- Complete choice spelling of one local block, with empty deterministic events included. -/
def chunkBits (es : List (Event w)) : List Bool := es.flatMap eventBits

/-- Finite control spelling of each native sign. -/
def signBit : Sign → Option Bool
  | .zero => none
  | .plus => some false
  | .minus => some true

@[simp] theorem signBit_value (s : Sign) : TeamPrivateCall.sign (signBit s) = s := by cases s <;> rfl

/-- Accumulate the local instruction weights in physical finite control. -/
def chunkSign (sg : Option Bool) (es : List (Event w)) : Option Bool :=
  es.foldl (fun s e => Loop.times s (signBit e.sign)) sg

/-- The actual sign accumulator returns the product of all native event weights,
including a private call returning zero. -/
theorem chunkSign_value (sg : Option Bool) (es : List (Event w)) :
    (TeamPrivateCall.sign (chunkSign sg es)).value =
      (TeamPrivateCall.sign sg).value * (es.map (fun e => e.sign.value)).prod := by
  induction es generalizing sg with
  | nil => simp [chunkSign]
  | cons e es ih =>
    change (TeamPrivateCall.sign (chunkSign (Loop.times sg (signBit e.sign)) es)).value = _
    simp [ih, Loop.value_times, mul_assoc]

/-- A finite sequence of locally executed signed instructions inside one guarded
block. The countdown and burst bound are checked on every transition. -/
inductive Chunk (P : TeamOpcode.State w p r → Instr w (TeamOpcode.State w p r)) :
    TeamOpcode.State w p r → Window w → List (Event w) → TeamOpcode.State w p r → Window w → Prop
  | nil (s c) : Chunk P s c [] s c
  | cons {s c e next es last fin} (action : (P s).action = some e.action)
      (advance : (P s).advance e.choices e.old = some (next,e.sign))
      (fits : c.Fits e.action.extra) (cap : e.action.extra ≤ c.cap.val)
      (rest : Chunk P next (c.charge e.action.extra) es last fin) :
      Chunk P s c (e::es) last fin

variable {P : TeamOpcode.State w p r → Instr w (TeamOpcode.State w p r)}
variable {s next last : TeamOpcode.State w p r} {c fin : Window w} {es : List (Event w)}

/-- A guarded segment can be followed by any locally valid accepting continuation. -/
theorem Chunk.append_local (h : Chunk P s c es last fin) {tail : List (Event w)}
    (rest : Local P last tail) : Local P s (es++tail) := by
  induction h with
  | nil => exact rest
  | cons action advance _ _ _ ih => exact ⟨action,_,advance,ih rest⟩

/-- Every processor segment has the same integer clock and countdowns as its summed
native charge. The cap remains the supplied read-only word. -/
theorem Chunk.clock (h : Chunk P s c es last fin) (safe : c.Safe) :
    cost es ≤ c.block.val ∧ cost es ≤ c.global.val ∧ fin.Safe ∧
      fin.block.val = c.block.val-cost es ∧ fin.global.val = c.global.val-cost es ∧
      fin.elapsed.val = c.elapsed.val+cost es ∧ fin.cap = c.cap := by
  induction h with
  | nil => simp [cost, RAMBuckets.cost, safe]
  | @cons s c e next es last fin act go fits cap tail ih =>
    obtain ⟨hb,hg,ht,hs⟩ := c.charged_values e.action.extra safe fits
    obtain ⟨rb,rg,rs,fb,fg,ft,fc⟩ := ih hs
    obtain ⟨lb,lg⟩ := fits
    rw [hb] at rb fb
    rw [hg] at rg fg
    rw [ht] at ft
    rw [show cost (e::es) = 1+e.action.extra+cost es from rfl]
    exact ⟨by omega, by omega, rs, by omega, by omega, by omega, fc⟩

/-- Form the maximal processor prefix of a complete locally valid path. Native
branch identities and all guessed values are preserved through the greedy split. -/
theorem chunk_of_prefix {front tail : List (Event w)}
    (valid : Local P s (front++tail)) (bound : ∀ e ∈ front, e.action.extra ≤ c.cap.val)
    (block : cost front ≤ c.block.val) (global : cost front ≤ c.global.val) (safe : c.Safe) :
    ∃ last fin, Chunk P s c front last fin ∧ Local P last tail := by
  induction front generalizing s c with
  | nil => exact ⟨s,c,.nil ..,valid⟩
  | cons e es ih =>
    obtain ⟨ha, next, hn, rest⟩ := valid
    have hcost : cost (e::es) = 1+e.action.extra+cost es := rfl
    rw [hcost] at block global
    have fits : c.Fits e.action.extra := ⟨by omega,by omega⟩
    obtain ⟨hb,hg,_,hs⟩ := c.charged_values e.action.extra safe fits
    obtain ⟨last, fin, run, rem⟩ := ih (s := next) (c := c.charge e.action.extra) rest
      (fun f hf => bound f (List.mem_cons_of_mem e hf)) (by rw [hb]; omega) (by rw [hg]; omega) hs
    exact ⟨last,fin,.cons ha hn fits (bound e (by simp)) run,rem⟩

end TeamSite

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteProcessorWeight
section


/-! # Finite-field weights on the actual team processor

The field accumulator changes only on a successful native private halt, where
the finite control still holds the routine number, native state and all scanned
symbols. The signed block subsequently incorporates that halt's sign.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamPrivateTape UniversalMachine Filter
variable {Q Γ : Type} {p r k a m g : ℕ} {F : Type*} [Field F] [Fintype F]

/-- Each routine's arbitrary field output depends on its true scanned symbols
and native terminal state and sign. -/
abbrev Returns (Q Γ F : Type*) (m a : ℕ) := Fin a → FieldSelect.Return Q Γ F m

/-- Decode the live finite-control head bits into the native symbol on every tape. -/
noncomputable def symbols (A : Alphabet Γ g) (bits : Fin (m*g) → Bool) : Fin m → Γ :=
  fun i => A.read (fun j => bits (finProdFinEquiv (i,j)))

omit [Field F] [Fintype F] in
/-- Decoding synchronized track heads reads precisely the original symbols. -/
theorem symbols_tracks (A : Alphabet Γ g) (ts : Fin m → SymbolTape Γ) :
    symbols A (heads (tracks A ts)) = fun i => (ts i).head := by
  funext i
  simpa only [symbols,heads,tracks,Equiv.symm_apply_apply,SymbolTape.track] using A.read_bits (ts i).head

/-- Compensate the original signed halt without dividing by any scalar. -/
def signed (sg : Bool) (z : F) : F := if sg then -z else z

omit [Fintype F] in
/-- The signed terminal multiplication converts the compensating field factor
back to the exact desired value, including zero in all characteristics. -/
theorem signed_cancel (sg : Bool) (z : F) :
    signed sg z * (if sg then -1 else 1) = z := by cases sg <;> simp [signed]

/-- The factor at a private stack control. Loading, sweeping and cleanup are neutral. -/
noncomputable def privateFactor (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m) :
    TeamPrivateCompiler.Control Q m g → F
  | .run (.inl (.ready q bs)) => match (trackTable M.alphabet M.table) q bs with
    | .halt true neg => signed neg (w q (symbols M.alphabet bs) neg)
    | _ => 1
  | _ => 1

/-- The actual processor's finite-control multiplier. Every preparation, probe,
handoff and sorting instruction is neutral. -/
noncomputable def factor {P : TeamOpcode.Program p r k a} (lib : Fin a → Macro Q Γ m g)
    (w : Returns Q Γ F m a) : Processor.Label P Q m g → F
  | .block (.loop _ (.privateCall _ j _ q)) => privateFactor (lib j) (w j) q
  | _ => 1

/-- The signed endpoint value retained by the final sorter. -/
def terminal {P : TeamOpcode.Program p r k a} (q : Processor.Label P Q m g) : F :=
  if Processor.negative q then -1 else 1

/-- The unchanged processor instruction table with a finite field accumulator. -/
noncomputable def code (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) :=
  FieldStack.productCode (Processor.code P lib) (factor lib w)

/-- Literal field program carrying the ordinary local validator and the finite accumulator. -/
noncomputable def machine [Fintype Q] (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (w : Returns Q Γ F m a) : UniversalMachine.Program :=
  FieldStack.clockedMachine TeamSite.Layout.input 36 (code P lib w)
    (FieldStack.productOutput (factor lib w) terminal) (Processor.start,Fintype.equivFin F 1)

/-- At the actual processor exponent 36, its field universal tensor on every
physical payload agrees with the weighted value of the original instruction table. -/
theorem eventually_value [Fintype Q] (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (w : Returns Q Γ F m a) :
    ∀ᶠ n : ℕ in atTop, ∀ payload : Word, let raw := programPrefix (machine P lib w) ++ payload
      raw.length = n → FPath.U F raw.get = FieldStack.productPaths (Processor.code P lib)
        (factor lib w) terminal (n^36) Processor.start (StackCompiler.labeledInput TeamSite.Layout.input raw) := by
  filter_upwards [FieldStack.eventually_prefix_value TeamSite.Layout.input 36 (by decide) (by decide)
    (code P lib w) (FieldStack.productOutput (factor lib w) terminal) (Processor.start,Fintype.equivFin F 1)] with n hn
  intro payload raw h
  simpa only [raw,machine,code,FieldStack.productCode_value,one_mul] using hn payload h

end FieldProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamContractionReadout
section


/-! # Signed contraction of the actual compiled team processor

The universal coefficients on the actual slot layout expand as a sum over the
true shared links and independent accepted finite replay scripts of the complete
processor table. Zero-weight native RAM executions may be discarded exactly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape UniversalMachine Diagonal
open scoped BigOperators Classical

variable {R r t d link inner n p regs pub a m g : ℕ} {Edge Q Γ : Type}

/-- Genuine accepting replay choices at all processors of a team on one common physical
assignment, for the compiled initialization, endpoint, record closure and sorting table. -/
abbrev SiteWitness (G : Wiring R r t d link inner n Edge) (P : TeamOpcode.Program p regs pub a)
    (lib : Fin a → TeamSite.Macro Q Γ m g) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (team : Fin (R+1)) :=
  Σ int : Edge → Bool, (j : Fin r) → ↥(physicalLeaves G TeamSite.Layout.input
    (TeamSite.Processor.code P lib) TeamSite.Processor.negative TeamSite.Processor.start 36 pin ext int team j)

/-- Product of the actual signed terminal values at every processor, after all physical
checks pass. -/
def siteWeight {G : Wiring R r t d link inner n Edge} {P : TeamOpcode.Program p regs pub a}
    {lib : Fin a → TeamSite.Macro Q Γ m g} {pin ext team} (z : SiteWitness G P lib pin ext team) : ℤ :=
  ∏ j, TeamTape.haltWeight true (z.2 j).val.2

/-- An accepting physical leaf always has sign one or minus one, even when the RAM model
also permits a valid branch with absorbed zero weight. -/
theorem siteWeight_ne_zero {G : Wiring R r t d link inner n Edge} {P : TeamOpcode.Program p regs pub a}
    {lib : Fin a → TeamSite.Macro Q Γ m g} {pin ext team} (z : SiteWitness G P lib pin ext team) : siteWeight z ≠ 0 := by
  unfold siteWeight
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  cases (z.2 j).val.2 <;> decide

/-- One length threshold gives the actual signed finite-witness sum simultaneously on
every team, for the complete site processor's fixed literal program. -/
theorem eventually_processor_witnesses [Fintype Q] (P : TeamOpcode.Program p regs pub a)
    (lib : Fin a → TeamSite.Macro Q Γ m g) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (R r t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (TeamSite.Processor.machine P lib) →
      ∀ pin ext team, G.value pin ext team = ∑ z : SiteWitness G P lib pin ext team, siteWeight z := by
  filter_upwards [eventually_replay_value TeamSite.Layout.input 36 (by decide) (by decide)
    (TeamSite.Processor.code P lib) TeamSite.Processor.negative TeamSite.Processor.start] with n he
  intro R r t d link inner Edge _ G h pin ext team
  exact (he R r t d link inner Edge G h pin ext team).trans (Fintype.sum_sigma' _).symm

/-- The full paper contraction over actual raw wire bits splits into true external
transmissions and one signed product of finite machine leaves per team. -/
theorem eventually_processor_contraction [Fintype Q] (P : TeamOpcode.Program p regs pub a)
    (lib : Fin a → TeamSite.Macro Q Γ m g) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (R r t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (TeamSite.Processor.machine P lib) →
      ∀ pin, signedContraction G.slot pin =
        ∑ ext, ∏ team, ∑ z : SiteWitness G P lib pin ext team, siteWeight z := by
  filter_upwards [eventually_processor_witnesses P lib] with n he
  intro R r t d link inner Edge _ G h pin
  rw [G.contraction_eq]
  exact Finset.sum_congr rfl fun ext _ => Finset.prod_congr rfl fun team _ => he R r t d link inner Edge G h pin ext team

/-- Genuine native accepting paths of nonzero weight, retaining exact branch scripts,
all executed instructions and true old words. -/
abbrev NonzeroPath {w : ℕ} {S : Type*} (M : MachineInput w S) (ticks burst privateClock : ℕ) :=
  {p : NativePath M ticks burst privateClock // pathWeight p.val ≠ 0}

/-- Removing the genuine zero-weight paths gives exactly the same native integer signed
count. This is the source-side indexing used when matching actual accepting U* leaves. -/
theorem nativeValue_nonzero {w : ℕ} {S : Type*} (M : MachineInput w S) (ticks burst privateClock : ℕ) :
    letI := Fintype.ofFinite (NativePath M ticks burst privateClock)
    nativeValue M ticks burst privateClock = ∑ p : NonzeroPath M ticks burst privateClock, pathWeight p.val.val := by
  let := Fintype.ofFinite (NativePath M ticks burst privateClock)
  unfold nativeValue
  have he := Fintype.sum_subtype_add_sum_subtype (fun p : NativePath M ticks burst privateClock => pathWeight p.val ≠ 0)
    (fun p => pathWeight p.val)
  rw [← he]
  exact add_eq_left.mpr (Finset.sum_eq_zero fun p _ => not_ne_iff.mp p.property)

end TeamContraction

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteProcessorSort
section


/-! # Signed terminal validation of the actual emitted record buffer

Closing a processor's physical buffer and running the sorter preserves the incoming
path sign precisely when all of that owner's comparison and boundary checks succeed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape RAMSerialization Layout TeamTapeSorting
open scoped Classical

variable {Q Γ : Type} {p r k a m g d e w n : ℕ}

/-- Stream positions needed by the physical sorter, apart from the shared record buffer. -/
structure RouteReady (n : ℕ) (f : Fields d e w) (v : Word d) (other : Option (Word d))
    (s : Stacks (Layout.Port r k (m*g))) : Prop where
  literal : ∃ tail, s metadata = TeamTapeInputRoute.metadataBits n e w v other ++ tail
  wires : ∃ rest, s incident = TeamTapeInputRoute.ownerBits f v other ++ rest
  width : (s (.route (.inr TeamTapeInputRoute.widthSource))).length = w
  bucket : (s (.route (.inr TeamTapeInputRoute.bucket))).length = 2^e
  suffix : s (.route (.inr .suffixSize)) = []
  bits : s (entry (.inl .bits)) = []
  high : s (entry (.inl .high)) = []
  tmp : s (entry (.inl .scratch)) = []
  count : s (.route (.inr (.work .count))) = []
  scratch : s (.route (.inr (.work .tmp))) = []
  post : ∀ b i, s (.route (.inr (.post b i))) = []
  guard : ∀ i, s (.route (.inl i)) = []

/-- The router's fixed input fields are separate from all word-record destinations. -/
theorem RouteReady.installBuffer {f : Fields d e w} {v other}
    {s : Stacks (Layout.Port r k (m*g))} (ready : RouteReady n f v other s) (b : Stacks RecordBuffer.Port) :
    RouteReady n f v other (installStacks buffer s b) := by
  have eq {j : Layout.Port r k (m*g)} (h : ∀ i, buffer i ≠ j) :=
    installStacks_outside s b h
  rcases ready.literal with ⟨t,ht⟩; rcases ready.wires with ⟨z,hz⟩
  constructor
  · exact ⟨t,(eq (by simp)).trans ht⟩
  · exact ⟨z,(eq (by simp)).trans hz⟩
  · rw [eq (by simp)]; exact ready.width
  · rw [eq (by simp)]; exact ready.bucket
  · exact (eq (by simp)).trans ready.suffix
  · exact (eq (by simp)).trans ready.bits
  · exact (eq (by simp)).trans ready.high
  · exact (eq (by simp)).trans ready.tmp
  · exact (eq (by simp)).trans ready.count
  · exact (eq (by simp)).trans ready.scratch
  · exact fun j i => (eq (by simp)).trans (ready.post j i)
  · exact fun i => (eq (by simp)).trans (ready.guard i)

private theorem constant_paths {K S : Type} [DecidableEq K] (C : StackCode K S) (sg : Option Bool)
    (t : ℕ) (q : S) (s : Stacks K) :
    TeamStack.paths (withWeight sg C) (fun _ => sg.getD false) t q s = (TeamPrivateCall.sign sg).value * (stackPaths C t q s : ℤ) := by
  induction t generalizing q s with
  | zero => simp [TeamStack.paths,stackPaths]
  | succ t ih =>
    rw [TeamStack.paths,stackPaths]
    rw [show withWeight sg C q = (match C q with | .halt b => .halt (b && sg.isSome) | op => op) from rfl]
    cases C q with
    | halt b => rcases sg with _ | (_ | _) <;> cases b <;> rfl
    | choose l r => simp [ih,mul_add]
    | _ => exact ih ..

/-- With a closed canonical block, the actual two-lane terminal count is the sign times
the owner validity indicator. This checks arbitrary physical wire assignments. -/
theorem sort_value (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (sg : Option Bool)
    (n : ℕ) (hw₂ : 2 ≤ w) (cap : 2^d*2^e < 2^w) (f : Fields d e w) (v : Word d)
    (other : Option (Word d)) (rows : Word d → List (WordRecord w))
    (empty : ∀ u, other = some u → rows u = []) (s : Stacks (Layout.Port r k (m*g)))
    (ready : RouteReady n f v other s) (hd : d ≤ n) (hw : w ≤ n) (hc : 2^e ≤ n)
    (hL : TeamTapeInputRoute.comparisonSize d e w ≤ n)
    (closed : s (buffer .output) = List.ofFn ((blockFormat (2^e) hw₂).encode (RecordBuffer.slots (2^e) (rows v))))
    (fuel : ℕ) (budget : 600*(n+1)^2+2*siteBudget d e w+1 ≤ fuel) :
    TeamStack.paths (code P lib) negative fuel (.sort sg (some TeamTapeInputRoute.Verify.processor.body.entry)) s =
      if TeamTapeInputRoute.Verify.ownerValid hw₂ cap f (rowInput e rows) v other then (TeamPrivateCall.sign sg).value else 0 := by
  let raw := s ∘ Layout.Port.route ∘ Sum.inr
  have eq : s ∘ Layout.Port.route = TeamTapeInputRoute.Verify.initial raw := by
    funext i; cases i with | inl i => exact ready.guard i | inr i => rfl
  rcases ready.literal with ⟨tail, hi⟩; rcases ready.wires with ⟨rest, hs⟩
  have sorter := (TeamTapeInputRoute.Verify.processor_spec n hw₂ cap f v other rows empty raw tail rest hd hw hc hL
    hi hs ready.width ready.bucket ready.suffix ready.bits ready.high ready.tmp ready.count
    ready.scratch ready.post closed fuel budget).1 (fun _ _ => 0)
  have lift := TeamGuard.paths_lift (src := withWeight sg TeamTapeInputRoute.Verify.processor.body.standalone) (target := code P lib)
    (neg := fun _ => sg.getD false) (neg' := negative) Layout.Port.route (fun _ _ h => Layout.Port.route.inj h)
    (.sort sg) s (fun _ => rfl) (fun _ => rfl) fuel (some TeamTapeInputRoute.Verify.processor.body.entry) (TeamTapeInputRoute.Verify.initial raw)
  rw [installStacks_eq (fun _ _ h => Layout.Port.route.inj h) s (TeamTapeInputRoute.Verify.initial raw) (congrFun eq)] at lift
  rw [lift,constant_paths,Routine.stackPaths_close]
  simp only [Bool.toNat_false,ite_self]
  refine (congrArg (fun z : ℕ => (TeamPrivateCall.sign sg).value*(z : ℤ)) sorter).trans ?_
  split <;> simp_all

/-- All of the shared records, with canonical padding, are sent to that same physical
terminal checker. The time spent closing is explicit. -/
theorem closeSort_value (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (sg : Option Bool)
    (n : ℕ) (hw₂ : 2 ≤ w) (cap : 2^d*2^e < 2^w) (f : Fields d e w) (v : Word d)
    (other : Option (Word d)) (rows : Word d → List (WordRecord w))
    (empty : ∀ u, other = some u → rows u = []) (s : Stacks (Layout.Port r k (m*g)))
    (ready : RouteReady n f v other s) (hd : d ≤ n) (hw : w ≤ n) (hc : 2^e ≤ n)
    (hL : TeamTapeInputRoute.comparisonSize d e w ≤ n)
    (records : RecordBuffer.Holds hw₂ (2^e) (rows v) (s ∘ buffer))
    (fuel : ℕ) (budget : 600*(n+1)^2+2*siteBudget d e w+1 ≤ fuel) :
    let t := (4*2^e-(rows v).length)*(25*w+12)+1+(2*(4*2^e*5*w)+1)
    TeamStack.paths (code P lib) negative (fuel+t) (.close sg RecordBuffer.close.body.entry) s =
      if TeamTapeInputRoute.Verify.ownerValid hw₂ cap f (rowInput e rows) v other then (TeamPrivateCall.sign sg).value else 0 := by
  intro t
  let out := Function.update (Function.update (Function.update (s ∘ buffer) .remaining []) .reverseBuffer [])
    .output (Boundary.blockBytes (List.ofFn (SortReplay.emittedBlock hw₂ e (rows v))))
  have hclose := SortReplay.close_emittedBlock records
  have inj : Function.Injective (buffer (r := r) (k := k) (d := m*g)) := by intro i j he; simpa using he
  have hr := TeamLink.routine hclose (code P lib) buffer inj (.close sg)
    (.sort sg (some TeamTapeInputRoute.Verify.processor.body.entry)) s (fun _ => rfl)
  rw [installStacks_eq inj s (s ∘ buffer) (fun _ => rfl)] at hr
  rw [TeamGuard.runs_paths hr negative fuel]
  apply sort_value P lib sg n hw₂ cap f v other rows empty (installStacks buffer s out)
    (ready.installBuffer _) hd hw hc hL _ fuel budget
  rw [installStacks_at inj]
  rw [show out .output = Boundary.blockBytes (List.ofFn (SortReplay.emittedBlock hw₂ e (rows v))) from Function.update_self ..]
  exact SortReplay.emittedBlock_bytes ..

end TeamSite.Processor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0258x4
section


-- SOURCE OAI.Computability.BorderVNP.FiniteProcessorWeightSegments
section
/-! # Neutral loader, track sweeps and cleanup in the field processor

The accumulated field element is carried by the same elementary transitions of
the existing private compiler. Only an accepting ready row will change it.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP.RAMTape TeamSite TeamPrivateTape TeamPrivateFragment

variable {Q Γ : Type} {m g : ℕ} {F : Type*} [Field F] [Fintype F]

/-- Field instrumentation of the exact private compiler before its installation. -/
noncomputable def privateCode (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m) :=
  FieldStack.productCode (TeamPrivateCompiler.code M.alphabet M.digit M.inputTape M.table M.start) (privateFactor M w)

omit [Field F] in
theorem rename_acc {K L Q R : Type} (op : StackOp K Q) (ports : K → L) (labels : Q → R) (acc : F) :
    (op.rename ports labels).rename id (fun q => (q,Fintype.equivFin F acc)) =
      op.rename ports (fun z => (labels z,Fintype.equivFin F acc)) := by cases op <;> rfl

/-- The synchronized tracks update and move at the signed compiler's original cost.
No control internal to this sweep updates the field value. -/
theorem sweep (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m) (c : Command Q (m*g))
    (t : Fin (m*g) → Track) (acc : F) :
    StackRuns (privateCode M w) (2*(m*g)+1)
      (.run (.inl (.sweep c 0 (heads t))),Fintype.equivFin F acc) (TeamPrivateValue.ambient t)
      (.run (.inl (.ready c.next (heads (c.apply t)))),Fintype.equivFin F acc) (TeamPrivateValue.ambient (c.apply t)) := by
  let T := trackTable M.alphabet M.table
  let dummy : Table Q (m*g) := fun _ _ => .halt false false
  let label := fun q : State Q (m*g) => (TeamPrivateCompiler.Control.run (.inl q),Fintype.equivFin F acc)
  have r := (sweep_run dummy c t).lift Sum.inr Sum.inr_injective label (TeamPrivateValue.ambient t) (target := privateCode M w) (by
    intro q hc
    have neutral : privateFactor M w (.run (.inl q)) = 1 := by
      cases q <;> first | rfl | simp [dummy,TeamPrivateTape.code] at hc
    have same : TeamPrivateTape.code T q = TeamPrivateTape.code dummy q := by
      cases q <;> first | rfl | simp [dummy,TeamPrivateTape.code] at hc
    simp only [privateCode,FieldStack.productCode,label,Equiv.symm_apply_apply,neutral,mul_one,
      TeamPrivateCompiler.code,TeamPrivateFragment.rows]
    dsimp only [T] at same
    rw [same]
    cases op : TeamPrivateTape.code dummy q <;> first
      | exact rename_acc _ _ _ _
      | simp [op,StackOp.returns] at hc)
  simpa only [TeamPrivateValue.install_eq,label] using r

/-- All private cleanup ports are cleared with the accumulator preserved. -/
theorem cleanup (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m) (out : Option Bool)
    (t : Fin (m*g) → Track) (acc : F) :
    StackRuns (privateCode M w) (TeamPrivateCleanup.steps (bank t))
      (.run (.inr (out,(TeamPrivateCleanup.all (Port (m*g))).body.entry)),Fintype.equivFin F acc) (TeamPrivateValue.ambient t)
      (.result out,Fintype.equivFin F acc) (fun _ => []) := by
  let label : (TeamPrivateCleanup.all (Port (m*g))).State → FieldStack.ProductState (TeamPrivateCompiler.Control Q m g) F := fun z =>
    (TeamPrivateCompiler.Control.run (.inr (out,z)),Fintype.equivFin F acc)
  have r := TeamPrivateCleanup.all_linked (privateCode M w) Sum.inr Sum.inr_injective label
    (.result out,Fintype.equivFin F acc) (TeamPrivateValue.ambient t) (by
    intro q
    simp only [privateCode,FieldStack.productCode,label,privateFactor,Equiv.symm_apply_apply,mul_one,
      TeamPrivateCompiler.code,TeamPrivateFragment.rows,rename_acc]
    congr 1
    funext v
    cases v <;> rfl)
  have he : installStacks Sum.inr (TeamPrivateValue.ambient t) (fun _ => []) = fun _ => [] := by
    funext k; cases k with
    | inl b => rw [installStacks_outside (hl := fun _ => Sum.inr_ne_inl)]; rfl
    | inr p => rw [installStacks_at Sum.inr_injective]
  rwa [he] at r

/-- The physical loader accepts any binary word, preserving the current field element. -/
theorem load (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m) (bits : List Bool) (acc : F) :
    let t := tracks M.alphabet (input M.alphabet.blank M.digit M.inputTape bits)
    StackRuns (privateCode M w) (TeamPrivateInput.steps g bits)
      (.load .start,Fintype.equivFin F acc) (TeamPrivateInput.initial bits)
      (.run (.inl (.ready M.start (heads t))),Fintype.equivFin F acc) (TeamPrivateValue.ambient t) := by
  let lab : TeamPrivateInput.State g → FieldStack.ProductState (TeamPrivateCompiler.Control Q m g) F := fun z => (TeamPrivateCompiler.Control.load z,Fintype.equivFin F acc)
  let enter : (Fin (m*g) → Bool) → FieldStack.ProductState (TeamPrivateCompiler.Control Q m g) F := fun bs => (TeamPrivateCompiler.Control.run (.inl (.ready M.start bs)),Fintype.equivFin F acc)
  apply TeamPrivateInput.native_runs M.alphabet M.digit M.inputTape bits (privateCode M w) lab enter
  intro q hc
  have eq (v : TeamPrivateInput.State g) :
      TeamPrivateInput.withHead M.alphabet M.digit M.inputTape lab enter v =
      (TeamPrivateInput.withHead M.alphabet M.digit M.inputTape TeamPrivateCompiler.Control.load
        (fun bs => .run (.inl (.ready M.start bs))) v,Fintype.equivFin F acc) := by cases v <;> rfl
  have hload : TeamPrivateInput.withHead M.alphabet M.digit M.inputTape lab enter q = lab q := by
    cases q <;> first | rfl | simp [TeamPrivateInput.code] at hc
  rw [hload]
  simp only [privateCode,FieldStack.productCode,lab,privateFactor,Equiv.symm_apply_apply,mul_one,
    TeamPrivateCompiler.code,rename_acc]
  congr 1
  funext v
  exact (eq v).symm

end FieldProcessor

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteProcessorWeightPrivate
section
/-! # Accumulated field products along native private paths

All choices of a bounded native path replay on the same input and at the
original elementary clock. Its sole field update occurs at the native halt,
before the private workspace is cleared.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP.RAMTape TeamSite TeamPrivateTape TeamPrivateFragment


variable {Q Γ : Type} {m g d : ℕ} {F : Type*} [Field F] [Fintype F]

/-- Decode the arbitrary field value on the synchronized native bit tracks. -/
def trackReturn (T : Table Q d) (w : Q → (Fin d → Bool) → Bool → F) :
    ℕ → Q → (Fin d → Track) → List Bool → Option F
  | 0, _, _, _ => none
  | f+1, q, ts, bs => match T q (heads ts) with
    | .halt ok neg => if ok && bs.isEmpty then some (w q (heads ts) neg) else none
    | .one c => trackReturn T w f c.next (c.apply ts) bs
    | .two l h => match bs with
      | [] => none
      | b :: tail => let c := if b then h else l; trackReturn T w f c.next (c.apply ts) tail

omit [Field F] [Fintype F] in
/-- The field-valued native observation is the same on symbol tapes and their synchronized tracks. -/
theorem trackReturn_eq (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m)
    (f : ℕ) (q : Q) (ts : Fin m → SymbolTape Γ) (bs : List Bool) :
    trackReturn (trackTable M.alphabet M.table) (fun q h b => w q (symbols M.alphabet h) b)
      f q (tracks M.alphabet ts) bs =
      FieldSelect.nativeReturn M.table M.alphabet.blank w f q ts bs := by
  induction f generalizing q ts bs with
  | zero => rfl
  | succ f ih =>
    have sym := symbols_tracks M.alphabet ts
    change (fun i : Fin m => M.alphabet.read (fun j => heads (tracks M.alphabet ts) (finProdFinEquiv (i,j)))) =
      (fun i => (ts i).head) at sym
    cases h : M.table q (fun i => (ts i).head) with
    | halt ok sg => simp only [trackReturn,FieldSelect.nativeReturn,trackTable,sym,h,symbols_tracks]
    | one c => simp only [trackReturn,FieldSelect.nativeReturn,trackTable,sym,h,tracks_apply]; exact ih ..
    | two l r =>
      cases bs with
      | nil => simp only [trackReturn,FieldSelect.nativeReturn,trackTable,sym,h]
      | cons b bs =>
        cases b <;> simp only [trackReturn,FieldSelect.nativeReturn,trackTable,sym,h,Bool.false_eq_true,
          ite_false,ite_true,tracks_apply] <;> exact ih ..

/-- The adjustment applied at the unique native terminal. A native rejection
keeps the field accumulator while the original signed validator records rejection. -/
def adjustment (out : Option Bool) (ret : Option F) : F :=
  match out,ret with
  | some sg, some v => signed sg v
  | _, _ => 1

theorem ready_run (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m)
    {n q t bs out u} (h : Run (trackTable M.alphabet M.table) n q t bs out u) (fuel : ℕ) (hf : n < fuel)
    (acc : F) (suffix : List Bool) :
    let ret := trackReturn (trackTable M.alphabet M.table) (fun q h b => w q (symbols M.alphabet h) b) fuel q t bs
    StackRuns (replay (privateCode M w)) (n*(2*(m*g)+2)+1+TeamPrivateCleanup.steps (bank u))
      ((.run (.inl (.ready q (heads t))),Fintype.equivFin F acc),bs++suffix) (TeamPrivateValue.ambient t)
      ((.result out,Fintype.equivFin F (acc * adjustment out ret)),suffix) (fun _ => []) := by
  induction h generalizing fuel with
  | @stop q t ok sg op =>
    cases fuel with
    | zero => omega
    | succ f =>
      let out := if ok then some sg else none
      let delta := if ok then signed sg (w q (symbols M.alphabet (heads t)) sg) else 1
      have row : privateCode M w (.run (.inl (.ready q (heads t))),Fintype.equivFin F acc) =
          .goto (.run (.inr (out,(TeamPrivateCleanup.all (Port (m*g))).body.entry)),Fintype.equivFin F (acc*delta)) := by
        cases ok <;> simp [privateCode,FieldStack.productCode,privateFactor,TeamPrivateCompiler.code,
          TeamPrivateFragment.rows,TeamPrivateTape.code,TeamPrivateTape.negative,op,delta,out,StackOp.rename]
      have r := replay_segment (cleanup M w out t (acc*delta)) suffix
      have first := StackRuns.cons (StackStep.goto (q := ((.run (.inl (.ready q (heads t))),Fintype.equivFin F acc),suffix)) (by simp [replay,row])) r
      cases ok <;> simpa only [trackReturn,op,adjustment,Bool.false_and,Bool.true_and,List.isEmpty_nil,
        Bool.false_eq_true,ite_false,ite_true,Nat.zero_mul,Nat.zero_add,List.nil_append,Nat.add_comm 1,
        delta,out,mul_one] using first
  | @one q t c n bs out u op _ ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have row : privateCode M w (.run (.inl (.ready q (heads t))),Fintype.equivFin F acc) =
          .goto (.run (.inl (.sweep c 0 (heads t))),Fintype.equivFin F acc) := by
        simp [privateCode,FieldStack.productCode,privateFactor,TeamPrivateCompiler.code,TeamPrivateFragment.rows,
          TeamPrivateTape.code,op,StackOp.rename]
      have tail := (replay_segment (sweep M w c t acc) (bs++suffix)).trans (ih f (by omega))
      rw [show (n+1)*(2*(m*g)+2)+1+TeamPrivateCleanup.steps (bank u) =
        ((2*(m*g)+1)+(n*(2*(m*g)+2)+1+TeamPrivateCleanup.steps (bank u)))+1 by ring]
      simpa only [trackReturn,op] using StackRuns.cons (StackStep.goto (by simp [replay,row])) tail
  | @two q t l r n bs out u b op _ ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      let c := if b then r else l
      have row : privateCode M w (.run (.inl (.ready q (heads t))),Fintype.equivFin F acc) =
          .choose (.run (.inl (.sweep l 0 (heads t))),Fintype.equivFin F acc)
            (.run (.inl (.sweep r 0 (heads t))),Fintype.equivFin F acc) := by
        simp [privateCode,FieldStack.productCode,privateFactor,TeamPrivateCompiler.code,TeamPrivateFragment.rows,
          TeamPrivateTape.code,op,StackOp.rename]
      have tail := (replay_segment (sweep M w c t acc) (bs++suffix)).trans (ih f (by omega))
      rw [show (n+1)*(2*(m*g)+2)+1+TeamPrivateCleanup.steps (bank u) =
        ((2*(m*g)+1)+(n*(2*(m*g)+2)+1+TeamPrivateCleanup.steps (bank u)))+1 by ring]
      simp only [trackReturn,op]
      apply StackRuns.cons _ tail
      apply StackStep.goto
      cases b <;> simp [replay,row,c]

/-- The entire field-instrumented private execution starts at raw input and ends
with cleared stacks. It has the same clock and consumes precisely the same bits
as the native private path, with its real symbol-level value in the accumulator. -/
theorem private_run (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m) (raw : List Bool)
    {n choices out u} (h : Run (trackTable M.alphabet M.table) n M.start
      (tracks M.alphabet (input M.alphabet.blank M.digit M.inputTape raw)) choices out u)
    (fuel : ℕ) (hf : n < fuel) (acc : F) (suffix : List Bool) :
    let ret := FieldSelect.nativeReturn M.table M.alphabet.blank w fuel M.start
      (input M.alphabet.blank M.digit M.inputTape raw) choices
    StackRuns (replay (privateCode M w))
      (TeamPrivateInput.steps g raw + (n*(2*(m*g)+2)+1+TeamPrivateCleanup.steps (bank u)))
      ((.load .start,Fintype.equivFin F acc),choices++suffix) (TeamPrivateInput.initial raw)
      ((.result out,Fintype.equivFin F (acc * adjustment out ret)),suffix) (fun _ => []) := by
  have hrun := ready_run M w h fuel hf acc suffix
  dsimp only at hrun ⊢
  rw [trackReturn_eq] at hrun
  exact (replay_segment (load M w raw acc) (choices++suffix)).trans hrun

end FieldProcessor

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteProcessorBank
section


/-! # Shared processor stacks after parsing the physical input

Time-zero initialization writes directly to the same record buffer used by ordinary
instructions and private calls. The fixed literal fills the public words and clock
limits. The incident handoff decoder then fills the initially empty ISA registers and
elapsed clock, without changing the sorter metadata or comparison wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Bank

open VPVNP BurstRAM RAMTape Layout TeamTapeSorting
open RAMSerialization (WordRecord)

variable {r k d w : ℕ}

/-- All of the raw parser's retained stacks, with the processor work area still empty. -/
def fromEntry (s : Stacks TeamTapeInput.Entry.Port) : Stacks (Layout.Port r k d)
  | .route (.inr (.entry p)) => s p
  | _ => []

/-- Public and constant words loaded before the incident handoff is decoded.
Architectural registers and the incoming elapsed time have empty destinations. -/
def preClock (pub : Fin k → Word w) (H limit max : Word w) : Stacks (TeamLocalClock.Port r k)
  | .isa (.pub i) => wordBits (pub i)
  | .isa .persistent | .meter .persistent => wordBits (0 : Word w)
  | .meter (.reg i) => ![wordBits H,wordBits limit,[],wordBits (0 : Word w),
      wordBits (1 : Word w),wordBits (0 : Word w)] i
  | .maxBurst => wordBits max
  | _ => []

/-- Loaded clock words, unary frame geometry and the unconsumed portions of the physical
streams. All other input-parser stacks, including the actual record buffer, are retained. -/
def loaded (s : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w) (H limit max : Word w)
    (literalTail wires marks ingress egress : List Bool) : Stacks (Layout.Port r k d)
  | .route (.inr (.entry (.inl (.peek .input)))) => literalTail
  | .route (.inr (.entry (.inl (.cut .incident)))) => wires
  | .work (.clock u) => preClock pub H limit max u
  | .width => List.replicate w true
  | .frameWidth => marks
  | .incoming => ingress
  | .outgoing => egress
  | u => fromEntry s u


variable (s : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w) (H limit max : Word w)
    (literalTail wires marks ingress egress : List Bool)

/-- The three subprograms see the same pre-decoding bank. In particular the PC, each
architectural register, and the elapsed clock are empty until the frame is read. -/
theorem startup_view :
    (loaded (r := r) (d := d) s pub H limit max literalTail wires marks ingress egress ∘ endpoint ∘
      Endpoint.startup) = TeamLocalClock.Startup.input pub H limit max ingress := by
  symm
  apply installStacks_frame TeamLocalClock.Startup.codecPorts_injective
  · intro i
    cases i with
    | field i =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · refine Fin.lastCases ?_ (fun j => ?_) j <;>
          simp [TeamLocalClock.Startup.codecPorts, TeamLocalClock.Startup.fieldPort,
            Function.comp_def, Endpoint.startup, endpoint, site, loaded, preClock,
            TeamTapeHandoff.Codec.incoming]
    | _ => rfl
  · intro u hu
    cases u with
    | wire => exact (hu .wire rfl).elim
    | width => exact (hu .width rfl).elim
    | tmp => exact (hu .tmp rfl).elim
    | tag => exact (hu .tag rfl).elim
    | pc => exact (hu (.field 0) rfl).elim
    | clock x =>
      cases x with
      | isa v =>
        cases v with
        | reg j =>
          exact (hu (.field j.castSucc.succ) (by simp [TeamLocalClock.Startup.codecPorts,
            TeamLocalClock.Startup.fieldPort])).elim
        | logPort j => cases j <;> rfl
        | _ => rfl
      | meter v =>
        cases v with
        | reg j =>
          have ne : j ≠ 2 := by
            rintro rfl
            exact hu (.field (Fin.last r).succ) (by simp [TeamLocalClock.Startup.codecPorts,
              TeamLocalClock.Startup.fieldPort])
          fin_cases j <;> first | rfl | contradiction
        | logPort j => cases j <;> rfl
        | pub j => exact Fin.elim0 j
        | _ => rfl
      | _ => rfl

/-- The initial word records emitted from this site's own input tape are the starting
prefix for all subsequent read, write, and private-burst operations. -/
theorem workReady {hw : 2 ≤ w+1} {capacity a : ℕ} {bits : List Bool}
    {rs : List (WordRecord (w+1))}
    (ready : TeamTapeInputEmit.Ready hw capacity a bits rs
      (s ∘ TeamTapeInput.Entry.setupPort ∘ TeamTapeInputEmit.Setup.Port.emit)) :
    Work.Ready hw capacity rs
      (loaded (r := r) (d := d) s pub H limit max literalTail wires marks ingress egress ∘ site) := by
  refine ⟨fun _ => Nat.zero_le _, rfl, fun _ => Nat.zero_le _, ready.buffer,
    ready.fields, ?_, rfl, rfl, fun _ => rfl⟩
  intro i
  cases i <;> exact Nat.zero_le _

variable {m g n e D : ℕ}

/-- The retained sorter geometry and parser scratch prepare both virtual lanes on
the physical owner. The public and wire streams may have arbitrary unused suffixes. -/
theorem routeReady (f : Fields D e (w+1)) (v : Word D) (other : Option (Word D))
    (literal : ∃ t, literalTail = TeamTapeInputRoute.metadataBits n e (w+1) v other ++ t)
    (incident : ∃ t, wires = TeamTapeInputRoute.ownerBits f v other ++ t)
    (width : (s (.inr .start)).length = w+1) (bucket : (s (.inr .bucket)).length = 2^e)
    (bits : s (.inl .bits) = []) (high : s (.inl .high) = []) (scratch : s (.inl .scratch) = []) :
    RouteReady n f v other (loaded (r := r) (d := m*g) s pub H limit max literalTail wires marks ingress egress) :=
  ⟨literal,incident,width,bucket,rfl,bits,high,scratch,rfl,rfl,fun _ _ => rfl,fun _ => rfl⟩

end TeamSite.Processor.Bank

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape Layout TeamTapeSorting

variable {r k m g d e w n : ℕ}

/-- Endpoint work can write the record buffer but cannot change the sorter's raw
comparison wires, parameters, or parsing workspace. -/
theorem RouteReady.installEndpoint {f : Fields d e w} {v other}
    {s : Stacks (Layout.Port r k (m*g))} (ready : RouteReady n f v other s)
    (out : Stacks (Endpoint.Port r k (m*g))) :
    RouteReady n f v other (installStacks endpoint s out) := by
  have eq (u : TeamTapeInputRoute.Verify.Port) (outside : ∀ i, buffer (r := r) (k := k) (d := m*g) i ≠ Layout.Port.route u) :
      installStacks endpoint s out (.route u) = s (.route u) := by
    apply installStacks_outside
    intro j
    cases j with
    | site v =>
      cases v with
      | burst b =>
        cases b with
        | probe p =>
          cases p with
          | buffer i => exact outside i
          | _ => simp [endpoint,site]
        | _ => simp [endpoint,site]
      | _ => simp [endpoint,site]
    | _ => simp [endpoint]
  rcases ready.literal with ⟨t,ht⟩; rcases ready.wires with ⟨z,hz⟩
  refine ⟨⟨t,(eq _ (by simp)).trans ht⟩, ⟨z,(eq _ (by simp)).trans hz⟩, ?_, ?_,
    (eq _ (by simp)).trans ready.suffix, (eq _ (by simp)).trans ready.bits,
    (eq _ (by simp)).trans ready.high, (eq _ (by simp)).trans ready.tmp,
    (eq _ (by simp)).trans ready.count, (eq _ (by simp)).trans ready.scratch,
    fun b i => (eq _ (by simp)).trans (ready.post b i), fun i => (eq _ (by simp)).trans (ready.guard i)⟩
  · rw [eq _ (by simp)]; exact ready.width
  · rw [eq _ (by simp)]; exact ready.bucket

end TeamSite.Processor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteProcessorWeightRun
section


/-! # Exact field-valued private executions inside the physical validator

The compiled private routine is installed at the actual block, loop and callback
labels and the actual named work ports of the processor. Its original instruction
count and choice string are retained.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamPrivateTape TeamPrivateFragment
variable {Q Γ : Type} {p r k a m g : ℕ} {F : Type*} [Field F] [Fintype F]

/-- The private compiler ports, installed at the physical processor. -/
def ports : TeamPrivateInput.NativePort m g → TeamSite.Layout.Port r k (m*g) :=
  TeamSite.Layout.site ∘ TeamSite.privateTape

omit [Field F] [Fintype F] in
/-- Distinct work tapes remain distinct after every nested installation. -/
theorem ports_injective : Function.Injective (ports (r := r) (k := k) (m := m) (g := g)) :=
  TeamSite.Layout.site_injective.comp TeamSite.privateTape_injective

/-- Actual processor control of a private field execution, with all outer continuation
information and its current field accumulator. -/
def installed {P : TeamOpcode.Program p r k a} (last : Bool) (sg : Option Bool) (j : Fin a) (pc : Fin p)
    (s : FieldStack.ProductState (TeamPrivateCompiler.Control Q m g) F) :
    FieldStack.ProductState (Processor.Label P Q m g) F :=
  (.block (.loop last (.privateCall sg j pc s.1)),s.2)

private theorem installed_rows (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (w : Returns Q Γ F m a) (last : Bool) (sg : Option Bool) (j : Fin a) (pc : Fin p)
    (q : FieldStack.ProductState (TeamPrivateCompiler.Control Q m g) F)
    (hc : ((privateCode (lib j) (w j)) q).returns = false) :
    code P lib w (installed last sg j pc q) =
      ((privateCode (lib j) (w j)) q).rename ports (installed last sg j pc) := by
  rcases q with ⟨q,acc⟩
  cases q with
  | result out => simp [privateCode,FieldStack.productCode,TeamPrivateCompiler.code,StackOp.returns] at hc
  | load z =>
    simp only [code,FieldStack.productCode,installed,factor,Processor.code,Endpoint.code,Loop.code,
      Macro.rows,privateCode]
    cases TeamPrivateCompiler.code (lib j).alphabet (lib j).digit (lib j).inputTape (lib j).table (lib j).start (.load z) <;> rfl
  | run z =>
    simp only [code,FieldStack.productCode,installed,factor,Processor.code,Endpoint.code,Loop.code,
      Macro.rows,privateCode]
    cases TeamPrivateCompiler.code (lib j).alphabet (lib j).digit (lib j).inputTape (lib j).table (lib j).start (.run z) <;> rfl

/-- A native private path, on the actual received raw words, is replayed by the
full field processor. The accumulator records precisely the correcting factor for
that source return, and every external stack outside the call bank is preserved. -/
theorem installed_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a)
    (last : Bool) (sg : Option Bool) (j : Fin a) (pc : Fin p) (raw : List Bool)
    {n choices out u} (run : Run (trackTable (lib j).alphabet (lib j).table) n (lib j).start
      (tracks (lib j).alphabet (input (lib j).alphabet.blank (lib j).digit (lib j).inputTape raw)) choices out u)
    (fuel : ℕ) (hf : n < fuel) (acc : F) (suffix : List Bool)
    (base : Stacks (TeamSite.Layout.Port r k (m*g))) (hb : base ∘ ports = TeamPrivateInput.initial raw) :
    let ret := FieldSelect.nativeReturn (lib j).table (lib j).alphabet.blank (w j) fuel (lib j).start
      (input (lib j).alphabet.blank (lib j).digit (lib j).inputTape raw) choices
    StackRuns (replay (code P lib w)) (TeamPrivateInput.steps g raw+(n*(2*(m*g)+2)+1+TeamPrivateCleanup.steps (bank u)))
      (installed last sg j pc (.load .start,Fintype.equivFin F acc),choices++suffix) base
      (installed last sg j pc (.result out,Fintype.equivFin F (acc*adjustment out ret)),suffix)
      (installStacks ports base (fun _ => [])) := by
  intro ret
  have h := private_run (lib j) (w j) raw run fuel hf acc suffix
  have lifted := TeamLink.replay_lift h (code P lib w) ports ports_injective (installed last sg j pc)
    base (installed_rows P lib w last sg j pc)
  rwa [installStacks_eq ports_injective base (TeamPrivateInput.initial raw) (congrFun hb)] at lifted

/-- At the genuine callback return the original loop updates its accumulated sign
and the field accumulator carries the exact source correction to the reset state. -/
theorem return_step (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a)
    (last : Bool) (sg : Option Bool) (j : Fin a) (pc : Fin p) (out : Option Bool) (acc : F)
    (suffix : List Bool) (base : Stacks (TeamSite.Layout.Port r k (m*g))) :
    StackRuns (replay (code P lib w)) 1
      (installed last sg j pc (.result out,Fintype.equivFin F acc),suffix) base
      ((.block (.loop last (Loop.resume (Loop.times sg out) pc)),Fintype.equivFin F acc),suffix) base := by
  apply StackRuns.cons _ (StackRuns.nil ..)
  exact .goto (by simp [replay,code,FieldStack.productCode,installed,Processor.code,Endpoint.code,
    Loop.code,factor,privateFactor,StackOp.rename])

end FieldProcessor

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.FiniteProcessorWeightEvents
section


/-! # Native finite-field path weights with the actual adaptive routine identifier

The signed external event records its old words and choice tape. Its source
program counter determines which private routine computes the field factor.
Replaying the architectural transitions retains that information at every call.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP TeamSite TeamRAM TeamPrivateFragment TeamPrivateTape TeamContraction
open VPVNP.BurstRAM (Word)
open scoped BigOperators Classical

variable {Q Γ : Type} {p r k a m g width : ℕ} {F : Type*} [Field F]

omit [Field F] in
private theorem track_isSome {d : ℕ} {T : Table Q d} {n q t bs out u} (h : Run T n q t bs out u)
    (w : Q → (Fin d → Bool) → Bool → F) (fuel : ℕ) (hf : n < fuel) :
    (trackReturn T w fuel q t bs).isSome = out.isSome := by
  induction h generalizing fuel with
  | @stop q t ok sg op =>
    cases fuel with
    | zero => omega
    | succ f => cases ok <;> simp [trackReturn,op]
  | one op _ ih =>
    cases fuel with
    | zero => omega
    | succ f => simpa only [trackReturn,op] using ih f (by omega)
  | two b op _ ih =>
    cases fuel with
    | zero => omega
    | succ f => simpa only [trackReturn,op] using ih f (by omega)

/-- The selected native routine sees its actual words and its own exact branch tape. -/
noncomputable def returned (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m) (fuel : ℕ) (e : Event width) : Option F :=
  FieldSelect.nativeReturn M.table M.alphabet.blank w fuel M.start
    (input M.alphabet.blank M.digit M.inputTape (TeamPrivateCall.inputBits e.old)) e.choices

/-- Scalar factor of the source instruction fetched at the actual program counter. -/
noncomputable def eventWeight (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) (fuel : ℕ)
    (tag : TeamOpcode.Exit p r a) (e : Event width) : F :=
  match tag with
  | .call j .. => (returned (lib j) (w j) fuel e).getD 0
  | _ => (e.sign.value : F)

/-- The factor added by the field instrumentation of that same private instruction. -/
noncomputable def eventAdjustment (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) (fuel : ℕ)
    (tag : TeamOpcode.Exit p r a) (e : Event width) : F :=
  match tag with
  | .call j .. => adjustment (signBit e.sign) (returned (lib j) (w j) fuel e)
  | _ => 1

/-- On a fetched native transition, the signed event weight times the processor's
correction is precisely the original finite-field value, even on a zero return. -/
theorem event_eq (P : TeamOpcode.Program p r k a) (pub : Fin k → Word width)
    (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) (fuel : ℕ)
    (s next : TeamOpcode.State width p r) (e : Event width)
    (adv : (P.fetch pub (TeamSiteEvents.macros lib fuel) s).advance e.choices e.old = some (next,e.sign)) :
    eventWeight lib w fuel (TeamOpcode.prepare P pub s).1 e = (e.sign.value : F) * eventAdjustment lib w fuel (TeamOpcode.prepare P pub s).1 e := by
  rw [← TeamOpcode.prepare_action] at adv
  cases tag : (TeamOpcode.prepare P pub s).1 with
  | native | sign => simp [eventWeight,eventAdjustment]
  | call j addr len pc =>
    simp only [tag,TeamOpcode.Exit.action,Instr.advance] at adv
    split at adv <;> try contradiction
    obtain ⟨sg,eval,eq⟩ := Option.map_eq_some_iff.mp adv
    have hs : sg = e.sign := congrArg Prod.snd eq
    obtain ⟨n,hn,out,u,native,hsg⟩ := ((lib j).eval_iff ..).mp eval
    have hnz := track_isSome native (fun q h b => w j q (symbols (lib j).alphabet h) b) fuel hn
    unfold Macro.initial at hnz
    rw [trackReturn_eq] at hnz
    change (returned (lib j) (w j) fuel e).isSome = out.isSome at hnz
    rw [← hs,← hsg]
    cases out with
    | none =>
      have hz : returned (lib j) (w j) fuel e = none := by cases hz : returned (lib j) (w j) fuel e <;> simp_all
      simp [eventWeight,eventAdjustment,hz,TeamPrivateCall.sign,Sign.value,signBit]
    | some sg =>
      obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hnz
      cases sg <;> simp [eventWeight,eventAdjustment,hz,← hs,← hsg,TeamPrivateCall.sign,Sign.value,signBit,adjustment,signed]

/-- Fold native event factors by reconstructing the actual next program counter
and registers at every branch, including data-dependent read instructions. -/
noncomputable def foldEvents (P : TeamOpcode.Program p r k a) (pub : Fin k → Word width)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (factor : TeamOpcode.Exit p r a → Event width → F) :
    TeamOpcode.State width p r → List (Event width) → F
  | _, [] => 1
  | s, e :: es => match (P.fetch pub (TeamSiteEvents.macros lib fuel) s).advance e.choices e.old with
    | none => 0
    | some (next,_) => factor (TeamOpcode.prepare P pub s).1 e * foldEvents P pub lib fuel factor next es

/-- Full source-side field product along an adaptive architectural path. -/
noncomputable def pathProduct (P : TeamOpcode.Program p r k a) (pub : Fin k → Word width)
    (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) (fuel : ℕ) :=
  foldEvents P pub lib fuel (eventWeight lib w fuel)

/-- The processor's sign compensation multiplies over the true fetched private calls. -/
theorem pathProduct_eq (P : TeamOpcode.Program p r k a) (pub : Fin k → Word width)
    (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) (fuel : ℕ)
    (s : TeamOpcode.State width p r) (es : List (Event width))
    (localSteps : Local (P.fetch pub (TeamSiteEvents.macros lib fuel)) s es) :
    pathProduct P pub lib w fuel s es = (pathWeight es : F) * foldEvents P pub lib fuel (eventAdjustment lib w fuel) s es := by
  induction es generalizing s with
  | nil => simp [pathProduct,foldEvents,pathWeight]
  | cons e es ih =>
    obtain ⟨_,next,adv,tail⟩ := localSteps
    simp only [pathProduct,foldEvents,adv,pathWeight,List.map_cons,List.prod_cons,Function.comp_apply,Int.cast_mul]
    rw [event_eq P pub lib w fuel s next e adv]
    have eq := ih next tail
    change foldEvents P pub lib fuel (eventWeight lib w fuel) next es = _ at eq
    rw [eq]
    unfold pathWeight
    ring

/-- Discarding signed-zero native paths preserves the full field-valued sum.
A genuine private return of scalar zero at a successful signed halt remains
among the indexed paths with its exact choice bits. -/
theorem sum_nonzero (P : TeamOpcode.Program p r k a) (pub : Fin k → Word width)
    (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) (fuel : ℕ)
    (start : TeamOpcode.State width p r) (I : ℕ) (header : ℕ → Word width) (ticks burst clock : ℕ) :
    let M : MachineInput width (TeamOpcode.State width p r) := ⟨P.fetch pub (TeamSiteEvents.macros lib fuel),start,I,header⟩
    letI := Fintype.ofFinite (NativePath M ticks burst clock)
    (∑ z : NativePath M ticks burst clock, pathProduct P pub lib w fuel start z.val) =
      ∑ z : NonzeroPath M ticks burst clock, pathProduct P pub lib w fuel start z.val.val := by
  intro M
  let := Fintype.ofFinite (NativePath M ticks burst clock)
  rw [← Fintype.sum_subtype_add_sum_subtype (fun z : NativePath M ticks burst clock => pathWeight z.val ≠ 0)
    (fun z => pathProduct P pub lib w fuel start z.val)]
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro z _
  have eq : pathWeight z.val.val = 0 := not_ne_iff.mp z.property
  rw [pathProduct_eq _ _ _ _ _ _ _ (execute_spec z.val.property.1).1,eq,Int.cast_zero,zero_mul]

end FieldProcessor

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Computability.BorderVNP.TeamSiteProcessorEntry
section


/-! # Running the input and parameter loaders on the full processor

The first phase reads the raw input stack and emits time-zero records into the shared
sort buffer. The next phase measures the retained address word and consumes the
contiguous RAM operands and clock parameters from the literal. Its return preserves
the input parser's other stacks and the entire incident stream.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor
open VPVNP BurstRAM RAMTape Layout

variable {Q Γ : Type} {p r k a m g d w : ℕ}

private theorem entry_injective : Function.Injective (entry (r := r) (k := k) (d := d)) := by
  intro i j e
  cases e
  rfl

private theorem initial_installed (raw : List Bool) :
    installStacks (entry (r := r) (k := k) (d := d)) (fun _ => [])
      (Sum.elim (TeamTapeInput.initial raw) (fun _ => [])) = StackCompiler.labeledInput input raw := by
  funext p
  by_cases hi : ∃ i, entry i = p
  · obtain ⟨i,rfl⟩ := hi
    rw [installStacks_at entry_injective]
    change _ = (if entry i = entry (.inl (.cut .input)) then raw else [])
    simp only [entry_injective.eq_iff]
    rcases i with i | i
    · cases i with
      | cut p => cases p <;> rfl
      | _ => rfl
    · rfl
  · have hn : p ≠ input := fun h => hi ⟨.inl (.cut .input),h.symm⟩
    rw [installStacks_outside _ _ (not_exists.mp hi)]
    simp only [StackCompiler.labeledInput,hn,↓reduceIte]

private theorem fromEntry_installed (small : Stacks TeamTapeInput.Entry.Port) :
    installStacks (entry (r := r) (k := k) (d := d)) (fun _ => []) small = Bank.fromEntry small := by
  funext j
  cases j with
  | route j =>
    rcases j with j | j
    · exact installStacks_outside _ _ (fun i h => by cases h)
    · cases j with
      | entry i => exact installStacks_at entry_injective _ _ i
      | _ => exact installStacks_outside _ _ (fun i h => by cases h)
  | _ => exact installStacks_outside _ _ (fun i h => by cases h)

/-- Every physical input initialization run lifts from the sole occupied raw input stack
to the corresponding full processor bank, retaining its exact cost. -/
theorem initialize_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (raw : List Bool) (small : Stacks TeamTapeInput.Entry.Port) {t : ℕ}
    (run : TeamTapeInput.Entry.program.Runs t
      (Sum.elim (TeamTapeInput.initial raw) (fun _ => [])) small) :
    StackRuns (code P lib) t start (StackCompiler.labeledInput input raw)
      (.parameters (TeamPublicStartup.program (k+8)).body.entry) (Bank.fromEntry small) := by
  have lifted := TeamLink.routine run (code P lib)
    entry entry_injective Label.initialize (.parameters (TeamPublicStartup.program (k+8)).body.entry)
    (fun _ => []) (fun _ => rfl)
  rwa [initial_installed,fromEntry_installed] at lifted

private abbrev blankPublic (s : Stacks TeamTapeInput.Entry.Port) : Stacks (TeamPublicStartup.Port (k+8)) :=
  Sum.elim s (fun _ => [])

private theorem public_before (s : Stacks TeamTapeInput.Entry.Port) (i : TeamPublicStartup.Port (k+8)) :
    Bank.fromEntry s (publicPort (r := r) (d := d) i) = blankPublic s i := by
  rcases i with i | i
  · rfl
  · cases i with
    | pub i =>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [publicPort,paramPort,Fin.append_left]
        rfl
      · simp only [publicPort,paramPort,Fin.append_right]
        fin_cases j <;> rfl
    | _ => rfl

private abbrev paramsLoaded (small : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w)
    (H limit max : Word w) (tail : List Bool) : Stacks (Layout.Port r k d) :=
  Bank.loaded small pub H limit max tail (small (.inl (.cut .incident))) [] [] []

private theorem public_after (s : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w)
    (H limit max : Word w) (tail : List Bool) (i : TeamPublicStartup.Port (k+8)) :
    paramsLoaded (r := r) (d := d) s pub H limit max tail (publicPort i) =
      TeamPublicStartup.loaded (blankPublic s) (parameters pub H limit max) tail i := by
  rcases i with i | i
  · rcases i with i | i
    · cases i with
      | cut u | peek u => cases u <;> rfl
      | _ => rfl
    · rfl
  · cases i with
    | pub i =>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [TeamPublicStartup.loaded,publicPort,paramPort,parameters,Fin.append_left]
        rfl
      · simp only [TeamPublicStartup.loaded,publicPort,paramPort,parameters,Fin.append_right]
        fin_cases j <;> rfl
    | _ => rfl

private theorem public_outside (s : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w)
    (H limit max : Word w) (tail : List Bool) (j : Layout.Port r k d)
    (hj : ∀ i, publicPort i ≠ j) :
    paramsLoaded s pub H limit max tail j = Bank.fromEntry s j := by
  have hp (i : Fin k) := hj (.inr (.pub (i.castAdd 8)))
  have hh (i : Fin 8) := hj (.inr (.pub (i.natAdd k)))
  simp only [publicPort,paramPort,Fin.append_left] at hp
  simp only [publicPort,paramPort,Fin.append_right] at hh
  cases j with
  | route j =>
    rcases j with j | j
    · rfl
    · cases j with
      | entry i => exact (hj (.inl i) rfl).elim
      | _ => rfl
  | width => exact (hj (.inr .width) rfl).elim
  | work j =>
    cases j with
    | clock u =>
      cases u with
      | isa v =>
        cases v with
        | pub i => exact (hp i rfl).elim
        | persistent => exact (hh 3 rfl).elim
        | _ => rfl
      | meter v =>
        cases v with
        | reg i =>
          fin_cases i <;> first | rfl | exact (hh 0 rfl).elim | exact (hh 1 rfl).elim |
            exact (hh 5 rfl).elim | exact (hh 6 rfl).elim | exact (hh 7 rfl).elim
        | persistent => exact (hh 4 rfl).elim
        | _ => rfl
      | maxBurst => exact (hh 2 rfl).elim
      | _ => rfl
    | _ => rfl
  | _ => rfl

/-- The common processor loads all RAM parameters and eight meter words, consumes
exactly their public bytes, and resumes at frame measurement on its original incident bits. -/
theorem parameters_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (small : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w)
    (H limit max : Word w) (tail : List Bool)
    (width : (small (.inr .start)).length = w+1)
    (literal : small (.inl (.peek .input)) = TeamPublicWords.bytes (parameters pub H limit max) ++ tail) :
    StackRuns (code P lib) ((5*(w+1)+2+2) + ((k+8)*(6*w+2)+1))
      (.parameters (TeamPublicStartup.program (k+8)).body.entry) (Bank.fromEntry small)
      (.measure frameMarks.body.entry)
      (Bank.loaded small pub H limit max tail (small (.inl (.cut .incident))) [] [] []) := by
  let args := parameters pub H limit max
  let base : Stacks (Layout.Port r k (m*g)) := Bank.fromEntry small
  let out := TeamPublicStartup.loaded (blankPublic small) args tail
  have run := TeamPublicStartup.runs (blankPublic small) args tail width literal rfl rfl (fun _ => rfl)
  have before : installStacks publicPort base (blankPublic small) = base :=
    installStacks_eq publicPort_injective _ _ (public_before small)
  have after : installStacks publicPort base out = paramsLoaded small pub H limit max tail := by
    funext j
    by_cases hi : ∃ i, publicPort i = j
    · obtain ⟨i,rfl⟩ := hi
      exact (installStacks_at publicPort_injective base out i).trans (public_after ..).symm
    · exact (installStacks_outside _ _ (not_exists.mp hi)).trans
        (public_outside small pub H limit max tail j (not_exists.mp hi)).symm
  have lifted := TeamLink.routine run (code P lib) publicPort publicPort_injective Label.parameters
    (.measure frameMarks.body.entry) base (fun _ => rfl)
  rwa [before,show installStacks publicPort base (TeamPublicStartup.loaded (blankPublic small) args tail) =
    paramsLoaded small pub H limit max tail from after] at lifted

end TeamSite.Processor

end BorderVNP
end Computability
end OAI
end
