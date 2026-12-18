module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G009
public import OAI.Compact.P031
public import OAI.Compact.P002
public import Mathlib.Order.Sym2
public import OAI.Compact.P032
public import OAI.Compact.P004
public import OAI.Grouped.G010
public import OAI.Grouped.G002
public import OAI.Grouped.G006
public import OAI.Grouped.G015
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalResidueRAMLoad
section


/-! # Preparing finite advice and verifying the two valuation scans -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- A bit scan changes only its own interval. -/
theorem putBits_outside (m : Memory w) (start : ℕ) (bs : List Bool) (j : ℕ)
    (hj : j < start ∨ start + bs.length ≤ j) : putBits m start bs j = m j := by
  induction bs generalizing m start with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at hj
    rw [putBits, ih _ _ (by omega), Function.update_of_ne (by omega : j ≠ start)]

/-- Every bit is stored in the designated word of the input interval. -/
theorem putBits_get (m : Memory w) (start : ℕ) (bs : List Bool) (i : Fin bs.length) :
    putBits m start bs (start+i.val) = wordBit w bs[i.val] := by
  induction bs generalizing m start with
  | nil => exact i.elim0
  | cons b bs ih =>
    rcases i with ⟨i,hi⟩
    cases i with
    | zero =>
      rw [putBits, putBits_outside _ _ _ _ (Or.inl (by simp))]
      simp
    | succ j =>
      have hj : j < bs.length := by simpa using hi
      simpa only [putBits, List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using
        ih (Function.update m start (wordBit w b)) (start+1) ⟨j,hj⟩

/-- The memory initially contains both constant bits and the query. -/
def queryLoaded (m : Memory w) (base : ℕ) (x : Fin u → Bool) : Prop :=
  (∀ b : Bool, m (base+b.toNat) = wordBit w b) ∧
  ∀ i, m (base+2+i.val) = wordBit w (x i)

/-- Appending a complete private guess vector produces exactly the input
valuation expected by the shared gate evaluator. -/
theorem putBits_knows (m : Memory w) (base : ℕ) (x : Fin u → Bool) (y : Fin v → Bool)
    (hx : queryLoaded m base x) :
    Knows base x y Fin.elim0 (putBits m (base+2+u) (List.ofFn y)) := by
  intro r
  cases r with
  | const b =>
    change putBits m _ _ (base+b.toNat) = _
    rw [putBits_outside _ _ _ _ (Or.inl (by cases b <;> simp <;> omega))]
    exact hx.1 b
  | var t =>
    cases t with
    | inl i =>
      change putBits m _ _ (base+2+i.val) = _
      rw [putBits_outside _ _ _ _ (Or.inl (by omega))]
      exact hx.2 i
    | inr j =>
      have h := putBits_get m (base+2+u) (List.ofFn y) ⟨j.val, by simp⟩
      simpa [address, Ref.read] using h
  | gate i => exact i.elim0

/-- Gate writes change only their consecutive output cells. -/
theorem putRows_outside (m : Memory w) (start : ℕ) (rs : List Row) (a : ℕ)
    (h : a < start ∨ start+rs.length ≤ a) : putRows m start rs a = m a := by
  induction rs generalizing start m with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.length_cons] at h
    rw [putRows,ih _ _ (by omega),Function.update_of_ne (by omega)]

/-- Sequential scans can be split at any gate boundary. -/
theorem putRows_append (m : Memory w) (start : ℕ) (a b : List Row) :
    putRows m start (a++b) = putRows (putRows m start a) (start+a.length) b := by
  induction a generalizing m start with
  | nil => simp [putRows]
  | cons r rs ih => simp [putRows, ih, Nat.add_assoc, Nat.add_comm 1]

/-- Scanning the three-word advice for the given shared-gate program computes
the same memory as its typed, snoc-indexed execution. -/
theorem putRows_typed (m : Memory w) (base : ℕ) (p : Program (Fin u ⊕ Fin v) k) :
    putRows m (gateBase base u v) (List.ofFn (rows base p)) = executeGates base m p := by
  induction p with
  | nil => simp [rows, putRows, executeGates]
  | snoc p r ih =>
    simp only [rows, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append,
      putRows_append, putRows, List.length_ofFn, ih, executeGates]

/-- All gates reference only cells within the finite valuation bank. -/
theorem rows_addresses (base : ℕ) (p : Program (Fin u ⊕ Fin v) k) (i : Fin k) :
    (rows base p i).left < gateBase base u v + k ∧
      (rows base p i).right < gateBase base u v + k := by
  induction p with
  | nil => exact i.elim0
  | @snoc k p g ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [rows, Fin.snoc_last]
      cases g with
      | and a b => exact ⟨(address_lt base a).trans (by omega), (address_lt base b).trans (by omega)⟩
      | not a => exact ⟨(address_lt base a).trans (by omega), (address_lt base a).trans (by omega)⟩
    · simp only [rows, Fin.snoc_castSucc]
      exact ⟨(ih j).1.trans (by omega),(ih j).2.trans (by omega)⟩

/-- Serialize the gate records as three words per gate. -/
def adviceData (rs : List Row) : List (Word w) :=
  rs.flatMap fun r => [word w r.left, word w r.right, wordBit w r.invert]

/-- The exact advice length contains three words per gate and no table of
the verifier's values on different queries. -/
theorem adviceData_length (rs : List Row) : (adviceData (w := w) rs).length = 3*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [adviceData, Nat.mul_succ] at ih ⊢; omega

/-- A packed advice array supplies exactly the required sequential records. -/
theorem loadedRows_of_packed (m : Memory w) (a : ℕ) (rs : List Row)
    (hdata : ∀ i : Fin (adviceData (w := w) rs).length, m (a+i.val) = (adviceData rs)[i.val])
    (hfit : ∀ r ∈ rs, r.left < 2^w ∧ r.right < 2^w) : loadedRows m a rs := by
  induction rs generalizing a with
  | nil => trivial
  | cons r rs ih =>
    have hrow := hfit r (by simp)
    have get (i : ℕ) (hi : i < 3) := hdata ⟨i, by simp [adviceData]; omega⟩
    refine ⟨⟨?_,?_,?_⟩,hrow.1,hrow.2,ih (a+3) ?_ (fun z hz => hfit z (by simp [hz]))⟩
    · simpa [adviceData] using get 0 (by decide)
    · simpa [adviceData] using get 1 (by decide)
    · simpa [adviceData] using get 2 (by decide)
    · intro i
      have hi := i.isLt
      have h := hdata ⟨i.val+3, by simp [adviceData] at hi ⊢; omega⟩
      simpa [adviceData, Nat.add_assoc, Nat.add_comm 3] using h

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Compact.P042
section


-- ORIGINAL MODULE OAI.Fused.B0226x0
section


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalDeclaredPaths
section
/-! # Broadcast length declarations on the actual cube contraction paths

The public declaration is guessed before the team-private choices. A passing
guess is forced by the path's own packet selectors. Interchanging the finite
sums therefore preserves the contraction and each individual formal coefficient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal.CellEntries MvPolynomial
open scoped Classical

set_option synthInstance.maxSize 768

variable {n d blocks b h K s D : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)

/-- Read the tuple of selected ordinary cube summands from a physical path. -/
abbrev pathSelectors (a : Path N cell n d blocks b h K s) : Packet n d blocks → Selector n K h :=
  a.2.2.2.1

omit [Fintype Cell] [DecidableEq Cell] in
/-- Exactly one raw length broadcast passes for this physical path, even if
other paths carry the same tuple of selectors. -/
theorem unique_path_broadcast (a : Path N cell n d blocks b h K s) :
    ∃! raw : Broadcast n d (declarationCap n d blocks b h s),
      passesBroadcast b s (pathSelectors N cell a) raw :=
  unique_passing_broadcast ..

variable {Param Gadget E : Type*} [CommRing E]

/-- The actual network value equals the sum with the public binary broadcast
guessed first, followed by the team-private path choices and their checks. -/
theorem value_eq_declared_paths (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (values : Gadget → E) (ht : ∀ i, ValidTables (values ∘ pos i)) :
    N.value (fun v r p => interpret values (tags v r p)) x =
      ∑ raw : Broadcast n d (declarationCap n d blocks b h s),
        ∑ a : Path N cell n d blocks b h K s,
          if passesBroadcast b s (pathSelectors N cell a) raw then
            interpret values (pathTag N cell slot tags x pos a) else 0 := by
  rw [value_eq_physical_paths N cell slot tags x pos values ht, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => (sum_passing_broadcast b s (pathSelectors N cell a) _).symm

/-- Equation (11.2) retains its passing-tag, exponent and gadget counts after
the guessed broadcast is included in the path enumeration. -/
theorem coefficient_eq_declared_paths (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (values : Gadget → E) (ht : ∀ i, ValidTables (values ∘ pos i)) (μ : Param →₀ ℕ) :
    let record := pathTag N cell slot tags x pos
    (N.value (fun v r p => interpret values (tags v r p)) x).coeff μ =
      ∑ raw : Broadcast n d (declarationCap n d blocks b h s),
        ∑ a ∈ Finset.univ.filter (fun a : Path N cell n d blocks b h K s =>
          record a ≠ 0 ∧ (counters (record a)).1 = μ),
          if passesBroadcast b s (pathSelectors N cell a) raw then
            (counters (record a)).2.prod fun g k => values g ^ k else 0 := by
  dsimp only
  rw [coefficient_eq_passing_paths N cell slot tags x pos values ht, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => (sum_passing_broadcast b s (pathSelectors N cell a) _).symm

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCubeHost
section
/-! # The ordinary field sum after packet substitution in a placed cell network

Each branch uses the actual crossing-cable enumeration. Its bits occupy
disjoint intervals in the padded bins of ordered cell labels. A summand
retains every private bit, singleton, independently opened end, cube
selector, and internal cube wire. The public declaration is then uniquely
determined by these selectors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Diagonal.CellEntries MvPolynomial
open scoped BigOperators Classical
set_option synthInstance.maxSize 1024
set_option maxRecDepth 6000

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits} {F : Type*} [CommRing F]

/-- The packet layout of one selected geometry history. The bin capacity
bound makes the real directory into an injection into the padded slots. -/
structure FieldPacketPlan (N : Network D P bits) (F : Type*) [CommRing F] where
  /-- The actual cells containing the host tensor sites. -/
  Cell : Type
  finiteCell : Fintype Cell
  decEqCell : DecidableEq Cell
  /-- The cell containing each site. -/
  cell : N.Site → Cell
  /-- The cube has one more direction than this index. -/
  dimension : ℕ
  /-- Number of available symbols in each coordinate. -/
  alphabet : ℕ
  /-- Number of blocks per oriented bin. -/
  blocks : ℕ
  /-- Number of demand bits in each parallel copy. -/
  bitWidth : ℕ
  /-- Number of copies in a demand block. -/
  copies : ℕ
  /-- Number of base alternatives used by the cube selector. -/
  alternatives : ℕ
  /-- Supply wire parameter of the cube tables. -/
  supply : ℕ
  /-- Publicly enumerated crossing cables. -/
  count : ℕ
  /-- Public row order of the surviving crossing cables. -/
  order : N.CrossingEdge cell ≃ Fin count
  /-- Product label of each cell. -/
  label : Cell → Label (dimension+1) alphabet
  capacity : ∀ u, load (cablePair order (crossSrc N cell) (crossDst N cell) label)
    (crossWidth N cell ∘ order.symm) u ≤ blocks*(copies*bitWidth)
  /-- Each packet uses its actual scalar table. -/
  table : Packet dimension alphabet blocks → TableEntry dimension bitWidth copies alternatives supply → F
  valid : ∀ i, ValidTables (table i)

attribute [instance] FieldPacketPlan.finiteCell FieldPacketPlan.decEqCell

namespace FieldPacketPlan

variable (L : FieldPacketPlan N F)

/-- The actual slot of an original crossing bit. -/
def slot := packedSlotEmbedding N L.cell L.order L.label L.blocks (L.copies*L.bitWidth) L.capacity

/-- The exact fully assigned post-packet term. -/
abbrev Path := Physical.Path N L.cell L.dimension L.alphabet L.blocks L.bitWidth L.copies L.alternatives L.supply

/-- The public encoded grouping coordinate and all directional row lengths. -/
abbrev Declaration := Broadcast L.dimension L.alphabet
  (declarationCap L.dimension L.alphabet L.blocks L.bitWidth L.copies L.supply)

/-- One ordinary field-valued table entry contributes its scalar once. -/
noncomputable def scalarTags (T : N.Tables F) : N.Tables (Entry Empty F) :=
  fun v a x => gadget (T v a x)

noncomputable def scalarEval : MvPolynomial Empty F →+* F :=
  eval Empty.elim

/-- Product of the host cell entries and every selected cube table entry,
including the two real zero pins on each unused bin position. -/
noncomputable def weight (T : N.Tables F) (x : Ports bits) (a : L.Path) : F :=
  scalarEval (interpret id (pathTag N L.cell L.slot (scalarTags T) x L.table a))

/-- The complete cube term sum equals the original host tensor at every input. -/
theorem value_eq_sum (T : N.Tables F) (x : Ports bits) :
    N.value T x = ∑ a : L.Path, L.weight T x a := by
  let tags := scalarTags T
  have he := value_eq_physical_paths N L.cell L.slot tags x L.table (id : F → F) L.valid
  have h := congrArg (scalarEval (F := F)) he
  simpa only [Network.value, Network.read, tags, scalarTags, scalarEval, interpret_gadget, id_eq,
    map_sum, map_prod, eval_C, weight] using h

/-- The public grouping declaration which the original row checks accept. -/
def declaration (a : L.Path) : L.Declaration :=
  broadcast L.bitWidth L.supply (pathSelectors N L.cell a)

/-- A physical declaration passes exactly at the value forced by the
assigned packet selectors. -/
theorem passes_iff (a : L.Path) (r : L.Declaration) :
    passesBroadcast L.bitWidth L.supply (pathSelectors N L.cell a) r ↔ r = L.declaration a :=
  passesBroadcast_iff ..

/-- Adding the actual checked public word array to a term preserves its
multiplicity, even when the interpreted field value vanishes. -/
def declaredEquiv : L.Path ≃ {v : L.Declaration × L.Path //
    passesBroadcast L.bitWidth L.supply (pathSelectors N L.cell v.2) v.1} where
  toFun a := ⟨(L.declaration a,a),(L.passes_iff ..).mpr rfl⟩
  invFun v := v.val.2
  left_inv _ := rfl
  right_inv v := Subtype.ext (Prod.ext ((L.passes_iff ..).mp v.property).symm rfl)

end FieldPacketPlan
end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0226x1
section


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCubeHostWeight
section
/-! # Scalar weight of a genuine assigned field packet plan

At each original site the table is read with the true private wire word and
the oriented public endpoint. Unused slots pin both independent ends to zero.
The remaining factors are the assigned scalar entries of the selected cubes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldPacketPlan

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Diagonal.CellEntries MvPolynomial
open scoped BigOperators Classical


variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [CommRing F] (L : FieldPacketPlan N F)

/-- The scalar host table on the private wires and two independently opened
ends of each packet, with its actual slot padding tests. -/
noncomputable def scalarHost (T : N.Tables F) (x : Ports bits) (inside : ∀ c, N.InsideAssignment L.cell c)
    (single : SingleSlot L.dimension L.alphabet L.blocks (L.copies*L.bitWidth) → Bool)
    (ends : Packet L.dimension L.alphabet L.blocks → Ends L.dimension → Fin (L.copies*L.bitWidth) → Bool) : F :=
  if ∀ z ∉ Set.range L.slot, readEnd single ends false z = false ∧ readEnd single ends true z = false then
    ∏ c, ∏ v : {v : N.Site // L.cell v = c}, T v.val
      (fun i => siteWord N L.cell v.val i inside (fun dir j => readEnd single ends dir (L.slot j)))
      (fun p => x p.val)
  else 0

/-- The per-path weight computed by the actual plan factors into its scalar
host and exactly the individual entries of the selected cube tables. -/
theorem weight_eq_cubeTermWeight (T : N.Tables F) (x : Ports bits) (a : L.Path) :
    L.weight T x a = cubeTermWeight L.table (L.scalarHost T x a.1) a.2 := by
  simp only [weight, pathTag, globalEntry, scalarEval, cubeTermWeight, map_mul, map_prod,
    assignmentEntry, Network.read, packetTables, interpret_gadget, id_eq, eval_C]
  congr 1
  unfold host scalarHost
  split <;> simp only [cellTag, scalarTags, map_prod, interpret_gadget, id_eq, eval_C, map_zero]

end FiniteDiagonal.FieldPacketPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupChargeBounds
section
/-! # Total and per-group communication costs of the physical schedule

The two groups incident to a shared list each pay its full length. The incoming
data use the balanced-label counts. The original padded wires can contribute
to at most two groups.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Finset VPVNP VPVNP.MotifBase

variable {n d blocks K h : ℕ}

private theorem sum_sorted (v : Sym2 (Fin d) → ℕ) :
    (∑ s : Fin d, ∑ t : Fin d, if s ≤ t then v (Sym2.mk s t) else 0) = ∑ r, v r := by
  let sorted := fun p : Fin d × Fin d => p.1 ≤ p.2
  let value := fun p : Fin d × Fin d => v (Sym2.mk p.1 p.2)
  rw [← Fintype.sum_prod_type (fun p : Fin d × Fin d => if sorted p then value p else 0)]
  rw [← sum_filter, sum_subtype (p := sorted) (univ.filter sorted) (fun _ => by simp) value]
  exact Fintype.sum_equiv Sym2.sortEquiv.symm _ v fun _ => rfl

/-- Each reserved shared list is charged to its two distinct endpoint groups. -/
theorem sum_incidentWidth (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (hp : passesLengths b s select D) :
    (∑ u, incidentWidth blocks K h D u) =
      2*(cutWidth b s select (chosen b s select) +
        Fintype.card (Packet n d blocks)*MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h) := by
  let v (r : Sym2 (Fin d)) := D.2 r D.1 + rowSelectorBits n d blocks K h D.1 r
  let part (u t : Fin d) := if u ≤ t then v (Sym2.mk u t) else 0
  have split (u t : Fin d) : (if u = t then 0 else v (Sym2.mk u t)) = part u t + part t u := by
    rcases lt_trichotomy u t with hlt | rfl | hgt
    · simp [part,hlt.le,hlt.not_ge,hlt.ne]
    · have diag : (Sym2.mk u u).IsDiag := Sym2.mk_isDiag_iff.mpr rfl
      have hv : v (Sym2.mk u u) = 0 := by
        dsimp only [v]
        rw [hp.1,diagonal_row_width b s select D.1 _ diag,
          diagonal_row_selectors n d blocks K h D.1 _ diag,Nat.zero_add]
      simp [part,hv]
    · simp [part,hgt.le,hgt.not_ge,hgt.ne',show Sym2.mk t u = Sym2.mk u t from Sym2.eq_swap]
  have eq : (∑ u, ∑ t, part u t) = ∑ r, v r := sum_sorted v
  change (∑ u : Fin d, ∑ t, if u = t then 0 else v (Sym2.mk u t)) = _
  simp_rw [split, sum_add_distrib]
  rw [sum_comm (f := fun u t => part t u),eq,← two_mul]
  exact congrArg (2*·) (reserved_sum b s select D hp)

private theorem row_fiber_le {T : Type*} [Fintype T] (s : Fin d)
    (row : T → Sym2 (Fin d)) (w : T → ℕ) :
    (∑ t, ∑ a, if row a = Sym2.mk s t then w a else 0) ≤
      ∑ a, if s ∈ row a then w a else 0 := by
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  by_cases found : ∃ t, row a = Sym2.mk s t
  · obtain ⟨u,hu⟩ := found
    have eq (t : Fin d) : Sym2.mk s u = Sym2.mk s t ↔ u = t :=
      (Sym2.mkEmbedding s).injective.eq_iff
    simp [hu,eq]
  · have miss (t : Fin d) : row a ≠ Sym2.mk s t := fun h => found ⟨t,h⟩
    simp [miss]

/-- The fixed packet format bounds the incident lists of each group by its raw
load times the largest local expansion factor. Singletons require one bit. -/
theorem incidentWidth_le_raw (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (pass : passesLengths b s select D) (u : Fin d)
    (M : ℕ) (hM : 1 ≤ M)
    (packet : h*s + MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h ≤ M*(2^n*(h*b))) :
    incidentWidth blocks K h D u ≤ M * groupRaw (blocks*(h*b)) D.1 u := by
  let sel := MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h
  let pr := fun p : Packet n d blocks => itemRow D.1 (.inl p : Item n d blocks (h*b))
  let sr := fun z : SingleSlot n d blocks (h*b) => itemRow D.1 (.inr z)
  let pw := fun p : Packet n d blocks => crossCount b s select (.inl p) D.1 + sel
  let sw := fun z : SingleSlot n d blocks (h*b) => crossCount b s select (.inr z) D.1
  have row (r : Sym2 (Fin d)) : D.2 r D.1 + rowSelectorBits n d blocks K h D.1 r =
      (∑ p, if pr p = r then pw p else 0) + (∑ z, if sr z = r then sw z else 0) := by
    rw [pass.1,subtotals,Fintype.sum_sum_type,rowSelectorBits,add_right_comm]
    apply congrArg (· + ∑ z, if sr z = r then sw z else 0)
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    by_cases hrow : pr p = r
    · change (if pr p = r then _ else 0) + (if pr p = r then _ else 0) = _
      simp [hrow,pw,sel]
    · change (if pr p = r then _ else 0) + (if pr p = r then _ else 0) = _
      simp [hrow]
  have packetBound (p : Packet n d blocks) : pw p ≤ M*(2^n*(h*b)) := by
    have bound : crossCount b s select (.inl p) D.1 ≤ h*s := by
      rw [packet_crossCount]
      calc
        _ ≤ ∑ e, payload (onEdge s) (select p).2 e :=
          sum_le_sum fun _ _ => by split <;> omega
        _ = h*s := by unfold payload; rw [sum_comm]; simp [onEdge]
    exact (Nat.add_le_add_right bound sel).trans packet
  have singleBound (z : SingleSlot n d blocks (h*b)) : sw z ≤ M := (Bool.toNat_le _).trans hM
  calc
    incidentWidth blocks K h D u ≤ ∑ t, ((∑ p, if pr p = Sym2.mk u t then pw p else 0) +
        ∑ z, if sr z = Sym2.mk u t then sw z else 0) := by
      apply sum_le_sum
      intro t _
      by_cases hut : u = t
      · rw [ite_eq_left hut]; exact Nat.zero_le _
      · rw [ite_eq_right hut,row]
    _ ≤ (∑ p, if u ∈ pr p then pw p else 0) + (∑ z, if u ∈ sr z then sw z else 0) := by
      rw [sum_add_distrib]
      exact Nat.add_le_add (row_fiber_le u pr pw) (row_fiber_le u sr sw)
    _ ≤ M*((∑ p, if u ∈ pr p then 2^n*(h*b) else 0) + (∑ z, if u ∈ sr z then 1 else 0)) := by
      rw [Nat.mul_add,Finset.mul_sum,Finset.mul_sum]
      apply Nat.add_le_add
      · apply sum_le_sum
        intro p _
        by_cases hu : u ∈ pr p <;> simp [hu,packetBound]
      · apply sum_le_sum
        intro z _
        by_cases hu : u ∈ sr z <;> simp [hu,singleBound]
    _ = _ := congrArg (M*·) (item_raw_eq_groupRaw D.1 u)

variable {Cell A : Type*} [Fintype A]

/-- Each incoming datum is charged once, to its own receiving group. -/
theorem sum_incomingWidth (label : Cell → Label (n+1) d) (recv : A → Cell)
    (w : A → ℕ) (i : Fin (n+1)) : (∑ s, incomingWidth label recv w i s) = ∑ a, w a := by
  unfold incomingWidth
  rw [sum_comm]
  simp

/-- Balancing each complete label bounds all data in a symbol group by `4W/d`. -/
theorem incomingWidth_le [Fintype Cell] [DecidableEq Cell] (label : Cell → Label (n+1) d) (recv : A → Cell)
    (w : A → ℕ) (i : Fin (n+1)) (s : Fin d) (W : ℝ)
    (balanced : ∀ u, Balancing.load (Balancing.datum (fun b : Balancing.Bits w => recv b.1) u) label ≤
      4*W/(d^(n+1) : ℕ)) : (incomingWidth label recv w i s : ℝ) ≤ 4*W/d := by
  let labels := univ.filter fun u : Label (n+1) d => u i = s
  let bits := fun u : Label (n+1) d =>
    Balancing.load (Balancing.datum (fun b : Balancing.Bits w => recv b.1) u) label
  have bits_eq u : bits u = ∑ a, if label (recv a) = u then (w a : ℝ) else 0 :=
    datum_load_eq_widths label recv w u
  have eq : (incomingWidth label recv w i s : ℝ) = ∑ u ∈ labels, bits u := by
    simp only [bits_eq,incomingWidth,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    by_cases h : label (recv a) i = s <;> simp [labels,h]
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt s.isLt
  calc
    _ = ∑ u ∈ labels, bits u := eq
    _ ≤ ∑ _u ∈ labels, 4*W/(d^(n+1) : ℕ) := sum_le_sum fun u _ => balanced u
    _ = 4*W/d := by
      have card : labels.card = d^n := card_fixed_symbol i s
      simp only [sum_const,nsmul_eq_mul,card,Nat.cast_pow,pow_succ]
      field_simp
      push_cast
      ring

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputRouteGeometry
section
/-! # Physical preparation of each virtual sorting site's public data

The site index is a tagged fixed-width binary word in the saved literal. Its actual bit
length supplies the address-width tally. The original public word and bucket supply the
other tallies. The real block copies the closed record array; the virtual padding block
uses the same number of zero bits. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape

/-- The public metadata remainder saved by the input parser. -/
abbrev metadata : Port := .entry (.inl (.peek .input))
/-- Original public capacity in unary, retained through all record emissions. -/
abbrev bucket : Port := .entry (.inr .bucket)
/-- The sorted input is formed only after all initialization and instruction records have
been appended and the buffer closed. -/
abbrev closedBlock : Port := .entry (.inr (.emit (.buffer .output)))

abbrev tmp := Port.work .tmp

def taggedPorts (lane : Bool) : Option Unit → Port
  | none => metadata
  | some _ => .post lane SitePost.addressPort

private theorem tagged_inj (lane : Bool) : Function.Injective (taggedPorts lane) := by
  rintro (_ | ⟨⟩) (_ | ⟨⟩) h <;> simp_all [taggedPorts]

def readId (lane : Bool) : FiniteRoutine Port :=
  (FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).onPorts (taggedPorts lane)

private theorem readId_runs (lane : Bool) (s : Stacks Port) (bs rest : List Bool)
    (hi : s metadata = Evaluator.InputBank.fieldBits bs ++ rest)
    (hz : s (.post lane SitePost.addressPort) = []) :
    (readId lane).Runs (3*bs.length+1) s
      (Function.update (Function.update s metadata rest) (.post lane SitePost.addressPort) bs) := by
  apply (FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).runs_onPorts_framed (tagged_inj lane)
    (Evaluator.InputBank.readField_runs () bs rest (fun _ => []))
  · rintro (_ | ⟨⟩) <;> assumption
  · rintro (_ | ⟨⟩) <;> simp [taggedPorts, Evaluator.InputBank.frame]
  · intro p hp
    have h₁ : p ≠ metadata := fun e => hp none e.symm
    have h₂ : p ≠ .post lane SitePost.addressPort := fun e => hp (some ()) e.symm
    simp [h₁,h₂]

def geometryMarks (src dst : Port) : ℕ → FiniteRoutine Port
  | 0 => .ret
  | k+1 => (WordCopy.mapWord tmp dst (fun _ => true) src).followedBy (geometryMarks src dst k)

private theorem marks_run (src dst : Port) (k : ℕ) (s : Stacks Port) (hne : src ≠ dst)
    (h₁ : src ≠ tmp) (h₂ : tmp ≠ dst) (ht : s tmp = []) :
    (geometryMarks src dst k).Runs (k*(5*(s src).length+2)+1) s
      (Function.update s dst (List.replicate (k*(s src).length) true ++ s dst)) := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add,List.replicate_zero,List.nil_append,Function.update_eq_self]
    exact Routine.runs_ret s
  | succ k ih =>
    let L := (s src).length
    let mid := Function.update s dst (List.replicate L true ++ s dst)
    have run := WordCopy.mapWord_run tmp dst (fun _ => true) h₁ hne h₂ s ht
    simp only [List.map_const',List.reverse_replicate] at run
    have rest := ih mid (by simpa [mid,Function.update_of_ne h₂] using ht)
    have hsrc : mid src = s src := Function.update_of_ne hne ..
    rw [hsrc] at rest
    change (geometryMarks src dst (k+1)).Runs ((k+1)*(5*L+2)+1) s
      (Function.update s dst (List.replicate ((k+1)*L) true ++ s dst))
    rw [show (k+1)*(5*L+2)+1 = (5*L+2)+(k*(5*L+2)+1) by ring,Nat.succ_mul k L,List.replicate_add]
    simpa only [geometryMarks,mid,Function.update_self,Function.update_idem,List.append_assoc] using run.followedBy rest

def block (lane : Bool) : FiniteRoutine Port :=
  if lane then WordCopy.mapWord tmp (.post lane SitePost.blockPort) (fun _ => false) closedBlock
  else SuccessorFields.prependCopy closedBlock (.post lane SitePost.blockPort) tmp

/-- Canonical bytes of the real or padded virtual array. -/
def blockContents (lane : Bool) (real : List Bool) : List Bool :=
  if lane then List.replicate real.length false else real

private theorem block_run (lane : Bool) (s : Stacks Port) (ht : s tmp = [])
    (hb : s (.post lane SitePost.blockPort) = []) :
    (block lane).Runs (5*(s closedBlock).length+2) s
      (Function.update s (.post lane SitePost.blockPort) (blockContents lane (s closedBlock))) := by
  cases lane
  · simpa only [block,blockContents,Bool.false_eq_true,ite_false,hb,List.append_nil] using
      SuccessorFields.prependCopy_runs closedBlock (.post false SitePost.blockPort) tmp
        (by decide) (by decide) (by decide) s ht
  · exact WordCopy.zero_template tmp (.post true SitePost.blockPort) (by decide : closedBlock ≠ tmp)
      (by decide) (by decide) s ht hb

/-- A fixed virtual-site setup, starting at the tagged index. All sizes are read from
actual stack lengths rather than embedded in the finite control. -/
def geometry (lane : Bool) : FiniteRoutine Port :=
  ((((readId lane).followedBy (geometryMarks widthSource (.post lane SitePost.widthPort) 1)).followedBy
    (geometryMarks (.post lane SitePost.addressPort) (.post lane SitePost.addressWidthPort) 1)).followedBy
      (geometryMarks bucket (.post lane SitePost.slotsPort) 4)).followedBy (block lane)

/-- Exact time of the public setup and record-block staging. -/
def geometryTime (d w H bytes : ℕ) := 8*d + 5*w + 20*H + 5*bytes + 18

/-- Bank after staging the index, geometry tallies and real or empty physical record block. -/
def installed {d : ℕ} (lane : Bool) (w H : ℕ) (v : Word d) (rest : List Bool) (s : Stacks Port) :
    Stacks Port :=
  let a := Function.update (Function.update s metadata rest) (.post lane SitePost.addressPort) (wordBits v)
  let b := Function.update a (.post lane SitePost.widthPort) (List.replicate w true)
  let c := Function.update b (.post lane SitePost.addressWidthPort) (List.replicate d true)
  let f := Function.update c (.post lane SitePost.slotsPort) (List.replicate (4*H) true)
  Function.update f (.post lane SitePost.blockPort) (blockContents lane (s closedBlock))

/-- All of the sorter's initially vacant stacks are actually prepared from the parsed
public fields and the emitted physical block. -/
theorem geometry_runs {d : ℕ} (lane : Bool) (w H : ℕ) (v : Word d) (s : Stacks Port)
    (rest : List Bool) (hi : s metadata = Evaluator.InputBank.fieldBits (wordBits v) ++ rest)
    (hw : (s widthSource).length = w) (hH : (s bucket).length = H) (ht : s tmp = [])
    (hz : ∀ p, s (.post lane p) = []) :
    (geometry lane).Runs (geometryTime d w H (s closedBlock).length) s (installed lane w H v rest s) := by
  let addr := Port.post lane SitePost.addressPort
  let wid := Port.post lane SitePost.widthPort
  let dw := Port.post lane SitePost.addressWidthPort
  let slots := Port.post lane SitePost.slotsPort
  let x := Function.update (Function.update s metadata rest) addr (wordBits v)
  let y := Function.update x wid (List.replicate w true)
  let z := Function.update y dw (List.replicate d true)
  let u := Function.update z slots (List.replicate (4*H) true)
  have idRun := readId_runs lane s (wordBits v) rest hi (hz _)
  rw [length_wordBits] at idRun
  have widthRun := marks_run widthSource wid 1 x (by simp [wid]) (by decide) (by simp [wid]) (by simpa [x,addr] using ht)
  have adrRun := marks_run addr dw 1 y (by simp [addr,dw,SitePost.addressPort,SitePost.addressWidthPort])
    (by simp [addr]) (by simp [dw]) (by simpa [y,x,wid,addr] using ht)
  have slotRun := marks_run bucket slots 4 z (by simp [slots]) (by decide) (by simp [slots])
    (by simpa [z,y,x,wid,dw,addr] using ht)
  have blockRun := block_run lane u (by simpa [u,z,y,x,slots,dw,wid,addr] using ht)
    (by cases lane <;> exact hz _)
  have wx : x widthSource = s widthSource := rfl
  have wy : x wid = [] := by cases lane <;> exact hz _
  have ay : y addr = wordBits v := by cases lane <;> rfl
  have dy : y dw = [] := by cases lane <;> exact hz _
  have bz : z bucket = s bucket := rfl
  have sz : z slots = [] := by cases lane <;> exact hz _
  have bu : u closedBlock = s closedBlock := rfl
  rw [wx,hw,wy,one_mul,List.append_nil,one_mul] at widthRun
  rw [ay,length_wordBits,dy,one_mul,List.append_nil,one_mul] at adrRun
  rw [bz,hH,sz,List.append_nil] at slotRun
  rw [bu] at blockRun
  have total := (((idRun.followedBy widthRun).followedBy adrRun).followedBy slotRun).followedBy blockRun
  convert total using 1 <;> first | rfl | (unfold geometryTime; omega)

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputRouteSite
section
/-! # A fully populated physical team sorting bank from the two retained bit streams

The public literal supplies the virtual identifier; the interior stream supplies the links.
The record array is the actual closed buffer on the real block and the all-empty encoding
on a padding block. The resulting bank is exactly the one on which the sorter's time and
count theorems apply.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape RAMLayout RAMSerialization RAMBoundary TeamTapeSorting
open RAMTape.Boundary (recordBytes blockBytes)

variable {d e w : ℕ}

/-- Bank of public sorter geometry immediately before the message fields are routed. -/
theorem installed_raw (lane : Bool) (H w : ℕ) (v : Word d) (tail : List Bool) (s : Stacks Port)
    (hz : ∀ i, s (.post lane i) = []) :
    installed lane w H v tail s ∘ Port.post lane =
      SitePost.rawBank d w (4*H) (wordBits v) (blockContents lane (s closedBlock)) [] [] [] [] := by
  funext i
  rcases i with (c | (((r|z)|o)|u)) | extra <;> cases lane <;>
    first | (cases c <;> exact hz _) | (cases r <;> first | rfl | exact hz _) |
      (cases z <;> first | rfl | exact hz _) | (cases o <;> exact hz _) |
      (cases u; rfl) | (cases extra <;> first | rfl | exact hz _)

/-- Stage one virtual bank, reading its index from the literal and its link bytes from
the interior tape. This is a single physical table shared by all widths and indices. -/
def site (lane : Bool) : FiniteRoutine Port := (geometry lane).followedBy (row lane)

/-- Physical poststate of one complete bank loader. -/
def siteOutput (lane : Bool) (a : Fields d e w) (v : Word d) (tail rest : List Bool)
    (s : Stacks Port) : Stacks Port :=
  routed lane a v rest (installed lane w (2^e) v tail s)

/-- Both input pointers advance and no other public geometry or scratch changes. -/
theorem siteOutput_frame (lane : Bool) (a : Fields d e w) (v : Word d) (tail rest : List Bool)
    (s : Stacks Port) :
    let t := siteOutput lane a v tail rest s
    t metadata = tail ∧ t source = rest ∧ t widthSource = s widthSource ∧ t bucket = s bucket ∧
      t .suffixSize = s .suffixSize ∧ t closedBlock = s closedBlock ∧
      (∀ p, t (.work p) = s (.work p)) ∧ ∀ p, t (.post (!lane) p) = s (.post (!lane) p) := by
  intro t
  have hx := routed_frame lane a v rest (installed lane w (2^e) v tail s)
  refine ⟨?_,hx.1,hx.2.1,?_,hx.2.2.1,?_,fun p => hx.2.2.2 p,?_⟩
  · exact (routed_other lane a v rest _ _ (by decide) (by simp) (by simp) (by simp)).trans
      (by simp [installed])
  · exact routed_other lane a v rest _ _ (by decide) (by simp) (by simp) (by simp)
  · exact routed_other lane a v rest _ _ (by decide) (by simp) (by simp) (by simp)
  · intro p
    have h := routed_other lane a v rest (installed lane w (2^e) v tail s) (.post (!lane) p)
      (by simp) (by cases lane <;> simp) (by cases lane <;> simp) (by cases lane <;> simp)
    exact h.trans (by cases lane <;> simp [installed])

/-- Complete deterministic virtual-site loading, with the literal and interior inputs
still containing all their unused suffixes. -/
theorem site_runs (lane : Bool) (a : Fields d e w) (v : Word d) (s : Stacks Port) (tail rest : List Bool)
    (hid : s metadata = Evaluator.InputBank.fieldBits (wordBits v) ++ tail)
    (hin : s source = rowBits a v ++ rest) (hw : (s widthSource).length = w)
    (hH : (s bucket).length = 2^e) (hc : (s .suffixSize).length = comparisonSize d e w)
    (hcount : s (.work .count) = []) (ht : s (.work .tmp) = []) (hz : ∀ i, s (.post lane i) = []) :
    (site lane).Runs (geometryTime d w (2^e) (s closedBlock).length + rowTime w (comparisonSize d e w))
      s (siteOutput lane a v tail rest s) := by
  have geom := geometry_runs lane w (2^e) v s tail hid hw hH ht hz
  have links := row_runs lane a v (installed lane w (2^e) v tail s) rest hin hw hc hcount ht
  exact geom.followedBy links

/-- The two raw routed endpoint words and the complete padded block occupy the very ports
used by the original physical post-pass theorem. -/
theorem siteOutput_raw (lane : Bool) (a : Fields d e w) (v : Word d) (s : Stacks Port)
    (tail rest : List Bool) (hz : ∀ i, s (.post lane i) = []) :
    siteOutput lane a v tail rest s ∘ Port.post lane = SitePost.rawBank d w (4*2^e)
      (wordBits v) (blockContents lane (s closedBlock)) (comparisonBits a v) []
      (recordBytes (incoming a v)) (recordBytes (outgoing a v)) :=
  routed_post_bank lane a v rest _ _ _ _ _ (installed_raw lane (2^e) w v tail s hz)

private theorem vacant_bytes (hw : 2 ≤ w) :
    blockBytes (List.ofFn (SortReplay.emittedBlock hw e [])) =
      List.replicate (blockBits (2^e) w) false := by
  rw [SortReplay.emittedBlock_bytes]
  apply List.ext_getElem
  · simp [blockBits]
  · intro i hi hj
    rw [List.getElem_ofFn, List.getElem_replicate]
    obtain ⟨⟨j,t⟩,he⟩ := finProdFinEquiv.surjective (⟨i,by simpa using hi⟩ : Fin ((4*2^e*5)*w))
    rw [← he, Format.encode, arrayBits_at]
    change RAMSerialization.wordBits w (0 : Word w) t = false
    exact wordBits_zero t

/-- The primary bank carries the physically closed input records. The padded virtual bank
contains canonical empty slots even when the primary block has nonzero records. -/
theorem siteOutput_prestate (hw : 2 ≤ w) (lane : Bool) (a : Fields d e w) (v : Word d)
    (s : Stacks Port) (tail rest : List Bool) (rs : List (WordRecord w))
    (hb : s closedBlock = List.ofFn ((blockFormat (2^e) hw).encode (RecordBuffer.slots (2^e) rs)))
    (hz : ∀ i, s (.post lane i) = []) :
    siteOutput lane a v tail rest s ∘ Port.post lane =
      SitePost.prestate v (incoming a v) (outgoing a v)
        (SortReplay.emittedBlock hw e (if lane then [] else rs), []) (comparisonBits a v) := by
  rw [siteOutput_raw _ _ _ _ _ _ hz, SitePost.prestate_eq_raw]
  refine congrArg₂ (fun slots bytes => SitePost.rawBank d w slots (wordBits v) bytes (comparisonBits a v) []
    (recordBytes (incoming a v)) (recordBytes (outgoing a v))) (record_width e).symm ?_
  cases lane with
  | false => simp [blockContents,hb,SortReplay.emittedBlock_bytes]
  | true => simp [blockContents,hb,vacant_bytes,blockBits]

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputRouteDispatch
section
/-! # Dispatching one or two virtual sorter banks from pinned geometry bits

The routing program always prepares its primary bank. It reads the physical presence bit
in the literal and retains it for the subsequent verifier. Only a true bit stages the
second bank, using the following tagged virtual index and the next interior link segment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape TeamTapeSorting RAMSerialization

variable {d e w : ℕ}

/-- The remembered presence bit for the second virtual site. -/
abbrev secondFlag : Port := .work .size

/-- Optional secondary index field, with a physical presence bit at its head. -/
def secondId (v : Option (Word d)) : List Bool :=
  match v with
  | none => [false]
  | some u => true :: Evaluator.InputBank.fieldBits (wordBits u)

/-- The public metadata consumed by all router setup phases. -/
def metadataBits (n e w : ℕ) (v : Word d) (other : Option (Word d)) : List Bool :=
  sizeBits n d e w ++ (Evaluator.InputBank.fieldBits (wordBits v) ++ secondId other)

/-- Real-owner link bits. Absence of a second virtual block consumes no payload. -/
def ownerBits (a : Fields d e w) (v : Word d) (other : Option (Word d)) : List Bool :=
  rowBits a v ++ (other.elim [] (rowBits a))

def flag (b : Bool) : FiniteRoutine Port := .ofRoutine (Routine.push secondFlag b)

def optionalSite : FiniteRoutine Port := .ofRoutine (Routine.popCase metadata
  (Routine.halt false) (flag false).body ((flag true).followedBy (site true)).body)

/-- The fixed one/two-site dispatcher after reading the common suffix size. -/
def dispatch : FiniteRoutine Port := (site false).followedBy optionalSite

/-- The entire fixed loader from binary geometry and raw incident link streams. -/
def loader : FiniteRoutine Port := readSize.followedBy dispatch

/-- Record the optional-site bit and advance the public literal pointer past it. -/
def marked (s : Stacks Port) (b : Bool) (tail : List Bool) : Stacks Port :=
  Function.update (Function.update s metadata tail) secondFlag (b :: s secondFlag)

/-- Result after staging all real-owner virtual blocks. The saved presence bit chooses
exactly the same validation banks later. -/
def ownerOutput (a : Fields d e w) (v : Word d) (other : Option (Word d))
    (tail rest : List Bool) (s : Stacks Port) : Stacks Port :=
  match other with
  | none => marked (siteOutput false a v (false::tail) rest s) false tail
  | some u =>
    let first := siteOutput false a v (true :: (Evaluator.InputBank.fieldBits (wordBits u) ++ tail))
      (rowBits a u ++ rest) s
    siteOutput true a u tail rest (marked first true (Evaluator.InputBank.fieldBits (wordBits u) ++ tail))

/-- One virtual block's total setup time, including arbitrary bytes in the closed array. -/
def siteTime (d e w bytes : ℕ) := geometryTime d w (2^e) bytes + rowTime w (comparisonSize d e w)

/-- Number of virtual banks physically served by an owner. -/
def lanes (other : Option (Word d)) : ℕ := if other.isSome then 2 else 1

/-- The dispatcher reads the real public bit at the current metadata position. Primary
and secondary fields are consumed in order, with exactly two instructions for the branch
and the retained flag bit. -/
theorem dispatch_runs (a : Fields d e w) (v : Word d) (other : Option (Word d)) (s : Stacks Port)
    (tail rest : List Bool)
    (hi : s metadata = Evaluator.InputBank.fieldBits (wordBits v) ++ (secondId other ++ tail))
    (hs : s source = ownerBits a v other ++ rest) (hw : (s widthSource).length = w)
    (hH : (s bucket).length = 2^e) (hc : (s .suffixSize).length = comparisonSize d e w)
    (hm : s (.work .count) = []) (ht : s (.work .tmp) = []) (hz : ∀ b i, s (.post b i) = []) :
    dispatch.Runs (lanes other * siteTime d e w (s closedBlock).length + 2) s
      (ownerOutput a v other tail rest s) := by
  cases other with
  | none =>
    let f := siteOutput false a v (false :: tail) rest s
    have rf := site_runs false a v s (false :: tail) rest (by simpa [secondId] using hi)
      (by simpa [ownerBits] using hs) hw hH hc hm ht (hz false)
    have hmeta := (siteOutput_frame false a v (false::tail) rest s).1
    have put : (flag false).Runs 1 (Function.update f metadata tail) (marked f false tail) :=
      Routine.runs_push secondFlag false _
    have ro := Routine.runs_popCase_false metadata (Routine.halt false) (flag false).body
      ((flag true).followedBy (site true)).body hmeta put
    simpa only [dispatch, lanes, Option.isSome_none, Bool.false_eq_true, ite_false, one_mul, siteTime,
      ownerOutput, optionalSite, f] using rf.followedBy (show optionalSite.Runs 2 f (marked f false tail) from ro)
  | some u =>
    let publicTail := Evaluator.InputBank.fieldBits (wordBits u) ++ tail
    let f := siteOutput false a v (true :: publicTail) (rowBits a u ++ rest) s
    let mid := marked f true publicTail
    have rf := site_runs false a v s (true :: publicTail) (rowBits a u ++ rest)
      (by simpa [secondId,publicTail] using hi) (by simpa [ownerBits,List.append_assoc] using hs)
      hw hH hc hm ht (hz false)
    obtain ⟨hmeta,hsrc,hwidth,hbucket,hsize,hblock,hwork,hpost⟩ :=
      siteOutput_frame false a v (true :: publicTail) (rowBits a u ++ rest) s
    have put : (flag true).Runs 1 (Function.update f metadata publicTail) mid :=
      Routine.runs_push secondFlag true _
    have second := site_runs true a u mid tail rest (by simp [mid,marked,publicTail]) hsrc
      ((congrArg List.length hwidth).trans hw) ((congrArg List.length hbucket).trans hH)
      ((congrArg List.length hsize).trans hc) ((hwork .count).trans hm) ((hwork .tmp).trans ht)
      (fun i => (hpost i).trans (hz true i))
    have hb : mid closedBlock = s closedBlock := hblock
    rw [hb] at second
    have branch := Routine.runs_popCase_true metadata (Routine.halt false) (flag false).body
      ((flag true).followedBy (site true)).body hmeta (put.followedBy second)
    have together := rf.followedBy (show optionalSite.Runs _ f _ from branch)
    let D := siteTime d e w (s closedBlock).length
    change dispatch.Runs (2*D+2) s (siteOutput true a u tail rest mid)
    rw [show 2*D+2 = D+(1+D+1) by omega]
    exact together

/-- Bank with the consumed size field and its decoded tally. -/
def sized (s : Stacks Port) (L : ℕ) (tail : List Bool) : Stacks Port :=
  Function.update (Function.update s metadata tail) .suffixSize (List.replicate L true)

/-- Complete execution from the compact metadata and actual interior links, before the
sorter verifies the independently assigned records and messages. -/
theorem loader_runs (n : ℕ) (a : Fields d e w) (v : Word d) (other : Option (Word d)) (s : Stacks Port)
    (tail rest : List Bool) (fit : comparisonSize d e w ≤ n)
    (hi : s metadata = metadataBits n e w v other ++ tail) (hs : s source = ownerBits a v other ++ rest)
    (hw : (s widthSource).length = w) (hH : (s bucket).length = 2^e) (hc : s .suffixSize = [])
    (hb : s (.entry (.inl .bits)) = []) (hh : s (.entry (.inl .high)) = [])
    (htmp : s (.entry (.inl .scratch)) = []) (hm : s (.work .count) = [])
    (ht : s (.work .tmp) = []) (hz : ∀ b i, s (.post b i) = []) :
    let suffix := Evaluator.InputBank.fieldBits (wordBits v) ++ (secondId other ++ tail)
    let mid := sized s (comparisonSize d e w) suffix
    ∃ t ≤ 7*comparisonSize d e w + 9*Nat.clog 2 (n+1)+3 +
      (lanes other * siteTime d e w (s closedBlock).length + 2),
      loader.Runs t s (ownerOutput a v other tail rest mid) := by
  intro suffix mid
  obtain ⟨t,htime,parsed⟩ := readSize_runs n d e w fit s suffix
    (by simpa [suffix,metadataBits,List.append_assoc] using hi) hb hh htmp hc
  have raw := dispatch_runs a v other mid tail rest (by simp [mid,sized,suffix]) hs hw hH
    (by simp [mid,sized]) hm ht (fun b i => by simpa [mid,sized] using hz b i)
  exact ⟨_,Nat.add_le_add_right htime _,parsed.followedBy raw⟩

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputRouteVerified
section
/-! # Final owner banks and all-branch clock of the physical team router -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape RAMLayout RAMSerialization TeamTapeSorting

variable {d e w : ℕ}

/-- Both input suffixes are retained verbatim, and the verdict wrapper can read the actual
choice of virtual banks on its saved flag stack. -/
theorem ownerOutput_frame (a : Fields d e w) (v : Word d) (other : Option (Word d))
    (tail rest : List Bool) (s : Stacks Port) :
    let out := ownerOutput a v other tail rest s
    out metadata = tail ∧ out source = rest ∧ out secondFlag = other.isSome :: s secondFlag := by
  intro out
  cases other with
  | none =>
    let f := siteOutput false a v (false::tail) rest s
    have hf := siteOutput_frame false a v (false::tail) rest s
    exact ⟨by simp [out,ownerOutput,marked],hf.2.1,by
      change marked f false tail secondFlag = false :: s secondFlag
      simp only [marked,Function.update_self]
      exact congrArg (false :: ·) (hf.2.2.2.2.2.2.1 .size)⟩
  | some u =>
    let publicTail := Evaluator.InputBank.fieldBits (wordBits u) ++ tail
    let f := siteOutput false a v (true::publicTail) (rowBits a u ++ rest) s
    let mid := marked f true publicTail
    have hf := siteOutput_frame false a v (true::publicTail) (rowBits a u ++ rest) s
    have hu := siteOutput_frame true a u tail rest mid
    refine ⟨hu.1,hu.2.1,?_⟩
    apply (hu.2.2.2.2.2.2.1 .size).trans
    change marked f true publicTail secondFlag = true :: s secondFlag
    simp only [marked,Function.update_self]
    exact congrArg (true :: ·) (hf.2.2.2.2.2.2.1 .size)

/-- The primary virtual bank seen by the terminal sorter contains exactly the real
canonical emitted array, for either public presence bit. -/
theorem ownerOutput_primary (hw : 2 ≤ w) (a : Fields d e w) (v : Word d) (other : Option (Word d))
    (tail rest : List Bool) (s : Stacks Port) (rs : List (WordRecord w))
    (hb : s closedBlock = List.ofFn ((blockFormat (2^e) hw).encode (RecordBuffer.slots (2^e) rs)))
    (hz : ∀ i, s (.post false i) = []) :
    ownerOutput a v other tail rest s ∘ Port.post false = SitePost.prestate v (incoming a v)
      (outgoing a v) (SortReplay.emittedBlock hw e rs, []) (comparisonBits a v) := by
  cases other with
  | none => exact siteOutput_prestate hw false a v s (false::tail) rest rs hb hz
  | some u =>
    let pt := Evaluator.InputBank.fieldBits (wordBits u) ++ tail
    let f := siteOutput false a v (true::pt) (rowBits a u ++ rest) s
    let mid := marked f true pt
    have real := siteOutput_prestate hw false a v s (true::pt) (rowBits a u ++ rest) rs hb hz
    have virtual := siteOutput_frame true a u tail rest mid
    funext p
    exact (virtual.2.2.2.2.2.2.2 p).trans (congrFun real p)

/-- A present second bank sees the canonical vacant block and its own virtual address,
boundary messages and comparator suffix, independent of the contents of the real block. -/
theorem ownerOutput_secondary (hw : 2 ≤ w) (a : Fields d e w) (v u : Word d)
    (tail rest : List Bool) (s : Stacks Port) (rs : List (WordRecord w))
    (hb : s closedBlock = List.ofFn ((blockFormat (2^e) hw).encode (RecordBuffer.slots (2^e) rs)))
    (hz : ∀ i, s (.post true i) = []) :
    ownerOutput a v (some u) tail rest s ∘ Port.post true = SitePost.prestate u (incoming a u)
      (outgoing a u) (SortReplay.emittedBlock hw e [], []) (comparisonBits a u) := by
  let pt := Evaluator.InputBank.fieldBits (wordBits u) ++ tail
  let f := siteOutput false a v (true::pt) (rowBits a u ++ rest) s
  let mid := marked f true pt
  have hf := siteOutput_frame false a v (true::pt) (rowBits a u ++ rest) s
  exact siteOutput_prestate hw true a u mid tail rest rs (hf.2.2.2.2.2.1.trans hb)
    (fun i => (hf.2.2.2.2.2.2.2 i).trans (hz i))

/-- Quadratic clock envelope for a public router whose address width, word width, bucket,
and physical comparison-bit segment each fit within the processor's input length. -/
theorem loader_time_le (n : ℕ) (other : Option (Word d)) (hd : d ≤ n) (hw : w ≤ n)
    (hH : 2^e ≤ n) (hL : comparisonSize d e w ≤ n) :
    7*comparisonSize d e w + 9*Nat.clog 2 (n+1)+3 +
      (lanes other * siteTime d e w (blockBits (2^e) w) + 2) ≤ 600*(n+1)^2 := by
  have hc : Nat.clog 2 (n+1) ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n))
  have bytes : blockBits (2^e) w ≤ 20*(n*n) := by
    unfold blockBits
    rw [show 4*2^e*5*w = 20*(2^e*w) by ring]
    exact Nat.mul_le_mul_left 20 (Nat.mul_le_mul hH hw)
  have half : siteTime d e w (blockBits (2^e) w) ≤ 100*(n*n) + 143*n+49 := by
    unfold siteTime geometryTime rowTime
    omega
  have hlanes : lanes other ≤ 2 := by cases other <;> simp [lanes]
  have both := Nat.mul_le_mul hlanes half
  nlinarith only [both,hL,hc,Nat.zero_le n,Nat.zero_le (n*n)]

/-- On the processor's genuine public fields and raw links, all paths stop at the same
time. Exactly one return reaches the continuation. Its occupied banks are precisely the
prestates used by the physical sorting proof, and it preserves the two unread suffixes. -/
theorem loader_spec (n : ℕ) (hw₂ : 2 ≤ w) (a : Fields d e w) (v : Word d) (other : Option (Word d))
    (s : Stacks Port) (tail rest : List Bool) (rs : List (WordRecord w))
    (hd : d ≤ n) (hw : w ≤ n) (hH : 2^e ≤ n) (hL : comparisonSize d e w ≤ n)
    (hi : s metadata = metadataBits n e w v other ++ tail)
    (hs : s source = ownerBits a v other ++ rest)
    (ww : (s widthSource).length = w) (bc : (s bucket).length = 2^e) (hc : s .suffixSize = [])
    (hb : s (.entry (.inl .bits)) = []) (hh : s (.entry (.inl .high)) = [])
    (htmp : s (.entry (.inl .scratch)) = []) (hm : s (.work .count) = [])
    (ht : s (.work .tmp) = []) (hz : ∀ b i, s (.post b i) = [])
    (hblock : s closedBlock = List.ofFn ((blockFormat (2^e) hw₂).encode (RecordBuffer.slots (2^e) rs))) :
    ∃ t ≤ 600*(n+1)^2, ∃ out, loader.Runs t s out ∧
      out metadata = tail ∧ out source = rest ∧ out secondFlag = other.isSome :: s secondFlag ∧
      out ∘ Port.post false = SitePost.prestate v (incoming a v) (outgoing a v)
        (SortReplay.emittedBlock hw₂ e rs, []) (comparisonBits a v) ∧
      (∀ u, other = some u → out ∘ Port.post true = SitePost.prestate u (incoming a u)
        (outgoing a u) (SortReplay.emittedBlock hw₂ e [], []) (comparisonBits a u)) ∧
      (∀ c fuel, loader.body.count c (fuel+t) s = c fuel out) ∧
      ∀ c fuel, loader.body.AllStops c (fuel+t) s ↔ c fuel out := by
  let suffix := Evaluator.InputBank.fieldBits (wordBits v) ++ (secondId other ++ tail)
  let mid := sized s (comparisonSize d e w) suffix
  let out := ownerOutput a v other tail rest mid
  have hb' : mid closedBlock = _ := hblock
  have hz' (b i) : mid (.post b i) = [] := by simpa [mid,sized] using hz b i
  obtain ⟨t,tt,run⟩ := loader_runs n a v other s tail rest hL hi hs ww bc hc hb hh htmp hm ht hz
  have hlen : (s closedBlock).length = blockBits (2^e) w := by rw [hblock,List.length_ofFn]; rfl
  rw [hlen] at tt
  obtain ⟨hmeta,stream,flag⟩ := ownerOutput_frame a v other tail rest mid
  refine ⟨t,tt.trans (loader_time_le n other hd hw hH hL),out,run,hmeta,stream,flag,
    ownerOutput_primary hw₂ a v other tail rest mid rs hb' (hz' false),?_,run.count_eq,run.allStops_iff⟩
  rintro u rfl
  exact ownerOutput_secondary hw₂ a v u tail rest mid rs hb' (hz' true)

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamContractionWires
section
/-! # One team's exact fixed interior wire layout

Real processors read any existing incoming and outgoing handoff frames first, followed
by their own virtual sorter block and, if assigned, one padding block. Unused positions
are pinned zero. Each freely summed wire is an actual frame bit, boundary bit or Batcher
send bit; endpoint clamps and padding never introduce a summation index.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Wires

open VPVNP BurstRAM RAMLayout RAMTape TeamTapeInputRoute
open TeamTapeSorting (Fields)

/-- One word for the program counter and one for the cumulative clock in addition to the
register file; the separate status bit canonically encodes an accepted halt. -/
abbrev frameWidth (k w : ℕ) := 1+(k+2)*w

/-- Interior edge names of one team. The actual RAM width and physical sort word width
are separate parameters, allowing an extra address-phase bit in the sorter. -/
abbrev Edge (r k w e W : ℕ) :=
  (Fin (r-1) × Fin (frameWidth k w)) ⊕ SortEdge (Nat.clog 2 r) e W

variable {r k w e W : ℕ}

/-- All raw shared bits, without duplicate endpoint copies, are in bijection with the
raw register frames and the sorter fields. -/
def edgeEquiv : (Edge r k w e W → Bool) ≃
    (Fin (r-1) → Fin (frameWidth k w) → Bool) × Fields (Nat.clog 2 r) e W :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    ((Equiv.curry _ _ _).prodCongr sortEquiv)

/-- Primary virtual index of a real processor. -/
def primary (j : Fin r) : Word (Nat.clog 2 r) := j.castLE (Nat.le_pow_clog (by decide) r)

/-- At most one additional padded virtual index belongs to the same real owner. -/
def secondary (j : Fin r) : Option (Word (Nat.clog 2 r)) :=
  if h : j.val+r < 2^Nat.clog 2 r then some ⟨j.val+r,h⟩ else none

/-- All virtual blocks are assigned once, under the same owner map as the Batcher verifier. -/
theorem owned_iff (hr : 0 < r) (j : Fin r) (v : Word (Nat.clog 2 r)) :
    TeamSorting.owner hr v = j ↔ v = primary j ∨ secondary j = some v := by
  by_cases hv : v.val < r
  · simp only [TeamSorting.owner,dite_eq_left hv]
    constructor
    · intro h; left; apply Fin.ext; exact congrArg (Fin.val (n := r)) h
    · rintro (rfl|he)
      · rfl
      · unfold secondary at he
        split at he
        · cases he; change j.val+r < r at hv; omega
        · contradiction
  · simp only [TeamSorting.owner,dite_eq_right hv]
    constructor
    · intro h
      have he := congrArg Fin.val h
      change v.val-r = j.val at he
      have add : j.val+r = v.val := by omega
      right; simp [secondary,add,v.isLt]
    · rintro (rfl|he)
      · exact (hv j.isLt).elim
      · unfold secondary at he
        split at he
        · cases he; apply Fin.ext; change j.val+r-r = j.val; omega
        · contradiction

/-- Existing boundary index for a received or transmitted register frame. At either
missing endpoint the physical processor obtains no interior bytes from this field. -/
def frameIndex (receive : Bool) (j : Fin r) : Option (Fin (r-1)) :=
  if receive then
    if h : 0 < j.val then some ⟨j.val-1,by have := j.isLt; omega⟩ else none
  else if h : j.val+1 < r then some ⟨j.val,by omega⟩ else none

/-- The frame received by processor `j+1` is exactly the frame sent by processor `j`. -/
theorem adjacent_frame (j : Fin (r-1)) :
    frameIndex false (⟨j.val, by have := j.isLt; omega⟩ : Fin r) =
      frameIndex true ⟨j.val+1,by have := j.isLt; omega⟩ := by
  have hj := j.isLt
  simp [frameIndex,show j.val+1 < r by omega]

/-- Shared bit positions of one existing register frame, or no positions at an absent
boundary. -/
def frameSlots (receive : Bool) (j : Fin r) : List (Option (Edge r k w e W)) :=
  (frameIndex receive j).elim [] (fun i => List.ofFn (fun t => some (.inl (i,t))))

/-- Read a sender-indexed raw register frame at one real site. -/
def frameInput (fs : Fin (r-1) → Fin (frameWidth k w) → Bool) (receive : Bool) (j : Fin r) : List Bool :=
  (frameIndex receive j).elim [] (fun i => List.ofFn (fs i))

private theorem frames_read (f : Edge r k w e W → Bool) (receive : Bool) (j : Fin r) :
    (frameSlots receive j).map (fun i => i.elim false f) = frameInput (edgeEquiv f).1 receive j := by
  cases h : frameIndex receive j <;> simp [frameSlots,frameInput,h,List.map_ofFn,Function.comp_def]
  rfl

/-- Interior fields before padding, in physical read order for the site compiler. -/
def activeSlots (j : Fin r) : List (Option (Edge r k w e W)) :=
  frameSlots true j ++ frameSlots false j ++
    ((sortSlots (primary j)) ++ (secondary j).elim [] sortSlots).map (Option.map Sum.inr)

/-- Fixed common number of interior positions sufficient for every real processor. -/
def innerWidth (r k w e W : ℕ) :=
  2*frameWidth k w + 2*(10*W + comparisonSize (Nat.clog 2 r) e W)

private theorem frameSlots_le (receive : Bool) (j : Fin r) :
    (frameSlots receive j : List (Option (Edge r k w e W))).length ≤ frameWidth k w := by
  cases h : frameIndex receive j <;> simp [frameSlots,h]

/-- Both endpoint payloads and at most two virtual routing chunks fit the declared
fixed-width interior field. -/
theorem activeSlots_le (j : Fin r) :
    (activeSlots j : List (Option (Edge r k w e W))).length ≤ innerWidth r k w e W := by
  have h₁ := frameSlots_le (k := k) (w := w) (e := e) (W := W) true j
  have h₂ := frameSlots_le (k := k) (w := w) (e := e) (W := W) false j
  cases h : secondary j <;> simp only [activeSlots,List.length_append,List.length_map,h,
    Option.elim_none,Option.elim_some,List.length_nil,sortSlots_length,innerWidth] <;> omega

/-- The interior layout argument to the actual `Diagonal.Layout.slots`. Reading beyond the
active local fields supplies only pinned zeros. -/
def ownerSlots (j : Fin r) (i : Fin (innerWidth r k w e W)) : Option (Edge r k w e W) :=
  ((activeSlots j)[i.val]?).join

private theorem ownerList (j : Fin r) : List.ofFn (ownerSlots (k := k) (w := w) (e := e) (W := W) j) =
    activeSlots j ++ List.replicate (innerWidth r k w e W - (activeSlots j : List (Option (Edge r k w e W))).length) none := by
  have h := activeSlots_le (k := k) (w := w) (e := e) (W := W) j
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,List.length_replicate]; omega
  · intro i hi hj
    rw [List.getElem_ofFn]
    by_cases hx : i < (activeSlots j : List (Option (Edge r k w e W))).length
    · rw [List.getElem_append_left hx]
      simp [ownerSlots,List.getElem?_eq_getElem hx]
    · rw [List.getElem_append_right (by omega),List.getElem_replicate]
      simp [ownerSlots,List.getElem?_eq_none (Nat.le_of_not_gt hx)]

private theorem sortRead (f : Edge r k w e W → Bool) (v : Word (Nat.clog 2 r)) :
    (sortSlots v).map (fun i : Option (SortEdge (Nat.clog 2 r) e W) => (i.map Sum.inr).elim false f) =
      rowBits (edgeEquiv f).2 v := by
  have he (i : Option (SortEdge (Nat.clog 2 r) e W)) :
      (i.map Sum.inr).elim false f = i.elim false (fun z => f (.inr z)) := by cases i <;> rfl
  simp only [he]
  exact sortSlots_read (fun z => f (.inr z)) v

/-- Exact bits consumed by the handoff and sorting parsers, including the common
trailing zero-clamp padding. Interior variables are never used to supply these clamps. -/
theorem ownerSlots_read (f : Edge r k w e W → Bool) (j : Fin r) :
    List.ofFn (fun i => (ownerSlots j i).elim false f) =
      frameInput (edgeEquiv f).1 true j ++ frameInput (edgeEquiv f).1 false j ++
      ownerBits (edgeEquiv f).2 (primary j) (secondary j) ++
      List.replicate (innerWidth r k w e W - (activeSlots j : List (Option (Edge r k w e W))).length) false := by
  change List.ofFn ((fun i : Option (Edge r k w e W) => i.elim false f) ∘ ownerSlots j) = _
  rw [← List.map_ofFn,ownerList,List.map_append,List.map_replicate]
  cases h : secondary j <;> simp only [activeSlots,List.map_append,List.map_map,Function.comp_def,frames_read,
    h,Option.elim_some,Option.elim_none,sortRead,ownerBits,List.append_nil]

end TeamContraction.Wires

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamContractionWireScale
section
/-! # Sublinear interior width of the actual successor and paired-record topology

Each logical input-memory word or instruction probe uses two slots. A height
`clog 2 (2H)` therefore accommodates three blocks of header plus one of instructions in
`4·2^e` slots. The physical sorter width has one extra bit for the read/write ordinal.
Both effects and both possible virtual blocks fit a single uniform little-o estimate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Wires

open TeamScales TeamTapeInputRoute Filter

/-- Physical bucket exponent for doubled read/write slots. -/
abbrev sortExponent (H : ℕ) := Nat.clog 2 (2*H)

/-- Room for the two slots of every initialization and execution probe at a processor. -/
theorem paired_slots_fit (H : ℕ) : 2*(3*H+H) ≤ 4*2^sortExponent H := by
  calc
    _ = 4*(2*H) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)

private theorem index_width {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    Nat.clog 2 r+1 ≤ logWidth r n := by
  have hd : Nat.clog 2 (2*r) = Nat.clog 2 r+1 := by
    rw [Nat.clog_of_two_le (by decide) (by omega),show (2*r+2-1)/2 = r by omega]
  rw [← hd]
  have he : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  rw [he]
  exact Nat.clog_mono_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hn))

/-- All register-frame, comparator and boundary bits counted at their true physical
width, including the actual global zero clamps. -/
theorem innerWidth_bound {r n H : ℕ} (hr : 0 < r) (hn : 0 < n) (hH : 0 < H) (k D : ℕ) :
    let B := logWidth r n ^ D
    innerWidth r k B (sortExponent H) (B+1) ≤ (2*k+686)*H*logWidth r n^(D+2) := by
  intro B
  let L := logWidth r n
  let V := H*B*L^2
  have hd := index_width hr hn
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hB : 1 ≤ B := Nat.one_le_pow _ _ hL
  have hsq : 1 ≤ L^2 := Nat.one_le_pow _ _ hL
  have hb : B ≤ V := (Nat.le_mul_of_pos_left _ hH).trans (Nat.le_mul_of_pos_right _ hsq)
  have hp : 2^sortExponent H ≤ 4*H := (TeamSorting.padding_lt_twice (show 0 < 2*H by omega)).le.trans_eq (by ring)
  have choose : (Nat.clog 2 r+1).choose 2 ≤ L^2 := by
    rw [Nat.choose_two_right,pow_two]
    exact (Nat.div_le_self ..).trans (Nat.mul_le_mul hd (by dsimp [L]; omega))
  have hs : comparisonSize (Nat.clog 2 r) (sortExponent H) (B+1) ≤ 320*V := by
    calc
      _ ≤ 40*(4*H)*(2*B)*L^2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) (by omega)) choose
      _ = _ := by unfold V; ring
  have hf : frameWidth k B ≤ (k+3)*V := by
    change 1+(k+2)*B ≤ (k+3)*V
    rw [show (k+3)*V = (k+2)*V+V by ring]
    have hmul := Nat.mul_le_mul_left (k+2) hb
    omega
  have he : (2*k+686)*H*logWidth r n^(D+2) = (2*k+686)*V := by
    unfold V B L; rw [pow_add]; ring
  rw [he]
  unfold innerWidth
  rw [show (2*k+686)*V = 2*((k+3)*V)+680*V by ring]
  omega

/-- The actual interior-slot count is `o(n)`: one positive team-size exponent works for
every constant multiple of this precise layout, uniformly over all positive teams of
size at most `2^(n^ω)`. -/
theorem eventually_innerWidth (k D : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r →
      (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ω) →
      c*innerWidth r k (logWidth r n^D) (sortExponent (block ξ n)) (logWidth r n^D+1) ≤ n := by
  obtain ⟨ω,hω,hpoly⟩ := eventually_sorting_links (D+2) hξ
  refine ⟨ω,hω,fun c => ?_⟩
  filter_upwards [hpoly (c*(2*k+686)), eventually_ge_atTop 1] with n hcap hn
  intro r hr hrmax
  have hH : 0 < block ξ n := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using
      Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n : ℝ)) (show 0 ≤ 1-ξ/3 by linarith)
  refine (Nat.mul_le_mul_left c (innerWidth_bound hr hn hH k D)).trans ?_
  simpa only [Nat.mul_assoc] using hcap r hr hrmax

end TeamContraction.Wires

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputRouteVerify
section
/-! # Validating the occupied physical sorter banks selected by the router

The saved public presence bit selects the ordinary checker or the conjunction of two
virtual-site checkers. Each canonicality guard has separate scratch; the bank of each
post-pass is wired directly to the router output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute.Verify

open VPVNP BurstRAM RAMTape RAMLayout RAMSerialization TeamTapeSorting

attribute [local instance] TeamTapeSorting.portDecidableEq

/-- Guard scratch for the two virtual blocks alongside the router's actual stacks. -/
abbrev Port := (Bool × Sorter.Port) ⊕ TeamTapeInputRoute.Port

/-- The canonicality guard and sorter on each lane share the physical bank prepared by
the owner, with disjoint scratch. -/
def lanePort (b : Bool) : TeamTapeSorting.Port → Port
  | .inl k => .inl (b,k)
  | .inr k => .inr (.post b k)

private theorem lane_inj (b : Bool) : Function.Injective (lanePort b) := by
  rintro (k | k) (j | j) h <;> simp_all [lanePort]

def lanePair (p : Bool × TeamTapeSorting.Port) := lanePort p.1 p.2

private theorem pair_inj : Function.Injective lanePair := by
  rintro ⟨b, k | k⟩ ⟨c, j | j⟩ h <;> simp_all [lanePair,lanePort]

abbrev presence : Port := .inr secondFlag
def one := TeamTapeSorting.program.onPorts (lanePort false)
def two := (Lanes.both TeamTapeSorting.program).onPorts lanePair

/-- One closed checker on the primary bank, or two closed checks linked by the accepting
halt of the first. The selector is the actual bit retained by the metadata parser. -/
def terminal : FiniteRoutine Port := .ofRoutine
  (Routine.popCase presence (Routine.halt false) one.body two.body)

private theorem stops_choice {K Q R : Type} [DecidableEq K] (k : K) (low : Routine K Q)
    (high : Routine K R) (b : Bool) (s : Stacks K) (rest : List Bool) (h : s k = b :: rest)
    (c : ℕ → Stacks K → Prop) (t : ℕ) :
    (Routine.popCase k (Routine.halt false) low high).AllStops c (t+1) s ↔
      if b then high.AllStops c t (Function.update s k rest)
      else low.AllStops c t (Function.update s k rest) := by
  let outer := Routine.popCase k (Routine.halt false) low high
  change outer.AllStopsFrom c (t+1) (some outer.entry) s ↔ _
  rw [Routine.AllStopsFrom]
  cases b with
  | false =>
    simpa only [outer,Routine.popCase,h,List.head?_cons,List.tail_cons,Function.comp_apply,
      Option.elim_some,Routine.allStopsFrom_none,Bool.false_eq_true,ite_false] using
      Routine.allStopsFrom_install outer low (Sum.inr ∘ Sum.inr ∘ Sum.inl) none (fun _ => rfl)
        c t (some low.entry) (Function.update s k rest)
  | true =>
    simpa only [outer,Routine.popCase,h,List.head?_cons,List.tail_cons,Function.comp_apply,
      Option.elim_some,Routine.allStopsFrom_none,ite_true] using
      Routine.allStopsFrom_install outer high (Sum.inr ∘ Sum.inr ∘ Sum.inr) none (fun _ => rfl)
        c t (some high.entry) (Function.update s k rest)

variable {d e w : ℕ}

/-- Local message formatting and memory consistency at one virtual block. -/
def valid (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w) (a : Fields d e w)
    (x : ℕ → Option (WordRecord w)) (v : Word d) : Prop :=
  FormatAt hw hc a v ∧ MemoryAt (memory hw hc a) v (RAMSort.block (2+e) v.val (wire x))

/-- The conjunction of the checks on precisely the virtual blocks of the real owner. -/
def ownerValid (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w) (a : Fields d e w)
    (x : ℕ → Option (WordRecord w)) (v : Word d) (other : Option (Word d)) : Prop :=
  valid hw hc a x v ∧ ∀ u, other = some u → valid hw hc a x u

/-- For every clock above the two-site budget the branch selected by the public flag
checks exactly the owner's occupied banks. Every branch halts. -/
theorem terminal_spec (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w) (a : Fields d e w)
    (x : ℕ → Option (WordRecord w)) (v : Word d) (other : Option (Word d))
    (s : Stacks Port) (tail : List Bool) (hflag : s presence = other.isSome :: tail)
    (hfirst : s ∘ lanePort false = siteInput hw a v x)
    (hsecond : ∀ u, other = some u → s ∘ lanePort true = siteInput hw a u x)
    (t : ℕ) (ht : 2*siteBudget d e w+1 ≤ t) :
    (∀ c, terminal.body.count c t s =
      @ite ℕ (ownerValid hw hc a x v other) (Classical.propDecidable _) 1 0) ∧
    ∀ c, terminal.body.AllStops c t s := by
  classical
  let n := t-1
  let next := Function.update s presence tail
  have he : t = n+1 := by dsimp [n]; omega
  have hn : siteBudget d e w ≤ n := by dsimp [n]; omega
  have eq (b : Bool) : next ∘ lanePort b = s ∘ lanePort b := by
    funext k; cases k <;> simp [next,lanePort]
  cases other with
  | none =>
    have hr := program_spec hw hc a v x n hn
    have ec (c) : one.body.count c n next =
        @ite ℕ (valid hw hc a x v) (Classical.propDecidable _) 1 0 := by
      rw [one, FiniteRoutine.count_onPorts _ _ (lane_inj false), eq, hfirst]
      exact hr.1 _
    have es (c) : one.body.AllStops c n next := by
      rw [one, FiniteRoutine.allStops_onPorts _ _ (lane_inj false), eq, hfirst]; exact hr.2 _
    constructor
    · intro c
      change (Routine.popCase presence (Routine.halt false) one.body two.body).count c t s = _
      rw [he, Routine.count_popCase, hflag]
      simpa [ownerValid] using ec c
    · intro c
      rw [he]
      exact (stops_choice presence one.body two.body false s tail hflag c n).mpr (es c)
  | some u =>
    let k := siteBudget d e w
    let m := n-k
    have hm : k ≤ m := by dsimp [m,k,n]; omega
    have hk : n = k+m := by dsimp [m,k]; omega
    let bank := next ∘ lanePair
    have hi₀ : bank ∘ Prod.mk false = siteInput hw a v x := (eq false).trans hfirst
    have hi₁ : bank ∘ Prod.mk true = siteInput hw a u x := (eq true).trans (hsecond u rfl)
    let I (p : Word d) := @ite ℕ (valid hw hc a x p) (Classical.propDecidable _) 1 0
    have first : (∀ c, TeamTapeSorting.program.body.count c k (bank ∘ Prod.mk false) = I v) ∧
        ∀ c, TeamTapeSorting.program.body.AllStops c k (bank ∘ Prod.mk false) := by
      rw [hi₀]; exact program_spec hw hc a v x k le_rfl
    have second : ∀ t ≥ m, (∀ c, TeamTapeSorting.program.body.count c t (bank ∘ Prod.mk true) = I u) ∧
        ∀ c, TeamTapeSorting.program.body.AllStops c t (bank ∘ Prod.mk true) := by
      intro t ht; rw [hi₁]; exact program_spec hw hc a u x t (hm.trans ht)
    have checks := Lanes.both_spec TeamTapeSorting.program bank k m (I v) (I u) first second
    have answer : I v * I u = @ite ℕ (ownerValid hw hc a x v (some u)) (Classical.propDecidable _) 1 0 := by
      by_cases hv : valid hw hc a x v <;> by_cases hu : valid hw hc a x u <;> simp [I,ownerValid,hv,hu]
    have ec (c) : two.body.count c n next = I v * I u := by
      rw [two, FiniteRoutine.count_onPorts _ _ pair_inj, hk]; exact checks.1 _
    have es (c) : two.body.AllStops c n next := by
      rw [two, FiniteRoutine.allStops_onPorts _ _ pair_inj, hk]; exact checks.2 _
    constructor
    · intro c
      change (Routine.popCase presence (Routine.halt false) one.body two.body).count c t s = _
      rw [he,Routine.count_popCase,hflag]
      exact (ec c).trans answer
    · intro c
      rw [he]
      exact (stops_choice presence one.body two.body true s tail hflag c n).mpr (es c)

end TeamTapeInputRoute.Verify

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputRouteProcessor
section
/-! # One closed sorter from the physical owner streams and emitted record array -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute.Verify

open VPVNP BurstRAM RAMTape RAMLayout RAMSerialization TeamTapeSorting

attribute [local instance] TeamTapeSorting.portDecidableEq

/-- Stage all of the owner's virtual banks, then use the actual saved flag to run the
correct number of complete physical sorters. -/
def processor : FiniteRoutine Port := (loader.onPorts Sum.inr).followedBy terminal

/-- The processor's two canonicality guard workspaces start empty, alongside the real
parser and closed record-buffer stacks. -/
def initial (s : Stacks TeamTapeInputRoute.Port) : Stacks Port := Sum.elim (fun _ => []) s

variable {d e w : ℕ}

private theorem bank_eq (hw : 2 ≤ w) (lane : Bool) (a : Fields d e w) (v : Word d)
    (rows : Word d → List (WordRecord w)) (out : Stacks TeamTapeInputRoute.Port)
    (h : out ∘ TeamTapeInputRoute.Port.post lane = SitePost.prestate v (incoming a v) (outgoing a v)
      (SortReplay.emittedBlock hw e (rows v),[]) (comparisonBits a v)) :
    initial out ∘ lanePort lane = siteInput hw a v (rowInput e rows) := by
  rw [siteInput,rawBlock_eq_emitted]
  funext p; cases p with
  | inl => rfl
  | inr => exact congrFun h _

/-- Starting from the raw metadata, incident link bits, and closed physical record array,
the owner checker counts exactly the joint local memory/format decision on its assigned
virtual blocks. It halts on all paths, including inconsistent or malformed link messages. -/
theorem processor_spec (n : ℕ) (hw₂ : 2 ≤ w) (cap : 2^d*2^e < 2^w)
    (a : Fields d e w) (v : Word d) (other : Option (Word d))
    (rows : Word d → List (WordRecord w)) (empty : ∀ u, other = some u → rows u = [])
    (s : Stacks TeamTapeInputRoute.Port) (tail rest : List Bool) (hd : d ≤ n) (hw : w ≤ n)
    (hH : 2^e ≤ n) (hL : comparisonSize d e w ≤ n)
    (hi : s metadata = metadataBits n e w v other ++ tail) (hs : s source = ownerBits a v other ++ rest)
    (ww : (s widthSource).length = w) (bc : (s bucket).length = 2^e) (hc : s .suffixSize = [])
    (hb : s (.entry (.inl .bits)) = []) (hh : s (.entry (.inl .high)) = [])
    (htmp : s (.entry (.inl .scratch)) = []) (hm : s (.work .count) = [])
    (ht : s (.work .tmp) = []) (hz : ∀ b i, s (.post b i) = [])
    (hblock : s closedBlock = List.ofFn ((blockFormat (2^e) hw₂).encode (RecordBuffer.slots (2^e) (rows v))))
    (fuel : ℕ) (hbudget : 600*(n+1)^2 + 2*siteBudget d e w+1 ≤ fuel) :
    (∀ c, processor.body.count c fuel (initial s) =
      @ite ℕ (ownerValid hw₂ cap a (rowInput e rows) v other) (Classical.propDecidable _) 1 0) ∧
      ∀ c, processor.body.AllStops c fuel (initial s) := by
  obtain ⟨t,bound,out,run,_,_,hflag,hfirst,hsecond,_,_⟩ :=
    loader_spec n hw₂ a v other s tail rest (rows v) hd hw hH hL hi hs ww bc hc hb hh htmp hm ht hz hblock
  have frame : (loader.onPorts Sum.inr).Runs t (initial s) (initial out) := by
    apply loader.runs_onPorts_framed Sum.inr_injective run (fun _ => rfl) (fun _ => rfl)
    rintro (k|k) h
    · rfl
    · exact (h k rfl).elim
  have hreal := bank_eq hw₂ false a v rows out hfirst
  have hvirtual (u : Word d) (hu : other = some u) := bank_eq hw₂ true a u rows out
    (by simpa only [empty u hu] using hsecond u hu)
  have hx := terminal_spec hw₂ cap a (rowInput e rows) v other (initial out) _ hflag hreal hvirtual
    (fuel-t) (by omega)
  have he : fuel = (fuel-t)+t := by omega
  constructor
  · intro c
    change ((loader.onPorts Sum.inr).body.followedBy terminal.body).count c fuel (initial s) = _
    rw [Routine.count_followedBy, he, frame.count_eq]
    exact hx.1 _
  · intro c
    change ((loader.onPorts Sum.inr).body.followedBy terminal.body).AllStops c fuel (initial s)
    rw [Routine.allStops_followedBy, he, frame.allStops_iff]
    exact hx.2 _

end TeamTapeInputRoute.Verify

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamContractionWireChecks
section
/-! # Unique physical interior bits for a fixed chronological path and register handoffs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Wires

open VPVNP BurstRAM RAMTape RAMSerialization
open TeamTapeSorting TeamTapeInputRoute.Verify
open scoped Classical
attribute [local instance] TeamTapeSorting.portDecidableEq

variable {r k w e W : ℕ}

/-- Checking the primary and all present padding blocks on their real owners is exactly
checking every virtual block once. -/
theorem allOwners_iff (hr : 0 < r) (hw : 2 ≤ W) (hc : 2^(Nat.clog 2 r)*2^e < 2^W)
    (a : Fields (Nat.clog 2 r) e W) (x : ℕ → Option (WordRecord W)) :
    (∀ j : Fin r, ownerValid hw hc a x (primary j) (secondary j)) ↔
      ∀ v, valid hw hc a x v := by
  constructor
  · intro checks v
    let j := TeamSorting.owner hr v
    rcases (owned_iff hr j v).mp rfl with h | h
    · rw [h]; exact (checks j).1
    · exact (checks j).2 v h
  · intro checks j; exact ⟨checks _,fun v _ => checks v⟩

/-- Fixed-length canonical shared register assignment, retaining every bit of each
internal successor frame. -/
def frameAssignment (frames : Fin (r-1) → TeamTapeHandoff.Frame w k) (j : Fin (r-1))
    (i : Fin (frameWidth k w)) : Bool := (frames j).bits[i.val]'((frames j).bits_length.symm ▸ i.isLt)

/-- Every real successor frame is read in its original bit order, with no unused bits. -/
theorem frameAssignment_bits (frames : Fin (r-1) → TeamTapeHandoff.Frame w k) (j : Fin (r-1)) :
    List.ofFn (frameAssignment frames j) = (frames j).bits := by
  apply List.ext_getElem
  · simp [frameWidth,TeamTapeHandoff.Frame.bits_length]
  · intro i hi hj; rw [List.getElem_ofFn]; rfl

/-- The unique successor-frame assignment and the accepted physical sorting fields
together determine exactly one full assignment on the paper's interior wire indices.
Conversely the local memory checks force the old words, including old words on writes. -/
theorem unique_interior_iff (hr : 0 < r) (hw : 2 ≤ W) (hc : 2^(Nat.clog 2 r)*2^e < 2^W)
    (frames : Fin (r-1) → TeamTapeHandoff.Frame w k) (rows : Fin r → List (TeamRecords.Record (Word W)))
    (hf : ∀ j, ∀ z ∈ rows j, ProbeFits z) (hfit : ∀ j, 2*(rows j).length ≤ 4*2^e)
    {actions : List (TeamRecords.Access (Word W))} {records : List (TeamRecords.Record (Word W))}
    (hmatches : TeamRecords.Matches actions records) (timed : TeamRecords.Timed actions)
    (perm : records.Perm (List.ofFn rows).flatten) :
    let x := rowInput e (padRows fun j => packRow (rows j) (hf j))
    (∃! links : Edge r k w e W → Bool,
      (∀ j, List.ofFn ((edgeEquiv links).1 j) = (frames j).bits) ∧
      ∀ j, ownerValid hw hc (edgeEquiv links).2 x (primary j) (secondary j)) ↔
      records = TeamRecords.transcript (fun _ => 0) actions := by
  intro x
  let T := siteBudget (Nat.clog 2 r) e W
  let Good (a : Fields (Nat.clog 2 r) e W) := ∀ v, program.body.count (fun _ _ => 0) T (siteInput hw a v x) = 1
  have hs : (∃! a, Good a) ↔ records = TeamRecords.transcript (fun _ => 0) actions :=
    existsUnique_rowBits hw hc rows hf hfit hmatches timed perm T le_rfl
  have hg (a : Fields (Nat.clog 2 r) e W) : Good a ↔ ∀ j, ownerValid hw hc a x (primary j) (secondary j) := by
    rw [allOwners_iff hr]
    apply forall_congr'
    intro v
    have eq := (program_spec hw hc a v x T le_rfl).1 (fun _ _ => 0)
    rw [eq]
    change (@ite ℕ (valid hw hc a x v) (Classical.propDecidable _) 1 0 = 1) ↔ _
    simp
  let F := frameAssignment frames
  have hframe (links : Edge r k w e W → Bool) :
      (∀ j, List.ofFn ((edgeEquiv links).1 j) = (frames j).bits) ↔ (edgeEquiv links).1 = F := by
    constructor
    · intro h; funext j
      exact List.ofFn_injective ((h j).trans (frameAssignment_bits frames j).symm)
    · intro h j; rw [h]; exact frameAssignment_bits frames j
  rw [← hs]
  constructor
  · rintro ⟨links,hl,unique⟩
    refine ⟨(edgeEquiv links).2,(hg _).mpr hl.2,?_⟩
    intro a ha
    let other := edgeEquiv.symm (F,a)
    have eq : edgeEquiv other = (F,a) := edgeEquiv.apply_symm_apply _
    have hother := unique other ⟨(hframe other).mpr (congrArg Prod.fst eq),
      (hg _).mp (by rwa [eq])⟩
    exact (congrArg Prod.snd eq).symm.trans (congrArg (fun z => (edgeEquiv z).2) hother)
  · rintro ⟨a,ha,unique⟩
    let links := edgeEquiv.symm (F,a)
    have eq : edgeEquiv links = (F,a) := edgeEquiv.apply_symm_apply _
    refine ⟨links,⟨(hframe links).mpr (congrArg Prod.fst eq),(hg _).mp (by rwa [eq])⟩,?_⟩
    intro other ho
    apply edgeEquiv.injective
    rw [eq]
    exact Prod.ext ((hframe other).mp ho.1) (unique _ ((hg _).mpr ho.2))

end TeamContraction.Wires

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteConsistencyLinks
section
/-! # Individual accepted assignments of physical sorter and handoff links

For a fixed path and its emitted records, even a single successful interior assignment
forces the native old-word transcript and the canonical register and sorting messages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP BurstRAM RAMTape RAMLayout RAMMemory RAMSerialization RAMSort RAMBoundary
open TeamContraction.Wires TeamTapeSorting TeamTapeInputRoute.Verify
open scoped Classical

variable {r k w e W : ℕ}

/-- The actual canonical transmitted bits for a fixed array of emitted words and the
computed register frames at the internal real-site boundaries. -/
def canonicalLinks (hw : 2 ≤ W) (frames : Fin (r-1) → TeamTapeHandoff.Frame w k)
    (x : ℕ → Option (WordRecord W)) : Edge r k w e W → Bool :=
  edgeEquiv.symm (frameAssignment frames,
    encodeFields hw (actualMemoryMessages (2+e) (Nat.clog 2 r) (wire x)) (actualFits x))

/-- For each individual raw interior assignment, acceptance at every real owner forces
the native memory history and every canonical register and sorting bit. Conversely
those canonical bits pass all local checks whenever the guesses are the native history. -/
theorem valid_links_iff (hr : 0 < r) (hw : 2 ≤ W) (hc : 2^(Nat.clog 2 r)*2^e < 2^W)
    (frames : Fin (r-1) → TeamTapeHandoff.Frame w k) (x : ℕ → Option (WordRecord W))
    {es : List (TeamRecords.Access (Word W))} {rs : List (TeamRecords.Record (Word W))}
    (he : TeamRecords.Matches es rs) (ht : TeamRecords.Timed es)
    (hp : (rs.flatMap TeamRecords.pair).Perm (occupied ((2+e)+Nat.clog 2 r) x))
    (links : Edge r k w e W → Bool) :
    ((∀ j, List.ofFn ((edgeEquiv links).1 j) = (frames j).bits) ∧
      ∀ j, ownerValid hw hc (edgeEquiv links).2 x (primary j) (secondary j)) ↔
      links = canonicalLinks hw frames x ∧ rs = TeamRecords.transcript (fun _ => 0) es := by
  let m := actualMemoryMessages (2+e) (Nat.clog 2 r) (wire x)
  have hf : m.FitsWord := actualFits x
  rw [allOwners_iff hr]
  simp only [valid,forall_and]
  rw [pairedMemory_iff_transcript x _ he ht hp]
  constructor
  · rintro ⟨f,fmt,mem,history⟩
    refine ⟨edgeEquiv.injective ?_,history⟩
    rw [canonicalLinks,Equiv.apply_symm_apply]
    apply Prod.ext
    · funext j; exact List.ofFn_injective ((f j).trans (frameAssignment_bits frames j).symm)
    · exact fields_eq_encode hw hc _ m hf fmt mem
  · rintro ⟨rfl,hist⟩
    simp only [canonicalLinks,Equiv.apply_symm_apply]
    exact ⟨frameAssignment_bits frames,format_encode hw hc m hf,memory_encode hw hc m hf,hist⟩

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0233x2
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMEvaluate
section
/-!
# Native evaluation of an advised bit circuit on a residue-entry query

The RAM fixes its code independently of every field, length and advice word.
Correctness includes arbitrary shared gate references and all gate-free outputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- Six native operand words for the selected bit verifier. -/
def frame (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) : Frame :=
  ⟨k,v,advice,base,address base c.output,u⟩

/-- Memory supplies the compiled gate records packed in consecutive words. -/
def hasAdvice (m : Memory w) (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) : Prop :=
  let data := adviceData (w := w) (List.ofFn (rows base c.program))
  ∀ i : Fin data.length, m (advice+i.val) = data[i.val]

/-- Each of the six operands and the compiled advice fit, so the gate reader
reaches the designated value after the two complete loops. Its count of ordinary
instructions is exact for each private tape, independently of its bits. -/
theorem evaluate_stores_preserves (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) (y : Fin v → Bool) (s : Bank w) (m : Memory w)
    (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
    (hx : queryLoaded m base x) (ha : hasAdvice m base advice c) :
    ∃ z mz, Exact pub macros evaluate s m (List.ofFn y) (6*v+14*k+11) z mz ∧
      z 42 = wordBit w (c.eval (Sum.elim x y)) ∧ z 38 = 1 ∧
      Knows base x y (c.program.run (Sum.elim x y)) mz ∧
      ∀ a, a < base+2+u ∨ gateBase base u v+k ≤ a → mz a = m a := by
  let d := frame base advice c
  let bs := List.ofFn y
  let rs := List.ofFn (rows base c.program)
  let start := base + 2 + u
  let dest := gateBase base u v
  have hspace : dest + k ≤ advice := hf.1
  have hlimit : advice + 3*k < 2^w := hf.2
  have hword : 1 < 2^w := by dsimp only [dest,gateBase] at hspace; omega
  let e := effect false s m setup
  obtain ⟨hstable,hcursor,hcounter,hmem,htrace⟩ := setup_effect d s m hs
  have hsetup : Exact pub macros setup s m [] 6 e.bank m :=
    ⟨e.trace, by simpa only [hmem] using setup_runs pub macros s m, htrace⟩
  obtain ⟨t,hrguess,ht,hc⟩ := guess_loop pub macros d bs e.bank m 0 start hstable hcounter hcursor
    (by simp [d,frame,bs]) (by dsimp only [d,frame,dest,gateBase] at *; omega)
    (by simp [bs,start]; dsimp only [dest,gateBase] at hspace; omega)
  let mt := putBits m start bs
  let t₁ := Function.update t (41 : Reg) (t 39)
  let t₂ := Function.update t₁ (42 : Reg) (t₁ 34)
  have cp₁ : Exact pub macros (.copy 41 39) t mt [] 1 t₁ mt :=
    ⟨_, Runs.localStep mt rfl rfl, by simp [TraceOK,tick]⟩
  have cp₂ : Exact pub macros (.copy 42 34) t₁ mt [] 1 t₂ mt :=
    ⟨_, Runs.localStep mt rfl rfl, by simp [TraceOK,tick]⟩
  have ht₂ : d.stable t₂ := by
    rcases ht with ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅⟩,h₆,h₇⟩
    simp [Frame.stable, Frame.loaded, t₂, t₁, Function.update,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇]
  have hi₂ : t₂ 41 = word w 0 := by simp [t₂,t₁,Function.update,ht.2.2]
  have hc₂ : t₂ 40 = word w dest := by simpa [t₂,t₁,Function.update,dest,gateBase,start,bs] using hc
  have hp₂ : t₂ 42 = word w advice := by simpa [t₂,t₁,Function.update] using (show t 34 = word w advice from ht.1.2.2.1)
  have hrows : loadedRows mt advice rs := by
    apply loadedRows_congr _ _ (fun j hj => putBits_outside m start bs j (Or.inr (by
      simp [bs,start]; dsimp only [dest,gateBase] at hspace; omega)))
    apply loadedRows_of_packed m advice rs ha
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    have h := rows_addresses base c.program i
    change _ < dest+k ∧ _ < dest+k at h
    exact ⟨h.1.trans_le (by omega),h.2.trans_le (by omega)⟩
  obtain ⟨z,hgate,hz⟩ := gate_loop pub macros d rs t₂ mt 0 dest advice ht₂ hi₂ hc₂ hp₂
    (by simp [rs,d,frame]) (by dsimp only [d,frame]; omega) (by simpa [rs] using hspace)
    (by simpa [rs] using hlimit) hrows
  let mz := putRows mt dest rs
  let z' := Function.update z (42 : Reg) (mz (z 36).val)
  have hload : Exact pub macros (.load 42 36) z mz [] 1 z' mz :=
    ⟨_,Runs.load pub macros _ _ z mz,by simp [TraceOK]⟩
  have full := hsetup.seq (hrguess.seq (cp₁.seq (cp₂.seq (hgate.seq hload))))
  refine ⟨z',mz,?_,?_,?_,?_,?_⟩
  · convert full using 1 <;> simp [evaluate,Code.block,bs,rs]
    omega
  · have houtput := read_output hword (putBits_knows m base x y hx) c
    have haddr := address_lt base c.output
    have hreg : z 36 = word w (address base c.output) := hz.1.2.2.2.2.1
    rw [show z' 42 = mz (z 36).val by simp [z'], hreg, word_val _ _ (by change _ < dest+k at haddr; omega)]
    exact (congrFun (putRows_typed mt base c.program) _).trans houtput
  · simp [z',hz.2.1]
  · change Knows base x y _ (putRows mt (gateBase base u v) (List.ofFn (rows base c.program)))
    rw [putRows_typed]
    exact executeGates_correct hword (putBits_knows m base x y hx) c.program

  · intro a ha
    change putRows mt dest rs a = m a
    rw [putRows_outside mt dest rs a (by simp [dest,rs,gateBase] at *; omega)]
    exact putBits_outside m start bs a (by simp [start,bs,gateBase] at *; omega)

/-- Normal execution materializes every shared input and output wire, including
those read by a subsequent multi-output decoder. -/
theorem evaluate_stores (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) (y : Fin v → Bool) (s : Bank w) (m : Memory w)
    (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
    (hx : queryLoaded m base x) (ha : hasAdvice m base advice c) :
    ∃ z mz, Exact pub macros evaluate s m (List.ofFn y) (6*v+14*k+11) z mz ∧
      z 42 = wordBit w (c.eval (Sum.elim x y)) ∧ z 38 = 1 ∧
      Knows base x y (c.program.run (Sum.elim x y)) mz := by
  obtain ⟨z,mz,r,b,one,values,_⟩ := evaluate_stores_preserves pub macros base advice c x y s m hf hs hx ha
  exact ⟨z,mz,r,b,one,values⟩

/-- Normal evaluation returns the circuit's selected output in register 42. -/
theorem evaluate_checked (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) (y : Fin v → Bool) (s : Bank w) (m : Memory w)
    (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
    (hx : queryLoaded m base x) (ha : hasAdvice m base advice c) :
    ∃ z mz, Exact pub macros evaluate s m (List.ofFn y) (6*v+14*k+11) z mz ∧
      z 42 = wordBit w (c.eval (Sum.elim x y)) ∧ z 38 = 1 := by
  obtain ⟨z,mz,run,answer,one,_⟩ := evaluate_stores pub macros base advice c x y s m hf hs hx ha
  exact ⟨z,mz,run,answer,one⟩

/-- A verifier returning one passes the guard and the physical program accepts
after precisely the advertised number of ticks. -/
theorem reader_accepts (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) (y : Fin v → Bool) (s : Bank w) (m : Memory w)
    (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
    (hx : queryLoaded m base x) (ha : hasAdvice m base advice c) (hy : c.eval (Sum.elim x y) = true) :
    ∃ es, TeamRAM.execute (machine.fetch pub macros) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es ∧
      TraceOK es (List.ofFn y) (ticks k v) := by
  obtain ⟨z,mz,⟨es,run,htr⟩,hz,hone⟩ := evaluate_checked pub macros base advice c x y s m hf hs hx ha
  have accept : z 42 = z 38 := by rw [hz,hone,hy]; rfl
  have ok : Runs pub macros (.ifEq 42 38 .nop .reject) z mz [tick w,tick w] z mz :=
    .ifEq (by rw [ite_eq_left accept]; exact Runs.localStep mz rfl rfl)
  have whole : Runs pub macros reader s m (es++[tick w,tick w]) z mz := .seq run ok
  have finalTrace : TraceOK [tick w,tick w] [] 2 := by simp [TraceOK,tick]
  exact ⟨_,whole.execute,by simpa [ticks,Nat.add_assoc] using htr.append finalTrace⟩

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMGather
section
/-!
# Native indirect gather of the public residue query

The advised source list contains one physical address per public query bit.
The source address is fetched before the bit at that address is read. Only
the constant bits and the consecutive query destination words are changed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA

/-- Initialize the valuation bank with its two constants and calculate the address
of the gather list immediately following the gate records. -/
def gatherSetup : Code := .block [
  .constant 38 1, .constant 39 0, .copy 40 35, .store 40 39,
  .binary .add 40 40 38, .store 40 38, .binary .add 40 40 38,
  .constant 42 3, .binary .mul 42 32 42, .binary .add 42 34 42, .copy 41 39]

/-- Gather a bit from the indicated actual shared address. -/
def gatherBody : Code := .block [
  .load 43 42, .load 44 43, .store 40 44,
  .binary .add 40 40 38, .binary .add 42 42 38, .binary .add 41 41 38]

/-- Materialize the full query using the number of bits in the installed frame. -/
def gather : Code := .seq gatherSetup (.whileLt 41 37 gatherBody)

variable {w : ℕ}

/-- Natural multiplication agrees with the machine's modular multiplication. -/
theorem word_mul (w i j : ℕ) : word w (i*j) = word w i * word w j := Fin.ext (Nat.mul_mod ..)

/-- The two constant writes at the start of the valuation bank. -/
def setConstants (m : Memory w) (base : ℕ) : Memory w :=
  Function.update (Function.update m base 0) (base+1) 1

/-- The input lists are an address stream and a canonical bit at each referenced
physical source. -/
def sourcesAt (m : Memory w) (ip : ℕ) : List (ℕ × Bool) → Prop
  | [] => True
  | (addr,b)::xs => m ip = word w addr ∧ addr < 2^w ∧ m addr = wordBit w b ∧ sourcesAt m (ip+1) xs

/-- A write outside the source and gather-list intervals preserves the input table. -/
theorem sourcesAt_update (m : Memory w) (ip : ℕ) (xs : List (ℕ × Bool)) (a : ℕ) (b : Word w)
    (h : sourcesAt m ip xs) (he : a < ip) (hs : ∀ t ∈ xs, t.1 ≠ a) :
    sourcesAt (Function.update m a b) ip xs := by
  induction xs generalizing ip with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨addr,bit⟩ := x
    obtain ⟨hh,hf,hb,ht⟩ := h
    have other := hs (addr,bit) (by simp)
    exact ⟨(Function.update_of_ne (by omega : ip ≠ a) ..).trans hh,hf,
      (Function.update_of_ne other ..).trans hb,ih _ ht (by omega) (fun t h => hs _ (by simp [h]))⟩

/-- Word effects of the gather initializer, including the actual two stores. -/
theorem gather_setup_effect (d : Frame) (s : Bank w) (m : Memory w) (hs : d.loaded s)
    (hb : d.base+1 < 2^w) :
    let e := effect false s m gatherSetup
    d.stable e.bank ∧ e.bank 40 = word w (d.base+2) ∧ e.bank 41 = 0 ∧
      e.bank 42 = word w (d.advice+3*d.gates) ∧ e.mem = setConstants m d.base ∧
      TraceOK e.trace [] 11 := by
  rcases hs with ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
  have add1 (a : ℕ) : word w a + 1 = word w (a+1) := (word_add w a 1).symm
  have mul3 (a : ℕ) : word w a * Fin.ofNat (2^w) 3 = word w (3*a) := by
    rw [Nat.mul_comm,word_mul]; rfl
  simp only [gatherSetup,Code.block,effect]
  simp [Frame.stable,Frame.loaded,Function.update, BinaryOp.eval, TraceOK,tick,setConstants,
    h₀,h₁,h₂,h₃,h₄,h₅,-word_add,word_val _ _ (show d.base<2^w by omega)]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change word w d.base + 1 + 1 = word w (d.base+2)
    rw [add1,add1]
  · rw [word_add,← mul3]
    rfl
  · change Function.update (Function.update m d.base 0) (word w d.base + 1).val 1 =
      Function.update (Function.update m d.base 0) (d.base+1) 1
    rw [add1,word_val _ _ hb]

/-- A complete indirect fetch, write and cursor advance takes six ticks and
leaves the six header operands and the two fixed constants unchanged. -/
theorem gather_body_effect (d : Frame) (s : Bank w) (m : Memory w) (hs : d.stable s)
    (start ip i a : ℕ) (b : Bool) (hstart : s 40 = word w start) (hi : s 41 = word w i)
    (hip : s 42 = word w ip) (hword : m ip = word w a) (hbit : m a = wordBit w b)
    (hsfit : start < 2^w) (hifit : ip < 2^w) (hafit : a < 2^w) :
    let e := effect false s m gatherBody
    d.stable e.bank ∧ e.bank 40 = word w (start+1) ∧ e.bank 41 = word w (i+1) ∧
      e.bank 42 = word w (ip+1) ∧ e.mem = Function.update m start (wordBit w b) ∧ TraceOK e.trace [] 6 := by
  rcases hs with ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅⟩,h₆,h₇⟩
  simp [gatherBody,Code.block,effect,Frame.stable,Frame.loaded,Function.update,BinaryOp.eval,TraceOK,tick,
    h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hstart,hi,hip,word_val _ _ hsfit,word_val _ _ hifit,word_val _ _ hafit,
    hword,hbit]

/-- Scan all query bits on true memory, maintaining the source addresses and
their values while earlier output words are written. -/
theorem gather_loop (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (d : Frame)
    (s : Bank w) (m : Memory w) (start ip i : ℕ) (xs : List (ℕ × Bool))
    (hs : d.stable s) (hstart : s 40 = word w start) (hi : s 41 = word w i) (hip : s 42 = word w ip)
    (hn : i+xs.length = d.query) (hq : d.query < 2^w) (hsrc : sourcesAt m ip xs)
    (hsep : start + xs.length ≤ ip) (hipFit : ip + xs.length < 2^w)
    (hdis : ∀ t ∈ xs, t.1 < start ∨ start+xs.length ≤ t.1) :
    ∃ t, Exact pub mac (.whileLt 41 37 gatherBody) s m [] (7*xs.length+1) t
      (putBits m start (xs.map Prod.snd)) ∧ d.stable t := by
  induction xs generalizing s m start ip i with
  | nil =>
    have he : i=d.query := by simpa using hn
    exact ⟨s,⟨[tick w],.whileDone (by simp [hi,hs.1.2.2.2.2.2,he]),by simp [TraceOK,tick]⟩,hs⟩
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    have hit : i<d.query := by simp at hn; omega
    have guard : s 41 < s 37 := by
      change (s 41).val < (s 37).val
      rw [hi,hs.1.2.2.2.2.2,word_val _ _ (hit.trans hq),word_val _ _ hq]; exact hit
    obtain ⟨ha,haf,hb,ht⟩ := hsrc
    let e := effect false s m gatherBody
    obtain ⟨hst,hst',hi',hip',hm',he⟩ := gather_body_effect d s m hs start ip i a b hstart hi hip
      ha hb (by simp at hsep hipFit; omega) (by simp at hipFit; omega) haf
    have hnext : sourcesAt e.mem (ip+1) xs := by
      rw [show e.mem = _ from hm']
      apply sourcesAt_update _ _ _ _ _ ht (by simp at hsep; omega)
      intro t ht
      have hd := hdis t (by simp [ht])
      simp only [List.length_cons] at hd; omega
    obtain ⟨t,⟨es,hr,tr⟩,hz⟩ := ih e.bank e.mem (start+1) (ip+1) (i+1) hst hst' hi' hip'
      (by simp at hn; omega) hnext (by simp at hsep; omega) (by simp at hipFit; omega)
      (fun t ht => by have hh := hdis t (by simp [ht]); simp only [List.length_cons] at hh; omega)
    have step := Runs.whileStep guard (effect_runs pub mac false s m gatherBody (by decide)) hr
    have tr' := (he.append tr).cons_tick
    refine ⟨t,⟨tick w :: (e.trace++es),?_,?_⟩,hz⟩
    · simpa only [List.map_cons,putBits,← hm'] using step
    · rw [show 7*((a,b)::xs).length+1 = 6+(7*xs.length+1)+1 by simp; omega]
      exact tr'

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyScatterLoop
section
/-! # Correctness and trace uniqueness of the native tally scatter loop -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyScatter

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val word_add TraceOK)

variable {w : ℕ}

theorem recordsAt_congr (m m' : Memory w) (rs : List (ℕ × ℕ)) (p : ℕ)
    (h : RecordsAt m p rs) (he : ∀ a, p ≤ a → a < p+2*rs.length → m' a = m a) :
    RecordsAt m' p rs := by
  induction rs generalizing p with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨a,b,ht⟩ := h
    have hp := he p le_rfl (by simp)
    have hp' := he (p+1) (by omega) (by simp; omega)
    refine ⟨hp ▸ a, hp' ▸ b, ih (p+2) ht (fun j hj hbound => he j (by omega) ?_)⟩
    simp only [List.length_cons] at *
    omega

private theorem word_val_self (a : Word w) : word w a.val = a :=
  Fin.ext (word_val w a.val a.isLt)

private theorem after_cons (base i v p : ℕ) (m : Memory w) (rs : List (ℕ × ℕ))
    (hv : (m (p+1)).val = v) :
    after base rs (Function.update m (base+i) (m (base+i) + m (p+1))) = after base ((i,v)::rs) m := by
  have he : word w v = m (p+1) := hv ▸ word_val_self _
  funext a
  by_cases h : a = base+i
  · subst a
    simp [after, incrementAt, he, add_assoc]
  · simp [after, incrementAt, h, Ne.symm h]

/-- When the natural sum fits the word, reading the final physical tally returns
the integer subtotal without reduction modulo the word width. -/
theorem after_val (base a : ℕ) (rs : List (ℕ × ℕ)) (m : Memory w)
    (h : (m a).val + incrementAt base a rs < 2^w) :
    (after base rs m a).val = (m a).val + incrementAt base a rs := by
  have hi : incrementAt base a rs < 2^w := by omega
  simp only [after, Fin.val_add, word_val w _ hi, Nat.mod_eq_of_lt h]

/-- At tally coordinate `i` the increment is exactly the sum of every record
targeting that coordinate, including repeated visits. -/
theorem incrementAt_coordinate (base i : ℕ) (rs : List (ℕ × ℕ)) :
    incrementAt base (base+i) rs = ((rs.filter (fun r => decide (r.1 = i))).map Prod.snd).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : r.1 = i <;> simp [incrementAt, h, ih]

/-- The final memory equals the initial memory plus all increments at each address.
The only ticks other than the thirteen ticks per record are the final loop test. -/
theorem loop_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (rs : List (ℕ × ℕ)) {base dim p stop : ℕ}
    (hs : Loaded s base dim p stop) (hend : p+2*rs.length = stop)
    (hbase : base+dim ≤ 2^w) (hsep : Separate base dim p stop) (hr : RecordsAt m p rs)
    (hcoords : ∀ r ∈ rs, r.1 < dim) (htally : ∀ a, (m a).val + incrementAt base a rs < 2^w) :
    ∃ es t, Runs pub mac (.whileLt 50 51 body) s m es t (after base rs m) ∧
      Loaded t base dim stop stop ∧ Preserved s t ∧ TraceOK es [] (13*rs.length+1) := by
  induction rs generalizing s m p with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at hend
    subst stop
    have he : s 50 = s 51 := Fin.ext (hs.2.2.1.trans hs.2.2.2.1.symm)
    have hm : after base [] m = m := by ext; simp [after,incrementAt]
    rw [hm]
    refine ⟨_, s, .whileDone (by simp [he]), hs, (fun _ _ _ _ _ _ _ => rfl), ?_⟩
    simp [TraceOK,tick]
  | cons r rs ih =>
    obtain ⟨i,v⟩ := r
    have hh : p+2+2*rs.length = stop := by simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hend
    have hi := hcoords (i,v) (List.mem_cons_self)
    change i < dim at hi
    have hguard : s 50 < s 51 := by
      change (s 50).val < (s 51).val
      rw [hs.2.2.1,hs.2.2.2.1]; omega
    obtain ⟨hcoord,hinc,hrest⟩ := hr
    have hv : (m (base+i)).val + v < 2^w := by
      have h := htally (base+i)
      simp [incrementAt] at h
      omega
    obtain ⟨es,t,hbody,hloaded,hpres,htrace⟩ := body_runs pub mac s m hs (by omega) hi (by omega)
      hv hcoord hinc
    let m' := Function.update m (base+i) (m (base+i)+m (p+1))
    have hdis := hsep i hi
    have hr' : RecordsAt m' (p+2) rs := recordsAt_congr m m' rs _ hrest (fun a ha hb => by
      have : a ≠ base+i := by omega
      simp [m',this])
    have hs' : Separate base dim (p+2) stop := by
      intro j hj
      have h := hsep j hj
      omega
    have ht' (a : ℕ) : (m' a).val + incrementAt base a rs < 2^w := by
      have h := htally a
      by_cases ha : a = base+i
      · subst a
        have hadd : (m (base+i)+m (p+1)).val = (m (base+i)).val + v := by
          rw [Fin.val_add, Nat.mod_eq_of_lt (by omega),hinc]
        simpa [m',hadd,incrementAt,Nat.add_assoc] using h
      · simpa [m',incrementAt,ha,Ne.symm ha] using h
    obtain ⟨fs,z,hloop,hz,hpz,hfz⟩ := ih t m' hloaded hh hs' hr' (fun j hj => hcoords _ (.tail _ hj)) ht'
    have run := Runs.whileStep hguard hbody hloop
    change Runs pub mac (.whileLt 50 51 body) s m _ z (after base rs m') at run
    rw [show after base rs m' = after base ((i,v)::rs) m from after_cons base i v p m rs hinc] at run
    refine ⟨_, z, run, hz, hpres.trans hpz, ?_⟩
    have he : 12+(13*rs.length+1)+1 = 13*((i,v)::rs).length+1 := by simp; omega
    simpa only [he, List.nil_append] using (htrace.append hfz).cons_tick

/-- The complete fragment returns after exactly `13 * rs.length + 3` native ticks.
Every address is updated by its natural subtotal, all private choices are empty and
all signs are positive. -/
theorem scatter_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (rs : List (ℕ × ℕ)) {base dim p stop : ℕ} (hs : Loaded s base dim p stop)
    (hend : p+2*rs.length = stop) (hbase : base+dim ≤ 2^w) (hsep : Separate base dim p stop)
    (hr : RecordsAt m p rs) (hcoords : ∀ r ∈ rs, r.1 < dim)
    (htally : ∀ a, (m a).val + incrementAt base a rs < 2^w) :
    ∃ es t, Runs pub mac scatter s m es t (after base rs m) ∧ Loaded t base dim stop stop ∧
      Preserved s t ∧ TraceOK es [] (13*rs.length+3) := by
  obtain ⟨es,t,run,hz,hpres,htrace⟩ := loop_runs pub mac s m rs hs hend hbase hsep hr hcoords htally
  have he : t 50 = t 51 := Fin.ext (hz.2.2.1.trans hz.2.2.2.1.symm)
  let mt := after base rs m
  have tail : Runs pub mac (.ifEq 50 51 .nop .reject) t mt [tick w,tick w] t mt :=
    .ifEq (by rw [ite_eq_left he]; exact Runs.localStep _ rfl rfl)
  have ht : TraceOK [tick w,tick w] [] 2 := by simp [TraceOK,tick]
  exact ⟨_,t,.seq run tail,hz,hpres,by simpa [Nat.add_assoc] using htrace.append ht⟩

/-- The emitted native table accepts exactly one trace and its choice tape for a
valid scatter execution. This uses the inverse instruction decoding theorem. -/
theorem scatter_execute_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt}
    (h : Runs pub mac scatter s m es t mt) (bits : List (List Bool)) (fs : List (TeamRAM.Event w)) :
    TeamRAM.execute (scatter.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
      fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  rw [Code.execute_iff_runs (c := scatter) (by decide)]
  constructor
  · rintro ⟨⟨z,mz,run⟩,rfl⟩
    obtain ⟨rfl,_,_⟩ := h.unique_of_deterministic (by decide) run
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨t,mt,h⟩,rfl⟩

end DiagonalTallyScatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMReplay
section
/-!
# Uniqueness of the residue reader on ordinary binary choices

An ordinary branch consumes exactly one bit; arithmetic and memory probes
consume none. Two terminating paths whose flattened tapes extend to the same
word consequently agree in every event, register and memory write.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM RoutingISA

variable {w : ℕ} {S : Type*}

/-- A native instruction does not call a private machine with a separate choice tape. -/
def ordinary (i : TeamRAM.Instr w S) : Bool :=
  match i with
  | .call .. => false
  | _ => true

private theorem guess_agrees (i : TeamRAM.Instr w S) (h : ordinary i = true)
    {bs cs rest rest' : List Bool} {old : List (Word w)} {v v' : S × TeamRAM.Sign}
    (hb : i.advance bs old = some v) (hc : i.advance cs old = some v')
    (ht : bs ++ rest = cs ++ rest') : bs = cs := by
  cases i with
  | accept | reject => contradiction
  | call => contradiction
  | localStep | load | store =>
    cases bs <;> cases cs <;> first | rfl | contradiction
  | choose f =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      cases cs with
      | nil => contradiction
      | cons c cs =>
        cases bs <;> cases cs <;> first | contradiction | simpa using (List.cons.inj ht).1

/-- Native execution without private calls has at most one terminating trace
compatible with a given extended stream of binary guesses. -/
theorem native_unique {P : S → TeamRAM.Instr w S} (ordinaryTable : ∀ s, ordinary (P s) = true)
    {s m es t mt} (a : NativePrefix P s m es t mt) (endA : P t = .accept)
    {fs z mz} (b : NativePrefix P s m fs z mz) (endB : P z = .accept)
    {tail tail' : List Bool}
    (shared : es.flatMap TeamRAM.Event.choices ++ tail = fs.flatMap TeamRAM.Event.choices ++ tail') :
    es = fs ∧ t = z ∧ mt = mz := by
  induction a generalizing fs z mz tail tail' with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons ha _ _ => simp [endA,TeamRAM.Instr.action] at ha
  | @cons s m act bits next sign rs t mt ha hs _ ih =>
    cases b with
    | nil => simp [endB,TeamRAM.Instr.action] at ha
    | @cons _ _ act' bits' next' sign' rs' _ _ ha' hs' run' =>
      have he := Option.some.inj (ha.symm.trans ha')
      subst act'
      simp only [List.flatMap_cons, List.append_assoc] at shared
      obtain rfl := guess_agrees (P s) (ordinaryTable s) hs hs' shared
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans hs'))
      obtain ⟨rfl,rfl,rfl⟩ := ih endA run' endB (List.append_cancel_left shared)
      exact ⟨rfl,rfl,rfl⟩

/-- An execution of a whole structured program ends at the last native PC
with the very same post-state. -/
theorem at_last {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (r : Runs pub macros c s m es t mt) :
    NativePrefix (c.program.fetch pub macros) ⟨0,s⟩ m es ⟨Fin.last c.slots,t⟩ mt := by
  let lab (i : ℕ) : Fin (c.slots+1) := ⟨min i c.slots, by omega⟩
  have hc : Contains c.row lab 0 c.slots c := by
    intro i _ hi
    have hlt : i < c.slots := by omega
    simp [lab, Code.row, min_eq_left hlt.le, hlt]
  have h := r.nativePrefix c.row lab hc
  rw [show fetch c.row pub macros = c.program.fetch pub macros by funext q; exact fetch_row c pub macros q] at h
  simpa only [show lab 0 = 0 by ext; simp [lab], show lab c.slots = Fin.last c.slots by ext; simp [lab]] using h

/-- For an all-ordinary opcode table, structured returns on compatible guess
streams agree, including final registers. -/
theorem unique_returns {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} (h : ∀ pc, c.program.tag pc = .native)
    {s m es t mt} (a : Runs pub macros c s m es t mt)
    {fs z mz} (b : Runs pub macros c s m fs z mz) {tail tail' : List Bool}
    (shared : es.flatMap TeamRAM.Event.choices ++ tail = fs.flatMap TeamRAM.Event.choices ++ tail') :
    es = fs ∧ t = z ∧ mt = mz := by
  have ordinaryTable (q) : ordinary (c.program.fetch pub macros q) = true := by
    simp only [TeamOpcode.Program.fetch,h]
    split
    · cases ((c.program.base.code q.pc).resize w).runLogged pub q.logged <;> simp [TeamOpcode.nativeAction,ordinary]
      rename_i result
      cases result <;> rfl
    · rfl
  obtain ⟨he, hs, hm⟩ := native_unique ordinaryTable (at_last a) (c.fetch_finish pub macros t)
    (at_last b) (c.fetch_finish pub macros z) shared
  exact ⟨he,congrArg TeamOpcode.State.reg hs,hm⟩

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMCount
section
/-! # Exact native path multiplicity of the advised residue-entry circuit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
variable (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
variable (s : Bank w) (m : Memory w)
variable (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
variable (hx : queryLoaded m base x) (ha : hasAdvice m base advice c)

include hf hs hx ha in
private theorem eval_cover {es t mt} (r : Runs pub macros evaluate s m es t mt) :
    ∃ y : Fin v → Bool, TraceOK es (List.ofFn y) (6*v+14*k+11) ∧
      t 42 = wordBit w (c.eval (Sum.elim x y)) ∧ t 38 = 1 := by
  let read := es.flatMap TeamRAM.Event.choices
  let stream := read ++ List.replicate v false
  have hlen : v ≤ stream.length := by simp [stream]
  let y (i : Fin v) := stream[i.val]'(i.isLt.trans_le hlen)
  have cut : List.ofFn y = stream.take v := by
    apply List.ext_getElem (by simp [hlen])
    intro i _ _
    simp [y]
  obtain ⟨z,mz,⟨fs,rr,tr⟩,hbit,hone⟩ :=
    evaluate_checked pub macros base advice c x y s m hf hs hx ha
  have ht : es.flatMap TeamRAM.Event.choices ++ List.replicate v false =
      fs.flatMap TeamRAM.Event.choices ++ stream.drop v := by
    rw [tr.2.1,cut,List.take_append_drop]
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns (c := evaluate) (by decide) r rr ht
  exact ⟨y,tr,hbit,hone⟩

include hf hs hx ha in
/-- Every native accepting trace comes from one accepting verifier witness;
its signed weight is positive and its exact tick count is independent of the
witness. The result covers every native tape, including malformed blocks. -/
theorem reader_complete {tape es} (ok : TeamRAM.execute (machine.fetch pub macros)
    ⟨0,s⟩ m tape = some es) :
    ∃ y : Fin v → Bool, c.eval (Sum.elim x y) = true ∧ TraceOK es (List.ofFn y) (ticks k v) := by
  obtain ⟨⟨z,mz,run⟩,_⟩ := (Code.execute_iff_runs (c := reader) (by decide)).mp ok
  change Runs pub macros (.seq evaluate (.ifEq 42 38 .nop .reject)) s m es z mz at run
  cases run with
  | atom h => contradiction
  | @seq _ _ _ _ ds t mt fs _ _ ev guard =>
    obtain ⟨y,tr,hbit,hone⟩ := eval_cover pub macros base advice c x s m hf hs hx ha ev
    have equal : t 42 = t 38 := by
      by_contra hn
      cases guard with
      | atom h => contradiction
      | ifEq branch =>
        rw [ite_eq_right hn] at branch
        cases branch with
        | atom h => contradiction
    have bit : c.eval (Sum.elim x y) = true := by
      cases he : c.eval (Sum.elim x y) with
      | true => rfl
      | false =>
        have bound := hf.1.trans_lt ((Nat.le_add_right advice _).trans_lt hf.2)
        change base + 2 + u + v + k < 2^w at bound
        have hh : 1 < 2^w := by omega
        rw [hbit,hone,he] at equal
        have h₀ : (wordBit w false).val = 0 := wordBit_val hh false
        have h₁ : (1 : Word w).val = 1 := word_val w 1 hh
        exact False.elim (by rw [equal,h₁] at h₀; contradiction)
    have good : Runs pub macros (.ifEq 42 38 .nop .reject) t mt [tick w,tick w] t mt :=
      .ifEq (by rw [ite_eq_left equal]; exact Runs.localStep mt rfl rfl)
    obtain ⟨rfl,rfl,rfl⟩ := good.unique_of_deterministic (by decide) guard
    have endTrace : TraceOK [tick w,tick w] [] 2 := by simp [TraceOK,tick]
    exact ⟨y,bit,by simpa [ticks,Nat.add_assoc] using tr.append endTrace⟩

/-- The actual accepting event lists, including every shared load, store
and private binary guess. -/
def Paths (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  {es : List (TeamRAM.Event w) //
    TeamRAM.execute (machine.fetch pub macros) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es}

/-- The accepted native event traces are in bijection with the accepting
Boolean witnesses, even when different branch choices coincide later. -/
noncomputable def witnessEquiv : {y : Fin v → Bool // c.eval (Sum.elim x y) = true} ≃ Paths pub macros s m := by
  classical
  let path (y : {y : Fin v → Bool // c.eval (Sum.elim x y) = true}) :=
    reader_accepts pub macros base advice c x y.val s m hf hs hx ha y.property
  let f (y : {y : Fin v → Bool // c.eval (Sum.elim x y) = true}) : Paths pub macros s m :=
    ⟨(path y).choose,(path y).choose_spec.1⟩
  have ht (y) : TraceOK (f y).val (List.ofFn y.val) (ticks k v) := (path y).choose_spec.2
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    have hb := (ht a).2.1.symm.trans ((congrArg (fun z : Paths pub macros s m =>
      z.val.flatMap TeamRAM.Event.choices) h).trans (ht b).2.1)
    exact Subtype.ext (List.ofFn_injective hb)
  · intro p
    obtain ⟨y,hy,tr⟩ := reader_complete pub macros base advice c x s m hf hs hx ha p.property
    let a : {y : Fin v → Bool // c.eval (Sum.elim x y) = true} := ⟨y,hy⟩
    refine ⟨a,Subtype.ext ?_⟩
    obtain ⟨⟨z,mz,h₁⟩,_⟩ := (Code.execute_iff_runs (c := reader) (by decide)).mp (f a).property
    obtain ⟨⟨z',mz',h₂⟩,_⟩ := (Code.execute_iff_runs (c := reader) (by decide)).mp p.property
    exact (unique_returns (c := reader) (by decide) h₁ h₂ (tail := []) (tail' := [])
      (by rw [(ht a).2.1,tr.2.1])).1

include hf hs hx ha in
/-- The number of native positive-weight accepting paths is the integer sum
of the bit verifier over its Boolean witnesses. -/
theorem native_count :
    (Nat.card (Paths pub macros s m) : ℤ) =
      ∑ y : Fin v → Bool, if c.eval (Sum.elim x y) then (1 : ℤ) else 0 := by
  classical
  let e := witnessEquiv pub macros base advice c x s m hf hs hx ha
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Finset.sum_boole,
    ← Fintype.card_subtype]

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeSequence
section
/-!
# Factoring native returning paths at a sequence boundary

A full event records the complete choice tape consumed by its instruction, including a
private cell call. Hence two returns from the same machine state with compatible event
histories reach the same halt. This identifies the dependent sum of consecutive returns
with the returns of the sequenced program, including the sign of each private call.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Two halted prefixes of one event history agree, including the registers and memory
at the halt. The individual instructions may call private machines. -/
theorem NativePrefix.eq_of_shared_events {S : Type*} {P : S → TeamRAM.Instr w S}
    {s m es t mt fs z mz} (a : NativePrefix P s m es t mt) (ha : P t = .accept)
    (b : NativePrefix P s m fs z mz) (hb : P z = .accept)
    {tail tail' : List (TeamRAM.Event w)} (shared : es ++ tail = fs ++ tail') :
    es = fs ∧ t = z ∧ mt = mz := by
  induction a generalizing fs z mz tail tail' with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons h _ _ => simp [ha,TeamRAM.Instr.action] at h
  | @cons s m act bits next sign rs t mt actA stepA _ ih =>
    cases b with
    | nil => simp [hb,TeamRAM.Instr.action] at actA
    | @cons _ _ act' bits' next' sign' rs' _ _ actB stepB restB =>
      obtain rfl := Option.some.inj (actA.symm.trans actB)
      have headTail := List.cons.inj shared
      obtain rfl := congrArg TeamRAM.Event.choices headTail.1
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (stepA.symm.trans stepB))
      obtain ⟨rfl,rfl,rfl⟩ := ih ha restB hb headTail.2
      exact ⟨rfl,rfl,rfl⟩

/-- Two normal returns of the same structured fragment cannot give distinct prefixes
of a common event history. -/
theorem Runs.eq_of_shared_events {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt fs z mz} (a : Runs pub macros c s m es t mt)
    (b : Runs pub macros c s m fs z mz) {tail tail' : List (TeamRAM.Event w)}
    (shared : es ++ tail = fs ++ tail') : es = fs ∧ t = z ∧ mt = mz := by
  obtain ⟨he, hs, hm⟩ := (DiagonalResidueRAM.at_last a).eq_of_shared_events
    (c.fetch_finish pub macros t) (DiagonalResidueRAM.at_last b) (c.fetch_finish pub macros z) shared
  exact ⟨he,congrArg TeamOpcode.State.reg hs,hm⟩

namespace Evaluator

/-- Normal returning executions with their chronological events, final register bank
and final shared memory. -/
def Returns (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :=
  {z : List (TeamRAM.Event w) × Bank w × Memory w // Runs pub macros c s m z.1 z.2.1 z.2.2}

variable (a b : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)

def join :
    (Σ x : Returns a pub macros s m, Returns b pub macros x.val.2.1 x.val.2.2) →
    Returns (.seq a b) pub macros s m
  | ⟨x,y⟩ => ⟨⟨x.val.1 ++ y.val.1,y.val.2⟩,x.property.seq y.property⟩

/-- Joining successive runs is a bijection. The second run starts in exactly the
register bank and shared memory returned by the first. -/
noncomputable def seqReturnEquiv :
    (Σ x : Returns a pub macros s m, Returns b pub macros x.val.2.1 x.val.2.2) ≃
    Returns (.seq a b) pub macros s m := by
  apply Equiv.ofBijective (join a b pub macros s m)
  constructor
  · rintro ⟨⟨⟨es,t,mt⟩,ra⟩,⟨⟨fs,z,mz⟩,rb⟩⟩ ⟨⟨⟨es',t',mt'⟩,ra'⟩,⟨⟨fs',z',mz'⟩,rb'⟩⟩ h
    have he := congrArg Subtype.val h
    change (⟨es ++ fs,z,mz⟩ : List (TeamRAM.Event w) × Bank w × Memory w) = ⟨es' ++ fs',z',mz'⟩ at he
    obtain ⟨history,final⟩ := Prod.mk.inj he
    obtain ⟨rfl,rfl,rfl⟩ := ra.eq_of_shared_events ra' history
    obtain rfl := List.append_cancel_left history
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj final
    rfl
  · rintro ⟨⟨es,z,mz⟩,run⟩
    obtain ⟨t,mt,fs,gs,he,ra,rb⟩ := Runs.seq_iff.mp run
    exact ⟨⟨⟨⟨fs,t,mt⟩,ra⟩,⟨⟨gs,z,mz⟩,rb⟩⟩,Subtype.ext (Prod.ext he.symm rfl)⟩

/-- The chronological trace of a composed execution and both pieces of its final
state are the expected ones. -/
theorem seqReturnEquiv_val (x : Returns a pub macros s m)
    (y : Returns b pub macros x.val.2.1 x.val.2.2) :
    (seqReturnEquiv a b pub macros s m ⟨x,y⟩).val = (x.val.1 ++ y.val.1,y.val.2) := rfl

/-- The integer weight of the joined execution multiplies the signed weights of its
stages, including the signs returned by private cell programs. -/
theorem seqReturnEquiv_weight (x : Returns a pub macros s m)
    (y : Returns b pub macros x.val.2.1 x.val.2.2) :
    TeamContraction.pathWeight (seqReturnEquiv a b pub macros s m ⟨x,y⟩).val.1 =
      TeamContraction.pathWeight x.val.1 * TeamContraction.pathWeight y.val.1 := by
  rw [seqReturnEquiv_val]
  simp [TeamContraction.pathWeight]

/-- The sum over a finite family of real sequenced returns is the iterated signed
sum over first-stage runs and the second-stage runs available in each resulting state. -/
theorem seqReturn_signed_sum [Fintype (Returns a pub macros s m)]
    [∀ x : Returns a pub macros s m, Fintype (Returns b pub macros x.val.2.1 x.val.2.2)]
    [Fintype (Returns (.seq a b) pub macros s m)] :
    (∑ p : Returns (.seq a b) pub macros s m, TeamContraction.pathWeight p.val.1) =
    ∑ x : Returns a pub macros s m, ∑ y : Returns b pub macros x.val.2.1 x.val.2.2,
      TeamContraction.pathWeight x.val.1 * TeamContraction.pathWeight y.val.1 := by
  classical
  rw [← (seqReturnEquiv a b pub macros s m).sum_comp, Fintype.sum_sigma]
  simp only [seqReturnEquiv_weight]

end Evaluator
end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAAdvice
section
/-! # Copying one literal advice bit per processor to a consecutive array -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Read the literal geometry and the destination directory from the true
scratch frame. One word at the designated offset is consumed per processor. -/
def literalAdviceSetup : Code := .block [
  readFrame 30 62 63 1, readFrame 31 62 63 2, readFrame 32 62 63 3, readFrame 33 62 63 4,
  readFrame 34 62 63 26, readFrame 35 62 63 27, readFrame 36 62 63 28,
  .constant 39 0, .constant 40 1, .constant 41 2, requireLt 34 32, .ifLt 31 35 .reject .nop,
  .binary .sub 38 30 40, .binary .mul 38 38 33, .binary .mul 37 32 41, .binary .add 38 38 37]

/-- Read the selected literal bit of the current processor, test its Boolean
word encoding and store the word at its consecutive advice-array address. -/
def literalAdviceBit : Code := .block [
  .binary .mul 42 39 38, .binary .add 42 42 34, .load 43 42, requireLt 43 41,
  .binary .add 44 36 39, .store 44 43, .binary .add 39 39 40]

/-- The finite startup fragment that copies strided program advice into
contiguous addressed memory for the entry-circuit reader. -/
def readLiteralAdvice : Code := .seq literalAdviceSetup (.whileLt 39 35 literalAdviceBit)

end RoutingISA

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteLoop
section


/-! # The physical signed processor instruction loop

A successful clocked dispatch runs its typed callback, clears the previous probe
timestamp, and fetches its successor. The accumulated sign lives entirely in
finite control. Private rejects contribute zero and return to the outer loop.
A terminal block exposes its actual live or accepted state for handoff checking.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Loop

open VPVNP RAMTape BurstRAM TeamPrivateFragment TeamSiteChoices

variable {Q Γ : Type} {p r k a m g w : ℕ}

/-- The accepting sign multiplies in finite control, including absorbing zero. -/
def times : Option Bool → Option Bool → Option Bool
  | some b, some c => some (b ^^ c)
  | _, _ => none

/-- The stored sign represents the product of the signed integer path factors. -/
theorem value_times (b c : Option Bool) :
    (TeamPrivateCall.sign (times b c)).value = (TeamPrivateCall.sign b).value*(TeamPrivateCall.sign c).value := by
  rcases b with _ | (_ | _) <;> rcases c with _ | (_ | _) <;> decide

/-- Actual port map for the private burst, using the live clock stamp and the
same record buffer as an ordinary load or store. -/
def burstPort {d : ℕ} : TeamBurstCallbackSetup.Port r → Port r k d
  | .reg i => isa (.reg i)
  | .stamp => .clock .stamp
  | .maxBurst => .clock .maxBurst
  | .step q => .burst q
  | .guard q => .guard q
  | .high => .high

/-- The installed burst fragment preserves the distinct locations of all its operands. -/
theorem burstPort_injective {d : ℕ} : Function.Injective (burstPort (r := r) (k := k) (d := d)) := by
  intro i j h; cases i <;> cases j <;> simp_all [burstPort]

/-- Fixed control of the outer instruction loop. Each callback carries the program
continuation that it will resume, independent of the RAM word size. -/
inductive Label (P : TeamOpcode.Program p r k a) (Q : Type) (m g : ℕ) where
  | clock (sign : Option Bool) (q : TeamLocalClock.Loop.Label P)
  | memory (sign : Option Bool) (pc : Fin p) (op : TeamMemoryCallback.Op r) (q : TeamMemoryCallback.Label k op)
  | burst (sign : Option Bool) (routine : Fin a) (addr len : Fin r) (pc : Fin p) (q : TeamBurstCallback.State addr len)
  | privateCall (sign : Option Bool) (routine : Fin a) (pc : Fin p) (q : TeamPrivateCompiler.Control Q m g)
  | reset (sign : Option Bool) (pc : Fin p) (q : (SliceArithmetic.CallClear.clear
      (Port.clock .stamp : Port r k (m*g))).State)
  | close (sign : Option Bool) (live : Option (Fin p))
  | reject

noncomputable instance (P : TeamOpcode.Program p r k a) [Fintype Q] : Fintype (Label P Q m g) := derive_fintype% _

abbrev clearStamp := SliceArithmetic.CallClear.clear (Port.clock .stamp : Port r k (m*g))

/-- Resume the next instruction after clearing the temporary first-probe timestamp. -/
def resume {P : TeamOpcode.Program p r k a} (sign : Option Bool) (pc : Fin p) : Label P Q m g :=
  .reset sign pc clearStamp.body.entry

def callback {P : TeamOpcode.Program p r k a} (sg : Option Bool) :
    TeamOpcode.Exit p r a → StackOp (Port r k (m*g)) (Label P Q m g)
  | .sign b next => .goto (resume (times sg (some b)) next)
  | .call j addr len next => .goto (.burst sg j addr len next (TeamBurstCallback.start addr len))
  | .native (.next pc) => .goto (resume sg pc)
  | .native (.choose yes no) => .choose (resume sg no) (resume sg yes)
  | .native (.read dst addr pc) => .goto (.memory sg pc (.load dst addr) (TeamMemoryCallback.entry _))
  | .native (.write addr src pc) => .goto (.memory sg pc (.store addr src) (TeamMemoryCallback.entry _))
  | .native .accept => .goto (.close sg none)
  | .native .reject | .native (.returnState _) => .goto .reject

/-- One fixed finite signed validator for arbitrary admitted opcodes and native private
subroutines. Its internal clock and memory instructions operate on the same named stacks. -/
noncomputable def code (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) :
    StackCode (Port r k (m*g)) (Label P Q m g)
  | .clock sg (.exit out) => match out with
    | .accepted => .goto (.close sg none)
    | .handoff pc => .goto (.close sg (some pc))
    | .reject => .goto .reject
    | .callback out => callback sg out
  | .clock sg q => (TeamLocalClock.Loop.rows P q).rename Port.clock (.clock sg)
  | .memory sg pc _ .done => .goto (resume sg pc)
  | .memory sg pc op q => (TeamMemoryCallback.code op q).rename TeamSite.memory (.memory sg pc op)
  | .burst sg j addr len pc q => TeamBurstCallback.rows addr len burstPort (.burst sg j addr len pc)
      (.privateCall sg j pc (.load .start)) q
  | .privateCall sg _ pc (.result out) => .goto (resume (times sg out) pc)
  | .privateCall sg j pc q => ((lib j).rows q).rename id (.privateCall sg j pc)
  | .reset sg pc q => (clearStamp.body.code q).rename id (fun next => next.elim (.clock sg (.enter pc)) (.reset sg pc))
  | .close sg _ => .halt sg.isSome
  | .reject => .halt false

/-- The terminal sign accompanies the real close label, including when the block hands
a live PC to a successor. -/
def negative {P : TeamOpcode.Program p r k a} : Label P Q m g → Bool
  | .close (some true) _ => true
  | _ => false

/-- The outer loop performs the complete guarded opcode preparation before consuming
any branch bit or modifying any record. -/
theorem clock_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (sg : Option Bool)
    (pub : Fin k → Word w) (s : TeamOpcode.State w p r) (block left elapsed max : Word w)
    (safe : elapsed.val+left.val < 2^w) (base : Stacks (Port r k (m*g)))
    (hc : base ∘ Port.clock = TeamLocalClock.bank pub s block left elapsed max) (bits : List Bool) :
    let x := TeamLocalClock.Loop.result P pub s block left elapsed max
    ∃ n ≤ 1050*(w+1)^2, StackRuns (replay (code P lib)) n (.clock sg (.enter s.pc),bits) base
      (.clock sg (.exit x.1),bits) (installStacks Port.clock base x.2) := by
  intro x
  obtain ⟨n,hn,run⟩ := TeamLocalClock.Loop.step P pub s block left elapsed max safe
  have lift := run.lift Port.clock (fun _ _ he => Port.clock.inj he) (Label.clock sg) base
    (target := code P lib) (by intro q h; cases q <;> first | rfl | simp [TeamLocalClock.Loop.rows] at h)
  have he := installStacks_eq (fun _ _ he => Port.clock.inj he) base
    (TeamLocalClock.bank pub s block left elapsed max) (congrFun hc)
  exact ⟨n,hn,by simpa only [he] using replay_segment lift bits⟩

/-- Every successful callback clears its timestamp in exactly one stack pop per
remaining bit plus the final empty pop. The continuation receives all suffix choices. -/
theorem reset_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (pc : Fin p) (s : Stacks (Port r k (m*g))) (bits : List Bool) :
    StackRuns (replay (code P lib)) ((s (.clock .stamp)).length+1) (resume sg pc,bits) s
      (.clock sg (.enter pc),bits) (Function.update s (.clock .stamp) []) :=
  replay_segment (TeamLink.routine_id (SliceArithmetic.CallClear.clear_runs _ s) (code P lib)
    (.reset sg pc) (.clock sg (.enter pc)) (fun _ => rfl)) bits

/-- Each binary RAM branch is realized by one literal binary row with the source's
false/true ordering, even when both branch PCs coincide. -/
theorem choose_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (yes no : Fin p) (b : Bool) (rest : List Bool) (s : Stacks (Port r k (m*g))) :
    StackRuns (replay (code P lib)) 1 (.clock sg (.exit (.callback (.native (.choose yes no)))),b::rest) s
      (resume sg (if b then yes else no),rest) s := by
  cases b <;> exact .cons (.goto rfl) (.nil ..)

end TeamSite.Loop

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamSiteEndpoint
section


/-!
# Starting and finishing a physical processor block

The incident predecessor and successor frames occupy separate bit streams.
Startup, the signed RAM instruction loop and finish share one register bank
and one cumulative clock. A propagated halt bypasses the instruction loop,
whereas a live frame starts the loop with sign +1. Each processor returns
its own sign after checking its successor frame or the final halt.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Endpoint

open VPVNP RAMTape BurstRAM TeamLocalClock TeamPrivateFragment

variable {w p r k a d m g : ℕ} {Q Γ : Type}

/-- Shared physical stacks for a processor's incident frame and signed instruction loop. -/
inductive Port (r k d : ℕ) where
  | site (u : TeamSite.Port r k d)
  | incoming | outgoing | width | tag | pc | tmp | payload
  deriving DecidableEq, Fintype

/-- Startup consumes the incoming frame and fills the live loop's own registers. -/
def startup : Startup.Port r k → Port r k d
  | .clock u => .site (.clock u)
  | .wire => .incoming
  | .width => .width
  | .tmp => .tmp
  | .tag => .tag
  | .pc => .pc

/-- Finish reads the same physical register bank and consumes the candidate successor bits. -/
def finish : Finish.Port r k → Port r k d
  | .clock u => .site (.clock u)
  | .candidate => .outgoing
  | .tmp => .tmp
  | .payload => .payload

theorem startup_injective : Function.Injective (@startup r k d) := by
  intro i j h; cases i <;> cases j <;> simp_all [startup]

theorem finish_injective : Function.Injective (@finish r k d) := by
  intro i j h; cases i <;> cases j <;> simp_all [finish]

/-- Finite controller from public or predecessor startup to the signed block result. -/
inductive Label (P : TeamOpcode.Program p r k a) (Q : Type) (m g : ℕ) where
  | startup (last : Bool) (q : Startup.State p r)
  | loop (last : Bool) (q : TeamSite.Loop.Label P Q m g)
  | finish (sign : Option Bool) (q : Finish.Label p r k)
  | done (sign : Option Bool)
  | invalid

noncomputable instance (P : TeamOpcode.Program p r k a) [Fintype Q] : Fintype (Label P Q m g) :=
  derive_fintype% _

/-- Transition from a checked startup. Local signs begin positive at each processor. -/
def afterStartup {P : TeamOpcode.Program p r k a} (last : Bool) :
    TeamLocalClockPC.Outcome p → Label P Q m g
  | .live pc => .loop last (.clock (some false) (.enter pc))
  | .accepted => .finish (some false) (.enter .accepted last)
  | .reject => .invalid

/-- The program counter lives in finite control; halt serializes canonical zero instruction fields. -/
def closeMode : Option (Fin p) → Finish.Mode p
  | none => .accepted
  | some pc => .live pc

/-- A successful zero-weight private path has a verified frame and a distinct terminal
from a malformed incident frame. The enclosing processor sends every successful
path to its record-buffer and sorting checks. -/
def finishLabel {P : TeamOpcode.Program p r k a} (sign : Option Bool) (ok : Bool) :
    Label P Q m g := if ok then .done sign else .invalid

/-- The processor's finite signed stack machine. The controls before and after the
instruction loop never introduce path choices or multiply the path weight. -/
noncomputable def code (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) :
    StackCode (Port r k (m*g)) (Label P Q m g)
  | .startup last (.done out) => .goto (afterStartup last out)
  | .startup last q => (Startup.code p r k q).rename startup (.startup last)
  | .loop last (.close sg live) => .goto (.finish sg (.enter (closeMode live) last))
  | .loop _ .reject => .goto .invalid
  | .loop last q => (TeamSite.Loop.code P lib q).rename Port.site (.loop last)
  | .finish sg (.done ok) => .goto (finishLabel sg ok)
  | .finish sg q => (Finish.rows q).rename finish (.finish sg)
  | .done sg => .halt sg.isSome
  | .invalid => .halt false

/-- The sign of an accepted endpoint execution. Rejection and absorbed zero halt with value zero. -/
def negative {P : TeamOpcode.Program p r k a} : Label P Q m g → Bool
  | .done (some true) => true
  | _ => false

/-- The signed value visible to a caller, including rejected frames and verified private zero. -/
def weight {P : TeamOpcode.Program p r k a} : Label P Q m g → ℤ
  | .done sign => (TeamPrivateCall.sign sign).value
  | _ => 0

/-- Failed validation has zero signed contribution; successful validation exposes the
unchanged local contribution and permits downstream sorting even when it is zero. -/
theorem weight_finishLabel {P : TeamOpcode.Program p r k a} (sg : Option Bool) (ok : Bool) :
    weight (finishLabel (P := P) (Q := Q) (m := m) (g := g) sg ok) =
      if ok then (TeamPrivateCall.sign sg).value else 0 := by cases ok <;> rfl

/-- Startup uses no choice bits and passes the complete suffix to the signed loop,
the propagated halt, or the rejecting exit. -/
theorem startup_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) {t q s result out} (hr : StackRuns (Startup.code p r k) t q s (.done result) out)
    (base : Stacks (Port r k (m*g))) (ready : base ∘ startup = s) (bits : List Bool) :
    StackRuns (replay (code P lib)) (t+1) (.startup last q,bits) base
      (afterStartup last result,bits) (installStacks startup base out) := by
  have h := hr.lift startup startup_injective (Label.startup last) base (target := code P lib) (by
    intro q h; cases q with
    | done res => cases res <;> contradiction
    | _ => rfl)
  rw [installStacks_eq startup_injective base s (congrFun ready)] at h
  have lastStep : StackRuns (code P lib) 1 (.startup last (.done result)) (installStacks startup base out)
      (afterStartup last result) (installStacks startup base out) := .cons (.goto rfl) (.nil ..)
  exact replay_segment (h.trans lastStep) bits

/-- Install any finite signed-loop replay segment onto the shared physical site ports.
Every branch bit consumed by the installed segment is one consumed by the inner loop. -/
theorem loop_segment (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) {t q bits s q' rest out}
    (hr : StackRuns (replay (TeamSite.Loop.code P lib)) t (q,bits) s (q',rest) out)
    (base : Stacks (Port r k (m*g))) (ready : base ∘ Port.site = s) :
    StackRuns (replay (code P lib)) t (.loop last q,bits) base (.loop last q',rest)
      (installStacks Port.site base out) := by
  have h := TeamLink.replay_lift hr (code P lib) Port.site (fun _ _ he => Port.site.inj he)
    (Label.loop last) base (by intro q h; cases q <;> first | rfl | simp [TeamSite.Loop.code] at h)
  rw [installStacks_eq (fun _ _ he => Port.site.inj he) base s (congrFun ready)] at h
  exact h

/-- Exact prefix of path choices consumed by the inner loop, including arbitrary private branches.
The frame checker receives the same local sign and live program counter as that loop. -/
theorem loop_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) {t q bits s sg live rest out}
    (hr : StackRuns (replay (TeamSite.Loop.code P lib)) t (q,bits) s (.close sg live,rest) out)
    (base : Stacks (Port r k (m*g))) (ready : base ∘ Port.site = s) :
    StackRuns (replay (code P lib)) (t+1) (.loop last q,bits) base
      (.finish sg (.enter (closeMode live) last),rest) (installStacks Port.site base out) := by
  have h := loop_segment P lib last hr base ready
  have go : StackRuns (code P lib) 1 (.loop last (.close sg live)) (installStacks Port.site base out)
      (.finish sg (.enter (closeMode live) last)) (installStacks Port.site base out) := .cons (.goto rfl) (.nil ..)
  exact h.trans (replay_segment go rest)

/-- A rejecting instruction loop stops with weight zero before validating a successor frame. -/
theorem loop_reject (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (last : Bool)
    (s : Stacks (Port r k (m*g))) (bits : List Bool) :
    StackRuns (replay (code P lib)) 1 (.loop last .reject,bits) s (.invalid,bits) s :=
  replay_segment (C := code P lib) (.cons (.goto rfl) (.nil ..)) bits

/-- Finality or physical outgoing-frame comparison returns the accumulated local sign exactly
on success, with no consumption of choice bits. -/
theorem finish_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) {t q s ok out} (hr : StackRuns (Finish.rows (p := p)) t q s (.done ok) out)
    (base : Stacks (Port r k (m*g))) (ready : base ∘ finish = s) (bits : List Bool) :
    StackRuns (replay (code P lib)) (t+1) (.finish sg q,bits) base
      (finishLabel sg ok,bits) (installStacks finish base out) := by
  have h := hr.lift finish finish_injective (Label.finish sg) base (target := code P lib) (by
    intro q h; cases q <;> first | rfl | contradiction)
  rw [installStacks_eq finish_injective base s (congrFun ready)] at h
  have go : StackRuns (code P lib) 1 (.finish sg (.done ok)) (installStacks finish base out)
      (finishLabel sg ok) (installStacks finish base out) := .cons (.goto rfl) (.nil ..)
  exact replay_segment (h.trans go) bits

end TeamSite.Endpoint

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalResidueRAMInputs
section


/-! # Loading the residue reader from actual words and splitting its numbered inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ} {σ τ : Type*}

def renameRef (f : σ → τ) (a : Ref Bool σ k) : Ref Bool τ k := a.subst (Sum.inl ∘ f) id

def renameGate (f : σ → τ) : Gate σ k → Gate τ k
  | .and a b => .and (renameRef f a) (renameRef f b)
  | .not a => .not (renameRef f a)

def renameProgram (f : σ → τ) : {k : ℕ} → Program σ k → Program τ k
  | _, .nil => .nil
  | _, .snoc p g => .snoc (renameProgram f p) (renameGate f g)

private theorem rename_read (f : σ → τ) (x : τ → Bool) (g : Fin k → Bool) (a : Ref Bool σ k) :
    (renameRef f a).read id x g = a.read id (x ∘ f) g := by cases a <;> rfl

private theorem rename_run (f : σ → τ) (x : τ → Bool) (p : Program σ k) :
    (renameProgram f p).run x = p.run (x ∘ f) := by
  induction p with
  | nil => rfl
  | snoc p g ih =>
    cases g <;> simp [renameProgram, renameGate, BooleanTranscript.Program.run, BooleanTranscript.Gate.eval, ih, rename_read]

/-- Relabel arbitrary input pins without changing any shared gate. -/
def relabelCircuit (f : σ → τ) (c : Circuit σ k) : Circuit τ k :=
  ⟨renameProgram f c.program, renameRef f c.output⟩

/-- Evaluating a relabeled DAG pulls the Boolean assignment back along its pin map. -/
theorem relabelCircuit_eval (f : σ → τ) (c : Circuit σ k) (z : τ → Bool) :
    (relabelCircuit f c).eval z = c.eval (z ∘ f) := by
  simp only [relabelCircuit, BooleanTranscript.Circuit.eval, rename_run, rename_read]

/-- Split the numbered Boolean circuit's input tape into query and guess
words. Every operation, shared-gate address and output bit is preserved. -/
def separateInputs (c : Circuit (Fin (u+v)) k) : Circuit (Fin u ⊕ Fin v) k :=
  relabelCircuit finSumFinEquiv.symm c

/-- Tape concatenation in the numbered circuit is exactly the sum-type input
assignment used by the fixed RAM. -/
theorem separateInputs_eval (c : Circuit (Fin (u+v)) k) (x : Fin u → Bool) (y : Fin v → Bool) :
    (separateInputs c).eval (Sum.elim x y) = c.eval (Fin.append x y) := by
  rw [separateInputs, relabelCircuit_eval]
  have h : Sum.elim x y ∘ finSumFinEquiv.symm = Fin.append x y := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp
  rw [h]

/-- Install a word array in a consecutive interval of existing memory. -/
def install (m : Memory w) (start : ℕ) (data : List (Word w)) (j : ℕ) : Word w :=
  if h : start ≤ j ∧ j-start < data.length then data[j-start] else m j

private theorem install_get (m : Memory w) (a : ℕ) (data : List (Word w)) (i : Fin data.length) :
    install m a data (a+i.val) = data[i.val] := by simp [install]

private theorem install_before (m : Memory w) (a : ℕ) (data : List (Word w)) (j : ℕ) (h : j < a) :
    install m a data j = m j := by simp [install, Nat.not_le.mpr h]

/-- Initial valuation words contain false, true and the query bits. -/
def queryData (w : ℕ) (x : Fin u → Bool) : List (Word w) :=
  wordBit w false :: wordBit w true :: List.ofFn (wordBit w ∘ x)

/-- Lay down the query and gate advice, preserving all other memory. -/
def initialMemory (m : Memory w) (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) : Memory w :=
  install (install m base (queryData w x)) advice (adviceData (List.ofFn (rows base c.program)))

/-- The RAM operand bank is initialized from the six explicit scalar words. -/
def initialBank (s : Bank w) (d : Frame) : Bank w :=
  fun j => if j = 32 then word w d.gates else if j = 33 then word w d.guesses
    else if j = 34 then word w d.advice else if j = 35 then word w d.base
    else if j = 36 then word w d.output else if j = 37 then word w d.query else s j

/-- The concrete operand installation satisfies the reader's full frame contract. -/
theorem initialBank_loaded (s : Bank w) (d : Frame) : d.loaded (initialBank s d) := by
  simp [initialBank, Frame.loaded]

/-- Every serialized gate word is present in the advised memory. -/
theorem initialMemory_advice (m : Memory w) (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) : hasAdvice (initialMemory m base advice c x) base advice c :=
  fun i => install_get _ _ _ i

/-- The constant and query words preceding the advice are preserved. -/
theorem initialMemory_query (m : Memory w) (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) (h : base+2+u ≤ advice) : queryLoaded (initialMemory m base advice c x) base x := by
  constructor
  · intro b
    have hb : base+b.toNat < advice := by cases b <;> simp <;> omega
    rw [initialMemory, install_before _ _ _ _ hb]
    have hi : b.toNat < (queryData w x).length := by cases b <;> simp [queryData]
    rw [install_get _ _ _ ⟨b.toNat,hi⟩]
    cases b <;> rfl
  · intro i
    have hj : base+2+i.val < advice := by omega
    rw [initialMemory, install_before _ _ _ _ hj, Nat.add_assoc]
    have hi : 2+i.val < (queryData w x).length := by simp [queryData]; omega
    rw [install_get _ _ _ ⟨2+i.val,hi⟩]
    simp [queryData, Nat.add_comm 2]

/-- A real compiled, numbered verifier in concrete RAM memory has exactly the
integer Boolean witness count. Every scratch register and unrelated initial
memory word may be arbitrary. -/
theorem numbered_count (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (base advice : ℕ) (c : Circuit (Fin (u+v)) k) (x : Fin u → Bool) (s : Bank w) (m : Memory w)
    (hfit : gateBase base u v + k ≤ advice ∧ advice + 3*k < 2^w) :
    (Nat.card (Paths pub macros (initialBank s (frame base advice (separateInputs c)))
      (initialMemory m base advice (separateInputs c) x)) : ℤ) =
      ∑ y : Fin v → Bool, if c.eval (Fin.append x y) then (1 : ℤ) else 0 := by
  rw [native_count pub macros base advice (separateInputs c) x _ _ hfit (initialBank_loaded ..)
    (initialMemory_query m base advice (separateInputs c) x (by unfold gateBase at hfit; omega))
    (initialMemory_advice m base advice (separateInputs c) x)]
  simp [separateInputs_eval]

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Fused.B0255x2
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMTyped
section
/-!
# Separate public query and private guess tapes for a named residue verifier

The gate record compiler absorbs the input numbering into the advice. Public
query pins and private guess pins occupy their own contiguous banks even
when the joint circuit's original numbering interleaves them.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BooleanTranscript VPVNP.BurstRAM RoutingISA
open scoped Classical

variable {Q G : Type*} [Fintype Q] [Fintype G] {w k : ℕ}

/-- The original joint numbering, followed by independent ordinal numbering of each input bank. -/
noncomputable def splitNumbering (Q G : Type*) [Fintype Q] [Fintype G] :
    Fin (Fintype.card (Q ⊕ G)) ≃ Fin (Fintype.card Q) ⊕ Fin (Fintype.card G) :=
  (Fintype.equivFin (Q ⊕ G)).symm.trans ((Fintype.equivFin Q).sumCongr (Fintype.equivFin G))

/-- Gate records specialized to the query and guess memory banks of the native machine. -/
noncomputable def typedCircuit (Q G : Type*) [Fintype Q] [Fintype G]
    (c : Circuit (Fin (Fintype.card (Q ⊕ G))) k) :
    Circuit (Fin (Fintype.card Q) ⊕ Fin (Fintype.card G)) k :=
  relabelCircuit (splitNumbering Q G) c

/-- Independent pin numberings compute the original verifier on the original named pins. -/
theorem typedCircuit_eval (c : Circuit (Fin (Fintype.card (Q ⊕ G))) k)
    (x : Q → Bool) (y : G → Bool) :
    (typedCircuit Q G c).eval (Sum.elim (x ∘ (Fintype.equivFin Q).symm) (y ∘ (Fintype.equivFin G).symm)) =
      c.eval ((Sum.elim x y) ∘ (Fintype.equivFin (Q ⊕ G)).symm) := by
  rw [typedCircuit, relabelCircuit_eval]
  congr 1
  funext i
  obtain ⟨j,rfl⟩ := (Fintype.equivFin (Q ⊕ G)).surjective i
  cases j <;> simp [splitNumbering, Function.comp_def]

/-- Native event paths with the loaded query and three-word gate advice. -/
noncomputable def typedPaths (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (base advice : ℕ) (c : Circuit (Fin (Fintype.card (Q ⊕ G))) k) (x : Q → Bool)
    (s : Bank w) (m : Memory w) :=
  let C := typedCircuit Q G c
  Paths pub macros (initialBank s (frame base advice C))
    (initialMemory m base advice C (x ∘ (Fintype.equivFin Q).symm))

/-- Native paths count the accepting assignments to the original private
input bits; no permutation of their names changes the multiplicity. -/
theorem typed_count (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (base advice : ℕ) (c : Circuit (Fin (Fintype.card (Q ⊕ G))) k) (x : Q → Bool)
    (s : Bank w) (m : Memory w)
    (hfit : gateBase base (Fintype.card Q) (Fintype.card G) + k ≤ advice ∧ advice + 3*k < 2^w) :
    (Nat.card (typedPaths pub macros base advice c x s m) : ℤ) =
      ∑ y : G → Bool, if c.eval (Sum.elim x y ∘ (Fintype.equivFin (Q ⊕ G)).symm) then (1 : ℤ) else 0 := by
  classical
  let C := typedCircuit Q G c
  let x' := x ∘ (Fintype.equivFin Q).symm
  rw [typedPaths, native_count pub macros base advice C x' _ _ hfit (initialBank_loaded ..)
    (initialMemory_query m base advice C x' (by unfold gateBase at hfit; omega))
    (initialMemory_advice m base advice C x')]
  let e := (Fintype.equivFin G).arrowCongr (Equiv.refl Bool)
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  simp only [C, x', show e y = y ∘ (Fintype.equivFin G).symm from rfl, typedCircuit_eval]

/-- Once gate, input and word widths are polynomial in the parameter, the
complete reader cost (including serialization of all advice words as bits)
is polynomial with a fixed quadratic bound in their common majorant. -/
theorem polynomial_budget {k v w B : ℕ} (hg : k ≤ B) (hv : v ≤ B) (hw : w ≤ B) :
    ticks k v + adviceWords k * w ≤ 40*(B+1)^2 := by
  unfold ticks adviceWords
  have h₀ := Nat.mul_le_mul (show 3*k+6 ≤ 3*B+6 by omega) hw
  nlinarith

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeCallState
section
/-! # External state after successful private cell calls

A private burst consumes choices and may reject or contribute a negative sign. On any
successful path it has the same effect on the external bank and memory as a no-op. This
lets the native subtotal and residue continuation see one fixed post-dispatch state for
all accepting choices made privately by the cells.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Erase the external event of a private call for the purpose of comparing post-states. -/
def Code.eraseCalls : Code → Code
  | .call .. => .nop
  | .seq a b => .seq a.eraseCalls b.eraseCalls
  | .ifEq x y a b => .ifEq x y a.eraseCalls b.eraseCalls
  | .ifLt x y a b => .ifLt x y a.eraseCalls b.eraseCalls
  | .choose a b => .choose a.eraseCalls b.eraseCalls
  | .whileLt x y a => .whileLt x y a.eraseCalls
  | c => c

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Erasing successful calls preserves the exact final registers and external words.
The erased program is only used to compare states of already returning native paths. -/
theorem Runs.eraseCalls {c : Code} {s m es t mt} (r : Runs pub mac c s m es t mt) :
    ∃ fs, Runs pub mac c.eraseCalls s m fs t mt := by
  induction r with
  | @atom c s m a t z bits hc ha hs =>
    have original := Runs.atom hc ha hs
    cases c <;> try exact ⟨_,original⟩
    case call =>
      obtain ⟨_,rfl,hm,_⟩ := CellDispatch.private_iff.mp original
      rw [hm]
      exact ⟨_,Runs.localStep m rfl rfl⟩
    all_goals simp [Code.isAtom] at hc
  | seq _ _ ih ih' =>
    obtain ⟨fs,a⟩ := ih
    obtain ⟨gs,b⟩ := ih'
    exact ⟨_,a.seq b⟩
  | ifEq _ ih =>
    obtain ⟨fs,h⟩ := ih
    exact ⟨_,.ifEq (by simpa only [apply_ite Code.eraseCalls] using h)⟩
  | ifLt _ ih =>
    obtain ⟨fs,h⟩ := ih
    exact ⟨_,.ifLt (by simpa only [apply_ite Code.eraseCalls] using h)⟩
  | choose bit _ ih =>
    obtain ⟨fs,h⟩ := ih
    exact ⟨_,.choose bit (by simpa only [apply_ite Code.eraseCalls] using h)⟩
  | whileDone h => exact ⟨_,.whileDone h⟩
  | whileStep g _ _ ih ih' =>
    obtain ⟨fs,a⟩ := ih
    obtain ⟨gs,b⟩ := ih'
    exact ⟨_,.whileStep g a b⟩

/-- All private directory outcomes on fixed input yield the same complete continuation
state, even when they have different tapes, runtimes and signs. -/
theorem CellDispatch.same_post {s m es t mt fs z mz} (r : Runs pub mac callOwnedCells s m es t mt)
    (r' : Runs pub mac callOwnedCells s m fs z mz) : t = z ∧ mt = mz := by
  obtain ⟨_,a⟩ := r.eraseCalls
  obtain ⟨_,b⟩ := r'.eraseCalls
  exact (a.unique_of_deterministic (by decide) b).2

end RoutingISA

end BorderVNP
end Computability
end OAI
end
end
