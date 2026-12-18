module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Compact.P007
public import Mathlib.Data.List.FinRange
public import OAI.Grouped.G003
public import Mathlib.Logic.Equiv.Fin.Basic
public import OAI.Fused.B0104
public import OAI.Compact.P017
public import OAI.Compact.P005
public import Mathlib.Topology.MetricSpace.Completion
public import OAI.Compact.P012
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.Order.Monotone
public import OAI.Compact.P013
public import Lemmata.FockCircuits.Core
public import OAI.Grouped.G002
public import Mathlib.Data.Fintype.EquivFin
public import OAI.Compact.P009
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Algebra.SeparationQuotient.Basic
public import Mathlib.Data.ZMod.Defs
public import OAI.Compact.P011
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Tactic
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.NoetherNormalization
public import OAI.Compact.P004
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Ideal
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

-- CLEAN MODULE OAI.Compact.P022
section


-- ORIGINAL MODULE OAI.Computability.VPVNP.PrimedInputRAMChoices
section


/-!
# Choosing the internal primed bits of Section 11

The first pass visits the `2Rn` endpoint positions in flattened address order. At
the designated endpoint of each shared bit it branches once and writes that choice
to scratch. All initial memory outside those writes is preserved. No consistency
test on a primed sorting or successor message is part of this pass.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM

variable {N w : ℕ}

/-- Designated positions in the order the first pass visits them. -/
def owners (own : Fin N → Bool) : List (Fin N) := (List.finRange N).filter own

@[simp] theorem mem_owners (own : Fin N → Bool) (i : Fin N) : i ∈ owners own ↔ own i = true := by
  simp [owners]

theorem owners_nodup (own : Fin N → Bool) : (owners own).Nodup := (List.nodup_finRange N).filter _

theorem owners_length_le (own : Fin N → Bool) : (owners own).length ≤ N := by
  simpa [owners] using List.length_filter_le own (List.finRange N)

/-- A simultaneous choice of the shared bits indexed by their unique owners. -/
abbrev Assignment (own : Fin N → Bool) := {i : Fin N // own i = true} → Bool

/-- Only the restriction to the designated positions is used. -/
def bitAt {own : Fin N → Bool} (f : Assignment own) (i : Fin N) : Bool :=
  if h : own i then f ⟨i, h⟩ else false

/-- Branch choices in ascending endpoint order. -/
def branches {own : Fin N → Bool} (f : Assignment own) : List Bool := (owners own).map (bitAt f)

/-- An exact-length branch stream is equivalent to the independent bit choices. -/
def branchEquiv (own : Fin N → Bool) :
    {bs : List Bool // bs.length = (owners own).length} ≃ Assignment own where
  toFun bs i := bs.val[(owners own).idxOf i.val]'((List.idxOf_lt_length_of_mem ((mem_owners own _).mpr i.property)).trans_eq bs.property.symm)
  invFun f := ⟨branches f, by simp [branches]⟩
  left_inv bs := by
    apply Subtype.ext
    apply List.ext_getElem (by simpa [branches] using bs.property.symm)
    intro i hi hj
    have hx : i < (owners own).length := bs.property ▸ hj
    have hown := (mem_owners own _).mp (List.getElem_mem (l := owners own) hx)
    simp [branches, bitAt, hown, (owners_nodup own).idxOf_getElem _ hx]
  right_inv f := by
    funext i
    simp [branches, bitAt, i.property]

/-- Control for the single call associated to a position. -/
inductive CellControl
  | visit
  | emit (bit : Bool)
  | done

/-- The classifier, scratch address and successor state are computed from the public
position. This call takes one instruction at an unselected cell and three at an owner. -/
def cellCall (own : Bool) (addr next : Word w) (bitWord : Bool → Word w) : BurstRAM.Program w CellControl where
  start _ := .visit
  step
    | .visit => if own then .branch CellControl.emit else .finish (some next)
    | .emit b => .write addr (bitWord b) .done
    | .done => .finish (some next)

@[simp] theorem execute_cell_owner (addr next : Word w) (bitWord : Bool → Word w)
    (m : Memory w) (b : Bool) :
    execute (cellCall true addr next bitWord) 3 .visit m [b] =
      some ⟨[.choice b, .write addr (bitWord b)], some next⟩ := rfl

@[simp] theorem execute_cell_skip (addr next : Word w) (bitWord : Bool → Word w) (m : Memory w) :
    execute (cellCall false addr next bitWord) 3 .visit m [] = some ⟨[], some next⟩ := rfl

/-- Scan the full endpoint list, retaining an exact branch stream. The address is
injective across all endpoints. The per-cell reports above implement its memory update. -/
def scan (own : Fin N → Bool) (addr : Fin N ↪ Word w) (bitWord : Bool → Word w) :
    List (Fin N) → List Bool → Memory w → Option (Memory w)
  | [], bits, m => if bits.isEmpty then some m else none
  | i :: cells, bits, m =>
    if own i then
      match bits with
      | [] => none
      | b :: bs => scan own addr bitWord cells bs (writeMemory m (addr i) (bitWord b))
    else scan own addr bitWord cells bits m

/-- Scan the entire input rectangle in order, consuming and storing one branch bit at each
designated owner and requiring the stream to be exhausted. -/
def firstPass (own : Fin N → Bool) (addr : Fin N ↪ Word w) (bitWord : Bool → Word w)
    (bits : List Bool) (m : Memory w) : Option (Memory w) :=
  scan own addr bitWord (List.finRange N) bits m

private theorem scan_accepts (own : Fin N → Bool) (addr : Fin N ↪ Word w) (bitWord : Bool → Word w)
    (cells : List (Fin N)) (bits : List Bool) (m : Memory w) :
    (scan own addr bitWord cells bits m).isSome ↔ bits.length = (cells.filter own).length := by
  induction cells generalizing bits m with
  | nil => cases bits <;> simp [scan]
  | cons i cells ih => cases h : own i <;> cases bits <;> simp [scan, h, ih]

/-- Both a short stream and a stream with extra branch choices reject. -/
theorem firstPass_accepts (own : Fin N → Bool) (addr : Fin N ↪ Word w) (bitWord : Bool → Word w)
    (bits : List Bool) (m : Memory w) :
    (firstPass own addr bitWord bits m).isSome ↔ bits.length = (owners own).length :=
  scan_accepts ..

/-- Accepted streams are in bijection with all assignments, for arbitrary initial memory. -/
def admissibleEquiv (own : Fin N → Bool) (addr : Fin N ↪ Word w) (bitWord : Bool → Word w)
    (m : Memory w) : {bs : List Bool // (firstPass own addr bitWord bs m).isSome} ≃ Assignment own :=
  (Equiv.subtypeEquivRight (fun bs ↦ firstPass_accepts own addr bitWord bs m)).trans (branchEquiv own)

/-- Each selected position receives its prescribed word, independent of old scratch contents. -/
def store (addr : Fin N ↪ Word w) (values : Fin N → Word w) :
    List (Fin N) → Memory w → Memory w
  | [], m => m
  | i :: cells, m => store addr values cells (writeMemory m (addr i) (values i))

private theorem scan_assignment (own : Fin N → Bool) (addr : Fin N ↪ Word w) (bitWord : Bool → Word w)
    (f : Fin N → Bool) (cells : List (Fin N)) (m : Memory w) :
    scan own addr bitWord cells ((cells.filter own).map f) m =
      some (store addr (bitWord ∘ f) (cells.filter own) m) := by
  induction cells generalizing m with
  | nil => rfl
  | cons i cells ih => cases h : own i <;> simp [scan, store, h, ih]

theorem firstPass_branches (own : Fin N → Bool) (addr : Fin N ↪ Word w) (bitWord : Bool → Word w)
    (f : Assignment own) (m : Memory w) :
    firstPass own addr bitWord (branches f) m = some (store addr (bitWord ∘ bitAt f) (owners own) m) :=
  scan_assignment ..

/-- Addresses outside the writes keep their original words, including all headers in
an address range disjoint from the scratch array. -/
theorem store_outside (addr : Fin N ↪ Word w) (values : Fin N → Word w) (cells : List (Fin N))
    (m : Memory w) (a : ℕ) (ha : ∀ i ∈ cells, a ≠ (addr i).val) :
    store addr values cells m a = m a := by
  induction cells generalizing m with
  | nil => rfl
  | cons i cells ih =>
    rw [store, ih _ (fun j hj ↦ ha j (List.mem_cons_of_mem _ hj))]
    simp [writeMemory, ha i (List.mem_cons_self ..)]

theorem store_at (addr : Fin N ↪ Word w) (values : Fin N → Word w) (cells : List (Fin N))
    (m : Memory w) {i : Fin N} (hi : i ∈ cells) : store addr values cells m (addr i).val = values i := by
  induction cells generalizing m with
  | nil => simp at hi
  | cons j cells ih =>
    by_cases hit : i ∈ cells
    · exact ih _ hit
    · have he : i = j := (List.mem_cons.mp hi).resolve_right hit
      subst j
      rw [store, store_outside]
      · simp [writeMemory]
      · intro j hj h
        exact hit (addr.injective (Fin.ext h) ▸ hj)

/-- A contiguous rectangular scratch region following the headers. -/
def scratchAddress (base : ℕ) (fit : base + N ≤ 2 ^ w) : Fin N ↪ Word w where
  toFun i := ⟨base + i.val, (Nat.add_lt_add_left i.isLt base).trans_le fit⟩
  inj' _ _ h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem store_header (base : ℕ) (fit : base + N ≤ 2 ^ w) (values : Fin N → Word w)
    (cells : List (Fin N)) (m : Memory w) {a : ℕ} (ha : a < base) :
    store (scratchAddress base fit) values cells m a = m a := by
  apply store_outside
  intro i _
  change a ≠ base + i.val
  omega

/-- A per-cell report, retaining the actual choice even when the overwritten word already
has the chosen value. `next` allows the caller to supply the encoded successor cursor. -/
def cellReport (own : Bool) (addr next : Word w) (bitWord : Bool → Word w) (b : Bool) : Report w :=
  ⟨if own then [.choice b, .write addr (bitWord b)] else [], some next⟩

theorem execute_cellReport (own : Bool) (addr next : Word w) (bitWord : Bool → Word w)
    (m : Memory w) (b : Bool) :
    execute (cellCall own addr next bitWord) 3 .visit m (if own then [b] else []) =
      some (cellReport own addr next bitWord b) := by cases own <;> rfl

/-- Genuine per-cell reports for the first pass in its cursor order. -/
def reports (own : Fin N → Bool) (addr : Fin N ↪ Word w) (next : Fin N → Word w)
    (bitWord : Bool → Word w) (f : Fin N → Bool) (cells : List (Fin N)) : List (Report w) :=
  cells.map (fun i ↦ cellReport (own i) (addr i) (next i) bitWord (f i))

/-- Replaying the actual event reports gives exactly the scratch updates. -/
theorem after_reports (own : Fin N → Bool) (addr : Fin N ↪ Word w) (next : Fin N → Word w)
    (bitWord : Bool → Word w) (f : Fin N → Bool) (cells : List (Fin N)) (m : Memory w) :
    after m ((reports own addr next bitWord f cells).map Report.events).flatten =
      store addr (bitWord ∘ f) (cells.filter own) m := by
  induction cells generalizing m with
  | nil => rfl
  | cons i cells ih =>
    cases h : own i <;>
      simpa [reports, cellReport, h, store, after, update] using ih (m := _)

/-- The paper charges one unit to start every call and one for every scratch write. -/
theorem reports_cost (own : Fin N → Bool) (addr : Fin N ↪ Word w) (next : Fin N → Word w)
    (bitWord : Bool → Word w) (f : Fin N → Bool) (cells : List (Fin N)) :
    RAMBuckets.cost Report.probes (reports own addr next bitWord f cells) =
      cells.length + (cells.filter own).length := by
  induction cells with
  | nil => rfl
  | cons i cells ih =>
    cases h : own i <;>
      simp [reports, cellReport, h, RAMBuckets.cost, Report.probes, countProbes] at ih ⊢ <;> omega

/-- At most one write probe and one call per cell. Unselected cells only use their call. -/
theorem firstPass_budget (own : Fin N → Bool) :
    (List.finRange N).length = N ∧ (owners own).length ≤ N ∧
      (List.finRange N).length + (owners own).length ≤ 2*N := by
  have := owners_length_le own
  simp only [List.length_finRange]
  exact ⟨trivial, this, by omega⟩

end PrimedInputRAM

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.PrimedInputRAMCopy
section


/-!
# Assembling the inputs to the primed parses

The second pass of Section 11 copies the prescribed literal or a word from its designated
source to each rectangular output position. The first-pass scratch and header addresses
are separate from the output region. The machine copies the bits even when the assembled
primed message would fail a validator at a primed site.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM

variable {N w : ℕ}

/-- The value of a copied input cell is either an immediate word or a word read from external
memory. -/
inductive CopySource (w : ℕ)
  | literal (value : Word w)
  | fetch (address : Word w)

/-- Read the indicated word, or take the literal without an external probe. -/
def CopySource.get (m : Memory w) : CopySource w → Word w
  | .literal v => v
  | .fetch a => m a.val

/-- The source addresses carrying choices and headers are disjoint from the output array. -/
def CopySeparated (dest : Fin N ↪ Word w) (source : Fin N → CopySource w) : Prop :=
  ∀ i j a, source i = .fetch a → a ≠ dest j

private theorem get_writeMemory (dest : Fin N ↪ Word w) (source : Fin N → CopySource w)
    (hsep : CopySeparated dest source) (m : Memory w) (i j : Fin N) (v : Word w) :
    CopySource.get (writeMemory m (dest j) v) (source i) = CopySource.get m (source i) := by
  cases h : source i with
  | literal => rfl
  | fetch a =>
    have ha : a.val ≠ (dest j).val := fun h' ↦ hsep i j a h (Fin.ext h')
    simp [CopySource.get, writeMemory, ha]

/-- The copy loop reads each input from the current memory. -/
def scanCopies (dest : Fin N ↪ Word w) (source : Fin N → CopySource w) :
    List (Fin N) → Memory w → Memory w
  | [], m => m
  | i :: cells, m => scanCopies dest source cells (writeMemory m (dest i) (CopySource.get m (source i)))

/-- Assemble all endpoint positions in ascending rectangular address order. -/
def secondPass (dest : Fin N ↪ Word w) (source : Fin N → CopySource w) (m : Memory w) : Memory w :=
  scanCopies dest source (List.finRange N) m

/-- Because the output does not overwrite a source, every read sees the word left by
initialization or by the first pass. -/
theorem scanCopies_store (dest : Fin N ↪ Word w) (source : Fin N → CopySource w)
    (hsep : CopySeparated dest source) (cells : List (Fin N)) (m : Memory w) :
    scanCopies dest source cells m = store dest (fun i ↦ CopySource.get m (source i)) cells m := by
  induction cells generalizing m with
  | nil => rfl
  | cons i cells ih =>
    rw [scanCopies, store, ih]
    congr 1
    funext j
    exact get_writeMemory dest source hsep m j i _

theorem secondPass_at (dest : Fin N ↪ Word w) (source : Fin N → CopySource w) (m : Memory w)
    (hsep : CopySeparated dest source) (i : Fin N) :
    secondPass dest source m (dest i).val = CopySource.get m (source i) := by
  rw [secondPass, scanCopies_store dest source hsep]
  exact store_at _ _ _ _ (by simp)

/-- Every address outside the assembled array keeps its initial value, even in a layout
where some source addresses overlap with output addresses. -/
theorem secondPass_outside (dest : Fin N ↪ Word w) (source : Fin N → CopySource w) (m : Memory w)
    (a : ℕ) (ha : ∀ i, a ≠ (dest i).val) : secondPass dest source m a = m a := by
  have h (cells : List (Fin N)) (mem : Memory w) : scanCopies dest source cells mem a = mem a := by
    induction cells generalizing mem with
    | nil => rfl
    | cons i cells ih => rw [scanCopies, ih]; simp [writeMemory, ha]
  exact h _ _

/-- Private control for one item: fetch a source if necessary, write the word, then
return the next public cursor. -/
inductive CopyControl (w : ℕ)
  | visit
  | write (value : Word w)
  | done

/-- One deterministic burst that obtains a source word, writes it to the destination and
returns the next cursor. -/
def copyCall (src : CopySource w) (dest next : Word w) : BurstRAM.Program w (CopyControl w) where
  start _ := .visit
  step
    | .visit => match src with
      | .literal v => .write dest v .done
      | .fetch a => .read a CopyControl.write
    | .write v => .write dest v .done
    | .done => .finish (some next)

/-- Exact copy trace and successor cursor, including a source read when the word comes from
memory. -/
def copyReport (src : CopySource w) (dest next : Word w) (m : Memory w) : Report w :=
  ⟨match src with
    | .literal v => [.write dest v]
    | .fetch a => [.read a (m a.val), .write dest (m a.val)], some next⟩

/-- Each deterministic call finishes in at most three elementary RAM instructions. -/
theorem execute_copyCall (src : CopySource w) (dest next : Word w) (m : Memory w) :
    execute (copyCall src dest next) 3 .visit m [] = some (copyReport src dest next m) := by
  cases src <;> rfl

theorem after_copyReport (src : CopySource w) (dest next : Word w) (m : Memory w) :
    after m (copyReport src dest next m).events = writeMemory m dest (CopySource.get m src) := by
  cases src <;> rfl

/-- Reports generated by the actual memory reads and writes of the loop. -/
def copyReports (dest : Fin N ↪ Word w) (source : Fin N → CopySource w) (next : Fin N → Word w) :
    List (Fin N) → Memory w → List (Report w)
  | [], _ => []
  | i :: cells, m => copyReport (source i) (dest i) (next i) m ::
    copyReports dest source next cells (writeMemory m (dest i) (CopySource.get m (source i)))

/-- Replaying the reports exactly implements the second-pass memory update. -/
theorem after_copyReports (dest : Fin N ↪ Word w) (source : Fin N → CopySource w)
    (next : Fin N → Word w) (cells : List (Fin N)) (m : Memory w) :
    after m ((copyReports dest source next cells m).map Report.events).flatten =
      scanCopies dest source cells m := by
  induction cells generalizing m with
  | nil => rfl
  | cons i cells ih =>
    simp only [copyReports, List.map_cons, List.flatten_cons, scanCopies]
    rw [show ∀ es tail, after m (es ++ tail) = after (after m es) tail by simp [after]]
    rw [after_copyReport, ih]

/-- All recorded reads use their actual values in external memory. -/
theorem correct_copyReports (dest : Fin N ↪ Word w) (source : Fin N → CopySource w)
    (next : Fin N → Word w) (cells : List (Fin N)) (m : Memory w) :
    Correct m ((copyReports dest source next cells m).map Report.events).flatten := by
  induction cells generalizing m with
  | nil => trivial
  | cons i cells ih =>
    cases h : source i <;>
      simp [copyReports, h, copyReport, CopySource.get, Correct, update, ih]

/-- One call and at most two probes per position, regardless of the copied values. -/
theorem copyReports_cost_le (dest : Fin N ↪ Word w) (source : Fin N → CopySource w)
    (next : Fin N → Word w) (cells : List (Fin N)) (m : Memory w) :
    RAMBuckets.cost Report.probes (copyReports dest source next cells m) ≤ 3 * cells.length := by
  induction cells generalizing m with
  | nil => rfl
  | cons i cells ih =>
    have h := ih (writeMemory m (dest i) (CopySource.get m (source i)))
    have hp : (copyReport (source i) (dest i) (next i) m).probes ≤ 2 := by
      cases source i <;> simp [copyReport, Report.probes, countProbes]
    simp only [copyReports, RAMBuckets.cost, List.length_cons]
    omega

end PrimedInputRAM

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.PrimedInputRAMFlow
section


/-!
# Structured finite jump tables for the auxiliary burst RAM

A straight-line instruction, a branch, a sequence and a loop all have
finite sets of instruction labels. A loop introduces one test and a back
edge to that test. Neither the width of a word nor the number of iterations
affects the table size. Compilation maps local labels to ordinary bounded
program counters of the fixed burst RAM template.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {r k : ℕ}

/-- Fixed program text. A test reads two register words. `branch` makes one
binary choice even when its two continuations have identical effects. -/
inductive Flow (r k : ℕ) where
  | line (op : Op r k)
  | seq (a b : Flow r k)
  | ifEq (lhs rhs : Fin r) (yes no : Flow r k)
  | ifLt (lhs rhs : Fin r) (yes no : Flow r k)
  | branch (yes no : Flow r k)
  | whileLt (lhs rhs : Fin r) (body : Flow r k)

namespace Flow

/-- Instruction addresses are local labels. `none` designates the common
exit and can later be linked to the next block or a return instruction. -/
inductive Jump (pc : Type) (r k : ℕ) where
  | line (op : Op r k) (next : pc)
  | ifEq (lhs rhs : Fin r) (yes no : pc)
  | ifLt (lhs rhs : Fin r) (yes no : pc)
  | branch (yes no : pc)

/-- Relabel the successor targets of a jump while preserving its instruction, operands and
choice branches. -/
def Jump.map {A B : Type} (f : A → B) : Jump A r k → Jump B r k
  | .line op next => .line op (f next)
  | .ifEq l q yes no => .ifEq l q (f yes) (f no)
  | .ifLt l q yes no => .ifLt l q (f yes) (f no)
  | .branch yes no => .branch (f yes) (f no)

theorem Jump.map_map {A B C : Type} (f : A → B) (g : B → C) (i : Jump A r k) :
    (i.map f).map g = i.map (g ∘ f) := by cases i <;> rfl

/-- Compile a jump with bounded program counters to a burst instruction, sending failed guards
to the supplied rejection address. -/
def Jump.emit {p : ℕ} (bad : Fin p) : Jump (Fin p) r k → Instr 2 p r k
  | .line op next => op.emit next bad
  | .ifEq l q yes no => .jumpEq l q yes no
  | .ifLt l q yes no => .jumpLt l q yes no
  | .branch yes no => .choose yes no

/-- Local program-counter type. In a compound block the sum tags identify
the instruction's enclosing branch, body or test. -/
def Label : Flow r k → Type
  | .line _ => Unit
  | .seq a b => a.Label ⊕ b.Label
  | .ifEq _ _ a b | .ifLt _ _ a b | .branch a b => Unit ⊕ (a.Label ⊕ b.Label)
  | .whileLt _ _ a => Unit ⊕ a.Label

/-- Number of labeled instructions in the structured program, counting the tests of branches
and loops. -/
def length : Flow r k → ℕ
  | .line _ => 1
  | .seq a b => a.length + b.length
  | .ifEq _ _ a b | .ifLt _ _ a b | .branch a b => 1 + (a.length + b.length)
  | .whileLt _ _ a => 1 + a.length

def unitFin : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := rfl
  right_inv i := Subsingleton.elim _ i

/-- Numerical labels for the fixed instruction table. -/
def labels : (a : Flow r k) → a.Label ≃ Fin a.length
  | .line _ => unitFin
  | .seq a b => ((labels a).sumCongr (labels b)).trans finSumFinEquiv
  | .ifEq _ _ a b | .ifLt _ _ a b | .branch a b =>
    (unitFin.sumCongr (((labels a).sumCongr (labels b)).trans finSumFinEquiv)).trans finSumFinEquiv
  | .whileLt _ _ a => (unitFin.sumCongr (labels a)).trans finSumFinEquiv

/-- First label executed when entering the structured control-flow program. -/
def entry : (a : Flow r k) → a.Label
  | .line _ => ()
  | .seq a _ => .inl a.entry
  | .ifEq .. | .ifLt .. | .branch .. | .whileLt .. => .inl ()

def link {A B : Type} (f : A → B) (exit : Option B) : Option A → Option B
  | none => exit
  | some a => some (f a)

def branchCode {A B : Type} (test : Jump (Option (Unit ⊕ (A ⊕ B))) r k)
    (yes : A → Jump (Option A) r k) (no : B → Jump (Option B) r k) :
    Unit ⊕ (A ⊕ B) → Jump (Option (Unit ⊕ (A ⊕ B))) r k
  | .inl _ => test
  | .inr (.inl i) => (yes i).map (Option.map (Sum.inr ∘ Sum.inl))
  | .inr (.inr j) => (no j).map (Option.map (Sum.inr ∘ Sum.inr))

/-- The complete control graph. Body exits of a loop are wired back to its
test; exits of the first member of a sequence enter its second member. -/
def code : (a : Flow r k) → a.Label → Jump (Option a.Label) r k
  | .line op, _ => .line op none
  | .seq a b, .inl i => (code a i).map (link Sum.inl (some (.inr b.entry)))
  | .seq _ b, .inr j => (code b j).map (Option.map Sum.inr)
  | .ifEq l q a b, i =>
    branchCode (.ifEq l q (some (.inr (.inl a.entry))) (some (.inr (.inr b.entry))))
      (code a) (code b) i
  | .ifLt l q a b, i =>
    branchCode (.ifLt l q (some (.inr (.inl a.entry))) (some (.inr (.inr b.entry))))
      (code a) (code b) i
  | .branch a b, i =>
    branchCode (.branch (some (.inr (.inl a.entry))) (some (.inr (.inr b.entry))))
      (code a) (code b) i
  | .whileLt l q body, .inl _ => .ifLt l q (some (.inr body.entry)) none
  | .whileLt _ _ body, .inr i => (code body i).map (link Sum.inr (some (.inl ())))

/-- Bounded counter of a real instruction label. -/
def pc (a : Flow r k) (i : a.Label) : Fin (a.length + 2) :=
  Fin.castAdd 2 (a.labels i)

/-- Program counter reserved for normal exit from the structured code. -/
def exitPC (a : Flow r k) : Fin (a.length + 2) := ⟨a.length, by omega⟩
/-- Program counter reserved for rejecting a failed guard in the structured code. -/
def rejectPC (a : Flow r k) : Fin (a.length + 2) := ⟨a.length+1, by omega⟩

/-- Translate an optional local successor to its compiled program counter, mapping the absent
successor to normal exit. -/
def target (a : Flow r k) : Option a.Label → Fin (a.length + 2)
  | none => a.exitPC
  | some i => a.pc i

/-- The table emits exactly one finite private-RAM instruction per label,
plus a normal exit and a rejecting exit. -/
def template (a : Flow r k) (result : Option (Fin r)) : Template (a.length+2) r k where
  literalWidth := 2
  entry := a.pc a.entry
  code i :=
    if h : i.val < a.length then
      ((a.code (a.labels.symm ⟨i.val,h⟩)).map a.target).emit a.rejectPC
    else if i = a.exitPC then (match result with | none => .accept | some reg => .returnState reg)
    else .reject

theorem template_at (a : Flow r k) (result : Option (Fin r)) (i : a.Label) :
    (a.template result).code (a.pc i) = ((a.code i).map a.target).emit a.rejectPC := by
  simp [template, pc, (a.labels i).isLt]

theorem template_exit (a : Flow r k) (result : Option (Fin r)) :
    (a.template result).code a.exitPC = (match result with | none => .accept | some j => .returnState j) := by
  simp [template, exitPC]

theorem template_reject (a : Flow r k) (result : Option (Fin r)) :
    (a.template result).code a.rejectPC = .reject := by
  simp [template, rejectPC, exitPC, Fin.ext_iff, show ¬ a.length+1 < a.length by omega]

/-- A block may occupy labels in a larger table. Its local normal and bad
exits need not be the enclosing table's own exits. -/
structure Linked {w p : ℕ} (M : Machine w p r k) (a : Flow r k)
    (label : a.Label → Fin p) (stop bad : Fin p) : Prop where
  atLabel : ∀ i, M.code (label i) =
    (((a.code i).map (fun t ↦ (t.map label).getD stop)).emit bad).resize w

theorem template_linked {w : ℕ} (a : Flow r k) (result : Option (Fin r)) (pub : Fin k → Word w) :
    Linked ((a.template result).instantiate w pub) a a.pc a.exitPC a.rejectPC := by
  constructor
  intro i
  change ((a.template result).code (a.pc i)).resize w = _
  rw [template_at]
  have htarget : a.target = fun t ↦ (t.map a.pc).getD a.exitPC := by funext t; cases t <;> rfl
  rw [htarget]
  rfl

theorem Linked.seqLeft {w p : ℕ} {M : Machine w p r k} {a b : Flow r k}
    {label : (a.seq b).Label → Fin p} {stop bad : Fin p}
    (h : Linked M (a.seq b) label stop bad) :
    Linked M a (label ∘ Sum.inl) (label (.inr b.entry)) bad := by
  constructor
  intro i
  change M.code (label (.inl i)) = _
  rw [h.atLabel (.inl i)]
  simp only [code, Jump.map_map]
  congr 3
  funext t
  cases t <;> rfl

theorem Linked.seqRight {w p : ℕ} {M : Machine w p r k} {a b : Flow r k}
    {label : (a.seq b).Label → Fin p} {stop bad : Fin p}
    (h : Linked M (a.seq b) label stop bad) : Linked M b (label ∘ Sum.inr) stop bad := by
  constructor
  intro j
  change M.code (label (.inr j)) = _
  rw [h.atLabel (.inr j)]
  simp only [code, Jump.map_map]
  congr 3
  funext t
  cases t <;> rfl

theorem Linked.loopBody {w p : ℕ} {M : Machine w p r k} {body : Flow r k} {l q : Fin r}
    {label : (Flow.whileLt l q body).Label → Fin p} {stop bad : Fin p}
    (h : Linked M (.whileLt l q body) label stop bad) :
    Linked M body (label ∘ Sum.inr) (label (.inl ())) bad := by
  constructor
  intro j
  change M.code (label (.inr j)) = _
  rw [h.atLabel (.inr j)]
  simp only [code, Jump.map_map]
  congr 3
  funext t
  cases t <;> rfl

end Flow
end PrimedInputRAM

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMTapeAddressLogStore
section


/-!
# Prepending a private RAM write

The forward pass transfers the address and value to two scratch stacks. The
return pass restores the input words and pushes a copy of each bit onto the
corresponding log stream, low bit first in the completed log. A final marker
records the entry, including when both words have width zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

open BurstRAM BurstRAM.PrivateRAM

/-- States for saving the new address and value, restoring their input stacks, and prepending
the write to the log. -/
inductive StoreState where
  | readKey | readValue (k : Bool) | saveKey (k v : Bool) | saveValue (v : Bool)
  | restore | popValue (k : Bool) | restoreKey (k v : Bool) | restoreValue (k v : Bool)
  | pushKey (k v : Bool) | pushValue (v : Bool) | mark | done | reject
  deriving DecidableEq, Fintype

/-- Stack instructions that prepend the address and value to the log and push an occupancy
mark, including for zero-width words. -/
def storeCode : StackCode Port StoreState
  | .readKey => .pop .query fun | none => .restore | some k => .readValue k
  | .readValue k => .pop .out fun | none => .reject | some v => .saveKey k v
  | .saveKey k v => .push .keySave k (.saveValue v)
  | .saveValue v => .push .valueSave v .readKey
  | .restore => .pop .keySave fun | none => .mark | some k => .popValue k
  | .popValue k => .pop .valueSave fun | none => .reject | some v => .restoreKey k v
  | .restoreKey k v => .push .query k (.restoreValue k v)
  | .restoreValue k v => .push .out v (.pushKey k v)
  | .pushKey k v => .push .keys k (.pushValue v)
  | .pushValue v => .push .values v .restore
  | .mark => .push .occupied true .done
  | .done => .halt true
  | .reject => .halt false

private abbrev StoreRun (n : ℕ) (q : StoreState) (s : Bank) (q' : StoreState) (t : Bank) :=
  StackRuns storeCode n q s.stacks q' t.stacks

local macro "store_step" : tactic => `(tactic|
  first | refine StackRuns.cons (stepPop _ rfl) ?_ | refine StackRuns.cons (stepPush _ rfl) ?_)

private theorem save_run (s : Bank) (q o sk sv : List Bool) (hlen : o.length = q.length) :
    StoreRun (4 * q.length + 1) .readKey {s with q, o, sk, sv}
      .restore {s with q := [], o := [], sk := q.reverse ++ sk, sv := o.reverse ++ sv} := by
  induction q generalizing o sk sv with
  | nil =>
    obtain rfl : o = [] := List.length_eq_zero_iff.mp hlen
    store_step
    exact .nil ..
  | cons k q ih =>
    cases o with
    | nil => simp at hlen
    | cons v o =>
      simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
      store_step
      store_step
      store_step
      store_step
      exact ih o (k :: sk) (v :: sv) (Nat.succ.inj hlen)

private theorem restore_run (s : Bank) (sk sv q o ks vs : List Bool) (hlen : sv.length = sk.length) :
    StoreRun (6 * sk.length + 2) .restore {s with q, o, sk, sv, ks, vs}
      .done {s with
        q := sk.reverse ++ q, o := sv.reverse ++ o, ks := sk.reverse ++ ks,
        vs := sv.reverse ++ vs, marks := true :: s.marks, sk := [], sv := []} := by
  induction sk generalizing sv q o ks vs with
  | nil =>
    obtain rfl : sv = [] := List.length_eq_zero_iff.mp hlen
    store_step
    store_step
    exact .nil ..
  | cons k sk ih =>
    cases sv with
    | nil => simp at hlen
    | cons v sv =>
      simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
      store_step
      store_step
      store_step
      store_step
      store_step
      store_step
      exact ih sv (k :: q) (v :: o) (k :: ks) (v :: vs) (Nat.succ.inj hlen)

/-- A private store preserves the source words and realizes exactly one cons
of the native newest-first `WriteLog`, in a number of steps independent of
its previous length and of the numerical address. -/
theorem store_run {w : ℕ} (a v : Word w) (log : WriteLog w) :
    StackRuns storeCode (10 * w + 3) .readKey (bank a (wordBits v) log).stacks
      .done (bank a (wordBits v) ((a, v) :: log)).stacks := by
  let s := bank a (wordBits v) log
  have hf := save_run s (wordBits a) (wordBits v) [] [] (by simp)
  have hr := restore_run s (wordBits a).reverse (wordBits v).reverse [] [] (keys log) (values log) (by simp)
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, length_wordBits] at hf hr
  have run := hf.trans hr
  rw [show (4 * w + 1) + (6 * w + 2) = 10 * w + 3 by omega] at run
  simpa only [s, bank, keys, values, List.flatMap_cons, List.length_cons, List.replicate_succ] using run

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0075x2
section


-- SOURCE OAI.Computability.VPVNP.PrimedInputRAMFlowRun
section
/-!
# Execution of a linked structured burst program

The interpreter for a finite control graph consumes one unit of fuel at
each label. Word operations use the native burst opcodes, and branches use
the supplied bit stream. The normal exit is a continuation, so the result
applies both to standalone calls and to blocks inside a larger program.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM.Flow

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w r k : ℕ}

/-- Continuation at a label with its updated registers and memory and the
remaining branch bits. -/
abbrev Next (pc : Type) (w r : ℕ) :=
  pc → Regs w r → Memory w → List Bool → Option (Report w)

/-- Interpret a single labeled jump on the current registers, memory and choice stream, passing
the result to the selected continuation. -/
def Jump.run {pc : Type} (pub : Fin k → Word w) (state : Word w) (next : Next pc w r)
    (i : Jump pc r k) (rs : Regs w r) (m : Memory w) (bits : List Bool) : Option (Report w) :=
  match i with
  | .line op dst => (op.effect pub state rs m).bind fun (ev,rs',m') ↦
      (next dst rs' m' bits).map (Report.prepend ev)
  | .ifEq l q y n => (next (if rs l = rs q then y else n) rs m bits).map (Report.prepend .tick)
  | .ifLt l q y n => (next (if rs l < rs q then y else n) rs m bits).map (Report.prepend .tick)
  | .branch y n =>
    match bits with
    | [] => none
    | b :: bs => (next (if b then y else n) rs m bs).map (Report.prepend (.choice b))

theorem Jump.run_map {A B : Type} (f : A → B) (pub : Fin k → Word w) (state : Word w)
    (next : Next B w r) (i : Jump A r k) (rs : Regs w r) (m : Memory w) (bits : List Bool) :
    (i.map f).run pub state next rs m bits = i.run pub state (next ∘ f) rs m bits := by
  cases i with
  | line op dst => rfl
  | ifEq l q y n => by_cases h : rs l = rs q <;> simp [Jump.map, Jump.run, h]
  | ifLt l q y n => by_cases h : rs l < rs q <;> simp [Jump.map, Jump.run, h]
  | branch y n => cases bits with
    | nil => rfl
    | cons b bs => cases b <;> rfl

/-- Execute a subgraph with a continuation at its normal exit. -/
def run (a : PrimedInputRAM.Flow r k) (pub : Fin k → Word w) (state : Word w)
    (exit : ℕ → Regs w r → Memory w → List Bool → Option (Report w)) :
    ℕ → a.Label → Regs w r → Memory w → List Bool → Option (Report w)
  | 0, _, _, _, _ => none
  | fuel+1, i, rs, m, bits =>
    (a.code i).run pub state (fun t ↦ match t with
      | none => exit fuel
      | some j => run a pub state exit fuel j) rs m bits

private theorem execute_bad {p : ℕ} (M : Machine w p r k) (bad : Fin p) (hb : M.code bad = .reject)
    (fuel : ℕ) (state : Word w) (rs : Regs w r) (priv : Word w → Word w) (m : Memory w)
    (bits : List Bool) :
    execute M.program fuel ⟨bad,state,rs,priv⟩ m bits = none := by
  cases fuel <;> simp [execute, Machine.program, hb, Instr.run]

private theorem execute_jump {p : ℕ} (M : Machine w p r k) (j : Jump (Fin p) r k)
    (cur bad : Fin p) (hc : M.code cur = (j.emit bad).resize w) (hb : M.code bad = .reject)
    (fuel : ℕ) (state : Word w) (rs : Regs w r) (priv : Word w → Word w) (m : Memory w)
    (bits : List Bool) :
    execute M.program (fuel+1) ⟨cur,state,rs,priv⟩ m bits =
      j.run M.publicData state (fun q regs mem bs ↦ execute M.program fuel ⟨q,state,regs,priv⟩ mem bs)
        rs m bits := by
  cases j with
  | line op dst =>
    cases op <;> simp only [execute, Machine.program, hc, Jump.emit, Instr.resize, Jump.run,
      Op.emit, Op.effect, Instr.run, Config.put, Option.bind_some]
    all_goals split <;> simp_all
    all_goals exact execute_bad M bad hb fuel state rs priv m bits
  | ifEq l q y n | ifLt l q y n =>
    simp [execute, Machine.program, hc, Jump.emit, Instr.resize, Instr.run, Jump.run]
  | branch y n =>
    cases bits <;> simp [execute, Machine.program, hc, Jump.emit, Instr.resize, Instr.run, Jump.run]

/-- The compiled table and the named control graph have the same execution
on every fuel and branch stream, including rejected and unfinished calls. -/
theorem Linked.execute {p : ℕ} {M : Machine w p r k} {a : PrimedInputRAM.Flow r k}
    {label : a.Label → Fin p} {stop bad : Fin p} (hl : Linked M a label stop bad)
    (hb : M.code bad = .reject) (state : Word w) (priv : Word w → Word w)
    (fuel : ℕ) (i : a.Label) (rs : Regs w r) (m : Memory w) (bits : List Bool) :
    execute M.program fuel ⟨label i,state,rs,priv⟩ m bits =
      run a M.publicData state
        (fun left regs mem bs ↦ execute M.program left ⟨stop,state,regs,priv⟩ mem bs)
        fuel i rs m bits := by
  induction fuel generalizing i rs m bits with
  | zero => rfl
  | succ fuel ih =>
    rw [execute_jump M _ (label i) bad (hl.atLabel i) hb, Jump.run_map, run]
    congr 1
    funext t regs mem bs
    cases t with
    | none => rfl
    | some q => exact ih q regs mem bs

/-- Execute from the entry of the compiled template, with freshly zeroed
registers and private memory. -/
theorem template_executes (a : PrimedInputRAM.Flow r k) (result : Option (Fin r))
    (pub : Fin k → Word w) (state : Word w) (mem : Memory w) (bits : List Bool) (fuel : ℕ) :
    let M := (a.template result).instantiate w pub
    execute M.program fuel (M.program.start state) mem bits =
      run a pub state (fun left rs mem' bs => execute M.program left ⟨a.exitPC,state,rs,fun _ => 0⟩ mem' bs)
        fuel a.entry (fun _ => 0) mem bits := by
  let M := (a.template result).instantiate w pub
  have hb : M.code a.rejectPC = .reject := by
    change ((a.template result).code a.rejectPC).resize w = _
    rw [template_reject]
    rfl
  exact (template_linked a result pub).execute hb state (fun _ => 0) fuel a.entry (fun _ => 0) mem bits

end PrimedInputRAM.Flow

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedInputRAMFlowLinks
section
/-!
# Linked conditionals and loop tests of the private RAM

Both arms of a conditional inherit its normal and rejecting exits. The guard executes
one native opcode, retaining all registers and memory. A deterministic guard emits
one tick, while a nondeterministic branch emits precisely the bit it consumes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM.Flow

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w r k p : ℕ} {M : Machine w p r k} {a b : PrimedInputRAM.Flow r k}
  {l q : Fin r} {stop bad : Fin p}

private theorem linkedArm {whole arm : PrimedInputRAM.Flow r k} {label : whole.Label → Fin p}
    (hl : Linked M whole label stop bad) (embed : arm.Label → whole.Label)
    (he : ∀ i, whole.code (embed i) = (arm.code i).map (Option.map embed)) :
    Linked M arm (label ∘ embed) stop bad := by
  constructor
  intro i
  change M.code (label (embed i)) = _
  rw [hl.atLabel, he, Jump.map_map]
  congr 3
  funext t
  cases t <;> rfl

theorem Linked.ifEqYes {label : (Flow.ifEq l q a b).Label → Fin p}
    (hl : Linked M (.ifEq l q a b) label stop bad) :
    Linked M a (label ∘ Sum.inr ∘ Sum.inl) stop bad :=
  linkedArm hl _ (fun _ ↦ rfl)

theorem Linked.ifEqNo {label : (Flow.ifEq l q a b).Label → Fin p}
    (hl : Linked M (.ifEq l q a b) label stop bad) :
    Linked M b (label ∘ Sum.inr ∘ Sum.inr) stop bad :=
  linkedArm hl _ (fun _ ↦ rfl)

theorem Linked.ifLtYes {label : (Flow.ifLt l q a b).Label → Fin p}
    (hl : Linked M (.ifLt l q a b) label stop bad) :
    Linked M a (label ∘ Sum.inr ∘ Sum.inl) stop bad :=
  linkedArm hl _ (fun _ ↦ rfl)

theorem Linked.ifLtNo {label : (Flow.ifLt l q a b).Label → Fin p}
    (hl : Linked M (.ifLt l q a b) label stop bad) :
    Linked M b (label ∘ Sum.inr ∘ Sum.inr) stop bad :=
  linkedArm hl _ (fun _ ↦ rfl)

theorem Linked.branchYes {label : (Flow.branch a b).Label → Fin p}
    (hl : Linked M (.branch a b) label stop bad) :
    Linked M a (label ∘ Sum.inr ∘ Sum.inl) stop bad :=
  linkedArm hl _ (fun _ ↦ rfl)

theorem Linked.branchNo {label : (Flow.branch a b).Label → Fin p}
    (hl : Linked M (.branch a b) label stop bad) :
    Linked M b (label ∘ Sum.inr ∘ Sum.inr) stop bad :=
  linkedArm hl _ (fun _ ↦ rfl)

theorem Linked.execute_ifEq {label : (Flow.ifEq l q a b).Label → Fin p}
    (hl : Linked M (.ifEq l q a b) label stop bad) (state : Word w) (priv : Word w → Word w)
    (fuel : ℕ) (rs : Regs w r) (m : Memory w) (bits : List Bool) :
    BurstRAM.execute M.program (fuel+1) ⟨label (.inl ()),state,rs,priv⟩ m bits =
      (BurstRAM.execute M.program fuel ⟨if rs l = rs q then label (.inr (.inl a.entry))
        else label (.inr (.inr b.entry)),state,rs,priv⟩ m bits).map (Report.prepend .tick) := by
  rw [BurstRAM.execute]
  simp only [Machine.program]
  rw [hl.atLabel (.inl ())]
  rfl

theorem Linked.execute_ifLt {label : (Flow.ifLt l q a b).Label → Fin p}
    (hl : Linked M (.ifLt l q a b) label stop bad) (state : Word w) (priv : Word w → Word w)
    (fuel : ℕ) (rs : Regs w r) (m : Memory w) (bits : List Bool) :
    BurstRAM.execute M.program (fuel+1) ⟨label (.inl ()),state,rs,priv⟩ m bits =
      (BurstRAM.execute M.program fuel ⟨if rs l < rs q then label (.inr (.inl a.entry))
        else label (.inr (.inr b.entry)),state,rs,priv⟩ m bits).map (Report.prepend .tick) := by
  rw [BurstRAM.execute]
  simp only [Machine.program]
  rw [hl.atLabel (.inl ())]
  rfl

theorem Linked.execute_branch {label : (Flow.branch a b).Label → Fin p}
    (hl : Linked M (.branch a b) label stop bad) (state : Word w) (priv : Word w → Word w)
    (fuel : ℕ) (rs : Regs w r) (m : Memory w) (bit : Bool) (bits : List Bool) :
    BurstRAM.execute M.program (fuel+1) ⟨label (.inl ()),state,rs,priv⟩ m (bit::bits) =
      (BurstRAM.execute M.program fuel ⟨if bit then label (.inr (.inl a.entry))
        else label (.inr (.inr b.entry)),state,rs,priv⟩ m bits).map (Report.prepend (.choice bit)) := by
  rw [BurstRAM.execute]
  simp only [Machine.program]
  rw [hl.atLabel (.inl ())]
  rfl

theorem Linked.execute_branch_nil {label : (Flow.branch a b).Label → Fin p}
    (hl : Linked M (.branch a b) label stop bad) (state : Word w) (priv : Word w → Word w)
    (fuel : ℕ) (rs : Regs w r) (m : Memory w) :
    BurstRAM.execute M.program (fuel+1) ⟨label (.inl ()),state,rs,priv⟩ m [] = none := by
  rw [BurstRAM.execute]
  simp only [Machine.program]
  rw [hl.atLabel (.inl ())]
  rfl

theorem Linked.execute_whileLt {label : (Flow.whileLt l q a).Label → Fin p}
    (hl : Linked M (.whileLt l q a) label stop bad) (state : Word w) (priv : Word w → Word w)
    (fuel : ℕ) (rs : Regs w r) (m : Memory w) (bits : List Bool) :
    BurstRAM.execute M.program (fuel+1) ⟨label (.inl ()),state,rs,priv⟩ m bits =
      (BurstRAM.execute M.program fuel ⟨if rs l < rs q then label (.inr a.entry) else stop,
        state,rs,priv⟩ m bits).map (Report.prepend .tick) := by
  rw [BurstRAM.execute]
  simp only [Machine.program]
  rw [hl.atLabel (.inl ())]
  rfl

end PrimedInputRAM.Flow

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedInputRAMFlowEval
section
/-!
# Finite executions of structured burst-RAM code

A derivation records the successful elementary instructions of a block and its final
registers and memory. Every test contributes a tick, every binary choice retains its
bit, and every visit to a loop test is counted, including the final false test.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM.Flow

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w r k p : ℕ}

/-- Fuel-free successful execution of structured code. A derivation is finite even when
the program contains a loop. The event-list length is its exact number of instructions. -/
inductive Exec (pub : Fin k → Word w) (state : Word w) :
    PrimedInputRAM.Flow r k → Regs w r → Memory w → List (Event w) → Regs w r → Memory w → Prop
  | line {op rs m e rs' m'} (h : op.effect pub state rs m = some (e, rs', m')) :
      Exec pub state (.line op) rs m [e] rs' m'
  | seq {a b rs m es r₁ m₁ fs r₂ m₂}
      (first : Exec pub state a rs m es r₁ m₁) (last : Exec pub state b r₁ m₁ fs r₂ m₂) :
      Exec pub state (.seq a b) rs m (es ++ fs) r₂ m₂
  | ifEqYes {l q a b rs m es rs' m'} (test : rs l = rs q)
      (body : Exec pub state a rs m es rs' m') : Exec pub state (.ifEq l q a b) rs m (.tick :: es) rs' m'
  | ifEqNo {l q a b rs m es rs' m'} (test : rs l ≠ rs q)
      (body : Exec pub state b rs m es rs' m') : Exec pub state (.ifEq l q a b) rs m (.tick :: es) rs' m'
  | ifLtYes {l q a b rs m es rs' m'} (test : rs l < rs q)
      (body : Exec pub state a rs m es rs' m') : Exec pub state (.ifLt l q a b) rs m (.tick :: es) rs' m'
  | ifLtNo {l q a b rs m es rs' m'} (test : ¬ rs l < rs q)
      (body : Exec pub state b rs m es rs' m') : Exec pub state (.ifLt l q a b) rs m (.tick :: es) rs' m'
  | branchYes {a b rs m es rs' m'} (body : Exec pub state a rs m es rs' m') :
      Exec pub state (.branch a b) rs m (.choice true :: es) rs' m'
  | branchNo {a b rs m es rs' m'} (body : Exec pub state b rs m es rs' m') :
      Exec pub state (.branch a b) rs m (.choice false :: es) rs' m'
  | whileDone {l q a rs m} (test : ¬ rs l < rs q) :
      Exec pub state (.whileLt l q a) rs m [.tick] rs m
  | whileStep {l q a rs m es r₁ m₁ fs r₂ m₂} (test : rs l < rs q)
      (body : Exec pub state a rs m es r₁ m₁)
      (rest : Exec pub state (.whileLt l q a) r₁ m₁ fs r₂ m₂) :
      Exec pub state (.whileLt l q a) rs m (.tick :: (es ++ fs)) r₂ m₂

theorem choiceBits_append (es fs : List (Event w)) :
    choiceBits (es ++ fs) = choiceBits es ++ choiceBits fs := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [choiceBits, ih]

/-- A successful straight-line opcode never consumes a binary branch bit. -/
theorem line_choices {op : Op r k} {pub : Fin k → Word w} {state : Word w}
    {rs : Regs w r} {m : Memory w} {e rs' m'} (h : op.effect pub state rs m = some (e, rs', m')) :
    choiceBits [e] = [] := by
  cases op <;> simp only [Op.effect, Option.some.injEq, Prod.mk.injEq] at h
  all_goals first | rw [← h.1]; rfl | split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals rw [← h.1]; rfl

/-- Attach the actual executed instruction events to the report of the continuation. -/
def prependEvents (es : List (Event w)) (t : Report w) : Report w := ⟨es ++ t.events, t.result⟩

private theorem line_execute {M : Machine w p r k} {op : Op r k} {label : (Flow.line op).Label → Fin p}
    {stop bad : Fin p} (hl : Linked M (.line op) label stop bad) (hb : M.code bad = .reject)
    {state : Word w} (priv : Word w → Word w) {rs m e rs' m'}
    (he : op.effect M.publicData state rs m = some (e,rs',m')) (fuel : ℕ) (bits : List Bool) :
    execute M.program ([e].length + fuel) ⟨label (Flow.line op).entry,state,rs,priv⟩ m (choiceBits [e] ++ bits) =
      (execute M.program fuel ⟨stop,state,rs',priv⟩ m' bits).map (prependEvents [e]) := by
  rw [line_choices he, List.nil_append, hl.execute hb state priv _ (Flow.line op).entry rs m bits]
  simp [run, code, Jump.run, he, Nat.one_add]
  rfl

private theorem prepend_comp (e : Event w) (es : List (Event w)) :
    Report.prepend e ∘ prependEvents es = prependEvents (e :: es) := rfl

private theorem prependEvents_comp (es fs : List (Event w)) :
    prependEvents es ∘ prependEvents fs = prependEvents (es ++ fs) := by
  funext t
  simp [prependEvents, List.append_assoc]

/-- A finite structured execution runs on the actual machine using exactly one fuel
unit per event. Its branch bits are the choices in the derivation. It transfers control
to the linked exit with the remaining fuel and bits and the updated registers and memory. -/
theorem Exec.execute {M : Machine w p r k} {a : PrimedInputRAM.Flow r k} {state : Word w}
    {rs m es rs' m'} (h : Exec M.publicData state a rs m es rs' m')
    {label : a.Label → Fin p} {stop bad : Fin p} (hl : Linked M a label stop bad)
    (hb : M.code bad = .reject) (priv : Word w → Word w) (fuel : ℕ) (bits : List Bool) :
    BurstRAM.execute M.program (es.length + fuel) ⟨label a.entry,state,rs,priv⟩ m
      (choiceBits es ++ bits) =
      (BurstRAM.execute M.program fuel ⟨stop,state,rs',priv⟩ m' bits).map (prependEvents es) := by
  induction h generalizing stop fuel bits with
  | line he => exact line_execute hl hb priv he fuel bits
  | @seq _ _ _ _ _ _ _ fs _ _ _ _ iha ihb =>
    have ha := iha hl.seqLeft (fs.length + fuel) (choiceBits fs ++ bits)
    have hlast := ihb hl.seqRight fuel bits
    simp only [entry, List.length_append, Nat.add_assoc, choiceBits_append, List.append_assoc]
    erw [ha, hlast, Option.map_map, prependEvents_comp]
  | ifEqYes ht _ ih | ifEqNo ht _ ih | ifLtYes ht _ ih | ifLtNo ht _ ih =>
    first | have hr := ih hl.ifEqYes fuel bits | have hr := ih hl.ifEqNo fuel bits
          | have hr := ih hl.ifLtYes fuel bits | have hr := ih hl.ifLtNo fuel bits
    dsimp only [Function.comp_def] at hr
    simp only [entry, List.length_cons, Nat.succ_add, choiceBits]
    first | rw [hl.execute_ifEq state priv _ _ _ _] | rw [hl.execute_ifLt state priv _ _ _ _]
    simp only [ht, ↓reduceIte]
    erw [hr, Option.map_map]
    rfl
  | branchYes _ ih | branchNo _ ih =>
    first | have hr := ih hl.branchYes fuel bits | have hr := ih hl.branchNo fuel bits
    dsimp only [Function.comp_def] at hr
    simp only [entry, List.length_cons, Nat.succ_add, choiceBits, List.cons_append]
    rw [hl.execute_branch state priv _ _ _ _ _]
    erw [hr, Option.map_map]
    rfl
  | whileDone ht =>
    simp only [entry, List.length_cons, List.length_nil, Nat.succ_add, Nat.zero_add, choiceBits,
      List.nil_append]
    rw [hl.execute_whileLt state priv _ _ _ _, ite_eq_right ht]
    rfl
  | @whileStep _ _ _ _ _ _ _ _ fs _ _ ht _ _ ihb ihr =>
    have hbdy := ihb hl.loopBody (fs.length + fuel) (choiceBits fs ++ bits)
    have hr := ihr hl fuel bits
    simp only [entry] at hr
    simp only [entry, List.length_cons, Nat.succ_add, List.length_append, Nat.add_assoc,
      choiceBits, choiceBits_append, List.append_assoc]
    erw [hl.execute_whileLt state priv _ _ _ _, ite_eq_left ht, hbdy, hr, Option.map_map,
      prepend_comp, Option.map_map, prependEvents_comp, List.cons_append]

end PrimedInputRAM.Flow

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedInputRAMOnce
section
/-!
# Running acyclic opcode fragments of the input assembler

These fragments have no internal loop. A supplied Boolean controls any
explicit choice, and the returned event sequence records its occurrence.
The implementation below provides executable witnesses for structured
execution and a static instruction bound on every successful path.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM.Flow

open BurstRAM PrimedStackRAM

variable {w r k : ℕ}

/-- The event trace, final registers and final memory produced by executing an acyclic code
fragment. -/
abbrev Effect (w r : ℕ) := List (Event w) × Regs w r × Memory w

def leading (e : Event w) (z : Effect w r) : Effect w r := (e :: z.1, z.2)

/-- Execute the branch selected by the register comparison. A loop requires
its own finite derivation and is excluded from this acyclic evaluator. -/
def once (pub : Fin k → Word w) (state : Word w) (bit : Bool) :
    PrimedInputRAM.Flow r k → Regs w r → Memory w → Option (Effect w r)
  | .line op, rs, m => (op.effect pub state rs m).map fun (e,rs',m') ↦ ([e],rs',m')
  | .seq a b, rs, m => do
    let (ea,ra,ma) ← once pub state bit a rs m
    let (eb,rb,mb) ← once pub state bit b ra ma
    return (ea++eb,rb,mb)
  | .ifEq l q yes no, rs, m =>
    if rs l = rs q then (once pub state bit yes rs m).map (leading .tick)
    else (once pub state bit no rs m).map (leading .tick)
  | .ifLt l q yes no, rs, m =>
    if rs l < rs q then (once pub state bit yes rs m).map (leading .tick)
    else (once pub state bit no rs m).map (leading .tick)
  | .branch yes no, rs, m =>
    if bit then (once pub state bit yes rs m).map (leading (.choice bit))
    else (once pub state bit no rs m).map (leading (.choice bit))
  | .whileLt .., _, _ => none

/-- The computed trace is a real finite execution and is bounded by the
static instruction count. -/
theorem once_sound (pub : Fin k → Word w) (state : Word w) (bit : Bool) (a : PrimedInputRAM.Flow r k)
    (rs : Regs w r) (m : Memory w) {es rs' m'}
    (he : once pub state bit a rs m = some (es,rs',m')) :
    Exec pub state a rs m es rs' m' ∧ es.length ≤ a.length := by
  induction a generalizing rs m es rs' m' with
  | line op =>
    obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := Option.map_eq_some_iff.mp he
    cases hc
    exact ⟨.line h, Nat.le_refl 1⟩
  | seq a b iha ihb =>
    simp only [once, bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨ea,ra,ma⟩,ha,⟨eb,rb,mb⟩,hb,hc⟩ := he
    cases hc
    obtain ⟨hA, cA⟩ := iha _ _ ha
    obtain ⟨hB, cB⟩ := ihb _ _ hb
    exact ⟨.seq hA hB, by simpa [length] using Nat.add_le_add cA cB⟩
  | ifEq l q yes no ihy ihn =>
    by_cases ht : rs l = rs q
    · simp only [once, ht, ite_true, Option.map_eq_some_iff] at he
      obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := he
      cases hc
      obtain ⟨hE,c⟩ := ihy _ _ h
      exact ⟨.ifEqYes ht hE, by simp only [List.length_cons,length]; omega⟩
    · simp only [once, ht, ite_false, Option.map_eq_some_iff] at he
      obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := he
      cases hc
      obtain ⟨hE,c⟩ := ihn _ _ h
      exact ⟨.ifEqNo ht hE, by simp only [List.length_cons,length]; omega⟩
  | ifLt l q yes no ihy ihn =>
    by_cases ht : rs l < rs q
    · simp only [once, ht, ite_true, Option.map_eq_some_iff] at he
      obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := he
      cases hc
      obtain ⟨hE,c⟩ := ihy _ _ h
      exact ⟨.ifLtYes ht hE, by simp only [List.length_cons,length]; omega⟩
    · simp only [once, ht, ite_false, Option.map_eq_some_iff] at he
      obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := he
      cases hc
      obtain ⟨hE,c⟩ := ihn _ _ h
      exact ⟨.ifLtNo ht hE, by simp only [List.length_cons,length]; omega⟩
  | branch yes no ihy ihn =>
    cases bit
    · simp only [once, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at he
      obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := he
      cases hc
      obtain ⟨hE,c⟩ := ihn _ _ h
      exact ⟨.branchNo hE, by simp only [List.length_cons,length]; omega⟩
    · simp only [once, ite_true, Option.map_eq_some_iff] at he
      obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := he
      cases hc
      obtain ⟨hE,c⟩ := ihy _ _ h
      exact ⟨.branchYes hE, by simp only [List.length_cons,length]; omega⟩
  | whileLt => simp [once] at he

end PrimedInputRAM.Flow

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0128x5
section


-- SOURCE OAI.Computability.VPVNP.PrimedInputRAMRows
section
/-!
# Full coefficient-machine inputs of the two primed groups

Resolving the rectangular scratch or header reference at each bit position
reproduces the exact tape in Section 9.2. The equality is for all shared bit
assignments. The raw sort and successor messages are never parsed here.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM RAMLayout RAMSerialization

variable {n r H w : ℕ} {L : Lengths}

/-- Number of trailing zero bits after the program prefix, site address, four header bits and
incident ports in a length-`n` input row. -/
def padding (p : UniversalMachine.Program) (n r H w : ℕ) : ℕ :=
  n - ((UniversalMachine.programPrefix p).length + (r + 4 + width r H w))

/-- Positions in a complete primed input row, including the actual program prefix and the
trailing padding for length `n`. -/
abbrev RowField (p : UniversalMachine.Program) (n r H w : ℕ) :=
  Field (UniversalMachine.programPrefix p).length r H w (padding p n r H w)

/-- Identify the typed fields of a fitting primed input row with their bit positions in the
length-`n` tape. -/
def rowIndex (p : UniversalMachine.Program) (hf : ProcessorInput.Fits p n r H w) :
    RowField p n r H w ≃ Fin n :=
  (fieldIndex ..).trans (finCongr (by unfold padding ProcessorInput.Fits at *; omega))

/-- The untested incident bits of a primed group are precisely its assigned
sending bits, copied to their matching ports and clamped at missing ports. -/
def incident (bits : Internal L r H w → Bool) (u : Site r) (j : Fin (width r H w)) : Bool :=
  (assignmentEquiv r H w (fun t ↦ bits (.inr (u.1,t)))).val (u.2, (offset r H w).symm j)

/-- The four one-bit header fields as they appear on a primed tape. -/
def siteHeader (hdr : Header L → Bool) (bits : Internal L r H w → Bool) (u : Site r) :
    ProcessorInput.Header := fun j ↦ (headerRef L u.1 u.2 j).value hdr bits

/-- Full `n`-bit input whose ordered parses occur in (9.4). -/
def input (p : UniversalMachine.Program) (hf : ProcessorInput.Fits p n r H w) (hdr : Header L → Bool)
    (bits : Internal L r H w → Bool) (u : Site r) : Fin n → Bool :=
  ProcessorInput.encode p n u.2 (siteHeader hdr bits u) (incident bits u) hf

private theorem port_value {p : UniversalMachine.Program} (prefixBits : Fin (UniversalMachine.programPrefix p).length → Bool)
    (hdr : Header L → Bool) (bits : Internal L r H w → Bool) (u : Site r) (port : Slot r H w) :
    (cellRef (pad := padding p n r H w) L prefixBits
      (u, .inr (.inr (.inr (.inl port))))).value hdr bits = incident bits u (offset r H w port) := by
  simp only [incident, Equiv.symm_apply_apply]
  change _ = ((source (u.2,port)).map _).getD false
  simp only [cellRef]
  split
  · rename_i h
    rw [h]
    rfl
  · rename_i v h
    conv_rhs => rw [h]
    change bits (.inr (u.1,⟨v,source_shared h⟩)) =
      (if hv : IsSend v then bits (.inr (u.1,⟨v,hv⟩)) else false)
    rw [dite_eq_left (source_shared h)]

private theorem payload_at (p : UniversalMachine.Program) (v : Fin (2^r)) (head : ProcessorInput.Header)
    (inc : Fin (width r H w) → Bool) {j : ℕ} (hj : j < r + 4 + width r H w) :
    (ProcessorInput.tape p n v head inc)[(UniversalMachine.programPrefix p).length + j]? =
      (ProcessorInput.payload v head inc)[j]? := by
  rw [ProcessorInput.tape, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa using hj)]

/-- Every position enumerated by the counter agrees with the universal
machine's actual input, including the literal self-delimiting prefix and all
trailing padding. -/
theorem input_at (p : UniversalMachine.Program) (hf : ProcessorInput.Fits p n r H w)
    (hdr : Header L → Bool) (bits : Internal L r H w → Bool) (u : Site r) (f : RowField p n r H w) :
    input p hf hdr bits u (rowIndex p hf f) =
      (cellRef L (UniversalMachine.programPrefix p).get (u, f)).value hdr bits := by
  let pref := UniversalMachine.programPrefix p
  let head := siteHeader hdr bits u
  let inc := incident bits u
  let i := rowIndex p hf f
  have he : (ProcessorInput.tape p n u.2 head inc)[i.val]? = some (input p hf hdr bits u i) := by
    rw [List.getElem?_eq_getElem (by rw [ProcessorInput.length_tape p _ head inc hf]; exact i.isLt)]
    rfl
  apply Option.some.inj
  rw [← he]
  rcases f with j | (a | (t | (port | pad)))
  · change (ProcessorInput.tape p n u.2 head inc)[j.val]? = some (pref.get j)
    rw [ProcessorInput.tape, List.getElem?_append_left j.isLt, List.getElem?_eq_getElem j.isLt]
    rfl
  · change (ProcessorInput.tape p n u.2 head inc)[pref.length + a.val]? = some (wordBits r u.2 a)
    rw [payload_at p u.2 head inc (by have := a.isLt; omega)]
    exact ProcessorInput.payload_address ..
  · change (ProcessorInput.tape p n u.2 head inc)[pref.length + (r + t.val)]? = some (head t)
    rw [payload_at p u.2 head inc (by have := t.isLt; omega)]
    exact ProcessorInput.payload_header ..
  · change (ProcessorInput.tape p n u.2 head inc)[pref.length + (r + (4 + (offset r H w port).val))]? =
      some ((cellRef L pref.get (u, .inr (.inr (.inr (.inl port))))).value hdr bits)
    rw [port_value (n := n), payload_at p u.2 head inc (by have := (offset r H w port).isLt; omega),
      ← Nat.add_assoc]
    exact ProcessorInput.payload_incident ..
  · change (ProcessorInput.tape p n u.2 head inc)[pref.length + (r + (4 + (width r H w + pad.val)))]? =
      some false
    rw [ProcessorInput.tape, List.getElem?_append_right (by change pref.length ≤ _; omega),
      Nat.add_sub_cancel_left, List.getElem?_append_right (by rw [ProcessorInput.length_payload]; omega),
      ProcessorInput.length_payload]
    have hp := pad.isLt
    change pad.val < padding p n r H w at hp
    have heq : r + (4 + (width r H w + pad.val)) - (r+4+width r H w) = pad.val := by omega
    rw [heq, List.getElem?_eq_getElem (by simpa [padding] using hp)]
    simp

end PrimedInputRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeAddressLogValues
section
/-!
# Scanning a value during an addressed load

Each saved query bit controls one iteration of the value scan. The loop
restores the query while saving the value for the later log rewind. On a
match, it also saves the result for delivery in its original bit order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

local macro "value_step" : tactic => `(tactic|
  first | refine StackRuns.cons (stepPop _ rfl) ?_
        | refine StackRuns.cons (stepPush _ rfl) ?_)

/-- The matched branch uses five instructions per bit. A miss omits the
push to the result stack and uses four. The final empty test selects the
next record on a miss and starts the log rewind on a match. -/
theorem valueRuns (hit : Bool) (qbits vbits tail : List Bool) (s : Bank)
    (len : qbits.length = vbits.length) :
    StackRuns loadCode ((if hit then 5 else 4) * qbits.length + 1) (.value hit)
      ({s with sq := qbits, vs := vbits ++ tail} : Bank).stacks
      (if hit then .rewind .keys else .record)
      ({s with
          sq := [], vs := tail, q := qbits.reverse ++ s.q, sv := vbits.reverse ++ s.sv,
          so := if hit then vbits.reverse ++ s.so else s.so} : Bank).stacks := by
  induction qbits generalizing s vbits with
  | nil =>
    have hv : vbits = [] := List.length_eq_zero_iff.mp len.symm
    subst vbits
    cases hit <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_nil, Nat.mul_zero,
      Nat.zero_add, List.reverse_nil, List.nil_append] <;> value_step <;> exact .nil ..
  | cons b qs ih =>
    cases vbits with
    | nil => simp at len
    | cons v vs =>
      have hlen : qs.length = vs.length := by simpa using len
      cases hit
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.mul_succ]
        value_step
        value_step
        value_step
        value_step
        simpa [Bank.set, Bank.stacks, List.append_assoc] using
          ih vs {s with q := b :: s.q, sv := v :: s.sv} hlen
      · simp only [↓reduceIte, List.length_cons, Nat.mul_succ]
        value_step
        value_step
        value_step
        value_step
        value_step
        simpa [Bank.set, Bank.stacks, List.append_assoc] using
          ih vs {s with q := b :: s.q, sv := v :: s.sv, so := v :: s.so} hlen

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0128x0
section


-- SOURCE OAI.Computability.VPVNP.ConfigurationCompletion
section
/-!
# Realizable configurations in completions and limits of rescaled arrays

In Corollary 2.5 and Lemma 4.1 of *VP and VNP differ over every field*,
realizability of finite configurations passes to the metric completion.
Corollary 5.2 uses the same closedness to turn failure to realize the
distances of a cube into uniform exclusion over a class of metric spaces.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.RealizableUpToScale

open Filter Set
open scoped Topology

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι]

/-- The coordinatewise closed set of realizable distance matrices on a
fixed finite label set. -/
theorem isClosed : IsClosed {d : ι → ι → ℝ | RealizableUpToScale k d} :=
  IsSeqClosed.isClosed fun x _ hx hlim ↦ RealizableUpToScale.limit x hx
    fun i j ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) j

/-- Realizability of every finite configuration passes from a pseudometric
space to its metric completion. -/
theorem completion {X : Type*} [PseudoMetricSpace X]
    (hX : ∀ y : ι → X, RealizableUpToScale k (fun i j ↦ dist (y i) (y j)))
    (z : ι → UniformSpace.Completion X) :
    RealizableUpToScale k (fun i j ↦ dist (z i) (z j)) := by
  let D (w : ι → UniformSpace.Completion X) := fun i j ↦ dist (w i) (w j)
  have hc : Continuous D := continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply i).dist (continuous_apply j)
  let embed (y : ι → X) : ι → UniformSpace.Completion X := fun i ↦ ↑(y i)
  have hdense : DenseRange embed :=
    DenseRange.piMap (fun _ : ι ↦ UniformSpace.Completion.denseRange_coe (α := X))
  refine hdense.induction_on (p := fun w ↦ RealizableUpToScale k (D w)) z
    (isClosed.preimage hc) ?_
  intro y
  simpa only [D, embed, UniformSpace.Completion.dist_eq] using hX y

/-- A class of spaces whose finite configurations are realizable uniformly
excludes any distance matrix which fails realizability, allowing arbitrary
positive rescalings of the marked configurations. -/
theorem notMem_closure_markedDistances {κ : Type*} (X : κ → Type*)
    [∀ j, PseudoMetricSpace (X j)]
    (hX : ∀ (j : κ) (y : ι → X j), RealizableUpToScale k (fun a b ↦ dist (y a) (y b)))
    {d : ι → ι → ℝ} (hd : ¬ RealizableUpToScale k d) :
    d ∉ closure (VPVNP.Grassmann.markedDistances X ι) := by
  intro hm
  apply hd
  refine closure_minimal (t := {D : ι → ι → ℝ | RealizableUpToScale k D}) ?_ isClosed hm
  rintro _ ⟨j, scale, hscale, y, rfl⟩
  exact (hX j y).smul hscale

end WireTensor.RealizableUpToScale

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralTangent
section
/-!
# Rescaling at a basepoint of a wire metric space

Lemma 4.1 passes to a simultaneous limit of rescaled configurations. An
ultrafilter tending to infinity takes that limit for all bounded marked
sequences at once. Its pseudometric retains every finite configuration when
the cone of spectral configurations is closed. Fractional points can be
chosen term by term.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Filter Set Topology

variable {X : Type*} [PseudoMetricSpace X]

/-- The rescaling factors at the successive terms of a marked sequence. -/
def tangentScale (n : ℕ) : ℝ := n + 1

theorem tangentScale_pos (n : ℕ) : 0 < tangentScale n := by unfold tangentScale; positivity

/-- The filter used for simultaneous convergence of all marked distances. -/
noncomputable def tangentFilter : Ultrafilter ℕ := Ultrafilter.of atTop

theorem tangentFilter_le_atTop : (tangentFilter : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

/-- Sequences at uniformly bounded rescaled distance from the basepoint. -/
structure Tangent (o : X) where
  /-- Sequence of marked points whose rescaled distances to the basepoint have a common upper
  bound. -/
  point : ℕ → X
  bounded : ∃ C : ℝ, ∀ n, tangentScale n * dist o (point n) ≤ C

variable {o : X}

private theorem bounded_pair (a b : Tangent o) :
    ∃ C : ℝ, ∀ n, tangentScale n * dist (a.point n) (b.point n) ≤ C := by
  obtain ⟨A, hA⟩ := a.bounded
  obtain ⟨B, hB⟩ := b.bounded
  refine ⟨A+B, fun n ↦ ?_⟩
  have ht := mul_le_mul_of_nonneg_left (dist_triangle (a.point n) o (b.point n))
    (tangentScale_pos n).le
  rw [dist_comm (a.point n) o, mul_add] at ht
  exact ht.trans (add_le_add (hA n) (hB n))

noncomputable def tangentDist (a b : Tangent o) : ℝ :=
  limUnder tangentFilter (fun n ↦ tangentScale n * dist (a.point n) (b.point n))

theorem tangentDist_tendsto (a b : Tangent o) :
    Tendsto (fun n ↦ tangentScale n * dist (a.point n) (b.point n)) tangentFilter
      (𝓝 (tangentDist a b)) := by
  obtain ⟨C, hC⟩ := bounded_pair a b
  let d (n : ℕ) := tangentScale n * dist (a.point n) (b.point n)
  have hI : Icc (0 : ℝ) C ∈ tangentFilter.map d := by
    change ∀ᶠ n : ℕ in (tangentFilter : Filter ℕ), d n ∈ Icc 0 C
    exact Eventually.of_forall fun n ↦ ⟨mul_nonneg (tangentScale_pos n).le dist_nonneg, hC n⟩
  obtain ⟨v, _, hv⟩ := isCompact_Icc.ultrafilter_le_nhds' (tangentFilter.map d) hI
  exact tendsto_nhds_limUnder ⟨v, hv⟩

noncomputable instance (o : X) : PseudoMetricSpace (Tangent o) where
  dist := tangentDist
  dist_self a := (tendsto_nhds_unique (tangentDist_tendsto a a) (by simp))
  dist_comm a b := by simp only [tangentDist, dist_comm (a.point _) (b.point _)]
  dist_triangle a b c := le_of_tendsto_of_tendsto (tangentDist_tendsto a c)
    ((tangentDist_tendsto a b).add (tangentDist_tendsto b c)) <| Eventually.of_forall fun n ↦ by
      simpa only [Pi.add_apply, ← mul_add] using
        mul_le_mul_of_nonneg_left (dist_triangle (a.point n) (b.point n) (c.point n))
          (tangentScale_pos n).le

/-- Rescaled distances converge to the distance in the tangent pseudometric. -/
theorem tangent_dist_tendsto (a b : Tangent o) :
    Tendsto (fun n ↦ tangentScale n * dist (a.point n) (b.point n)) tangentFilter (𝓝 (dist a b)) :=
  tangentDist_tendsto a b

theorem tangent_dist_eq_of_tendsto {a b : Tangent o} {v : ℝ}
    (h : Tendsto (fun n ↦ tangentScale n * dist (a.point n) (b.point n)) atTop (𝓝 v)) :
    dist a b = v :=
  tendsto_nhds_unique (tangent_dist_tendsto a b) (h.mono_left tangentFilter_le_atTop)

/-- A geodesic fraction can be taken independently at each term. -/
theorem tangent_hasFractions (hf : HasFractions X) (o : X) : HasFractions (Tangent o) := by
  intro a b t ht ht'
  choose p hp using fun n ↦ hf (a.point n) (b.point n) t ht ht'
  obtain ⟨A, hA⟩ := a.bounded
  obtain ⟨C, hC⟩ := bounded_pair a b
  have hbounded (n : ℕ) : tangentScale n * dist o (p n) ≤ A + t*C := by
    have htri := mul_le_mul_of_nonneg_left (dist_triangle o (a.point n) (p n)) (tangentScale_pos n).le
    rw [mul_add, (hp n).1, mul_left_comm] at htri
    exact htri.trans (add_le_add (hA n) (mul_le_mul_of_nonneg_left (hC n) ht))
  let q : Tangent o := ⟨p, A+t*C, hbounded⟩
  refine ⟨q, ?_, ?_⟩
  · apply tendsto_nhds_unique (tangent_dist_tendsto a q)
    exact ((tangent_dist_tendsto a b).const_mul t).congr fun n ↦ by simp [q, (hp n).1, mul_left_comm]
  · apply tendsto_nhds_unique (tangent_dist_tendsto q b)
    exact ((tangent_dist_tendsto a b).const_mul (1-t)).congr fun n ↦ by simp [q, (hp n).2, mul_left_comm]

/-- Finite configurations pass to the tangent space by closedness of each
realizable cone. The common positive scale absorbs the rescaling factor. -/
theorem tangent_realizableConfigurations {k : Type*} [Field k]
    (h : RealizableConfigurations k X) (o : X) : RealizableConfigurations k (Tangent o) := by
  intro n p
  apply (WireTensor.RealizableUpToScale.isClosed (k := k) (ι := Fin n)).mem_of_tendsto (f := fun i a b ↦
    tangentScale i * dist ((p a).point i) ((p b).point i)) (b := (tangentFilter : Filter ℕ))
  · exact tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ tangent_dist_tendsto _ _
  · exact Eventually.of_forall fun i ↦ (h n (fun a ↦ (p a).point i)).smul (tangentScale_pos i)

end WireGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralTangentRay
section
/-!
# Rays in the rescaled tangent space

The rescaling of three geodesic segments in Lemma 4.1 produces rays. For
each pair with common origin their equal-parameter distance is exactly
linear, with slope the infimum of the original positive-parameter ratios.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Filter Set Topology

variable {X : Type*} [MetricSpace X]

/-- A constant-speed geodesic on the unit interval, represented by a total
function on the real line for the coordinate sector constructions. -/
structure RadialSegment (o x : X) where
  /-- Parametrized path that runs at constant speed from the basepoint at zero to its endpoint
  at one. -/
  path : ℝ → X
  start : path 0 = o
  finish : path 1 = x
  speed : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
    dist (path r) (path s) = dist o x * |r-s|

theorem exists_radialSegment (hf : HasFractions X) (hT : FractionTransport X) (o x : X) :
    Nonempty (RadialSegment o x) := by
  obtain ⟨g, hg0, hg1, hg⟩ := SpectralGeometry.exists_constantSpeedSegment
    (fun a b t ↦ by
      obtain ⟨z, hz⟩ := hf a b t t.property.1 t.property.2
      exact ⟨z, hz, fun w hw ↦ atFraction_unique hT t.property.1 t.property.2 hw hz⟩) o x
  let p (t : ℝ) := if h : t ∈ Icc (0 : ℝ) 1 then g ⟨t,h⟩ else o
  refine ⟨⟨p, ?_, ?_, ?_⟩⟩
  · simpa [p] using hg0
  · simpa [p] using hg1
  · intro r hr s hs
    simpa only [p, dite_eq_left hr, dite_eq_left hs, mul_comm] using hg ⟨r,hr⟩ ⟨s,hs⟩

variable {o x y : X}

theorem RadialSegment.origin_dist (a : RadialSegment o x) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    dist o (a.path r) = r * dist o x := by
  simpa only [zero_sub, abs_neg, abs_of_nonneg hr.1, a.start, mul_comm] using a.speed 0 (by simp) r hr

private theorem RadialSegment.fraction (a : RadialSegment o x) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : 0 < t) (ht' : t ≤ 1) : AtFraction o (a.path t) (s/t) (a.path s) := by
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs, hst.trans ht'⟩
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.le, ht'⟩
  constructor
  · rw [a.origin_dist _ hs', a.origin_dist _ htI]
    field_simp
  · rw [a.speed s hs' t htI, a.origin_dist _ htI, abs_of_nonpos (sub_nonpos.mpr hst)]
    field_simp
    ring

theorem radial_ratio_mono (hT : FractionTransport X) (a : RadialSegment o x) (b : RadialSegment o y) :
    MonotoneOn (fun t ↦ dist (a.path t) (b.path t) / t) (Ioc 0 1) := by
  intro s hs t ht hst
  have h := hT (div_nonneg hs.1.le ht.1.le) ((div_le_one ht.1).mpr hst)
    (a.fraction hs.1.le hst ht.1 ht.2) (b.fraction hs.1.le hst ht.1 ht.2)
  rw [dist_self, mul_zero, zero_add] at h
  apply (div_le_iff₀ hs.1).mpr
  convert h using 1
  ring

/-- The speed of separation in the tangent cone. -/
noncomputable def radialSlope (a : RadialSegment o x) (b : RadialSegment o y) : ℝ :=
  sInf ((fun t ↦ dist (a.path t) (b.path t)/t) '' Ioc 0 1)

theorem radialSlope_le_ratio (a : RadialSegment o x) (b : RadialSegment o y) {t : ℝ} (ht : t ∈ Ioc 0 1) :
    radialSlope a b ≤ dist (a.path t) (b.path t)/t := by
  apply csInf_le _ (mem_image_of_mem _ ht)
  exact ⟨0, fun _ ⟨s, hs, h⟩ ↦ h ▸ div_nonneg dist_nonneg hs.1.le⟩

theorem radialSlope_le_dist (a : RadialSegment o x) (b : RadialSegment o y) :
    radialSlope a b ≤ dist x y := by
  simpa only [a.finish, b.finish, div_one] using
    radialSlope_le_ratio a b (t := 1) ⟨zero_lt_one, le_rfl⟩

noncomputable def rayValue (a : RadialSegment o x) (r : ℝ) (n : ℕ) : X :=
  if r / tangentScale n ∈ Icc 0 1 then a.path (r / tangentScale n) else o

/-- Rescaling a segment produces a ray defined at every nonnegative time. -/
noncomputable def tangentRay (a : RadialSegment o x) (r : ℝ) : Tangent o := by
  refine ⟨rayValue a r, max 0 r * dist o x, fun n ↦ ?_⟩
  unfold rayValue
  split_ifs with ht
  · rw [a.origin_dist _ ht, ← mul_assoc, mul_div_cancel₀ r (tangentScale_pos n).ne']
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  · simp only [dist_self, mul_zero]
    exact mul_nonneg (le_max_left _ _) dist_nonneg

private theorem parameter_eventually (r : ℝ) (hr : 0 ≤ r) :
    ∀ᶠ n : ℕ in atTop, r / tangentScale n ∈ Icc 0 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop r] with n hn
  exact ⟨div_nonneg hr (tangentScale_pos n).le, (div_le_one (tangentScale_pos n)).mpr
    (by unfold tangentScale; linarith)⟩

/-- The ray inherits the speed of its original segment. -/
theorem tangentRay_speed (a : RadialSegment o x) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (tangentRay a r) (tangentRay a s) = dist o x * |r-s| := by
  apply tangent_dist_eq_of_tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [parameter_eventually r hr, parameter_eventually s hs] with n hnr hns
  change _ = tangentScale n * dist (rayValue a r n) (rayValue a s n)
  rw [rayValue, rayValue, ite_eq_left hnr, ite_eq_left hns, a.speed _ hnr _ hns,
    ← sub_div, abs_div, abs_of_pos (tangentScale_pos n)]
  field_simp [(tangentScale_pos n).ne']

/-- The distance between two rays at time `r` is exactly `r` times their
common infinitesimal separation. -/
theorem tangentRay_cross (hT : FractionTransport X) (a : RadialSegment o x) (b : RadialSegment o y)
    {r : ℝ} (hr : 0 ≤ r) : dist (tangentRay a r) (tangentRay b r) = radialSlope a b * r := by
  rcases eq_or_lt_of_le hr with rfl | hr
  · apply tangent_dist_eq_of_tendsto
    simp [tangentRay, rayValue, a.start, b.start]
  let d := dist (tangentRay a r) (tangentRay b r)
  have hd := tangent_dist_tendsto (tangentRay a r) (tangentRay b r)
  let q := fun t ↦ dist (a.path t) (b.path t)/t
  have heq : ∀ᶠ n : ℕ in (tangentFilter : Filter ℕ),
      tangentScale n * dist ((tangentRay a r).point n) ((tangentRay b r).point n) =
      r * q (r / tangentScale n) := by
    filter_upwards [tangentFilter_le_atTop (parameter_eventually r hr.le)] with n ht
    simp only [tangentRay, rayValue, ite_eq_left ht, q]
    field_simp [hr.ne']
  have hlim : Tendsto (fun n ↦ r * q (r / tangentScale n)) tangentFilter (𝓝 d) := hd.congr' heq
  apply le_antisymm
  · rw [← div_le_iff₀ hr]
    apply le_csInf (image_nonempty.mpr (nonempty_Ioc.mpr zero_lt_one))
    rintro _ ⟨t, ht, rfl⟩
    apply (div_le_iff₀ hr).mpr
    apply le_of_tendsto hlim
    have htend : ∀ᶠ n : ℕ in atTop, r / tangentScale n ≤ t := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (r / t)] with n hn
      apply (div_le_iff₀ (tangentScale_pos n)).mpr
      have := (div_le_iff₀ ht.1).mp hn
      unfold tangentScale
      nlinarith only [this, ht.1.le]
    filter_upwards [tangentFilter_le_atTop htend, tangentFilter_le_atTop (parameter_eventually r hr.le)]
      with n hn hi
    exact (mul_le_mul_of_nonneg_left (radial_ratio_mono hT a b ⟨div_pos hr (tangentScale_pos n), hi.2⟩ ht hn)
      hr.le).trans_eq (mul_comm _ _)
  · rw [mul_comm]
    apply ge_of_tendsto hlim
    filter_upwards [tangentFilter_le_atTop (parameter_eventually r hr.le)] with n hn
    exact mul_le_mul_of_nonneg_left (radialSlope_le_ratio a b ⟨div_pos hr (tangentScale_pos n), hn.2⟩) hr.le

end WireGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralOppositeRays
section
/-! # Opposite rays in the spectral tangent space

At a midpoint the rays toward the two original endpoints separate at twice
the speed of either ray. Applying the triangle inequality to points arbitrarily
far along those rays gives the quadratic comparison of Lemma 4.1.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set

variable {X : Type*} [MetricSpace X] {x y o : X}

/-- Equal-parameter points on the two halves of a segment have exactly the
sum of their distances from the midpoint. -/
theorem opposite_segment_distance (ho : AtFraction x y (1 / 2) o)
    (a : RadialSegment o x) (b : RadialSegment o y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (a.path t) (b.path t) = 2 * t * dist o x := by
  have hx := ho.1
  rw [dist_comm x o] at hx
  have hxy : dist x y = 2 * dist o x := by linarith only [hx]
  have hy : dist o y = dist o x := by linarith only [ho.2, hx]
  have hxa := a.speed 1 (by simp) t ht
  have hby := b.speed t ht 1 (by simp)
  have hao := a.speed t ht 0 (by simp)
  have hob := b.speed 0 (by simp) t ht
  rw [a.finish, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hxa
  rw [b.finish, hy, abs_of_nonpos (sub_nonpos.mpr ht.2)] at hby
  rw [a.start, sub_zero, abs_of_nonneg ht.1] at hao
  rw [b.start, hy, zero_sub, abs_neg, abs_of_nonneg ht.1] at hob
  have hu := dist_triangle (a.path t) o (b.path t)
  have hl := (dist_triangle x (a.path t) y).trans
    (add_le_add (le_rfl (a := dist x (a.path t))) (dist_triangle (a.path t) (b.path t) y))
  rw [hxa, hby, hxy] at hl
  rw [hao, hob] at hu
  linarith only [hl, hu]

/-- Opposite directions at a midpoint attain the full separation speed. -/
theorem radialSlope_opposite (ho : AtFraction x y (1 / 2) o)
    (a : RadialSegment o x) (b : RadialSegment o y) : radialSlope a b = 2 * dist o x := by
  have hratio (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      dist (a.path t) (b.path t) / t = 2 * dist o x := by
    rw [opposite_segment_distance ho a b ⟨ht.1.le, ht.2⟩]
    field_simp [ht.1.ne']
  apply le_antisymm
  · exact (radialSlope_le_ratio a b (t := 1) ⟨zero_lt_one, le_rfl⟩).trans_eq
      (hratio 1 ⟨zero_lt_one, le_rfl⟩)
  · apply le_csInf (image_nonempty.mpr (nonempty_Ioc.mpr zero_lt_one))
    rintro _ ⟨t, ht, rfl⟩
    exact (hratio t ht).ge

/-- Opposite rays in the tangent space have linear separation at every
nonnegative parameter, including parameters beyond the original endpoints. -/
theorem tangentRay_opposite (hT : FractionTransport X) (ho : AtFraction x y (1 / 2) o)
    (a : RadialSegment o x) (b : RadialSegment o y) {t : ℝ} (ht : 0 ≤ t) :
    dist (tangentRay a t) (tangentRay b t) = 2 * t * dist o x := by
  rw [tangentRay_cross hT a b ht, radialSlope_opposite ho a b]
  ring

/-- If the two distances to the opposite rays obey the Euclidean quadratic
formula, the triangle inequality at arbitrarily large parameters bounds the
sum of the two squared distances at unit parameter. -/
theorem opposite_ray_quadratic_bound {A B α β : ℝ} (hA : 0 ≤ A) (a b : ℝ → ℝ)
    (htri : ∀ t, 0 ≤ t → 2 * t * A ≤ a t + b t)
    (ha : ∀ t, 0 ≤ t → a t ^ 2 = t ^ 2 * A ^ 2 + B ^ 2 + t * (α ^ 2 - A ^ 2 - B ^ 2))
    (hb : ∀ t, 0 ≤ t → b t ^ 2 = t ^ 2 * A ^ 2 + B ^ 2 + t * (β ^ 2 - A ^ 2 - B ^ 2)) :
    2 * (A ^ 2 + B ^ 2) ≤ α ^ 2 + β ^ 2 := by
  by_contra! h
  let gap := 2 * (A ^ 2 + B ^ 2) - (α ^ 2 + β ^ 2)
  have hgap : 0 < gap := sub_pos.mpr h
  let t := (2 * B ^ 2 + 1) / gap
  have ht : 0 ≤ t := div_nonneg (by positivity) hgap.le
  have hmul : t * gap = 2 * B ^ 2 + 1 := div_mul_cancel₀ _ hgap.ne'
  have hsq := (sq_le_sq₀ (mul_nonneg (mul_nonneg (by norm_num) ht) hA)
    ((mul_nonneg (mul_nonneg (by norm_num) ht) hA).trans (htri t ht))).mpr (htri t ht)
  dsimp only [gap] at hmul
  nlinarith only [hsq, sq_nonneg (a t - b t), ha t ht, hb t ht, hmul]

end WireGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.TangentRatio
section
/-! # The radial slope and its equality case

The proof of Lemma 4.1 of *VP and VNP differ over every field* compares
the endpoint distance with the right limit of the equal-parameter ratios.
Equality forces the original segments to have the same equal-parameter
distances as their tangent rays.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set Filter
open scoped Topology

variable {X : Type*} [MetricSpace X] {o x y : X}

theorem radialSlope_nonneg (a : RadialSegment o x) (b : RadialSegment o y) : 0 ≤ radialSlope a b := by
  refine le_csInf ((nonempty_Ioc.mpr (zero_lt_one : (0 : ℝ) < 1)).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact div_nonneg dist_nonneg ht.1.le

/-- The radial ratios converge from the right at zero to their infimum. -/
theorem radialRatio_tendsto (hT : FractionTransport X)
    (a : RadialSegment o x) (b : RadialSegment o y) :
    Tendsto (fun t ↦ dist (a.path t) (b.path t) / t) (𝓝[>] (0 : ℝ)) (𝓝 (radialSlope a b)) := by
  refine tendsto_order.mpr ⟨fun l hl => ?_, fun u hu => ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact hl.trans_le (radialSlope_le_ratio a b ⟨ht.1, ht.2.le⟩)
  · obtain ⟨_, ⟨t, ht, rfl⟩, htu⟩ := exists_lt_of_csInf_lt
      ((nonempty_Ioc.mpr (zero_lt_one : (0 : ℝ) < 1)).image _) hu
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact (radial_ratio_mono hT a b ⟨hs.1, hs.2.le.trans ht.2⟩ ht hs.2.le).trans_lt htu

/-- The distance between endpoints attains the radial slope exactly when the
equal-parameter distance between the two original segments grows linearly. -/
theorem radialSlope_eq_endpoint (hT : FractionTransport X)
    (a : RadialSegment o x) (b : RadialSegment o y) :
    radialSlope a b = dist x y ↔
      ∀ t ∈ Icc (0 : ℝ) 1, dist (a.path t) (b.path t) = radialSlope a b * t := by
  constructor
  · intro heq t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · simp [a.start, b.start]
    · apply (div_eq_iff hpos.ne').mp
      apply le_antisymm _ (radialSlope_le_ratio a b ⟨hpos, ht.2⟩)
      have h := radial_ratio_mono hT a b ⟨hpos, ht.2⟩ (show (1 : ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one, le_rfl⟩) ht.2
      simpa [heq, a.finish, b.finish] using h
  · intro heq
    simpa [a.finish, b.finish] using (heq 1 ⟨zero_le_one, le_rfl⟩).symm

end WireGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMValidatorSuccessor
section
/-!
# Reading both successor fields at a site

The two eight-word fields occupy the first `16*w` incident bits in Lemma 10.1.
On an internal edge the site parses and checks the candidate successor. On a
missing edge it checks the zero clamp. The initial site supplies its own start
state, and the terminal site has no target cut. The same fields supply the
two records used in the predecessor check after sorting.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory RAMLayout RAMSerialization

variable {d e w : ℕ}

/-- Read the contiguous field at base address `8*w*dir`. -/
def successorField (w : ℕ) (raw : ℕ → Bool) (dir : Fin 2) : Fin (8 * w) → Bool :=
  fun j ↦ raw (8 * w * dir.val + j.val)

def zeroPrefix {n : ℕ} (b : Fin n → Bool) : (k : ℕ) → k ≤ n → Bool × ℕ
  | 0, _ => (true, 1)
  | k+1, hk =>
    if b ⟨k, hk⟩ then (false, 6)
    else
      let next := zeroPrefix b k (by omega)
      (next.1, 6 + next.2)

private theorem zeroPrefix_spec {n : ℕ} (b : Fin n → Bool) (k : ℕ) (hk : k ≤ n) :
    (zeroPrefix b k hk).1 = true ↔ ∀ i : Fin n, i.val < k → b i = false := by
  induction k with
  | zero => simp [zeroPrefix]
  | succ k ih =>
    cases h : b ⟨k, hk⟩ with
    | true =>
      simp only [zeroPrefix, h, ↓reduceIte, Bool.false_eq_true, false_iff]
      exact fun hall ↦ Bool.noConfusion (h.symm.trans (hall ⟨k, hk⟩ (by simp)))
    | false =>
      simp only [zeroPrefix, h, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro hall i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | hi
        · exact hall i hi
        · exact (Fin.ext hi : i = ⟨k, hk⟩) ▸ h
      · exact fun hall i hi ↦ hall i (Nat.lt_succ_of_lt hi)

private theorem zeroPrefix_all {n : ℕ} (b : Fin n → Bool) :
    (zeroPrefix b n le_rfl).1 = true ↔ b = fun _ ↦ false := by
  rw [zeroPrefix_spec]
  exact ⟨fun h ↦ funext fun i ↦ h i i.isLt, fun h i _ ↦ congrFun h i⟩

private theorem zeroPrefix_steps {n : ℕ} (b : Fin n → Bool) (k : ℕ) (hk : k ≤ n) :
    (zeroPrefix b k hk).2 ≤ 6 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := ih (by omega)
    rw [zeroPrefix]
    split <;> dsimp <;> omega

structure EdgeRead (w cap : ℕ) where
  value : Option (Successor w cap)
  valid : Bool
  steps : ℕ

/-- Computing the base costs two multiplications. Each decoder bit read adds
the base to its within-field offset. In the zero test this addition is already
included in the six operations per iteration (test, decrement, address, load,
branch on bit, loop branch). The four fixed operations cover base setup,
dispatch and return. -/
def readEdge {cap : ℕ} (hw : 2 ≤ w) (hc : cap < 2 ^ w) (raw : ℕ → Bool)
    (dir : Fin 2) (present : Bool) : EdgeRead w cap :=
  let bits := successorField w raw dir
  if present then
    let decoded := scanSuccessor hw hc bits
    ⟨some decoded.1.1, decoded.1.2, decoded.2 + 8 * w + 4⟩
  else
    let check := zeroPrefix bits (8 * w) le_rfl
    ⟨none, check.1, check.2 + 4⟩

private theorem readEdge_cost {cap : ℕ} (hw : 2 ≤ w) (hc : cap < 2 ^ w)
    (raw : ℕ → Bool) (dir : Fin 2) (present : Bool) :
    (readEdge hw hc raw dir present).steps ≤ 236 * (w+1) := by
  cases present
  · have := zeroPrefix_steps (successorField w raw dir) _ le_rfl
    simp only [readEdge, Bool.false_eq_true, ↓reduceIte]
    omega
  · have := scanSuccessor_cost hw hc (successorField w raw dir)
    simp only [readEdge, ↓reduceIte]
    omega

def successorCut {cap : ℕ} (s : Successor w cap) : Cut w :=
  ⟨s.cost.val, s.state⟩

def successorRecord {cap : ℕ} (s : Successor w cap) : Option (Record (Word w)) :=
  s.lastRecord.map WordRecord.record

/-- The parts of the successor fields needed before and after the local sort. -/
structure SiteSuccessors (w : ℕ) where
  /-- Incoming cumulative cost and persistent state for the site, using the prescribed initial
  cut at the first site. -/
  input : Cut w
  /-- Outgoing successor cut when the site has a following processor in the chain. -/
  output : Option (Cut w)
  /-- Predecessor's final record recovered from the incoming successor field for the boundary
  check. -/
  received : Option (Record (Word w))
  /-- Final record carried by the site's outgoing successor field and checked against its local
  record sequence. -/
  sent : Option (Record (Word w))
  /-- Whether both successor fields pass their decoding checks, including the zero clamp where
  an edge is absent. -/
  valid : Bool

/-- Check both fields even on malformed input. The fixed allowance covers
site endpoint tests, copies of the selected cut and record registers, and
combining the two success flags. -/
def scanSuccessors (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (initial : Word w) (v : Fin (2^d))
    (raw : ℕ → Bool) : SiteSuccessors w × ℕ :=
  let inc := readEdge hw hc raw 1 (decide (0 < v.val))
  let out := readEdge hw hc raw 0 (decide (v.val + 1 < 2^d))
  (⟨(inc.value.map successorCut).getD ⟨0, some initial⟩, out.value.map successorCut,
    inc.value.bind successorRecord, out.value.bind successorRecord, out.valid && inc.valid⟩,
    inc.steps + out.steps + 32)

/-- A uniform bound on raw incident arrays, including nonzero end fields
and unrecognized tags. -/
theorem scanSuccessors_cost (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (initial : Word w)
    (v : Fin (2^d)) (raw : ℕ → Bool) :
    (scanSuccessors hw hc initial v raw).2 ≤ 512 * (w+1) := by
  simp only [scanSuccessors]
  have := readEdge_cost hw hc raw 1 (decide (0 < v.val))
  have := readEdge_cost hw hc raw 0 (decide (v.val + 1 < 2^d))
  omega

/-- The first conjunct of the outgoing encoding check. -/
def SuccessorSendOK (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (a : SendArrays d (2^e) w)
    (v : Fin (2^d)) : Prop :=
  if h : v.val + 1 < 2^d then
    a.1 ⟨v.val, by omega⟩ = (messageBits hw hc (parseMessages hw hc a)).1 ⟨v.val, by omega⟩
  else True

/-- The first conjunct of the incoming encoding check. -/
def SuccessorReceiveOK (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (a : SendArrays d (2^e) w)
    (v : Fin (2^d)) : Prop :=
  if h : 0 < v.val then
    a.1 ⟨v.val - 1, by have := v.isLt; omega⟩ =
      (messageBits hw hc (parseMessages hw hc a)).1 ⟨v.val - 1, by have := v.isLt; omega⟩
  else True

private theorem successorField_at (raw : ℕ → Bool) (a : SendArrays d (2^e) w)
    (v : Fin (2^d)) (hraw : ∀ slot, raw (offset d (2^e) w slot).val =
      (incidentEquiv d (2^e) w a).val (v, slot)) (dir : Fin 2) (j : Fin (8*w)) :
    successorField w raw dir j = (incidentEquiv d (2^e) w a).val (v, .inl (dir, j)) := by
  simpa [successorField, offset_successor] using hraw (.inl (dir, j))

private theorem send_read_spec (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w)
    (a : SendArrays d (2^e) w) (v : Fin (2^d)) (raw : ℕ → Bool)
    (hraw : ∀ slot, raw (offset d (2^e) w slot).val = (incidentEquiv d (2^e) w a).val (v,slot)) :
    let out := readEdge hw hc raw 0 (decide (v.val + 1 < 2^d))
    (out.value = if h : v.val + 1 < 2^d then some ((parseMessages hw hc a).1 ⟨v.val, by omega⟩)
      else none) ∧ (out.valid = true ↔ SuccessorSendOK hw hc a v) := by
  by_cases hv : v.val + 1 < 2^d
  · let edge : Fin (2^d-1) := ⟨v.val, by omega⟩
    have he : successorField w raw 0 = a.1 edge := funext fun j ↦
      (successorField_at raw a v hraw 0 j).trans (incident_send a (.inl (edge, j)))
    simp only [hv, decide_true, readEdge, ↓reduceIte, ↓reduceDIte, he, scanSuccessor_value,
      scanSuccessor_valid, SuccessorSendOK]
    exact ⟨rfl, Iff.rfl⟩
  · have he : successorField w raw 0 = fun _ ↦ false := funext fun j ↦
      (successorField_at raw a v hraw 0 j).trans (incident_clamp a _ (peer_send_end v (by
        have := v.isLt; omega) j))
    simp [hv, readEdge, he, zeroPrefix_all, SuccessorSendOK]

private theorem receive_read_spec (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w)
    (a : SendArrays d (2^e) w) (v : Fin (2^d)) (raw : ℕ → Bool)
    (hraw : ∀ slot, raw (offset d (2^e) w slot).val = (incidentEquiv d (2^e) w a).val (v,slot)) :
    let inc := readEdge hw hc raw 1 (decide (0 < v.val))
    (inc.value = if h : 0 < v.val then
      some ((parseMessages hw hc a).1 ⟨v.val-1, by have := v.isLt; omega⟩) else none) ∧
      (inc.valid = true ↔ SuccessorReceiveOK hw hc a v) := by
  by_cases hv : 0 < v.val
  · let edge : Fin (2^d-1) := ⟨v.val-1, by have := v.isLt; omega⟩
    have he : successorField w raw 1 = a.1 edge := funext fun j ↦
      (successorField_at raw a v hraw 1 j).trans (incident_receive_successor a v hv j)
    simp only [hv, decide_true, readEdge, ↓reduceIte, ↓reduceDIte, he, scanSuccessor_value,
      scanSuccessor_valid, SuccessorReceiveOK]
    exact ⟨rfl, Iff.rfl⟩
  · have he : successorField w raw 1 = fun _ ↦ false := funext fun j ↦
      (successorField_at raw a v hraw 1 j).trans (incident_clamp a _ (peer_receive_start v (by omega) j))
    simp [hv, readEdge, he, zeroPrefix_all, SuccessorReceiveOK]

/-- Match both cut registers, both record registers and the validity flag
to the typed site validator on its incident shared-bit assignment. -/
structure SiteSuccessors.Spec (s : SiteSuccessors w) (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w)
    (initial : Word w) (v : Fin (2^d)) (a : SendArrays d (2^e) w) : Prop where
  input_eq : s.input = inputCut ⟨0, some initial⟩ (unpackMessages (parseMessages hw hc a)).chain v
  output_eq : s.output = outputCut (unpackMessages (parseMessages hw hc a)).chain v
  received_eq : s.received = RAMBoundary.receive (unpackMessages (parseMessages hw hc a)).memory.lastRecords v
  sent_eq : s.sent = RAMBoundary.outgoing (unpackMessages (parseMessages hw hc a)).memory.lastRecords v
  valid_iff : s.valid = true ↔ SuccessorSendOK hw hc a v ∧ SuccessorReceiveOK hw hc a v

theorem scanSuccessors_spec (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (initial : Word w)
    (v : Fin (2^d)) (raw : ℕ → Bool) (a : SendArrays d (2^e) w)
    (hraw : ∀ slot, raw (offset d (2^e) w slot).val = (incidentEquiv d (2^e) w a).val (v,slot)) :
    (scanSuccessors hw hc initial v raw).1.Spec hw hc initial v a := by
  obtain ⟨hout, hvalidOut⟩ := send_read_spec hw hc a v raw hraw
  obtain ⟨hin, hvalidIn⟩ := receive_read_spec hw hc a v raw hraw
  constructor
  · simp only [scanSuccessors, hin, inputCut]
    by_cases hv : 0 < v.val
    · simp [hv, Nat.ne_of_gt hv, successorCut, unpackMessages]
    · simp [show v.val = 0 by omega]
  · simp only [scanSuccessors, hout, outputCut]
    split <;> rfl
  · simp only [scanSuccessors, hin]
    rcases v with ⟨i, hi⟩
    cases i <;> rfl
  · simp only [scanSuccessors, hout, RAMBoundary.outgoing]
    split <;> rfl
  · simp only [scanSuccessors, Bool.and_eq_true, hvalidOut, hvalidIn]

end BurstRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortIncident
section
/-!
# Linear addressing of a site's incident fields

The word validator sees a contiguous bit array. Restricting the sender
arrays to a site uses the physical port offsets, including clamped ports.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- Extend the finite local bit array by zero at unused addresses. -/
def readIncident {n : ℕ} (inc : Fin n → Bool) (a : ℕ) : Bool :=
  if h : a < n then inc ⟨a, h⟩ else false

@[simp] theorem readIncident_at {n : ℕ} (inc : Fin n → Bool) (i : Fin n) :
    readIncident inc i.val = inc i := by simp [readIncident, i.isLt]

end RAMSort

namespace BurstRAM

open RAMLayout RAMSort

variable {d e w : ℕ}

/-- Read the bit at a site’s linear incident address from its shared sender arrays, returning
false beyond the incident layout. -/
def sortIncident (b : SendArrays d (2^e) w) (v : Fin (2^d)) (a : ℕ) : Bool :=
  readIncident (fun j ↦ (incidentEquiv d (2^e) w b).val (v, (offset d (2^e) w).symm j)) a

@[simp] theorem sortIncident_offset (b : SendArrays d (2^e) w) (v : Fin (2^d))
    (slot : RAMLayout.Slot d (2^e) w) :
    sortIncident b v (offset d (2^e) w slot).val = (incidentEquiv d (2^e) w b).val (v, slot) := by
  simp [sortIncident]

theorem record_width (e : ℕ) : 2^(2+e) = 4*2^e := by rw [Nat.pow_add]

end BurstRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortScanMessages
section
/-!
# Costed sorting replay on the validator's physical messages

The linear-address scan inspects the exact incident bit intervals allocated
to the site's own sort sends and to its partner's sends. Its acceptance
therefore checks canonicality of both physical fields and exactly the typed
send constraints. Its output recovers the typed validator's sorted block.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMLayout RAMSerialization RAMMemory RAMSort

variable {d e w : ℕ}

abbrev layers (e d : ℕ) := phases ((2+e)+d) ((2+e)+d) le_rfl

private def physicalLayer (s : Stage ((2+e)+d)) (hs : 2+e ≤ s.stride) :=
  (crossStageEquiv (2+e) d).symm ⟨s, hs⟩

private theorem rawSlice (b : SendArrays d (2^e) w) (v : Fin (2^d)) (s : Stage ((2+e)+d))
    (hs : 2+e ≤ s.stride) (dir : Fin 2) (i : Fin (2^(2+e))) :
    (fun bit : Fin (5*w) ↦ sortIncident b v
      ((fieldStart (2+e) w s.phase s.stride dir i.val).eval + bit.val)) =
      recordSlice (2^e) w
        (b.2 (physicalLayer s hs) (if dir = 0 then v else (physicalLayer s hs).partner v))
        (recordPosition e i) := by
  funext bit
  rw [fieldStart_physical (record_width e) s hs dir i bit, sortIncident_offset]
  have hv : dir.val = 0 ∨ dir.val = 1 := by have := dir.isLt; omega
  rcases hv with he | he
  · obtain rfl : dir = 0 := Fin.ext he
    simp only [ite_true]
    exact incident_send b (.inr (physicalLayer s hs, v, _))
  · obtain rfl : dir = 1 := Fin.ext he
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    exact incident_receive_sort ..

/-- Both blocks actually incident at this site in each cross-layer have
canonical record encoding. -/
def SortCanonical (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (b : SendArrays d (2^e) w)
    (v : Fin (2^d)) : Prop :=
  ∀ l, b.2 l v = (messageBits hw hc (parseMessages hw hc b)).2 l v ∧
    b.2 l (l.partner v) = (messageBits hw hc (parseMessages hw hc b)).2 l (l.partner v)

private theorem readSlot_of_canonical (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w)
    (b : SendArrays d (2^e) w) (v : Fin (2^d)) (s : Stage ((2+e)+d)) (hs : 2+e ≤ s.stride)
    (dir : Fin 2) (i : Fin (2^(2+e))) (hcan : SortCanonical hw hc b v) :
    (readSlot hw (sortIncident b v) s dir i).1 =
      some ((unpackMessages (parseMessages hw hc b)).memory.sortSends (physicalLayer s hs)
        (if dir = 0 then v else (physicalLayer s hs).partner v) i) := by
  let l := physicalLayer s hs
  let u := if dir = 0 then v else l.partner v
  let records := (parseMessages hw hc b).2 l u
  have hbits : b.2 l u = (blockFormat (2^e) hw).encode records := by
    dsimp only [records, u]
    split
    · exact (hcan l).1
    · exact (hcan l).2
  have hslice : recordSlice (2^e) w (b.2 l u) (recordPosition e i) =
      (recordFormat hw).encode (records (recordPosition e i)) :=
    (congrArg (fun y ↦ recordSlice (2^e) w y (recordPosition e i)) hbits).trans (blockEncode_slice ..)
  simp only [readSlot, rawSlice b v s hs dir i, decodeSlot_eq]
  rw [show (recordFormat hw).decode (recordSlice (2^e) w (b.2 l u) (recordPosition e i)) =
    some (records (recordPosition e i)) from ((recordFormat hw).decode_iff ..).mpr hslice]
  rfl

private theorem loadsOfStages {h : ℕ} (hw : 2 ≤ w) (raw : ℕ → Bool) (v : Fin (2^d))
    (f : ∀ s : Stage (h+d), Sends h d s (OrderedSlot (Word w)))
    (hf : ∀ s, Loads hw raw s (f s) v) (ss : List (Stage (h+d))) (hn : ss.Nodup) :
    LoadsStages hw raw v ss ((fieldsOfStages ss hn) (fun s _ ↦ f s)) := by
  induction ss with
  | nil => trivial
  | cons s ss ih => exact ⟨hf s, ih hn.of_cons⟩

private theorem loadsMessages (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (b : SendArrays d (2^e) w)
    (v : Fin (2^d)) (hcan : SortCanonical hw hc b v) :
    LoadsStages hw (sortIncident b v) v (layers e d)
      (physicalFieldsEquiv.{0,0} (2+e) d _ (unpackMessages (parseMessages hw hc b)).memory.sortSends) := by
  apply loadsOfStages hw _ v
    (fun s hs ↦ (unpackMessages (parseMessages hw hc b)).memory.sortSends (physicalLayer s hs))
  intro s hs i
  constructor
  · simpa using readSlot_of_canonical hw hc b v s hs 0 i hcan
  · rw [sourceSite_eq_physical]
    simpa [physicalLayer] using readSlot_of_canonical hw hc b v s hs 1 i hcan
  exact phases_nodup le_rfl

private theorem canonicalOfScan (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (b : SendArrays d (2^e) w)
    (v : Fin (2^d)) (input : Wires (2+e) (OrderedSlot (Word w)))
    (hp : (scanStages hw (sortIncident b v) v (layers e d) input).ok = true) :
    SortCanonical hw hc b v := by
  intro l
  let s := (crossStageEquiv (2+e) d) l
  have hl : physicalLayer s.val s.property = l := (crossStageEquiv (2+e) d).symm_apply_apply l
  have hall (dir : Fin 2) :
      ∀ k, ∃ r, recordSlice (2^e) w (b.2 l (if dir = 0 then v else l.partner v)) k =
        (recordFormat hw).encode r := by
    intro k
    obtain ⟨i, rfl⟩ := (recordPosition e).surjective k
    obtain ⟨r, hr⟩ := scanStages_canonical hw (sortIncident b v) v _ input hp s.val (mem_fullPhases _)
      s.property dir i
    rw [rawSlice b v s.val s.property dir i, hl] at hr
    exact ⟨r, hr⟩
  constructor
  · exact (blockCanonical_iff (2^e) hw _).mpr (by simpa using hall 0)
  · exact (blockCanonical_iff (2^e) hw _).mpr (by simpa using hall 1)

/-- Exact acceptance criterion for the costed local sorting scan on an
arbitrary raw assignment. -/
theorem sortScan_messages (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (b : SendArrays d (2^e) w)
    (v : Fin (2^d)) (input : Wires (2+e) (OrderedSlot (Word w))) :
    (scanStages hw (sortIncident b v) v (layers e d) input).ok = true ↔
      SortCanonical hw hc b v ∧ checks v (layers e d)
        (physicalFieldsEquiv.{0,0} (2+e) d _ (unpackMessages (parseMessages hw hc b)).memory.sortSends)
        input := by
  constructor
  · intro hp
    have hcan := canonicalOfScan hw hc b v input hp
    exact ⟨hcan, ((scanStages_spec hw _ _ _ _ _ (loadsMessages hw hc b v hcan)).2).mp hp⟩
  · rintro ⟨hcan, hp⟩
    exact ((scanStages_spec hw _ _ _ _ _ (loadsMessages hw hc b v hcan)).2).mpr hp

/-- With canonically parsed sorting fields, the record array handed to the
predecessor check is the exact `outputAt` array of the typed validator. -/
theorem sortScan_output (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (b : SendArrays d (2^e) w)
    (v : Fin (2^d)) (input : Wires (2+e) (OrderedSlot (Word w))) (hcan : SortCanonical hw hc b v) :
    (fun i ↦ ((scanStages hw (sortIncident b v) v (layers e d) input).block i).record) =
      outputAt (unpackMessages (parseMessages hw hc b)).memory v input :=
  congrArg (fun f : Wires (2+e) (OrderedSlot (Word w)) ↦ fun i ↦ (f i).record)
    ((scanStages_spec hw _ _ _ _ _ (loadsMessages hw hc b v hcan)).1)

end BurstRAM

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.VacuumPairing
section


/-!
# Vacuum pairing in the shifted crossing

The empty-output matrix entry of the finite fermion field is the signed
Pascal minor in Appendix B. Coordinates of exterior products give the
determinant, and the energy-sector enumeration gives the same pairing as the
unimodularity calculation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder I]
  {n : ℕ}

/-- The coordinate of a wedge on an ordered set of modes is a determinant. -/
private theorem wedge_coefficient_det (b : Module.Basis I R M)
    (B : Set.powersetCard I n) (v : Fin n → M) :
    b.ExteriorAlgebra.repr (ExteriorAlgebra.ιMulti R n v) B.val =
      (Matrix.of fun i j ↦ b.repr (v i) (B.val.orderEmbOfFin B.prop j)).det := by
  classical
  have h : (b.ExteriorAlgebra.coord B.val).comp (⋀[R]^n M).subtype =
      (b.exteriorPower n).coord B := by
    apply (b.exteriorPower n).ext
    intro C
    rw [LinearMap.comp_apply, Submodule.subtype_apply, ← ExteriorAlgebra.basis_eq_coe_basis]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      Subtype.ext_iff]
  change ((b.ExteriorAlgebra.coord B.val).comp (⋀[R]^n M).subtype)
      (exteriorPower.ιMulti R n v) = _
  rw [h, exteriorPower.basis_coord, exteriorPower.ιMultiDual_apply_ιMulti]
  rfl

/-- A homogeneous wedge has no coordinate in another occupation degree. -/
private theorem wedge_coefficient_eq_zero_of_card_ne (b : Module.Basis I R M)
    (B : Finset I) (v : Fin n → M) (hB : B.card ≠ n) :
    b.ExteriorAlgebra.repr (ExteriorAlgebra.ιMulti R n v) B = 0 := by
  classical
  have h : (b.ExteriorAlgebra.coord B).comp (⋀[R]^n M).subtype = 0 := by
    apply (b.exteriorPower n).ext
    intro C
    rw [LinearMap.comp_apply, Submodule.subtype_apply, ← ExteriorAlgebra.basis_eq_coe_basis,
      Module.Basis.coord_apply, Module.Basis.repr_self, LinearMap.zero_apply]
    exact Finsupp.single_eq_of_ne (fun h ↦ hB (h ▸ C.prop))
  exact LinearMap.congr_fun h (exteriorPower.ιMulti R n v)

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open Set.powersetCard
open scoped BigOperators

/-- At the empty output only deletion modes contribute, in increasing source order. -/
private theorem rightProjection_kernel_single_one (R : Type*) [CommRing R] (L : ℕ) (A : Index L) :
    rightProjection R (kernel R L (Pi.single A 1)) =
      ExteriorAlgebra.ιMulti R A.val.card (fun i => finiteVector R L
        (fun k => (negativeCoefficient (A.val.orderEmbOfFin rfl i) k : R))) := by
  classical
  rw [kernel, realize_single, one_smul, map_mul, rightProjection_kernel, mul_one]
  change ExteriorAlgebra.map (rightParticle R)
    (ExteriorAlgebra.map (substitution R L)
      ((Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R)).ExteriorAlgebra A.val)) = _
  rw [ExteriorAlgebra.basis_apply_ofCard (n := A.val.card) _ rfl]
  unfold ExteriorAlgebra.ιMulti_family
  rw [ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.map_apply_ιMulti]
  congr 1
  funext i
  simp [Function.comp_def, Set.powersetCard.ofFinEmbEquiv_symm_apply]

/-- The vacuum matrix entry on an equal-cardinality sector is the signed
minor of the divided-derivative contraction matrix in Appendix B. -/
theorem vacuum_matrix_det (R : Type*) [CommRing R] {L : ℕ} (A B : Index L)
    (h : B.val.card = A.val.card) :
    matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B =
      (dualSign B.val : R) *
        (Matrix.of fun i j : Fin A.val.card =>
          (negativeCoefficient (A.val.orderEmbOfFin rfl i) (B.val.orderEmbOfFin h j) : R)).det := by
  classical
  change (dualSign B.val : R) * (colourBasis R).repr _ (colourIndex ∅ B.val) = _
  rw [← rightProjection_coefficient, rightProjection_kernel_single_one]
  have coeff := wedge_coefficient_det (Finsupp.basisSingleOne : Module.Basis ℕ R (OneParticle R))
    (Set.powersetCard.ofCard h)
    (fun i => finiteVector R L (fun k => (negativeCoefficient (A.val.orderEmbOfFin rfl i) k : R)))
  rw [show (Fock.basis R).repr _ B.val = _ from coeff]
  congr 2
  ext i j
  change finiteVector R L _ (B.val.orderEmbOfFin h j) = _
  exact finiteVector_apply R L _ ⟨_, Finset.mem_range.mp ((Finset.mem_powerset.mp B.property)
    (B.val.orderEmbOfFin_mem h j))⟩

/-- Unequal occupation sectors have zero vacuum pairing. -/
theorem vacuum_matrix_eq_zero_of_card_ne (R : Type*) [CommRing R] {L : ℕ} (A B : Index L)
    (h : B.val.card ≠ A.val.card) :
    matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B = 0 := by
  classical
  change (dualSign B.val : R) * (colourBasis R).repr _ (colourIndex ∅ B.val) = 0
  rw [← rightProjection_coefficient, rightProjection_kernel_single_one]
  exact mul_eq_zero_of_right _ (wedge_coefficient_eq_zero_of_card_ne _ B.val _ h)


/-- The negative mode gives a sign depending on each row alone. -/
theorem det_negativeCoefficient {m : ℕ} (a b : Fin m → ℕ) :
    (Matrix.of fun i j => Lemmata.FockCircuits.negativeCoefficient (a i) (b j)).det =
      (-1 : ℤ) ^ (∑ i, a i) *
        (Matrix.of fun i j => ((a i + b j).choose (a i) : ℤ)).det := by
  simpa only [Lemmata.FockCircuits.negativeCoefficient, Nat.add_comm, Matrix.of_apply,
    Finset.prod_pow_eq_pow_sum] using
      Matrix.det_mul_column (fun i => (-1 : ℤ) ^ a i)
        (Matrix.of fun i j => ((a i + b j).choose (a i) : ℤ))

/-- With the order reversal from the vacuum contraction, the signed matrix is
exactly the integral pairing in each energy sector of Appendix B. -/
theorem signed_det_negativeCoefficient_eq_sectorPairing {n m bound : ℕ}
    (I J : EnergySector n m bound) :
    (-1 : ℤ) ^ m.choose 2 *
      (Matrix.of fun i j => Lemmata.FockCircuits.negativeCoefficient
        (Set.powersetCard.ofFinEmbEquiv.symm I.val i).val
        (Set.powersetCard.ofFinEmbEquiv.symm J.val j).val).det =
      sectorPairing n m bound I J := by
  rw [det_negativeCoefficient, ← mul_assoc, ← pow_add]
  rfl


/-- The same occupied modes in the larger mode cutoff used for the Wick identity. -/
def sectorIndex {n m L : ℕ} (hn : n ≤ L) (I : Set.powersetCard (Fin n) m) : Index L :=
  ⟨I.val.map Fin.valEmbedding, Finset.mem_powerset.mpr (by
    intro k hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hk
    exact Finset.mem_range.mpr (j.isLt.trans_le hn))⟩

@[simp] theorem sectorIndex_card {n m L : ℕ} (hn : n ≤ L)
    (I : Set.powersetCard (Fin n) m) : (sectorIndex hn I).val.card = m := by
  change (I.val.map Fin.valEmbedding).card = m
  rw [Finset.card_map, I.prop]

/-- Embedding into a larger cutoff preserves the increasing enumeration of the modes. -/
theorem sectorIndex_order {n m L : ℕ} (hn : n ≤ L) (I : Set.powersetCard (Fin n) m) :
    (fun i => ((ofFinEmbEquiv.symm I i).val)) =
      (sectorIndex hn I).val.orderEmbOfFin (sectorIndex_card hn I) := by
  apply Finset.orderEmbOfFin_unique
  · intro i
    exact Finset.mem_map.mpr ⟨_, I.val.orderEmbOfFin_mem I.prop i, rfl⟩
  · exact (Fin.valOrderEmb n).strictMono.comp (ofFinEmbEquiv.symm I).strictMono

@[simp] theorem sectorIndex_energy {n m L : ℕ} (hn : n ≤ L)
    (I : Set.powersetCard (Fin n) m) : Lemmata.FockCircuits.doubledEnergy (sectorIndex hn I).val =
      doubledSectorEnergy I := by
  unfold Lemmata.FockCircuits.doubledEnergy doubledSectorEnergy
  rw [← Finset.map_orderEmbOfFin_univ (sectorIndex hn I).val (sectorIndex_card hn I),
    Finset.sum_map]
  simp only [RelEmbedding.coe_toEmbedding, ← sectorIndex_order]

private theorem vacuum_matrix_det_of_card {m L : ℕ} (I J : Index L)
    (hI : I.val.card = m) (hJ : J.val.card = m) :
    matrix ℤ L (Pi.single I 1) ⟨∅, by simp⟩ J = (-1 : ℤ) ^ m.choose 2 *
      (Matrix.of fun i j => negativeCoefficient (I.val.orderEmbOfFin hI i)
          (J.val.orderEmbOfFin hJ j)).det := by
  subst m
  rw [vacuum_matrix_det ℤ I J hJ, dualSign, hJ, Nat.choose_two_right]
  rfl

/-- The vacuum coefficient in the finite operator identity is the paper's
integral pairing, with identical orderings of the rows and columns. -/
theorem vacuum_matrix_sectorPairing {n m bound L : ℕ} (hn : n ≤ L)
    (I J : EnergySector n m bound) :
    matrix ℤ L (Pi.single (sectorIndex hn I.val) 1) ⟨∅, by simp⟩ (sectorIndex hn J.val) =
      sectorPairing n m bound I J := by
  rw [vacuum_matrix_det_of_card _ _ (sectorIndex_card hn I.val) (sectorIndex_card hn J.val),
    ← sectorIndex_order, ← sectorIndex_order]
  exact signed_det_negativeCoefficient_eq_sectorPairing I J

/-- The simultaneous matrix of vacuum entries on all nonempty states of bounded
energy is the integral block matrix from Appendix B. -/
theorem vacuum_matrix_crossingPairing {n bound L : ℕ} (hn : n ≤ L)
    (I J : Σ m : Fin n, EnergySector n (m.val + 1) bound) :
    matrix ℤ L (Pi.single (sectorIndex hn I.2.val) 1) ⟨∅, by simp⟩ (sectorIndex hn J.2.val) =
      crossingPairing n bound I J := by
  obtain ⟨i, I⟩ := I
  obtain ⟨j, J⟩ := J
  by_cases h : i = j
  · subst j
    rw [crossingPairing, Matrix.blockDiagonal'_apply_eq]
    exact vacuum_matrix_sectorPairing hn I J
  · rw [crossingPairing, Matrix.blockDiagonal'_apply_ne
      (fun k : Fin n => sectorPairing n (k.val + 1) bound) I J h]
    apply vacuum_matrix_eq_zero_of_card_ne
    simp only [sectorIndex_card]
    exact fun hij => h (Fin.ext (by omega))

end Crossing

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.ShiftedResidue
section


/-!
# Shifted fermionic residues

Appendix B, equation (B.1), of *VP and VNP differ over every field* extracts a
different coefficient for every shift. Khoruzhii's `weighted_matrix_residue`
computes the constant coefficient. Here the extra factor `T² - 1` clears every
matched pole. On a finite window of Laurent exponents the two resulting
Wick expansions agree, so the even coefficients of the original commutator
all equal its constant coefficient. Widening the mode cutoff permits any
integer shift. We use Khoruzhii's integer-valued doubled energies throughout.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open LaurentPolynomial

/-- Multiplication by the Laurent binomial gives the difference of consecutive
coefficients of the same parity. -/
theorem coeff_T_two_sub_one_mul {R : Type*} [Ring R]
    (f : LaurentPolynomial R) (j : ℤ) :
    ((T 2 - 1) * f).coeff j = f.coeff (j - 2) - f.coeff j := by
  rw [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, T,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]

/-- If the Laurent binomial clears the coefficients in a symmetric window, all
even coefficients of the original polynomial in that window equal its constant term. -/
theorem even_coeff_eq_zero_coeff {R : Type*} [Ring R]
    (f : LaurentPolynomial R) (B : ℤ)
    (h : ∀ j : ℤ, |j| ≤ B → ((T 2 - 1) * f).coeff j = 0)
    (k : ℤ) (hk : |2 * k| ≤ B) :
    f.coeff (2 * k) = f.coeff 0 := by
  have step (j : ℤ) (hj : -B ≤ j ∧ j ≤ B) : f.coeff (j - 2) = f.coeff j := by
    exact sub_eq_zero.mp ((coeff_T_two_sub_one_mul f j).symm.trans (h j (abs_le.mpr hj)))
  rw [abs_le] at hk
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← step _ hk]
    have he : 2 * ((n : ℤ) + 1) - 2 = 2 * (n : ℤ) := by omega
    rw [he]
    exact ih (by omega)
  | pred n ih =>
    have hs := step (2 * -(n : ℤ)) (by omega)
    have he : 2 * (-(n : ℤ) - 1) = 2 * -(n : ℤ) - 2 := by omega
    rw [he, hs]
    exact ih (by omega)

end Crossing

set_option autoImplicit false

open scoped BigOperators
namespace Crossing

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
variable (R : Type*) [CommRing R]

private theorem coeff_mul_shift (p : LaurentPolynomial R) (k : ℤ) :
    (p * LaurentPolynomial.T (-k)).coeff 0 = p.coeff k := by
  change (p * AddMonoidAlgebra.single (-k) (1 : R)).coeff 0 = p.coeff k
  simp only [AddMonoidAlgebra.coeff_mul_single_apply, neg_neg, zero_add, mul_one]

private theorem coeff_weighted_scalar (c : R) (s p v : LaurentPolynomial R) (k : ℤ) :
    (s * (LaurentPolynomial.C c * p) * v).coeff k = c * (s * p * v).coeff k := by
  have he : s * (LaurentPolynomial.C c * p) * v = LaurentPolynomial.C c * (s * p * v) := by ring
  rw [he, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply]
  simp

private theorem shifted_replacements (L e K W w d : ℕ) (k : ℤ) (P : List (ℕ × ℕ))
    (hpole : poleSum P ≤ d) (hdegree : 2 * d + 2 = W + w)
    (hleft : pairedLeftWeight P ≤ w) (hright : pairedRightWeight P ≤ W)
    (hw : w ≤ W) (hcut : e + K + W ≤ 2 * L) (hk : -(K : ℤ) ≤ k ∧ k ≤ K)
    (v : LaurentPolynomial R)
    (hu : UpperBound R v ((e : ℤ) - (w - pairedLeftWeight P : ℕ)))
    (hl : LowerBound R v (-(e : ℤ) - (w - pairedLeftWeight P : ℕ))) :
    ((((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
        (P.map fun p => forwardTail R 0 L p.1 p.2).prod * v).coeff k =
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P) *
        (P.map (pairConstant R)).prod * v).coeff k) ∧
    ((((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
        (P.map fun p => reverseTail R 0 L p.1 p.2).prod * v).coeff k =
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P) *
        (P.map fun p => -pairConstant R p).prod * v).coeff k) := by
  have htu : UpperBound R (LaurentPolynomial.T (-k)) (-k) := by
    simpa using upperBound_monomial R 1 (-k) (-k) le_rfl
  have htl : LowerBound R (LaurentPolynomial.T (-k)) (-k) := by
    simpa using lowerBound_monomial R 1 (-k) (-k) le_rfl
  have hu' := upperBound_mono R (upperBound_mul R hu htu)
    (show (e : ℤ) - (w - pairedLeftWeight P : ℕ) + -k ≤
      (↑(e + K) : ℤ) - (w - pairedLeftWeight P : ℕ) by omega)
  have hl' := lowerBound_mono R (lowerBound_mul R hl htl)
    (show -(↑(e + K) : ℤ) - (w - pairedLeftWeight P : ℕ) ≤
      -(e : ℤ) - (w - pairedLeftWeight P : ℕ) + -k by omega)
  obtain ⟨hf, hr⟩ := cutoff_partial_replacements R L (e + K) W w d P hpole
    hdegree hleft hright hw hcut (v * LaurentPolynomial.T (-k)) hu' hl'
  rw [← mul_assoc _ v _, coeff_mul_shift, ← mul_assoc _ v _, coeff_mul_shift] at hf hr
  exact ⟨hf, hr⟩

private theorem forward_actualTerm_local (L K : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : Lemmata.FockCircuits.doubledEnergy I = Lemmata.FockCircuits.doubledEnergy J)
    (hcut : Lemmata.FockCircuits.doubledEnergy I + K + sourceEnergy B + 2 ≤ 2 * L)
    (k : ℤ) (hk : -(K : ℤ) ≤ k ∧ k ≤ K) :
    (actualTerm R L (d + 1) t I J).coeff k = (commonTerm R L (d + 1) t I J).coeff k := by
  have hp : poleSum (orientedPairs t) ≤ d + 1 := by
    by_cases hempty : t.remaining = []
    · exact (forward_full_pole ht hempty d hdegree).le
    · exact Nat.le_succ_of_le (forward_partial_pole ht hempty d hdegree)
  have hleft := forward_left_conservation ht
  have hright := forward_right_conservation ht
  have hv := forward_partial_coefficient_bounds R L ht I J hIJ
  rw [actualTerm, forward_matching_coefficient R L ht, coeff_weighted_scalar,
    commonTerm, ite_eq_left hp, forward_common_coefficient R ht, coeff_weighted_scalar]
  exact congrArg (fun a : R => (t.sign : R) * a)
    (shifted_replacements R L (Lemmata.FockCircuits.doubledEnergy I) K (sourceEnergy B + 2)
      (sourceEnergy A) (d + 1) k (orientedPairs t) hp (by omega) (by omega)
      (by omega) (by omega) (by omega) hk _ hv.1 hv.2).1

private theorem reverse_actualTerm_local (L K : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : Lemmata.FockCircuits.doubledEnergy I = Lemmata.FockCircuits.doubledEnergy J)
    (hcut : Lemmata.FockCircuits.doubledEnergy I + K + sourceEnergy B + 2 ≤ 2 * L)
    (k : ℤ) (hk : -(K : ℤ) ≤ k ∧ k ≤ K) :
    (actualTerm R L (d + 1) t I J).coeff k = (commonTerm R L (d + 1) t I J).coeff k := by
  have hp : poleSum (orientedPairs t) ≤ d + 1 := by
    by_cases hempty : t.remaining = []
    · exact (reverse_full_pole ht hempty d hdegree).le
    · exact Nat.le_succ_of_le (reverse_partial_pole ht hempty d hdegree)
  have hleft := reverse_left_conservation ht
  have hright := reverse_right_conservation ht
  have hv := reverse_partial_coefficient_bounds R L ht I J hIJ
  rw [actualTerm, reverse_matching_coefficient R L ht, coeff_weighted_scalar,
    commonTerm, ite_eq_left hp, reverse_common_coefficient R ht, coeff_weighted_scalar]
  exact congrArg (fun a : R => (t.sign : R) * a)
    (shifted_replacements R L (Lemmata.FockCircuits.doubledEnergy I) K (sourceEnergy B + 2)
      (sourceEnergy A) (d + 1) k (orientedPairs t) hp (by omega) (by omega)
      (by omega) (by omega) (by omega) hk _ hv.1 hv.2).2

/-- Extracting a Laurent coefficient commutes with the sum over Wick matchings. -/
private theorem wickCoeff_list_sum (P : List (LaurentPolynomial R)) (k : ℤ) :
    P.sum.coeff k = (P.map fun p => p.coeff k).sum := by
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, List.map_cons]

private theorem productPolynomial_coeff_of_terms (L d : ℕ) (A B : List SourceIndex)
    (I J : Finset ℕ) (k : ℤ)
    (h : ∀ t ∈ Matching.terms A B,
      (actualTerm R L d t I J).coeff k = (commonTerm R L d t I J).coeff k) :
    (productPolynomial R L d A B I J).coeff k =
      (((Matching.terms A B).map fun t => commonTerm R L d t I J).sum).coeff k := by
  rw [productPolynomial_eq_sum, wickCoeff_list_sum, wickCoeff_list_sum]
  simp only [List.map_map, Function.comp_def]
  exact congrArg List.sum (List.map_congr_left h)

/-- When the multiplier cancels every pole at a specified coefficient, the signed
commutator vanishes at that coefficient. The two products use opposite normal orders. -/
theorem weighted_matrix_locality_of_terms (L d : ℕ) (A B I J : Index L) (k : ℤ)
    (hforward : ∀ t ∈ Matching.terms (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr),
      (actualTerm R L d t I.val J.val).coeff k = (commonTerm R L d t I.val J.val).coeff k)
    (hreverse : ∀ t ∈ Matching.terms (B.val.sort.map Sum.inr) (A.val.sort.map Sum.inl),
      (actualTerm R L d t I.val J.val).coeff k = (commonTerm R L d t I.val J.val).coeff k) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        (scaledMatrix R L A * constantMatrix R L B) I J).coeff k -
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (constantMatrix R L B * scaledMatrix R L A) I J).coeff k = 0 := by
  let u : ℤˣ := (-1) ^ (A.val.sort.length * B.val.sort.length)
  have h : (productPolynomial R L d (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr)
      I.val J.val).coeff k = u • (productPolynomial R L d (B.val.sort.map Sum.inr)
      (A.val.sort.map Sum.inl) I.val J.val).coeff k := by
    rw [productPolynomial_coeff_of_terms R _ _ _ _ _ _ _ hforward,
      productPolynomial_coeff_of_terms R _ _ _ _ _ _ _ hreverse]
    simpa only [u, Units.smul_def, AddMonoidAlgebra.coeff_smul_apply] using
      congrArg (fun p : LaurentPolynomial R => p.coeff k)
        (common_sum_exchange R L d A.val.sort B.val.sort I.val J.val)
  rw [forward_productPolynomial_matrix, reverse_productPolynomial_matrix] at h
  have hC : (dualSign J.val : LaurentPolynomial R) = LaurentPolynomial.C (dualSign J.val : R) :=
    by simp
  rw [hC] at h
  simp only [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply,
    neg_zero, zero_add] at h
  let e : R := (dualSign J.val : R)
  have hs : e * e = 1 := by
    simpa only [e, Int.cast_mul, Int.cast_one] using
      congrArg (fun z : ℤ => (z : R)) (dualSign_mul_self J.val)
  let a := ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (scaledMatrix R L A * constantMatrix R L B) I J).coeff k
  let b := ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (constantMatrix R L B * scaledMatrix R L A) I J).coeff k
  change e * a = u • (e * b) at h
  change a - u • b = 0
  apply sub_eq_zero.mpr
  calc
    a = e * (e * a) := by rw [← mul_assoc, hs, one_mul]
    _ = e * (u • (e * b)) := by rw [h]
    _ = u • b := by
      simp only [Units.smul_def, zsmul_eq_mul]
      calc
        _ = (u : ℤ) * ((e * e) * b) := by ring
        _ = _ := by rw [hs, one_mul]

/-- The residue of the two ordered fermion fields at every even Laurent exponent in
the cutoff window. Exponent `2 * j` corresponds to the bivariate coefficient with
paper shift `s = -j-1`. -/
theorem shifted_weighted_matrix_residue (L K : ℕ) (A B I J : Index L) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hw : sourceEnergy A.val.sort ≤ sourceEnergy B.val.sort)
    (hIJ : Lemmata.FockCircuits.doubledEnergy I.val = Lemmata.FockCircuits.doubledEnergy J.val)
    (hcut : Lemmata.FockCircuits.doubledEnergy I.val + K + sourceEnergy B.val.sort + 2 ≤ 2 * L)
    (j : ℤ) (hj : |2 * j| ≤ K) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        (scaledMatrix R L A * constantMatrix R L B) I J).coeff (2 * j) -
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (constantMatrix R L B * scaledMatrix R L A) I J).coeff (2 * j) =
      (if I = J then (1 : R) else 0) * matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B := by
  let x := (scaledMatrix R L A * constantMatrix R L B) I J
  let y := (constantMatrix R L B * scaledMatrix R L A) I J
  let u : ℤˣ := (-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)
  let t := LaurentPolynomial.T (R := R) 2 - 1
  let f (a : ℕ) := t ^ a * x - LaurentPolynomial.C ((u : ℤ) : R) * (t ^ a * y)
  have hcoeff (a : ℕ) (k : ℤ) :
      (f a).coeff k = (t ^ a * x).coeff k - u • (t ^ a * y).coeff k := by
    simp only [f, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, ← LaurentPolynomial.single_eq_C,
      AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add, Units.smul_def, zsmul_eq_mul]
  have hmul : t * f d = f (d + 1) := by
    dsimp only [f]
    rw [pow_succ]
    ring
  have hlocal (k : ℤ) (hk : |k| ≤ K) : (t * f d).coeff k = 0 := by
    rw [hmul, hcoeff]
    apply weighted_matrix_locality_of_terms R L (d + 1) A B I J k
    · intro m hm
      exact forward_actualTerm_local R L K hm d hdegree hw I.val J.val hIJ hcut k (abs_le.mp hk)
    · intro m hm
      exact reverse_actualTerm_local R L K hm d hdegree hw I.val J.val hIJ hcut k (abs_le.mp hk)
  have he := VPVNP.Crossing.even_coeff_eq_zero_coeff (f d) (K : ℤ) hlocal j hj
  rw [hcoeff, hcoeff] at he
  exact he.trans (weighted_matrix_residue R L A B I J d hdegree hw hIJ (by omega))

end Crossing

open Lemmata.FockCircuits
open Lemmata.FockCircuits.FiniteIdentity
namespace Crossing

private def mapTerm {α β : Type*} (f : α → β) (t : Matching.Term α) : Matching.Term β :=
  ⟨t.sign, t.pairs.map (Prod.map f f), t.remaining.map f⟩

private lemma map_terms {α β : Type*} (f : α → β) (A B : List α) :
    (Matching.terms A B).map (mapTerm f) = Matching.terms (A.map f) (B.map f) := by
  induction A generalizing B with
  | nil => simp [Matching.terms, mapTerm]
  | cons a A ih =>
    simp only [List.map_cons, Matching.terms, List.map_append, List.map_map,
      List.map_flatten, List.map_ofFn]
    congr 1
    · rw [← ih]
      simp only [List.map_map]
      rfl
    · apply congrArg List.flatten
      rw [List.ofFn_congr (List.length_map (f := f) (as := B)).symm]
      apply congrArg List.ofFn
      funext j
      simp only [Function.comp_def, Fin.val_cast, List.map_map, List.eraseIdx_map,
        ← ih, Fin.getElem_fin, List.getElem_map, List.length_map]
      rfl

private theorem reverseFullSum_eq_swapped (R : Type*) [CommRing R] (A B : List ℕ) :
    reverseFullSum R A B =
      fullMatchingSum R
        (Matching.crossGamma R fun m n => (Fock.contractionCoefficient m n : R))
        (Matching.terms (B.map Sum.inl) (A.map Sum.inr)) := by
  let flip : SourceIndex → SourceIndex := Sum.elim Sum.inr Sum.inl
  have h := map_terms flip (B.map Sum.inr) (A.map Sum.inl)
  have hB : (B.map Sum.inr).map flip = B.map Sum.inl := by simp [flip, List.map_map]
  have hA : (A.map Sum.inl).map flip = A.map Sum.inr := by simp [flip, List.map_map]
  rw [hB, hA] at h
  rw [reverseFullSum, ← h, fullMatchingSum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp_def, mapTerm, List.map_eq_nil_iff]
  split_ifs
  · unfold Matching.coefficient
    congr 1
    unfold orientedPairs
    simp only [List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro p hp
    obtain ⟨hl, hr⟩ := Matching.pair_mem_sources ht hp
    obtain ⟨n, _, hn⟩ := List.mem_map.mp hl
    obtain ⟨m, _, hm⟩ := List.mem_map.mp hr
    have he : p = (Sum.inr n, Sum.inl m) := Prod.ext hn.symm hm.symm
    rw [he]
    rfl
  · rfl

/-- Transposing the two operator-source labels gives the sign from reflecting
the variable difference and exchanging the two fermionic blocks. -/
theorem matrix_vacuum_exchange (R : Type*) [CommRing R] (L : ℕ) (A B : Index L) (d : ℕ)
    (hd : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort) :
    matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B =
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((-1 : R) ^ (d + 1) * matrix R L (Pi.single B 1) ⟨∅, by simp⟩ A) := by
  rw [matrix_single_vacuum_eq_fullMatchingSum, matrix_single_vacuum_eq_fullMatchingSum,
    fullMatchingSum_exchange R _ _ d hd, reverse_fullMatchingSum R _ _ d hd,
    reverseFullSum_eq_swapped]

end Crossing

namespace Crossing

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

section
open LaurentPolynomial

/-- Inverting the Laurent variable reflects the pole-clearing multiplier. -/
private theorem invert_multiplier (d : ℕ) :
    invert ((T (R := R) 2 - 1) ^ d) = (-1) ^ d * T (-(2 * (d : ℤ))) * (T 2 - 1) ^ d := by
  have ht : T (R := R) (-2) * T 2 = 1 := by rw [← T_add]; norm_num
  have h : T (R := R) (-2) - 1 = -1 * T (-2) * (T 2 - 1) := by
    rw [neg_one_mul, neg_mul, mul_sub, mul_one, ht]
    ring
  simp only [map_pow, map_sub, invert_T, map_one]
  rw [h, mul_pow, mul_pow, T_pow]
  congr 2
  ring_nf

private theorem shift_coeff (f : LaurentPolynomial R) (n j : ℤ) :
    (T n * f).coeff j = f.coeff (j - n) := by
  rw [T, AddMonoidAlgebra.coeff_single_mul_apply]
  simp [sub_eq_add_neg, add_comm]

/-- For equal external energy, the Laurent powers of the two fields in a matrix-product
entry add to minus the sum of the two source energies. Swapping the source whose Laurent
variable is recorded reflects the index about `-1`. -/
private theorem reflected_term (w W x y : ℤ) (d : ℕ) (s : ℤ) (v : R)
    (hd : 2 * (d : ℤ) + 2 = w + W) (hxy : x + y = -(w + W)) :
    ((T (R := R) 2 - 1) ^ d * (C v * T x)).coeff (2*s) =
      (-1) ^ d * ((T (R := R) 2 - 1) ^ d * (C v * T y)).coeff (-2*s-2) := by
  have h := invert_multiplier (R := R) d
  have ht : T (R := R) (-(2*(d:ℤ))) * T (-y) = T 2 * T x := by
    rw [← T_add, ← T_add]
    congr 1
    omega
  have he : invert ((T (R := R) 2 - 1) ^ d * (C v * T y)) =
      C ((-1 : R) ^ d) * (T 2 * ((T 2 - 1) ^ d * (C v * T x))) := by
    simp only [map_mul, h, invert_C, invert_T]
    rw [map_pow, map_neg, map_one]
    calc
      _ = (-1) ^ d * ((T (R := R) 2 - 1) ^ d * C v) *
          (T (-(2*(d:ℤ))) * T (-y)) := by ring
      _ = _ := by rw [ht]; ring
  have hec := congrArg (fun f : LaurentPolynomial R => f.coeff (2*s+2)) he
  simp only [invert_apply, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply,
    neg_zero, zero_add, shift_coeff] at hec
  rw [show -(2 * s + 2) = -2*s - 2 by ring, add_sub_cancel_right] at hec
  simp only [LaurentPolynomial.single_eq_C] at hec
  have hs : (-1 : R) ^ d * (-1) ^ d = 1 := by rw [← mul_pow]; simp
  rw [hec, ← mul_assoc ((-1 : R) ^ d), hs, one_mul]


end
private theorem reflect_mode_mul_constant (c c' : R) (e : ℤ) :
    (LaurentPolynomial.C c * LaurentPolynomial.T (R := R) e) * LaurentPolynomial.C c' =
      LaurentPolynomial.C (c*c') * LaurentPolynomial.T e := by
  rw [map_mul]
  ring

private theorem reflect_constant_mul_mode (c c' : R) (e : ℤ) :
    LaurentPolynomial.C c * (LaurentPolynomial.C c' * LaurentPolynomial.T (R := R) e) =
      LaurentPolynomial.C (c*c') * LaurentPolynomial.T e := by
  rw [map_mul, mul_assoc]



/-- Switching the field that carries the Laurent variable reflects the selected
coefficient and interchanges the two ordered products. -/
private theorem forward_matrix_reflect (L d : ℕ) (A B I J : Index L) (j : ℤ)
    (hd : 2 * d + 2 = Lemmata.FockCircuits.doubledEnergy A.val + Lemmata.FockCircuits.doubledEnergy B.val)
    (hIJ : Lemmata.FockCircuits.doubledEnergy I.val = Lemmata.FockCircuits.doubledEnergy J.val) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (scaledMatrix R L A * constantMatrix R L B) I J).coeff (2 * j) =
      (-1) ^ d * ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (constantMatrix R L A * scaledMatrix R L B) I J).coeff (-2 * j - 2) := by
  classical
  simp only [Matrix.mul_apply, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    scaledMatrix_eq_monomial, constantMatrix, reflect_mode_mul_constant, reflect_constant_mul_mode]
  apply Finset.sum_congr rfl
  intro K _
  exact reflected_term R (Lemmata.FockCircuits.doubledEnergy A.val) (Lemmata.FockCircuits.doubledEnergy B.val) _ _ d j _ (by omega) (by omega)

private theorem reverse_matrix_reflect (L d : ℕ) (A B I J : Index L) (j : ℤ)
    (hd : 2 * d + 2 = Lemmata.FockCircuits.doubledEnergy A.val + Lemmata.FockCircuits.doubledEnergy B.val)
    (hIJ : Lemmata.FockCircuits.doubledEnergy I.val = Lemmata.FockCircuits.doubledEnergy J.val) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (constantMatrix R L B * scaledMatrix R L A) I J).coeff (2 * j) =
      (-1) ^ d * ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (scaledMatrix R L B * constantMatrix R L A) I J).coeff (-2 * j - 2) := by
  classical
  simp only [Matrix.mul_apply, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    scaledMatrix_eq_monomial, constantMatrix, reflect_mode_mul_constant, reflect_constant_mul_mode]
  apply Finset.sum_congr rfl
  intro K _
  exact reflected_term R (Lemmata.FockCircuits.doubledEnergy A.val) (Lemmata.FockCircuits.doubledEnergy B.val) _ _ d j _ (by omega) (by omega)

/-- The Laurent coefficient of the signed commutator at `2j` in orientation `(A,B)`
is the coefficient at `2(-j - 1)` in the opposite orientation, up to the explicit sign. -/
theorem commutator_reflect (L d : ℕ) (A B I J : Index L) (j : ℤ)
    (hd : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hIJ : Lemmata.FockCircuits.doubledEnergy I.val = Lemmata.FockCircuits.doubledEnergy J.val) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (scaledMatrix R L A * constantMatrix R L B) I J).coeff (2 * j) -
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (constantMatrix R L B * scaledMatrix R L A) I J).coeff (2 * j) =
      -(((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) • ((-1 : R) ^ d)) *
      (((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (scaledMatrix R L B * constantMatrix R L A) I J).coeff (2 * (-j - 1)) -
        ((-1 : ℤˣ) ^ (B.val.sort.length * A.val.sort.length)) •
          ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (constantMatrix R L A * scaledMatrix R L B) I J).coeff (2 * (-j - 1))) := by
  rw [sourceEnergy_sort, sourceEnergy_sort] at hd
  rw [forward_matrix_reflect R L d A B I J j hd hIJ, reverse_matrix_reflect R L d A B I J j hd hIJ,
    show 2 * (-j - 1) = -2 * j - 2 by ring, Nat.mul_comm (B.val.sort (· ≤ ·)).length (A.val.sort (· ≤ ·)).length]
  simp only [Units.smul_def, zsmul_eq_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  generalize ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (scaledMatrix R L B * constantMatrix R L A) I J).coeff (-2 * j - 2) = a
  generalize ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (constantMatrix R L A * scaledMatrix R L B) I J).coeff (-2 * j - 2) = b
  generalize (A.val.sort (· ≤ ·)).length * (B.val.sort (· ≤ ·)).length = n
  have hs : (-1 : R)^n * (-1)^n = 1 := by rw [← mul_pow]; simp
  linear_combination (-1 : R) ^ d * b * (Eq.symm hs)


/-- The shifted coefficient identity in both orientations of the input blocks. A single
cutoff suffices for exponent `2 * j` and its reflected exponent `2 * (-j - 1)`. -/
theorem shifted_weighted_matrix_residue_all (L K : ℕ) (A B I J : Index L) (d : ℕ)
    (hd : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hIJ : Lemmata.FockCircuits.doubledEnergy I.val = Lemmata.FockCircuits.doubledEnergy J.val)
    (hcut : Lemmata.FockCircuits.doubledEnergy I.val + K + max (sourceEnergy A.val.sort) (sourceEnergy B.val.sort) + 4 ≤ 2 * L)
    (j : ℤ) (hj : |2 * j| ≤ K) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (scaledMatrix R L A * constantMatrix R L B) I J).coeff (2 * j) -
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (constantMatrix R L B * scaledMatrix R L A) I J).coeff (2 * j) =
      (if I = J then (1 : R) else 0) * matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B := by
  by_cases h : sourceEnergy A.val.sort ≤ sourceEnergy B.val.sort
  · exact shifted_weighted_matrix_residue R L K A B I J d hd h hIJ (by omega) j hj
  rw [commutator_reflect R L d A B I J j hd hIJ]
  have hba : 2 * d + 2 = sourceEnergy B.val.sort + sourceEnergy A.val.sort := by omega
  have hj' : |2 * (-j - 1)| ≤ (K+2 : ℕ) := by
    have := abs_le.mp hj
    exact abs_le.mpr (by omega)
  rw [shifted_weighted_matrix_residue R L (K + 2) B A I J d hba (by omega) hIJ (by omega) (-j - 1) hj',
    VPVNP.Crossing.matrix_vacuum_exchange R L A B d hd]
  simp only [Units.smul_def, zsmul_eq_mul, pow_succ (-1 : R) d]
  ring

end Crossing

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.ShiftedModeIdentity
section


/-!
# Matrix identity for shifted fermionic crossing

Each summand in the coefficient extracted in Appendix B is the product of
two finite matrices supported on opposite energy shifts. We recover these
matrices from the shifted residue, with one summand for each term of
`(z - w)^d`. The result is valid also between states of unequal energy.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open scoped BigOperators
open LaurentPolynomial

variable (R : Type*) [CommRing R]

/-- Opposite-order fermionic modes recover the vacuum pairing times the
identity matrix, at any shift inside the enlarged cutoff. -/
theorem shifted_operator_identity (L K : ℕ) (A B I J : Index L) (d : ℕ) (s : ℤ)
    (hd : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hcut : Lemmata.FockCircuits.doubledEnergy J.val + K + max (sourceEnergy A.val.sort) (sourceEnergy B.val.sort) + 4 ≤ 2 * L)
    (hs : |-2 * s - 2| ≤ K) :
    (∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
      (let q := 2 * s + (Lemmata.FockCircuits.doubledEnergy B.val : ℤ) - 2 * (a : ℕ)
       (diagonal R L (-q) (Pi.single A 1) * diagonal R L q (Pi.single B 1)) I J -
         (-1 : R) ^ (A.val.sort.length * B.val.sort.length) *
           (diagonal R L q (Pi.single B 1) * diagonal R L (-q) (Pi.single A 1)) I J)) =
      (if I = J then (1 : R) else 0) * matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B := by
  let energy : Index L → ℤ := fun i => Lemmata.FockCircuits.doubledEnergy i.val
  let aMat := matrix R L (Pi.single A 1)
  let bMat := matrix R L (Pi.single B 1)
  have hA : energyField energy (Lemmata.FockCircuits.doubledEnergy A.val) aMat = scaledMatrix R L A := by
    apply Matrix.ext
    intro i j
    exact (scaledMatrix_eq_monomial R L A i j).symm
  have hB : bMat.map C = constantMatrix R L B := rfl
  by_cases hij : Lemmata.FockCircuits.doubledEnergy I.val = Lemmata.FockCircuits.doubledEnergy J.val
  · have hgrade : energy I = energy J := congrArg Nat.cast hij
    have hdegree : 2 * (d : ℤ) + 2 = (Lemmata.FockCircuits.doubledEnergy A.val : ℤ) + Lemmata.FockCircuits.doubledEnergy B.val := by
      simp only [sourceEnergy_sort] at hd
      omega
    have readout := shifted_supercommutator_readout energy aMat bMat
      (Lemmata.FockCircuits.doubledEnergy A.val) (Lemmata.FockCircuits.doubledEnergy B.val) s
      ((-1 : R) ^ (A.val.sort.length * B.val.sort.length)) d hdegree I J hgrade
    rw [hA, hB] at readout
    have hidx : 2 * (-s - 1) = -2 * s - 2 := by ring
    have hres := shifted_weighted_matrix_residue_all R L K A B I J d hd hij
      (by omega) (-s - 1) (hidx ▸ hs)
    rw [hidx] at hres
    apply readout.symm.trans
    simpa only [Units.smul_def, zsmul_eq_mul, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one] using hres
  · have hne : I ≠ J := fun e => hij (congrArg (fun x : Index L => Lemmata.FockCircuits.doubledEnergy x.val) e)
    have hgrade : energy I ≠ energy J := by dsimp [energy]; omega
    simp only [hne, ↓reduceIte, zero_mul]
    apply Finset.sum_eq_zero
    intro a _
    let q : ℤ := 2 * s + (Lemmata.FockCircuits.doubledEnergy B.val : ℤ) - 2 * (a : ℕ)
    have hforward := opposite_modes_off_energy energy aMat bMat (-q) I J hgrade
    have hreverse := opposite_modes_off_energy energy bMat aMat q I J hgrade
    rw [neg_neg] at hforward
    change _ * ((energyMode energy aMat (-q) * energyMode energy bMat q) I J -
      _ * (energyMode energy bMat q * energyMode energy aMat (-q)) I J) = _
    rw [hforward, hreverse, mul_zero, sub_zero, mul_zero]

end Crossing

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.ShiftedBlockCuts
section


/-!
# From shifted Fock modes to the two crossing factorizations

The tensor in a fixed source block is its integral vacuum pairing times the
Kronecker delta on the exterior-state indices. Its two summands factor through
energy cutoffs differing by twice the coefficient shift in doubled-energy units.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators

variable {S I J : Type*} [Fintype S]

/-- An integral four-index tensor written as the sum of two cut factorizations,
with the source block's binomial index included in each coordinate set. -/
def ShiftedBlockCuts (energy : S → ℤ) (H E s : ℤ) (d : ℕ)
    (C : I → J → ℤ) [DecidableEq S] : Prop :=
  ∃ (p : Fin (d + 1) × Cutoff energy (E + H + 2 * s) → I → Cutoff energy E → ℤ)
    (q : Fin (d + 1) × Cutoff energy (E + H + 2 * s) → J → Cutoff energy E → ℤ)
    (r : Fin (d + 1) × Cutoff energy (E + H - 2 * s) → I → Cutoff energy E → ℤ)
    (t : Fin (d + 1) × Cutoff energy (E + H - 2 * s) → J → Cutoff energy E → ℤ),
    ∀ i j (out input : Cutoff energy E),
      C i j * (if out = input then 1 else 0) =
        (∑ v, p v i out * q v j input) + ∑ v, r v i input * t v j out

omit [Fintype S] in
/-- A matrix entry in its energy-difference diagonal has exactly the specified
change of energy, including for negative shifts. -/
private theorem homogeneous_energyMode (energy : S → ℤ) (A : Matrix S S ℤ) (h : ℤ) :
    ModeHomogeneous energy h (fun b => energyMode energy A (2 * b + h)) := by
  intro b out input hn
  by_cases he : energy out - energy input = 2 * b + h
  · omega
  · exact (hn (by simp [energyMode, he])).elim

/-- Apply the two finite cut bounds to an energy-mode residue identity. -/
theorem shiftedBlockCuts_of_modes [DecidableEq S] (energy : S → ℤ)
    (h h' H E s : ℤ) (m d : ℕ) (hdeg : 2 * (d : ℤ) + 2 = h + h')
    (hh : h ≤ H) (hh' : h' ≤ H) (X : I → Matrix S S ℤ)
    (Y : J → Matrix S S ℤ) (C : I → J → ℤ)
    (hres : ∀ i j (out input : Cutoff energy E),
      (∑ a : Fin (d + 1), multiplier d a.val *
        (let q := 2 * s + h' - 2 * (a : ℕ)
         (energyMode energy (X i) (-q) * energyMode energy (Y j) q) out.val input.val -
           (-1 : ℤ) ^ (m * m) *
             (energyMode energy (Y j) q * energyMode energy (X i) (-q)) out.val input.val)) =
          C i j * (if out = input then 1 else 0)) :
    ShiftedBlockCuts energy H E s d C := by
  obtain ⟨p, q, r, t, hf⟩ := shiftedBlockFactorization energy h h' H E s m d
    (by omega) hh hh' (fun i b => energyMode energy (X i) (2 * b + h))
    (fun j b => energyMode energy (Y j) (2 * b + h'))
    (fun i => homogeneous_energyMode _ _ _) (fun j => homogeneous_energyMode _ _ _)
  refine ⟨p, q, r, t, ?_⟩
  intro i j out input
  rw [← hf i j out input, ← hres i j out input]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  have hfirst : 2 * firstExponent d s a + h = -(2 * s + h' - 2 * (a : ℕ)) := by
    unfold firstExponent
    omega
  have hsecond : 2 * secondExponent s a + h' = 2 * s + h' - 2 * (a : ℕ) := by
    unfold secondExponent
    omega
  rw [hfirst, hsecond]

open Lemmata.FockCircuits.FiniteIdentity

/-- The integral block tensor from the finite exterior-algebra operators in Appendix B.
All terminal states in the energy cutoff are included. -/
theorem fock_block_cuts (L K H E h h' m d : ℕ) (s : ℤ)
    (A : I → Index L) (B : J → Index L)
    (hA : ∀ i, Lemmata.FockCircuits.doubledEnergy (A i).val = h)
    (hB : ∀ j, Lemmata.FockCircuits.doubledEnergy (B j).val = h')
    (hcA : ∀ i, (A i).val.card = m) (hcB : ∀ j, (B j).val.card = m)
    (hd : 2 * d + 2 = h + h') (hh : h ≤ H) (hh' : h' ≤ H)
    (hcut : E + K + H + 4 ≤ 2 * L) (hs : |2 * (-s - 1)| ≤ K) :
    ShiftedBlockCuts (fun x : Index L => (Lemmata.FockCircuits.doubledEnergy x.val : ℤ))
      H E s d (fun i j => matrix ℤ L (Pi.single (A i) 1) ⟨∅, by simp⟩ (B j)) := by
  let energy : Index L → ℤ := fun x => Lemmata.FockCircuits.doubledEnergy x.val
  apply shiftedBlockCuts_of_modes energy h h' H E s m d (by omega) (by omega) (by omega)
    (fun i => matrix ℤ L (Pi.single (A i) 1)) (fun j => matrix ℤ L (Pi.single (B j) 1))
  intro i j out input
  have hin : Lemmata.FockCircuits.doubledEnergy input.val.val ≤ E := by
    have he : (Lemmata.FockCircuits.doubledEnergy input.val.val : ℤ) ≤ E := input.property
    exact_mod_cast he
  have hres := shifted_operator_identity ℤ L K (A i) (B j) out.val input.val d s
    (by simpa only [sourceEnergy_sort, hA, hB] using hd)
    (by simp only [sourceEnergy_sort, hA, hB]; omega)
    (by rwa [show -2 * s - 2 = 2 * (-s - 1) by ring])
  have hdiag (U : Index L) (b : ℤ) : diagonal ℤ L b (Pi.single U 1) =
      energyMode energy (matrix ℤ L (Pi.single U 1)) b := rfl
  rw [mul_comm (matrix _ _ _ _ _)]
  simpa only [Finset.length_sort, hcA, hcB, hB, multiplier, hdiag, Subtype.val_inj] using hres

end Crossing

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.ShiftedBlocks
section


/-!
# Assembly of the shifted crossing blocks

Appendix B indexes a block by the particle number and the two doubled source
energies. We extend both factors of each cut by zero at incompatible source
indices, concatenate their intermediate coordinates, and remove the integral
pairing by its inverse. Each cut retains its own set of intermediate states.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators

/-- The nonempty source states of doubled energy at most `H`. -/
abbrev CrossingState (n H : ℕ) := Σ m : Fin n, EnergySector n (m.val + 1) H

/-- The first coordinate is the particle number minus one. The other coordinates
are the doubled energies of the two operator indices. -/
abbrev CrossingBlock (n H : ℕ) := Fin n × Fin (H + 1) × Fin (H + 1)

/-- The doubled energy of a crossing source state, viewed as a grade between zero and the
cutoff. -/
def sourceGrade {n H : ℕ} (i : CrossingState n H) : Fin (H + 1) :=
  ⟨doubledSectorEnergy i.2.val, Nat.lt_succ_of_le i.2.property⟩

/-- The exponent of the multiplier `(z - w)^L` for this block. For an inhabited block it is the
sum of the two source energies minus one. -/
def blockPoleDegree {n H : ℕ} (t : CrossingBlock n H) : ℕ :=
  (t.2.1.val + t.2.2.val) / 2 - 1

/-- A source state belongs to the row block when its particle number and doubled energy agree
with the first source index of the block. -/
def isBlockRow {n H : ℕ} (t : CrossingBlock n H) (i : CrossingState n H) : Prop :=
  (t.1, t.2.1) = (i.1, sourceGrade i)

/-- A source state belongs to the column block when its particle number and doubled energy
agree with the second source index of the block. -/
def isBlockColumn {n H : ℕ} (t : CrossingBlock n H) (i : CrossingState n H) : Prop :=
  (t.1, t.2.2) = (i.1, sourceGrade i)

/-- The source states with the particle number and row energy specified by the crossing block. -/
abbrev BlockRows {n H : ℕ} (t : CrossingBlock n H) := {i // isBlockRow t i}
/-- The source states with the particle number and column energy specified by the crossing
block. -/
abbrev BlockColumns {n H : ℕ} (t : CrossingBlock n H) := {j // isBlockColumn t j}

/-- Each intermediate coordinate retains its block and its binomial index. -/
abbrev BlockCoordinates (n H : ℕ) (M : Type*) :=
  Σ t : CrossingBlock n H, Fin (blockPoleDegree t + 1) × M

theorem blockCoordinates_card_le (n H : ℕ) (M : Type*) [Fintype M] :
    Fintype.card (BlockCoordinates n H M) ≤ n * (H + 1)^3 * Fintype.card M := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : CrossingBlock n H, (H + 1) * Fintype.card M := by
      apply Finset.sum_le_sum
      intro t _
      rw [Fintype.card_prod, Fintype.card_fin]
      apply Nat.mul_le_mul_right
      have := t.2.1.isLt
      have := t.2.2.isLt
      unfold blockPoleDegree
      omega
    _ = _ := by simp [CrossingBlock]; ring

/-- The local decomposition on the block tagged by `t`. It uses the two opposite
orders of the input and output state, with the binomial index ranging to its
actual pole degree. -/
def BlockDecomposition {n H : ℕ} (t : CrossingBlock n H)
    (Y K L : Type*) [Fintype K] [Fintype L] [DecidableEq Y] : Prop :=
  ∃ (a : Fin (blockPoleDegree t + 1) × K → BlockRows t → Y → ℤ)
    (b : Fin (blockPoleDegree t + 1) × K → BlockColumns t → Y → ℤ)
    (c : Fin (blockPoleDegree t + 1) × L → BlockRows t → Y → ℤ)
    (d : Fin (blockPoleDegree t + 1) × L → BlockColumns t → Y → ℤ),
    ∀ i j α β, ∑ k, a k i α * b k j β + ∑ l, c l i β * d l j α =
      crossingPairing n H i.val j.val * (if α = β then 1 else 0)

private noncomputable def extendByZero {X Y : Type*} {p : X → Prop}
    (f : {x // p x} → Y → ℤ) (x : X) (y : Y) : ℤ := by
  classical
  exact if h : p x then f ⟨x, h⟩ y else 0

/-- Concatenate the local factorizations and apply the inverse of the signed
integral pairing. The first summand factors on `(i, α) | (j, β)` and the second
on `(i, β) | (j, α)`. -/
theorem assembleCrossingBlocks (n H : ℕ) (Y K L : Type*)
    [Fintype K] [Fintype L] [DecidableEq Y]
    (blocks : ∀ t : CrossingBlock n H, BlockDecomposition t Y K L) :
    ∃ (a b : BlockCoordinates n H K → CrossingState n H → Y → ℤ)
      (c d : BlockCoordinates n H L → CrossingState n H → Y → ℤ),
      ∀ i j α β, ∑ k, a k i α * b k j β + ∑ l, c l i β * d l j α =
        (if i = j then 1 else 0) * (if α = β then 1 else 0) := by
  classical
  unfold BlockDecomposition at blocks
  choose a b c d hblock using blocks
  let a' (v : BlockCoordinates n H K) := extendByZero (a v.1 v.2)
  let b' (v : BlockCoordinates n H K) := extendByZero (b v.1 v.2)
  let c' (v : BlockCoordinates n H L) := extendByZero (c v.1 v.2)
  let d' (v : BlockCoordinates n H L) := extendByZero (d v.1 v.2)
  suffices h : ∀ i j α β, ∑ k, a' k i α * b' k j β + ∑ l, c' l i β * d' l j α =
      crossingPairing n H i j * (if α = β then 1 else 0) by
    obtain ⟨a'', c'', h'⟩ :=
      normalizeCrossing a' b' c' d' _ (crossingPairing_isUnit n H) h
    exact ⟨a'', b', c'', d', h'⟩
  intro i j α β
  rw [Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  let t₀ : CrossingBlock n H := (i.1, sourceGrade i, sourceGrade j)
  have off (t : CrossingBlock n H) (h : t ≠ t₀ ∨ i.1 ≠ j.1) :
      ¬(isBlockRow t i ∧ isBlockColumn t j) := by
    rintro ⟨hr, hc⟩
    obtain ⟨hm, he⟩ := Prod.mk.inj hr
    obtain ⟨hm', he'⟩ := Prod.mk.inj hc
    have ht : t = t₀ := Prod.ext hm (Prod.ext he he')
    exact h.elim (· ht) (· (hm.symm.trans hm'))
  have zero (t : CrossingBlock n H) (ht : ¬(isBlockRow t i ∧ isBlockColumn t j)) :
      ∑ k, a' ⟨t, k⟩ i α * b' ⟨t, k⟩ j β +
        ∑ l, c' ⟨t, l⟩ i β * d' ⟨t, l⟩ j α = 0 := by
    by_cases hr : isBlockRow t i
    · have hc : ¬isBlockColumn t j := fun hc => ht ⟨hr, hc⟩
      simp [b', d', extendByZero, hc]
    · simp [a', c', extendByZero, hr]
  by_cases hij : i.1 = j.1
  · rw [Finset.sum_eq_single t₀]
    · have hr : isBlockRow t₀ i := rfl
      have hc : isBlockColumn t₀ j := Prod.ext hij rfl
      simpa only [a', b', c', d', extendByZero, dite_eq_left hr, dite_eq_left hc] using
        hblock t₀ ⟨i, hr⟩ ⟨j, hc⟩ α β
    · intro t _ ht
      exact zero t (off t (.inl ht))
    · simp
  · rw [Finset.sum_eq_zero (fun t _ => zero t (off t (.inr hij)))]
    rcases i with ⟨mi, i⟩
    rcases j with ⟨mj, j⟩
    rw [crossingPairing, Matrix.blockDiagonal'_apply_ne _ _ _ hij, zero_mul]


open Lemmata.FockCircuits.FiniteIdentity

/-- Finite-mode states of doubled energy at most `B`. -/
abbrev CrossingCutoff (N : ℕ) (B : ℤ) :=
  Cutoff (fun i : Index N => (Lemmata.FockCircuits.doubledEnergy i.val : ℤ)) B

private theorem degree_of_inhabited_block {n H : ℕ} {t : CrossingBlock n H}
    (i : BlockRows t) (j : BlockColumns t) :
    2 * blockPoleDegree t + 2 = t.2.1.val + t.2.2.val := by
  have hi := Prod.mk.inj i.property
  have hj := Prod.mk.inj j.property
  have he : t.2.1.val = doubledSectorEnergy i.val.2.val := congrArg Fin.val hi.2
  have he' : t.2.2.val = doubledSectorEnergy j.val.2.val := congrArg Fin.val hj.2
  have hm := congrArg Fin.val (hi.1.symm.trans hj.1)
  rw [blockPoleDegree, he, he', doubledSectorEnergy_eq, doubledSectorEnergy_eq]
  omega

/-- Integral crossing at a fixed energy cutoff and shift. The finite-mode
window contains the coefficient of both products, and the sizes of the two
intermediate spaces retain the signs of the shift. -/
theorem finiteShiftedCrossing (N B H E : ℕ) (s : ℤ)
    (hHN : H ≤ N) (hcut : E + B + H + 4 ≤ 2 * N)
    (hs : |2 * (-s - 1)| ≤ (B : ℤ)) :
    ∃ (a b : BlockCoordinates H H (CrossingCutoff N ((E : ℤ) + H + 2*s)) →
        CrossingState H H → CrossingCutoff N E → ℤ)
      (c d : BlockCoordinates H H (CrossingCutoff N ((E : ℤ) + H - 2*s)) →
        CrossingState H H → CrossingCutoff N E → ℤ),
      ∀ i j α β, ∑ k, a k i α * b k j β + ∑ l, c l i β * d l j α =
        (if i = j then 1 else 0) * (if α = β then 1 else 0) := by
  apply assembleCrossingBlocks
  intro t
  classical
  by_cases ht : Nonempty (BlockRows t × BlockColumns t)
  · obtain ⟨⟨i₀, j₀⟩⟩ := ht
    let A (i : BlockRows t) := sectorIndex hHN i.val.2.val
    let C (j : BlockColumns t) := sectorIndex hHN j.val.2.val
    have hA (i : BlockRows t) : Lemmata.FockCircuits.doubledEnergy (A i).val = t.2.1.val := by
      simp only [A, sectorIndex_energy]
      exact congrArg Fin.val (Prod.mk.inj i.property).2.symm
    have hC (j : BlockColumns t) : Lemmata.FockCircuits.doubledEnergy (C j).val = t.2.2.val := by
      simp only [C, sectorIndex_energy]
      exact congrArg Fin.val (Prod.mk.inj j.property).2.symm
    have hcA (i : BlockRows t) : (A i).val.card = t.1.val + 1 := by
      simp only [A, sectorIndex_card, (Prod.mk.inj i.property).1]
    have hcC (j : BlockColumns t) : (C j).val.card = t.1.val + 1 := by
      simp only [C, sectorIndex_card, (Prod.mk.inj j.property).1]
    obtain ⟨p, q, r, u, hf⟩ := fock_block_cuts N B H E t.2.1.val t.2.2.val
      (t.1.val + 1) (blockPoleDegree t) s A C hA hC hcA hcC
      (degree_of_inhabited_block i₀ j₀) (Nat.le_of_lt_succ t.2.1.isLt)
      (Nat.le_of_lt_succ t.2.2.isLt) hcut hs
    refine ⟨p, q, r, u, ?_⟩
    intro i j α β
    simpa only [A, C, vacuum_matrix_crossingPairing] using (hf i j α β).symm
  · exact ⟨0, 0, 0, 0, fun i j => (ht ⟨(i, j)⟩).elim⟩

end Crossing

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0119b
section


-- SOURCE OAI.Computability.VPVNP.ShiftedCrossing
section
/-!
# Integral factorizations for the two-wire crossing tensor

The wire labels are numbered from zero, and each of the two summands has its
own number of factor coordinates. The four integer arrays can be reduced into
any field without changing either cut.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open Filter
open scoped BigOperators Topology

/-- Two integral matrix factorizations, one on each of the two cuts of the
product of the two identity wires. -/
structure IntegralCrossing (x y plus minus : ℕ) where
  /-- The integer factor indexed by the first operator index `i` and output state `α` on the
  forward cut. -/
  leftPlus : Fin plus → Fin x → Fin y → ℤ
  /-- The integer factor indexed by the second operator index `j` and input state `β` on the
  forward cut. -/
  rightPlus : Fin plus → Fin x → Fin y → ℤ
  /-- The integer factor indexed by the first operator index `i` and input state `β` on the
  reversed cut. -/
  leftMinus : Fin minus → Fin x → Fin y → ℤ
  /-- The integer factor indexed by the second operator index `j` and output state `α` on the
  reversed cut. -/
  rightMinus : Fin minus → Fin x → Fin y → ℤ
  identity : ∀ i j α β,
    ∑ k, leftPlus k i α * rightPlus k j β + ∑ k, leftMinus k i β * rightMinus k j α =
      (if i = j then 1 else 0) * (if α = β then 1 else 0)

private noncomputable def padded {K X Y : Type*} [Fintype K] (r : ℕ)
    (f : K → X → Y → ℤ) (k : Fin r) (x : X) (y : Y) : ℤ :=
  if h : k.val < Fintype.card K then f ((Fintype.equivFin K).symm ⟨k.val, h⟩) x y else 0

private theorem padded_contraction {K X Y : Type*} [Fintype K] {r : ℕ}
    (hr : Fintype.card K ≤ r) (f g : K → X → Y → ℤ) (i j : X) (α β : Y) :
    ∑ k, padded r f k i α * padded r g k j β = ∑ k, f k i α * g k j β := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Fin.sum_trunc (hf := fun k => by simp [padded, Fin.natAdd])]
  simpa [padded] using (Fintype.equivFin K).symm.sum_comp (fun k => f k i α * g k j β)

/-- Convert the state and factor indices of an integral crossing to numbered
wires, padding each cut independently to its prescribed bound. -/
theorem integralCrossing_of_factors {X Y K L : Type*}
    [Fintype X] [Fintype Y] [Fintype K] [Fintype L] [DecidableEq X] [DecidableEq Y]
    {x y plus minus : ℕ} (hx : Fintype.card X = x) (hy : Fintype.card Y = y)
    (hk : Fintype.card K ≤ plus) (hl : Fintype.card L ≤ minus)
    (a b : K → X → Y → ℤ) (c d : L → X → Y → ℤ)
    (h : ∀ i j α β, ∑ k, a k i α * b k j β + ∑ k, c k i β * d k j α =
      (if i = j then 1 else 0) * (if α = β then 1 else 0)) :
    Nonempty (IntegralCrossing x y plus minus) := by
  let ex := (Fintype.equivFinOfCardEq hx).symm
  let ey := (Fintype.equivFinOfCardEq hy).symm
  refine ⟨⟨fun k i α => padded _ a k (ex i) (ey α),
    fun k j β => padded _ b k (ex j) (ey β), fun k i β => padded _ c k (ex i) (ey β),
    fun k j α => padded _ d k (ex j) (ey α), ?_⟩⟩
  intro i j α β
  rw [padded_contraction hk, padded_contraction hl, h]
  simp

/-- The same four integer factors give a decomposition of the two identity
wires over every field with the indicated flattening rank bounds. The first
tensor is flattened on `(i,α)|(j,β)` and the second on `(i,β)|(j,α)`. -/
theorem IntegralCrossing.flatteningRanks {x y plus minus : ℕ}
    (f : IntegralCrossing x y plus minus) (R : Type*) [Field R] :
    ∃ P M : Matrix (Fin x × Fin y) (Fin x × Fin y) R,
      P.rank ≤ plus ∧ M.rank ≤ minus ∧ ∀ i j α β,
        P (i,α) (j,β) + M (i,β) (j,α) =
          (if i = j then 1 else 0) * (if α = β then 1 else 0) := by
  let P : Matrix (Fin x × Fin y) (Fin x × Fin y) R :=
    fun a b => (↑(∑ k, f.leftPlus k a.1 a.2 * f.rightPlus k b.1 b.2) : R)
  let M : Matrix (Fin x × Fin y) (Fin x × Fin y) R :=
    fun a b => (↑(∑ k, f.leftMinus k a.1 a.2 * f.rightMinus k b.1 b.2) : R)
  refine ⟨P, M, ?_, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using
      factorization_rank (R := R) (fun k (p : Fin x × Fin y) => f.leftPlus k p.1 p.2)
        (fun k (p : Fin x × Fin y) => f.rightPlus k p.1 p.2)
  · simpa only [Fintype.card_fin] using
      factorization_rank (R := R) (fun k (p : Fin x × Fin y) => f.leftMinus k p.1 p.2)
        (fun k (p : Fin x × Fin y) => f.rightMinus k p.1 p.2)
  · intro i j α β
    dsimp only [P, M]
    rw [← Int.cast_add, f.identity]
    simp only [Int.cast_mul, apply_ite Int.cast, Int.cast_one, Int.cast_zero]


/-- Finite, integer form of the shifted crossing in doubled energy units.
The first wire omits the empty state, and the intermediate cutoffs differ by
twice the Laurent coefficient shift. -/
theorem integral_shifted_crossing (H E : ℕ) (s : ℤ) :
    Nonempty (IntegralCrossing (cutoffCount H - 1) (cutoffCount E)
      ((H+1)^4 * cutoffCount ((E : ℤ) + H + 2*s).toNat)
      ((H+1)^4 * cutoffCount ((E : ℤ) + H - 2*s).toNat)) := by
  let B := (2*(-s-1)).natAbs
  let N := E + B + H + 4
  have hs : |2*(-s-1)| ≤ (B : ℤ) := by simp [B]
  obtain ⟨a, b, c, d, hid⟩ := finiteShiftedCrossing N B H E s (by dsimp [N]; omega)
    (by dsimp [N]; omega) hs
  have bound (v : ℤ) : Fintype.card (BlockCoordinates H H (CrossingCutoff N v)) ≤
      (H+1)^4 * cutoffCount v.toNat := by
    apply (blockCoordinates_card_le H H (CrossingCutoff N v)).trans
    apply Nat.mul_le_mul _ (modeCutoff_card_le N v)
    calc
      H * (H+1)^3 ≤ (H+1) * (H+1)^3 := Nat.mul_le_mul_right _ (by omega)
      _ = (H+1)^4 := by ring
  exact integralCrossing_of_factors (crossingState_card H) (modeCutoff_card_eq N E (by dsimp [N]; omega))
    (bound _) (bound _) a b c d hid

/-- Theorem 3.1 of *VP and VNP differ over every field*. For two prescribed
wire rates and one signed shift, the same integer tensors work over every field.
The limits of the two factor bounds are distinct when the shift is nonzero.
The ordinary flattening ranks follow from `IntegralCrossing.flatteningRanks`. -/
theorem shiftedCrossing (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hlo : -(t^2+u^2) < δ) (hhi : δ < t^2+u^2) :
    ∃ x y plus minus : ℕ → ℕ,
      Tendsto (fun n : ℕ => Real.logb 2 (x n) / n) atTop (𝓝 t) ∧
      Tendsto (fun n : ℕ => Real.logb 2 (y n) / n) atTop (𝓝 u) ∧
      Tendsto (fun n : ℕ => Real.logb 2 (plus n) / n) atTop (𝓝 (Real.sqrt (t^2+u^2+δ))) ∧
      Tendsto (fun n : ℕ => Real.logb 2 (minus n) / n) atTop (𝓝 (Real.sqrt (t^2+u^2-δ))) ∧
      ∀ n, Nonempty (IntegralCrossing (x n) (y n) (plus n) (minus n)) := by
  obtain ⟨hx, hy, hr⟩ := shiftedCrossing_rates t u δ ht hu hlo hhi
  refine ⟨_, _, crossingFactorBound t u δ true, crossingFactorBound t u δ false,
    hx, hy, hr true, hr false, ?_⟩
  intro n
  simpa only [crossingFactorBound, Bool.false_eq_true, ↓reduceIte, add_comm
    (crossingEnergy t n : ℤ) (crossingEnergy u n : ℤ)] using
      integral_shifted_crossing (crossingEnergy t n) (crossingEnergy u n) (crossingShift δ n)

end Crossing

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.CrossingPlacement
section
/-!
# Placing the two crossing wires at tensor parties

The four roles in Lemma 3.2 are the positive and negative endpoints of the two
wires. An arbitrary map from roles to parties may put several endpoints at one
party. Its local basis retains a coordinate for each role at that party.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open VPVNP.WireTensor
open scoped BigOperators

/-- The two copies of `Bool` label the two wires. On either wire, `false` is
the positive endpoint and `true` is the negative endpoint. -/
abbrev Terminal := Bool ⊕ Bool

/-- Basis label carried by each terminal. -/
abbrev terminalBasis (x y : ℕ) : Terminal → Type
  | .inl _ => Fin x
  | .inr _ => Fin y

instance (x y : ℕ) (r : Terminal) : Fintype (terminalBasis x y r) := by
  cases r <;> exact inferInstanceAs (Fintype (Fin _))

variable {x y plus minus : ℕ} {J k : Type*}

/-- The first ordinary summand uses the cut pairing equal endpoint signs. -/
def plusArray (k : Type*) [Ring k] (f : IntegralCrossing x y plus minus) :
    WireTensor.Array k (terminalBasis x y) := fun z =>
  ∑ a, (f.leftPlus a (z (.inl false)) (z (.inr false)) : k) *
    (f.rightPlus a (z (.inl true)) (z (.inr true)) : k)

/-- The second ordinary summand pairs opposite endpoint signs. -/
def minusArray (k : Type*) [Ring k] (f : IntegralCrossing x y plus minus) :
    WireTensor.Array k (terminalBasis x y) := fun z =>
  ∑ a, (f.leftMinus a (z (.inl false)) (z (.inr true)) : k) *
    (f.rightMinus a (z (.inl true)) (z (.inr false)) : k)

/-- The chosen integral crossing factors sum to the product of the two
Kronecker deltas in any coefficient ring. -/
theorem plusArray_add_minusArray [Ring k] (f : IntegralCrossing x y plus minus)
    (z : (r : Terminal) → terminalBasis x y r) :
    plusArray k f z + minusArray k f z =
      (if (z (.inl false) : Fin x) = z (.inl true) then 1 else 0) *
      (if (z (.inr false) : Fin y) = z (.inr true) then 1 else 0) := by
  simpa only [plusArray, minusArray, map_add, map_mul, map_sum, apply_ite (Int.castRingHom k),
    map_one, map_zero, Int.coe_castRingHom] using congrArg (Int.castRingHom k)
    (f.identity (z (.inl false)) (z (.inl true)) (z (.inr false)) (z (.inr true)))

variable [Fintype J] [CommRing k]

/-- Product of the two identity wires at the designated parties. -/
noncomputable def terminalWires (p : Terminal → J) (x y : ℕ) : Tensor k J :=
  tensorProduct (wire (p (.inl false)) (p (.inl true)) (Fin x))
    (wire (p (.inr false)) (p (.inr true)) (Fin y))

private def terminalEquiv (p : Terminal → J) (x y : ℕ) (j : J) :
    (terminalWires (k := k) p x y).Basis j ≃
      ((r : Terminal) → j = p r → terminalBasis x y r) where
  toFun w
    | .inl false => w.1.1
    | .inl true => w.1.2
    | .inr false => w.2.1
    | .inr true => w.2.2
  invFun z := ((z (.inl false), z (.inl true)), z (.inr false), z (.inr true))
  left_inv _ := rfl
  right_inv z := by funext r; rcases r with (_ | _) | (_ | _) <;> rfl

/-- The direct sum of the two placed ordinary summands locally restricts to
the two-wire tensor. This covers arbitrary coincidences among all terminals. -/
theorem placed_crossing_restricts (p : Terminal → J) (f : IntegralCrossing x y plus minus) :
    Restricts (directSum (placedTensor p (terminalBasis x y) (plusArray k f))
      (placedTensor p (terminalBasis x y) (minusArray k f))) (terminalWires p x y) := by
  let P := placedTensor p (terminalBasis x y) (plusArray k f)
  let M := placedTensor p (terminalBasis x y) (minusArray k f)
  apply (directSum_restricts_add P.coeff M.coeff).trans
  apply (restricts_of_reindex (fun j => terminalEquiv p x y j) _).1
  intro z
  let coords : (r : Terminal) → terminalBasis x y r :=
    fun r => terminalEquiv p x y (p r) (z (p r)) r rfl
  change (terminalWires p x y).coeff z = plusArray k f coords + minusArray k f coords
  rw [plusArray_add_minusArray]
  have hxPlus : coords (.inl false) = (z (p (.inl false))).1.1 rfl := rfl
  have hxMinus : coords (.inl true) = (z (p (.inl true))).1.2 rfl := rfl
  have hyPlus : coords (.inr false) = (z (p (.inr false))).2.1 rfl := rfl
  have hyMinus : coords (.inr true) = (z (p (.inr true))).2.2 rfl := rfl
  simp only [terminalWires, tensorProduct, wire, hxPlus, hxMinus, hyPlus, hyMinus]
  split_ifs <;> simp_all

/-- Side of the two-center cut. The second cut reverses the ends of the Y wire. -/
def cutSide (flipY : Bool) : Terminal → Bool
  | .inl b => b
  | .inr b => b.xor flipY

/-- The four terminal wires to their respective centers and the wire carrying
the factorization index between the two centers. -/
noncomputable def crossingNetwork (p : Terminal → J) (center : Bool → J)
    (flipY : Bool) (x y rank : ℕ) : Tensor k J :=
  wireNetwork (cutSource p center) (cutTarget (cutSide flipY) center)
    (cutBasis (terminalBasis x y) (Fin rank))

/-- Realize the two shifted factors at independently placed pairs of centers.
A local restriction of the direct sum of the two wire networks gives the two
original identity wires at the four terminals. -/
theorem crossingNetworks_restricts (p : Terminal → J) (centerPlus centerMinus : Bool → J)
    (f : IntegralCrossing x y plus minus) :
    Restricts (directSum (crossingNetwork p centerPlus false x y plus)
      (crossingNetwork p centerMinus true x y minus)) (terminalWires (k := k) p x y) := by
  apply Restricts.trans _ (placed_crossing_restricts p f)
  apply directSum_restricts
  · exact cutFactorization_restricts p (cutSide false) centerPlus (terminalBasis x y) (Fin plus)
      (fun z a => (f.leftPlus a (z (.inl false) rfl) (z (.inr false) rfl) : k))
      (fun z a => (f.rightPlus a (z (.inl true) rfl) (z (.inr true) rfl) : k))
  · exact cutFactorization_restricts p (cutSide true) centerMinus (terminalBasis x y) (Fin minus)
      (fun z a => (f.leftMinus a (z (.inl false) rfl) (z (.inr true) rfl) : k))
      (fun z a => (f.rightMinus a (z (.inl true) rfl) (z (.inr false) rfl) : k))

end Crossing

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.CrossingSpectralBound
section
/-!
# Spectral bounds for the two shifted crossing cuts

Section 3.2 of *VP and VNP differ over every field* places four terminals and
two pairs of auxiliary centers at a single spectral point. The two cuts have
independent ranks. This file derives the numerical inequality in the wire
distances from the integral factors and local restrictions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open VPVNP.WireTensor
open scoped NNReal

variable {k J : Type*} [Field k] [Fintype J] (F : SpectralPoint k J)
variable {x y plus minus : ℕ}

/-- The sum of the spectral values of the two cut networks bounds the value
of the original wires, including when some of the wire dimensions vanish. -/
theorem crossing_value_le (p : Terminal → J) (cp cm : Bool → J)
    (f : IntegralCrossing x y plus minus) :
    F.value (terminalWires p x y) ≤ F.value (crossingNetwork p cp false x y plus) +
      F.value (crossingNetwork p cm true x y minus) :=
  (F.monotone (crossingNetworks_restricts p cp cm f)).trans_eq (F.value_directSum _ _)

private theorem card_fin_instance (n : ℕ) (inst : Fintype (Fin n)) :
    @Fintype.card (Fin n) inst = n := by
  exact (@Fintype.card_congr _ _ inst (Fin.fintype n) (Equiv.refl _)).trans (Fintype.card_fin n)

/-- The four terminal wires and one rank wire give the cost of either cut.
Reversing the second wire exchanges its assignments to the two centers. -/
theorem crossingNetwork_value (p : Terminal → J) (c : Bool → J) (flipY : Bool) {rank : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hr : 0 < rank) :
    (F.value (crossingNetwork p c flipY x y rank) : ℝ) =
      (x : ℝ) ^ (F.wireDistance (p (.inl false)) (c false) +
        F.wireDistance (p (.inl true)) (c true)) *
      (y : ℝ) ^ (F.wireDistance (p (.inr flipY)) (c false) +
        F.wireDistance (p (.inr (!flipY))) (c true)) *
      (rank : ℝ) ^ F.wireDistance (c false) (c true) := by
  have hx' : 0 < (x : ℝ) := Nat.cast_pos.mpr hx
  have hy' : 0 < (y : ℝ) := Nat.cast_pos.mpr hy
  let dims : Option Terminal → ℕ
    | none => rank
    | some (.inl _) => x
    | some (.inr _) => y
  have hcard (e : Option Terminal) :
      Fintype.card (cutBasis (terminalBasis x y) (Fin rank) e) = dims e := by
    rcases e with _ | (b | b) <;> exact card_fin_instance _ _
  unfold crossingNetwork
  rw [F.value_wireNetwork_eq_prod_rpow]
  · simp only [hcard, Fintype.prod_option, Fintype.prod_sum_type, Fintype.prod_bool]
    cases flipY <;>
      simp only [dims, cutSource, cutTarget, cutSide, Bool.xor_false, Bool.xor_true,
        Bool.not_true, Bool.not_false, Real.rpow_add hx', Real.rpow_add hy'] <;> ring
  · intro e
    rw [hcard]
    rcases e with _ | (b | b)
    · exact hr
    · exact hx
    · exact hy

/-- The spectral inequality used in the proof of norm rigidity. Both pairs
of centers and all four terminals may occupy arbitrary, even coincident,
parties at the same spectral point. The cut ranks need not agree. -/
theorem crossing_spectral_inequality (p : Terminal → J) (cp cm : Bool → J)
    (hx : 0 < x) (hy : 0 < y) (hp : 0 < plus) (hm : 0 < minus)
    (f : IntegralCrossing x y plus minus) :
    (x : ℝ) ^ F.wireDistance (p (.inl false)) (p (.inl true)) *
      (y : ℝ) ^ F.wireDistance (p (.inr false)) (p (.inr true)) ≤
    (x : ℝ) ^ (F.wireDistance (p (.inl false)) (cp false) +
      F.wireDistance (p (.inl true)) (cp true)) *
    (y : ℝ) ^ (F.wireDistance (p (.inr false)) (cp false) +
      F.wireDistance (p (.inr true)) (cp true)) *
    (plus : ℝ) ^ F.wireDistance (cp false) (cp true) +
    (x : ℝ) ^ (F.wireDistance (p (.inl false)) (cm false) +
      F.wireDistance (p (.inl true)) (cm true)) *
    (y : ℝ) ^ (F.wireDistance (p (.inr true)) (cm false) +
      F.wireDistance (p (.inr false)) (cm true)) *
    (minus : ℝ) ^ F.wireDistance (cm false) (cm true) := by
  have h := NNReal.coe_le_coe.mpr (crossing_value_le F p cp cm f)
  simpa only [terminalWires, F.value_tensorProduct, NNReal.coe_mul, NNReal.coe_add,
    F.value_wire_eq_rpow _ _ hx, F.value_wire_eq_rpow _ _ hy,
    crossingNetwork_value F p cp false hx hy hp, crossingNetwork_value F p cm true hx hy hm,
    Bool.not_true, Bool.not_false] using h

end Crossing

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.NormRigidity
section
/-!
# Norm rigidity from the shifted crossing

The two flattening bounds in Theorem 3.1 give a geometric inequality on the
cost of placing the auxiliary wire endpoints. This file derives Lemma 3.2's
inner-product conclusion from that inequality. If the dual quadratic bound
fails at smooth points, both costs strictly decrease along suitable directions.
Dense differentiability of the norm supplies supporting functionals and extends
the estimate to arbitrary vectors.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace NormRigidity

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm's derivative at the opposite vector is the opposite functional. -/
theorem norm_deriv_neg {y : E} {g : E →L[ℝ] ℝ} (hg : HasFDerivAt (‖·‖) g y) :
    HasFDerivAt (‖·‖) (-g) (-y) := by
  simpa using hg.hasFDerivAt_norm_smul_neg (show (-1 : ℝ) < 0 by norm_num)

private theorem normAlongMotion {x z : E} {f : E →L[ℝ] ℝ}
    (hf : HasFDerivAt (‖·‖) f x) :
    HasDerivAt (fun ε : ℝ => ‖x - ε • z‖) (-f z) 0 := by
  have hl : HasDerivAt (fun ε : ℝ => x - ε • z) (-z) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const z).const_sub x
  simpa [Function.comp_def] using hf.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)

/-- A negative derivative at zero forces a decrease for every sufficiently
small positive step, without any derivative assumptions away from zero. -/
theorem eventually_lt_of_deriv_neg {F : ℝ → ℝ} {d : ℝ}
    (hF : HasDerivAt F d 0) (hd : d < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε < F 0 := by
  filter_upwards [hF.tendsto_slope_zero_right.eventually (eventually_lt_nhds hd),
    self_mem_nhdsWithin] with ε hε hpos
  have hpos' : 0 < ε := hpos
  simp only [zero_add, smul_eq_mul] at hε
  by_contra! hle
  exact hε.not_ge (mul_nonneg (inv_nonneg.mpr hpos'.le) (sub_nonneg.mpr hle))

/-- A common movement of two endpoints decreases their weighted lengths even
after paying the linear cost for the new segment. -/
theorem weighted_norm_motion {x y : E} {f g : E →L[ℝ] ℝ}
    (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    {t u b : ℝ} {z : E} (hlt : b * ‖z‖ < (t • f + u • g) z) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ε * b * ‖z‖ < t * ‖x‖ + u * ‖y‖ := by
  have hF := (((normAlongMotion (z := z) hf).const_mul t).add
    ((normAlongMotion (z := z) hg).const_mul u)).add
    (((hasDerivAt_id' (0 : ℝ)).mul_const b).mul_const ‖z‖)
  have hd : t * (-f z) + u * (-g z) + 1 * b * ‖z‖ < 0 := by
    simp only [add_apply, smul_apply, smul_eq_mul] at hlt
    linarith
  simpa using eventually_lt_of_deriv_neg hF hd

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Norm derivatives approximate the norm from below in every direction. -/
theorem exists_norm_derivative_approx (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : E) (f : E →L[ℝ] ℝ), HasFDerivAt (‖·‖) f z ∧
      f z = ‖z‖ ∧ ‖f‖ ≤ 1 ∧ ‖x‖ - ε ≤ f x := by
  obtain ⟨z, hz, hxz⟩ := (dense_differentiableAt_norm (E := E)).exists_dist_lt x (half_pos hε)
  change DifferentiableAt ℝ (‖·‖) z at hz
  let f := fderiv ℝ (fun v : E => ‖v‖) z
  have hf : ‖f‖ ≤ 1 := NNReal.coe_one ▸
    norm_fderiv_le_of_lipschitz ℝ (x₀ := z) lipschitzWith_one_norm
  refine ⟨z, f, hz.hasFDerivAt, hz.fderiv_norm_self, hf, ?_⟩
  have hfxz : f z - f x ≤ ‖z - x‖ := calc
    f z - f x = f (z - x) := (map_sub f z x).symm
    _ ≤ ‖f (z - x)‖ := _root_.le_abs_self _
    _ ≤ ‖f‖ * ‖z - x‖ := f.le_opNorm _
    _ ≤ 1 * ‖z - x‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg _)
    _ = _ := one_mul _
  have hnxz : ‖x‖ - ‖z‖ ≤ ‖x - z‖ := norm_sub_norm_le x z
  rw [norm_sub_rev] at hfxz
  have hfz : f z = ‖z‖ := hz.fderiv_norm_self
  rw [dist_eq_norm] at hxz
  linarith

end

/-- The two crossing cuts use opposite partners at the terminal marked by `y`.
The central-wire costs are the two square roots in Theorem 3.1. -/
def CrossingPlacement (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∀ (x y zp zm : E) (t u δ : ℝ), 0 < t → 0 < u →
    -(t^2 + u^2) < δ → δ < t^2 + u^2 →
    t * ‖x‖ + u * ‖y‖ ≤ max
      (t * ‖x - zp‖ + u * ‖y - zp‖ + Real.sqrt (t^2 + u^2 + δ) * ‖zp‖)
      (t * ‖x - zm‖ + u * ‖-y - zm‖ + Real.sqrt (t^2 + u^2 - δ) * ‖zm‖)

private theorem witness_of_lt_norm (F : E →L[ℝ] ℝ) (c : ℝ) (hc : 0 ≤ c) (hF : c < ‖F‖) :
    ∃ z : E, c * ‖z‖ < F z := by
  by_contra! hall
  apply (not_lt_of_ge (F.opNorm_le_bound hc ?_)) hF
  intro z
  rw [Real.norm_eq_abs, abs_le]
  have hn := hall (-z)
  rw [map_neg, norm_neg] at hn
  exact ⟨by linarith, hall z⟩

private theorem choose_displacement {S A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hA₂ : A^2 ≤ 2*S) (hB₂ : B^2 ≤ 2*S)
    (hbad : 2*S < A^2 + B^2) :
    ∃ δ : ℝ, -S < δ ∧ δ < S ∧ Real.sqrt (S+δ) < A ∧ Real.sqrt (S-δ) < B := by
  let δ := (A^2 - B^2) / 2
  have h₁ : -S < δ := by dsimp [δ]; linarith
  have h₂ : δ < S := by dsimp [δ]; linarith
  refine ⟨δ, h₁, h₂, ?_, ?_⟩
  · apply (Real.sqrt_lt' (by nlinarith : 0 < A)).mpr
    dsimp [δ]
    linarith
  · apply (Real.sqrt_lt' (by nlinarith : 0 < B)).mpr
    dsimp [δ]
    linarith

private theorem norm_smul_le_scalar (f : E →L[ℝ] ℝ) {t : ℝ} (ht : 0 ≤ t) (hf : ‖f‖ ≤ 1) :
    ‖t • f‖ ≤ t := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  simpa using (mul_le_mul_of_nonneg_left hf ht)

/-- A strict failure of the dual norm inequality yields simultaneous strict descent
directions for the two crossing costs. -/
theorem crossing_descent_directions (f g : E →L[ℝ] ℝ) {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1)
    (hbad : 2 * (t^2 + u^2) < ‖t • f + u • g‖^2 + ‖t • f - u • g‖^2) :
    ∃ (δ : ℝ) (zp zm : E), -(t^2+u^2) < δ ∧ δ < t^2+u^2 ∧
      Real.sqrt (t^2+u^2+δ)*‖zp‖ < (t • f + u • g) zp ∧
      Real.sqrt (t^2+u^2-δ)*‖zm‖ < (t • f - u • g) zm := by
  have hn := add_le_add (norm_smul_le_scalar f ht.le hf) (norm_smul_le_scalar g hu.le hg)
  have hquad : (t+u)^2 ≤ 2*(t^2+u^2) := by nlinarith only [sq_nonneg (t-u)]
  have hplus : ‖t • f + u • g‖ ≤ t+u := (norm_add_le _ _).trans hn
  have hminus : ‖t • f - u • g‖ ≤ t+u := (norm_sub_le _ _).trans hn
  obtain ⟨δ, hδl, hδr, hp, hm⟩ := choose_displacement (norm_nonneg _) (norm_nonneg _)
    ((pow_le_pow_left₀ (norm_nonneg _) hplus 2).trans hquad)
    ((pow_le_pow_left₀ (norm_nonneg _) hminus 2).trans hquad) hbad
  obtain ⟨zp, hzp⟩ := witness_of_lt_norm _ _ (Real.sqrt_nonneg _) hp
  obtain ⟨zm, hzm⟩ := witness_of_lt_norm _ _ (Real.sqrt_nonneg _) hm
  exact ⟨δ, zp, zm, hδl, hδr, hzp, hzm⟩

/-- A placement satisfying the crossing inequality forces the dual quadratic
estimate on any two derivatives of the norm, as in equation (3.1). -/
theorem dual_bound_of_placement (hp : CrossingPlacement E) (x y : E)
    (f g : E →L[ℝ] ℝ) (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    (hf' : ‖f‖ ≤ 1) (hg' : ‖g‖ ≤ 1) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    ‖t • f + u • g‖^2 + ‖t • f - u • g‖^2 ≤ 2 * (t^2 + u^2) := by
  rcases ht.eq_or_lt with h | ht
  · subst t
    have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_smul_le_scalar g hu hg') 2
    simpa only [zero_smul, zero_add, zero_sub, norm_neg, zero_pow (by decide : 2 ≠ 0), two_mul]
      using add_le_add hle hle
  rcases hu.eq_or_lt with h | hu
  · subst u
    have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_smul_le_scalar f ht.le hf') 2
    simpa only [zero_smul, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), two_mul]
      using add_le_add hle hle
  by_contra! hbad
  obtain ⟨δ, zp, zm, hδl, hδr, hz, hw⟩ := crossing_descent_directions f g ht hu hf' hg' hbad
  have hw' : √(t^2 + u^2 - δ) * ‖zm‖ < (t • f + u • (-g)) zm := by
    simpa [sub_eq_add_neg] using hw
  have hnear : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hplus, hminus⟩ :=
    (hnear.and ((weighted_norm_motion hf hg hz).and
      (weighted_norm_motion hf (norm_deriv_neg hg) hw'))).exists
  have hpos : 0 < ε := hε
  have hplacement := hp x y (ε • zp) (ε • zm) t u δ ht hu hδl hδr
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hpos] at hplacement
  rw [norm_neg] at hminus
  rw [le_max_iff] at hplacement
  rcases hplacement with h | h <;> linarith

section

private theorem eval_le_squares (f : E →L[ℝ] ℝ) (x : E) :
    f x ≤ ‖f‖ ^ 2 / 4 + ‖x‖ ^ 2 := by
  have h := (le_abs_self (f x)).trans (f.le_opNorm x)
  nlinarith only [h, sq_nonneg (‖f‖ - 2 * ‖x‖)]

variable (D : Set (E →L[ℝ] ℝ))
    (hD : ∀ x : E, ∀ ε : ℝ, 0 < ε → ∃ f ∈ D, ‖f‖ ≤ 1 ∧ ‖x‖ - ε ≤ f x)
    (hdual : ∀ f ∈ D, ∀ g ∈ D, ∀ t u : ℝ, 0 ≤ t → 0 ≤ u →
      ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2))

include hD hdual in
/-- The two dual combinations bound the weighted evaluations at `a + b` and `a - b`.
Approximate support functionals then give the upper half of the parallelogram law. -/
theorem parallelogram_le_of_dual_bound (a b : E) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  let t := ‖a + b‖
  let u := ‖a - b‖
  have ht : 0 ≤ t := norm_nonneg _
  have hu : 0 ≤ u := norm_nonneg _
  change t ^ 2 + u ^ 2 ≤ _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ := ε / (2 * (t + u) + 1)
  have hpos : 0 < 2 * (t + u) + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hpos
  have hscale : δ * (2 * (t + u) + 1) = ε := div_mul_cancel₀ ε hpos.ne'
  obtain ⟨f, hf, _, hfx⟩ := hD (a + b) δ hδ
  obtain ⟨g, hg, _, hgy⟩ := hD (a - b) δ hδ
  change t - δ ≤ f (a + b) at hfx
  change u - δ ≤ g (a - b) at hgy
  have happrox := add_le_add (mul_le_mul_of_nonneg_left hfx ht)
    (mul_le_mul_of_nonneg_left hgy hu)
  have heval := add_le_add (eval_le_squares (t • f + u • g) a)
    (eval_le_squares (t • f - u • g) b)
  simp only [map_add, map_sub] at happrox
  simp only [add_apply, sub_apply,
    smul_apply, smul_eq_mul] at heval
  linarith only [happrox, heval, hdual f hf g hg t u ht hu, hscale, hδ]

include hD hdual in
/-- Applying the upper parallelogram estimate to the sum and difference gives equality. -/
theorem parallelogram_of_dual_bound (a b : E) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  apply le_antisymm (parallelogram_le_of_dual_bound D hD hdual a b)
  have h := parallelogram_le_of_dual_bound D hD hdual (a + b) (a - b)
  have ha : a + b + (a - b) = (2 : ℝ) • a := by rw [two_smul]; abel
  have hb : a + b - (a - b) = (2 : ℝ) • b := by rw [two_smul]; abel
  rw [ha, hb, norm_smul, norm_smul] at h
  norm_num at h
  linarith only [h]

include hD hdual in
/-- The real norm comes from an inner product whenever its approximate support
functionals satisfy the dual estimate (3.1). -/
theorem innerProduct_of_dual_bound : Nonempty (InnerProductSpace ℝ E) := by
  exact ⟨InnerProductSpace.ofNorm ℝ fun a b ↦ by
    simpa only [sq] using parallelogram_of_dual_bound D hD hdual a b⟩

end

/-- The geometric implication of Lemma 3.2. In a finite-dimensional real
space the two crossing placement costs force the given norm to be Euclidean. -/
theorem innerProduct_of_placement [FiniteDimensional ℝ E] (hp : CrossingPlacement E) :
    Nonempty (InnerProductSpace ℝ E) := by
  let D : Set (E →L[ℝ] ℝ) := {f | ‖f‖ ≤ 1 ∧ ∃ x, HasFDerivAt (‖·‖) f x}
  apply innerProduct_of_dual_bound D
  · intro v ε hε
    obtain ⟨z, f, hz, _, hf, hv⟩ := exists_norm_derivative_approx v hε
    exact ⟨f, ⟨hf, z, hz⟩, hf, hv⟩
  · rintro f ⟨hf, x, hx⟩ g ⟨hg, y, hy⟩ t u ht hu
    exact dual_bound_of_placement hp x y f g hx hy hf hg ht hu

/-- The cost of adding two tensor summands contributes at most one bit beyond
the larger base-two exponent. -/
theorem exponent_le_max_add_one {A P Q : ℝ}
    (h : (2 : ℝ)^A ≤ (2 : ℝ)^P + (2 : ℝ)^Q) : A ≤ max P Q + 1 := by
  apply (Real.rpow_le_rpow_left_iff (show (1 : ℝ) < 2 by norm_num)).mp
  calc
    (2 : ℝ)^A ≤ (2 : ℝ)^P + (2 : ℝ)^Q := h
    _ ≤ (2 : ℝ)^(max P Q) + (2 : ℝ)^(max P Q) := add_le_add
      ((Real.rpow_le_rpow_left_iff (by norm_num)).mpr (le_max_left P Q))
      ((Real.rpow_le_rpow_left_iff (by norm_num)).mpr (le_max_right P Q))
    _ = (2 : ℝ)^(max P Q + 1) := by rw [Real.rpow_add_one (by norm_num)]; ring

/-- For two exponentially scaled wire costs, subadditivity implies that the
target rate is bounded by the larger limiting cost. -/
theorem limit_le_max_of_two_powers {A P Q : ℕ → ℝ} {a p q : ℝ}
    (hA : Tendsto A atTop (𝓝 a)) (hP : Tendsto P atTop (𝓝 p)) (hQ : Tendsto Q atTop (𝓝 q))
    (h : ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ) * A n) ≤
      (2 : ℝ)^((n : ℝ) * P n) + (2 : ℝ)^((n : ℝ) * Q n)) : a ≤ max p q := by
  have hlim : Tendsto (fun n : ℕ => max (P n) (Q n) + 1 / n) atTop (𝓝 (max p q)) := by
    simpa using (hP.max hQ).add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  apply le_of_tendsto_of_tendsto hA hlim
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hbound := exponent_le_max_add_one hn
  rw [← mul_max_of_nonneg _ _ hn'.le] at hbound
  apply (mul_le_mul_iff_right₀ hn').mp
  rwa [mul_add, mul_one_div_cancel hn'.ne']

private theorem pow_scaled_log_rate {n : ℕ} {d : ℝ} (hn : 0 < n) (hd : 0 < d) (c : ℝ) :
    (2 : ℝ)^((n : ℝ) * (c * (Real.logb 2 d / n))) = d^c := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show (n : ℝ) * (c * (Real.logb 2 d / n)) = Real.logb 2 d * c by field_simp]
  rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hd]

/-- The four-terminal wire inequality at a common realization scale. The
two original wires have terminal-to-terminal lengths `2*x0` and `2*y0`. In each placement
the terminal links have lengths `xp,yp` or `xm,ym` and the two centers have
distances `2*ep` and `2*em`. The two crossing ranks may have different exponential rates. -/
theorem crossingPlacement_cost_limit {X Y Rplus Rminus : ℕ → ℕ}
    {t u rp rm σ x0 y0 ep em xp yp xm ym : ℝ} (hσ : 0 < σ)
    (hX : Tendsto (fun n : ℕ => Real.logb 2 (X n) / n) atTop (𝓝 t))
    (hY : Tendsto (fun n : ℕ => Real.logb 2 (Y n) / n) atTop (𝓝 u))
    (hp : Tendsto (fun n : ℕ => Real.logb 2 (Rplus n) / n) atTop (𝓝 rp))
    (hm : Tendsto (fun n : ℕ => Real.logb 2 (Rminus n) / n) atTop (𝓝 rm))
    (hpos : ∀ᶠ n in atTop, 0 < X n ∧ 0 < Y n ∧ 0 < Rplus n ∧ 0 < Rminus n)
    (hcost : ∀ᶠ n in atTop,
      (X n : ℝ)^(2*σ*x0) * (Y n : ℝ)^(2*σ*y0) ≤
      (X n : ℝ)^(2*σ*xp) * (Y n : ℝ)^(2*σ*yp) * (Rplus n : ℝ)^(2*σ*ep) +
      (X n : ℝ)^(2*σ*xm) * (Y n : ℝ)^(2*σ*ym) * (Rminus n : ℝ)^(2*σ*em)) :
    t * x0 + u * y0 ≤ max (t * xp + u * yp + ep * rp) (t * xm + u * ym + em * rm) := by
  have bound := limit_le_max_of_two_powers
    ((hX.const_mul (2*σ*x0)).add (hY.const_mul (2*σ*y0)))
    (((hX.const_mul (2*σ*xp)).add (hY.const_mul (2*σ*yp))).add (hp.const_mul (2*σ*ep)))
    (((hX.const_mul (2*σ*xm)).add (hY.const_mul (2*σ*ym))).add (hm.const_mul (2*σ*em))) (by
      filter_upwards [hpos, hcost, eventually_gt_atTop (0 : ℕ)] with n hn hc hnpos
      obtain ⟨hx, hy, hplus, hminus⟩ := hn
      have hx' : 0 < (X n : ℝ) := by exact_mod_cast hx
      have hy' : 0 < (Y n : ℝ) := by exact_mod_cast hy
      have hp' : 0 < (Rplus n : ℝ) := by exact_mod_cast hplus
      have hm' : 0 < (Rminus n : ℝ) := by exact_mod_cast hminus
      simpa only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, mul_add,
        Real.rpow_add (show (0 : ℝ) < 2 by norm_num), pow_scaled_log_rate hnpos hx',
        pow_scaled_log_rate hnpos hy', pow_scaled_log_rate hnpos hp', pow_scaled_log_rate hnpos hm']
        using hc)
  apply (mul_le_mul_iff_right₀ (show 0 < 2*σ by positivity)).mp
  rw [mul_max_of_nonneg _ _ (show 0 ≤ 2*σ by positivity)]
  ring_nf at bound ⊢
  exact bound

/-- The spectral inequality for the two placements of a finite, integer crossing.
The shared scale belongs to the realization of the eight points. -/
def FiniteCrossingCost (x y zp zm : E) (σ : ℝ) : Prop :=
  ∀ {X Y P M : ℕ}, 0 < X → 0 < Y → 0 < P → 0 < M →
    Crossing.IntegralCrossing X Y P M →
    (X : ℝ)^(2*σ*‖x‖) * (Y : ℝ)^(2*σ*‖y‖) ≤
      (X : ℝ)^(2*σ*‖x-zp‖) * (Y : ℝ)^(2*σ*‖y-zp‖) * (P : ℝ)^(2*σ*‖zp‖) +
      (X : ℝ)^(2*σ*‖x-zm‖) * (Y : ℝ)^(2*σ*‖-y-zm‖) * (M : ℝ)^(2*σ*‖zm‖)

private theorem eventually_pos_of_log_rate {D : ℕ → ℕ} {d : ℝ} (hd : 0 < d)
    (hD : Tendsto (fun n : ℕ => Real.logb 2 (D n) / n) atTop (𝓝 d)) :
    ∀ᶠ n in atTop, 0 < D n := by
  filter_upwards [hD.eventually_const_lt hd] with n hn
  by_contra! h
  rw [Nat.le_zero.mp h] at hn
  simp at hn

omit [NormedSpace ℝ E] in
/-- Theorem 3.1 turns the finite wire-cost inequality at one common realization
scale into the two geometric placement costs of Lemma 3.2. -/
theorem crossingPlacement_of_finiteCosts
    (hcost : ∀ x y zp zm : E, ∃ σ : ℝ, 0 < σ ∧ FiniteCrossingCost x y zp zm σ) :
    CrossingPlacement E := by
  intro x y zp zm t u δ ht hu hδl hδr
  obtain ⟨σ, hσ, hwire⟩ := hcost x y zp zm
  obtain ⟨X, Y, P, M, hX, hY, hP, hM, hfactors⟩ := Crossing.shiftedCrossing t u δ ht hu hδl hδr
  have hpos := (eventually_pos_of_log_rate ht hX).and ((eventually_pos_of_log_rate hu hY).and
    ((eventually_pos_of_log_rate (Real.sqrt_pos.mpr (by linarith)) hP).and
     (eventually_pos_of_log_rate (Real.sqrt_pos.mpr (by linarith)) hM)))
  have h := crossingPlacement_cost_limit (x0 := ‖x‖) (y0 := ‖y‖) (ep := ‖zp‖) (em := ‖zm‖)
    (xp := ‖x-zp‖) (yp := ‖y-zp‖) (xm := ‖x-zm‖) (ym := ‖-y-zm‖) hσ hX hY hP hM hpos (by
      filter_upwards [hpos] with n ⟨hx, hy, hp, hm⟩
      exact hwire hx hy hp hm (hfactors n).some)
  simpa only [mul_comm ‖zp‖, mul_comm ‖zm‖] using h

/-- A translate of one positive rescaling of a finite configuration lies
entirely in any prescribed nonempty open set. -/
theorem exists_homothety_mem {ι : Type*} [Finite ι] (p : ι → E) {U : Set E}
    (hU : IsOpen U) (hU' : U.Nonempty) :
    ∃ c : E, ∃ r : ℝ, 0 < r ∧ ∀ i, c + r • p i ∈ U := by
  obtain ⟨c, hc⟩ := hU'
  have hi (i : ι) : ∀ᶠ r in 𝓝[>] (0 : ℝ), c + r • p i ∈ U := by
    have hcont : Continuous (fun r : ℝ => c + r • p i) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hlim : Tendsto (fun r : ℝ => c + r • p i) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
      simpa [ContinuousWithinAt] using hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)
    exact hlim.eventually (hU.mem_nhds hc)
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hp⟩ := (hpos.and (eventually_all.mpr hi)).exists
  exact ⟨c, r, hr, hp⟩

/-- A translated positive rescaling multiplies every pair distance by its scale. -/
theorem dist_homothety (c x y : E) {r : ℝ} (hr : 0 ≤ r) :
    dist (c + r • x) (c + r • y) = r * dist x y := by
  simp [dist_smul₀, Real.norm_of_nonneg hr]

/-- The two possible placements use eight roles. Roles 0 and 1 are the endpoints
of the first wire, 2 and 3 those of the second wire, and the last four are the
two pairs of auxiliary centers. The distances may vanish between distinct roles. -/
def EightPointCrossingCost (d : Fin 8 → Fin 8 → ℝ) : Prop :=
  ∀ {X Y P M : ℕ}, 0 < X → 0 < Y → 0 < P → 0 < M → Crossing.IntegralCrossing X Y P M →
    (X : ℝ)^(d 0 1) * (Y : ℝ)^(d 2 3) ≤
      (X : ℝ)^(d 0 4 + d 1 5) * (Y : ℝ)^(d 2 4 + d 3 5) * (P : ℝ)^(d 4 5) +
      (X : ℝ)^(d 0 6 + d 1 7) * (Y : ℝ)^(d 3 6 + d 2 7) * (M : ℝ)^(d 6 7)

private theorem dist_to_neg (x : E) : dist x (-x) = 2 * ‖x‖ := by
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ x, norm_smul]
  norm_num

/-- From scaled spectral costs on every finite configuration in an open set,
obtain the two placement inequalities on the whole normed space. -/
theorem placement_of_local_costs {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (hcost : ∀ p : Fin 8 → E, (∀ i, p i ∈ U) →
      ∃ σ : ℝ, 0 < σ ∧ EightPointCrossingCost (fun i j => σ * dist (p i) (p j))) :
    CrossingPlacement E := by
  apply crossingPlacement_of_finiteCosts
  intro x y zp zm
  let p : Fin 8 → E := ![x, -x, y, -y, zp, -zp, zm, -zm]
  obtain ⟨c, r, hr, hc⟩ := exists_homothety_mem p hU hne
  obtain ⟨σ, hσ, hp⟩ := hcost (fun i => c + r • p i) hc
  refine ⟨σ*r, mul_pos hσ hr, ?_⟩
  intro X Y P M hx hy hP hM factor
  have hh := hp hx hy hP hM factor
  simp only [dist_homothety c _ _ hr.le] at hh
  change (X : ℝ)^(σ*(r*dist x (-x))) * (Y : ℝ)^(σ*(r*dist y (-y))) ≤
    (X : ℝ)^(σ*(r*dist x zp)+σ*(r*dist (-x) (-zp))) *
      (Y : ℝ)^(σ*(r*dist y zp)+σ*(r*dist (-y) (-zp))) * (P : ℝ)^(σ*(r*dist zp (-zp))) +
    (X : ℝ)^(σ*(r*dist x zm)+σ*(r*dist (-x) (-zm))) *
      (Y : ℝ)^(σ*(r*dist (-y) zm)+σ*(r*dist y (-zm))) * (M : ℝ)^(σ*(r*dist zm (-zm))) at hh
  have hflip : dist y (-zm) = dist (-y) zm := by simpa using (dist_neg_neg y (-zm)).symm
  simp only [dist_to_neg, dist_neg_neg, hflip] at hh
  simp only [dist_eq_norm] at hh
  convert hh using 1 <;> ring_nf

/-- A finite-dimensional norm is Euclidean if some nonempty open set satisfies
the two finite crossing costs at a common scale for every eight-point configuration. -/
theorem innerProduct_of_local_costs [FiniteDimensional ℝ E] {U : Set E}
    (hU : IsOpen U) (hne : U.Nonempty)
    (hcost : ∀ p : Fin 8 → E, (∀ i, p i ∈ U) →
      ∃ σ : ℝ, 0 < σ ∧ EightPointCrossingCost (fun i j => σ * dist (p i) (p j))) :
    Nonempty (InnerProductSpace ℝ E) :=
  innerProduct_of_placement (placement_of_local_costs hU hne hcost)

/-- A spectral point bounds the finite cost at any eight labelled tensor parties. -/
theorem eightPointCost_of_spectrum {k J : Type*} [Field k] [Fintype J]
    (F : WireTensor.SpectralPoint k J) (label : Fin 8 → J) :
    EightPointCrossingCost (fun i j => F.wireDistance (label i) (label j)) := by
  intro X Y P M hx hy hp hm f
  let term : Crossing.Terminal → J :=
    Sum.elim (fun b => if b then label 1 else label 0) (fun b => if b then label 3 else label 2)
  let cp := fun b : Bool => if b then label 5 else label 4
  let cm := fun b : Bool => if b then label 7 else label 6
  exact Crossing.crossing_spectral_inequality F term cp cm hx hy hp hm f

/-- Lemma 3.2. If each finite subset of a nonempty open set in a real normed
space is realized up to scale by spectral wires over the fixed field, the
space's norm comes from an inner product. The proof works in every finite
dimension, including the real normed planes of the lemma. -/
theorem norm_rigidity (k : Type*) [Field k] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) (hUn : U.Nonempty)
    (h : ∀ S : Finset E, (↑S : Set E) ⊆ U →
      WireTensor.RealizableUpToScale k (fun i j : S => dist i.val j.val)) :
    Nonempty (InnerProductSpace ℝ E) := by
  classical
  apply innerProduct_of_local_costs hU hUn
  intro p hp
  let S : Finset E := Finset.univ.image p
  have hSU : (↑S : Set E) ⊆ U := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hp i
  let l : Fin 8 → S := fun i => ⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ _)⟩
  obtain ⟨w⟩ := (h S hSU).relabel l
  refine ⟨w.scale⁻¹, inv_pos.mpr w.scale_pos, ?_⟩
  have hd (i j : Fin 8) : w.scale⁻¹ * dist (p i) (p j) = w.spectrum.wireDistance (w.label i) (w.label j) := by
    have hd' : dist (p i) (p j) = w.scale * w.spectrum.wireDistance (w.label i) (w.label j) :=
      w.distances i j
    rw [hd', inv_mul_cancel_left₀ w.scale_pos.ne']
  simp only [hd]
  intro X Y P M hx hy hp hm f
  exact eightPointCost_of_spectrum w.spectrum w.label hx hy hp hm f

end NormRigidity

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralSectorQuadratic
section
/-!
# Euclidean distances of possibly degenerate spectral sectors

Section 4.1 obtains a seminorm on the coordinate plane of a sector. Realizing
the distances on any nonempty open set forces its square to be a positive
semidefinite quadratic form, including when some directions have zero length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

universe u

/-- The separation quotient of a finite-dimensional seminormed space inherits an
inner product if its eight-point distances are realizable by spectral wires. -/
theorem exists_normPreserving_map_of_realizable
    {E : Type u} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (k : Type*) [Field k] (p : Seminorm ℝ E)
    (h : ∀ a : Fin 8 → E,
      WireTensor.RealizableUpToScale k (fun i j => p (a i - a j))) :
    ∃ (Q : Type u) (_ : NormedAddCommGroup Q) (_ : InnerProductSpace ℝ Q) (f : E →ₗ[ℝ] Q),
      ∀ x, ‖f x‖ = p x := by
  let : SeminormedAddCommGroup E := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace ℝ E := { norm_smul_le := fun a x => (map_smul_eq_mul p a x).le }
  let Q := SeparationQuotient E
  let f : E →ₗ[ℝ] Q := (SeparationQuotient.mkCLM ℝ E).toLinearMap
  have hsur : Function.Surjective f := SeparationQuotient.surjective_mk
  let : FiniteDimensional ℝ Q := FiniteDimensional.of_surjective f hsur
  have hf (x : E) : ‖f x‖ = p x := rfl
  obtain ⟨innerQ⟩ := NormRigidity.innerProduct_of_local_costs (E := Q) isOpen_univ Set.univ_nonempty (by
    intro a _
    choose x hx using fun i => hsur (a i)
    obtain ⟨w⟩ := h x
    refine ⟨w.scale⁻¹, inv_pos.mpr w.scale_pos, ?_⟩
    have hd (i j : Fin 8) : w.scale⁻¹ * dist (a i) (a j) =
        w.spectrum.wireDistance (w.label i) (w.label j) := by
      rw [dist_eq_norm, ← hx i, ← hx j, ← map_sub, hf, w.distances,
        inv_mul_cancel_left₀ w.scale_pos.ne']
    simp only [hd]
    intro X Y P M hX hY hP hM factor
    exact NormRigidity.eightPointCost_of_spectrum w.spectrum w.label hX hY hP hM factor)
  exact ⟨Q, inferInstance, innerQ, f, hf⟩

/-- The squared seminorm of a difference along two fixed directions has a
single mixed coefficient valid for every real parameter, including when one
or both directions lie in the kernel. -/
theorem seminorm_sq_smul_sub (k : Type*) [Field k] {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] (p : Seminorm ℝ V)
    (h : ∀ n (x : Fin n → V),
      WireTensor.RealizableUpToScale k (fun i j ↦ p (x i - x j))) (u v : V) :
    ∃ c : ℝ, ∀ T : ℝ, p (T • u - v) ^ 2 = T ^ 2 * p u ^ 2 + p v ^ 2 - 2 * T * c := by
  obtain ⟨Q, qnorm, qinner, q, hn⟩ := exists_normPreserving_map_of_realizable k p (h 8)
  refine ⟨inner ℝ (q u) (q v), fun T ↦ ?_⟩
  rw [← hn, map_sub, map_smul, norm_sub_sq_real, real_inner_smul_left, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, hn, hn]
  ring

end WireGeometry

namespace SpectralGeometry

open scoped InnerProductSpace
open WireTensor

private theorem realizePlaneGlobally {k : Type*} [Field k] (p : Seminorm ℝ (ℝ × ℝ))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ f : Fin 8 → ℝ × ℝ, (∀ i, f i ∈ U) →
      RealizableUpToScale k (fun i j => p (f i - f j))) (f : Fin 8 → ℝ × ℝ) :
    RealizableUpToScale k (fun i j => p (f i - f j)) := by
  obtain ⟨c, r, hr, hmem⟩ := NormRigidity.exists_homothety_mem f hU hne
  have hr' := (h (fun i => c + r • f i) hmem).smul (inv_pos.mpr hr)
  simpa only [add_sub_add_left_eq_sub, ← smul_sub, map_smul_eq_mul,
    Real.norm_of_nonneg hr.le, inv_mul_cancel_left₀ hr.ne'] using hr'

private theorem quadratic_of_normPreserving_map (p : Seminorm ℝ (ℝ × ℝ))
    {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (f : (ℝ × ℝ) →ₗ[ℝ] Q) (h : ∀ x, ‖f x‖ = p x) :
    ∃ L W B : ℝ, ∀ x : ℝ × ℝ, p x ^ 2 = x.1 ^ 2 * L + x.2 ^ 2 * W + x.1 * x.2 * B := by
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  refine ⟨‖f e₁‖ ^ 2, ‖f e₂‖ ^ 2, 2 * ⟪f e₁, f e₂⟫_ℝ, ?_⟩
  intro x
  have hcoord : x = x.1 • e₁ + x.2 • e₂ := by ext <;> simp [e₁, e₂]
  rw [← h, ← real_inner_self_eq_norm_sq, hcoord, map_add, map_smul, map_smul]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm (f e₂) (f e₁), e₁, e₂, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- The square of the pullback seminorm on the coordinate plane of a spectral
sector is a quadratic form. The topology in the open-set hypothesis is the
usual topology of the coordinate plane. -/
theorem sectorSeminorm_quadratic {k : Type*} [Field k] (p : Seminorm ℝ (ℝ × ℝ))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ f : Fin 8 → ℝ × ℝ, (∀ i, f i ∈ U) →
      RealizableUpToScale k (fun i j => p (f i - f j))) :
    ∃ L W B : ℝ, ∀ x : ℝ × ℝ, p x ^ 2 = x.1 ^ 2 * L + x.2 ^ 2 * W + x.1 * x.2 * B := by
  obtain ⟨Q, qnorm, qinner, f, hf⟩ := WireGeometry.exists_normPreserving_map_of_realizable
    k p (realizePlaneGlobally p hU hne h)
  exact quadratic_of_normPreserving_map p f hf

end SpectralGeometry

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.SpectralSectorDistance
section


/-!
# Euclidean coordinates on a spectral sector

The pullback seminorm from Section 4.1 has a quadratic square on the coordinate
plane. Its three coefficients are determined by the two unit axis lengths and
the length of the chord between their endpoints. The calculation includes
boundary points and degenerate sectors.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set

private theorem sectorDomain_interior {S : Set ℝ} (hS : Convex ℝ S) (h0 : 0 ∈ S) (h1 : 1 ∈ S) :
    ((1/4, 1/4) : ℝ × ℝ) ∈ interior (sectorDomain S) := by
  let U : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}
  have hopen : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
       (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  have hsub : U ⊆ sectorDomain S := by
    intro p hp
    have hr₀ : 0 ≤ p.1 + p.2 := add_nonneg hp.1.le hp.2.1.le
    have hr₁ : p.1 + p.2 ≤ 1 := hp.2.2.le
    refine ⟨hp.1.le, hp.2.1.le, ?_⟩
    simpa only [smul_eq_mul, mul_zero, mul_one, zero_add] using
      hS h0 h1 (sub_nonneg.mpr hr₁) hr₀ (show 1-(p.1+p.2)+(p.1+p.2)=1 by ring)
  apply interior_maximal hsub hopen
  change 0 < (1/4 : ℝ) ∧ 0 < (1/4 : ℝ) ∧ (1/4 : ℝ) + 1/4 < 1
  norm_num

private theorem dist_congr_zero {X : Type*} [PseudoMetricSpace X] {x y x' y' : X}
    (hx : dist x x' = 0) (hy : dist y y' = 0) : dist x y = dist x' y' := by
  rw [dist_comm x y, PseudoMetricSpace.dist_eq_of_dist_zero y hx, dist_comm y x',
    PseudoMetricSpace.dist_eq_of_dist_zero x' hy]

/-- The sector of two rays or segments with a linear equal-parameter distance
has exactly the Euclidean squared distances determined by its three side lengths. -/
theorem sectorPoint_dist_sq {X : Type*} [PseudoMetricSpace X]
    (k : Type*) [Field k] (hf : HasFractions X) (hT : FractionTransport X)
    (hX : RealizableConfigurations k X)
    {a b : ℝ → X} {A B c : ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    (ha : ∀ r ∈ S, ∀ s ∈ S, dist (a r) (a s) = A * |r-s|)
    (hb : ∀ r ∈ S, ∀ s ∈ S, dist (b r) (b s) = B * |r-s|)
    (hc : ∀ r ∈ S, dist (a r) (b r) = c * r)
    {p q : ℝ × ℝ} (hp : p ∈ sectorDomain S) (hq : q ∈ sectorDomain S) :
    dist (sectorPoint hf a b p) (sectorPoint hf a b q)^2 =
      (p.1-q.1)^2*A^2 + (p.2-q.2)^2*B^2 + (p.1-q.1)*(p.2-q.2)*(A^2+B^2-c^2) := by
  let H := sectorPoint hf a b
  let D := sectorDomain S
  have hbase := sectorDomain_interior hS h0 h1
  obtain ⟨P, hP⟩ := exists_sector_seminorm (H := H) (sectorDomain_convex hS) hT
    (fun {x y} hx hy {t} ht ht' => sectorPoint_atFraction hf hT hS ha hb hc hx hy ht ht') hbase
  have hr (f : Fin 8 → ℝ × ℝ) (hf' : ∀ i, f i ∈ interior D) :
      WireTensor.RealizableUpToScale k (fun i j => P (f i - f j)) := by
    have hdist (i j : Fin 8) : dist (H (f i)) (H (f j)) = P (f i - f j) :=
      (dist_comm _ _).trans (hP _ (interior_subset (hf' j)) _ (interior_subset (hf' i)))
    simpa only [hdist] using hX 8 (fun i => H (f i))
  obtain ⟨L, W, C, hquad⟩ :=
    SpectralGeometry.sectorSeminorm_quadratic P isOpen_interior ⟨_, hbase⟩ hr
  have hdist (s t : ℝ × ℝ) (hs : s ∈ D) (ht : t ∈ D) :
      dist (H s) (H t)^2 = (s.1-t.1)^2*L + (s.2-t.2)^2*W + (s.1-t.1)*(s.2-t.2)*C := by
    rw [dist_comm, hP t ht s hs, hquad]
    rfl
  have ho : (0, 0) ∈ D := ⟨le_rfl, le_rfl, by simpa using h0⟩
  have he : (1, 0) ∈ D := ⟨zero_le_one, le_rfl, by simpa using h1⟩
  have hg : (0, 1) ∈ D := ⟨le_rfl, zero_le_one, by simpa using h1⟩
  obtain ⟨ho₁, ho₂⟩ := sectorPoint_boundary_distances hf a b hc ho
  obtain ⟨he₁, _⟩ := sectorPoint_boundary_distances hf a b hc he
  obtain ⟨_, hg₂⟩ := sectorPoint_boundary_distances hf a b hc hg
  have o₁ : dist (H (0,0)) (a 0) = 0 := by simpa [H, dist_comm] using ho₁
  have o₂ : dist (H (0,0)) (b 0) = 0 := by simpa [H] using ho₂
  have e₁ : dist (H (1,0)) (a 1) = 0 := by simpa [H, dist_comm] using he₁
  have g₂ : dist (H (0,1)) (b 1) = 0 := by simpa [H] using hg₂
  have hL := hdist _ _ ho he
  rw [dist_congr_zero o₁ e₁, ha 0 h0 1 h1] at hL
  norm_num at hL
  have hW := hdist _ _ ho hg
  rw [dist_congr_zero o₂ g₂, hb 0 h0 1 h1] at hW
  norm_num at hW
  have hC := hdist _ _ he hg
  rw [dist_congr_zero e₁ g₂, hc 1 h1] at hC
  norm_num at hC
  have heq : C = A^2+B^2-c^2 := by linarith only [hC, hL, hW]
  rw [← hL, ← hW, heq] at hdist
  exact hdist p q hp hq

end WireGeometry

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0161
section


-- SOURCE OAI.Computability.VPVNP.RAMTapeAddressLogLoad
section
/-!
# Private log lookup on a fixed finite bit-stack machine

The scan compares each full address against the query, starting at the newest
write. The first hit supplies the output. Exhaustion supplies a width-matched
zero. Rewinding the consumed prefixes restores every occupied entry.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

open BurstRAM BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Split after the first matching entry, or after the entire log on a miss. -/
def scanSplit (a : Word w) : WriteLog w → WriteLog w × WriteLog w
  | [] => ([], [])
  | (k, v) :: tail =>
    if a = k then ([(k, v)], tail)
    else let cut := scanSplit a tail; ((k, v) :: cut.1, cut.2)

theorem scanSplit_append (a : Word w) (log : WriteLog w) :
    (scanSplit a log).1 ++ (scanSplit a log).2 = log := by
  induction log with
  | nil => rfl
  | cons e tail ih =>
    obtain ⟨k, v⟩ := e
    by_cases h : a = k <;> simp [scanSplit, h, ih]

/-- Cost up to the rewind of the key stream. An unsuccessful final empty
test includes making the zero result and restoring the query. -/
def seekCost (a : Word w) : WriteLog w → ℕ
  | [] => 5 * w + 3
  | (k, _) :: tail => if a = k then 9 * w + 4 else 8 * w + 4 + seekCost a tail

def start (a : Word w) (log : WriteLog w) (s : Bank) : Bank :=
  {s with
    q := wordBits a, ks := keys log, vs := values log, marks := List.replicate log.length true,
    sq := [], so := []}

private def finish (a : Word w) (log : WriteLog w) (s : Bank) : Bank :=
  let cut := scanSplit a log
  {s with
    q := wordBits a, ks := keys cut.2, vs := values cut.2, marks := List.replicate cut.2.length true,
    sq := [], so := (wordBits (WriteLog.memory log a)).reverse,
    sk := (keys cut.1).reverse ++ s.sk, sv := (values cut.1).reverse ++ s.sv,
    sm := List.replicate cut.1.length true ++ s.sm}

private theorem bit_comparison (a k : Word w) :
    (wordBits a == wordBits k) = decide (a = k) := by
  by_cases h : a = k
  · simp [h]
  · have hn : wordBits a ≠ wordBits k := fun eq => h ((RAMSerialization.wordBits w).injective
      (List.ofFn_injective eq))
    simp [h, hn]

private theorem zero_bits : wordBits (0 : Word w) = List.replicate w false := by
  rw [wordBits, ← List.ofFn_const]
  exact congrArg List.ofFn (funext RAMSerialization.wordBits_zero)

private def advanced (s : Bank) (k v : Word w) : Bank :=
  {s with sk := (wordBits k).reverse ++ s.sk, sv := (wordBits v).reverse ++ s.sv, sm := true :: s.sm}

private def afterEntry (a k v : Word w) (tail : WriteLog w) (s : Bank) : Bank :=
  {start a tail (advanced s k v) with so := if a = k then (wordBits v).reverse else []}

/-- One occupancy pop and push, one width-driven comparison, and one value scan. -/
private theorem entryRun (a k v : Word w) (tail : WriteLog w) (s : Bank) :
    StackRuns loadCode (if a = k then 9 * w + 4 else 8 * w + 4)
      .record (start a ((k,v) :: tail) s).stacks
      (if a = k then .rewind .keys else .record) (afterEntry a k v tail s).stacks := by
  let st : Bank := {start a tail s with sm := true :: s.sm, vs := wordBits v ++ values tail}
  have key := keyRuns true (wordBits a) (wordBits k) (keys tail) st (by simp)
  simp only [length_wordBits, Bool.true_and, bit_comparison, st, start, List.append_nil] at key
  let mid : Bank := {st with q := [], ks := keys tail, sk := (wordBits k).reverse ++ s.sk}
  have val := valueRuns (decide (a = k)) (wordBits a).reverse (wordBits v) (values tail) mid (by simp)
  simp only [List.length_reverse, length_wordBits, List.reverse_reverse, mid, st, start, List.append_nil,
    decide_eq_true_eq] at val
  have pair := key.trans val
  have full : StackRuns loadCode ((4 * w + 1 + ((if a = k then 5 else 4) * w + 1)) + 1 + 1)
      .record (start a ((k,v) :: tail) s).stacks
      (if a = k then .rewind .keys else .record) (afterEntry a k v tail s).stacks :=
    .cons (stepPop _ (show loadCode .record = _ from rfl))
      (.cons (stepPush _ (show loadCode .saveMark = _ from rfl)) pair)
  convert full using 1
  split <;> omega

private theorem seekRun (a : Word w) (log : WriteLog w) (s : Bank) :
    StackRuns loadCode (seekCost a log) .record (start a log s).stacks
      (.rewind .keys) (finish a log s).stacks := by
  induction log generalizing s with
  | nil =>
    let st := start a [] s
    have z := zeroRuns (wordBits a) st
    simp only [st, start, length_wordBits, List.append_nil] at z
    let mid : Bank := {st with q := [], sq := (wordBits a).reverse, so := List.replicate w false}
    have restore := rewindRuns .query mid
    change StackRuns loadCode (2 * (wordBits a).reverse.length + 1) (.rewind .query) mid.stacks
      (.rewind .keys) ({mid with sq := [], q := (wordBits a).reverse.reverse ++ []} : Bank).stacks at restore
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse, length_wordBits] at restore
    have run : StackRuns loadCode ((3 * w + 1 + (2 * w + 1)) + 1) .record st.stacks
        (.rewind .keys) ({mid with sq := [], q := wordBits a} : Bank).stacks :=
      .cons (stepPop _ (show loadCode .record = _ from rfl)) (z.trans restore)
    rw [show 3 * w + 1 + (2 * w + 1) + 1 = 5 * w + 3 by omega] at run
    simpa [st, mid, start, finish, scanSplit, keys, values, zero_bits, seekCost] using run
  | cons e tail ih =>
    obtain ⟨k,v⟩ := e
    have one := entryRun a k v tail s
    by_cases hit : a = k
    · simp only [hit, ↓reduceIte] at one
      simpa [hit, finish, scanSplit, seekCost, afterEntry, start, advanced, keys, values,
        WriteLog.memory_cons] using one
    · simp only [hit, ↓reduceIte, afterEntry] at one
      have run := one.trans (ih (advanced s k v))
      simp only [finish, scanSplit, hit, ↓reduceIte, WriteLog.memory_cons,
        Function.update_of_ne hit, keys, values, List.flatMap_cons, List.reverse_append,
        List.append_assoc, advanced, List.length_cons, List.replicate_succ', List.singleton_append,
        seekCost] at run ⊢
      exact run

/-- The load includes rewinding the visited keys, values, occupancy marks and output. -/
def loadCost (a : Word w) (log : WriteLog w) : ℕ :=
  let n := (scanSplit a log).1.length
  seekCost a log + (2 * (n * w + n * w + n + w) + 4)

private theorem length_keys (log : WriteLog w) : (keys log).length = log.length * w := by
  induction log with
  | nil => simp [keys]
  | cons e log ih => simp [keys, List.length_flatMap, Nat.succ_mul] at ih ⊢; omega

private theorem length_values (log : WriteLog w) : (values log).length = log.length * w := by
  induction log with
  | nil => simp [values]
  | cons e log ih => simp [values, List.length_flatMap, Nat.succ_mul] at ih ⊢; omega

/-- A lookup preserves the query and the full log, clears its work stacks,
and prepends the encoded result to the output port. -/
theorem load_run (a : Word w) (out : List Bool) (log : WriteLog w) :
    StackRuns loadCode (loadCost a log) .record (bank a out log).stacks
      .done (bank a (wordBits (WriteLog.memory log a) ++ out) log).stacks := by
  let s := bank a out log
  have seek := seekRun a log s
  have restore := restoreRuns (finish a log s)
  have hkeys := congrArg keys (scanSplit_append a log)
  have hvalues := congrArg values (scanSplit_append a log)
  have hlen := congrArg List.length (scanSplit_append a log)
  simp only [keys, List.flatMap_append] at hkeys
  simp only [values, List.flatMap_append] at hvalues
  simp only [List.length_append] at hlen
  have run := seek.trans restore
  simp only [s, bank, start, finish, loadCost, List.append_nil, List.length_reverse,
    List.length_replicate, length_wordBits, length_keys, length_values, List.reverse_reverse,
    List.reverse_replicate, ← List.replicate_add, hlen] at run ⊢
  simpa only [keys, values, hkeys, hvalues] using run

private theorem seekCost_le (a : Word w) (log : WriteLog w) :
    seekCost a log ≤ (9 * w + 4) * log.length + (5 * w + 3) := by
  induction log with
  | nil => simp [seekCost]
  | cons e log ih =>
    obtain ⟨k,v⟩ := e
    by_cases hit : a = k <;> simp [hit, seekCost, Nat.mul_succ] <;> omega

/-- The time bound is linear in the length of the encoded log. -/
theorem loadCost_le (a : Word w) (log : WriteLog w) :
    loadCost a log ≤ (13 * w + 6) * log.length + (7 * w + 7) := by
  have hs := seekCost_le a log
  have he := congrArg List.length (scanSplit_append a log)
  simp only [List.length_append] at he
  have hn : (scanSplit a log).1.length ≤ log.length := by omega
  have hw := Nat.mul_le_mul_right w hn
  dsimp [loadCost]
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm w log.length] at hs ⊢
  omega

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapePrivateISAKernels
section
/-!
# Private load and store kernels in the RAM instruction bank

The log's ten native ports are installed in the architectural bank. A normal
completion returns directly to the caller with the two operand ports staged.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {w r k : ℕ}

/-- Scan the private log for a staged address. -/
def logLoad : FiniteRoutine (Port r k) :=
  FiniteRoutine.ofStackCode AddressLog.loadCode Port.logPort .record (fun q => decide (q = .done))

/-- Add the staged address and value to the head of the private log. -/
def logStore : FiniteRoutine (Port r k) :=
  FiniteRoutine.ofStackCode AddressLog.storeCode Port.logPort .readKey (fun q => decide (q = .done))

theorem logLoad_run (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w) (log : WriteLog w)
    (a : Word w) :
    logLoad.Runs (AddressLog.loadCost a log) (stagedBank pub s reg log (wordBits a) [])
      (stagedBank pub s reg log (wordBits a) (wordBits (WriteLog.memory log a))) := by
  have run := FiniteRoutine.runs_ofStackCode logPort_injective
    (normal := fun q : AddressLog.State => decide (q = .done)) rfl rfl
    (fun q h => by obtain rfl := of_decide_eq_true h; rfl) (bank pub s reg log)
    (AddressLog.load_run a [] log)
  simpa only [logLoad, install_logBank, List.append_nil] using run

theorem logStore_run (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w) (log : WriteLog w)
    (a v : Word w) :
    logStore.Runs (10 * w + 3) (stagedBank pub s reg log (wordBits a) (wordBits v))
      (stagedBank pub s reg ((a, v) :: log) (wordBits a) (wordBits v)) := by
  have run := FiniteRoutine.runs_ofStackCode logPort_injective
    (normal := fun q : AddressLog.StoreState => decide (q = .done)) rfl rfl
    (fun q h => by obtain rfl := of_decide_eq_true h; rfl) (bank pub s reg log)
    (AddressLog.store_run a v log)
  simpa only [logStore, install_logBank] using run

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapePrivateISALoad
section
/-!
# Lowering the private-load opcode to finite stack control

The first copy stages the complete address before the destination register is
overwritten. This also implements loads whose address and destination are the
same register. The write log is restored by its kernel and the two staging
ports are emptied before returning to the instruction dispatcher.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {r k w p : ℕ}

/-- Stage the address before overwriting the destination, look it up in the private write log,
copy the result to the destination, and clear both staging stacks. -/
def loadPrivate (dst addr : Fin r) : FiniteRoutine (Port r k) :=
  (((loadOperand (.reg addr) (.logPort .query)).followedBy logLoad).followedBy
    (loadOperand (.logPort .out) (.reg dst))).followedBy
      ((clearPort (.logPort .query)).followedBy (clearPort (.logPort .out)))

theorem loadPrivate_run (dst addr : Fin r) (pub : Fin k → Word w) (s : Word w)
    (reg : Fin r → Word w) (log : WriteLog w) :
    (loadPrivate dst addr).Runs (17*w + 8 + AddressLog.loadCost (reg addr) log)
      (bank pub s reg log) (bank pub s (Function.update reg dst (WriteLog.memory log (reg addr))) log) := by
  let a := reg addr
  let v := WriteLog.memory log a
  let reg' := Function.update reg dst v
  let stage := stagedBank pub s reg log
  let post := stagedBank pub s reg' log
  have address : (loadOperand (.reg addr) (.logPort .query)).Runs (7*w+3)
      (stage [] []) (stage (wordBits a) []) := by
    have h := loadOperand_runs (src := .reg addr) (dst := .logPort .query)
      (by simp) (by simp [copySafe]) (by simp [copySafe]) (stage [] []) rfl rfl
    change (loadOperand _ _).Runs (0 + 7*(wordBits a).length + 3) _
      (Function.update (stagedBank pub s reg log [] []) (.logPort .query) (wordBits a)) at h
    simpa only [Nat.zero_add, length_wordBits, stagedBank_update_query] using h
  have readValue : logLoad.Runs (AddressLog.loadCost a log) (stage (wordBits a) [])
      (stage (wordBits a) (wordBits v)) := logLoad_run pub s reg log a
  have writeReg : (loadOperand (.logPort .out) (.reg dst)).Runs (8*w+3)
      (stage (wordBits a) (wordBits v)) (post (wordBits a) (wordBits v)) := by
    have h := loadOperand_runs (src := .logPort .out) (dst := .reg dst)
      (by simp) (by simp [copySafe]) (by simp [copySafe]) (stage (wordBits a) (wordBits v)) rfl rfl
    change (loadOperand _ _).Runs ((wordBits (reg dst)).length + 7*(wordBits v).length + 3) _
      (Function.update (stagedBank pub s reg log (wordBits a) (wordBits v)) (.reg dst) (wordBits v)) at h
    rw [stagedBank_update_reg, length_wordBits, length_wordBits] at h
    exact (show w + 7*w + 3 = 8*w + 3 by omega) ▸ h
  have clearAddress : (clearPort (.logPort .query)).Runs (w+1)
      (post (wordBits a) (wordBits v)) (post [] (wordBits v)) := by
    have h := clearPort_runs (.logPort .query) (post (wordBits a) (wordBits v))
    change (clearPort _).Runs ((wordBits a).length + 1) _
      (Function.update (stagedBank pub s reg' log (wordBits a) (wordBits v)) (.logPort .query) []) at h
    simpa only [length_wordBits, stagedBank_update_query] using h
  have clearValue : (clearPort (.logPort .out)).Runs (w+1) (post [] (wordBits v)) (post [] []) := by
    have h := clearPort_runs (.logPort .out) (post [] (wordBits v))
    change (clearPort _).Runs ((wordBits v).length + 1) _
      (Function.update (stagedBank pub s reg' log [] (wordBits v)) (.logPort .out) []) at h
    simpa only [length_wordBits, stagedBank_update_out] using h
  have h := ((address.followedBy readValue).followedBy writeReg).followedBy (clearAddress.followedBy clearValue)
  rw [show (7*w+3+AddressLog.loadCost a log+(8*w+3))+(w+1+(w+1)) =
    17*w+8+AddressLog.loadCost a log by omega] at h
  simpa only [loadPrivate, stage, post, reg', a, v, stagedBank_empty] using h

/-- For an arbitrary private configuration the physical load realizes the
exact private continuation of the opcode. -/
theorem loadPrivate_config_run (dst addr : Fin r) (next : Fin p) (pub : Fin k → Word w)
    (c : LogConfig w p r) :
    ∃ c' : LogConfig w p r,
      (Instr.loadPrivate dst addr next).runLogged pub c = .localStep c' ∧
      (loadPrivate dst addr).Runs (17*w + 8 + AddressLog.loadCost (c.reg addr) c.writes)
        (configBank pub c) (configBank pub c') := by
  refine ⟨{c with pc := next, reg := Function.update c.reg dst (WriteLog.memory c.writes (c.reg addr))}, rfl, ?_⟩
  exact loadPrivate_run dst addr pub c.persistent c.reg c.writes

/-- Uniform bound in the width and number of writes. No step loops over the
numeric value of the address. -/
theorem loadPrivate_cost_le (a : Word w) (log : WriteLog w) :
    17*w + 8 + AddressLog.loadCost a log ≤ (13*w+6)*log.length + 24*w + 15 := by
  have h := AddressLog.loadCost_le a log
  omega

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapePrivateISAStore
section
/-!
# A private store on the architectural stack bank

The instruction copies the address and the value from the architectural
registers, prepends their bits to the private log, and clears the two staging
ports. Since each operand copy restores its source, one register may supply
both operands.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {w r k : ℕ}

/-- Execute the private store with its two source registers fixed by the
instruction table. -/
def storePrivate (addr src : Fin r) : FiniteRoutine (Port r k) :=
  (loadOperand (.reg addr) (.logPort .query)).followedBy <|
    (loadOperand (.reg src) (.logPort .out)).followedBy <|
      logStore.followedBy <|
        (clearPort (.logPort .query)).followedBy (clearPort (.logPort .out))

/-- The newest write extends the private log and the instruction returns
with an empty workspace. The instruction count is independent of the old
log length and of the address stored in the register. -/
theorem storePrivate_run (addr src : Fin r) (pub : Fin k → Word w) (persistent : Word w)
    (reg : Fin r → Word w) (log : WriteLog w) :
    (storePrivate (k := k) addr src).Runs (26 * w + 11)
      (bank pub persistent reg log)
      (bank pub persistent reg ((reg addr, reg src) :: log)) := by
  let a := reg addr
  let v := reg src
  let after := (a, v) :: log
  let staged := stagedBank pub persistent reg
  have h₁ := loadOperand_runs (src := Port.reg addr) (dst := .logPort .query)
    (by simp) (by simp [copySafe]) (by simp [copySafe]) (staged log [] []) rfl rfl
  change (loadOperand _ _).Runs (0 + 7 * (wordBits a).length + 3) (staged log [] [])
    (Function.update (staged log [] []) (.logPort .query) (wordBits a)) at h₁
  simp only [staged, stagedBank_update_query, Nat.zero_add, length_wordBits] at h₁
  have h₂ := loadOperand_runs (src := Port.reg src) (dst := .logPort .out)
    (by simp) (by simp [copySafe]) (by simp [copySafe]) (staged log (wordBits a) []) rfl rfl
  change (loadOperand _ _).Runs (0 + 7 * (wordBits v).length + 3) (staged log (wordBits a) [])
    (Function.update (staged log (wordBits a) []) (.logPort .out) (wordBits v)) at h₂
  simp only [staged, stagedBank_update_out, Nat.zero_add, length_wordBits] at h₂
  have h₃ := logStore_run pub persistent reg log a v
  have h₄ := clearPort_runs (Port.logPort .query) (staged after (wordBits a) (wordBits v))
  change (clearPort _).Runs ((wordBits a).length + 1) _
    (Function.update (staged after (wordBits a) (wordBits v)) (.logPort .query) []) at h₄
  simp only [staged, stagedBank_update_query, length_wordBits] at h₄
  have h₅ := clearPort_runs (Port.logPort .out) (staged after [] (wordBits v))
  change (clearPort _).Runs ((wordBits v).length + 1) _
    (Function.update (staged after [] (wordBits v)) (.logPort .out) []) at h₅
  simp only [staged, stagedBank_update_out, length_wordBits] at h₅
  have run := h₁.followedBy (h₂.followedBy (h₃.followedBy (h₄.followedBy h₅)))
  rw [show 7 * w + 3 + (7 * w + 3 + (10 * w + 3 + (w + 1 + (w + 1)))) = 26 * w + 11 by omega] at run
  simpa only [stagedBank_empty, storePrivate] using run

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedInputRAM
section
/-!
# Two-pass assembly of the inputs to the primed coefficient counter

The first pass branches at every internal bit's designated physical cell.
The second pass reads one fixed header or scratch address when needed,
then writes the resulting bit to a separate rectangular input array. The
proof identifies the result, at every parse leaf, with the full primed
coefficient-machine input. No validator is called on any shared bit string.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM

/-- Number of input cells in one rectangular pass, with n bits per site in each of two groups
of 2^r sites. -/
abbrev positions (n r : ℕ) := (2 * 2^r) * n

/-- The two rectangular arrays are placed after the auxiliary headers.
The three supplied cut lengths have addresses 0, 1, 2. The histogram
may occupy reserved addresses beyond the bit arrays before `scratchBase`. -/
structure Layout (L : Lengths) (n r H w : ℕ) where
  /-- Universal-machine program whose literal prefix is embedded in every assembled processor
  input. -/
  program : UniversalMachine.Program
  fits : ProcessorInput.Fits program n r H w
  middleFits : L.middleCut ≤ 2^r
  /-- Beginning of the first-pass choice rectangle in external memory. -/
  scratchBase : ℕ
  headersFit : Header.count L ≤ scratchBase
  addressesFit : scratchBase + positions n r + positions n r ≤ 2^w

variable {L : Lengths} {n r H w : ℕ}

namespace Layout

variable (Q : Layout L n r H w)

/-- The loop counters range over row-major cells of the `2R` full tapes. -/
def coordinates :
    (Site r × RowField Q.program n r H w) ≃ Fin (positions n r) :=
  (finProdFinEquiv.prodCongr (rowIndex Q.program Q.fits)).trans finProdFinEquiv

/-- Whether this rectangular position is the designated location that chooses a shared internal
bit. -/
def owns (i : Fin (positions n r)) : Bool := cellOwner L (Q.coordinates.symm i)

/-- Exact equivalence between internal summation indices and branch cells
of the actual flattened first-pass loop. -/
def internalOwner : Internal L r H w ≃ {i : Fin (positions n r) // Q.owns i = true} :=
  (ownerEquiv _ _ Q.middleFits).trans (Q.coordinates.subtypeEquiv (by
    intro c; simp [owns]))

/-- Injective word address of a first-pass scratch cell, obtained by offsetting its rectangular
index from the scratch base. -/
def bitAddress : Fin (positions n r) ↪ Word w :=
  scratchAddress Q.scratchBase (by have := Q.addressesFit; omega)

/-- Injective word address in the second-pass output rectangle immediately following first-pass
scratch. -/
def outputAddress : Fin (positions n r) ↪ Word w :=
  scratchAddress (Q.scratchBase + positions n r) Q.addressesFit

/-- Word address of the specified header field below the scratch rectangle. -/
def readHeader (j : Header L) : Word w :=
  ⟨j.address.val, j.address.isLt.trans_le (Q.headersFit.trans (by have := Q.addressesFit; omega))⟩

/-- Inverse of the chosen-address map for the branch stream. -/
def assignment (bits : Internal L r H w → Bool) : Assignment Q.owns :=
  bits ∘ Q.internalOwner.symm

/-- All admissible branch streams, including those encoding inconsistent
primed messages, are enumerated exactly once. -/
def streamEquiv (bitWord : Bool → Word w) (initial : Memory w) :
    {bs : List Bool // (firstPass Q.owns Q.bitAddress bitWord bs initial).isSome = true} ≃
      (Internal L r H w → Bool) :=
  (admissibleEquiv Q.owns Q.bitAddress bitWord initial).trans
    (Q.internalOwner.symm.arrowCongr (Equiv.refl _))

def reference (i : Fin (positions n r)) : Ref L r H w :=
  cellRef L (UniversalMachine.programPrefix Q.program).get (Q.coordinates.symm i)

/-- Resolve a literal, header reference or shared internal bit to the immediate word or RAM
address used by the copy pass. -/
def refSource (bitWord : Bool → Word w) : Ref L r H w → CopySource w
  | .literal b => .literal (bitWord b)
  | .header j => .fetch (Q.readHeader j)
  | .shared b => .fetch (Q.bitAddress (Q.internalOwner b).val)

/-- Source of the second-pass copy for this rectangular input position. -/
def source (bitWord : Bool → Word w) (i : Fin (positions n r)) : CopySource w :=
  Q.refSource bitWord (Q.reference i)

private theorem separated (bitWord : Bool → Word w) :
    CopySeparated Q.outputAddress (Q.source bitWord) := by
  intro i j a h
  unfold source at h
  cases hr : Q.reference i with
  | literal b => simp [hr, refSource] at h
  | header k =>
    simp [hr, refSource] at h
    subst a
    intro he
    have hh := congrArg Fin.val he
    change k.address.val = Q.scratchBase + positions n r + j.val at hh
    have := k.address.isLt
    have := Q.headersFit
    omega
  | shared b =>
    simp [hr, refSource] at h
    subst a
    intro he
    have hh := congrArg Fin.val he
    change Q.scratchBase + (Q.internalOwner b).val.val = Q.scratchBase + positions n r + j.val at hh
    have := (Q.internalOwner b).val.isLt
    omega

/-- Store the chosen bits and perform all deterministic copies. -/
def assemble (bitWord : Bool → Word w) (bs : List Bool) (initial : Memory w) : Option (Memory w) :=
  (firstPass Q.owns Q.bitAddress bitWord bs initial).map
    (secondPass Q.outputAddress (Q.source bitWord))

/-- Final RAM after storing the given internal bit assignment at its owners and copying every
processor-input cell. -/
def assembled (bitWord : Bool → Word w) (bits : Internal L r H w → Bool)
    (initial : Memory w) : Memory w :=
  secondPass Q.outputAddress (Q.source bitWord)
    (store Q.bitAddress (bitWord ∘ bitAt (Q.assignment bits)) (owners Q.owns) initial)

theorem assemble_branches (bitWord : Bool → Word w) (bits : Internal L r H w → Bool)
    (initial : Memory w) :
    Q.assemble bitWord (branches (Q.assignment bits)) initial = some (Q.assembled bitWord bits initial) := by
  simp only [assemble, firstPass_branches, Option.map_some, assembled]

private theorem read_ref (bitWord : Bool → Word w) (bits : Internal L r H w → Bool)
    (hdr : Header L → Bool) (initial : Memory w)
    (hi : ∀ j, initial j.address.val = bitWord (hdr j)) (ref : Ref L r H w) :
    CopySource.get (store Q.bitAddress (bitWord ∘ bitAt (Q.assignment bits)) (owners Q.owns) initial)
      (Q.refSource bitWord ref) = bitWord (ref.value hdr bits) := by
  cases ref with
  | literal b => rfl
  | header j =>
    change store _ _ _ initial j.address.val = bitWord (hdr j)
    rw [bitAddress, store_header _ _ _ _ initial (j.address.isLt.trans_le Q.headersFit), hi]
  | shared b =>
    have hb := (Q.internalOwner b).property
    change store _ _ _ initial (Q.bitAddress (Q.internalOwner b).val).val = bitWord (bits b)
    rw [store_at _ _ _ _ ((mem_owners _ _).mpr hb)]
    simp [bitAt, hb, assignment]

/-- After the two passes, the grammar parser can fetch the selected leaf bit
in a single word read. This holds for every internal assignment. -/
theorem assembled_input (bitWord : Bool → Word w) (bits : Internal L r H w → Bool)
    (hdr : Header L → Bool) (initial : Memory w)
    (hi : ∀ j, initial j.address.val = bitWord (hdr j)) (u : Site r) (j : Fin n) :
    Q.assembled bitWord bits initial (Q.outputAddress (finProdFinEquiv (finProdFinEquiv u,j))).val =
      bitWord (input Q.program Q.fits hdr bits u j) := by
  obtain ⟨f,rfl⟩ := (rowIndex Q.program Q.fits).surjective j
  change Q.assembled bitWord bits initial (Q.outputAddress (Q.coordinates (u,f))).val = _
  rw [assembled, secondPass_at _ _ _ (Q.separated bitWord), source, read_ref _ _ _ _ _ hi,
    reference, Equiv.symm_apply_apply, input_at]

/-- Number of calls plus probes of the two passes. The first pass makes at
most one write per cell. The second makes at most one read and one write. -/
theorem twoPass_cost (bitWord : Bool → Word w) (bits : Internal L r H w → Bool)
    (next₁ next₂ : Fin (positions n r) → Word w) (initial : Memory w) :
    let cells := List.finRange (positions n r)
    let f := bitAt (Q.assignment bits)
    let m := store Q.bitAddress (bitWord ∘ f) (owners Q.owns) initial
    RAMBuckets.cost Report.probes (reports Q.owns Q.bitAddress next₁ bitWord f cells) +
      RAMBuckets.cost Report.probes (copyReports Q.outputAddress (Q.source bitWord) next₂ cells m) ≤
      5 * positions n r := by
  dsimp only
  rw [reports_cost, List.length_finRange]
  have h1 := owners_length_le Q.owns
  have h2 := copyReports_cost_le Q.outputAddress (Q.source bitWord) next₂ (List.finRange _)
    (store Q.bitAddress (bitWord ∘ bitAt (Q.assignment bits)) (owners Q.owns) initial)
  rw [List.length_finRange] at h2
  change (List.filter Q.owns (List.finRange (positions n r))).length ≤ _ at h1
  omega

end Layout
end PrimedInputRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedInputRAMHeaders
section
/-!
# Prescribed headers for the auxiliary RAM

The pair's cut lengths occupy words 0, 1 and 2. After them come the two
fixed-width group index fields, the advice field, and two equal-capacity
exterior fields. Each bit occupies one word. The nominated histogram
follows these fields, and all unused header positions are zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM

variable {w : ℕ}

/-- Represent a Boolean header or shared bit by a zero or one RAM word. -/
def encodeBit (w : ℕ) (b : Bool) : Word w := if b then 1 else 0

@[simp] theorem encodeBit_eq_one (hw : 0 < w) (b : Bool) :
    encodeBit w b = 1 ↔ b = true := by
  cases b
  · have h : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
    simp [encodeBit, Fin.ext_iff, Nat.mod_eq_of_lt h]
  · simp [encodeBit]

/-- The left, middle or right cut length stored in the corresponding one of the first three
header words. -/
def cutLength (L : Lengths) (i : Fin 3) : ℕ :=
  if i = 0 then L.leftCut else if i = 1 then L.middleCut else L.rightCut

/-- Lay out the three cut lengths, group indices, advice, exterior bits and nominated histogram
in external memory, padding the unused cells with zero. -/
def headerMemory (L : Lengths) (hdr : Header L → Bool) (hist : List (Word w)) (a : ℕ) : Word w :=
  if h : a < 3 then Fin.ofNat _ (cutLength L ⟨a,h⟩) else
  if h : a < 3 + L.index then encodeBit w (hdr (.group 0 ⟨a-3, by omega⟩)) else
  if h : a < 3 + 2*L.index then encodeBit w (hdr (.group 1 ⟨a-3-L.index, by omega⟩)) else
  if h : a < 3 + 2*L.index + L.advice then
    encodeBit w (hdr (.advice ⟨a-(3+2*L.index), by omega⟩)) else
  let base := 3 + 2*L.index + L.advice
  if h : a < base + L.leftCut then encodeBit w (hdr (.leftCut ⟨a-base, by omega⟩)) else
  if hcut : a < base + L.cutCapacity then 0 else
  if h : a < base + L.cutCapacity + L.rightCut then
    encodeBit w (hdr (.rightCut ⟨a-(base+L.cutCapacity), by omega⟩)) else
  if a < Header.count L then 0 else hist[a-Header.count L]?.getD 0

@[simp] theorem headerMemory_length (L : Lengths) (hdr : Header L → Bool) (hist : List (Word w))
    (j : Fin 3) :
    headerMemory L hdr hist j.val = Fin.ofNat _ (cutLength L j) := by
  simp [headerMemory, j.isLt]

@[simp] theorem headerMemory_bits (L : Lengths) (hdr : Header L → Bool) (hist : List (Word w))
    (j : Header L) : headerMemory L hdr hist j.address.val = encodeBit w (hdr j) := by
  cases j with
  | group g i =>
    have hg : g.val = 0 ∨ g.val = 1 := by have := g.isLt; omega
    rcases hg with hg | hg
    · obtain rfl : g = 0 := Fin.ext hg
      simp [Header.address, headerMemory, i.isLt]
    · obtain rfl : g = 1 := Fin.ext hg
      have hi := i.isLt
      simp only [Header.address, Fin.val_one, headerMemory]
      simp only [Nat.one_mul]
      split_ifs <;> first | omega | (congr 4; omega)
  | advice i =>
    have hi := i.isLt
    simp only [Header.address, headerMemory]
    simp only [Nat.add_sub_cancel_left]
    split_ifs <;> first | rfl | omega
  | leftCut i =>
    have hi := i.isLt
    simp only [Header.address, headerMemory]
    simp only [Nat.add_sub_cancel_left]
    split_ifs <;> first | rfl | omega
  | rightCut i =>
    have hi := i.isLt
    have hc := L.leftFit
    simp only [Header.address, headerMemory]
    simp only [Nat.add_sub_cancel_left]
    split_ifs <;> first | rfl | omega

/-- Read the supplied word for one histogram entry, or zero if it lies beyond the end. -/
theorem headerMemory_hist (L : Lengths) (hdr : Header L → Bool) (hist : List (Word w)) (j : ℕ) :
    headerMemory L hdr hist (Header.count L+j) = hist[j]?.getD 0 := by
  have := L.leftFit
  have := L.rightFit
  unfold headerMemory Header.count
  dsimp only
  split_ifs <;> first | omega | simp

variable {L : Lengths} {n r H : ℕ}

namespace Layout

/-- The stream obtained from the inverse path-counting equivalence consists
of exactly the bits consumed by the first pass, in physical order. -/
theorem streamEquiv_symm (Q : Layout L n r H w) (bitWord : Bool → Word w) (initial : Memory w)
    (bits : Internal L r H w → Bool) :
    ((Q.streamEquiv bitWord initial).symm bits).val = branches (Q.assignment bits) := rfl

/-- A parser can read each output bit directly from RAM following any admissible
first-pass branch sequence. The three cut lengths and the actual bit-valued
words in the initialization are fixed by the header format above. -/
theorem assemble_stream (Q : Layout L n r H w) (hdr : Header L → Bool) (hist : List (Word w))
    (bs : {bs : List Bool //
      (firstPass Q.owns Q.bitAddress (encodeBit w) bs (headerMemory L hdr hist)).isSome = true}) :
    let init := headerMemory L hdr hist
    let bits := Q.streamEquiv (encodeBit w) init bs
    ∃ final, Q.assemble (encodeBit w) bs.val init = some final ∧
      ∀ u : Site r, ∀ j : Fin n,
        final (Q.outputAddress (finProdFinEquiv (finProdFinEquiv u,j))).val =
          encodeBit w (input Q.program Q.fits hdr bits u j) := by
  let init := headerMemory L hdr hist
  let bits := Q.streamEquiv (encodeBit w) init bs
  have hb : branches (Q.assignment bits) = bs.val :=
    congrArg Subtype.val ((Q.streamEquiv (encodeBit w) init).symm_apply_apply bs)
  refine ⟨Q.assembled (encodeBit w) bits init, ?_, ?_⟩
  · rw [← hb]
    exact Q.assemble_branches ..
  · exact Q.assembled_input _ _ _ _ (fun j ↦ headerMemory_bits L hdr hist j)

end Layout
end PrimedInputRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedInputRAMDispatch
section
/-!
# Arithmetic dispatch for each position in the pair counter

The two passes of Section 11 enumerate the rectangular input positions in
row-major order. Division and remainder identify the group, site, and tape
offset. Comparisons with the public field boundaries decide whether the bit
is literal, comes from a header word, or must be read at a designated
scratch address. The same computation marks the first-pass branch sites.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM RAMLayout RAMSerialization

/-- Raw addresses precede conversion to the bounded address word. -/
inductive RawCopy where
  | literal (value : Bool)
  | fetch (address : ℕ)

/-- The group, site and tape bit designate a row-major scratch word. -/
def rectangleAddress (base n r g v j : ℕ) : ℕ :=
  base + (2 ^ r * g + v) * n + j

abbrev Decision := RawCopy × Bool

def zero : Decision := (.literal false, false)

/-- Decide which of the header and path bits to fetch. The middle cut
always resides in the outgoing cut slot of group zero. -/
def dispatchHeader (L : Lengths) (base n r P g v j : ℕ) : Decision :=
  let middle := RawCopy.fetch (rectangleAddress base n r 0 v (P + r + 3))
  match j with
  | 0 => if v < L.index then (.fetch (3 + g * L.index + v), false) else zero
  | 1 => if v < L.advice then (.fetch (3 + 2 * L.index + v), false) else zero
  | 2 =>
    if g = 0 then
      if v < L.leftCut then (.fetch (3 + 2 * L.index + L.advice + v), false) else zero
    else if v < L.middleCut then (middle, false) else zero
  | _ =>
    if g = 0 then
      if v < L.middleCut then (middle, true) else zero
    else if v < L.rightCut then (.fetch (3 + 2 * L.index + L.advice + L.cutCapacity + v), false)
    else zero

/-- Resolve the transcript part of the row. No parsing is applied to
the data at the designated location. -/
def dispatchPort (base n r H w P g v k : ℕ) : Decision × ℕ :=
  let sender := rawSource r H w v k
  match sender.1 with
  | none => (zero, sender.2 + 1)
  | some (u, t) =>
    ((.fetch (rectangleAddress base n r g u (P + r + 4 + t)), decide (u = v ∧ t = k)),
      sender.2 + 14)

/-- Dispatch within one row. The prefix is a private public-data array, and
the field lengths and widths are public registers. Charges cover boundary
arithmetic, comparisons, branching, and the calculation of the result. -/
def dispatchRow (L : Lengths) (n r H w base P : ℕ) (prefixAt : ℕ → Bool) (g v j : ℕ) :
    Decision × ℕ :=
  if j < P then ((.literal (prefixAt j), false), 3)
  else if j < P + r then ((.literal (v.testBit (j - P)), false), 8)
  else if j < P + r + 4 then (dispatchHeader L base n r P g v (j - (P + r)), 26)
  else if j < P + r + 4 + width r H w then
    let result := dispatchPort base n r H w P g v (j - (P + r + 4))
    (result.1, result.2 + 12)
  else (zero, 12)

/-- Scalar program, with group, site and within-row bit extracted from the
enumeration counter. The four quotient/remainder operations and the shift
constructing `2^r` cost five word steps. -/
def dispatch (L : Lengths) (n r H w base P : ℕ) (prefixAt : ℕ → Bool) (i : ℕ) :
    Decision × ℕ :=
  let row := i / n
  let result := dispatchRow L n r H w base P prefixAt (row / 2 ^ r) (row % 2 ^ r) (i % n)
  (result.1, result.2 + 5)

theorem dispatch_work (L : Lengths) (n r H w base P : ℕ) (prefixAt : ℕ → Bool) (i : ℕ) :
    (dispatch L n r H w base P prefixAt i).2 ≤ 6 * r + 63 := by
  simp only [dispatch, dispatchRow]
  split_ifs <;> try omega
  rename_i hj
  have h := rawSource_work r H w (i / n % 2 ^ r) (i % n - (P + r + 4))
  simp only [dispatchPort]
  split <;> omega

variable {L : Lengths} {n r H w : ℕ}

namespace Layout

variable (Q : Layout L n r H w)

abbrev P := (UniversalMachine.programPrefix Q.program).length

/-- The prefix table is indexed in private storage and padded by zero. -/
def prefixAt (j : ℕ) : Bool := (UniversalMachine.programPrefix Q.program)[j]?.getD false

private def rawRef : Ref L r H w → RawCopy
  | .literal b => .literal b
  | .header j => .fetch j.address.val
  | .shared b => .fetch (Q.bitAddress (Q.internalOwner b).val).val

private theorem middle_raw (v : Fin L.middleCut) :
    Q.rawRef (.shared (.inl v)) =
      .fetch (rectangleAddress Q.scratchBase n r 0 v.val (Q.P + r + 3)) := by
  unfold rawRef
  apply congrArg RawCopy.fetch
  change Q.scratchBase + (Q.P + (r + 3) + n * (v.val + 2 ^ r * 0)) = _
  simp [rectangleAddress, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem port_raw (g : Fin 2) (p : SharedBit r H w) :
    Q.rawRef (.shared (.inr (g, p))) = .fetch (rectangleAddress Q.scratchBase n r g.val p.val.1.val
      (Q.P + r + 4 + (offset r H w p.val.2).val)) := by
  unfold rawRef
  apply congrArg RawCopy.fetch
  change Q.scratchBase + (Q.P + (r + (4 + (offset r H w p.val.2).val)) +
    n * (p.val.1.val + 2 ^ r * g.val)) = _
  simp [rectangleAddress, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem dispatchHeader_eq (g : Fin 2) (v : Fin (2 ^ r)) (j : Fin 4) :
    dispatchHeader L Q.scratchBase n r Q.P g.val v.val j.val =
      (Q.rawRef (headerRef L g v j), decide (j = 3 ∧ g = 0 ∧ v.val < L.middleCut)) := by
  fin_cases j <;> fin_cases g <;>
    simp [dispatchHeader, headerRef, zero] <;>
    split_ifs <;> (try simp only [middle_raw]) <;> simp_all [rawRef, Header.address, rectangleAddress]

private theorem dispatchPort_eq (g : Fin 2) (v : Fin (2 ^ r)) (p : Slot r H w) :
    (dispatchPort Q.scratchBase n r H w Q.P g.val v.val (offset r H w p).val).1 =
      (Q.rawRef (cellRef L (UniversalMachine.programPrefix Q.program).get
        ((g,v), (.inr (.inr (.inr (.inl p))) : RowField Q.program n r H w))), decide (IsSend (v,p))) := by
  simp only [cellRef]
  split
  · rename_i hs
    have hd : ¬ IsSend (v, p) := by
      intro h
      have he := (sourcePort_eq_self_iff _).mpr ((designated_iff _).mpr h)
      rw [sourcePort_eq_source, hs] at he
      contradiction
    simp [dispatchPort, rawSource_offset, sourcePort_eq_source, hs, zero, rawRef, hd]
  · rename_i y hs
    simp only [dispatchPort, rawSource_offset, sourcePort_eq_source, hs, Option.map_some]
    rw [port_raw]
    have he : y.1.val = v.val ∧ (offset r H w y.2).val = (offset r H w p).val ↔ IsSend (v, p) := by
      rw [← designated_iff, ← sourcePort_eq_self_iff, sourcePort_eq_source, hs, Option.some.injEq]
      constructor
      · rintro ⟨ha,hb⟩
        exact Prod.ext (Fin.ext ha) ((offset r H w).injective (Fin.ext hb))
      · rintro rfl
        exact ⟨rfl, rfl⟩
    rw [decide_eq_decide.mpr he]

private theorem testBit_wordBits (v : Word r) (a : Fin r) : v.val.testBit a.val = wordBits r v a := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change decide (v.val / 2 ^ a.val % 2 = 1) = (finFunctionFinEquiv.symm v a == 1)
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, Fin.ext_iff, finFunctionFinEquiv_symm_apply_val]
  rfl

private theorem dispatchRow_eq (g : Fin 2) (v : Fin (2 ^ r)) (f : RowField Q.program n r H w) :
    (dispatchRow L n r H w Q.scratchBase Q.P Q.prefixAt g.val v.val (rowIndex Q.program Q.fits f).val).1 =
      (Q.rawRef (cellRef L (UniversalMachine.programPrefix Q.program).get ((g,v), f)),
        cellOwner L ((g,v), f)) := by
  rcases f with p | (a | (t | (port | pad)))
  · change (dispatchRow _ _ _ _ _ _ _ _ _ _ p.val).1 = (.literal _, false)
    have hp : p.val < Q.P := p.isLt
    simp [dispatchRow, hp, prefixAt]
  · change (dispatchRow _ _ _ _ _ _ _ _ _ _ (Q.P + a.val)).1 = (.literal (wordBits r v a), false)
    have ha := a.isLt
    rw [dispatchRow, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
      testBit_wordBits]
  · change (dispatchRow _ _ _ _ _ _ _ _ _ _ (Q.P + (r + t.val))).1 = _
    have ht := t.isLt
    rw [dispatchRow, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [show Q.P + (r + t.val) - (Q.P + r) = t.val by omega]
    exact Q.dispatchHeader_eq g v t
  · let k := (offset r H w port).val
    change (dispatchRow _ _ _ _ _ _ _ _ _ _ (Q.P + (r + (4 + k)))).1 = _
    have hk : k < width r H w := (offset r H w port).isLt
    rw [dispatchRow, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    rw [show Q.P + (r + (4 + k)) - (Q.P + r + 4) = k by omega]
    exact Q.dispatchPort_eq g v port
  · change (dispatchRow _ _ _ _ _ _ _ _ _ _ (Q.P + (r + (4 + (width r H w + pad.val))))).1 = zero
    rw [dispatchRow, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]

private theorem dispatch_coordinates (g : Fin 2) (v : Fin (2 ^ r)) (f : RowField Q.program n r H w) :
    (PrimedInputRAM.dispatch L n r H w Q.scratchBase Q.P Q.prefixAt (Q.coordinates ((g,v), f)).val).1 =
      (Q.rawRef (cellRef L (UniversalMachine.programPrefix Q.program).get ((g,v), f)),
        cellOwner L ((g,v), f)) := by
  let j := (rowIndex Q.program Q.fits f).val
  have hj : j < n := (rowIndex Q.program Q.fits f).isLt
  let row := v.val + 2 ^ r * g.val
  have hq : (Q.coordinates ((g,v), f)).val = j + n * row := rfl
  have hrow : (j + n * row) / n = row := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  have hbit : (j + n * row) % n = j := by simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  have hg : row / 2 ^ r = g.val := by
    rw [show row = v.val + 2 ^ r * g.val by rfl, Nat.add_mul_div_left _ _ (Nat.two_pow_pos r),
      Nat.div_eq_of_lt v.isLt, Nat.zero_add]
  have hv : row % 2 ^ r = v.val := by simp [row, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.isLt]
  simp only [PrimedInputRAM.dispatch, hq, hrow, hbit, hg, hv]
  exact Q.dispatchRow_eq g v f

/-- Every header or scratch address returned by the natural-number
calculation fits the physical address word before the conversion. -/
theorem dispatch_fetch_lt (i : Fin (positions n r)) {a : ℕ}
    (ha : (PrimedInputRAM.dispatch L n r H w Q.scratchBase
      (UniversalMachine.programPrefix Q.program).length Q.prefixAt i.val).1.1 = .fetch a) : a < 2 ^ w := by
  obtain ⟨⟨⟨g,v⟩, f⟩, rfl⟩ := Q.coordinates.surjective i
  rw [Q.dispatch_coordinates g v f] at ha
  cases hr : cellRef L (UniversalMachine.programPrefix Q.program).get ((g,v), f) with
  | literal b => simp [hr, rawRef] at ha
  | header j =>
    simp [hr, rawRef] at ha
    exact ha ▸ (Q.readHeader j).isLt
  | shared b =>
    simp [hr, rawRef] at ha
    exact ha ▸ (Q.bitAddress (Q.internalOwner b).val).isLt

/-- Convert the arithmetic result into the actual source instruction of a
bounded-word burst RAM. At every valid position the fetch address fits. -/
def compileCopy (bitWord : Bool → Word w) : RawCopy → CopySource w
  | .literal b => .literal (bitWord b)
  | .fetch a => .fetch (Fin.ofNat (2 ^ w) a)

private theorem compile_rawRef (bitWord : Bool → Word w) (ref : Ref L r H w) :
    compileCopy bitWord (Q.rawRef ref) = Q.refSource bitWord ref := by
  cases ref with
  | literal b => rfl
  | header j =>
    apply congrArg CopySource.fetch
    exact Fin.ext (Nat.mod_eq_of_lt (Q.readHeader j).isLt)
  | shared b =>
    apply congrArg CopySource.fetch
    exact Fin.ext (Nat.mod_eq_of_lt (Q.bitAddress (Q.internalOwner b).val).isLt)

/-- Both instructions needed by the two loops at this flattened position. -/
def dispatch (bitWord : Bool → Word w) (i : Fin (positions n r)) : CopySource w × Bool :=
  let d := PrimedInputRAM.dispatch L n r H w Q.scratchBase Q.P Q.prefixAt i.val
  (compileCopy bitWord d.1.1, d.1.2)

/-- The scalar dispatcher recovers both the second-pass copy source and
the first-pass owner decision at every position. -/
theorem dispatch_eq (bitWord : Bool → Word w) (i : Fin (positions n r)) :
    Q.dispatch bitWord i = (Q.source bitWord i, Q.owns i) := by
  obtain ⟨⟨⟨g,v⟩, f⟩, rfl⟩ := Q.coordinates.surjective i
  change (compileCopy bitWord (PrimedInputRAM.dispatch _ _ _ _ _ _ _ _ _).1.1, _) =
    (Q.refSource bitWord (cellRef L (UniversalMachine.programPrefix Q.program).get
      (Q.coordinates.symm (Q.coordinates ((g,v),f)))),
      cellOwner L (Q.coordinates.symm (Q.coordinates ((g,v),f))))
  rw [Equiv.symm_apply_apply, Q.dispatch_coordinates g v f, Q.compile_rawRef]

end Layout
end PrimedInputRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedInputRAMOpcodes
section
/-!
# Fixed word code for the two input passes

The persistent cursor ranges first over the chosen-bit rectangle, then over
the assembled-input rectangle. A common dispatch computes the bit's source
and its owner flag. The port arithmetic routine supplies the sender site and
within-port offset. All other field handling, including the three supplied
cut lengths, is given by the explicit word instructions below.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM.Opcodes

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

/-- Structured word code for the primed input passes, with 48 private registers and 16 public
words. -/
abbrev Code := PrimedInputRAM.Flow 48 16
/-- Index of a private register in the primed input dispatcher. -/
abbrev Reg := Fin 48
/-- Index of a public parameter word of the primed input dispatcher. -/
abbrev Pub := Fin 16

/-- Code for a single arithmetic or word-memory instruction. -/
def line (op : Op 48 16) : Code := .line op

/-- Load a two-bit literal into the destination register. -/
def set (dst : Reg) (value : Word 2) := line (.constant dst value)
/-- Load the indexed public word into a private register. -/
def load (dst : Reg) (j : Pub) := line (.publicWord dst j)
/-- Apply a binary word operation to two registers and store its result in the destination
register. -/
def bin (op : BinaryOp) (dst x y : Reg) := line (.binary op dst x y)
/-- Copy a word by adding the source to register 0, which the parameter loader initializes to
zero. -/
def copy (dst src : Reg) := bin .add dst src 0
/-- Read an external word at the address held in a register into the destination register. -/
def read (dst addr : Reg) := line (.read dst addr)
/-- Write the source register's word to the external address held in the address register. -/
def write (addr src : Reg) := line (.write addr src)

/-- Straight sequence of instructions or structured blocks. -/
def sequence (first : Code) (rest : List Code) : Code := rest.foldl Flow.seq first

/-- Constants, public geometry, persistent cursor, and the pair-specific
cut lengths supplied by the three external header words. -/
def parameterTail : List (Op 48 16) :=
  [.constant 1 1, .constant 2 2, .constant 3 3, .stateWord 4, .publicWord 5 0,
    .publicWord 6 1, .publicWord 7 2, .publicWord 8 3, .publicWord 9 4, .publicWord 10 5,
    .publicWord 11 6, .publicWord 12 7, .publicWord 13 8, .publicWord 14 9, .publicWord 15 10,
    .publicWord 16 11, .publicWord 17 12, .read 18 0, .read 19 1, .read 20 2]

/-- Initialize the constants, load the persistent cursor and public layout words, then read the
three cut lengths from external memory. -/
def loadParameters : Code := parameterTail.foldl (fun a op ↦ .seq a (.line op)) (set 0 0)

/-- Registers 21 through 24 hold the flat index, group, site and within-row
offset. Register 29 is the next persistent cursor and 30 is the output
address of the current pass. -/
def unpackCursor : Code := sequence (bin .mod 21 4 5)
  [bin .div 31 21 6, bin .div 22 31 7, bin .mod 23 31 7, bin .mod 24 21 6,
    bin .add 29 4 1, bin .add 30 11 4]

/-- Result registers are 26 (address or bit), 27 (fetch flag), 28 (owner
flag). Writing all three on each branch also covers a missing or padded bit. -/
def literalZero : Code := sequence (set 26 0) [set 27 0, set 28 0]

/-- Extract the indicated bit by shifting and masking, then mark the result as a literal
without a first-pass choice. -/
def literalBit (src amount : Reg) : Code := sequence (bin .shiftRight 26 src amount)
  [bin .bitAnd 26 26 1, set 27 0, set 28 0]

/-- Run the supplied address computation and flag the result as a memory fetch, recording
whether this cell owns a first-pass choice. -/
def fetched (addressCode : Code) (own : Bool) : Code :=
  sequence addressCode [set 27 1, set 28 (if own then 1 else 0)]

/-- Fetch the index bit of this very group, with zero beyond the supplied
fixed length. Header bit arrays start immediately after the length words. -/
def indexField : Code := .ifLt 23 14
  (fetched (sequence (bin .mul 26 22 14) [bin .add 26 26 23, bin .add 26 26 3]) false)
  literalZero

/-- Compute the fixed base `3 + 2*indexLength` of the advice array. -/
def adviceBase : Code := sequence (bin .mul 26 2 14) [bin .add 26 26 3]

/-- Resolve the site's advice bit to its header address within the supplied advice length, and
to a literal zero beyond it. -/
def adviceField : Code := .ifLt 23 15
  (fetched (sequence adviceBase [bin .add 26 26 23]) false) literalZero

/-- Resolve an incoming outer cut bit using the left cut length and its header offset
immediately after the advice. -/
def leftField : Code := .ifLt 23 18
  (fetched (sequence adviceBase [bin .add 26 26 15, bin .add 26 26 23]) false) literalZero

/-- Resolve an outgoing outer cut bit using the right cut length and its header offset beyond
the reserved left cut array. -/
def rightField : Code := .ifLt 23 20
  (fetched (sequence adviceBase [bin .add 26 26 15, bin .add 26 26 16, bin .add 26 26 23]) false)
  literalZero

/-- A middle cut bit is read from the first group's outgoing slot. -/
def middleField (own : Bool) : Code := .ifLt 23 19
  (fetched (sequence (bin .mul 26 23 6)
    [bin .add 26 26 11, bin .add 26 26 12, bin .add 26 26 8, bin .add 26 26 3]) own)
  literalZero

/-- Dispatch the four one-bit fields using their offset in register 25. -/
def headerFields : Code :=
  .ifEq 25 0 indexField (.ifEq 25 1 adviceField
    (.ifEq 25 2 (.ifEq 22 0 leftField (middleField false)) (.ifEq 22 0 (middleField true) rightField)))

/-- Translate a raw transcript sender into its chosen-bit scratch address.
The port routine sets registers 32 (present), 33 (sender), 34 (offset). -/
def portResult : Code := .ifEq 32 0 literalZero
  (sequence (bin .mul 26 22 7) [bin .add 26 26 33, bin .mul 26 26 6, bin .add 26 26 11,
    bin .add 26 26 12, bin .add 26 26 8, bin .add 26 26 3, bin .add 26 26 1, bin .add 26 26 34,
    set 27 1, .ifEq 23 33 (.ifEq 25 34 (set 28 1) (set 28 0)) (set 28 0)])

/-- Extract the address bit or identify one of the fixed-width header/port
intervals by comparisons against their exclusive ends. Register 35 holds
a temporary boundary; the port block can reuse it after entering. -/
def dispatch (port : Code) : Code := .ifLt 24 12 (literalBit 17 24)
  (sequence (bin .add 35 12 8) [
    .ifLt 24 35 (sequence (bin .sub 25 24 12) [literalBit 23 25])
      (sequence (bin .sub 25 24 35) [bin .add 35 35 3, bin .add 35 35 1,
        .ifLt 24 35 headerFields
          (sequence (bin .sub 25 24 35) [bin .add 35 35 13,
            .ifLt 24 35 (sequence port [portResult]) literalZero])])])

/-- A designated cell has two different paths even if the stored value
already equals the chosen value. A nondesignated cell takes only the
deterministic skip. Second-pass cells always write one output word. -/
def act : Code := .ifLt 4 5
  (.ifEq 28 1 (.branch (write 30 1) (write 30 0)) (set 28 0))
  (.ifEq 27 1 (sequence (read 26 26) [write 30 26]) (write 30 26))

/-- Fixed body of a data call. Its exit register is 29. The terminal cursor
may enter the next phase of the auxiliary machine. -/
def dataCall (port : Code) : Code := sequence loadParameters [unpackCursor, dispatch port, act]

/-- A physical opcode table with constant instruction count across lengths
when the port block is fixed. -/
def table (port : Code) := (dataCall port).template (some 29)

/-- The template executes the control graph with the true burst interpreter
for every raw memory and branch stream. -/
theorem table_executes (port : Code) {w : ℕ} (pub : Pub → Word w) (state : Word w)
    (mem : Memory w) (bits : List Bool) (fuel : ℕ) :
    let cmd := dataCall port
    let M := (table port).instantiate w pub
    execute M.program fuel (M.program.start state) mem bits =
      Flow.run cmd pub state
        (fun left rs mem' bs => execute M.program left ⟨cmd.exitPC,state,rs,fun _ => 0⟩ mem' bs)
        fuel cmd.entry (fun _ => 0) mem bits :=
  Flow.template_executes (dataCall port) (some 29) pub state mem bits fuel

end PrimedInputRAM.Opcodes

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedInputRAMOpcodeFields
section
/-!
# Native word instructions for literals and header fields

The four header fields choose between a literal zero and an address derived from the
loaded parameters. A middle-cut bit is owned only by the outgoing endpoint of group
zero. All paths in these blocks update only the payload, fetch flag, and owner flag.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM.Opcodes

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

/-- Register output common to all field decisions. -/
def fieldResult (rs : Regs w 48) (d : RawCopy × Bool) : Regs w 48 :=
  let (value, fetch) := match d.1 with
    | .literal b => (encodeBit w b, (0 : Word w))
    | .fetch addr => ((addr : Word w), 1)
  Function.update (Function.update (Function.update rs (26 : Reg) value) 27 fetch) 28 (encodeBit w d.2)

@[simp] theorem fieldResult_payload (rs : Regs w 48) (d : RawCopy × Bool) :
    fieldResult rs d 26 = match d.1 with
      | .literal b => encodeBit w b
      | .fetch addr => (addr : Word w) := by
  rcases d with ⟨src, own⟩
  cases src <;> rfl

@[simp] theorem fieldResult_fetch (rs : Regs w 48) (d : RawCopy × Bool) :
    fieldResult rs d 27 = match d.1 with
      | .literal _ => 0
      | .fetch _ => 1 := by
  rcases d with ⟨src, own⟩
  cases src <;> rfl

@[simp] theorem fieldResult_owner (rs : Regs w 48) (d : RawCopy × Bool) :
    fieldResult rs d 28 = encodeBit w d.2 := by
  rcases d with ⟨src, own⟩
  cases src <;> rfl

theorem fieldResult_other (rs : Regs w 48) (d : RawCopy × Bool) (i : Reg)
    (h26 : i ≠ 26) (h27 : i ≠ 27) (h28 : i ≠ 28) : fieldResult rs d i = rs i := by
  rcases d with ⟨src, own⟩
  cases src <;> simp [fieldResult, Function.update_of_ne, h26, h27, h28]

/-- The shift-and-mask implements the mathematical bit, including shifts beyond
the end of the word. -/
theorem readBit_word (hw : 0 < w) (x j : Word w) :
    BinaryOp.bitAnd.eval (BinaryOp.shiftRight.eval x j) 1 = encodeBit w (x.val.testBit j.val) := by
  have hone := Nat.one_lt_two_pow hw.ne'
  by_cases hj : j.val < w
  · have hshift : x.val / 2^j.val < 2^w := (Nat.div_le_self ..).trans_lt x.isLt
    rcases Nat.mod_two_eq_zero_or_one (x.val / 2^j.val) with hb | hb <;>
      simp [BinaryOp.eval, hj, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hshift,
        Nat.mod_eq_of_lt hone, Nat.testBit_eq_decide_div_mod_eq, hb, encodeBit]
  · have ht := Nat.testBit_lt_two_pow (x := x.val) (i := j.val)
        (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj)))
    simp [BinaryOp.eval, hj, ht, encodeBit]

theorem exec_literalZero (pub : Pub → Word w) (state : Word w) (rs : Regs w 48) (m : Memory w) :
    Flow.Exec pub state literalZero rs m (List.replicate 3 .tick)
      (fieldResult rs (.literal false, false)) m :=
  (Flow.once_sound pub state false literalZero rs m rfl).1

theorem exec_literalBit (pub : Pub → Word w) (state : Word w) (rs : Regs w 48) (m : Memory w)
    (hw : 0 < w) (hone : rs 1 = 1) (src amount : Reg) :
    Flow.Exec pub state (literalBit src amount) rs m (List.replicate 4 .tick)
      (fieldResult rs (.literal ((rs src).val.testBit (rs amount).val), false)) m := by
  apply (Flow.once_sound pub state false _ rs m ?_).1
  change some (_, Function.update (Function.update (Function.update (Function.update rs (26 : Reg) _)
    26 (BinaryOp.bitAnd.eval (BinaryOp.shiftRight.eval (rs src) (rs amount)) (rs 1))) 27 0) 28 0, m) = _
  rw [Function.update_idem, hone, readBit_word hw]
  rfl

/-- Register values after loading the public dimensions and cut lengths and
decoding the current row's group, site, and header offset. -/
structure HeaderRegisters (rs : Regs w 48) (L : Lengths) (base n r P g v j : ℕ) : Prop where
  zero : (rs 0).val = 0
  one : (rs 1).val = 1
  two : (rs 2).val = 2
  three : (rs 3).val = 3
  rowWidth : (rs 6).val = n
  siteBits : (rs 8).val = r
  baseAddr : (rs 11).val = base
  prefixWidth : (rs 12).val = P
  indexWidth : (rs 14).val = L.index
  adviceWidth : (rs 15).val = L.advice
  cutCapacity : (rs 16).val = L.cutCapacity
  leftCut : (rs 18).val = L.leftCut
  middleCut : (rs 19).val = L.middleCut
  rightCut : (rs 20).val = L.rightCut
  group : (rs 22).val = g
  site : (rs 23).val = v
  offset : (rs 25).val = j

private theorem regCast {x : Word w} {v : ℕ} (h : x.val = v) : x = (v : Word w) := by
  rw [← h, Fin.cast_val_eq_self]

theorem once_headerFields (pub : Pub → Word w) (state : Word w) (bit : Bool)
    (rs : Regs w 48) (m : Memory w) {L : Lengths} {base n r P g v j : ℕ}
    (h : HeaderRegisters rs L base n r P g v j) (hj : j < 4) :
    ∃ t, Flow.once pub state bit headerFields rs m = some (List.replicate t .tick,
      fieldResult rs (dispatchHeader L base n r P g v j), m) := by
  have ej₀ : rs 25 = rs 0 ↔ j = 0 := by rw [Fin.ext_iff, h.offset, h.zero]
  have ej₁ : rs 25 = rs 1 ↔ j = 1 := by rw [Fin.ext_iff, h.offset, h.one]
  have ej₂ : rs 25 = rs 2 ↔ j = 2 := by rw [Fin.ext_iff, h.offset, h.two]
  have eg : rs 22 = rs 0 ↔ g = 0 := by rw [Fin.ext_iff, h.group, h.zero]
  have vi : rs 23 < rs 14 ↔ v < L.index := by rw [Fin.lt_def, h.site, h.indexWidth]
  have va : rs 23 < rs 15 ↔ v < L.advice := by rw [Fin.lt_def, h.site, h.adviceWidth]
  have vl : rs 23 < rs 18 ↔ v < L.leftCut := by rw [Fin.lt_def, h.site, h.leftCut]
  have vm : rs 23 < rs 19 ↔ v < L.middleCut := by rw [Fin.lt_def, h.site, h.middleCut]
  have vr : rs 23 < rs 20 ↔ v < L.rightCut := by rw [Fin.lt_def, h.site, h.rightCut]
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  case' inl =>
    by_cases hv : v < L.index <;> refine ⟨if v < L.index then 7 else 5, ?_⟩
  case' inr.inl =>
    by_cases hv : v < L.advice <;> refine ⟨if v < L.advice then 8 else 6, ?_⟩
  case' inr.inr.inl =>
    refine ⟨if g = 0 then (if v < L.leftCut then 11 else 8)
      else (if v < L.middleCut then 12 else 8), ?_⟩
    by_cases hg : g = 0 <;> by_cases hv : v < (if g = 0 then L.leftCut else L.middleCut)
    all_goals simp only [hg, ↓reduceIte] at hv
  case' inr.inr.inr =>
    refine ⟨if g = 0 then (if v < L.middleCut then 12 else 8)
      else (if v < L.rightCut then 12 else 8), ?_⟩
    by_cases hg : g = 0 <;> by_cases hv : v < (if g = 0 then L.middleCut else L.rightCut)
    all_goals simp only [hg, ↓reduceIte] at hv
  all_goals
    simp (config := { decide := true }) only [headerFields, Flow.once, indexField, adviceField, leftField, middleField,
      rightField, dispatchHeader, ↓reduceIte, *]
  all_goals first | rfl |
    (simp [fetched, adviceBase, sequence, bin, set, line, Flow.once, Op.effect, BinaryOp.eval,
      fieldResult, rectangleAddress, encodeBit, Function.update_idem, regCast h.group,
      regCast h.indexWidth, regCast h.adviceWidth, regCast h.cutCapacity, regCast h.site,
      regCast h.baseAddr, regCast h.rowWidth, regCast h.prefixWidth, regCast h.siteBits,
      regCast h.two, regCast h.three, add_assoc, add_comm, add_left_comm]; rfl)

/-- Bounded, probe-free execution of all four supplied header fields. -/
theorem exec_headerFields (pub : Pub → Word w) (state : Word w) (rs : Regs w 48) (m : Memory w)
    {L : Lengths} {base n r P g v j : ℕ} (h : HeaderRegisters rs L base n r P g v j) (hj : j < 4) :
    ∃ t ≤ headerFields.length, Flow.Exec pub state headerFields rs m (List.replicate t .tick)
      (fieldResult rs (dispatchHeader L base n r P g v j)) m := by
  obtain ⟨t, ht⟩ := once_headerFields pub state false rs m h hj
  have hs := Flow.once_sound pub state false headerFields rs m ht
  exact ⟨t, by simpa only [List.length_replicate] using hs.2, hs.1⟩

end PrimedInputRAM.Opcodes

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.LiveHeaderBits
section
/-!
# Native reads of the distributed live header

One processor location stores its four local header bits in the low end of
one external word. A microcall addresses a single site, extracts a statically
chosen field, and stores one bit in a separate scratch array. The cursor and
the array base are words, independently of the distributed index length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveHeader

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

theorem testBit_wordBits (x : Word w) (i : Fin w) :
    x.val.testBit i.val = RAMSerialization.wordBits w x i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change decide (x.val / 2 ^ i.val % 2 = 1) = (finFunctionFinEquiv.symm x i == 1)
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, Fin.ext_iff, finFunctionFinEquiv_symm_apply_val]
  rfl

theorem extract_packed_bit (hw : 4 ≤ w) (h : ProcessorInput.Header) (slot : Fin 4) :
    BinaryOp.bitAnd.eval (BinaryOp.shiftRight.eval (ProcessorInput.headerWord hw h)
      (Fin.ofNat _ slot.val)) 1 = PrimedInputRAM.encodeBit w (h slot) := by
  have hlt : slot.val < 2^w := slot.isLt.trans_le (show 4 ≤ 2^w from by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hw; norm_num at this; omega)
  rw [PrimedInputRAM.Opcodes.readBit_word (by omega), Fin.val_ofNat, Nat.mod_eq_of_lt hlt]
  rw [show slot.val = (slot.castLE hw).val from rfl, testBit_wordBits, ProcessorInput.headerWord_bit]

/-- A slot extractor. Register 0 holds the site address. Register 1 receives
the bit word. The scratch registers are 2 and 3. -/
def fetch (slot : Fin 4) {k : ℕ} : List (Op 12 k) :=
  [.read 1 0, .constant 2 slot, .binary .shiftRight 1 1 2, .constant 3 1, .binary .bitAnd 1 1 3]

/-- Copy one field of the processor at `state - pub 0` to the same offset in
the scratch array beginning at `pub 1`, and advance the persistent cursor.
This is a constant instruction list at every input length. -/
def copyCell (slot : Fin 4) : List (Op 12 2) :=
  [.stateWord 4, .publicWord 5 0, .binary .sub 0 4 5] ++ fetch slot ++
    [.publicWord 6 1, .binary .add 6 6 0, .write 6 1, .binary .add 7 4 3]

/-- The exact interpreter trace of a copy call, on arbitrary external memory. -/
theorem copyCell_trace (hw : 4 ≤ w) (slot : Fin 4) (pub : Fin 2 → Word w)
    (state : Word w) (rs : Regs w 12) (m : Memory w) :
    let addr := state - pub 0
    let dst := pub 1 + addr
    let v := m addr.val
    let b := PrimedInputRAM.encodeBit w (v.val.testBit slot.val)
    ∃ es rs', trace pub state (copyCell slot) rs m = some (es, rs', writeMemory m dst b) ∧
      rs' 7 = state + 1 ∧ es.length = 12 ∧ countProbes es = 2 ∧ choiceBits es = [] := by
  have hlt : slot.val < 2 ^ w := slot.isLt.trans_le (show 4 ≤ 2^w from by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hw; norm_num at this; omega)
  simp (config := { decide := true }) [copyCell, fetch, trace, Op.effect, Function.update,
    show BinaryOp.add.eval = (· + · : Word w → Word w → Word w) from rfl,
    show BinaryOp.sub.eval = (· - · : Word w → Word w → Word w) from rfl,
    PrimedInputRAM.Opcodes.readBit_word (by omega : 0 < w),
    Nat.mod_eq_of_lt hlt, countProbes, choiceBits]

/-- A correctly packed header is copied to the unpacked destination array as a
single bit. The native program takes two probes and returns the next cursor. -/
theorem copyCell_native (hw : 4 ≤ w) (slot : Fin 4) (pub : Fin 2 → Word w)
    (state : Word w) (m : Memory w) (h : ProcessorInput.Header)
    (hm : m (state - pub 0).val = ProcessorInput.headerWord hw h) :
    let dst := pub 1 + (state - pub 0)
    let machine := (template (copyCell slot) 7).instantiate w pub
    ∃ es, execute machine.program 13 (machine.program.start state) m [] = some ⟨es, some (state + 1)⟩ ∧
      after m es = writeMemory m dst (PrimedInputRAM.encodeBit w (h slot)) ∧
      es.length = 12 ∧ countProbes es = 2 ∧ choiceBits es = [] := by
  dsimp only
  let addr := state - pub 0
  obtain ⟨es, rs, ht, hr, hl, hp, hc⟩ := copyCell_trace hw slot pub state (fun _ => 0) m
  have hbit : (m addr.val).val.testBit slot.val = h slot := by
    change (m (state - pub 0).val).val.testBit (slot.castLE hw).val = h slot
    rw [hm, testBit_wordBits, ProcessorInput.headerWord_bit]
  refine ⟨es, ?_, ?_, hl, hp, hc⟩
  · change execute ((template (copyCell slot) 7).instantiate w pub).program (1 + (copyCell slot).length)
      ⟨_,state,fun _ => 0,fun _ => 0⟩ m [] = _
    rw [execute_template, run_eq_trace, ht]
    simp [hr]
  · have hd : after m es = writeMemory m (pub 1 + addr)
        (PrimedInputRAM.encodeBit w ((m addr.val).val.testBit slot.val)) := by
      simp (config := { decide := true }) [copyCell, fetch, trace, Op.effect, Function.update] at ht
      rw [← ht.1]
      exact ht.2.2
    rwa [hbit] at hd

end LiveHeader

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralCurvature
section
/-!
# The squared midpoint inequality for wire metric spaces

Section 4.1 rescales the three segments from a midpoint to the three
marked vertices. In each tangent sector the distance from the first ray at
time `t` to the second ray at time one obeys a Euclidean quadratic law.
The triangle inequality between the opposite rays at arbitrary `t` forces
the comparison at the original midpoint. Saturation forces each original
sector to have its Euclidean distances at every parameter.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set

variable (k : Type*) [Field k] {X : Type*} [MetricSpace X] {o x y z : X}

private theorem tangentRay_vertex_sq (hf : HasFractions X) (hT : FractionTransport X)
    (hTT : FractionTransport (Tangent o)) (hr : RealizableConfigurations k X)
    (a : RadialSegment o x) (c : RadialSegment o z) (t : ℝ) (ht : 0 ≤ t) :
    dist (tangentRay a t) (tangentRay c 1) ^ 2 =
      t ^ 2 * dist o x ^ 2 + dist o z ^ 2 +
        t * (radialSlope a c ^ 2 - dist o x ^ 2 - dist o z ^ 2) := by
  let f := tangent_hasFractions hf o
  let A := tangentRay a
  let C := tangentRay c
  have hc (r : ℝ) (hr : r ∈ Ici 0) : dist (A r) (C r) = radialSlope a c * r :=
    tangentRay_cross hT a c hr
  have haxis₁ := sectorPoint_axis_left f A C hc ht (show t ∈ Ici 0 from ht)
  have haxis₂ := sectorPoint_axis_right f A C hc (r := 1) zero_le_one (by norm_num : (1 : ℝ) ∈ Ici 0)
  let p : ℝ × ℝ := (t, 0)
  let q : ℝ × ℝ := (0, 1)
  have hp : p ∈ sectorDomain (Ici 0) := ⟨ht, le_rfl, by simpa [p] using ht⟩
  have hq : q ∈ sectorDomain (Ici 0) := ⟨le_rfl, zero_le_one, by norm_num [q]⟩
  have hsq := sectorPoint_dist_sq k f hTT (tangent_realizableConfigurations hr o)
    (convex_Ici _) (by norm_num : (0 : ℝ) ∈ Ici 0) (by norm_num : (1 : ℝ) ∈ Ici 0)
    (fun _ hr _ hs ↦ tangentRay_speed a hr hs) (fun _ hr _ hs ↦ tangentRay_speed c hr hs)
    hc hp hq
  have heq : dist (A t) (C 1) = dist (sectorPoint f A C p) (sectorPoint f A C q) := calc
    dist (A t) (C 1) = dist (C 1) (A t) := dist_comm _ _
    _ = dist (C 1) (sectorPoint f A C p) := PseudoMetricSpace.dist_eq_of_dist_zero _ haxis₁
    _ = dist (sectorPoint f A C p) (C 1) := dist_comm _ _
    _ = _ := (PseudoMetricSpace.dist_eq_of_dist_zero _ haxis₂).symm
  change dist (A t) (C 1) ^ 2 = _
  rw [heq, hsq]
  dsimp only [p,q]
  ring

private theorem opposite_slopes (hf : HasFractions X) (hT : FractionTransport X)
    (hTT : FractionTransport (Tangent o)) (hr : RealizableConfigurations k X)
    (ho : AtFraction x y (1 / 2) o) (a : RadialSegment o x) (b : RadialSegment o y)
    (c : RadialSegment o z) :
    2 * (dist o x ^ 2 + dist o z ^ 2) ≤ radialSlope a c ^ 2 + radialSlope b c ^ 2 := by
  have hx := ho.1
  rw [dist_comm x o] at hx
  have hy : dist o y = dist o x := by linarith only [hx, ho.2]
  apply opposite_ray_quadratic_bound dist_nonneg
    (fun t ↦ dist (tangentRay a t) (tangentRay c 1)) (fun t ↦ dist (tangentRay b t) (tangentRay c 1))
  · intro t ht
    rw [← tangentRay_opposite hT ho a b ht, dist_comm (tangentRay b t) (tangentRay c 1)]
    exact dist_triangle _ _ _
  · exact tangentRay_vertex_sq k hf hT hTT hr a c
  · intro t ht
    simpa only [hy] using tangentRay_vertex_sq k hf hT hTT hr b c t ht

/-- Lemma 4.1's inequality when the segment transport inequalities (2.2)
are given in the space and its rescaling at the marked midpoint. -/
theorem squared_midpoint_of_transport (hf : HasFractions X) (hT : FractionTransport X)
    (hTT : FractionTransport (Tangent o)) (hr : RealizableConfigurations k X)
    (ho : AtFraction x y (1 / 2) o) (z : X) :
    2 * dist z o ^ 2 + (1 / 2 : ℝ) * dist x y ^ 2 ≤ dist z x ^ 2 + dist z y ^ 2 := by
  obtain ⟨a⟩ := exists_radialSegment hf hT o x
  obtain ⟨b⟩ := exists_radialSegment hf hT o y
  obtain ⟨c⟩ := exists_radialSegment hf hT o z
  have h := opposite_slopes k hf hT hTT hr ho a b c
  have h₁ := (sq_le_sq₀ (radialSlope_nonneg a c) dist_nonneg).mpr (radialSlope_le_dist a c)
  have h₂ := (sq_le_sq₀ (radialSlope_nonneg b c) dist_nonneg).mpr (radialSlope_le_dist b c)
  have hx := ho.1
  rw [dist_comm x o] at hx
  rw [dist_comm z x, dist_comm z y, dist_comm z o]
  rw [hx] at h
  linarith only [h, h₁, h₂]

/-- Euclidean (possibly degenerate) distances throughout the filled sector
of two segments. The mixed coefficient is determined by the three boundary
lengths, as in the Euclidean cosine rule. -/
def IsEuclideanSector (hf : HasFractions X) (a : RadialSegment o x) (c : RadialSegment o z) : Prop :=
  ∀ p ∈ sectorDomain (Icc (0 : ℝ) 1), ∀ q ∈ sectorDomain (Icc (0 : ℝ) 1),
    dist (sectorPoint hf a.path c.path p) (sectorPoint hf a.path c.path q) ^ 2 =
      (p.1 - q.1) ^ 2 * dist o x ^ 2 + (p.2 - q.2) ^ 2 * dist o z ^ 2 +
      (p.1 - q.1) * (p.2 - q.2) * (dist o x ^ 2 + dist o z ^ 2 - dist x z ^ 2)

private theorem euclideanSector_of_endpointSlope (hf : HasFractions X) (hT : FractionTransport X)
    (hr : RealizableConfigurations k X) (a : RadialSegment o x) (c : RadialSegment o z)
    (h : radialSlope a c = dist x z) : IsEuclideanSector hf a c := by
  have hc := (radialSlope_eq_endpoint hT a c).mp h
  rw [h] at hc
  intro p hp q hq
  exact sectorPoint_dist_sq k hf hT hr (convex_Icc _ _) (by simp) (by simp)
    a.speed c.speed hc hp hq

/-- At equality in Lemma 4.1, both sectors based at the midpoint, joining
the third vertex to each endpoint, are Euclidean throughout. -/
theorem euclideanSectors_of_midpoint_eq (hf : HasFractions X) (hT : FractionTransport X)
    (hTT : FractionTransport (Tangent o)) (hr : RealizableConfigurations k X)
    (ho : AtFraction x y (1 / 2) o) (a : RadialSegment o x) (b : RadialSegment o y)
    (c : RadialSegment o z) (heq : 2 * dist z o ^ 2 + (1 / 2 : ℝ) * dist x y ^ 2 =
      dist z x ^ 2 + dist z y ^ 2) : IsEuclideanSector hf a c ∧ IsEuclideanSector hf b c := by
  have h := opposite_slopes k hf hT hTT hr ho a b c
  have h₁ := (sq_le_sq₀ (radialSlope_nonneg a c) dist_nonneg).mpr (radialSlope_le_dist a c)
  have h₂ := (sq_le_sq₀ (radialSlope_nonneg b c) dist_nonneg).mpr (radialSlope_le_dist b c)
  have hx := ho.1
  rw [dist_comm x o] at hx
  rw [dist_comm z x, dist_comm z y, dist_comm z o] at heq
  rw [hx] at h
  constructor
  · apply euclideanSector_of_endpointSlope k hf hT hr
    apply (sq_eq_sq₀ (radialSlope_nonneg a c) dist_nonneg).mp
    linarith only [h, h₁, h₂, heq]
  · apply euclideanSector_of_endpointSlope k hf hT hr
    apply (sq_eq_sq₀ (radialSlope_nonneg b c) dist_nonneg).mp
    linarith only [h, h₁, h₂, heq]

/-- Equation (4.2) from spectral configurations, using the six-point wire
transport law of Lemma 2.2. No completeness assumption on the target is needed. -/
theorem hasCATZeroSegments_of_wire_transport
    (hwire : ∀ (J : Type) [Fintype J] [Nontrivial J] (F : WireTensor.SpectralPoint k J),
      @FractionTransport J F.wirePseudoMetric)
    (hf : HasFractions X) (hr : RealizableConfigurations k X) :
    SpectralGeometry.HasCATZeroSegments X := by
  have hT : FractionTransport X := fractionTransport_of_realizable hwire hr
  apply hasCATZeroSegments_of_midpoint hf hT
  intro x y z o ho
  exact squared_midpoint_of_transport k hf hT
    (fractionTransport_of_realizable hwire (tangent_realizableConfigurations hr o)) hr ho z

/-- The equality assertion of Lemma 4.1 under the same six-point wire
transport law. The formula applies to every marked point in both sectors. -/
theorem euclideanSectors_of_wire_transport
    (hwire : ∀ (J : Type) [Fintype J] [Nontrivial J] (F : WireTensor.SpectralPoint k J),
      @FractionTransport J F.wirePseudoMetric)
    (hf : HasFractions X) (hr : RealizableConfigurations k X)
    (ho : AtFraction x y (1 / 2) o) (a : RadialSegment o x) (b : RadialSegment o y)
    (c : RadialSegment o z) (heq : 2 * dist z o ^ 2 + (1 / 2 : ℝ) * dist x y ^ 2 =
      dist z x ^ 2 + dist z y ^ 2) : IsEuclideanSector hf a c ∧ IsEuclideanSector hf b c :=
  euclideanSectors_of_midpoint_eq k hf (fractionTransport_of_realizable hwire hr)
    (fractionTransport_of_realizable hwire (tangent_realizableConfigurations hr o)) hr ho a b c heq

end WireGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.GeodesicExtension
section
/-!
# The geodesic completion of a spectral wire pseudometric

Corollary 2.5 of *VP and VNP differ over every field* first forms the union
of successive midpoint extensions, then takes its metric completion.
The transport inequality guarantees that midpoints of Cauchy endpoint
sequences converge. Closure of finite configurations preserves spectral
realizability in the completion.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open WireTensor

/-- Fractional points in a space with spectral transport form a unique
constant-speed geodesic between any two endpoints. -/
theorem existsUnique_segment {X : Type*} [MetricSpace X] (hf : HasFractions X)
    (ht : FractionTransport X) (a b : X) :
    ∃! g : unitInterval → X, g 0 = a ∧ g 1 = b ∧
      ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b := by
  apply SpectralGeometry.existsUnique_constantSpeedSegment _ a b
  intro x y t
  obtain ⟨z, hz⟩ := hf x y t t.property.1 t.property.2
  exact ⟨z, hz, fun _ hw ↦ atFraction_unique ht t.property.1 t.property.2 hw hz⟩

/-- Any distance-preserving map of a pseudometric space into a metric space
induces an isometric embedding of the quotient identifying points at distance
zero. -/
theorem exists_separationQuotient_isometry {A X : Type*} [PseudoMetricSpace A] [MetricSpace X]
    (e : A → X) (he : ∀ a b, dist (e a) (e b) = dist a b) :
    ∃ f : SeparationQuotient A → X, Isometry f ∧ ∀ a, f (.mk a) = e a := by
  let f := SeparationQuotient.lift e (fun x y h ↦ dist_eq_zero.mp ((he x y).trans h.dist_eq_zero))
  refine ⟨f, Isometry.of_dist_eq ?_, fun _ ↦ rfl⟩
  intro x y
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk y
  exact he a b

/-- The completion step of Corollary 2.5, using six-point spectral transport
for Lemma 2.2. The isometric map sends exactly the pairs at wire distance
zero to the same point. -/
theorem exists_geodesic_completion_of_wire_transport {k : Type*} [Field k]
    {J : Type} [Fintype J] [Nontrivial J] (F : SpectralPoint k J)
    (hwire : ∀ (K : Type) [Fintype K] [Nontrivial K] (G : SpectralPoint k K),
      @FractionTransport K G.wirePseudoMetric) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (e : J → X),
      (∀ a b, dist (e a) (e b) = F.wireDistance a b) ∧
      RealizableConfigurations k X ∧ HasFractions X ∧ FractionTransport X ∧
      ∀ a b : X, ∃! g : unitInterval → X, g 0 = a ∧ g 1 = b ∧
        ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b := by
  obtain ⟨M, hJ, hR, hm⟩ := F.exists_midpoint_tower
  let : PseudoMetricSpace (J ⊕ ℕ) := M
  let X := UniformSpace.Completion (J ⊕ ℕ)
  have hX : RealizableConfigurations k X := fun n p ↦ RealizableUpToScale.completion (hR n) p
  have hT : FractionTransport X := fractionTransport_of_realizable hwire hX
  have hmid := midpoints_of_dense_isometry ((↑) : J ⊕ ℕ → X)
    UniformSpace.Completion.coe_isometry UniformSpace.Completion.denseRange_coe hm
    (fractionTransport_of_realizable hwire hR)
  have hf : HasFractions X := by
    intro x y t ht ht'
    apply SpectralGeometry.exists_fractionalPoint_of_midpoints _ x y ht ht'
    intro a b
    obtain ⟨z, hl, hr⟩ := hmid a b
    exact ⟨z, by linarith only [hl], by linarith only [hr]⟩
  exact ⟨X, inferInstance, inferInstance, fun a ↦ ((Sum.inl a : J ⊕ ℕ) : X),
    fun a b ↦ (UniformSpace.Completion.dist_eq _ _).trans (hJ a b),
    hX, hf, hT, existsUnique_segment hf hT⟩

/-- Corollary 2.5. Every finite spectral wire pseudometric embeds, after
identifying zero distances, into a complete geodesic space whose finite
configurations are realizable up to scale. Equation (2.2) holds throughout
the extension and the geodesic between each pair is unique. -/
theorem exists_geodesic_completion {k : Type*} [Field k]
    {J : Type} [Fintype J] [Nontrivial J] (F : SpectralPoint k J) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (e : J → X),
      (∀ a b, dist (e a) (e b) = F.wireDistance a b) ∧
      RealizableConfigurations k X ∧ HasFractions X ∧ FractionTransport X ∧
      ∀ a b : X, ∃! g : unitInterval → X, g 0 = a ∧ g 1 = b ∧
        ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b :=
  exists_geodesic_completion_of_wire_transport F (fun _ _ _ G ↦ G.fractionTransport)

end WireGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.WireCATZero
section
/-!
# CAT(0) completion and the six-party wire inequality

Combining Corollary 2.5, the shifted crossing rigidity, and the squared
midpoint comparison yields a complete CAT(0) target for each spectral point.
The completion still has finite configurations realized by spectral points
over the same coefficient field. Lemma 6.2 then applies to its six wire parties.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open WireTensor SpectralGeometry

/-- Every geodesic space with finite configurations realized by wire metrics
satisfies the CAT(0) squared-distance comparison (4.2). -/
theorem hasCATZeroSegments_of_realizable (k : Type*) [Field k] {X : Type*} [MetricSpace X]
    (hf : HasFractions X) (hr : RealizableConfigurations k X) : HasCATZeroSegments X :=
  hasCATZeroSegments_of_wire_transport k (fun _ _ _ G ↦ G.fractionTransport) hf hr

/-- At equality in Lemma 4.1, the sectors based at the midpoint and ending
at the third vertex are Euclidean throughout. -/
theorem euclideanSectors_of_realizable (k : Type*) [Field k] {X : Type*} [MetricSpace X]
    (hf : HasFractions X) (hr : RealizableConfigurations k X) {o x y z : X}
    (ho : AtFraction x y (1 / 2) o) (a : RadialSegment o x) (b : RadialSegment o y)
    (c : RadialSegment o z) (heq : 2 * dist z o ^ 2 + (1 / 2 : ℝ) * dist x y ^ 2 =
      dist z x ^ 2 + dist z y ^ 2) : IsEuclideanSector hf a c ∧ IsEuclideanSector hf b c :=
  euclideanSectors_of_wire_transport k (fun _ _ _ G ↦ G.fractionTransport) hf hr ho a b c heq

end WireGeometry

namespace WireTensor.SpectralPoint

open WireGeometry SpectralGeometry

variable {k : Type*} [Field k] {J : Type} [Fintype J] [Nontrivial J] (F : SpectralPoint k J)

/-- A complete CAT(0) space realizes all the distances of the given wire
pseudometric. Its own finite distance arrays remain spectrally realizable. -/
theorem exists_catZero_completion :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (e : J → X),
      (∀ a b, dist (e a) (e b) = F.wireDistance a b) ∧
      RealizableConfigurations k X ∧ HasCATZeroSegments X := by
  obtain ⟨X, _, _, e, he, hr, hf, _, _⟩ :=
    exists_geodesic_completion_of_wire_transport F (fun _ _ _ G ↦ G.fractionTransport)
  exact ⟨X, inferInstance, inferInstance, e, he, hr, hasCATZeroSegments_of_realizable k hf hr⟩

/-- Distance-preserving CAT(0) realization used in the cube obstruction. -/
theorem catZero_embedding :
    ∃ (X : Type) (_ : MetricSpace X) (_ : HasCATZeroSegments X) (e : J → X),
      ∀ a b, dist (e a) (e b) = F.wireDistance a b := by
  obtain ⟨X, _, _, e, he, _, hc⟩ := F.exists_catZero_completion
  exact ⟨X, inferInstance, hc, e, he⟩

/-- Lemma 6.2 for the actual six-party wire distances of a spectral point. -/
theorem sixParty_wire_energy (a b c d m n : J) :
    (1 / 3 : ℝ) * F.wireDistance a b ^ 2 + F.wireDistance c d ^ 2 ≤
      (31 / 16 : ℝ) * ((8 / 31 : ℝ) * (F.wireDistance a c ^ 2 + F.wireDistance b c ^ 2) +
        (4 / 31 : ℝ) * (F.wireDistance a m ^ 2 + F.wireDistance b n ^ 2) +
        (40 / 93 : ℝ) * (F.wireDistance c m ^ 2 + F.wireDistance c n ^ 2) +
        (16 / 31 : ℝ) * (F.wireDistance d m ^ 2 + F.wireDistance d n ^ 2)) := by
  obtain ⟨X, _, hc, e, he⟩ := F.catZero_embedding
  simpa only [he] using sixParty_energy hc (e a) (e b) (e c) (e d) (e m) (e n)

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P001
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchChart
section


/-!
# Parameter charts in the curve construction

On the intersection of the standard chart `(1 : X)` with the chart whose
denominator is `Xₖ`, the coordinate change interchanges the homogeneous
positions `0` and `k`. The same rule gives its inverse, and its differential
is invertible in every characteristic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

variable {K ι : Type*} [Field K] [DecidableEq ι]

/-- Chart coordinates obtained by moving the nonzero coordinate `x k` to the front. -/
def chart (k : ι) (x : ι → K) : ι → K :=
  fun i => (if i = k then 1 else x i) / x k

/-- The projective chart change is its own inverse on the overlap. -/
theorem chart_involutive (k : ι) (x : ι → K) (hx : x k ≠ 0) :
    chart k (chart k x) = x := by
  funext i
  by_cases hik : i = k
  · subst i
    simp [chart]
  · simp [chart, hik, hx]

/-- The differential of the chart change, acting on a vector of coordinate derivatives. -/
def chartTangent (k : ι) (x w : ι → K) : ι → K :=
  fun i => ((if i = k then 0 else w i) - chart k x i * w k) / x k

/-- Differentiation in any extension field gives the stated chart differential. -/
theorem derivation_chart {R : Type*} [CommRing R] [Algebra R K] (D : Derivation R K K)
    (k : ι) (x : ι → K) :
    (fun i => D (chart k x i)) = chartTangent k x (fun i => D (x i)) := by
  funext i
  by_cases hx : x k = 0
  · simp [chart, chartTangent, hx]
  by_cases hik : i = k
  · subst i
    simp [chart, chartTangent, D.leibniz_inv]
    ring
  · simp only [chart, chartTangent, hik, ite_false, D.leibniz_div, smul_eq_mul]
    field_simp

/-- The two chart differentials are inverse on the overlap, including in characteristic two. -/
theorem chartTangent_inverse (k : ι) (x w : ι → K) (hx : x k ≠ 0) :
    chartTangent k (chart k x) (chartTangent k x w) = w := by
  funext i
  by_cases hik : i = k
  · subst i
    simp [chartTangent, chart]
    field_simp
  · simp [chartTangent, chart, hik]
    field_simp
    ring

/-- The coordinate change in the proof of Proposition 9.2 has a bijective differential. -/
theorem chartTangent_bijective (k : ι) (x : ι → K) (hx : x k ≠ 0) :
    Function.Bijective (chartTangent k x) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨chartTangent k (chart k x), fun w => chartTangent_inverse k x w hx, ?_⟩
  intro w
  have hchart : chart k x k ≠ 0 := by simp [chart, hx]
  simpa only [chart_involutive k x hx] using chartTangent_inverse k (chart k x) w hchart

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchCurveDimension
section


/-!
# A horizontal component through an isolated special-fiber point

At the isolated point of (9.1), the local height exceeds the number of
deformation equations. A minimal prime of the equations below that point
is horizontal, and the point has height exactly one on this component.
This is the local Krull dimension argument in the proof of Proposition 9.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

/-- The component through an isolated special-fiber point has a nonvanishing
parameter and local dimension one, provided the ambient local dimension is
larger than the number of equations. -/
theorem exists_horizontal_component {R : Type*} [CommRing R] [IsNoetherianRing R]
    (eqns : Finset R) (t : R) (m : Ideal R)
    (isolated : m ∈ (Ideal.span (eqns : Set R) ⊔ Ideal.span {t}).minimalPrimes)
    (dimension : (eqns.card : ℕ∞) < m.height) :
    ∃ P ∈ (Ideal.span (eqns : Set R)).minimalPrimes, P < m ∧ t ∉ P ∧
      (m.map (Ideal.Quotient.mk P)).height = 1 := by
  let I := Ideal.span (eqns : Set R)
  have : m.IsPrime := isolated.isPrime
  obtain ⟨P, hP, hPm⟩ := Ideal.exists_minimalPrimes_le (I := I)
    (le_sup_left.trans isolated.le)
  have : P.IsPrime := hP.isPrime
  have hlt : P < m := lt_of_le_of_ne hPm (fun e => by
    have bound := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hP
    exact dimension.not_ge (e ▸ bound))
  have htP : t ∉ P := fun ht => hlt.not_ge (isolated.2
    ⟨hP.isPrime, sup_le hP.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht))⟩ hPm)
  have hiso : m ∈ (P ⊔ Ideal.span {t}).minimalPrimes := by
    refine ⟨⟨isolated.isPrime, sup_le hPm (le_sup_right.trans isolated.le)⟩, ?_⟩
    intro Q hQ hQm
    exact isolated.2 ⟨hQ.1, (sup_le_sup_right hP.le _).trans hQ.2⟩ hQm
  have hne : m.map (Ideal.Quotient.mk P) ≠ ⊥ := by
    rw [ne_eq, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact hlt.not_ge
  refine ⟨P, hP, hlt, htP, le_antisymm (Ideal.map_height_le_one_of_mem_minimalPrimes hiso) ?_⟩
  exact Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp hne)

/-- A nonzero parameter vanishing at a point of an integral component gives a
dominant map from the component to the affine line over the ground field. -/
theorem parameter_dominant {K A : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    (t : A) (ht : t ≠ 0) (point : Ideal A) (proper : point ≠ ⊤) (at_zero : t ∈ point) :
    Function.Injective (Polynomial.aeval (R := K) t) :=
  transcendental_iff_injective.mp fun h =>
    proper (point.eq_top_of_isUnit_mem at_zero (h.isIntegral.isUnit ht))

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchCurveSeparable
section


/-!
# Separability at a generically nonsingular square system

Over the field of the deformation parameter, the Jacobian of the square
system annihilates the derivatives of the parameter coordinates. Its
nonvanishing forces every relative derivation on the generated function
field to be zero. Thus the extension is finite and separable, in positive
characteristic as well as in characteristic zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial
open scoped BigOperators Matrix

private theorem scalar_chain_rule {F L ι : Type*} [Field F] [Field L] [Algebra F L]
    [Fintype ι] (D : Derivation F L L) (x : ι → L) (p : MvPolynomial ι F) :
    D (aeval x p) = ∑ i, aeval x (pderiv i p) * D (x i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, D.leibniz, pderiv_mul, pderiv_X, map_add, smul_eq_mul,
      add_mul, Finset.sum_add_distrib, hp]
    simp [Pi.single_apply, apply_ite, mul_assoc, mul_left_comm, Finset.mul_sum, add_comm]

/-- At a root of a generically nonsingular square system, the field generated
by the root coordinates is finite separable over the coefficient field.
In (9.1) the coefficient field is the rational function field in `t`. -/
theorem finite_separable_of_nonsingular_system {F L ι : Type*}
    [Field F] [Field L] [Algebra F L] [Fintype ι] [DecidableEq ι]
    (g : ι → MvPolynomial ι F) (x : ι → L)
    (hgen : IntermediateField.adjoin F (Set.range x) = ⊤)
    (hzero : ∀ i, aeval x (g i) = 0)
    (hjac : (Matrix.of fun i j => aeval x (pderiv j (g i))).det ≠ 0) :
    FiniteDimensional F L ∧ Algebra.IsSeparable F L := by
  classical
  have annihilates (D : Derivation F L L) (a : L) : D a = 0 := by
    let J := Matrix.of fun i j => aeval x (pderiv j (g i))
    have hdx : D ∘ x = 0 := by
      apply Matrix.eq_zero_of_mulVec_eq_zero (M := J) hjac
      funext i
      change (∑ j, aeval x (pderiv j (g i)) * D (x j)) = 0
      rw [← scalar_chain_rule, hzero, map_zero]
    have ha : a ∈ IntermediateField.adjoin F (Set.range x) := hgen ▸ trivial
    refine IntermediateField.adjoin_induction F (motive := fun b _ => D b = 0)
      (fun b hb => ?_) (D.map_algebraMap) (fun b c _ _ hb hc => ?_)
      (fun b _ hb => ?_) (fun b c _ _ hb hc => ?_) ha
    · obtain ⟨i, rfl⟩ := hb
      exact congrFun hdx i
    · rw [map_add, hb, hc, add_zero]
    · rw [D.leibniz_inv, hb, smul_zero]
    · rw [D.leibniz, hb, hc, smul_zero, smul_zero, add_zero]
  have : Algebra.FormallyUnramified F L := by
    constructor
    suffices (⊤ : Submodule L (KaehlerDifferential F L)) ≤ ⊥ from
      (subsingleton_iff_forall_eq 0).mpr fun a => this trivial
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    apply (Module.forall_dual_apply_eq_zero_iff L _).mp
    intro φ
    exact annihilates (φ.compDer (KaehlerDifferential.D F L)) a
  have : Algebra.EssFiniteType F L := IntermediateField.fg_top_iff.mp
    ⟨Finset.univ.image x, by simpa using hgen⟩
  exact ⟨Algebra.FormallyUnramified.finite_of_free F L, Algebra.FormallyUnramified.isSeparable F L⟩

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchCurveDegreeBound
section


/-!
# Extension degree from coordinate eliminants

The function field of a branch is generated over the parameter field by its
coordinates. Each coordinate has degree at most the degree of its nonzero
eliminant in the coordinate variable. Taking composita gives a product bound
without any assumption of separability or independence among the coordinates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Polynomial

variable {σ F L : Type*} [Field F] [Field L] [Algebra F L] [Fintype σ]

/-- A family of nonzero univariate annihilators of field generators proves
finiteness and bounds the extension degree by the product of their degrees. -/
theorem finrank_le_prod_of_annihilators (x : σ → L) (g : σ → Polynomial F)
    (hgen : IntermediateField.adjoin F (Set.range x) = ⊤) (hne : ∀ i, g i ≠ 0)
    (hroot : ∀ i, aeval (x i) (g i) = 0) :
    FiniteDimensional F L ∧ Module.finrank F L ≤ ∏ i, (g i).natDegree := by
  classical
  have integral (i : σ) : IsIntegral F (x i) :=
    (show IsAlgebraic F (x i) from ⟨g i, hne i, hroot i⟩).isIntegral
  have fin := IntermediateField.finiteDimensional_adjoin (S := Set.range x) (by
    rintro _ ⟨i, rfl⟩
    exact integral i)
  rw [hgen] at fin
  refine ⟨IntermediateField.topEquiv.toLinearEquiv.finiteDimensional, ?_⟩
  have bound (s : Finset σ) :
      Module.finrank F (IntermediateField.adjoin F (x '' (s : Set σ))) ≤ ∏ i ∈ s, (g i).natDegree := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty,
        IntermediateField.finrank_bot, Finset.prod_empty]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.coe_insert, Set.image_insert_eq, ← Set.singleton_union,
        IntermediateField.adjoin_union]
      refine IntermediateField.finrank_sup_le _ _ |>.trans (Nat.mul_le_mul ?_ ih)
      rw [IntermediateField.adjoin.finrank (integral i)]
      exact natDegree_le_of_dvd (minpoly.dvd F (x i) (hroot i)) (hne i)
  have total := bound Finset.univ
  rwa [Finset.coe_univ, Set.image_univ, hgen, IntermediateField.finrank_top'] at total

/-- For bivariate eliminants over `E[t]`, only their degrees in the outer
coordinate variable enter the extension bound over the rational function field. -/
theorem finrank_le_of_bivariate_eliminants {E : Type*} [Field E]
    [Algebra (FractionRing (Polynomial E)) L] (x : σ → L) (R : σ → Polynomial (Polynomial E))
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (hne : ∀ i, R i ≠ 0) (hroot : ∀ i,
      aeval (x i) ((R i).map (algebraMap (Polynomial E) (FractionRing (Polynomial E)))) = 0)
    (D : ℕ) (hD : ∀ i, (R i).natDegree ≤ D) :
    FiniteDimensional (FractionRing (Polynomial E)) L ∧
      Module.finrank (FractionRing (Polynomial E)) L ≤ D ^ Fintype.card σ := by
  let f := algebraMap (Polynomial E) (FractionRing (Polynomial E))
  have hinj : Function.Injective f := IsFractionRing.injective _ _
  obtain ⟨fin, bound⟩ := finrank_le_prod_of_annihilators x (fun i => (R i).map f) hgen
    (fun i => (Polynomial.map_ne_zero_iff hinj).mpr (hne i)) hroot
  refine ⟨fin, bound.trans ?_⟩
  calc
    ∏ i, ((R i).map f).natDegree ≤ ∏ _ : σ, D := Finset.prod_le_prod fun i _ =>
      (Polynomial.natDegree_map_le).trans (hD i)
    _ = _ := by simp

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchCurveParameterCoefficients
section


/-!
# Separating the deformation parameter from the curve equations

The equations in the manuscript are polynomials in `(X,t)`; the eliminant
uses polynomials in `X` over `E[t]`. The change of representation preserves
evaluation and partial derivatives in the parameter coordinates. Both the
coefficient degrees in `t` and the total `X`-degree remain bounded by the
original total degree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {E σ : Type*} [Field E]

private theorem param_monomial (m : Option σ →₀ ℕ) (a : E) :
    optionEquivRight E σ (monomial m a) =
      monomial m.some (Polynomial.monomial (m none) a) := by
  rw [optionEquivRight_apply, aeval_monomial, Finsupp.prod_option_index]
  · rw [monomial_eq, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Option.elim_none, Option.elim_some, MvPolynomial.algebraMap_apply, Polynomial.algebraMap_eq,
      map_mul, map_pow, mul_assoc]
  · simp
  · intros; rw [pow_add]

private theorem transposed_coeff (f : MvPolynomial (Option σ) E) (m : σ →₀ ℕ) (n : ℕ) :
    ((optionEquivRight E σ f).coeff m).coeff n = ((optionEquivLeft E σ f).coeff n).coeff m := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial j a =>
    rw [param_monomial, optionEquivLeft_monomial]
    by_cases h : j.some = m <;> by_cases h' : j none = n <;>
      simp [coeff_monomial, Polynomial.coeff_monomial, h, h']
  | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]

/-- A coefficient polynomial in the deformation parameter has degree bounded
by the total degree of the original equation. -/
theorem parameter_coeff_natDegree_le (f : MvPolynomial (Option σ) E) (m : σ →₀ ℕ) :
    ((optionEquivRight E σ f).coeff m).natDegree ≤ f.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have h : (optionEquivLeft E σ f).natDegree < n := by
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree _ _).trans_lt hn
  rw [transposed_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt h]
  rfl

/-- Viewing the deformation parameter as a scalar cannot increase total
degree in the remaining variables. -/
theorem parameter_totalDegree_le (f : MvPolynomial (Option σ) E) :
    (optionEquivRight E σ f).totalDegree ≤ f.totalDegree := by
  classical
  rw [totalDegree, Finset.sup_le_iff]
  intro m hm
  have h := (mem_support_iff.mp hm : (optionEquivRight E σ f).coeff m ≠ 0)
  let p := (optionEquivRight E σ f).coeff m
  have hn : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h
  rw [transposed_coeff] at hn
  exact (le_totalDegree (mem_support_iff.mpr hn)).trans (totalDegree_coeff_optionEquivLeft_le E σ f _)

/-- Partial differentiation in a coordinate commutes with moving the
deformation parameter to the coefficient ring. -/
theorem parameter_pderiv (f : MvPolynomial (Option σ) E) (j : σ) :
    pderiv j (optionEquivRight E σ f) = optionEquivRight E σ (pderiv (some j) f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp only [optionEquivRight_C, pderiv_C, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hp]
    congr 2
    cases i with
    | none => simp [pderiv_X]
    | some i =>
      by_cases e : i = j <;> simp [pderiv_X, e]

/-- The two representations agree under every field specialization, including
at values where the chosen chart denominator vanishes. -/
theorem eval_parameter_coefficients {L : Type*} [Field L] (φ : Polynomial E →+* L)
    (x : σ → L) (f : MvPolynomial (Option σ) E) :
    eval₂ φ x (optionEquivRight E σ f) =
      eval₂ (φ.comp Polynomial.C) (fun i => i.elim (φ Polynomial.X) x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [optionEquivRight_C, eval₂_C, RingHom.comp_apply]
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | mul_X p i hp =>
    cases i <;> simp only [map_mul, eval₂_mul, optionEquivRight_X_none,
      optionEquivRight_X_some, eval₂_C, eval₂_X, hp, Option.elim_some, Option.elim_none]

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchDegreeGraph
section


/-! # The graph algebra for separating a point from a parametrized image

For outputs `Y` and a point `c`, use the output coordinates together with the
parameter-scaled differences `t * (Yᵢ - cᵢ)`. A separating polynomial of any degree
puts `t` in the algebra generated by these functions. This is the qualitative
input to the effective normalization step of §9.1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial Algebra

variable {I K : Type*} [Field K] {h : ℕ}

/-- Coordinates on the formal graph in one extra scalar parameter. -/
noncomputable def differenceCoordinates (c : I → K) : I ⊕ I → MvPolynomial (Option I) K :=
  Sum.elim (fun i => X (some i)) (fun i => X none * (X (some i) - C (c i)))

/-- Evaluate the formal output variables at the parametrization, preserving the extra
variable as coordinate zero. -/
noncomputable def liftParametrization (Y : I → MvPolynomial (Fin h) K) :
    MvPolynomial (Option I) K →ₐ[K] MvPolynomial (Fin (h+1)) K :=
  aeval (fun o => o.elim (X 0) (fun i => rename Fin.succ (Y i)))

/-- Realized graph coordinates in the `h + 1` parameters. -/
noncomputable def realizedDifferences (Y : I → MvPolynomial (Fin h) K) (c : I → K) :
    I ⊕ I → MvPolynomial (Fin (h+1)) K := liftParametrization Y ∘ differenceCoordinates c

private theorem lifted_substitute (Y : I → MvPolynomial (Fin h) K) (q : MvPolynomial I K) :
    aeval (fun i => rename Fin.succ (Y i)) q = rename Fin.succ (aeval Y q) := by
  rw [← comp_aeval]; rfl

/-- An equation nonzero at the target expresses the new parameter in the graph algebra. -/
theorem parameter_mem_graph (Y : I → MvPolynomial (Fin h) K) (c : I → K)
    (q : MvPolynomial I K) (hq : aeval Y q = 0) (hc : eval c q ≠ 0) :
    X (0 : Fin (h+1)) ∈ adjoin K (Set.range (realizedDifferences Y c)) := by
  let S := adjoin K (Set.range (realizedDifferences Y c))
  let y (i) := rename Fin.succ (Y i)
  have hy (i) : y i ∈ S := by
    have h := subset_adjoin (R := K) (Set.mem_range_self (f := realizedDifferences Y c) (.inl i))
    simpa [realizedDifferences, liftParametrization, differenceCoordinates, y, S] using h
  have hd (i) : X 0 * (y i - C (c i)) ∈ S := by
    have h := subset_adjoin (R := K) (Set.mem_range_self (f := realizedDifferences Y c) (.inr i))
    simpa [realizedDifferences, liftParametrization, differenceCoordinates, y, S] using h
  have ht (p : MvPolynomial I K) : X 0 * (aeval y p - C (eval c p)) ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C x => simp
    | add p q hp hq =>
      simp only [map_add, add_sub_add_comm, mul_add]
      exact S.add_mem hp hq
    | mul_X p i hp =>
      simp only [map_mul, aeval_X, eval_X]
      convert! S.add_mem (S.mul_mem hp (hy i)) (S.mul_mem (S.algebraMap_mem (eval c p)) (hd i))
        using 1
      change _ = _ + C (eval c p) * _
      ring
  have h0 : aeval y q = 0 := by rw [lifted_substitute, hq, map_zero]
  have he := S.mul_mem (S.algebraMap_mem (-(eval c q)⁻¹)) (ht q)
  rw [h0, zero_sub, mul_neg] at he
  change C (-(eval c q)⁻¹) * -(X 0 * C (eval c q)) ∈ S at he
  simpa [mul_left_comm, ← map_mul, hc] using he

/-- The formal graph functions have degree at most two in the parameter and outputs. -/
theorem differenceCoordinates_degree (c : I → K) (i : I ⊕ I) :
    (differenceCoordinates c i).totalDegree ≤ 2 := by
  cases i with
  | inl i => simp [differenceCoordinates]
  | inr i =>
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X]
    have hd := totalDegree_sub_C_le (X (some i) : MvPolynomial (Option I) K) (c i)
    rw [totalDegree_X] at hd
    omega

/-- The realized coordinates have degree at most `d + 1` in the parameters. -/
theorem realizedDifferences_degree {d : ℕ} (Y : I → MvPolynomial (Fin h) K)
    (hY : ∀ i, (Y i).totalDegree ≤ d) (c : I → K) (i : I ⊕ I) :
    (realizedDifferences Y c i).totalDegree ≤ d+1 := by
  cases i with
  | inl i =>
    simpa only [realizedDifferences, Function.comp_apply, differenceCoordinates, Sum.elim_inl,
      liftParametrization, aeval_X, Option.elim_some] using
      ((totalDegree_rename_le Fin.succ (Y i)).trans ((hY i).trans (Nat.le_succ d)))
  | inr i =>
    simp only [realizedDifferences, Function.comp_apply, differenceCoordinates, Sum.elim_inr,
      liftParametrization, map_mul, map_sub, aeval_X, aeval_C, algebraMap_eq, Option.elim_some,
      Option.elim_none]
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X, Nat.add_comm]
    apply Nat.add_le_add_right
    apply (totalDegree_sub ..).trans
    simpa using (totalDegree_rename_le Fin.succ (Y i)).trans (hY i)

/-- Substituting polynomials of degree at most `b` multiplies total degree by at most `b`. -/
theorem substitute_degree {V W : Type*} {b : ℕ} (f : V → MvPolynomial W K)
    (hf : ∀ i, (f i).totalDegree ≤ b) (q : MvPolynomial V K) :
    (aeval f q).totalDegree ≤ b*q.totalDegree := by
  classical
  conv_lhs => rw [q.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  calc
    _ ≤ ∑ i ∈ a.support, (f i ^ a i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ a.support, a i * b := Finset.sum_le_sum fun i _ =>
      (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (hf i))
    _ ≤ b*q.totalDegree := by
      rw [← Finset.sum_mul, Nat.mul_comm b]
      exact Nat.mul_le_mul_right _ (le_totalDegree ha)

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.MonicGraphRelation
section


/-!
# A bounded monic relation for the certificate graph

In the effective Nullstellensatz argument used for Section 8.2, a generic
linear normalization makes the distinguished coordinate integral over an
embedded polynomial ring. A bounded nonzero relation in all the normalized
coordinates is available by counting monomials. The minimal polynomial
divides that relation over the polynomial ring, so replacing it by a monic
relation does not increase its multivariate total degree.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

private theorem eval_split {E S : Type*} [Field E] [CommRing S] [Algebra E S] {m : ℕ}
    (Q : Fin m → S) (T : S) (W : MvPolynomial (Fin (m + 1)) E) :
    Polynomial.eval₂ (aeval Q).toRingHom T (finSuccEquiv E m W) = aeval (Fin.cons T Q) W := by
  have he : (Polynomial.eval₂RingHom (aeval Q).toRingHom T).comp (finSuccEquiv E m).toRingHom =
      (aeval (Fin.cons T Q)).toRingHom := by
    apply ringHom_ext
    · intro c
      simp [finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [finSuccEquiv_X_zero]
      · simp [finSuccEquiv_X_succ]
  exact DFunLike.congr_fun he W

/-- If `Q` are algebraically independent and `T` is integral over their image
algebra, every nonzero relation in `(T,Q)` has a monic divisor which is itself a
relation. The divisor has no larger total degree, including in positive characteristic. -/
theorem monic_relation_of_relation {E S : Type*} [Field E] [CommRing S] [IsDomain S]
    [Algebra E S] {m : ℕ} (Q : Fin m → S) (T : S)
    (hinj : Function.Injective (aeval Q : MvPolynomial (Fin m) E →ₐ[E] S))
    (hint : IsIntegral (aeval Q : MvPolynomial (Fin m) E →ₐ[E] S).range T)
    (W : MvPolynomial (Fin (m + 1)) E) (hW : W ≠ 0) (hzero : aeval (Fin.cons T Q) W = 0) :
    ∃ U : MvPolynomial (Fin (m + 1)) E, (finSuccEquiv E m U).Monic ∧
      aeval (Fin.cons T Q) U = 0 ∧ U ∣ W ∧ U.totalDegree ≤ W.totalDegree := by
  let B := MvPolynomial (Fin m) E
  let φ : B →ₐ[E] S := aeval Q
  let : Algebra B S := φ.toRingHom.toAlgebra
  let : Module.IsTorsionFree B S := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  let e := AlgEquiv.ofInjective φ hinj
  have hInt : IsIntegral B T := (e.toRingEquiv.isIntegral_iff (by rfl) T).mpr hint
  let P := minpoly B T
  let split := finSuccEquiv E m
  have hroot : Polynomial.aeval T (split W) = 0 := (eval_split Q T W).trans hzero
  have hdiv : P ∣ split W := minpoly.isIntegrallyClosed_dvd hInt hroot
  have hmon : P.Monic := minpoly.monic hInt
  have hdvd : split.symm P ∣ W := by simpa using (map_dvd split.symm hdiv)
  refine ⟨split.symm P, ?_, ?_, hdvd, totalDegree_le_of_dvd_of_isDomain hdvd hW⟩
  · change (split (split.symm P)).Monic
    simpa using hmon
  · rw [← eval_split]
    change Polynomial.aeval T (split (split.symm P)) = 0
    rw [split.apply_symm_apply]
    exact minpoly.aeval B T

end RadicalCertificate

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.HittingSetHybrid
section


/-! # The first vanishing generator substitution

Section 14 specializes the seed positions outside a design row and the later
target variables. It produces a nonzero polynomial in one distinguished
variable with the generator coordinate as a formal root, and retains the
individual degree bound in that variable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace HittingSet

open MvPolynomial

variable {K α β : Type*} [Field K] {s : ℕ}

/-- The point after the first `k` target coordinates have been replaced by generator outputs. -/
def hybridPoint (g : Fin s → MvPolynomial β K) (k : ℕ)
    (t : β → K) (x : Fin s → K) (j : Fin s) : K :=
  if j.val < k then eval t (g j) else x j

/-- The generator substitution followed by evaluation is the composite point evaluation. -/
theorem eval_substitute (g : α → MvPolynomial β K) (t : β → K) (p : MvPolynomial α K) :
    eval t (aeval g p) = eval (fun j => eval t (g j)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [-MvPolynomial.aeval_eq_bind₁, hp, hq]
  | mul_X p i hp => simp [-MvPolynomial.aeval_eq_bind₁, hp]

/-- If full substitution kills the target, a first step kills it at every point. -/
theorem first_vanishing [Infinite K] {p : MvPolynomial (Fin s) K} (hp : p ≠ 0)
    {g : Fin s → MvPolynomial β K} (hg : aeval g p = 0) :
    ∃ i : Fin s, (∃ t x, eval (hybridPoint g i.val t x) p ≠ 0) ∧
      ∀ t x, eval (hybridPoint g (i.val + 1) t x) p = 0 := by
  classical
  let dead (k : ℕ) := ∀ t x, eval (hybridPoint g k t x) p = 0
  have hs : dead s := by
    intro t x
    have h : hybridPoint g s t x = fun j => eval t (g j) := by funext j; simp [hybridPoint]
    rw [h, ← eval_substitute, hg, map_zero]
  have h0 : ¬ dead 0 := by
    intro h
    apply hp
    apply MvPolynomial.funext
    intro x
    have hx : hybridPoint g 0 0 x = x := by funext j; simp [hybridPoint]
    rw [map_zero, ← hx]
    exact h 0 x
  have hex : ∃ k, dead k := ⟨s, hs⟩
  have hl := Nat.find_min' hex hs
  have hn := Nat.find_spec hex
  generalize he : Nat.find hex = k at hl hn
  cases k with
  | zero => exact (h0 hn).elim
  | succ i =>
    have hi : ¬ dead i := Nat.find_min hex (by omega)
    unfold dead at hi
    push Not at hi
    exact ⟨⟨i, by omega⟩, by simpa [dead] using hi, hn⟩

/-- Retain the variables of a row as indeterminates and fix every other seed coordinate. -/
noncomputable def seedOnRow (row : α ↪ β) (t : β → K) : β → MvPolynomial α K :=
  Function.extend row X (fun j => C (t j))

/-- Each retained position keeps its original variable. -/
theorem seedOnRow_row (row : α ↪ β) (t : β → K) (a : α) :
    seedOnRow row t (row a) = X a := row.injective.extend_apply ..

/-- Specializing the surviving row to its original values recovers the full seed point. -/
theorem eval_seedOnRow (row : α ↪ β) (t : β → K) (j : β) :
    eval (t ∘ row) (seedOnRow row t j) = t j := by
  classical
  by_cases h : ∃ a, row a = j
  · obtain ⟨a, rfl⟩ := h
    simp [seedOnRow_row]
  · rw [seedOnRow, Function.extend_apply' _ _ _ h, eval_C]

/-- One distinguished target variable stays free while earlier generator outputs are
inserted and later variables are set to constants. -/
noncomputable def hybridCoordinate (i j : Fin s) (v : Fin s → MvPolynomial α K)
    (x : Fin s → K) : Polynomial (MvPolynomial α K) :=
  if j < i then Polynomial.C (v j) else if j = i then Polynomial.X
  else Polynomial.C (C (x j))

/-- The univariate formal polynomial `B(X,Z)` before the first vanishing step. -/
noncomputable def hybridPolynomial (p : MvPolynomial (Fin s) K) (i : Fin s)
    (v : Fin s → MvPolynomial α K) (x : Fin s → K) : Polynomial (MvPolynomial α K) :=
  eval₂ (Polynomial.C.comp C) (fun j => hybridCoordinate i j v x) p

private theorem eval_hybridPolynomial (p : MvPolynomial (Fin s) K) (i : Fin s)
    (v : Fin s → MvPolynomial α K) (x : Fin s → K) (a : α → K) (z : K) :
    Polynomial.eval₂ (eval a) z (hybridPolynomial p i v x) =
      eval (fun j => if j < i then eval a (v j) else if j = i then z else x j) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [hybridPolynomial]
  | add p q hp hq => simpa [hybridPolynomial] using congrArg₂ (· + ·) hp hq
  | mul_X p j hp =>
    simp only [hybridPolynomial, eval₂_mul, eval₂_X, Polynomial.eval₂_mul, map_mul, eval_X] at *
    rw [hp]
    by_cases hji : j < i <;> by_cases hje : j = i <;> simp [hybridCoordinate, hji, hje]

/-- Specialization preserves the individual degree bound in the distinguished variable. -/
theorem hybridPolynomial_natDegree_le (p : MvPolynomial (Fin s) K) (i : Fin s)
    (v : Fin s → MvPolynomial α K) (x : Fin s → K) :
    (hybridPolynomial p i v x).natDegree ≤ p.degreeOf i := by
  classical
  unfold hybridPolynomial
  conv_lhs => rw [p.as_sum]
  simp only [eval₂_sum, eval₂_monomial]
  simp_rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  apply (Polynomial.natDegree_C_mul_le ..).trans
  apply (Polynomial.natDegree_prod_le ..).trans
  calc
    _ ≤ ∑ j, m j * (hybridCoordinate i j v x).natDegree :=
      Finset.sum_le_sum fun _ _ => Polynomial.natDegree_pow_le
    _ = m i := by
      rw [Finset.sum_eq_single i]
      · simp [hybridCoordinate]
      · intro j _ hji
        by_cases hj : j < i <;> simp [hybridCoordinate, hj, hji]
      · simp
    _ ≤ p.degreeOf i := monomial_le_degreeOf i hm

/-- For a row-indexed generator, the specialized polynomial has the original hard
polynomial as a root. The polynomial is nonzero and its degree in the distinguished
variable is at most the corresponding individual degree of the target. -/
theorem hybrid_root [Infinite K] (row : Fin s → α ↪ β) (f : MvPolynomial α K)
    {p : MvPolynomial (Fin s) K} (hp : p ≠ 0)
    (hzero : aeval (fun j => rename (row j) f) p = 0) :
    ∃ (i : Fin s) (t : β → K) (x : Fin s → K),
      let g := fun j => aeval (seedOnRow (row i) t) (rename (row j) f)
      let B := hybridPolynomial p i g x
      B ≠ 0 ∧ Polynomial.eval f B = 0 ∧ B.natDegree ≤ p.degreeOf i := by
  classical
  let G := fun j => rename (row j) f
  obtain ⟨i, ⟨t, x, hbefore⟩, hafter⟩ := first_vanishing hp hzero
  refine ⟨i, t, x, ?_⟩
  let e := seedOnRow (row i) t
  let v := fun j => aeval e (G j)
  let B := hybridPolynomial p i v x
  have vself : v i = f := by
    change aeval e (rename (row i) f) = _
    rw [aeval_rename]
    have he : e ∘ row i = X := funext (seedOnRow_row (row i) t)
    rw [he, aeval_X_left_apply]
  have hv (a : α → K) (j : Fin s) : eval a (v j) = eval (fun l => eval a (e l)) (G j) :=
    eval_substitute ..
  refine ⟨?_, ?_, hybridPolynomial_natDegree_le ..⟩
  · intro hz
    change B = 0 at hz
    have h := eval_hybridPolynomial p i v x (t ∘ row i) (x i)
    change Polynomial.eval₂ _ _ B = _ at h
    rw [hz, Polynomial.eval₂_zero] at h
    apply hbefore
    convert h.symm using 3
    funext j
    rw [hv]
    simp only [e, eval_seedOnRow, hybridPoint, G]
    split_ifs with h1 h2 h3 <;> first | rfl | subst_vars; rfl | exfalso; omega
  · apply MvPolynomial.funext
    intro a
    have h := eval_hybridPolynomial p i v x a (eval a f)
    change Polynomial.eval₂ _ _ B = _ at h
    change (eval a) (Polynomial.eval f B) = (eval a) 0
    rw [map_zero, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id, h]
    have hz := hafter (fun l => eval a (e l)) x
    convert hz using 3
    funext j
    change (if j < i then eval a (v j) else if j = i then eval a f else x j) =
      (if j.val < i.val + 1 then eval (fun l => eval a (e l)) (G j) else x j)
    rw [← hv, ← vself]
    split_ifs with h1 h2 h3 <;> first | rfl | subst_vars; rfl | exfalso; omega

end HittingSet

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.SmallPrime
section


/-!
# A small characteristic preserving a nonzero integer minor

Section 8.2 of *VP and VNP differ over every field* needs a prime avoiding a
nonzero integer determinant. If the determinant has absolute value at most
`2 ^ B`, the prime may be taken at most `2 * (B + 2) ^ 2`. The elementary
estimate for the least common multiple of the first `n` integers gives this
polynomial bound directly.
-/

namespace OAI
namespace Computability
namespace VPVNP

/-- A positive integer of at most `B + 1` binary digits has a nondividing
prime bounded quadratically in `B`. -/
theorem exists_small_prime_not_dvd {D B : ℕ} (hD : D ≠ 0) (hB : D ≤ 2 ^ B) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 * (B + 2) ^ 2 ∧ ¬ p ∣ D := by
  let n := 2 * (B + 2) ^ 2
  let k := 2 * (B + 2)
  have hn : n ≠ 0 := by dsimp [n]; positivity
  have hsize : n + 1 ≤ 2 ^ k := Nat.two_mul_sq_add_one_le_two_pow_two_mul _
  by_contra! hall
  have hlcm : Nat.lcmUpto n ∣ D ^ k := by
    apply (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero n) (pow_ne_zero _ hD)).mp
    intro p hp
    rw [Nat.factorization_lcmUpto n hp, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hpn : p ≤ n
    · have he : p.log n ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp <|
        (Nat.pow_le_pow_left hp.two_le _).trans ((Nat.pow_log_le_self p hn).trans (by omega))
      have hpos := hp.factorization_pos_of_dvd hD (hall p hp hpn)
      exact he.trans (Nat.le_mul_of_pos_right _ hpos)
    · simp [Nat.log_of_lt (by omega : n < p)]
  have hbound : 2 ^ n ≤ 2 ^ (k + B * k) := calc
    2 ^ n ≤ (n + 1) * Nat.lcmUpto n := Chebyshev.two_pow_le_mul_lcmUpto n
    _ ≤ 2 ^ k * (2 ^ B) ^ k := Nat.mul_le_mul hsize
      ((Nat.le_of_dvd (Nat.pow_pos (Nat.pos_of_ne_zero hD)) hlcm).trans (Nat.pow_le_pow_left hB _))
    _ = _ := by rw [pow_add, pow_mul (2 : ℕ) B k]
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hbound
  dsimp [n, k] at this
  nlinarith

/-- The integer minor stays nonzero modulo a prime with the same bound. -/
theorem exists_small_prime_not_dvd_int {D : ℤ} {B : ℕ} (hD : D ≠ 0) (hB : D.natAbs ≤ 2 ^ B) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 * (B + 2) ^ 2 ∧ ¬ (p : ℤ) ∣ D := by
  obtain ⟨p, hp, hbound, hn⟩ := exists_small_prime_not_dvd (Int.natAbs_ne_zero.mpr hD) hB
  exact ⟨p, hp, hbound, fun h ↦ hn (by simpa using (Int.natAbs_dvd_natAbs.mpr h))⟩

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.NullstellensatzGraph
section


/-! # The graph used for effective Nullstellensatz certificates

When the equations `F i` have no common zero, the functions `x_j` and
`t * F i` generate the polynomial algebra in `x,t`. A linear Noether
normalization of this generating system keeps each normalized coordinate
linear in `t` and of bounded total degree. This is the graph construction
of Jelonek's proof of the effective Nullstellensatz, specialized to affine
space.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

variable {E I : Type*} [Field E] {n : ℕ}

/-- The original coordinates and the equation values multiplied by an extra variable. -/
noncomputable def graphGenerator (F : I → MvPolynomial (Fin n) E) :
    Fin n ⊕ I → MvPolynomial (Fin (n+1)) E
  | .inl j => X j.succ
  | .inr i => X 0 * rename Fin.succ (F i)

/-- Qualitative Nullstellensatz gives a certificate before any degree bound is imposed. -/
theorem exists_certificate_of_inconsistent [IsAlgClosed E] [Fintype I]
    (F : I → MvPolynomial (Fin n) E) (hno : ¬ ∃ x : Fin n → E, ∀ i, eval x (F i) = 0) :
    ∃ A : I → MvPolynomial (Fin n) E, ∑ i, A i * F i = 1 := by
  let J := Ideal.span (Set.range F)
  have hzero : zeroLocus E J = ∅ := by
    rw [zeroLocus_span]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    apply hno
    exact ⟨x, fun i => by simpa only [aeval_eq_eval] using hx (F i) ⟨i, rfl⟩⟩
  have hrad : (1 : MvPolynomial (Fin n) E) ∈ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := E), hzero]
    intro x hx
    exact False.elim hx
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hrad
  exact Ideal.mem_span_range_iff_exists_fun.mp (by simpa using hm : 1 ∈ J)

/-- The graph functions generate the full polynomial algebra if the system is inconsistent. -/
theorem graphGenerator_adjoin [IsAlgClosed E] [Fintype I] (F : I → MvPolynomial (Fin n) E)
    (hno : ¬ ∃ x : Fin n → E, ∀ i, eval x (F i) = 0) :
    Algebra.adjoin E (Set.range (graphGenerator F)) = ⊤ := by
  let S := Algebra.adjoin E (Set.range (graphGenerator F))
  have gen (i : Fin n ⊕ I) : graphGenerator F i ∈ S :=
    Algebra.subset_adjoin ⟨i, rfl⟩
  have hrename (p : MvPolynomial (Fin n) E) : rename Fin.succ p ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C c => simpa using S.algebraMap_mem c
    | add p q hp hq => simpa using S.add_mem hp hq
    | mul_X p j hp => simpa [graphGenerator] using S.mul_mem hp (gen (.inl j))
  obtain ⟨u, hu⟩ := exists_certificate_of_inconsistent F hno
  have ht : X (0 : Fin (n+1)) ∈ S := by
    have h := congrArg (fun p => X (0 : Fin (n+1)) * rename Fin.succ p) hu
    simp only [map_sum, map_mul, map_one, mul_one, Finset.mul_sum] at h
    rw [← h]
    apply S.sum_mem
    intro i _
    simpa only [graphGenerator, mul_left_comm] using S.mul_mem (hrename (u i)) (gen (.inr i))
  apply top_unique
  rw [← adjoin_range_X (σ := Fin (n+1)) (R := E)]
  apply Algebra.adjoin_le
  rintro _ ⟨j, rfl⟩
  exact Fin.cases ht (fun i => gen (.inl i)) j

/-- Every linear combination of the graph functions has the displayed affine-in-`t` form. -/
theorem graphGenerator_span_decompose [Fintype I] (F : I → MvPolynomial (Fin n) E)
    {q : MvPolynomial (Fin (n+1)) E} (hq : q ∈ Submodule.span E (Set.range (graphGenerator F))) :
    ∃ (l : Fin n → E) (c : I → E), q = (∑ j, C (l j) * X j.succ) +
      X 0 * ∑ i, C (c i) * rename Fin.succ (F i) := by
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hq
  refine ⟨fun j => v (.inl j), fun i => v (.inr i), ?_⟩
  rw [← hv, Fintype.sum_sum_type, Finset.mul_sum]
  simp only [graphGenerator, smul_eq_C_mul, mul_left_comm]

/-- Normalization by linear combinations increases the equation degree by at most one. -/
theorem graphGenerator_span_degree [Fintype I] (F : I → MvPolynomial (Fin n) E) {D : ℕ}
    (hF : ∀ i, (F i).totalDegree ≤ D) {q : MvPolynomial (Fin (n+1)) E}
    (hq : q ∈ Submodule.span E (Set.range (graphGenerator F))) : q.totalDegree ≤ D + 1 := by
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hq
  rw [← hv]
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_smul_le ..).trans
  cases i with
  | inl j => simp [graphGenerator]
  | inr i =>
    apply (totalDegree_mul ..).trans
    have h := (totalDegree_rename_le Fin.succ (F i)).trans (hF i)
    rw [totalDegree_X]
    omega

end RadicalCertificate

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0033x0
section


-- SOURCE OAI.Computability.VPVNP.SliceGeometryPinning
section
/-!
# Finite slices from coordinate projections

For a coordinate image that is cofinite in the algebraic closure, pin that
coordinate to a base-field value in the image. Finite coordinate images only
shrink during later cuts. If each exceptional set has at most `B` elements and
`B < #K`, at most one pin per variable produces a nonempty slice with at most
`B^t` geometric points.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SliceGeometry

open Set

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {t : ℕ}

/-- Geometric points satisfying the original equations and a set of base-field
coordinate pins. -/
def pinnedPoints (V : Set (Fin t → E)) (s : Finset (Fin t)) (a : Fin t → K) : Set (Fin t → E) :=
  {x | x ∈ V ∧ ∀ i ∈ s, x i = algebraMap K E (a i)}

/-- The possible values of coordinate `i` on a geometric set. -/
def coordinateImage (V : Set (Fin t → E)) (i : Fin t) : Set E := (fun x => x i) '' V

/-- A coordinate image has at most `B` points, or its complement has at most
`B` points. The finite-set hypotheses distinguish these alternatives even when
`Set.ncard` would vanish on an infinite set. -/
def boundedOrCobounded (S : Set E) (B : ℕ) : Prop :=
  (S.Finite ∧ S.ncard ≤ B) ∨ (Sᶜ.Finite ∧ Sᶜ.ncard ≤ B)

private theorem exists_base_point [Fintype K] {S : Set E} {B : ℕ}
    (h : Sᶜ.Finite) (hc : Sᶜ.ncard ≤ B) (hB : B < Fintype.card K) :
    ∃ c : K, algebraMap K E c ∈ S := by
  by_contra! hall
  let f (c : K) : ↥(Sᶜ) := ⟨algebraMap K E c, hall c⟩
  let : Finite ↥(Sᶜ) := finite_coe_iff.mpr h
  have hle := Nat.card_le_card_of_injective f (fun _ _ he => (algebraMap K E).injective
    (congrArg Subtype.val he))
  change Nat.card K ≤ Sᶜ.ncard at hle
  exact hB.not_ge ((Nat.card_eq_fintype_card (α := K)) ▸ hle.trans hc)

private theorem insert_pin (V : Set (Fin t → E)) (s : Finset (Fin t)) (a : Fin t → K)
    (i : Fin t) (hi : i ∉ s) (c : K) :
    pinnedPoints V (insert i s) (Function.update a i c) =
      pinnedPoints V s a ∩ {x | x i = algebraMap K E c} := by
  ext x
  constructor
  · rintro ⟨hv, hx⟩
    refine ⟨⟨hv, fun j hj => ?_⟩, ?_⟩
    · have hji : j ≠ i := fun e => hi (e ▸ hj)
      simpa only [Function.update_of_ne hji] using hx j (Finset.mem_insert_of_mem hj)
    · change x i = algebraMap K E c
      simpa only [Function.update_self] using hx i (Finset.mem_insert_self ..)
  · rintro ⟨⟨hv, hx⟩, hc⟩
    refine ⟨hv, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hs
    · change x j = algebraMap K E c at hc
      simpa only [Function.update_self] using hc
    · have hji : j ≠ i := fun e => hi (e ▸ hs)
      rw [Function.update_of_ne hji]
      exact hx j hs

omit [Field E] in
private theorem bounded_set_of_coordinate_images {W : Set (Fin t → E)} {B : ℕ}
    (h : ∀ i, (coordinateImage W i).Finite ∧ (coordinateImage W i).ncard ≤ B) :
    W.Finite ∧ W.ncard ≤ B ^ t := by
  classical
  let target (i : Fin t) := coordinateImage W i
  let (i : Fin t) : Finite (target i) := finite_coe_iff.mpr (h i).1
  let f (x : W) (i : Fin t) : target i := ⟨x.val i, ⟨x.val, x.prop, rfl⟩⟩
  have hf : Function.Injective f := fun u v he => Subtype.ext (funext fun i =>
    congrArg Subtype.val (congrFun he i))
  refine ⟨finite_coe_iff.mp (Finite.of_injective f hf), ?_⟩
  calc
    W.ncard ≤ Nat.card ((i : Fin t) → target i) := Nat.card_le_card_of_injective f hf
    _ = ∏ i, (coordinateImage W i).ncard := Nat.card_pi
    _ ≤ ∏ _ : Fin t, B := Finset.prod_le_prod (fun i _ => (h i).2)
    _ = B ^ t := by simp

/-- At most `t` distinct coordinate equations suffice when every projection of
a partially pinned system has a bounded exceptional set. -/
theorem exists_finite_pinned_slice [Fintype K] (V : Set (Fin t → E)) (hv : V.Nonempty)
    (B : ℕ) (hpos : 0 < B) (hB : B < Fintype.card K)
    (hproj : ∀ (s : Finset (Fin t)) (a : Fin t → K) (i : Fin t),
      boundedOrCobounded (coordinateImage (pinnedPoints V s a) i) B) :
    ∃ (s : Finset (Fin t)) (a : Fin t → K),
      let W := pinnedPoints V s a
      W.Nonempty ∧ W.Finite ∧ W.ncard ≤ B ^ t := by
  classical
  have build (T : Finset (Fin t)) : ∃ (s : Finset (Fin t)) (a : Fin t → K), s ⊆ T ∧
      let W := pinnedPoints V s a
      W.Nonempty ∧ ∀ i ∈ T, (coordinateImage W i).Finite ∧ (coordinateImage W i).ncard ≤ B := by
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨∅, 0, le_rfl, by simpa [pinnedPoints] using hv, by simp⟩
    | @insert i T hi ih =>
      obtain ⟨s, a, hs, hw, hbound⟩ := ih
      let W := pinnedPoints V s a
      rcases hproj s a i with hfin | ⟨hco, hsize⟩
      · refine ⟨s, a, hs.trans (Finset.subset_insert ..), hw, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hT
        · exact hfin
        · exact hbound j hT
      · obtain ⟨c, x, hx, he⟩ := exists_base_point hco hsize hB
        let W' := pinnedPoints V (insert i s) (Function.update a i c)
        have hW : W' = W ∩ {y | y i = algebraMap K E c} :=
          insert_pin V s a i (fun hm => hi (hs hm)) c
        refine ⟨insert i s, Function.update a i c, Finset.insert_subset_insert _ hs,
          ⟨x, (show x ∈ W' from hW.symm ▸ ⟨hx, he⟩)⟩, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hT
        · have hsub : coordinateImage W' j ⊆ {algebraMap K E c} := by
            rintro _ ⟨y, hy, rfl⟩
            exact (hW ▸ hy).2
          exact ⟨(finite_singleton _).subset hsub, (ncard_le_ncard hsub).trans (by simpa using (Nat.succ_le_of_lt hpos))⟩
        · have hsub : coordinateImage W' j ⊆ coordinateImage W j :=
            image_mono (hW.symm ▸ inter_subset_left)
          exact ⟨(hbound j hT).1.subset hsub, (ncard_le_ncard hsub (hbound j hT).1).trans (hbound j hT).2⟩
  obtain ⟨s, a, _, hn, hb⟩ := build Finset.univ
  exact ⟨s, a, hn, bounded_set_of_coordinate_images (fun i => hb i (Finset.mem_univ _))⟩

end SliceGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.LinearNormalizationDirection
section
/-!
# Choosing a direction for linear Noether normalization

Over an infinite field the highest homogeneous part of a nonzero polynomial
has a nonzero value on some vector whose first coordinate is nonzero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

open MvPolynomial

/-- A monomial of maximal degree survives in the top homogeneous component. -/
theorem topComponent_ne_zero {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R}
    (hp : p ≠ 0) : homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  obtain ⟨d, hd, hdeg⟩ :=
    p.support.exists_mem_eq_sup (support_nonempty.mpr hp) (fun d => d.degree)
  change p.totalDegree = d.degree at hdeg
  intro h
  apply mem_support_iff.mp hd
  simpa [coeff_homogeneousComponent, hdeg.symm] using
    congrArg (fun q : MvPolynomial σ R => q.coeff d) h

/-- Choose a direction avoiding both the coordinate hyperplane and the zero set
of the highest homogeneous part. -/
theorem exists_direction {K : Type*} [Field K] [Infinite K] {n : ℕ}
    {p : MvPolynomial (Fin (n + 1)) K} (hp : p ≠ 0) :
    ∃ v : Fin (n + 1) → K, v 0 ≠ 0 ∧ eval v (homogeneousComponent p.totalDegree p) ≠ 0 := by
  classical
  by_contra! h
  apply mul_ne_zero (X_ne_zero (R := K) (0 : Fin (n + 1))) (topComponent_ne_zero hp)
  apply MvPolynomial.funext
  intro v
  by_cases hv : v 0 = 0
  · simp [hv]
  · simp [h v hv]

end LinearNormalization

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.LinearNormalizationDimension
section
/-!
# Number of variables in an integral polynomial normalization

In a polynomial ring over a field, an injective integral normalization has
as many coordinates as the ambient polynomial ring has variables.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

/-- Integrality of an algebra homomorphism makes each target element integral
over its image subalgebra. -/
theorem isIntegral_range {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (hf : f.IsIntegral)
    (p : B) : IsIntegral f.range p :=
  RingHom.IsIntegralElem.of_comp
    (f := f.rangeRestrict.toRingHom) (g := algebraMap f.range B) (hf p)

/-- Integrality over the image characterizes an integral homomorphism. -/
theorem isIntegral_iff_range {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) :
    f.IsIntegral ↔ ∀ p : B, IsIntegral f.range p := by
  refine ⟨isIntegral_range f, fun h ↦ ?_⟩
  exact RingHom.IsIntegral.trans f.rangeRestrict.toRingHom (algebraMap f.range B)
    (RingHom.isIntegral_of_surjective _ f.rangeRestrict_surjective) h

/-- The image of the source variables is a transcendence basis of the target,
so the two polynomial rings have the same number of variables. -/
theorem numVars_eq_of_integral_injective {K : Type*} [Field K] {s m : ℕ}
    (f : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin m) K)
    (hf : Function.Injective f) (hi : f.IsIntegral) : s = m := by
  let P := MvPolynomial (Fin s) K
  let Q := MvPolynomial (Fin m) K
  let : Algebra P Q := f.toRingHom.toAlgebra
  let : IsScalarTower K P Q := .of_algebraMap_eq fun k ↦ (f.commutes k).symm
  let : FaithfulSMul P Q := (faithfulSMul_iff_algebraMap_injective P Q).mpr hf
  let : Algebra.IsIntegral P Q := ⟨hi⟩
  have h := (IsTranscendenceBasis.mvPolynomial (Fin s) K).algebraMap_comp (A := Q)
  simpa using h.cardinalMk_eq (IsTranscendenceBasis.mvPolynomial (Fin m) K)

end LinearNormalization

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.LinearNormalizationTower
section
/-!
# Descending integrality along a change of generators

If the old generators are integral over a new subalgebra, all their
polynomial expressions belong to its integral closure. Any element integral
over the old generators is consequently integral over the new subalgebra.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

variable {K A I : Type*} [CommRing K] [CommRing A] [Algebra K A]

theorem integral_over_new_generators (B : Subalgebra K A) (g : I → A)
    (hgen : ∀ i, IsIntegral B (g i)) (a : A)
    (ha : IsIntegral (Algebra.adjoin K (Set.range g)) a) : IsIntegral B a := by
  let T := integralClosure B A
  have hle : Algebra.adjoin K (Set.range g) ≤ T.restrictScalars K :=
    Algebra.adjoin_le (by rintro x ⟨i, rfl⟩; exact hgen i)
  let f := Subalgebra.inclusion hle
  have h : IsIntegral T a :=
    RingHom.IsIntegralElem.of_comp (f := f.toRingHom) (g := algebraMap T A) ha
  exact isIntegral_trans (A := T) a h

end LinearNormalization

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.LinearNormalizationLine
section


/-!
# Highest coefficient on an affine line

Substitute `hᵢ + vᵢT` in a polynomial of total degree `d`. The resulting
polynomial in `T` has degree at most `d`, and its coefficient of `Tᵈ` is the
degree-`d` homogeneous component evaluated at the direction `v`.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

variable {I E A : Type*} [CommSemiring E] [CommSemiring A] [Algebra E A]

/-- Restriction to the affine line through `h` with direction `v`. -/
noncomputable def line (p : MvPolynomial I E) (h : I → A) (v : I → E) : Polynomial A :=
  MvPolynomial.aeval (fun i => Polynomial.C (h i) + Polynomial.C (algebraMap E A (v i)) * Polynomial.X) p

private theorem top_product (s : Finset I) (f : I → Polynomial A) (d : I → ℕ)
    (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i ∧
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hds, hcs⟩ := ih (fun j hj => hd j (Finset.mem_insert_of_mem hj))
    have hdi := hd i (Finset.mem_insert_self i s)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdi hds),
      (Polynomial.coeff_mul_add_eq_of_natDegree_le hdi hds).trans (congrArg (_ * ·) hcs)⟩

private theorem line_monomial (e : I →₀ ℕ) (r : E) (h : I → A) (v : I → E) :
    (line (MvPolynomial.monomial e r) h v).natDegree ≤ e.degree ∧
    (line (MvPolynomial.monomial e r) h v).coeff e.degree =
      algebraMap E A (MvPolynomial.eval v (MvPolynomial.monomial e r)) := by
  let f (i : I) := Polynomial.C (h i) + Polynomial.C (algebraMap E A (v i)) * Polynomial.X
  have hf (i : I) : (f i).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  have hc (i : I) : (f i).coeff 1 = algebraMap E A (v i) := by simp [f]
  have hfd (i : I) : (f i ^ e i).natDegree ≤ e i := by
    simpa using Polynomial.natDegree_pow_le_of_le (e i) (hf i)
  have hfc (i : I) : (f i ^ e i).coeff (e i) = algebraMap E A (v i) ^ e i := by
    simpa [hc] using Polynomial.coeff_pow_of_natDegree_le (m := e i) (hf i)
  obtain ⟨hdeg, hcoeff⟩ := top_product e.support (fun i => f i ^ e i) e (fun i _ => hfd i)
  simp only [line, MvPolynomial.aeval_monomial, Polynomial.algebraMap_apply, Finsupp.prod,
    Finsupp.degree_apply, MvPolynomial.eval_monomial, map_mul, map_prod, map_pow]
  exact ⟨(Polynomial.natDegree_C_mul_le _ _).trans hdeg,
    by rw [Polynomial.coeff_C_mul, hcoeff]; simp_rw [hfc]⟩

private theorem line_eq_sum (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    line p h v = ∑ e ∈ p.support, line (MvPolynomial.monomial e (p.coeff e)) h v := by
  unfold line
  conv_lhs => rw [p.as_sum, map_sum]

/-- Restriction to an affine line cannot increase the total degree. -/
theorem natDegree_line_le (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    (line p h v).natDegree ≤ p.totalDegree := by
  rw [line_eq_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he =>
    (line_monomial e _ h v).1.trans (MvPolynomial.le_totalDegree he)

/-- Only the top homogeneous component contributes to the coefficient of the
highest possible power of the line parameter. -/
theorem coeff_line_totalDegree (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    (line p h v).coeff p.totalDegree =
      algebraMap E A (MvPolynomial.eval v (MvPolynomial.homogeneousComponent p.totalDegree p)) := by
  classical
  rw [line_eq_sum, Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply,
    map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he => ?_
  by_cases hd : e.degree = p.totalDegree
  · simpa only [hd, ite_true] using (line_monomial e (p.coeff e) h v).2
  · rw [ite_eq_right hd]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((line_monomial e _ h v).1.trans_lt
      (lt_of_le_of_ne (MvPolynomial.le_totalDegree he) hd))

end LinearNormalization

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchCurveAffineDimension
section


/-!
# Dimension at the retained point of a deformation

The local dimension at any closed point of an integral affine variety over
a field equals the dimension of the whole variety. This promotes the local
horizontal component in Proposition 9.2 to an affine curve.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

/-- Every closed point of affine space in dimension `n` has height `n`. -/
theorem affineSpace_point_height {K : Type*} [Field K] (n : ℕ)
    (m : Ideal (MvPolynomial (Fin n) K)) [m.IsMaximal] : m.height = n := by
  induction n with
  | zero =>
    have h := Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsPrime.ne_top' (I := m))
    simpa using h
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv K n).toRingEquiv
    let Q := m.map e
    have : Q.IsMaximal := Ideal.map_isMaximal_of_equiv e
    let p := Q.under (MvPolynomial (Fin n) K)
    have : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing Q
    have hm : Q.height = m.height := e.height_map m
    rw [← hm, Polynomial.height_eq_height_add_one p Q, ih p, Nat.cast_succ]

/-- An integral Noether normalization gives both the dimension and the
height of each closed point of the affine domain. -/
theorem dimension_of_normalization {K A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal]
    (n : ℕ) (g : MvPolynomial (Fin n) K →ₐ[K] A)
    (hinj : Function.Injective g) (hint : g.toRingHom.IsIntegral) :
    (m.height : WithBot ℕ∞) = ringKrullDim A ∧ ringKrullDim A = n := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let R := MvPolynomial (Fin n) K
  let : Algebra R A := g.toRingHom.toAlgebra
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : Algebra.IsIntegral R A := ⟨hint⟩
  have : IsIntegrallyClosed R := inferInstanceAs (IsIntegrallyClosed (MvPolynomial (Fin n) K))
  let p := m.under R
  have : p.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal m
  have hheight : (n : ℕ∞) ≤ m.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p m, affineSpace_point_height n p]
    exact le_self_add
  have hdim : ringKrullDim A ≤ ringKrullDim R := by
    apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R A))
    intro P Q hPQ
    exact Ideal.IsIntegral.under_lt_under (R := R) (I := P.asIdeal) (J := Q.asIdeal) hPQ
  have hR : ringKrullDim R = n := by simp [R]
  rw [hR] at hdim
  have low : (n : WithBot ℕ∞) ≤ m.height := by exact_mod_cast hheight
  have high : (m.height : WithBot ℕ∞) ≤ ringKrullDim A :=
    Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'
  exact ⟨le_antisymm high (hdim.trans low), le_antisymm hdim (low.trans high)⟩

/-- Closed points of an affine domain all have the full Krull dimension.
Noether normalization gives a finite polynomial subring; going down lifts
the full chain at the contracted closed point. -/
theorem affineDomain_point_height {K A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal] :
    (m.height : WithBot ℕ∞) = ringKrullDim A := by
  obtain ⟨n, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K A
  exact (dimension_of_normalization m n g hinj hint).1

/-- A finite isolated special fiber and the expected local dimension give an
affine curve through the retained point, with a dominant parameter. -/
theorem exists_affine_curve {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (eqns : Finset A) (t : A) (m : Ideal A) [m.IsMaximal]
    (isolated : m ∈ (Ideal.span (eqns : Set A) ⊔ Ideal.span {t}).minimalPrimes)
    (dimension : (eqns.card : ℕ∞) < m.height) :
    ∃ P ∈ (Ideal.span (eqns : Set A)).minimalPrimes, P < m ∧ ringKrullDim (A ⧸ P) = 1 ∧
      Function.Injective (Polynomial.aeval (R := K) (Ideal.Quotient.mk P t)) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨P, hP, hPm, htP, hheight⟩ := exists_horizontal_component eqns t m isolated dimension
  have : P.IsPrime := hP.isPrime
  let pt := m.map (Ideal.Quotient.mk P)
  have : pt.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le
    Ideal.Quotient.mk_surjective (by simpa using hPm.le)
  refine ⟨P, hP, hPm, ?_, parameter_dominant _ (mt Ideal.Quotient.eq_zero_iff_mem.mp htP)
    pt Ideal.IsPrime.ne_top' ?_⟩
  · rw [← affineDomain_point_height (K := K) pt]
    change (m.map (Ideal.Quotient.mk P)).height = (1 : WithBot ℕ∞)
    rw [hheight, WithBot.coe_one]
  · apply Ideal.mem_map_of_mem
    have le : Ideal.span ({t} : Set A) ≤ m := le_sup_right.trans isolated.le
    exact le (Ideal.subset_span (Set.mem_singleton t))

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchDegreeExtraction
section


/-! # Extracting a bounded separating equation from a monic relation

Expand the relation in the extra graph parameter and take the coefficient indexed by its
monic degree. At the target every scaled difference vanishes, so this coefficient is one.
At the parameter image the whole relation vanishes, so the coefficient is identically zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I K : Type*} [Field K] [Fintype I] {h m : ℕ}

private theorem split_rename (p : MvPolynomial (Fin h) K) :
    finSuccEquiv K h (rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C k => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, finSuccEquiv_X_succ]

omit [Fintype I] in
private theorem split_realization (Y : I → MvPolynomial (Fin h) K) (p : MvPolynomial (Option I) K) :
    (optionEquivLeft K I p).map (aeval Y).toRingHom =
      finSuccEquiv K h (liftParametrization Y p) := by
  induction p using MvPolynomial.induction_on with
  | C k => simp [liftParametrization, finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, hp]
    congr 1
    cases i <;> simp [liftParametrization, finSuccEquiv_X_zero, split_rename]

private noncomputable def targetMap (c : I → K) : MvPolynomial (Option I) K →+* Polynomial K :=
  (Polynomial.mapRingHom (eval c)).comp (optionEquivLeft K I).toRingHom

omit [Fintype I] in
private theorem target_coordinates (c : I → K) (i : I ⊕ I) :
    targetMap c (differenceCoordinates c i) = Polynomial.C (Sum.elim c (fun _ => 0) i) := by
  cases i <;> simp [targetMap, differenceCoordinates, Polynomial.coe_mapRingHom]

private theorem target_sum (c : I → K) (a : I ⊕ I → K) :
    targetMap c (∑ i, a i • differenceCoordinates c i) =
      Polynomial.C (∑ i, a i * Sum.elim c (fun _ => 0) i) := by
  simp only [smul_eq_C_mul, map_sum, map_mul, target_coordinates]
  apply Finset.sum_congr rfl
  intro i _
  simp [targetMap, Polynomial.coe_mapRingHom]

omit [Fintype I] in
private theorem target_relation (c : I → K) (Q : Fin m → MvPolynomial (Option I) K)
    (b : Fin m → K) (hb : ∀ i, targetMap c (Q i) = Polynomial.C (b i))
    (p : MvPolynomial (Fin (m+1)) K) :
    targetMap c (aeval (Fin.cons (X none) Q) p) = (finSuccEquiv K m p).map (eval b) := by
  induction p using MvPolynomial.induction_on with
  | C k => simp [targetMap, finSuccEquiv_apply, Polynomial.coe_mapRingHom]
  | add p q hp hq => simp [-MvPolynomial.aeval_eq_bind₁, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, hp, aeval_X]
    congr 1
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [targetMap, finSuccEquiv_X_zero, Polynomial.coe_mapRingHom]
    · simpa [finSuccEquiv_X_succ] using hb k

/-- A monic relation in linear combinations of the realized graph coordinates gives a
separating equation of at most twice its total degree, taking value exactly one at the target. -/
theorem extract_separator (Y : I → MvPolynomial (Fin h) K) (c : I → K)
    (Q : Fin m → MvPolynomial (Fin (h+1)) K) (U : MvPolynomial (Fin (m+1)) K)
    (hQ : ∀ i, Q i ∈ Submodule.span K (Set.range (realizedDifferences Y c)))
    (hmon : (finSuccEquiv K m U).Monic) (hz : aeval (Fin.cons (X 0) Q) U = 0) :
    ∃ f : MvPolynomial I K, f.totalDegree ≤ 2*U.totalDegree ∧ aeval Y f = 0 ∧ eval c f = 1 := by
  classical
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun K).mp (hQ i)
  let Q' (j : Fin m) := ∑ i, a j i • differenceCoordinates c i
  let S : Fin (m+1) → MvPolynomial (Option I) K := Fin.cons (X none) Q'
  let P := aeval S U
  let k := (finSuccEquiv K m U).natDegree
  have hQ' (j) : liftParametrization Y (Q' j) = Q j := by
    simpa only [Q', map_sum, map_smul, realizedDifferences, Function.comp_apply] using ha j
  have hS : (fun i => liftParametrization Y (S i)) = Fin.cons (X 0) Q := by
    funext i
    refine Fin.cases ?_ (fun j => hQ' j) i
    simp [S, liftParametrization]
  have hP : liftParametrization Y P = 0 := by
    change liftParametrization Y (aeval S U) = 0
    rw [← AlgHom.comp_apply, comp_aeval, hS, hz]
  let b (j : Fin m) := ∑ i, a j i * Sum.elim c (fun _ => 0) i
  have hb (j) : targetMap c (Q' j) = Polynomial.C (b j) := target_sum c (a j)
  have hPdeg : P.totalDegree ≤ 2*U.totalDegree := by
    apply substitute_degree
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [S]
    · exact totalDegree_finsetSum_le fun u _ =>
        (totalDegree_smul_le ..).trans (differenceCoordinates_degree c u)
  refine ⟨(optionEquivLeft K I P).coeff k, (totalDegree_coeff_optionEquivLeft_le K I P k).trans hPdeg,
    ?_, ?_⟩
  · have h := congrArg (fun p : Polynomial (MvPolynomial (Fin h) K) => p.coeff k) (split_realization Y P)
    rw [hP, map_zero, Polynomial.coeff_zero, Polynomial.coeff_map] at h
    exact h
  · have h := congrArg (fun p : Polynomial K => p.coeff k) (target_relation c Q' b hb U)
    change ((optionEquivLeft K I P).map (eval c)).coeff k =
      ((finSuccEquiv K m U).map (eval b)).coeff k at h
    simpa [Polynomial.coeff_map, k, hmon.coeff_natDegree] using h

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.CertificateReduction
section


/-!
# Reduction of the bounded certificate matrix to prime characteristic

Section 8.2 of *VP and VNP differ over every field* uses an integer matrix of
coefficient rows and the target row for the constant polynomial one. When the
target raises the rational rank, every prime avoiding a fixed nonzero maximal
minor of the augmented matrix preserves nonmembership in the row span.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CertificateReduction

open Set VPVNP.Crossing VPVNP.RankQuery

variable {n m q : ℕ}

private theorem exists_nonzero_minor {K : Type*} [Field K] (M : Matrix (Fin n) (Fin m) K) :
    ∃ I J, compound M.rank M I J ≠ 0 := by
  obtain ⟨I, hI, _⟩ := exists_isolatedBasis K M.row M.rank_eq_finrank_span_row
  obtain ⟨J, hJ, _⟩ := exists_isolatedBasis K M.col M.rank_eq_finrank_span_cols
  exact ⟨I, J, (compound_ne_zero_iff M rfl I J).mpr ⟨hI, hJ⟩⟩

/-- An integer coefficient matrix over a specified ring. -/
abbrev castMatrix (R : Type*) [CommRing R] (M : Matrix (Fin n) (Fin m) ℤ) :=
  M.map (Int.castRingHom R)

/-- Add the target coefficient row to the matrix of candidate certificates. -/
def augment {R : Type*} (M : Matrix (Fin n) (Fin m) R) (v : Fin m → R) :
    Matrix (Fin (n + 1)) (Fin m) R := Fin.cons v M

theorem cast_compound (R : Type*) [CommRing R] (M : Matrix (Fin n) (Fin m) ℤ)
    (I : powersetCard (Fin n) q) (J : powersetCard (Fin m) q) :
    compound q (castMatrix R M) I J = (compound q M I J : ℤ) := by
  exact ((Int.castRingHom R).map_det _).symm

private theorem order_le_rank_of_minor {K : Type*} [Field K] (M : Matrix (Fin n) (Fin m) K)
    (I : powersetCard (Fin n) q) (J : powersetCard (Fin m) q) (h : compound q M I J ≠ 0) :
    q ≤ M.rank := le_of_not_gt (fun hlt => h (compound_eq_zero_of_rank_lt M hlt I J))

/-- Reduction of an integer matrix modulo a prime cannot increase its rational rank. -/
theorem rank_mod_le_rat (M : Matrix (Fin n) (Fin m) ℤ) (p : ℕ) [Fact p.Prime] :
    (castMatrix (ZMod p) M).rank ≤ (castMatrix ℚ M).rank := by
  by_contra! hlt
  obtain ⟨I, J, hIJ⟩ := exists_nonzero_minor (castMatrix (ZMod p) M)
  have hz := compound_eq_zero_of_rank_lt (castMatrix ℚ M) hlt I J
  rw [cast_compound] at hz hIJ
  have hint : compound _ M I J = 0 := by exact_mod_cast hz
  exact hIJ (by rw [hint, Int.cast_zero])

private theorem cast_augment (R : Type*) [CommRing R] (M : Matrix (Fin n) (Fin m) ℤ)
    (v : Fin m → ℤ) :
    castMatrix R (augment M v) = augment (castMatrix R M) (fun j => (v j : R)) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> rfl

/-- A target is outside the row span precisely when adding it raises rank. -/
theorem rank_lt_augment_iff {K : Type*} [Field K] (M : Matrix (Fin n) (Fin m) K)
    (v : Fin m → K) :
    M.rank < (augment M v).rank ↔ v ∉ Submodule.span K (range M.row) := by
  have hr : range (augment M v).row = insert v (range M.row) := by
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      exact Fin.cases (.inl rfl) (fun k => .inr ⟨k, rfl⟩) i
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨i.succ, rfl⟩
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, hr]
  constructor
  · intro hlt hv
    rw [Submodule.span_insert_eq_span hv] at hlt
    exact hlt.false
  · intro hv
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (Submodule.span_mono (subset_insert _ _)) (fun he => hv ?_)
    rw [he]
    exact Submodule.subset_span (mem_insert _ _)

/-- The explicit good-prime test. A nonvanishing augmented minor whose order
exceeds the original rational rank obstructs row-span membership modulo `p`. -/
theorem notMem_rowSpan_of_not_dvd_minor (M : Matrix (Fin n) (Fin m) ℤ) (v : Fin m → ℤ)
    (hq : (castMatrix ℚ M).rank < q) (I : powersetCard (Fin (n + 1)) q)
    (J : powersetCard (Fin m) q) (p : ℕ) [Fact p.Prime]
    (hp : ¬ (p : ℤ) ∣ compound q (augment M v) I J) :
    (fun j => (v j : ZMod p)) ∉ Submodule.span (ZMod p) (range (castMatrix (ZMod p) M).row) := by
  intro hmem
  have hn : compound q (castMatrix (ZMod p) (augment M v)) I J ≠ 0 := by
    rw [cast_compound]
    exact fun h => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hle := order_le_rank_of_minor _ I J hn
  rw [cast_augment] at hle
  exact (rank_lt_augment_iff _ _).mp (((rank_mod_le_rat M p).trans_lt hq).trans_le hle) hmem

/-- The permutation expansion bounds an integer minor of order `q` by
`q! * L^q` when all entries have absolute value at most `L`. -/
theorem natAbs_compound_le (M : Matrix (Fin n) (Fin m) ℤ) (L : ℕ)
    (hL : ∀ i j, (M i j).natAbs ≤ L) (I : powersetCard (Fin n) q)
    (J : powersetCard (Fin m) q) :
    (compound q M I J).natAbs ≤ q.factorial * L ^ q := by
  let N := M.submatrix (powersetCard.ofFinEmbEquiv.symm I) (powersetCard.ofFinEmbEquiv.symm J)
  have hn (i j : Fin q) : AbsoluteValue.abs (N i j) ≤ (L : ℤ) := by
    rw [AbsoluteValue.abs_apply, Int.abs_eq_natAbs]
    exact_mod_cast hL _ _
  have h := Matrix.det_le hn
  simp only [AbsoluteValue.abs_apply, Int.abs_eq_natAbs, Fintype.card_fin, nsmul_eq_mul] at h
  change N.det.natAbs ≤ q.factorial * L ^ q
  exact_mod_cast h

/-- With at most `2^a` columns and entries bounded by `2^b`, a prime of at
most `2 * (a + clog 2 (a+b+2)) + 2` bits preserves the obstruction.
No restriction on the number of rows is needed. -/
theorem exists_bounded_good_prime (M : Matrix (Fin n) (Fin m) ℤ) (v : Fin m → ℤ)
    (a b : ℕ) (hm : m ≤ 2 ^ a) (hentry : ∀ i j, (augment M v i j).natAbs ≤ 2 ^ b)
    (h : (castMatrix ℚ M).rank < (castMatrix ℚ (augment M v)).rank) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ (2 * (a + Nat.clog 2 (a + b + 2)) + 1) ∧
      (fun j => (v j : ZMod p)) ∉ Submodule.span (ZMod p) (range (castMatrix (ZMod p) M).row) := by
  let q := (castMatrix ℚ (augment M v)).rank
  have hq : q ≤ 2 ^ a := (by simpa [q] using (castMatrix ℚ (augment M v)).rank_le_card_width :
    q ≤ m).trans hm
  obtain ⟨I, J, hn⟩ := exists_nonzero_minor (castMatrix ℚ (augment M v))
  let D := compound q (augment M v) I J
  have hD : D ≠ 0 := by
    intro hz
    apply hn
    rw [cast_compound]
    change (D : ℚ) = 0
    rw [hz, Int.cast_zero]
  have hsize : D.natAbs ≤ 2 ^ ((a + b) * q) := calc
    D.natAbs ≤ q.factorial * (2 ^ b) ^ q := natAbs_compound_le _ _ hentry I J
    _ ≤ (2 ^ a) ^ q * (2 ^ b) ^ q := Nat.mul_le_mul_right _
      (q.factorial_le_pow.trans (Nat.pow_le_pow_left hq q))
    _ = 2 ^ ((a + b) * q) := by rw [← mul_pow, ← pow_add, pow_mul]
  obtain ⟨p, prime, hp, hndvd⟩ := exists_small_prime_not_dvd_int hD hsize
  let : Fact p.Prime := ⟨prime⟩
  refine ⟨p, prime, hp.trans ?_, notMem_rowSpan_of_not_dvd_minor M v h I J p hndvd⟩
  have hbase : (a + b) * q + 2 ≤ 2 ^ (a + Nat.clog 2 (a + b + 2)) := calc
    (a + b) * q + 2 ≤ (a + b) * 2 ^ a + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hq) 2
    _ ≤ (a + b + 2) * 2 ^ a := by
      rw [Nat.add_mul (a + b) 2]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right 2 (by positivity)) _
    _ ≤ 2 ^ Nat.clog 2 (a + b + 2) * 2 ^ a :=
      Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
    _ = _ := by rw [← pow_add, Nat.add_comm]
  calc
    2 * ((a + b) * q + 2) ^ 2 ≤ 2 * (2 ^ (a + Nat.clog 2 (a + b + 2))) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase 2)
    _ = _ := by rw [← pow_mul, Nat.mul_comm (a + _), pow_succ, Nat.mul_comm]

/-- Every rational rank-raising target remains outside the certificate row span
in some prime characteristic. -/
theorem exists_good_prime (M : Matrix (Fin n) (Fin m) ℤ) (v : Fin m → ℤ)
    (h : (castMatrix ℚ M).rank < (castMatrix ℚ (augment M v)).rank) :
    ∃ p : ℕ, p.Prime ∧ (fun j => (v j : ZMod p)) ∉
      Submodule.span (ZMod p) (range (castMatrix (ZMod p) M).row) := by
  let b := Finset.univ.sup (fun ij : Fin (n + 1) × Fin m => (augment M v ij.1 ij.2).natAbs)
  have hb (i : Fin (n + 1)) (j : Fin m) : (augment M v i j).natAbs ≤ 2 ^ b :=
    (Finset.le_sup (f := fun ij : Fin (n + 1) × Fin m => (augment M v ij.1 ij.2).natAbs)
      (Finset.mem_univ (i, j))).trans Nat.lt_two_pow_self.le
  obtain ⟨p, hp, _, hspan⟩ := exists_bounded_good_prime M v m b Nat.lt_two_pow_self.le hb h
  exact ⟨p, hp, hspan⟩

private theorem row_mem_reindex_iff {K : Type*} [CommRing K] {I J I' J' : Type*}
    (M : Matrix I J K) (v : J → K) (rows : I' ≃ I) (cols : J' ≃ J) :
    v ∘ cols ∈ Submodule.span K (range (M.submatrix rows cols).row) ↔
      v ∈ Submodule.span K (range M.row) := by
  let e := LinearEquiv.funCongrLeft K K cols
  change e v ∈ Submodule.span K (range ((e ∘ M.row) ∘ rows)) ↔ _
  rw [rows.surjective.range_comp, range_comp]
  change e v ∈ Submodule.span K (e.toLinearMap '' range M.row) ↔ _
  rw [← Submodule.map_span]
  constructor
  · rintro ⟨w, hw, he⟩
    exact e.injective he ▸ hw
  · exact fun hv => ⟨v, hv, rfl⟩

/-- The bounded good-prime criterion on arbitrary finite index types, with the
rational hypothesis expressed directly as nonmembership in the row span. -/
theorem exists_bounded_good_prime_of_notMem {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℤ) (v : J → ℤ) (a b : ℕ) (hJ : Fintype.card J ≤ 2 ^ a)
    (hM : ∀ i j, (M i j).natAbs ≤ 2 ^ b) (hv : ∀ j, (v j).natAbs ≤ 2 ^ b)
    (h : (fun j => (v j : ℚ)) ∉ Submodule.span ℚ (range (M.map (Int.castRingHom ℚ)).row)) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ (2 * (a + Nat.clog 2 (a + b + 2)) + 1) ∧
      (fun j => (v j : ZMod p)) ∉
        Submodule.span (ZMod p) (range (M.map (Int.castRingHom (ZMod p))).row) := by
  classical
  let rows := (Fintype.equivFin I).symm
  let cols := (Fintype.equivFin J).symm
  let N := M.submatrix rows cols
  let w := v ∘ cols
  have h' : (castMatrix ℚ N).rank < (castMatrix ℚ (augment N w)).rank := by
    rw [cast_augment, rank_lt_augment_iff]
    exact fun hmem => h ((row_mem_reindex_iff (M.map (Int.castRingHom ℚ)) (fun j => (v j : ℚ)) rows cols).mp hmem)
  have hentry (i) (j) : (augment N w i j).natAbs ≤ 2 ^ b :=
    Fin.cases (hv _) (fun k => hM (rows k) (cols j)) i
  obtain ⟨p, hp, hsize, hspan⟩ := exists_bounded_good_prime N w a b hJ hentry h'
  exact ⟨p, hp, hsize, fun hm => hspan ((row_mem_reindex_iff (M.map (Int.castRingHom (ZMod p))) (fun j => (v j : ZMod p)) rows cols).mpr hm)⟩

end CertificateReduction

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.PerronRelation
section


/-!
# Perron's quantitative algebraic-dependence argument

Substitute the given polynomials into a finite family of distinct monomials.
If the coefficient vectors of the images have fewer coordinates than the family
has elements, their linear dependence gives a nonzero polynomial relation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

variable {E : Type*} [Field E]

private theorem relation_of_count {X Y I J : Type*}
    [Fintype X] [Fintype I] [Fintype J] (g : X → MvPolynomial Y E)
    {D b : ℕ} (hg : ∀ i, (g i).totalDegree ≤ D)
    (s : I → X →₀ ℕ) (hinj : Function.Injective s)
    (hdeg : ∀ i, ∑ x, s i x ≤ b) (t : J → Y →₀ ℕ)
    (hcovers : ∀ d : Y →₀ ℕ, d.sum (fun _ n => n) ≤ b * D → ∃ j, t j = d)
    (hcard : Fintype.card J < Fintype.card I) :
    ∃ W : MvPolynomial X E, W ≠ 0 ∧ W.totalDegree ≤ b ∧ aeval g W = 0 := by
  classical
  let image (i : I) : MvPolynomial Y E := ∏ x, g x ^ s i x
  have image_deg (i : I) : (image i).totalDegree ≤ b * D := calc
    _ ≤ ∑ x, (g x ^ s i x).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ x, s i x * D := Finset.sum_le_sum fun x _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg x))
    _ ≤ b * D := by rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (hdeg i)
  let vectors (i : I) (j : J) := (image i).coeff (t j)
  have hdep : ¬ LinearIndependent E vectors := by
    intro h
    exact hcard.not_ge (by simpa only [Module.finrank_pi] using h.fintype_card_le_finrank)
  obtain ⟨a, ha, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let W : MvPolynomial X E := ∑ u, monomial (s u) (a u)
  have nonzero : W ≠ 0 := by
    intro hz
    have h := congrArg (fun p : MvPolynomial X E => p.coeff (s i)) hz
    exact hi (by simpa [W, coeff_sum, coeff_monomial, hinj.eq_iff] using h)
  refine ⟨W, nonzero, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro u _
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact hdeg u
  · have him : aeval g W = ∑ u, a u • image u := by
      simp only [W, map_sum, aeval_monomial, smul_eq_C_mul, algebraMap_eq]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finsupp.prod_fintype _ _ (by simp)]
    rw [him]
    let p := ∑ u, a u • image u
    change p = 0
    have hp : p.totalDegree ≤ b * D := totalDegree_finsetSum_le fun u _ =>
      (totalDegree_smul_le (a u) (image u)).trans (image_deg u)
    apply MvPolynomial.ext
    intro d
    by_cases hmem : d ∈ p.support
    · obtain ⟨j, rfl⟩ := hcovers d ((le_totalDegree hmem).trans hp)
      simpa [p, vectors, coeff_sum, coeff_smul, Finset.sum_apply] using congrFun ha j
    · simpa using not_ne_iff.mp (mt mem_support_iff.mpr hmem)

private noncomputable def sourceDegree {m b : ℕ} (u : Fin (b + 1) × Simplex m b) :
    Fin (m + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons u.1.val fun i => (u.2.val i).val)

private theorem sourceDegree_injective {m b : ℕ} :
    Function.Injective (sourceDegree (m := m) (b := b)) := by
  intro u v h
  apply Prod.ext
  · exact Fin.ext (DFunLike.congr_fun h 0)
  · apply Subtype.ext
    funext i
    exact Fin.ext (DFunLike.congr_fun h i.succ)

private theorem sum_sourceDegree_le {m b : ℕ} (u : Fin (b + 1) × Simplex m b) :
    ∑ x, sourceDegree u x ≤ 2 * b := by
  rw [Fin.sum_univ_succ, two_mul]
  exact Nat.add_le_add (Nat.le_of_lt_succ u.1.isLt) u.2.property

private noncomputable def targetDegree {m T : ℕ} (v : Simplex m T) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (v.val i).val

private theorem targetDegree_covers {m T : ℕ} (d : Fin m →₀ ℕ)
    (h : d.sum (fun _ n => n) ≤ T) : ∃ v : Simplex m T, targetDegree v = d := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  have hb (i : Fin m) : d i ≤ T :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)).trans h
  refine ⟨⟨fun i => ⟨d i, Nat.lt_succ_of_le (hb i)⟩, h⟩, ?_⟩
  ext i
  rfl

/-- Any `m + 1` polynomials of degree at most `D` in `m` variables satisfy a
nonzero formal polynomial relation of total degree at most `2 * (2 * (D + 1)) ^ m`. -/
theorem perron_relation {m D : ℕ} (g : Fin (m + 1) → MvPolynomial (Fin m) E)
    (hg : ∀ i, (g i).totalDegree ≤ D) :
    ∃ W : MvPolynomial (Fin (m + 1)) E,
      W ≠ 0 ∧ W.totalDegree ≤ perronSimplexBound m D ∧ aeval g W = 0 :=
  relation_of_count g hg (sourceDegree (b := perronRadius m D)) sourceDegree_injective
    sum_sourceDegree_le targetDegree targetDegree_covers (perron_simplex_card_lt m D)

end RadicalCertificate

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.GraphCertificateExtraction
section


/-! # Bounded certificates from a monic graph relation

Replace the normalized graph coordinates by their linear parts. The difference
between the two substitutions is an explicit combination of the equations.
Its multipliers grow in degree by at most the maximum substitution degree for
each variable in a monomial. Taking the leading power of the graph parameter
then produces a certificate for one.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

variable {E I V W : Type*} [Field E] [Fintype I]

private theorem bounded_substitution_difference
    (F : I → MvPolynomial W E) (a b : V → MvPolynomial W E) (D : ℕ)
    (ha : ∀ v, (a v).totalDegree ≤ D) (hb : ∀ v, (b v).totalDegree ≤ D)
    (c : V → I → MvPolynomial W E) (hc : ∀ v i, (c v i).totalDegree ≤ D)
    (hdiff : ∀ v, ∑ i, c v i * F i = a v - b v) (p : MvPolynomial V E) :
    ∃ A : I → MvPolynomial W E, (∀ i, (A i).totalDegree ≤ D * p.totalDegree) ∧
      ∑ i, A i * F i = aeval a p - aeval b p := by
  classical
  let property (q : MvPolynomial V E) :=
    (aeval a q).totalDegree ≤ D * q.totalDegree ∧
    ∃ A : I → MvPolynomial W E, (∀ i, (A i).totalDegree ≤ D * q.totalDegree) ∧
      ∑ i, A i * F i = aeval a q - aeval b q
  have mono : ∀ s r, property (monomial s r) := by
    apply induction_on_monomial
    · intro r
      exact ⟨by simp, fun _ => 0, by simp, by simp⟩
    · intro q v hq
      by_cases hz : q = 0
      · subst q
        exact ⟨by simp, fun _ => 0, by simp, by simp⟩
      obtain ⟨hdeg, A, hA, hAsum⟩ := hq
      have htotal : (q * X v).totalDegree = q.totalDegree + 1 := by
        rw [totalDegree_mul_of_isDomain hz (X_ne_zero v), totalDegree_X]
      simp only [property, map_mul, aeval_X, htotal, Nat.mul_add, Nat.mul_one]
      refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hdeg (ha v)), ?_⟩
      refine ⟨fun i => aeval a q * c v i + A i * b v, fun i => ?_, ?_⟩
      · exact (totalDegree_add ..).trans (max_le
          ((totalDegree_mul ..).trans (Nat.add_le_add hdeg (hc v i)))
          ((totalDegree_mul ..).trans (Nat.add_le_add (hA i) (hb v))))
      · simp only [add_mul, Finset.sum_add_distrib]
        calc
          _ = aeval a q * (∑ i, c v i * F i) + (∑ i, A i * F i) * b v := by
            rw [Finset.mul_sum, Finset.sum_mul]
            congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
          _ = _ := by rw [hdiff, hAsum]; ring
  choose A hA heq using fun s => (mono s (p.coeff s)).2
  refine ⟨fun i => ∑ s ∈ p.support, A s i, fun i => totalDegree_finsetSum_le fun s hs => ?_, ?_⟩
  · apply (hA s i).trans
    exact Nat.mul_le_mul_left _ ((totalDegree_monomial_le s _).trans (le_totalDegree hs))
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [heq, Finset.sum_sub_distrib, ← map_sum, ← p.as_sum]

private theorem separate_parameter {n : ℕ} (p : MvPolynomial (Fin n) E) :
    finSuccEquiv E n (rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C x => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp, finSuccEquiv_X_succ]

/-- Replacing the normalized coordinates by polynomials independent of the
parameter amounts to mapping the coefficients of the univariate relation. -/
private theorem specialize_parameter {n m : ℕ} (L : Fin m → MvPolynomial (Fin n) E)
    (U : MvPolynomial (Fin (m+1)) E) :
    finSuccEquiv E n (aeval (Fin.cons (X 0) (fun j => rename Fin.succ (L j))) U) =
      Polynomial.map (aeval L).toRingHom (finSuccEquiv E m U) := by
  induction U using MvPolynomial.induction_on with
  | C r => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [-MvPolynomial.aeval_eq_bind₁, hp,hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Polynomial.map_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ, separate_parameter]

/-- Extract the bounded certificate for an inconsistent system from a monic
relation on a linear Noether normalization of its graph. -/
theorem graph_monic_certificate {n m H D : ℕ} (F : I → MvPolynomial (Fin n) E)
    (hF : ∀ i, (F i).totalDegree ≤ D)
    (Q : Fin m → MvPolynomial (Fin (n+1)) E)
    (hQ : ∀ j, Q j ∈ Submodule.span E (Set.range (graphGenerator F)))
    (U : MvPolynomial (Fin (m+1)) E) (hU : U.totalDegree ≤ H)
    (hmonic : (finSuccEquiv E m U).Monic)
    (hzero : aeval (Fin.cons (X 0) Q) U = 0) :
    ∃ A : I → MvPolynomial (Fin n) E, (∀ i, (A i).totalDegree ≤ (D+1)*H) ∧
      ∑ i, A i * F i = 1 := by
  classical
  choose l c hl using fun j => graphGenerator_span_decompose F (hQ j)
  let L (j : Fin m) : MvPolynomial (Fin n) E := ∑ i, C (l j i) * X i
  have hlift (j) : rename Fin.succ (L j) = ∑ i, C (l j i) * X i.succ := by simp [L]
  let a : Fin (m+1) → MvPolynomial (Fin (n+1)) E := Fin.cons (X 0) (fun j => rename Fin.succ (L j))
  let b : Fin (m+1) → MvPolynomial (Fin (n+1)) E := Fin.cons (X 0) Q
  let diff : Fin (m+1) → I → MvPolynomial (Fin (n+1)) E :=
    Fin.cons (fun _ => 0) (fun j i => -(X 0 * C (c j i)))
  have ha (i) : (a i).totalDegree ≤ D+1 := by
    refine Fin.cases (by simp [a]) (fun j => ?_) i
    simp only [a, Fin.cons_succ, hlift]
    apply totalDegree_finsetSum_le
    intro u _
    simpa using (totalDegree_mul (C (l j u) : MvPolynomial (Fin (n+1)) E) (X u.succ)).trans
      (by simp)
  have hb (i) : (b i).totalDegree ≤ D+1 := by
    exact Fin.cases (by simp [b]) (fun j => graphGenerator_span_degree F hF (hQ j)) i
  have hdiff (i) : ∑ v, diff i v * rename Fin.succ (F v) = a i - b i := by
    refine Fin.cases (by simp [a,b,diff]) (fun j => ?_) i
    simp only [diff, a, b, Fin.cons_succ, hl, hlift, neg_mul, Finset.sum_neg_distrib]
    rw [Finset.mul_sum]
    simp only [mul_assoc]
    abel
  have hd (i j) : (diff i j).totalDegree ≤ D+1 := by
    refine Fin.cases (by simp [diff]) (fun u => ?_) i
    simp only [diff, Fin.cons_succ, totalDegree_neg]
    exact (totalDegree_mul ..).trans (by simp)
  obtain ⟨M, hM, he⟩ := bounded_substitution_difference (fun i => rename Fin.succ (F i))
    a b (D+1) ha hb diff hd hdiff U
  have hz : aeval b U = 0 := hzero
  rw [hz, sub_zero] at he
  let d := (finSuccEquiv E m U).natDegree
  refine ⟨fun i => (finSuccEquiv E n (M i)).coeff d, fun i => ?_, ?_⟩
  · by_cases hc : (finSuccEquiv E n (M i)).coeff d = 0
    · simp [hc]
    · have := totalDegree_coeff_finSuccEquiv_add_le (M i) d hc
      change ((finSuccEquiv E n (M i)).coeff d).totalDegree ≤ _
      exact ((Nat.le_add_right _ d).trans this).trans ((hM i).trans (Nat.mul_le_mul_left _ hU))
  · have ht := congrArg (fun p => (finSuccEquiv E n p).coeff d) he
    change _ = (finSuccEquiv E n (aeval (Fin.cons (X 0) (fun j => rename Fin.succ (L j))) U)).coeff d at ht
    rw [specialize_parameter, Polynomial.coeff_map, hmonic.coeff_natDegree, map_one] at ht
    simpa only [map_sum, map_mul, separate_parameter, Polynomial.finsetSum_coeff,
      Polynomial.coeff_mul_C] using ht

end RadicalCertificate

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.SliceGeometryPencil
section


/-!
# Exceptional parameters for matrices of affine polynomials

A maximal-rank specialization supplies a nonzero minor. Its determinant
remains nonzero off at most one exceptional scalar per column, because the
matrix entries have degree at most one. Comparing two such ranks therefore
gives a bounded or cobounded parameter set.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SliceGeometry

open VPVNP.Crossing VPVNP.RankQuery
open scoped Polynomial

variable {E : Type*} [Field E]

private theorem natDegree_det_le_card {q : ℕ} (M : Matrix (Fin q) (Fin q) E[X])
    (hd : ∀ i j, (M i j).natDegree ≤ 1) : M.det.natDegree ≤ q := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  apply (Polynomial.natDegree_smul_le _ _).trans
  calc
    _ ≤ ∑ i, (M (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _ : Fin q, 1 := Finset.sum_le_sum (fun i _ => hd (σ i) i)
    _ = _ := by simp

/-- The rank is constant away from at most `#J` parameters. This also covers
empty matrices and finite fields. -/
theorem exists_generic_rank {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J E[X]) (hd : ∀ i j, (M i j).natDegree ≤ 1) :
    ∃ (r : ℕ) (S : Finset E), S.card ≤ Fintype.card J ∧
      ∀ c ∉ S, (M.map (Polynomial.eval c)).rank = r := by
  classical
  let ρ (c : E) := (M.map (Polynomial.eval c)).rank
  have hb : BddAbove (Set.range ρ) :=
    ⟨Fintype.card J, fun _ ⟨c, h⟩ => h ▸ (M.map (Polynomial.eval c)).rank_le_card_width⟩
  obtain ⟨c₀, hc⟩ := Nat.sSup_mem (Set.range_nonempty ρ) hb
  have hmax (c : E) : ρ c ≤ ρ c₀ := hc ▸ le_csSup hb (Set.mem_range_self c)
  let e := (Fintype.equivFin I).symm
  let f := (Fintype.equivFin J).symm
  let A := (M.map (Polynomial.eval c₀)).submatrix e f
  have hr : A.rank = ρ c₀ := Matrix.rank_submatrix _ _ _
  obtain ⟨U, hu, _⟩ := exists_isolatedBasis E A.row (hr.symm.trans A.rank_eq_finrank_span_row)
  obtain ⟨V, hv, _⟩ := exists_isolatedBasis E A.col (hr.symm.trans A.rank_eq_finrank_span_cols)
  have hn := (compound_ne_zero_iff A hr U V).mpr ⟨hu, hv⟩
  let rows := e ∘ Set.powersetCard.ofFinEmbEquiv.symm U
  let cols := f ∘ Set.powersetCard.ofFinEmbEquiv.symm V
  let N := M.submatrix rows cols
  let D := N.det
  have he (c : E) : D.eval c = ((M.map (Polynomial.eval c)).submatrix rows cols).det :=
    (Polynomial.evalRingHom c).map_det N
  have hD : D ≠ 0 := by
    intro h0
    apply hn
    change ((M.map (Polynomial.eval c₀)).submatrix rows cols).det = 0
    rw [← he, h0, Polynomial.eval_zero]
  refine ⟨ρ c₀, D.roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' D).trans
    ((natDegree_det_le_card N (fun i j => hd (rows i) (cols j))).trans
      (M.map (Polynomial.eval c₀)).rank_le_card_width)), fun c h => ?_⟩
  apply le_antisymm (hmax c)
  have hdet : ((M.map (Polynomial.eval c)).submatrix rows cols).det ≠ 0 := by
    rw [← he]
    exact fun hz => h (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD).mpr hz))
  have hle := (M.map (Polynomial.eval c)).rank_submatrix_le rows cols
  rwa [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hle

/-- The strict rank comparison of two affine polynomial matrices with the same
column type holds at finitely many parameters or at all but finitely many. -/
theorem boundedOrCobounded_rank_lt {I L J : Type*} [Fintype I] [Fintype L] [Fintype J]
    (M : Matrix I J E[X]) (N : Matrix L J E[X])
    (hm : ∀ i j, (M i j).natDegree ≤ 1) (hn : ∀ i j, (N i j).natDegree ≤ 1) :
    boundedOrCobounded {c : E | (M.map (Polynomial.eval c)).rank < (N.map (Polynomial.eval c)).rank}
      (2 * Fintype.card J) := by
  classical
  obtain ⟨r, S, hs, hr⟩ := exists_generic_rank M hm
  obtain ⟨q, T, ht, hq⟩ := exists_generic_rank N hn
  let U := S ∪ T
  have hU : (U : Set E).ncard ≤ 2 * Fintype.card J := by
    rw [Set.ncard_coe_finset, two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hs ht)
  have hcmp (c : E) (hc : c ∉ U) :
      (M.map (Polynomial.eval c)).rank < (N.map (Polynomial.eval c)).rank ↔ r < q := by
    rw [hr c (fun h => hc (Finset.mem_union_left _ h)), hq c (fun h => hc (Finset.mem_union_right _ h))]
  by_cases hlt : r < q
  · right
    have hsub : {c : E | (M.map (Polynomial.eval c)).rank < (N.map (Polynomial.eval c)).rank}ᶜ ⊆ U := by
      intro c hc
      by_contra h
      exact hc ((hcmp c h).mpr hlt)
    exact ⟨U.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub).trans hU⟩
  · left
    have hsub : {c : E | (M.map (Polynomial.eval c)).rank < (N.map (Polynomial.eval c)).rank} ⊆ U := by
      intro c hc
      by_contra h
      exact hlt ((hcmp c h).mp hc)
    exact ⟨U.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub).trans hU⟩

end SliceGeometry

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.LinearNormalizationRoot
section


/-!
# Integrality from a polynomial restricted to a line

A direction where the top homogeneous part is nonzero makes the leading
coefficient of the line polynomial a unit. Rescaling this relation gives
a monic equation for every root in an extension algebra.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

variable {K B A I : Type*} [Field K] [CommRing B] [Nontrivial B] [Algebra K B]
    [CommRing A] [Algebra B A]

theorem isIntegral_of_line_root (p : MvPolynomial I K) (h : I → B) (v : I → K) (x : A)
    (ht : MvPolynomial.eval v (MvPolynomial.homogeneousComponent p.totalDegree p) ≠ 0)
    (hx : Polynomial.aeval x (line p h v) = 0) : IsIntegral B x := by
  have htop : IsUnit ((line p h v).coeff p.totalDegree) := by
    rw [coeff_line_totalDegree]
    exact ht.isUnit.map (algebraMap K B)
  have hdegree := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_line_le p h v) htop.ne_zero
  have hu : IsUnit (line p h v).leadingCoeff := by simpa [Polynomial.leadingCoeff, hdegree] using htop
  refine ⟨hu.unit⁻¹.val • line p h v, Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hu, ?_⟩
  change Polynomial.aeval x (hu.unit⁻¹.val • line p h v) = 0
  rw [map_smul, hx, smul_zero]

end LinearNormalization

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.DecisionDeformationCurve
section


/-! # A curve above the isolated zero in the special fiber

For the affine coordinate ring, adjoin the deformation parameter and replace
each cut by its sum with the parameter times a perturbation. No genericity of
the perturbations is needed for the existence of the horizontal component.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Decision

open Polynomial

variable {R ι : Type*} [CommRing R]

/-- The equation `G + t ℓ` in the coordinate ring of the variety times the affine line. -/
noncomputable def perturbEquation (G ℓ : R) : Polynomial R := C G + X * C ℓ

private theorem isolated_special_fiber {G ℓ : ι → R} {m : Ideal R}
    (isolated : m ∈ (Ideal.span (Set.range G)).minimalPrimes) :
    m.comap constantCoeff ∈
      (Ideal.span (Set.range (fun i => perturbEquation (G i) (ℓ i))) ⊔
        Ideal.span {(X : Polynomial R)}).minimalPrimes := by
  let f : Polynomial R →+* R := constantCoeff
  let I := Ideal.span (Set.range (fun i => perturbEquation (G i) (ℓ i)))
  have surj : Function.Surjective f := constantCoeff_surjective
  have : m.IsPrime := isolated.isPrime
  have him : I.map f = Ideal.span (Set.range G) := by
    rw [Ideal.map_span, ← Set.range_comp]
    congr 2
    funext i
    simp [f, perturbEquation]
  have hker : RingHom.ker f = Ideal.span {X} := ker_constantCoeff
  refine ⟨⟨Ideal.comap_isPrime f m, sup_le (Ideal.map_le_iff_le_comap.mp ?_) ?_⟩, ?_⟩
  · exact him ▸ isolated.le
  · rw [← hker]
    exact Ideal.comap_mono bot_le
  · intro Q hQ hQm
    have : Q.IsPrime := hQ.1
    have hkQ : RingHom.ker f ≤ Q := hker ▸ le_sup_right.trans hQ.2
    have hQim := Ideal.map_isPrime_of_surjective surj hkQ
    have hsub : Ideal.span (Set.range G) ≤ Q.map f := him ▸ Ideal.map_mono (le_sup_left.trans hQ.2)
    have hlim : Q.map f ≤ m := Ideal.map_le_iff_le_comap.mpr hQm
    have hinv := Ideal.comap_mono (f := f) (isolated.2 ⟨hQim, hsub⟩ hlim)
    rwa [Ideal.comap_map_of_surjective f surj, ← RingHom.ker_eq_comap_bot,
      sup_eq_left.mpr hkQ] at hinv

/-- With one equation per dimension, every choice of affine perturbations has
a dominant irreducible curve through the specified isolated zero. -/
theorem deformation_curve {E A : Type*} [Field E] [CommRing A] [Algebra E A]
    [Algebra.FiniteType E A] {d : ℕ} (G ℓ : Fin d → A) (m : Ideal A) [m.IsMaximal]
    (height : m.height = d) (isolated : m ∈ (Ideal.span (Set.range G)).minimalPrimes) :
    ∃ P ∈ (Ideal.span (Set.range (fun i => perturbEquation (G i) (ℓ i)))).minimalPrimes,
      P < m.comap constantCoeff ∧ ringKrullDim (Polynomial A ⧸ P) = 1 ∧
      Function.Injective (Polynomial.aeval (R := E) (Ideal.Quotient.mk P X)) := by
  classical
  let eqns := Finset.univ.image (fun i => perturbEquation (G i) (ℓ i))
  have he : (eqns : Set (Polynomial A)) = Set.range (fun i => perturbEquation (G i) (ℓ i)) := by
    simp [eqns]
  let M := m.comap (constantCoeff : Polynomial A →+* A)
  have : M.IsMaximal := Ideal.comap_isMaximal_of_surjective constantCoeff constantCoeff_surjective
  have : M.LiesOver m := ⟨by ext x; change x ∈ m ↔ constantCoeff (C x) ∈ m; simp⟩
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing E A
  have : Algebra.FiniteType E (Polynomial A) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have hheight : (eqns.card : ℕ∞) < M.height := by
    rw [Polynomial.height_eq_height_add_one m M, height]
    have hcount : eqns.card ≤ d := (Finset.card_image_le).trans_eq (Fintype.card_fin d)
    exact_mod_cast Nat.lt_succ_of_le hcount
  obtain ⟨P, hP, hM, hd, hdom⟩ := Branch.exists_affine_curve (K := E) eqns X M
    (he ▸ isolated_special_fiber (ℓ := ℓ) isolated) hheight
  exact ⟨P, he ▸ hP, hM, hd, hdom⟩

end Decision

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchJacobianGeneric
section


/-! # Generic nonvanishing of the cleared Jacobian equation

Pass from the constant field to its rational function field in the deformation
parameter. Specializing only the chart coordinates at a point off the denominator
leaves the monic determinant pencil. Thus the polynomial exceptional function used
in §9.2 is nonzero over the generic parameter field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial
open scoped Matrix

variable {K T ι : Type*} [Field K] [Field T] [Algebra K T]
variable [Fintype ι] [DecidableEq ι]

omit [Algebra K T] in
private theorem map_rationalJacobianAt (inc : K →+* T) (z : ι → K) (den : MvPolynomial ι K)
    (num : ι → MvPolynomial ι K) :
    inc.mapMatrix (rationalJacobianAt z den num) =
      rationalJacobianAt (inc ∘ z) (map inc den) (fun i => map inc (num i)) := by
  ext i j
  change inc (_ / _) = _ / _
  simp only [map_div₀, map_sub, map_mul, map_pow, aeval_eq_eval, map_eval, pderiv_map]

omit [Algebra K T] in
/-- The monic determinant pencil remains nonzero after an injective evaluation of the parameter ring. -/
theorem determinant_generic_scalar (inc : K →+* T) (lift : Polynomial K →+* T)
    (hi : Function.Injective lift) (hc : ∀ k, lift (Polynomial.C k) = inc k) (A : Matrix ι ι K) :
    (Matrix.scalar ι (lift Polynomial.X) + inc.mapMatrix A).det ≠ 0 := by
  have he : lift.mapMatrix (Matrix.scalar ι Polynomial.X +
      (Polynomial.C : K →+* Polynomial K).mapMatrix A) =
      Matrix.scalar ι (lift Polynomial.X) + inc.mapMatrix A := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.scalar, hc]
    · simp [Matrix.scalar, hij, hc]
  rw [← he, ← RingHom.map_det]
  exact (map_ne_zero_iff lift hi).mpr (determinant_generic_ne_zero A)

/-- Over the rational deformation-parameter field the cleared Jacobian determinant is a
nonzero formal polynomial, for every square rational system with nonzero denominator. -/
theorem generic_jacobianNumerator_ne_zero [Infinite K] [Algebra (Polynomial K) T]
    [IsScalarTower K (Polynomial K) T] [IsFractionRing (Polynomial K) T]
    (den : MvPolynomial ι K) (num : ι → MvPolynomial ι K) (hd : den ≠ 0) :
    (jacobianNumerator (algebraMap (Polynomial K) T Polynomial.X)
      (map (algebraMap K T) den) (fun i => map (algebraMap K T) (num i))).det ≠ 0 := by
  have hz : ∃ z : ι → K, eval z den ≠ 0 := by
    by_contra! h
    exact hd (MvPolynomial.funext fun z => by simpa using h z)
  obtain ⟨z, hz⟩ := hz
  let inc := algebraMap K T
  let lift := algebraMap (Polynomial K) T
  have hd' : aeval (inc ∘ z) (map inc den) ≠ 0 := by
    rw [aeval_eq_eval, ← map_eval]
    exact (map_ne_zero_iff inc inc.injective).mpr hz
  have hc (a : K) : lift (Polynomial.C a) = inc a :=
    (IsScalarTower.algebraMap_apply K (Polynomial K) T a).symm
  have hdet := determinant_generic_scalar inc lift (IsFractionRing.injective _ _) hc
    (rationalJacobianAt z den num)
  rw [map_rationalJacobianAt inc z den num] at hdet
  intro he
  have hh := aeval_jacobianNumerator_det (inc ∘ z) (lift Polynomial.X) (map inc den)
    (fun i => map inc (num i)) hd'
  rw [he, map_zero] at hh
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hd')) hdet hh.symm

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.MacaulayRelations
section


/-!
# Linear relations in the reduced slice algebra

Appendix D.1 descends a bounded coefficient row test to the field of definition.
A power of the cardinality of this finite field acts linearly on polynomials.
Thus a relation among polynomial values on the slice becomes a relation among
the powered coefficient rows modulo the Macaulay row space.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Membership of a row over the base field descends through any field extension.
Apply a base-linear retraction of the scalar inclusion to the coefficient equations. -/
theorem rowSpan_descent {I J : Type*} [Fintype I] (M : Matrix I J K) (v : J → K)
    (hv : (fun j ↦ algebraMap K E (v j)) ∈
      Submodule.span E (Set.range (M.map (algebraMap K E)).row)) :
    v ∈ Submodule.span K (Set.range M.row) := by
  let φ := Algebra.linearMap K E
  obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K E).injective)
  have hfix (k : K) : ψ (algebraMap K E k) = k := DFunLike.congr_fun hψ k
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hv
  refine (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨fun i ↦ ψ (c i), ?_⟩
  ext j
  have hj : ∑ i, (M i j) • c i = algebraMap K E (v j) := by
    simpa [Algebra.smul_def, mul_comm, Matrix.row, Matrix.map_apply,
      Finset.sum_apply] using congrFun hc j
  simpa [Finset.sum_apply, mul_comm, Matrix.row, hfix] using congrArg ψ hj

variable {t : ℕ} {ι : Type*} [Fintype ι]

/-- The bounded Rabinowitsch certificate may have coefficients in an extension field,
even though the matrix and the tested row are over the base field. -/
theorem coefficientRow_pow_mem_of_extension (F : ι → MvPolynomial (Fin t) K)
    {f : MvPolynomial (Fin t) K} (A : ι → MvPolynomial (Fin (t + 1)) E)
    (B : MvPolynomial (Fin (t + 1)) E) {H P R₀ d : ℕ} (hHP : H ≤ P) (hP : P ≠ 0)
    (hA : ∀ i, (A i).totalDegree ≤ H) (hf : f.totalDegree ≤ R₀)
    (hcert : let φ := algebraMap K E
      (∑ i, A i * rename Fin.succ (map φ (F i))) + B * (1 - X 0 * rename Fin.succ (map φ f)) = 1) :
    coefficientRow (H + P * R₀ + d) (f ^ P) ∈ Submodule.span K
      (Set.range (macaulayMatrix F (H + P * R₀) (H + P * R₀ + d)).row) := by
  let φ := algebraMap K E
  have hf' : (map φ f).totalDegree ≤ R₀ := by
    simpa only [totalDegree, support_map_of_injective f φ.injective] using hf
  have he := coefficientRow_pow_mem (fun i ↦ map φ (F i)) A B hHP hP hA hf' hcert (d := d)
  apply rowSpan_descent (E := E)
  have hm (L D : ℕ) : macaulayMatrix (fun i ↦ map φ (F i)) L D = (macaulayMatrix F L D).map φ := by
    ext ⟨i, a⟩ j
    change (monomial a.val 1 * map φ (F i)).coeff j.val = φ ((monomial a.val 1 * F i).coeff j.val)
    rw [← coeff_map, map_mul, map_monomial, φ.map_one]
  rw [hm] at he
  convert he using 1
  ext j
  change φ ((f ^ P).coeff j.val) = ((map φ f) ^ P).coeff j.val
  rw [← map_pow, coeff_map]

/-- A uniform weak Nullstellensatz certificate bound for systems of degree at most
`D` in `n` variables. The extra equation in the Rabinowitsch system has index `none`. -/
def WeakCertificateBound (E I : Type*) [Field E] [Fintype I] (n D H : ℕ) : Prop :=
  ∀ G : I → MvPolynomial (Fin n) E, (∀ i, (G i).totalDegree ≤ D) →
    (¬∃ x : Fin n → E, ∀ i, eval x (G i) = 0) →
    ∃ A : I → MvPolynomial (Fin n) E, (∀ i, (A i).totalDegree ≤ H) ∧ ∑ i, A i * G i = 1

/-- The two directions of the D.1 row-space criterion. The forward direction takes
the uniform degree bound from the effective weak Nullstellensatz as a hypothesis. -/
theorem row_test_of_weakCertificateBound (F : ι → MvPolynomial (Fin t) K)
    (f : MvPolynomial (Fin t) K) {H P R₀ d : ℕ} (hHP : H ≤ P) (hP : P ≠ 0)
    (hF : ∀ i, (F i).totalDegree ≤ d) (hf : f.totalDegree ≤ R₀)
    (bound : WeakCertificateBound E (Option ι) (t + 1) (max d (R₀ + 1)) H) :
    (∀ x : Fin t → E, (∀ i, aeval x (F i) = 0) → aeval x f = 0) ↔
      coefficientRow (H + P * R₀ + d) (f ^ P) ∈ Submodule.span K
        (Set.range (macaulayMatrix F (H + P * R₀) (H + P * R₀ + d)).row) := by
  constructor
  · intro hvan
    let φ := algebraMap K E
    let lift (p : MvPolynomial (Fin t) K) := rename Fin.succ (map φ p)
    have hlift (p : MvPolynomial (Fin t) K) : (lift p).totalDegree ≤ p.totalDegree := by
      simpa only [totalDegree, support_map_of_injective p φ.injective] using
        totalDegree_rename_le Fin.succ (map φ p)
    let G : Option ι → MvPolynomial (Fin (t + 1)) E
      | some i => lift (F i)
      | none => 1 - X 0 * lift f
    have hdeg (i : Option ι) : (G i).totalDegree ≤ max d (R₀ + 1) := by
      cases i with
      | some i => exact ((hlift _).trans (hF i)).trans (le_max_left _ _)
      | none =>
        apply le_trans _ (le_max_right _ _)
        apply (mem_restrictTotalDegree ..).mp
        apply Submodule.sub_mem
        · exact (mem_restrictTotalDegree ..).mpr (by simp)
        · apply (mem_restrictTotalDegree ..).mpr
          apply (totalDegree_mul _ _).trans
          rw [totalDegree_X, add_comm]
          exact Nat.add_le_add_right ((hlift _).trans hf) _
    have hno : ¬∃ z : Fin (t + 1) → E, ∀ i, eval z (G i) = 0 := by
      rintro ⟨z, hz⟩
      have he (p : MvPolynomial (Fin t) K) : eval z (lift p) = aeval (z ∘ Fin.succ) p := by
        simp only [lift, eval_rename, eval_map, aeval_def, φ]
      have hzero := hvan (z ∘ Fin.succ) (fun i ↦ (he _).symm.trans (hz (some i)))
      have hbad := hz none
      change eval z (1 - X 0 * lift f) = 0 at hbad
      simp [map_sub, map_mul, he, hzero] at hbad
    obtain ⟨A, hA, ha⟩ := bound G hdeg hno
    apply coefficientRow_pow_mem_of_extension F (fun i ↦ A (some i)) (A none)
      hHP hP (fun i ↦ hA (some i)) hf
    simpa only [Fintype.sum_option, G, lift, add_comm] using ha
  · intro hrow x hx
    have hdeg := (totalDegree_pow f P).trans (Nat.mul_le_mul_left _ hf)
    have he := aeval_eq_zero_of_row_mem F hF (f ^ P) (by omega) hrow x hx
    rw [map_pow] at he
    exact (pow_eq_zero_iff hP).mp he

/-- A power of the field cardinality distributes over linear combinations and fixes
their coefficients. -/
theorem linearCombination_pow_card [Fintype K] (s : ℕ) (c : ι → K)
    (p : ι → MvPolynomial (Fin t) K) :
    (∑ i, c i • p i) ^ (Fintype.card K ^ s) = ∑ i, c i • (p i ^ (Fintype.card K ^ s)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, pow_mul, ih]
    let φ := FiniteField.frobeniusAlgHom K (MvPolynomial (Fin t) K)
    change φ (∑ i, c i • _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    exact congrArg (c i • ·) (pow_mul (p i) (Fintype.card K ^ s) (Fintype.card K)).symm

/-- Coefficient rows commute with the base-linear Frobenius relation. -/
theorem poweredRows_sum [Fintype K] (s D : ℕ) (c : ι → K)
    (p : ι → MvPolynomial (Fin t) K) :
    coefficientRow D ((∑ i, c i • p i) ^ (Fintype.card K ^ s)) =
      ∑ i, c i • coefficientRow D (p i ^ (Fintype.card K ^ s)) := by
  simp [linearCombination_pow_card, map_sum]

/-- The value relation for a list of queried polynomials is exactly the corresponding
linear relation on their powered rows modulo the Macaulay row space. In particular
this applies to the monomial lists used in the prefix-rank and coordinate tests. -/
theorem poweredRows_relation_iff [Fintype K] {J : Type*} [Fintype J]
    (F : ι → MvPolynomial (Fin t) K) (p : J → MvPolynomial (Fin t) K) (c : J → K)
    {H s R₀ d : ℕ} (hHP : H ≤ Fintype.card K ^ s) (hF : ∀ i, (F i).totalDegree ≤ d)
    (hp : ∀ j, (p j).totalDegree ≤ R₀)
    (bound : WeakCertificateBound E (Option ι) (t + 1) (max d (R₀ + 1)) H) :
    let P := Fintype.card K ^ s
    let L := H + P * R₀
    (∀ x : Fin t → E, (∀ i, aeval x (F i) = 0) → ∑ j, c j • aeval x (p j) = 0) ↔
      ∑ j, c j • coefficientRow (L + d) (p j ^ P) ∈ Submodule.span K
        (Set.range (macaulayMatrix F L (L + d)).row) := by
  dsimp only
  have hdeg : (∑ j, c j • p j).totalDegree ≤ R₀ := totalDegree_finsetSum_le
    fun j _ ↦ (totalDegree_smul_le _ _).trans (hp j)
  simpa only [map_sum, map_smul, poweredRows_sum] using
    row_test_of_weakCertificateBound F (∑ j, c j • p j) hHP
      (pow_ne_zero _ Fintype.card_pos.ne') hF hdeg bound

end RadicalCertificate

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchDegreeRational
section


/-! # Bounded relations for rational parameter functions

In §9.2 the coordinates of the deformed map and its exceptional locus are rational
in the affine parameters with a common denominator. Adjoining one independent scale
makes their numerators and denominator a polynomial cone. Perron's degree bound for
this cone descends to the rational functions by choosing a nonzero scalar slice on
which the relation is still a nonzero polynomial.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {K L : Type*} [Field K] [Infinite K] [Field L] [Algebra K L] {m d : ℕ}

/-- A rational parametrization in `m` variables with `m+1` output coordinates satisfies
a nonzero relation of singly exponential degree. The parameters may be evaluated in any
extension field where the common denominator is nonzero. -/
theorem rational_perron_relation (x : Fin m → L) (g : Fin (m+1) → L)
    (den : MvPolynomial (Fin m) K) (num : Fin (m+1) → MvPolynomial (Fin m) K)
    (hden : aeval x den ≠ 0) (hd : den.totalDegree ≤ d) (hn : ∀ i, (num i).totalDegree ≤ d)
    (hfrac : ∀ i, g i * aeval x den = aeval x (num i)) :
    ∃ P : MvPolynomial (Fin (m+1)) K, P ≠ 0 ∧
      P.totalDegree ≤ perronSimplexBound (m+1) (d+1) ∧ aeval g P = 0 := by
  classical
  let scale (p : MvPolynomial (Fin m) K) : MvPolynomial (Fin (m+1)) K :=
    X 0 * rename Fin.succ p
  let cone : Fin ((m+1)+1) → MvPolynomial (Fin (m+1)) K := Fin.cons (scale den) (scale ∘ num)
  have hdeg (p : MvPolynomial (Fin m) K) (hp : p.totalDegree ≤ d) : (scale p).totalDegree ≤ d+1 := by
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X, Nat.add_comm]
    exact Nat.add_le_add_right ((totalDegree_rename_le Fin.succ p).trans hp) 1
  obtain ⟨W, hW, hWd, hWzero⟩ := perron_relation cone
    (fun i => Fin.cases (hdeg den hd) (fun j => hdeg (num j) (hn j)) i)
  have hpoint : ∃ y : Fin ((m+1)+1) → K, eval y (W * X 0) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hW (X_ne_zero 0) (MvPolynomial.funext fun y => by simpa using h y)
  obtain ⟨y, hy⟩ := hpoint
  rw [map_mul, eval_X, mul_ne_zero_iff] at hy
  let k := y 0
  let slice : Fin ((m+1)+1) → MvPolynomial (Fin (m+1)) K :=
    Fin.cons (C k) (fun i => C k * X i)
  let P := aeval slice W
  have hval : aeval (fun i : Fin (m+1) => y i.succ / k) P = eval y W := by
    let ev := aeval (R := K) (fun i : Fin (m+1) => y i.succ / k)
    have he : (fun i => ev (slice i)) = y := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [ev, slice, k]
      · simp [ev, slice, k, mul_comm (y 0), hy.2]
    change ev (aeval slice W) = _
    rw [← AlgHom.comp_apply, comp_aeval, he, aeval_eq_eval]
  have hP : P ≠ 0 := by
    intro h
    exact hy.1 (by rwa [h, map_zero, eq_comm] at hval)
  have hPd : P.totalDegree ≤ W.totalDegree := by
    have hs (i) : (slice i).totalDegree ≤ 1 := by
      refine Fin.cases (by simp [slice]) (fun j => ?_) i
      exact (totalDegree_mul ..).trans (by simp)
    simpa [P] using substitute_degree slice hs W
  let k' := algebraMap K L k
  let arg : Fin (m+1) → L := Fin.cons (k' / aeval x den) x
  have hscale (p : MvPolynomial (Fin m) K) :
      aeval arg (scale p) = k' / aeval x den * aeval x p := by
    simp only [scale, map_mul, aeval_X, aeval_rename]
    rfl
  have hs (i : Fin ((m+1)+1)) : aeval g (slice i) = aeval arg (cone i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [slice, cone, hscale, k', hden]
    · simp only [slice, cone, Fin.cons_succ, map_mul, aeval_C, aeval_X, Function.comp_apply,
        hscale, ← hfrac]
      field_simp [hden]
      exact mul_comm _ _
  refine ⟨P, hP, hPd.trans hWd, ?_⟩
  change aeval g (aeval slice W) = 0
  rw [← AlgHom.comp_apply, comp_aeval, funext hs, ← comp_aeval, AlgHom.comp_apply, hWzero, map_zero]

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0145
section


-- SOURCE OAI.Computability.BorderVNP.CrossingIntegral
section
/-!
# The two-wire identity with integral coefficients

Section 4.1 of *An explicit VNP family requires superpolynomial border circuit size over every
field* uses a wire carrying a subset of the modes, together with a wire carrying an element of
`Fin q`. The paper's energy is half the integer `doubledEnergy`. The shared index is a pair
consisting of a mode and an actual occupation state, which can serve as the state wire for
the next application of the identity.

The homogeneous dual family and marked-mode identity come from Kirill Khoruzhii's Lemmata entry
[Crossing Decomposition for Subquadratic Noncommutative Circuits](https://github.com/ZIB-IOL/lemmata/blob/a2dd430f283febd755a6ee6932d0b0fdabfb330c/docs/crossing-decomposition/index.md),
licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open Lemmata.FockCircuits.CrossingCircuit Lemmata.FockCircuits.Families
open VPVNP.Crossing (cutoffCount IntegralCrossing integralCrossing_of_factors)
open scoped BigOperators

/-- A subset of modes of energy at most `E`, in the manuscript's half-integral units. -/
abbrev EnergyState (E : ℕ) := ↥(fullCutoff E)

/-- Conversion between the cutoffs used by the two papers. -/
theorem energyState_card (E : ℕ) : Fintype.card (EnergyState E) = cutoffCount (2 * E) :=
  (Fintype.card_coe _).trans (card_fullCutoff_eq_sum E)

/-- The wire labels are represented by distinct states of the same positive energy. One
choice works for every incoming state energy bound `E`. -/
structure WireStates (H q : ℕ) where
  /-- Twice the common energy of the states, also the number of mode labels. -/
  weight : ℕ
  /-- Positivity excludes the vacuum slice. -/
  positive : 0 < weight
  /-- The number of modes is at most `2H`. -/
  weight_le : weight ≤ 2 * H
  /-- Distinct wire labels select distinct occupation states. -/
  states : Fin q ↪ EnergyState H
  /-- All chosen states belong to the indicated homogeneous slice. -/
  energy_eq : ∀ i, doubledEnergy (states i).val = weight

/-- Pigeonholing the nonvacuum states into positive half-integral energy levels yields the
choice of states used by the crossing. -/
theorem exists_wireStates (H q : ℕ) (hH : 0 < H) (hcap : 2 * H * q < cutoffCount (2 * H)) :
    Nonempty (WireStates H q) := by
  have hcount : stateCount H = cutoffCount (2 * H) := card_fullCutoff_eq_sum H
  obtain ⟨W, S, hW, hWH, hcard, hS⟩ := exists_homogeneous_family H q hH (by omega)
  let e := (Finset.equivFinOfCardEq hcard).symm
  let toState (s : ↥S) : EnergyState H :=
    ⟨s.val, mem_fullCutoff.mpr ((hS s.val s.property).le.trans hWH)⟩
  have inj : Function.Injective toState := fun _ _ h => Subtype.ext (congrArg (fun z : EnergyState H => z.val) h)
  exact ⟨⟨W, hW, hWH, e.toEmbedding.trans ⟨toState, inj⟩, fun i => hS _ (e i).property⟩⟩

namespace WireStates

variable {H q : ℕ} (w : WireStates H q) (E : ℕ)

/-- Regard the input labels as states in the common `E + H`-mode Fock space. -/
def labels : Fin q ↪ Index (E + H) :=
  w.states.trans (cutoffEmbedding (Nat.le_add_left H E))

abbrev action : EnergyState E ↪ Index (E + H) := cutoffEmbedding (Nat.le_add_right E H)
abbrev middle : EnergyState (E + H) ↪ Index (E + H) := cutoffEmbedding le_rfl

/-- Coefficients for the two cuts. Each entry is an integral fermionic mode matrix entry.
The reverse-cut sign is included in its left factor. -/
noncomputable def factors (reverse left : Bool) :
    Fin w.weight × EnergyState (E + H) → Fin q → EnergyState E → ℤ :=
  match reverse, left with
  | false, true => coefficientA ℤ (dualFamily ℤ (w.labels E)) (action E) (middle (E := E))
  | false, false => coefficientB ℤ (bareFamily ℤ (w.labels E)) (action E) (middle (E := E))
  | true, true => fun s i I => -sigma w.weight *
      coefficientC ℤ (dualFamily ℤ (w.labels E)) (action E) (middle (E := E)) s i I
  | true, false => coefficientD ℤ (bareFamily ℤ (w.labels E)) (action E) (middle (E := E))

/-- Lemma 4.1 on actual occupation states. Both matrix products in (A.2) have the same
intermediate cutoff. The second product reverses the assignments of the two endpoint states. -/
theorem coefficient_identity (i j : Fin q) (I J : EnergyState E) :
    (∑ k, w.factors E false true k i I * w.factors E false false k j J) +
      (∑ k, w.factors E true true k i J * w.factors E true false k j I) =
      (if i = j then 1 else 0) * (if I = J then 1 else 0) := by
  have h := family_coefficient_identity ℤ (w.labels E) (action E) (middle (E := E)) w.positive
    w.energy_eq (cutoffEmbedding_energy _) (cutoffEmbedding_covers _) (by have := w.weight_le; omega)
    i j I J
  simp only [Int.cast_id] at h
  simp only [factors, mul_assoc, ← Finset.mul_sum]
  rw [neg_mul, ← sub_eq_add_neg, h]
  split_ifs <;> simp

end WireStates

/-- Numbered-wire form of the integral crossing in Section 4.1, ready for iteration.
There are `2H` mode labels after padding and `Q(E+H)` intermediate states on each cut. -/
theorem integralCrossing (H E q : ℕ) (hH : 0 < H) (hcap : 2 * H * q < cutoffCount (2 * H)) :
    Nonempty (IntegralCrossing q (cutoffCount (2 * E))
      ((2 * H) * cutoffCount (2 * (E + H))) ((2 * H) * cutoffCount (2 * (E + H)))) := by
  obtain ⟨w⟩ := exists_wireStates H q hH hcap
  have hcard : Fintype.card (Fin w.weight × EnergyState (E + H)) ≤
      2 * H * cutoffCount (2 * (E + H)) := by
    rw [Fintype.card_prod, Fintype.card_fin, energyState_card]
    exact Nat.mul_le_mul_right _ w.weight_le
  exact integralCrossing_of_factors (Fintype.card_fin q) (energyState_card E) hcard hcard
    (w.factors E false true) (w.factors E false false)
    (w.factors E true true) (w.factors E true false) (w.coefficient_identity E)

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingStateIndex
section
/-!
# Indexing the shared occupation state

Section 4.2 numbers the subsets of odd mode weights below a budget. The numbering puts subsets
which omit the largest available mode first. Both directions use the include-or-exclude counts
computed by dynamic programming. `row` stores its counts in an array-backed `Vector`. A call
at `k` modes and budget `b` constructs `k + 1` rows of `b + 1` cells. Each cell needs at most
`k + 1` bits. Ranking or unranking makes at most one such call at each available mode.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.StateIndex

open Lemmata.FockCircuits
open VPVNP.Crossing (cutoffCount)

/-- The include-or-exclude specification. -/
private def completions : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, b => completions k b + if 2 * k + 1 ≤ b then completions k (b - (2 * k + 1)) else 0

/-- Counts at all residual budgets up to `B`, after processing modes below `k`. -/
def row (B : ℕ) : ℕ → Vector ℕ (B + 1)
  | 0 => Vector.replicate (B + 1) 1
  | k + 1 =>
    let prev := row B k
    Vector.ofFn fun b => prev[b.val] + if 2 * k + 1 ≤ b.val then
      prev[b.val - (2 * k + 1)]'(by omega) else 0

private theorem row_eq (B k : ℕ) (b : Fin (B + 1)) : (row B k)[b.val] = completions k b.val := by
  induction k generalizing b with
  | zero => simp [row, completions]
  | succ k ih =>
    rw [row, Vector.getElem_ofFn, completions, ih b]
    split_ifs with hb
    · exact congrArg (completions k b.val + ·) (ih ⟨_, by omega⟩)
    · rfl

/-- Number of subsets available at one residual budget, computed by tabulating rows. -/
def count (k b : ℕ) : ℕ := (row b k)[b]

private theorem count_eq (k b : ℕ) : count k b = completions k b := row_eq b k ⟨b, by omega⟩

private theorem count_zero (b : ℕ) : count 0 b = 1 := by rw [count_eq]; rfl

private theorem count_succ (k b : ℕ) : count (k + 1) b = count k b +
    if 2 * k + 1 ≤ b then count k (b - (2 * k + 1)) else 0 := by
  simp only [count_eq, completions]

/-- The count in a cell fits in at most `k + 1` binary digits. -/
theorem count_bound (k b : ℕ) : count k b ≤ 2 ^ k := by
  induction k generalizing b with
  | zero => rw [count_zero, pow_zero]
  | succ k ih =>
    rw [count_succ, pow_succ, Nat.mul_two]
    apply Nat.add_le_add (ih _) _
    split_ifs <;> first | exact ih _ | exact Nat.zero_le _

/-- Rank of a subset among the admissible subsets of the first `k` modes. -/
def rank : ℕ → ℕ → Finset ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, b, S =>
    if k ∈ S then count k b + rank k (b - (2 * k + 1)) (S.erase k) else rank k b S

/-- Decode a rank by testing each mode against the size of the branch which omits it. -/
def unrank : ℕ → ℕ → ℕ → Finset ℕ
  | 0, _, _ => ∅
  | k + 1, b, r =>
    let skip := count k b
    if r < skip then unrank k b r else insert k (unrank k (b - (2 * k + 1)) (r - skip))

def Admissible (k b : ℕ) (S : Finset ℕ) := S ⊆ Finset.range k ∧ doubledEnergy S ≤ b

private theorem pivot_absent {k b : ℕ} {S : Finset ℕ} (h : Admissible k b S) : k ∉ S :=
  fun hmem => Nat.lt_irrefl _ (Finset.mem_range.mp (h.1 hmem))

private theorem admissible_insert {k b : ℕ} {S : Finset ℕ}
    (hb : 2 * k + 1 ≤ b) (h : Admissible k (b - (2 * k + 1)) S) : Admissible (k+1) b (insert k S) := by
  constructor
  · rw [Finset.range_add_one]
    exact Finset.insert_subset_insert _ h.1
  · have he : doubledEnergy (insert k S) = 2*k+1 + doubledEnergy S :=
      Finset.sum_insert (pivot_absent h)
    have := h.2
    omega

private theorem admissible_erase {k b : ℕ} {S : Finset ℕ} (h : Admissible (k+1) b S) (hk : k ∈ S) :
    2 * k + 1 ≤ b ∧ Admissible k (b - (2 * k + 1)) (S.erase k) := by
  have he : doubledEnergy (S.erase k) + (2 * k + 1) = doubledEnergy S := S.sum_erase_add _ hk
  have := h.2
  refine ⟨by omega, ?_, by omega⟩
  intro i hi
  obtain ⟨hi', hiS⟩ := Finset.mem_erase.mp hi
  have := Finset.mem_range.mp (h.1 hiS)
  exact Finset.mem_range.mpr (by omega)

theorem unrank_spec (k b r : ℕ) (hr : r < count k b) :
    Admissible k b (unrank k b r) ∧ rank k b (unrank k b r) = r := by
  induction k generalizing b r with
  | zero =>
    rw [count_zero] at hr
    simp [Admissible, unrank, rank, doubledEnergy, show r = 0 by omega]
  | succ k ih =>
    rw [unrank]
    by_cases hskip : r < count k b
    · rw [ite_eq_left hskip]
      obtain ⟨h, he⟩ := ih b r hskip
      exact ⟨⟨h.1.trans (Finset.range_mono (by omega)), h.2⟩, by rw [rank, ite_eq_right (pivot_absent h), he]⟩
    · rw [ite_eq_right hskip]
      rw [count_succ] at hr
      have hb : 2 * k + 1 ≤ b := by
        by_contra h
        rw [ite_eq_right h] at hr
        omega
      rw [ite_eq_left hb] at hr
      obtain ⟨h, he⟩ := ih (b - (2 * k + 1)) (r - count k b) (by omega)
      refine ⟨admissible_insert hb h, ?_⟩
      rw [rank, ite_eq_left (Finset.mem_insert_self _ _), Finset.erase_insert (pivot_absent h), he]
      omega

theorem rank_spec (k b : ℕ) (S : Finset ℕ) (h : Admissible k b S) :
    rank k b S < count k b ∧ unrank k b (rank k b S) = S := by
  induction k generalizing b S with
  | zero =>
    have hS : S = ∅ := Finset.subset_empty.mp h.1
    simp [rank, unrank, count_zero, hS]
  | succ k ih =>
    rw [rank, count_succ]
    by_cases hk : k ∈ S
    · rw [ite_eq_left hk]
      obtain ⟨hb, h'⟩ := admissible_erase h hk
      obtain ⟨hlt, he⟩ := ih _ _ h'
      rw [ite_eq_left hb]
      exact ⟨by omega, by simp [unrank, he, Finset.insert_erase hk]⟩
    · rw [ite_eq_right hk]
      have hs := h.1
      rw [Finset.range_add_one, Finset.subset_insert_iff_of_notMem hk] at hs
      obtain ⟨hlt, he⟩ := ih b S ⟨hs, h.2⟩
      exact ⟨by omega, by simp [unrank, hlt, he]⟩

theorem state_admissible {E : ℕ} (S : EnergyState E) : Admissible E (2*E) S.val :=
  ⟨Finset.mem_powerset.mp (CrossingCircuit.cutoffEmbedding (E := E) le_rfl S).property,
    mem_fullCutoff.mp S.property⟩

def stateEquiv (E : ℕ) : EnergyState E ≃ Fin (count E (2*E)) where
  toFun S := ⟨rank E (2*E) S.val, (rank_spec _ _ _ (state_admissible S)).1⟩
  invFun r := ⟨unrank E (2*E) r.val, mem_fullCutoff.mpr (unrank_spec _ _ _ r.isLt).1.2⟩
  left_inv S := Subtype.ext (rank_spec _ _ _ (state_admissible S)).2
  right_inv r := Fin.ext (unrank_spec _ _ _ r.isLt).2

/-- The dynamic-programming count agrees with the number `Q(E)` in the crossing. -/
theorem count_eq_cutoff (E : ℕ) : count E (2*E) = cutoffCount (2*E) := by
  simpa only [Fintype.card_fin, energyState_card] using (Fintype.card_congr (stateEquiv E)).symm

/-- Executable rank/unrank equivalence for the final shared state wire. -/
def energyStateEquiv (E : ℕ) : EnergyState E ≃ Fin (cutoffCount (2*E)) :=
  (stateEquiv E).trans (finCongr (count_eq_cutoff E))

end Crossing.StateIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFusion
section
/-!
# Successively crossing a state wire with fresh equality wires

In §4.2 of *An explicit VNP family requires superpolynomial border circuit
size over every field*, each crossing keeps its orientation and its mode on
the cut. Only the occupation state changes. The two side tables below are
obtained by summing out the old state at each step.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP.Crossing

/-- A side receives exactly one terminal from each pair, selected by the
orientation of that crossing. Reversing the two inputs gives the other side. -/
def sideInputs {d q : ℕ} (bits : Fin d → Bool) (x y : Fin d → Fin q) :
    Fin d → Fin q := fun i => if bits i then x i else y i

def localLeft {q s M t : ℕ} (T : IntegralCrossing q s (M*t) (M*t))
    (b : Bool) (a : Fin q) (j : Fin M) (k : Fin t) (i : Fin s) : ℤ :=
  if b then T.leftPlus (finProdFinEquiv (j,k)) a i
  else T.rightMinus (finProdFinEquiv (j,k)) a i

def localRight {q s M t : ℕ} (T : IntegralCrossing q s (M*t) (M*t))
    (b : Bool) (a : Fin q) (j : Fin M) (k : Fin t) (i : Fin s) : ℤ :=
  if b then T.rightPlus (finProdFinEquiv (j,k)) a i
  else T.leftMinus (finProdFinEquiv (j,k)) a i

private theorem local_identity {q s M t : ℕ} (T : IntegralCrossing q s (M*t) (M*t))
    (x y : Fin q) (i h : Fin s) :
    ∑ b : Bool, ∑ j, ∑ k,
      localLeft T b (if b then x else y) j k i *
      localRight T b (if b then y else x) j k h =
      (if x = y then 1 else 0) * (if i = h then 1 else 0) := by
  have sums (f : Fin (M*t) → ℤ) :
      (∑ j, ∑ k, f (finProdFinEquiv (j,k))) = ∑ u, f u := by
    rw [← Fintype.sum_prod_type']
    exact finProdFinEquiv.sum_comp f
  rw [Fintype.sum_bool]
  simp only [localLeft, localRight, Bool.false_eq_true, ↓reduceIte]
  rw [show (∑ j, ∑ k, T.rightMinus (finProdFinEquiv (j,k)) y i *
    T.leftMinus (finProdFinEquiv (j,k)) x h) =
    ∑ k, T.leftMinus k x h * T.rightMinus k y i by
      simpa only [mul_comm] using sums (fun k => T.rightMinus k y i * T.leftMinus k x h)]
  exact congrArg (fun z => z + _) (sums (fun k => T.leftPlus k x i * T.rightPlus k y h))
    |>.trans (T.identity x y i h)

private theorem weight_contraction {q s M t : ℕ}
    (T : IntegralCrossing q s (M*t) (M*t)) (x y : Fin q) (a e : Fin s → ℤ) :
    ∑ b : Bool, ∑ j, ∑ k,
      (∑ i, a i * localLeft T b (if b then x else y) j k i) *
      (∑ h, e h * localRight T b (if b then y else x) j k h) =
      (if x = y then 1 else 0) * ∑ i, a i * e i := by
  let L b j k i := localLeft T b (if b then x else y) j k i
  let R b j k h := localRight T b (if b then y else x) j k h
  have commute {I J U V W : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V] [Fintype W]
      (f : I → J → U → V → W → ℤ) :
      (∑ i, ∑ j, ∑ u, ∑ v, ∑ w, f i j u v w) =
      ∑ v, ∑ w, ∑ i, ∑ j, ∑ u, f i j u v w := by
    simpa only [Fintype.sum_prod_type] using
      (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun (p : I × J × U) (z : V × W) => f p.1 p.2.1 p.2.2 z.1 z.2))
  change (∑ b, ∑ j, ∑ k, (∑ i, a i * L b j k i) * ∑ h, e h * R b j k h) = _
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [commute]
  have aux b j k i h : a i * L b j k i * (e h * R b j k h) =
      (a i * e h) * (L b j k i * R b j k h) := by ring
  simp_rw [aux, ← Finset.mul_sum]
  dsimp only [L,R]
  simp_rw [local_identity]
  by_cases h : x = y <;> simp [h, mul_ite]

/-- Left or right side of an iterated crossing, with all intermediate states
summed internally. The cut exposes one mode per step and one final state. -/
def fusedSide {q M : ℕ} {s : ℕ → ℕ}
    (steps : ∀ d, IntegralCrossing q (s d) (M * s (d+1)) (M * s (d+1)))
    (left : Bool) : (d : ℕ) → (Fin d → Bool) → (Fin d → Fin q) →
      (Fin d → Fin M) → Fin (s d) → ℤ
  | 0, _, _, _, _ => 1
  | d+1, b, x, j, k => ∑ i,
      fusedSide steps left d (Fin.tail b) (Fin.tail x) (Fin.tail j) i *
      (if left then localLeft else localRight) (steps d) (b 0) (x 0) (j 0) k i

private theorem sum_cons {A : Type} [Fintype A] {d : ℕ} (f : (Fin (d+1) → A) → ℤ) :
    (∑ w, f w) = ∑ w : Fin d → A, ∑ a, f (Fin.cons a w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => A)).sum_comp f, Fintype.sum_prod_type_right]
  rfl

/-- With the vacuum as initial state, the two side tables give an exact
integer decomposition of the product of all equality tensors. There are
`2^d` choices of sides and `M^d * s d` choices of the cut index. -/
theorem fusedSides_identity {q M : ℕ} {s : ℕ → ℕ} (vacuum : s 0 = 1)
    (steps : ∀ d, IntegralCrossing q (s d) (M * s (d+1)) (M * s (d+1)))
    (d : ℕ) (x y : Fin d → Fin q) :
    (∑ b, ∑ j, ∑ k, fusedSide steps true d b (sideInputs b x y) j k *
      fusedSide steps false d b (sideInputs b y x) j k) =
      ∏ i, if x i = y i then 1 else 0 := by
  induction d with
  | zero => simp [fusedSide, vacuum]
  | succ d ih =>
    rw [sum_cons, Fin.prod_univ_succ]
    simp_rw [sum_cons (A := Fin M)]
    have commute (f : Bool → (Fin d → Fin M) → ℤ) :
        (∑ b, ∑ j, f b j) = ∑ j, ∑ b, f b j := Finset.sum_comm
    simp_rw [commute]
    simp only [fusedSide, ↓reduceIte, Bool.false_eq_true, sideInputs,
      Fin.cons_zero, Fin.tail_def, Fin.cons_succ]
    simp_rw [weight_contraction]
    rw [← ih (fun i => x i.succ) (fun i => y i.succ), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    rfl

/-- The local factor at a single vertex on one side. In the reverse cut the
old left state is paired with the new right terminal. -/
def sideFactor {q s M t : ℕ} (T : IntegralCrossing q s (M*t) (M*t))
    (left b : Bool) (x : Fin q) (j : Fin M) (i : Fin s) (k : Fin t) : ℤ :=
  (if left then localLeft else localRight) T b x j k i

/-- Open the local contraction as a single guess of the intermediate states,
followed by a product of independent single-crossing factors. States are in
order of increasing energy budget. The corresponding terminal indices occur
in reverse order because a new pair is added at the head. -/
theorem fusedSide_paths {q M : ℕ} {s : ℕ → ℕ}
    (steps : ∀ t, IntegralCrossing q (s t) (M * s (t+1)) (M * s (t+1)))
    (left : Bool) (d : ℕ) (b : Fin d → Bool) (x : Fin d → Fin q) (j : Fin d → Fin M)
    (k : Fin (s d)) :
    fusedSide steps left d b x j k =
      ∑ z : (i : Fin d) → Fin (s i.val), ∏ i : Fin d,
        sideFactor (steps i.val) left (b i.rev) (x i.rev) (j i.rev)
          (z i) (Fin.snoc (α := fun i : Fin (d+1) => Fin (s i.val)) z k i.succ) := by
  induction d with
  | zero => simp [fusedSide]
  | succ d ih =>
    rw [fusedSide, ← (Fin.snocEquiv (fun i : Fin (d+1) => Fin (s i.val))).sum_comp,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro old _
    rw [ih, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.rev_last, Fin.succ_last, Fin.rev_castSucc, Fin.tail_def]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg (sideFactor (steps i.val) left (b i.rev.succ) (x i.rev.succ)
      (j i.rev.succ) (z i)) (Fin.snoc_castSucc (α := fun t : Fin (d+2) => Fin (s t.val)) k
        (fun t => Fin.snoc (α := fun t : Fin (d+1) => Fin (s t.val)) z old t) i.succ).symm

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionTables
section
/-!
# The integral side tables of the fused cut

Only the occupation-state numbering is supplied as an argument. A mode-state
pair, a sequence of modes, and the padded bridge word are all numbered by
mixed-radix arithmetic. Out-of-range mode or bridge codes give zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP.Crossing

/-- Numbering of the states at each integral energy cutoff. -/
abbrev StateNumbering := ∀ E : ℕ, Fin (stateCountAt E) ≃ EnergyState E

def extendByZero {r t : ℕ} (f : Fin r → ℤ) (k : Fin t) : ℤ :=
  if h : k.val < r then f ⟨k.val,h⟩ else 0

private theorem sum_extendByZero {r t : ℕ} (h : r ≤ t) (f g : Fin r → ℤ) :
    ∑ k : Fin t, extendByZero f k * extendByZero g k = ∑ k, f k * g k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_trunc (hf := fun k => by simp [extendByZero, Fin.natAdd])]
  simp [extendByZero]

/-- Section 4.1 coefficient with the `2H` mode padding and explicit
numbering of the state coordinates on the two adjacent cuts. -/
noncomputable def numberedFactor {H q : ℕ} (w : WireStates H q) (num : StateNumbering)
    (E : ℕ) (reverse left : Bool) (u : Fin ((2*H)*stateCountAt (E+H)))
    (x : Fin q) (i : Fin (stateCountAt E)) : ℤ :=
  let jk := finProdFinEquiv.symm u
  extendByZero (fun j => w.factors E reverse left (j, num _ jk.2) x (num E i)) jk.1

theorem numbered_contraction {H q : ℕ} (w : WireStates H q) (num : StateNumbering)
    (E : ℕ) (r : Bool) (x y : Fin q) (i h : Fin (stateCountAt E)) :
    (∑ u, numberedFactor w num E r true u x i * numberedFactor w num E r false u y h) =
    ∑ jk, w.factors E r true jk x (num E i) * w.factors E r false jk y (num E h) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  simp only [numberedFactor, Equiv.symm_apply_apply]
  simp_rw [sum_extendByZero w.weight_le]
  exact (num (E+H)).sum_comp (fun K => ∑ j,
    w.factors E r true (j,K) x (num E i) * w.factors E r false (j,K) y (num E h))

noncomputable def stepAt {H q : ℕ} (w : WireStates H q) (num : StateNumbering) (E : ℕ) :
    IntegralCrossing q (stateCountAt E) ((2*H)*stateCountAt (E+H)) ((2*H)*stateCountAt (E+H)) := by
  refine ⟨numberedFactor w num _ false true, numberedFactor w num _ false false,
    numberedFactor w num _ true true, numberedFactor w num _ true false, ?_⟩
  intro x y i h
  rw [numbered_contraction, numbered_contraction, w.coefficient_identity]
  simp

def transportStep {q s M t t' : ℕ} (h : t=t') (T : IntegralCrossing q s (M*t) (M*t)) :
    IntegralCrossing q s (M*t') (M*t') := h ▸ T

private theorem sideFactor_transport {q s M t t' : ℕ} (h : t=t') (T : IntegralCrossing q s (M*t) (M*t))
    (left b : Bool) (x : Fin q) (j : Fin M) (i : Fin s) (k : Fin t') :
    sideFactor (transportStep h T) left b x j i k = sideFactor T left b x j i (Fin.cast h.symm k) := by
  cases h
  rfl

/-- One numbered step uses the same wire-label slice at every incoming
energy. Its four arrays retain the actual coefficients from Appendix A. -/
noncomputable def numberedStep {H q : ℕ} (w : WireStates H q) (num : StateNumbering) (d : ℕ) :
    IntegralCrossing q (stateCountAt (d*H)) ((2*H)*stateCountAt ((d+1)*H))
      ((2*H)*stateCountAt ((d+1)*H)) :=
  transportStep (congrArg stateCountAt (Nat.succ_mul d H).symm) (stepAt w num (d*H))

/-- Numbered next state interpreted at the cutoff used by the operator. -/
def nextState (num : StateNumbering) (d H : ℕ) (k : Fin (stateCountAt ((d+1)*H))) :
    EnergyState (d*H+H) := num _ (Fin.cast (congrArg stateCountAt (Nat.succ_mul d H)) k)

/-- Each factor in the opened state-path expansion is exactly one of the
four signed coefficient tables, with zero at unused mode codes. -/
theorem sideFactor_numbered {H q : ℕ} (w : WireStates H q) (num : StateNumbering)
    (d : ℕ) (left b : Bool) (x : Fin q) (j : Fin (2*H))
    (i : Fin (stateCountAt (d*H))) (k : Fin (stateCountAt ((d+1)*H))) :
    sideFactor (numberedStep w num d) left b x j i k =
      if h : j.val < w.weight then w.factors (d*H) (!b) (if b then left else !left)
        (⟨j.val,h⟩, nextState num d H k) x (num _ i) else 0 := by
  rw [numberedStep, sideFactor_transport]
  cases left <;> cases b <;>
    change numberedFactor w num _ _ _ (finProdFinEquiv (j,_)) x i = _ <;>
    simp [numberedFactor, extendByZero, nextState]

def cutNumbering (d M s : ℕ) :
    (Fin d → Fin M) × Fin s ≃ Fin (M^d*s) :=
  (finFunctionFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

/-- The ceiling in the manuscript accommodates every mixed-radix bridge code. -/
theorem cut_capacity (m d : ℕ) (hm : 0 < m) :
    (2*leastEnergy m)^d * stateCountAt (d*leastEnergy m) ≤ (2^m)^(bridgePorts m d) := by
  let H := leastEnergy m
  have hH : (0:ℝ) < H := by exact_mod_cast (leastEnergy_spec m).1
  have hq : (0:ℝ) < stateCountAt (d*H) := by exact_mod_cast cutoffCount_pos _
  have h := Nat.le_ceil ((d * Real.logb 2 (2*(H:ℝ)) + Real.logb 2 (stateCountAt (d*H))) / m)
  have hlog : Real.logb 2 (((2*H)^d * stateCountAt (d*H) : ℕ):ℝ) ≤ (m * bridgePorts m d : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
      Real.logb_mul (by positivity) hq.ne', Real.logb_pow, Nat.cast_mul, mul_comm (m:ℝ)]
    exact (div_le_iff₀ (by exact_mod_cast hm)).mp h
  have hp : (0:ℝ) < (((2*H)^d * stateCountAt (d*H):ℕ):ℝ) := by push_cast; positivity
  have hc := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hp).mp hlog
  rw [Real.rpow_natCast] at hc
  rw [← pow_mul]
  exact_mod_cast hc

/-- The side tensor as a function of `d` terminal ports and `p₀` bridge ports.
The bridge word decodes to the old modes and final state, with unused words
sent to zero. -/
noncomputable def sideTable {m : ℕ} (w : WireStates (leastEnergy m) (2^m)) (num : StateNumbering)
    (left : Bool) (d : ℕ) (b : Fin d → Bool) (x : Fin d → Fin (2^m))
    (u : Fin (bridgePorts m d) → Fin (2^m)) : ℤ :=
  extendByZero (fun i =>
    let jk := (cutNumbering d (2*leastEnergy m) (stateCountAt (d*leastEnergy m))).symm i
    fusedSide (numberedStep w num) left d b x jk.1 jk.2) (finFunctionFinEquiv u)

/-- Section 4.2's antipodal tensor with the full cut padded to base-`2^m`
ports. Every one of the `2^d` summands uses the same port count. -/
theorem sideTable_identity {m : ℕ} (hm : 0 < m)
    (w : WireStates (leastEnergy m) (2^m)) (num : StateNumbering) (d : ℕ)
    (x y : Fin d → Fin (2^m)) :
    (∑ b, ∑ u, sideTable w num true d b (sideInputs b x y) u *
      sideTable w num false d b (sideInputs b y x) u) = ∏ i, if x i = y i then 1 else 0 := by
  have vacuum : stateCountAt (0 * leastEnergy m) = 1 := by
    simp [stateCountAt, cutoffCount, Lemmata.FockCircuits.partitionDimension_zero]
  rw [← fusedSides_identity vacuum (numberedStep w num)]
  apply Finset.sum_congr rfl
  intro b _
  simp only [sideTable]
  rw [finFunctionFinEquiv.sum_comp (fun i => _ * _), sum_extendByZero (cut_capacity m d hm)]
  rw [← (cutNumbering d (2*leastEnergy m) (stateCountAt (d*leastEnergy m))).sum_comp,
    Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]

end Crossing

end BorderVNP
end Computability
end OAI
end
end
end
