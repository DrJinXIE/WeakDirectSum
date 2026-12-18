module
-- Regrouped for the proof of MO-444412. See NOTICE and audit/.
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.List.MinMax
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Data.Int.ModEq
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.RingTheory.Teichmuller
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

-- ORIGINAL MODULE OAI.Fused.B0032
section


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalPaddingRank
section
/-! # Consecutive public cable intervals within each ordered label pair

Cables are numbered in their public order. A cable starts after the sum of
all earlier widths in its bin. The occupied positions are exactly the initial
interval of length equal to the bin's total width, including zero-width bins.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

variable {P : Type*} [DecidableEq P] {m : ℕ}

/-- Width contributed by a cable to a specified bin. -/
def binWidth (pair : Fin m → P) (width : Fin m → ℕ) (u : P) (e : Fin m) : ℕ :=
  if pair e = u then width e else 0

/-- Total live bit width in one ordered-label bin. -/
def load (pair : Fin m → P) (width : Fin m → ℕ) (u : P) : ℕ :=
  ∑ e, binWidth pair width u e

/-- Start of a cable's interval, summed in the original cable order. -/
def intervalStart (pair : Fin m → P) (width : Fin m → ℕ) (e : Fin m) : ℕ :=
  ∑ i : Fin e.val, binWidth pair width (pair e) (Fin.castLE e.isLt.le i)

theorem has_bin (pair : Fin m → P) (width : Fin m → ℕ) (u : P) (e : Fin m)
    (j : Fin (binWidth pair width u e)) : pair e = u := by
  by_contra h
  have hj := j.isLt
  simp [binWidth,h] at hj

def binEquiv (pair : Fin m → P) (width : Fin m → ℕ) :
    ((e : Fin m) × Fin (width e)) ≃ ((u : P) × (e : Fin m) × Fin (binWidth pair width u e)) where
  toFun x := ⟨pair x.1, x.1, ⟨x.2.val, by simp [binWidth]⟩⟩
  invFun x := ⟨x.2.1, ⟨x.2.2.val, by
    have he := has_bin pair width x.1 x.2.1 x.2.2
    simpa [binWidth, he] using x.2.2.isLt⟩⟩
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨u,e,j⟩
    obtain rfl := has_bin pair width u e j
    rfl

/-- Assign a live bit its bin and within-bin ordinal, bijectively. -/
def liveOrdinal (pair : Fin m → P) (width : Fin m → ℕ) :
    ((e : Fin m) × Fin (width e)) ≃ ((u : P) × Fin (load pair width u)) :=
  (binEquiv pair width).trans (Equiv.sigmaCongrRight fun _ => finSigmaFinEquiv)

/-- Embed the occupied prefix of each bin into its padded physical interval. -/
def slotEmbedding (pair : Fin m → P) (width : Fin m → ℕ) (blocks bc : ℕ)
    (hload : ∀ u, load pair width u ≤ blocks*bc) :
    ((e : Fin m) × Fin (width e)) ↪ P × Fin (blocks*bc) where
  toFun x := let y := liveOrdinal pair width x
             (y.1, Fin.castLE (hload y.1) y.2)
  inj' := by
    intro x y eqn
    apply (liveOrdinal pair width).injective
    rcases hx : liveOrdinal pair width x with ⟨a,i⟩
    rcases hy : liveOrdinal pair width y with ⟨b,j⟩
    dsimp only at eqn
    rw [hx,hy] at eqn
    obtain rfl : a = b := congrArg Prod.fst eqn
    have hij : i = j := Fin.ext (congrArg (fun q => q.2.val) eqn)
    subst j
    rfl

/-- The cable interval begins at the public width prefix; its bits are consecutive. -/
theorem slotEmbedding_address (pair : Fin m → P) (width : Fin m → ℕ) (blocks bc : ℕ)
    (hload : ∀ u, load pair width u ≤ blocks*bc) (e : Fin m) (j : Fin (width e)) :
    let z := slotEmbedding pair width blocks bc hload ⟨e,j⟩
    z.1 = pair e ∧ z.2.val = intervalStart pair width e + j.val := by
  refine ⟨rfl, ?_⟩
  apply finSigmaFinEquiv_apply (n := binWidth pair width (pair e))

/-- Occupancy in every bin is exactly the initial segment of its padded slots. -/
theorem mem_range_slotEmbedding_iff (pair : Fin m → P) (width : Fin m → ℕ) (blocks bc : ℕ)
    (hload : ∀ u, load pair width u ≤ blocks*bc) (u : P) (j : Fin (blocks*bc)) :
    (u,j) ∈ Set.range (slotEmbedding pair width blocks bc hload) ↔ j.val < load pair width u := by
  constructor
  · rintro ⟨x, eqn⟩
    have hf : (liveOrdinal pair width x).1 = u := congrArg Prod.fst eqn
    have hj : (liveOrdinal pair width x).2.val = j.val := congrArg (fun y => y.2.val) eqn
    rw [← hj, ← hf]
    exact (liveOrdinal pair width x).2.isLt
  · intro h
    let y : (v : P) × Fin (load pair width v) := ⟨u, ⟨j.val,h⟩⟩
    refine ⟨(liveOrdinal pair width).symm y, ?_⟩
    apply Prod.ext
    · change (liveOrdinal pair width ((liveOrdinal pair width).symm y)).1 = u
      rw [Equiv.apply_symm_apply]
    · apply Fin.ext
      change (liveOrdinal pair width ((liveOrdinal pair width).symm y)).2.val = j.val
      rw [Equiv.apply_symm_apply]

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalPaddingZeros
section
/-! # Zero pins on padded packet slots

The live wire positions form an arbitrary embedded subset of the padded slots.
Restriction and extension by zero identify assignments on the live wires with
exactly the assignments satisfying the pins. For two independently summed ends,
the equality factors and the pins leave one common assignment per live word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open scoped BigOperators Classical

variable {A B R : Type*}

/-- Insert the live bits at their selected slots and put zero in every unused slot. -/
noncomputable def zeroExtend (e : A ↪ B) (w : A → Bool) : B → Bool :=
  Function.extend e w (fun _ => false)

/-- The extended assignment agrees with the original bit in each live slot. -/
@[simp] theorem zeroExtend_image (e : A ↪ B) (w : A → Bool) (a : A) :
    zeroExtend e w (e a) = w a := e.injective.extend_apply w _ a

/-- An unused position receives the pinned bit zero. -/
theorem zeroExtend_unused (e : A ↪ B) (w : A → Bool) {b : B} (h : b ∉ Set.range e) :
    zeroExtend e w b = false := Function.extend_apply' w _ b h

/-- Restricting the zero extension to live positions gives back the entire assignment. -/
@[simp] theorem zeroExtend_restrict (e : A ↪ B) (w : A → Bool) : zeroExtend e w ∘ e = w :=
  funext (zeroExtend_image e w)

/-- A padded assignment that satisfies all unused pins is reconstructed by restriction. -/
theorem zeroExtend_of_pinned (e : A ↪ B) (w : B → Bool)
    (h : ∀ b ∉ Set.range e, w b = false) : zeroExtend e (w ∘ e) = w := by
  funext b
  by_cases hb : b ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hb
    exact zeroExtend_image e _ a
  · exact (zeroExtend_unused e _ hb).trans (h b hb).symm

/-- Boolean words on live wires are in bijection with all pinned padded words. -/
noncomputable def zeroPinnedEquiv (e : A ↪ B) :
    (A → Bool) ≃ {w : B → Bool // ∀ b ∉ Set.range e, w b = false} where
  toFun w := ⟨zeroExtend e w, fun _ h => zeroExtend_unused e w h⟩
  invFun w := w.val ∘ e
  left_inv := zeroExtend_restrict e
  right_inv w := Subtype.ext (zeroExtend_of_pinned e w.val w.property)

/-- Summing over the padded words with all unused bits pinned to zero retains
exactly one copy of each original word's weight. -/
theorem sum_pinned [Fintype A] [Fintype B] [AddCommMonoid R]
    (e : A ↪ B) (weight : (A → Bool) → R) :
    (∑ a : B → Bool, if (∀ s ∉ Set.range e, a s = false) then weight (a ∘ e) else 0) =
      ∑ y : A → Bool, weight y := by
  symm
  apply Fintype.sum_of_injective (zeroExtend e)
  · intro u v h
    simpa only [zeroExtend_restrict] using congrArg (fun w : B → Bool => w ∘ e) h
  · intro w hw
    apply ite_eq_right
    intro hp
    exact hw ⟨w ∘ e, zeroExtend_of_pinned e w hp⟩
  · intro y
    rw [ite_eq_left (fun _ h => zeroExtend_unused e y h), zeroExtend_restrict]

private theorem product_of_tests [Fintype B] [CommSemiring R] (P : B → Prop) [DecidablePred P] :
    (∏ b : B, if P b then (1 : R) else 0) = if ∀ b, P b then 1 else 0 := by
  by_cases h : ∀ b, P b
  · simp [h]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨b, hb⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right hb)

private theorem pins_iff (e : A ↪ B) (w : B → Bool) :
    (∀ s, s ∈ Set.range e ∨ w s = false) ↔ ∀ s ∉ Set.range e, w s = false := by
  constructor
  · intro h s hs
    exact (h s).resolve_left hs
  · intro h s
    by_cases hs : s ∈ Set.range e
    · exact Or.inl hs
    · exact Or.inr (h s hs)

/-- Independent source and destination words with an equality wire in each
slot and zero pins at both unused ends give the original single-wire sum.
The weight can depend arbitrarily on both full padded assignments. -/
theorem sum_padded_ends [Fintype A] [Fintype B] [CommSemiring R]
    (e : A ↪ B) (weight : (B → Bool) → (B → Bool) → R) :
    (∑ x : B → Bool, ∑ y : B → Bool,
      weight x y * (∏ s : B, if x s = y s then 1 else 0) *
      (∏ s : B, if s ∈ Set.range e ∨ x s = false then 1 else 0) *
      (∏ s : B, if s ∈ Set.range e ∨ y s = false then 1 else 0)) =
      ∑ w : A → Bool, weight (zeroExtend e w) (zeroExtend e w) := by
  rw [← sum_pinned e (fun w => weight (zeroExtend e w) (zeroExtend e w))]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single x]
  · rw [product_of_tests (R := R) (fun s => x s = x s), ite_eq_left (fun _ => rfl), mul_one,
      product_of_tests (R := R) (fun s => s ∈ Set.range e ∨ x s = false)]
    by_cases hx : ∀ s ∉ Set.range e, x s = false
    · rw [ite_eq_left ((pins_iff e x).mpr hx), ite_eq_left hx, mul_one, mul_one, zeroExtend_of_pinned e x hx]
    · rw [ite_eq_right (mt (pins_iff e x).mp hx), ite_eq_right hx, mul_zero]
  · intro y _ hy
    have he : ¬∀ s, x s = y s := fun h => hy (funext h).symm
    rw [product_of_tests (R := R) (fun s => x s = y s), ite_eq_right he, mul_zero, zero_mul, zero_mul]
  · simp

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedDigits
section
/-! # Inserting the fixed row symbol in a product-alphabet address

A row cursor traverses the other coordinates in little-endian order. One division
and one remainder split that address at the chosen grouping coordinate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

/-- Insert a digit at the place with weight `place`, retaining both parts of the old address. -/
def insertDigit (radix place digit tail : ℕ) : ℕ :=
  tail % place + place * (digit + radix * (tail / place))

private theorem consRank {r n : ℕ} (x : Fin r) (f : Fin n → Fin r) :
    (finFunctionFinEquiv (Fin.cons x f) : ℕ) = x.val + r * (finFunctionFinEquiv f : ℕ) := by
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_succ, finFunctionFinEquiv_apply, Finset.mul_sum]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ']
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem insertDigit_step {r : ℕ} (x : Fin r) (place digit tail : ℕ) :
    insertDigit r (r * place) digit (x.val + r * tail) =
      x.val + r * insertDigit r place digit tail := by
  have hx := x.isLt
  have hr : 0 < r := Nat.zero_lt_of_lt hx
  have hm : (x.val + r * tail) % r = x.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have hd : (x.val + r * tail) / r = tail := by
    rw [Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hx, Nat.zero_add]
  unfold insertDigit
  rw [Nat.mod_mul, hm, hd, ← Nat.div_div_eq_div_mul, hd]
  ring

/-- The ordinary word-arithmetic formula is the exact `finFunctionFinEquiv` code
of the full tuple with its specified coordinate inserted. -/
theorem rank_insertNth {r n : ℕ} (i : Fin (n+1)) (digit : Fin r) (tail : Fin n → Fin r) :
    (finFunctionFinEquiv (i.insertNth (α := fun _ => Fin r) digit tail) : ℕ) =
      insertDigit r (r^i.val) digit.val (finFunctionFinEquiv tail).val := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (by have := i.isLt; omega)
    rw [Fin.insertNth_zero', consRank]
    simp [insertDigit, Nat.mod_one]
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [Fin.insertNth_zero', consRank]
      simp [insertDigit, Nat.mod_one]
    | succ i =>
      rw [← Fin.cons_self_tail tail, Fin.insertNth_succ_cons, consRank, ih, consRank,
        Fin.val_succ, pow_succ', insertDigit_step]

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISAPassImage
section
/-! # Prefix images of the cache of conditional label means -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open scoped BigOperators

/-- Directory address and the two incident contributions for each bin ordinal. -/
structure PassBins where
  /-- Address of the current total in the shared cache. -/
  addr : ℕ → ℕ
  /-- Contribution to remove from the current total on committing a label. -/
  before : ℕ → ℕ
  /-- Contribution to add after committing the label. -/
  after : ℕ → ℕ

/-- Committing the first bins replaces their old incident contributions by the new ones. -/
def PassBins.image (b : PassBins) (m : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => m
  | i+1 => Function.update (b.image m i) (b.addr i)
      (b.image m i (b.addr i) - b.before i + b.after i)

/-- A bin pass leaves each address outside the visited prefix intact. -/
theorem PassBins.image_off (b : PassBins) (m : ℕ → ℕ) (i a : ℕ)
    (outside : ∀ j < i, a ≠ b.addr j) : b.image m i a = m a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [PassBins.image, Function.update_of_ne (outside i (Nat.lt_succ_self _))]
    exact ih fun j hj => outside j (Nat.lt_succ_of_lt hj)

/-- On a directory of distinct addresses, every visited cache word has its new total. -/
theorem PassBins.image_at (b : PassBins) (m : ℕ → ℕ) (i j : ℕ) (hj : j < i)
    (distinct : ∀ x < i, ∀ y < i, b.addr x = b.addr y → x = y) :
    b.image m i (b.addr j) = m (b.addr j) - b.before j + b.after j := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : j = i
    · subst j
      rw [PassBins.image, Function.update_self, b.image_off m i (b.addr i)]
      intro k hk eq
      have := distinct i (by omega) k (by omega) eq
      omega
    · have ne : b.addr j ≠ b.addr i := fun he => h (distinct j hj i (by omega) he)
      rw [PassBins.image, Function.update_of_ne ne]
      exact ih (by omega) fun x hx y hy => distinct x (by omega) y (by omega)

/-- Sum of cached mean times the trial's new incident contribution on the visited prefix. -/
def PassBins.score (b : PassBins) (m : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, m (b.addr j) * b.after j

/-- One new score term is added by advancing the bin ordinal. -/
theorem PassBins.score_succ (b : PassBins) (m : ℕ → ℕ) (i : ℕ) :
    b.score m (i+1) = b.score m i + m (b.addr i) * b.after i := by
  simp [score, Finset.sum_range_succ]

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchIncidencePowers
section
/-!
# Division of powers by a weighted slice polynomial

For a root `a` of `G t^(r+1) + ∑ fᵢ tⁱ`, reduce the powers of `G a` to
linear combinations of `1,a,…,a^r`. This construction needs neither division
nor an inverse of `G` and consequently commutes with every specialization.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial

variable {r : ℕ} {A : Type*} [CommRing A]

/-- Coefficient vector of the scaled remainder of the `j`th power of a root. -/
noncomputable def rootPowerRow (f : Fin (r+1) → A) (G : A) : ℕ → Fin (r+1) → A
  | 0 => Fin.cons 1 (fun _ => 0)
  | j+1 => fun i =>
    Fin.cons (α := fun _ => A) 0 (fun k => G * rootPowerRow f G j k.castSucc) i -
      rootPowerRow f G j (Fin.last r) * f i

/-- Evaluation of one reduced power at a root. -/
theorem sum_rootPowerRow (f : Fin (r+1) → A) (G a : A)
    (ha : G * a^(r+1) + ∑ i, f i * a^i.val = 0) (j : ℕ) :
    ∑ i, rootPowerRow f G j i * a^i.val = (G*a)^j := by
  induction j with
  | zero => simp [rootPowerRow, Fin.sum_univ_succ]
  | succ j ih =>
    let v := rootPowerRow f G j
    have hs : (∑ i : Fin (r+1), (Fin.cons (α := fun _ => A) 0 (fun k => G * v k.castSucc) i) * a^i.val) =
        (G*a) * ∑ k : Fin r, v k.castSucc * a^k.val := by
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ, Fin.val_succ, pow_succ]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [rootPowerRow, sub_mul, Finset.sum_sub_distrib]
    change _ - ∑ i, v (Fin.last r) * f i * a^i.val = _
    rw [hs]
    have hl : ∑ i, v (Fin.last r) * f i * a^i.val = v (Fin.last r) * ∑ i, f i * a^i.val := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc ..
    rw [hl, eq_neg_of_add_eq_zero_left ((add_comm ..).trans ha), mul_neg, sub_neg_eq_add]
    rw [pow_succ' (G*a), ← ih, Fin.sum_univ_castSucc]
    change _ = G*a * ((∑ k : Fin r, v k.castSucc * a^k.val) + v (Fin.last r)*a^r)
    ring

/-- Remainder coefficients commute with specialization of the input coefficients. -/
theorem map_rootPowerRow {S : Type*} [CommRing S] (g : A →+* S)
    (f : Fin (r+1) → A) (G : A) (j : ℕ) (i : Fin (r+1)) :
    g (rootPowerRow f G j i) = rootPowerRow (g ∘ f) (g G) j i := by
  induction j generalizing i with
  | zero => exact Fin.cases (by simp [rootPowerRow]) (fun k => by simp [rootPowerRow]) i
  | succ j ih =>
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [rootPowerRow, ih]

/-- A `j`th remainder coefficient has total degree at most `j*d` when
each input coefficient has degree at most `d`. -/
theorem degree_rootPowerRow {σ K : Type*} [Field K] (f : Fin (r+1) → MvPolynomial σ K)
    (G : MvPolynomial σ K) (d : ℕ) (hf : ∀ i, (f i).totalDegree ≤ d) (hG : G.totalDegree ≤ d)
    (j : ℕ) (i : Fin (r+1)) : (rootPowerRow f G j i).totalDegree ≤ j*d := by
  induction j generalizing i with
  | zero => exact Fin.cases (by simp [rootPowerRow]) (fun k => by simp [rootPowerRow]) i
  | succ j ih =>
    rw [rootPowerRow, Nat.succ_mul]
    apply (totalDegree_sub ..).trans (max_le ?_ ?_)
    · refine Fin.cases (by simp) (fun k => ?_) i
      simpa only [Fin.cons_succ, Nat.add_comm (j*d) d] using
        (totalDegree_mul G _).trans (Nat.add_le_add hG (ih k.castSucc))
    · exact (totalDegree_mul ..).trans (Nat.add_le_add (ih _) (hf _))

end Branch.Incidence

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchIncidenceProducts
section
/-!
# Remainder coefficients for a tuple of roots

Multiply the reductions of the individual root powers, padding every one
to the same denominator exponent. This leaves one coefficient for each
tuple of remainder indices and works at all points of the graph stratum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial

variable {h r k : ℕ} {A : Type*} [CommRing A]

/-- A slot of the power reduction of a monomial on `h` roots and one
additional coordinate `w`. Coordinate zero is the exponent of `w`. -/
noncomputable def monomialSlot (w G : A) (f : Fin (r+1) → A) (u : Fin (h+1) → Fin (k+1))
    (l : Fin h → Fin (r+1)) : A :=
  w^(u 0).val * ∏ i, G^(k-(u i.succ).val) * rootPowerRow f G (u i.succ).val (l i)

/-- These coefficient slots commute with every specialization. -/
theorem map_monomialSlot {S : Type*} [CommRing S] (g : A →+* S) (w G : A)
    (f : Fin (r+1) → A) (u : Fin (h+1) → Fin (k+1)) (l : Fin h → Fin (r+1)) :
    g (monomialSlot w G f u l) = monomialSlot (g w) (g G) (g ∘ f) u l := by
  simp [monomialSlot, map_rootPowerRow]

/-- The sum of all evaluated slots is the original monomial multiplied by
one common power `G^(h*k)`, independent of the monomial exponents. -/
theorem sum_monomialSlot (w G : A) (f : Fin (r+1) → A) (u : Fin (h+1) → Fin (k+1))
    (a : Fin h → A) (ha : ∀ i, G * (a i)^(r+1) + ∑ l, f l * (a i)^l.val = 0) :
    (∑ l : Fin h → Fin (r+1), monomialSlot w G f u l * ∏ i, (a i)^(l i).val) =
      G^(h*k) * ∏ j, (Fin.cons (α := fun _ => A) w a j)^(u j).val := by
  have hsingle (i : Fin h) :
      (∑ l, (G^(k-(u i.succ).val) * rootPowerRow f G (u i.succ).val l) * (a i)^l.val) =
        G^k * (a i)^(u i.succ).val := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [sum_rootPowerRow f G (a i) (ha i), mul_pow, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (Nat.le_of_lt_succ (u i.succ).isLt)]
  let t (i : Fin h) (l : Fin (r+1)) := G^(k-(u i.succ).val) * rootPowerRow f G (u i.succ).val l * (a i)^l.val
  have hs (l : Fin h → Fin (r+1)) : monomialSlot w G f u l * ∏ i, (a i)^(l i).val =
      w^(u 0).val * ∏ i, t i (l i) := by
    rw [monomialSlot, mul_assoc, ← Finset.prod_mul_distrib]
  simp only [hs, ← Finset.mul_sum, ← Fintype.prod_sum]
  change w^(u 0).val * (∏ i, ∑ l, t i l) = _
  have ht (i : Fin h) : ∑ l, t i l = G^k * (a i)^(u i.succ).val := hsingle i
  simp only [ht, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [← pow_mul, Nat.mul_comm k h]
  ac_rfl

/-- If the defining graph functions are affine-linear, every coefficient slot
has total degree at most `(h+1)*k` in graph coordinates. -/
theorem degree_monomialSlot {I K : Type*} [Field K] (w G : MvPolynomial I K)
    (f : Fin (r+1) → MvPolynomial I K) (hw : w.totalDegree ≤ 1) (hG : G.totalDegree ≤ 1)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (u : Fin (h+1) → Fin (k+1)) (l : Fin h → Fin (r+1)) :
    (monomialSlot w G f u l).totalDegree ≤ (h+1)*k := by
  have hp (p : MvPolynomial I K) (b : ℕ) (hp : p.totalDegree ≤ 1) : (p^b).totalDegree ≤ b := by
    exact (totalDegree_pow p b).trans (by simpa using Nat.mul_le_mul_left b hp)
  have hterm (i : Fin h) :
      (G^(k-(u i.succ).val) * rootPowerRow f G (u i.succ).val (l i)).totalDegree ≤ k := by
    have he := (totalDegree_mul ..).trans (Nat.add_le_add (hp G (k-(u i.succ).val) hG)
      (degree_rootPowerRow f G 1 hf hG (u i.succ).val (l i)))
    simpa [Nat.sub_add_cancel (Nat.le_of_lt_succ (u i.succ).isLt)] using he
  have hprod : (∏ i, G^(k-(u i.succ).val) * rootPowerRow f G (u i.succ).val (l i)).totalDegree ≤ ∑ _ : Fin h, k := (totalDegree_finsetProd ..).trans (Finset.sum_le_sum fun i _ => hterm i)
  have he := (totalDegree_mul ..).trans (Nat.add_le_add ((hp _ _ hw).trans (Nat.le_of_lt_succ (u 0).isLt)) hprod)
  simpa [monomialSlot, Nat.succ_mul, Nat.add_comm] using he

end Branch.Incidence

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchSlice
section
/-! # The weighted slices of Proposition 9.2

The coefficient of the digit exponent records an original output equation, and the
higher powers record the affine hyperplanes. The dense output coordinates need not be
supplied to the evaluator: one evaluation of the table and one stored offset suffice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Finset

/-- Exponent of the output coordinate with multiindex `ν` in base `b`. -/
def digitExponent {k : ℕ} (b : ℕ) (ν : Fin k → ℕ) : ℕ := Nat.ofDigits b (List.ofFn ν)

/-- The digit encoding is the exponent produced by Kronecker substitution. -/
theorem digitExponent_eq_sum {k b : ℕ} (ν : Fin k → ℕ) :
    digitExponent b ν = ∑ i, b ^ i.val * ν i := by
  induction k with
  | zero => simp [digitExponent]
  | succ k ih =>
    rw [digitExponent, List.ofFn_succ, Nat.ofDigits_cons, Fin.sum_univ_succ]
    rw [← digitExponent, ih, Finset.mul_sum]
    simp [pow_succ', mul_assoc]

/-- Each digit string of length `k` gives an exponent below `b^k`. -/
theorem digitExponent_lt {k b : ℕ} (hb : 1 < b) {ν : Fin k → ℕ} (hν : ∀ i, ν i < b) :
    digitExponent b ν < b ^ k := by
  have hd : ∀ v ∈ List.ofFn ν, v < b := by simpa using hν
  simpa [digitExponent] using Nat.ofDigits_lt_base_pow_length hb hd

/-- Distinct bounded multiindices have distinct slice exponents, also with leading zero digits. -/
theorem digitExponent_inj {k b : ℕ} (hb : 1 < b) {ν μ : Fin k → ℕ}
    (hν : ∀ i, ν i < b) (hμ : ∀ i, μ i < b) (he : digitExponent b ν = digitExponent b μ) :
    ν = μ :=
  List.ofFn_inj.mp <| Nat.ofDigits_inj_of_len_eq hb (by simp)
    (by simpa using hν) (by simpa using hμ) he

/-- One-variable slice through the output residuals `p` and affine constraints `ℓ`. -/
noncomputable def slicePolynomial {R : Type*} [CommRing R] {k s : ℕ} (b : ℕ)
    (p : MvPolynomial (Fin k) R) (ℓ : Fin s → R) : Polynomial R :=
  (∑ ν ∈ p.support, Polynomial.monomial (digitExponent b ν) (p.coeff ν)) +
    ∑ j, Polynomial.monomial (b ^ k + (j.val + 1)) (ℓ j)

private theorem support_lt {R : Type*} [CommRing R] {k b : ℕ}
    {p : MvPolynomial (Fin k) R} (hd : p.totalDegree < b) {ν : Fin k →₀ ℕ}
    (hν : ν ∈ p.support) (i : Fin k) : ν i < b :=
  ((MvPolynomial.monomial_le_degreeOf i hν).trans (MvPolynomial.degreeOf_le_totalDegree p i)).trans_lt hd

/-- Reading the coefficient at a bounded output exponent recovers the output equation. -/
theorem coeff_slice_output {R : Type*} [CommRing R] {k s b : ℕ} (hb : 1 < b)
    (p : MvPolynomial (Fin k) R) (hd : p.totalDegree < b) (ℓ : Fin s → R)
    {ν : Fin k →₀ ℕ} (hν : ν ∈ p.support) :
    (slicePolynomial b p ℓ).coeff (digitExponent b ν) = p.coeff ν := by
  classical
  simp only [slicePolynomial, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial_apply]
  have h₁ : ∀ j : Fin s, b ^ k + (j.val + 1) ≠ digitExponent b ν := by
    have := digitExponent_lt hb (support_lt hd hν)
    omega
  simp only [ite_eq_right (h₁ _), sum_const_zero, add_zero]
  rw [Finset.sum_eq_single_of_mem ν hν]
  · simp
  · intro μ hμ hne
    exact ite_eq_right (fun he ↦ hne (DFunLike.coe_injective
      (digitExponent_inj hb (support_lt hd hμ) (support_lt hd hν) he)))

/-- The disjoint high exponents recover each original affine constraint. -/
theorem coeff_slice_hyperplane {R : Type*} [CommRing R] {k s b : ℕ} (hb : 1 < b)
    (p : MvPolynomial (Fin k) R) (hd : p.totalDegree < b) (ℓ : Fin s → R) (j : Fin s) :
    (slicePolynomial b p ℓ).coeff (b ^ k + (j.val + 1)) = ℓ j := by
  classical
  simp only [slicePolynomial, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial_apply]
  have hzero : ∀ ν ∈ p.support, digitExponent b ν ≠ b ^ k + (j.val + 1) := by
    intro ν hν
    have := digitExponent_lt hb (support_lt hd hν)
    omega
  rw [Finset.sum_eq_zero (fun ν hν ↦ ite_eq_right (hzero ν hν)), zero_add]
  simp [← Fin.ext_iff]

/-- Nonzero original equations at a point give a nonzero exclusion polynomial in the slice scalar. -/
theorem slicePolynomial_ne_zero {R : Type*} [CommRing R] {k s b : ℕ} (hb : 1 < b)
    (p : MvPolynomial (Fin k) R) (hd : p.totalDegree < b) (ℓ : Fin s → R)
    (hne : p ≠ 0 ∨ ∃ j, ℓ j ≠ 0) : slicePolynomial b p ℓ ≠ 0 := by
  intro he
  rcases hne with hp | ⟨j, hj⟩
  · obtain ⟨ν, hν⟩ := MvPolynomial.support_nonempty.mpr hp
    have h := coeff_slice_output hb p hd ℓ hν
    rw [he, Polynomial.coeff_zero] at h
    exact (MvPolynomial.mem_support_iff.mp hν) h.symm
  · have h := coeff_slice_hyperplane hb p hd ℓ j
    rw [he, Polynomial.coeff_zero] at h
    exact hj h.symm

/-- The univariate bad-locus polynomial has degree at most `b^k+s`. -/
theorem natDegree_slicePolynomial_le {R : Type*} [CommRing R] {k s b : ℕ} (hb : 1 < b)
    (p : MvPolynomial (Fin k) R) (hd : p.totalDegree < b) (ℓ : Fin s → R) :
    (slicePolynomial b p ℓ).natDegree ≤ b ^ k + s := by
  apply (Polynomial.natDegree_add_le ..).trans (max_le ?_ ?_)
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro ν hν
    exact (Polynomial.natDegree_monomial_le _).trans <|
      (digitExponent_lt hb (support_lt hd hν)).le.trans (Nat.le_add_right ..)
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.add_le_add_left j.isLt _)

/-- The weighted coordinate sum is one evaluation of the multivariate polynomial. -/
theorem eval_at_digit_powers {R : Type*} [CommRing R] {k : ℕ} (b : ℕ)
    (a : R) (p : MvPolynomial (Fin k) R) :
    MvPolynomial.eval (fun i : Fin k ↦ a ^ (b ^ i.val)) p =
      ∑ ν ∈ p.support, p.coeff ν * a ^ digitExponent b ν := by
  rw [MvPolynomial.eval_eq']
  simp only [digitExponent_eq_sum, ← pow_mul, prod_pow_eq_pow_sum]

/-- Using one offset in the advice, the weighted output residuals are evaluated by a single
homogeneous-table evaluation, plus the affine corrections. -/
theorem eval_slice_with_offset {R : Type*} [CommRing R] {k s : ℕ} (b : ℕ) (a : R)
    (table prescribed : MvPolynomial (Fin k) R) (ℓ : Fin s → R) :
    (slicePolynomial b (table - prescribed) ℓ).eval a =
      MvPolynomial.eval (fun i : Fin k ↦ a ^ (b ^ i.val)) table -
      MvPolynomial.eval (fun i : Fin k ↦ a ^ (b ^ i.val)) prescribed +
      ∑ j, ℓ j * a ^ (b ^ k + (j.val + 1)) := by
  rw [slicePolynomial, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]
  rw [← eval_at_digit_powers, map_sub]

/-- For the manuscript's `2n` variables, every exponent below `B` fits in `2n²` bits. -/
theorem size_exponent_le {n e : ℕ} (he : e < (n + 1) ^ (2 * n)) :
    e.size ≤ 2 * n * n := by
  rw [Nat.size_le]
  apply he.trans_le
  calc
    _ ≤ (2 ^ n) ^ (2 * n) := Nat.pow_le_pow_left n.lt_two_pow_self _
    _ = _ := by rw [← pow_mul, mul_comm n (2 * n)]

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchFiberSlices
section
/-! # Dimension descent by weighted slices

For a positive-dimensional component, the weighted polynomial in the scalar is nonzero
modulo its prime ideal if one of the original coefficients survives. This gives a
cardinality estimate on the scalars that fail to cut that component. Each cut raises
the minimum height of the remaining nonmaximal components by one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Finset Polynomial

variable {E R : Type*} [Field E] [Fintype E] [CommRing R] [Algebra E R]

/-- At most `deg p` scalars from the advice field land in a given prime component when
some coefficient of `p` is outside that prime. -/
theorem card_bad_slice_scalars (p : Polynomial R) (P : Ideal R) [P.IsPrime]
    (hne : ∃ n, p.coeff n ∉ P) :
    ({a : E | p.eval (algebraMap E R a) ∈ P} : Set E).ncard ≤ p.natDegree := by
  classical
  let S := univ.filter fun a : E ↦ p.eval (algebraMap E R a) ∈ P
  let φ := (Ideal.Quotient.mk P).comp (algebraMap E R)
  let T := S.map ⟨φ, φ.injective⟩
  let q := p.map (Ideal.Quotient.mk P)
  have hq : q ≠ 0 := by
    obtain ⟨i, hi⟩ := hne
    intro eq
    apply hi
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa [q] using (congrArg (fun z : Polynomial (R ⧸ P) ↦ z.coeff i) eq)
  have hsub : T.val ⊆ q.roots := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_map.mp (show x ∈ T from hx)
    have hp := (mem_filter.mp ha).2
    apply (Polynomial.mem_roots hq).mpr
    change (p.map (Ideal.Quotient.mk P)).eval ((Ideal.Quotient.mk P) (algebraMap E R a)) = 0
    rw [Polynomial.eval_map_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact hp
  have hcard : S.card ≤ q.natDegree := by
    simpa [T] using Polynomial.card_le_degree_of_subset_roots hsub
  have hset : {a : E | p.eval (algebraMap E R a) ∈ P} = ↑S := by ext; simp [S]
  rw [hset, Set.ncard_coe_finset]
  exact hcard.trans Polynomial.natDegree_map_le

/-- The equations retained after choosing a list of slice scalars. -/
noncomputable def sliceIdeal (p : Polynomial R) : List E → Ideal R
  | [] => ⊥
  | a :: l => sliceIdeal p l ⊔ Ideal.span {p.eval (algebraMap E R a)}

omit [Fintype E] in
/-- Every original fiber point is retained at every stage. -/
theorem sliceIdeal_le_of_coeff_mem (p : Polynomial R) (P : Ideal R)
    (hp : ∀ n, p.coeff n ∈ P) (l : List E) : sliceIdeal p l ≤ P := by
  induction l with
  | nil => exact bot_le
  | cons a l ih =>
    refine sup_le ih (P.span_singleton_le_iff_mem.mpr ?_)
    have hz : p.map (Ideal.Quotient.mk P) = 0 := by
      ext n
      simpa using Ideal.Quotient.eq_zero_iff_mem.mpr (hp n)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← Polynomial.eval_map_apply, hz, Polynomial.eval_zero]

private theorem exists_good_cut [IsNoetherianRing R] (p : Polynomial R) (I : Ideal R)
    (hbase : ∀ P : Ideal R, P.IsPrime → (∀ n, p.coeff n ∈ P) → P.IsMaximal)
    (hsize : I.minimalPrimes.ncard * p.natDegree < Fintype.card E) :
    ∃ a : E, ∀ P ∈ I.minimalPrimes, ¬ P.IsMaximal → p.eval (algebraMap E R a) ∉ P := by
  classical
  let comps := (I.finite_minimalPrimes_of_isNoetherianRing R).toFinset.filter fun P ↦ ¬P.IsMaximal
  let bad (P : Ideal R) := univ.filter fun a : E ↦ p.eval (algebraMap E R a) ∈ P
  have hcomp : comps.card ≤ I.minimalPrimes.ncard := by
    change (Finset.filter _ _).card ≤ _
    exact (Finset.card_filter_le ..).trans (Set.ncard_eq_toFinset_card _ _).symm.le
  have hone (P : Ideal R) (hP : P ∈ comps) : (bad P).card ≤ p.natDegree := by
    have hs : P ∈ I.minimalPrimes ∧ ¬P.IsMaximal := by simpa [comps] using hP
    let := hs.1.isPrime
    have hne : ∃ n, p.coeff n ∉ P := by
      by_contra! hall
      exact hs.2 (hbase P hs.1.isPrime hall)
    have heq : {a : E | p.eval (algebraMap E R a) ∈ P} = ↑(bad P) := by ext; simp [bad]
    simpa only [heq, Set.ncard_coe_finset] using card_bad_slice_scalars (E := E) p P hne
  have hcard : (comps.biUnion bad).card < Fintype.card E := by
    apply lt_of_le_of_lt (card_biUnion_le ..) _
    apply lt_of_le_of_lt (sum_le_sum hone) _
    simpa [Nat.mul_comm] using (Nat.mul_le_mul_right p.natDegree hcomp).trans_lt hsize
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (t := Finset.univ) (by simpa using hcard)
  refine ⟨a, fun P hP hnm hin ↦ ha (mem_biUnion.mpr ⟨P, ?_, ?_⟩)⟩ <;>
    simp [comps, bad, hP, hnm, hin]

/-- Choose `h` slice scalars over the fixed grid. Once the graph chart has dimension `h`,
every prime through the final cut is maximal. The explicit grid test applies only to
partial choices of fewer than `h` scalars. -/
theorem exists_dimension_cut_slices [IsNoetherianRing R] (p : Polynomial R) (h : ℕ)
    (hdim : ringKrullDim R ≤ h)
    (hbase : ∀ P : Ideal R, P.IsPrime → (∀ n, p.coeff n ∈ P) → P.IsMaximal)
    (hgrid : ∀ l : List E, l.length < h →
      (sliceIdeal p l).minimalPrimes.ncard * p.natDegree < Fintype.card E) :
    ∃ l : List E, l.length = h ∧ ∀ P : Ideal R, P.IsPrime → sliceIdeal p l ≤ P → P.IsMaximal := by
  have build (k : ℕ) (hk : k ≤ h) : ∃ l : List E, l.length = k ∧
      ∀ P ∈ (sliceIdeal p l).minimalPrimes, ¬P.IsMaximal → (k : ℕ∞) ≤ P.height := by
    induction k with
    | zero => exact ⟨[], rfl, fun _ _ _ ↦ zero_le⟩
    | succ k ih =>
      obtain ⟨l, hlen, hold⟩ := ih (by omega)
      obtain ⟨a, ha⟩ := exists_good_cut p (sliceIdeal p l) hbase (hgrid l (by omega))
      refine ⟨a :: l, by simp [hlen], fun P hP hnm ↦ ?_⟩
      let := hP.isPrime
      obtain ⟨Q, hQ, hle⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hP.le)
      let := hQ.isPrime
      have hQnm : ¬Q.IsMaximal := fun hmax ↦ hnm ((hmax.eq_of_le hP.isPrime.ne_top hle) ▸ hmax)
      have hlt : Q < P := lt_of_le_of_ne hle (fun heq ↦ ha Q hQ hQnm (heq ▸
        hP.le (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))))
      exact (add_le_add_left (hold Q hQ hQnm) 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
  obtain ⟨l, hl, hs⟩ := build h le_rfl
  refine ⟨l, hl, fun P hP hle ↦ ?_⟩
  let := hP
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le hle
  by_contra hnm
  let := hQ.isPrime
  have hQnm : ¬Q.IsMaximal := fun hmax ↦ hnm ((hmax.eq_of_le hP.ne_top hQP) ▸ hmax)
  obtain ⟨M, hM, hPM⟩ := P.exists_le_maximal hP.ne_top
  let := hM
  have hlt : P < M := lt_of_le_of_ne hPM (fun e ↦ hnm (e ▸ hM))
  have hlo : (h : ℕ∞) + 1 ≤ M.height :=
    (add_le_add_left ((hs Q hQ hQnm).trans (Ideal.height_mono hQP)) 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
  have hhi : M.height ≤ (h : ℕ∞) := WithBot.coe_le_coe.mp (M.height_le_ringKrullDim_of_isPrime.trans hdim)
  exact (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self h)).not_ge (hlo.trans hhi)

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchFiberLocus
section
/-! # Prime components of an isolated fiber

In the coordinate ring of an affine chart, the full list of output residuals and
hyperplanes has finite common zero locus. Consequently every prime containing
these residuals is maximal, which is the base-locus condition for the weighted cuts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {K σ A : Type*} [Field K] [IsAlgClosed K] [Finite σ] [CommRing A]

/-- A prime ideal of a polynomial ring over an algebraically closed field with finite
geometric zero set is a closed point. -/
theorem prime_isMaximal_of_finite_locus (P : Ideal (MvPolynomial σ K)) [hP : P.IsPrime]
    (hf : (zeroLocus K P).Finite) : P.IsMaximal := by
  classical
  let points := hf.toFinset
  let m (x : σ → K) := vanishingIdeal K {x}
  have hle : points.inf m ≤ P := by
    intro g hg
    rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) P]
    intro x hx
    have hx' : x ∈ points := hf.mem_toFinset.mpr hx
    exact (Finset.inf_le (f := m) hx' hg) x rfl
  obtain ⟨x, _, hx⟩ := hP.inf_le'.mp hle
  have hm : (m x).IsMaximal := inferInstanceAs (vanishingIdeal K {x}).IsMaximal
  exact (hm.eq_of_le hP.ne_top hx) ▸ hm

/-- A finite full-coefficient locus in an affine presentation gives precisely the prime
condition needed for slice descent. The ring presentation need only be surjective. -/
theorem prime_isMaximal_of_finite_coeff_locus (π : MvPolynomial σ K →+* A)
    (hπ : Function.Surjective π) (p : Polynomial A)
    (hf : (zeroLocus K ((Ideal.span (Set.range p.coeff)).comap π)).Finite)
    (P : Ideal A) (hP : P.IsPrime) (hp : ∀ n, p.coeff n ∈ P) : P.IsMaximal := by
  let := hP
  have hinc : Ideal.span (Set.range p.coeff) ≤ P := Ideal.span_le.mpr (Set.range_subset_iff.mpr hp)
  let := prime_isMaximal_of_finite_locus (P.comap π) (hf.subset
    (zeroLocus_anti_mono (Ideal.comap_mono hinc)))
  have hm : ((P.comap π).map π).IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le hπ
    (fun _ hx ↦ show _ ∈ P from hx ▸ P.zero_mem)
  simpa [Ideal.map_comap_of_surjective π hπ] using hm

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchPoleBidegree
section
/-! # Separate degree bounds for determinant eliminants

A matrix entry has bounded degree in the slice value and in the parameter, separately.
Swapping the two polynomial variables reduces both determinant estimates to the same
univariate estimate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Polynomial

/-- Swapping the two variables interchanges the two coefficient indices. -/
theorem swap_coeff_coeff {K : Type*} [CommSemiring K] (p : Polynomial (Polynomial K)) (i j : ℕ) :
    ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simpa [map_add, coeff_add] using congrArg₂ (· + ·) ha hb
    | monomial n a =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hm : m = j <;> by_cases hn : n = i <;> simp [coeff_monomial, hm, hn]

/-- Coefficient degree bounds are outer degree bounds after exchanging the variables. -/
theorem swap_degree_le_iff {K : Type*} [CommSemiring K] (p : Polynomial (Polynomial K)) (d : ℕ) :
    (Bivariate.swap p).natDegree ≤ d ↔ ∀ j, (p.coeff j).natDegree ≤ d := by
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h j i hi
    rw [← swap_coeff_coeff, h i hi, coeff_zero]
  · intro h i hi
    ext j
    rw [swap_coeff_coeff, h j i hi, coeff_zero]

/-- The outer degree of a determinant is bounded by the matrix order times the entry bound. -/
theorem natDegree_det_le {K : Type*} [CommRing K] {r d : ℕ}
    (M : Matrix (Fin r) (Fin r) (Polynomial K)) (h : ∀ i j, (M i j).natDegree ≤ d) :
    M.det.natDegree ≤ r * d := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  apply (Polynomial.natDegree_smul_le _ _).trans
  apply (Polynomial.natDegree_prod_le ..).trans
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h (σ i) i)

/-- The parameter degrees of the determinant coefficients have the same bound. -/
theorem coeff_natDegree_det_le {K : Type*} [CommRing K] {r d : ℕ}
    (M : Matrix (Fin r) (Fin r) (Polynomial (Polynomial K)))
    (h : ∀ i j k, ((M i j).coeff k).natDegree ≤ d) (k : ℕ) :
    (M.det.coeff k).natDegree ≤ r * d := by
  apply (swap_degree_le_iff _ _).mp _ k
  rw [show Bivariate.swap M.det = (M.map Bivariate.swap).det from
    Bivariate.swap.toRingHom.map_det M]
  apply natDegree_det_le
  exact fun i j ↦ (swap_degree_le_iff _ _).mpr (h i j)

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchPoleRatio
section
/-! # Equations for the values of a rational function on a finite fiber

To bound poles in §10.2, the elimination pencil for a rational function must discard
all points where the denominator vanishes. The first extra coordinate is its inverse.
The coefficient variable `W` records the value of the function, leaving the parameter
`t` in the ground ring `Polynomial K`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {K E I : Type*} [Field K] [Field E] {h : ℕ}

/-- Insert the inverse coordinate at position zero and view coefficients as constant in W. -/
noncomputable def ratioLift (p : MvPolynomial (Fin h) (Polynomial K)) :
    MvPolynomial (Fin (h+1)) (Polynomial (Polynomial K)) :=
  map Polynomial.C (rename Fin.succ p)

/-- Equations for the graph of `A/B` on the part of the fiber where `B` is nonzero. -/
noncomputable def ratioSystem (g : I → MvPolynomial (Fin h) (Polynomial K))
    (A B : MvPolynomial (Fin h) (Polynomial K)) :
    I ⊕ Bool → MvPolynomial (Fin (h+1)) (Polynomial (Polynomial K))
  | .inl i => ratioLift (g i)
  | .inr false => X 0 * ratioLift B - 1
  | .inr true => C Polynomial.X * ratioLift B - ratioLift A

private theorem eval_ratioLift (φ : Polynomial K →+* E) (w : E) (y : Fin (h+1) → E)
    (p : MvPolynomial (Fin h) (Polynomial K)) :
    eval₂ (Polynomial.eval₂RingHom φ w) y (ratioLift p) = eval₂ φ (y ∘ Fin.succ) p := by
  rw [ratioLift, eval₂_map, Polynomial.eval₂RingHom_comp_C, eval₂_rename]

/-- The graph equations admit exactly the ratios at points where the denominator is nonzero. -/
theorem ratioSystem_solution_iff (φ : Polynomial K →+* E) (w : E)
    (g : I → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K)) :
    (∃ y : Fin (h+1) → E, ∀ i, eval₂ (Polynomial.eval₂RingHom φ w) y (ratioSystem g A B i) = 0) ↔
      ∃ x : Fin h → E, (∀ i, eval₂ φ x (g i) = 0) ∧ eval₂ φ x B ≠ 0 ∧
        w = eval₂ φ x A / eval₂ φ x B := by
  constructor
  · rintro ⟨y, hy⟩
    let x := y ∘ Fin.succ
    have hi : y 0 * eval₂ φ x B = 1 := by
      simpa [x, ratioSystem, eval₂_sub, eval₂_mul, eval_ratioLift, sub_eq_zero] using hy (.inr false)
    have hb : eval₂ φ x B ≠ 0 := fun hz => by simp [hz] at hi
    refine ⟨x, fun i => ?_, hb, (eq_div_iff hb).2 ?_⟩
    · simpa [x, ratioSystem, eval_ratioLift] using hy (.inl i)
    · simpa [x, ratioSystem, eval₂_sub, eval₂_mul, eval_ratioLift, sub_eq_zero] using hy (.inr true)
  · rintro ⟨x, hg, hb, rfl⟩
    let y := Fin.cons (α := fun _ => E) (eval₂ φ x B)⁻¹ x
    have hxy : y ∘ Fin.succ = x := by ext i; simp [y]
    refine ⟨y, fun i => ?_⟩
    rcases i with i | ( _ | _ )
    · simpa [ratioSystem, eval_ratioLift, hxy] using hg i
    · simp [ratioSystem, eval₂_sub, eval₂_mul, eval_ratioLift, hxy, y, hb]
    · simp [ratioSystem, eval₂_sub, eval₂_mul, eval_ratioLift, hxy, hb]

/-- Only finiteness of the locus where the denominator is nonzero is needed to
control the value image. -/
theorem finite_ratioSystem_parameters_of_domain (φ : Polynomial K →+* E)
    (g : I → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hfin : {x : Fin h → E | (∀ i, eval₂ φ x (g i) = 0) ∧ eval₂ φ x B ≠ 0}.Finite) :
    {w : E | ∃ y : Fin (h+1) → E, ∀ i,
      eval₂ (Polynomial.eval₂RingHom φ w) y (ratioSystem g A B i) = 0}.Finite := by
  apply (hfin.image (fun x => eval₂ φ x A / eval₂ φ x B)).subset
  intro w hw
  obtain ⟨x, hx, hB, rfl⟩ := (ratioSystem_solution_iff φ w g A B).mp hw
  exact ⟨x, ⟨hx, hB⟩, rfl⟩

/-- A finite geometric fiber gives finitely many values of the ratio. The denominator
need only be nonzero at the selected point. -/
theorem finite_ratioSystem_parameters (φ : Polynomial K →+* E)
    (g : I → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hfin : {x : Fin h → E | ∀ i, eval₂ φ x (g i) = 0}.Finite) :
    {w : E | ∃ y : Fin (h+1) → E, ∀ i,
      eval₂ (Polynomial.eval₂RingHom φ w) y (ratioSystem g A B i) = 0}.Finite := by
  exact finite_ratioSystem_parameters_of_domain φ g A B (hfin.subset fun _ h => h.1)

private theorem degree_ratioLift (p : MvPolynomial (Fin h) (Polynomial K)) :
    (ratioLift p).totalDegree ≤ p.totalDegree := by
  refine le_trans ?_ (totalDegree_rename_le Fin.succ p)
  apply Finset.sup_le
  intro m hm
  apply le_totalDegree
  exact support_map_subset Polynomial.C _ hm

/-- Total degree in the fiber coordinates and the inverse coordinate. -/
theorem ratioSystem_totalDegree_le {d : ℕ} (g : I → MvPolynomial (Fin h) (Polynomial K))
    (A B : MvPolynomial (Fin h) (Polynomial K)) (hg : ∀ i, (g i).totalDegree ≤ d)
    (hA : A.totalDegree ≤ d) (hB : B.totalDegree ≤ d) (i : I ⊕ Bool) :
    (ratioSystem g A B i).totalDegree ≤ d+1 := by
  rcases i with i | ( _ | _ )
  · exact (degree_ratioLift _).trans ((hg i).trans (Nat.le_succ d))
  · apply (totalDegree_sub ..).trans (max_le ?_ ?_)
    · apply (totalDegree_mul ..).trans
      rw [totalDegree_X, Nat.add_comm]
      exact Nat.add_le_add_right ((degree_ratioLift _).trans hB) _
    · simp
  · apply (totalDegree_sub ..).trans (max_le ?_ ?_)
    · apply (totalDegree_mul ..).trans
      rw [totalDegree_C, zero_add]
      exact (degree_ratioLift _).trans (hB.trans (Nat.le_succ d))
    · exact (degree_ratioLift _).trans (hA.trans (Nat.le_succ d))

private theorem coeff_ratioLift (p : MvPolynomial (Fin h) (Polynomial K))
    (m : Fin (h+1) →₀ ℕ) :
    (ratioLift p).coeff m = Polynomial.C ((rename Fin.succ p).coeff m) := by
  rw [ratioLift, coeff_map]

private theorem tdegree_renamed {e : ℕ} (p : MvPolynomial (Fin h) (Polynomial K))
    (hp : ∀ m, (p.coeff m).natDegree ≤ e) (m : Fin (h+1) →₀ ℕ) :
    ((rename Fin.succ p).coeff m).natDegree ≤ e := by
  by_cases hz : (rename Fin.succ p).coeff m = 0
  · simp [hz]
  obtain ⟨u, rfl, _⟩ := coeff_rename_ne_zero Fin.succ p m hz
  rw [coeff_rename_mapDomain _ (Fin.succ_injective h)]
  exact hp u

/-- Every coefficient of the graph equations is at most linear in the value parameter W. -/
theorem ratioSystem_Wdegree_le (g : I → MvPolynomial (Fin h) (Polynomial K))
    (A B : MvPolynomial (Fin h) (Polynomial K)) (i : I ⊕ Bool) (m : Fin (h+1) →₀ ℕ) :
    ((ratioSystem g A B i).coeff m).natDegree ≤ 1 := by
  classical
  rcases i with i | ( _ | _ )
  · simp [ratioSystem, coeff_ratioLift]
  · rw [ratioSystem, coeff_sub, coeff_X_mul', coeff_one]
    apply (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
    · split <;> simp [coeff_ratioLift]
    · split <;> simp
  · rw [ratioSystem, coeff_sub, coeff_C_mul, coeff_ratioLift, coeff_ratioLift]
    apply (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_mul_le ..).trans (by simp)
    · simp

/-- Every t-coefficient retains the original t-degree bound, also after introducing W. -/
theorem ratioSystem_tdegree_le {e : ℕ} (g : I → MvPolynomial (Fin h) (Polynomial K))
    (A B : MvPolynomial (Fin h) (Polynomial K)) (hg : ∀ i m, ((g i).coeff m).natDegree ≤ e)
    (hA : ∀ m, (A.coeff m).natDegree ≤ e) (hB : ∀ m, (B.coeff m).natDegree ≤ e)
    (i : I ⊕ Bool) (m : Fin (h+1) →₀ ℕ) (j : ℕ) :
    (((ratioSystem g A B i).coeff m).coeff j).natDegree ≤ e := by
  classical
  rcases i with i | ( _ | _ )
  · rw [ratioSystem, coeff_ratioLift, Polynomial.coeff_C]
    split
    · exact tdegree_renamed _ (hg i) _
    · simp
  · rw [ratioSystem, coeff_sub, Polynomial.coeff_sub, coeff_X_mul', coeff_one]
    apply (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
    · split
      · rw [coeff_ratioLift, Polynomial.coeff_C]
        split
        · exact tdegree_renamed _ hB _
        · simp
      · simp
    · split
      · rw [Polynomial.coeff_one]
        split <;> simp
      · simp
  · rw [ratioSystem, coeff_sub, Polynomial.coeff_sub, coeff_C_mul, coeff_ratioLift, coeff_ratioLift,
      mul_comm Polynomial.X, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    apply (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
    · split
      · exact tdegree_renamed _ hB _
      · simp
    · split
      · exact tdegree_renamed _ hA _
      · simp

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueJetRing
section
/-! # Truncated parameter coordinates

The quotient by the (d+1)-st powers of the individual variables has a well-defined
coefficient of the top monomial, whose exponents all equal d. Its positive-degree
ideal annihilates that monomial. These facts also hold over rings with nilpotents.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.JetRing

open MvPolynomial
open scoped Classical

variable (ι B : Type*) [CommRing B] (d : ℕ)

/-- The ideal truncating every individual coordinate after degree d. -/
noncomputable def truncIdeal : Ideal (MvPolynomial ι B) :=
  Ideal.span (Set.range fun i : ι => (X i : MvPolynomial ι B) ^ (d + 1))

/-- The ring of multivariate jets of degree at most d in each coordinate. -/
abbrev Carrier := MvPolynomial ι B ⧸ truncIdeal ι B d

variable {ι B}

/-- The class of a polynomial in the jet ring. -/
noncomputable abbrev mk := Ideal.Quotient.mk (truncIdeal ι B d)

/-- A nilpotent coordinate of the jet ring. -/
noncomputable def coord (i : ι) : Carrier ι B d := mk d (X i)

/-- The defining nilpotence relation. -/
theorem coord_pow (i : ι) : (coord d i : Carrier ι B d) ^ (d+1) = 0 := by
  rw [coord, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨i, rfl⟩

/-- A polynomial represents zero exactly when every monomial has an exponent
strictly greater than d. -/
theorem mem_truncIdeal (f : MvPolynomial ι B) :
    f ∈ truncIdeal ι B d ↔ ∀ m ∈ f.support, ∃ i, d < m i := by
  have h := @mem_ideal_span_monomial_image ι B _ f (Set.range fun i : ι => Finsupp.single i (d+1))
  have hs : ((fun m : ι →₀ ℕ => monomial m (1 : B)) ''
      Set.range (fun i : ι => Finsupp.single i (d+1))) =
      Set.range (fun i : ι => (X i : MvPolynomial ι B) ^ (d+1)) := by
    ext a
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, X_pow_eq_monomial⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, X_pow_eq_monomial.symm⟩
  rw [hs] at h
  rw [truncIdeal, h]
  simp only [Set.mem_range, exists_exists_eq_and, Finsupp.single_le_iff, Nat.succ_le_iff]

variable [Fintype ι]

/-- Coefficient of the top box monomial, descending from the polynomial ring. -/
noncomputable def top : Carrier ι B d →ₗ[B] B :=
  ((truncIdeal ι B d).restrictScalars B).liftQ
    (lcoeff B (Finsupp.equivFunOnFinite.symm fun _ : ι => d)) fun f hf => by
      change f.coeff _ = 0
      by_contra hn
      obtain ⟨i, hi⟩ := (mem_truncIdeal d f).mp hf _ (mem_support_iff.mpr hn)
      exact lt_irrefl d hi

/-- Coefficient on polynomial representatives. -/
theorem top_mk (f : MvPolynomial ι B) :
    top d (mk d f) = f.coeff (Finsupp.equivFunOnFinite.symm fun _ : ι => d) := rfl

private theorem prod_coord_eq_monomial (b : ι → ℕ) :
    (∏ i, coord d i ^ b i : Carrier ι B d) =
      mk d (monomial (Finsupp.equivFunOnFinite.symm b) 1) := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow]
  rfl

/-- The value of the top coefficient functional on every coordinate monomial. -/
theorem top_monomial (b : ι → ℕ) :
    top d (∏ i, coord d i ^ b i : Carrier ι B d) = if b = (fun _ => d) then 1 else 0 := by
  rw [prod_coord_eq_monomial, top_mk, coeff_monomial]
  simp

/-- Every polynomial with only terms of degree greater than the top degree is zero in the jet ring. -/
theorem high_degree_vanish {f : MvPolynomial ι B}
    (hf : f ∈ idealOfVars ι B ^ (Fintype.card ι * d + 1)) : mk d f = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_truncIdeal]
  intro m hm
  by_contra! h
  have hl := (mem_pow_idealOfVars_iff _ f).mp hf m hm
  rw [Finsupp.degree_eq_sum] at hl
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hu
  exact (Nat.not_succ_le_self _) (hl.trans (by simpa using hu))

/-- The top monomial in the jet ring. -/
noncomputable def socle : Carrier ι B d := ∏ i, coord d i ^ d

private theorem socle_rep_mem :
    (∏ i : ι, (X i : MvPolynomial ι B) ^ d) ∈ idealOfVars ι B ^ (Fintype.card ι * d) := by
  rw [prod_X_pow]
  by_cases h : (1 : B) = 0
  · simp [h]
  rw [monomial_mem_pow_idealOfVars_iff _ _ h, Finsupp.degree_eq_sum]
  simp

/-- Only the constant term of a polynomial survives multiplication by the socle. -/
theorem mul_socle (f : MvPolynomial ι B) :
    mk d f * socle (ι := ι) (B := B) d = algebraMap B _ (constantCoeff f) * socle d := by
  have h : f - C (constantCoeff f) ∈ idealOfVars ι B ^ 1 := by
    rw [mem_pow_idealOfVars_iff']
    intro m hm
    have hz : m = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
    simp [hz, constantCoeff_eq]
  have ht := Ideal.mul_mem_mul h (socle_rep_mem (ι := ι) (B := B) d)
  rw [← pow_add, Nat.add_comm 1] at ht
  have hv := high_degree_vanish d ht
  rw [map_mul, map_sub, sub_mul, sub_eq_zero] at hv
  change mk d f * (∏ i : ι, mk d (X i : MvPolynomial ι B) ^ d) =
    mk d (C (constantCoeff f)) * (∏ i : ι, mk d (X i : MvPolynomial ι B) ^ d)
  simpa only [map_prod, map_pow] using hv

end Residue.JetRing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueJetRingLinear
section
/-! # Discarding higher-order terms in the top coordinate product

In an h-dimensional box of truncation order d+1, every product of h coordinate
equations to the d-th power is determined by their linear terms when their constant
terms vanish. The proof tracks powers of the ideal of variables before quotienting.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.JetRing

open MvPolynomial
open scoped Classical

variable {ι B : Type*} [CommRing B] [Fintype ι]

/-- The degree-one part of an equation in the jet coordinates. -/
noncomputable def linearPart (f : MvPolynomial ι B) : MvPolynomial ι B :=
  ∑ i : ι, C (f.coeff (Finsupp.single i 1)) * X i

/-- Evaluating the linear part in the jet ring uses the linear coefficients as its row. -/
theorem mk_linearPart (d : ℕ) (f : MvPolynomial ι B) :
    mk d (linearPart f) = ∑ i, algebraMap B (Carrier ι B d) (f.coeff (Finsupp.single i 1)) *
      coord d i := by
  simp only [linearPart, map_sum, map_mul]
  rfl

private theorem linearPart_coeff (f : MvPolynomial ι B) (j : ι) :
    (linearPart f).coeff (Finsupp.single j 1) = f.coeff (Finsupp.single j 1) := by
  rw [linearPart, coeff_sum, Finset.sum_eq_single j]
  · simp [coeff_C_mul, coeff_X]
  · intro i _ hij
    rw [coeff_C_mul, coeff_X, ite_eq_right, mul_zero]
    intro hs
    have hh := DFunLike.congr_fun hs i
    simp [hij.symm] at hh
  · simp

private theorem linearPart_constant (f : MvPolynomial ι B) : constantCoeff (linearPart f) = 0 := by
  simp [linearPart, map_sum]

omit [Fintype ι] in
private theorem mem_variableIdeal_of_constant_zero (f : MvPolynomial ι B) (hf : constantCoeff f = 0) :
    f ∈ idealOfVars ι B := by
  rw [← pow_one (idealOfVars ι B), mem_pow_idealOfVars_iff']
  intro m hm
  have hz := (Finsupp.degree_eq_zero_iff m).mp (show Finsupp.degree m = 0 by omega)
  simpa only [hz, ← constantCoeff_eq] using hf

private theorem quadratic_error (f : MvPolynomial ι B) (hf : constantCoeff f = 0) :
    f - linearPart f ∈ idealOfVars ι B ^ 2 := by
  rw [mem_pow_idealOfVars_iff']
  intro m hm
  rcases eq_or_ne (Finsupp.degree m) 0 with h0 | hne
  · have hz := (Finsupp.degree_eq_zero_iff m).mp h0
    simp only [hz, ← constantCoeff_eq, map_sub, hf, linearPart_constant, sub_zero]
  · have hone : m.sum (fun _ n => n) = 1 := show Finsupp.degree m = 1 by omega
    obtain ⟨j, rfl⟩ := (Finsupp.sum_eq_one_iff m).mp hone
    rw [coeff_sub, linearPart_coeff, sub_self]

private theorem pow_error {R : Type*} [CommRing R] {I : Ideal R} {a b : R}
    (ha : a ∈ I) (hb : b ∈ I) (hab : a-b ∈ I ^ 2) (d : ℕ) :
    a ^ d - b ^ d ∈ I ^ (d+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ a, pow_succ b, show a ^ d * a - b ^ d * b =
      (a ^ d - b ^ d) * a + b ^ d * (a - b) by ring]
    apply Ideal.add_mem
    · simpa only [pow_succ] using Ideal.mul_mem_mul ih ha
    · simpa only [← pow_add] using Ideal.mul_mem_mul (Ideal.pow_mem_pow hb d) hab

omit [Fintype ι] in
private theorem product_error {R : Type*} [CommRing R] {I : Ideal R} (d : ℕ)
    (a b : ι → R) (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (hab : ∀ i, a i-b i ∈ I ^ 2) (s : Finset ι) :
    (∏ i ∈ s, a i ^ d) - (∏ i ∈ s, b i ^ d) ∈ I ^ (s.card * d + 1) := by
  have prod_mem (g : ι → R) (hg : ∀ i, g i ∈ I) (t : Finset ι) :
      (∏ i ∈ t, g i ^ d) ∈ I ^ (t.card * d) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul,
        Nat.add_comm, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hg i) _) ih
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    set A := ∏ j ∈ s, a j ^ d
    set B := ∏ j ∈ s, b j ^ d
    rw [show a i ^ d * A - b i ^ d * B = (a i ^ d - b i ^ d) * A + b i ^ d * (A-B) by ring]
    apply Ideal.add_mem
    · have h := Ideal.mul_mem_mul (pow_error (ha i) (hb i) (hab i) d) (prod_mem a ha s)
      rwa [← pow_add, show (d + 1) + s.card * d = (s.card + 1) * d + 1 by ring] at h
    · have h := Ideal.mul_mem_mul (Ideal.pow_mem_pow (hb i) d) ih
      rwa [← pow_add, show d + (s.card * d + 1) = (s.card + 1) * d + 1 by ring] at h

/-- The product of the full equations to power d agrees in the truncated box with
the product of their degree-one parts. -/
theorem prod_pow_eq_linear (d : ℕ) (g : ι → MvPolynomial ι B)
    (hg : ∀ i, constantCoeff (g i) = 0) :
    ∏ i, mk d (g i) ^ d = ∏ i, mk d (linearPart (g i)) ^ d := by
  have h := product_error d g (fun i => linearPart (g i))
    (fun i => mem_variableIdeal_of_constant_zero (g i) (hg i))
    (fun i => mem_variableIdeal_of_constant_zero _ (linearPart_constant (g i)))
    (fun i => quadratic_error (g i) (hg i)) Finset.univ
  rw [Finset.card_univ] at h
  have hz := high_degree_vanish d h
  rw [map_sub, sub_eq_zero, map_prod, map_prod] at hz
  simpa only [map_pow] using hz

end Residue.JetRing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueJetChange
section
/-!
# Reparametrizing the top coefficient of a differential jet

At characteristic `p` a jet substitution with zero constant coefficient
transforms the coefficient of degree `p−1` of a differential by the
`p`-th power of the linear coefficient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open Polynomial

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

private theorem top_monomial_change (T : K[X]) (hT : T.coeff 0 = 0) (j : ℕ) :
    (T ^ j * T.derivative).coeff (p - 1) =
      if j = p - 1 then (T.coeff 1) ^ p else 0 := by
  have hp := (Fact.out : p.Prime).pos
  have hd : p - 1 + 1 = p := Nat.sub_add_cancel hp
  rcases lt_trichotomy j (p - 1) with hj | rfl | hj
  · rw [ite_eq_right hj.ne]
    have hn : ((j+1 : ℕ) : K) ≠ 0 := by
      intro hj0
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega : j+1 < p)
        ((CharP.cast_eq_zero_iff K p _).mp hj0)
    have h := coeff_derivative (T ^ (j+1)) (p-1)
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, hd, CharP.cast_eq_zero K p, mul_zero, derivative_pow, Nat.add_sub_cancel,
      mul_assoc, coeff_C_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hn
  · obtain ⟨B, rfl⟩ := X_dvd_iff.mpr hT
    rw [ite_eq_left rfl, mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
    have hB : (X * B).coeff 1 = B.coeff 0 := by simp
    rw [hB, coeff_zero_eq_eval_zero, eval_mul, eval_pow, ← coeff_zero_eq_eval_zero,
      ← coeff_zero_eq_eval_zero, coeff_derivative, hB]
    simp [← pow_succ, hd]
  · obtain ⟨B, rfl⟩ := X_dvd_iff.mpr hT
    rw [ite_eq_right hj.ne', mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_right hj.not_ge]

/-- Substituting a local parameter in a differential preserves its top jet coefficient
up to the Frobenius of the Jacobian, even for a nonlinear substitution. -/
theorem top_jet_change (P T : K[X]) (hT : T.coeff 0 = 0) :
    ((P.comp T) * T.derivative).coeff (p - 1) = P.coeff (p-1) * (T.coeff 1)^p := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [add_mul, hP, hQ]
  | monomial j a =>
    rw [monomial_comp, mul_assoc, coeff_C_mul, top_monomial_change p T hT, coeff_monomial]
    by_cases h : j = p - 1 <;> simp [h]

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueSocle
section
/-!
# Jacobian determinant on truncated parameter jets

In characteristic `p`, a linear coordinate change multiplies the top monomial
in variables killed by `q = p^u` by its determinant to the power `q - 1`.
This is the parameter-coordinate calculation used when extracting a complete
intersection residue.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open Matrix
open scoped Matrix

variable {F R ι : Type*} [Field F] [CommRing R] [Algebra F R]
  [Fintype ι] [DecidableEq ι]

private def linearRows (A : Matrix ι ι F) (x : ι → R) (i : ι) : R :=
  ∑ j, algebraMap F R (A i j) * x j

omit [DecidableEq ι] in
private theorem linearRows_mul (A B : Matrix ι ι F) (x : ι → R) :
    linearRows (A * B) x = linearRows A (linearRows B x) := by
  funext i
  simp only [linearRows, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_comm

private theorem nilpotent_shear (d : ℕ) (x y c : R) (hy : y ^ (d + 1) = 0) :
    (x + c * y) ^ d * y ^ d = x ^ d * y ^ d := by
  obtain ⟨b, hb⟩ := sub_dvd_pow_sub_pow (x + c * y) x d
  rw [add_sub_cancel_left] at hb
  rw [← sub_eq_zero, ← sub_mul, hb, show c * y * b * y ^ d = c * b * y ^ (d+1) by ring,
    hy, mul_zero]

/-- The top monomial of the `q`-truncated coordinate ring transforms by `det(A)^(q-1)`.
The target may be any commutative algebra with the specified nilpotent coordinates. -/
theorem socle_determinant (p u : ℕ) [ExpChar R p] (A : Matrix ι ι F)
    (x : ι → R) (hx : ∀ i, x i ^ p ^ u = 0) :
    (∏ i, (∑ j, algebraMap F R (A i j) * x j) ^ (p ^ u - 1)) =
      algebraMap F R (A.det ^ (p ^ u - 1)) * ∏ i, x i ^ (p ^ u - 1) := by
  let d := p ^ u - 1
  have hq : d + 1 = p ^ u := Nat.sub_add_cancel (expChar_pow_pos R p u)
  let P := fun B : Matrix ι ι F ↦ ∀ (y : ι → R), (∀ i, y i ^ p ^ u = 0) →
    (∏ i, (linearRows B y i) ^ d) = algebraMap F R (B.det ^ d) * ∏ i, y i ^ d
  refine Matrix.diagonal_transvection_induction P A ?_ ?_ ?_ x hx
  · intro D _ y _
    have hd (i : ι) : linearRows (diagonal D) y i = algebraMap F R (D i) * y i := by
      simp [linearRows, diagonal_apply, apply_ite, ite_mul]
    simp only [hd, mul_pow, Finset.prod_mul_distrib, Matrix.det_diagonal, map_pow, map_prod,
      Finset.prod_pow]
  · intro t y hy
    have hrow (i : ι) : linearRows t.toMatrix y i =
        if i = t.i then y i + algebraMap F R t.c * y t.j else y i := by
      by_cases hi : i = t.i
      · subst i
        simp [linearRows, TransvectionStruct.toMatrix, transvection, Matrix.single_apply, Matrix.one_apply,
          add_mul, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single t.j]
        · simp
        · intro j _ hj
          simp [Ne.symm hj]
        · simp
      · simp [linearRows, TransvectionStruct.toMatrix, transvection, Matrix.one_apply, hi, Ne.symm hi,
          apply_ite, ite_mul]
    rw [t.det, one_pow, map_one, one_mul]
    let S : Finset ι := Finset.univ.erase t.i
    have hj : t.j ∈ S := Finset.mem_erase.mpr ⟨t.hij.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t.i),
      ← Finset.mul_prod_erase _ (fun i ↦ y i ^ d) (Finset.mem_univ t.i), hrow t.i, ite_eq_left rfl]
    have rest : (∏ i ∈ S, (linearRows t.toMatrix y i) ^ d) = ∏ i ∈ S, y i ^ d := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [hrow, ite_eq_right (Finset.mem_erase.mp hi).1]
    rw [rest, ← Finset.mul_prod_erase S (fun i ↦ y i ^ d) hj, ← mul_assoc, ← mul_assoc,
      nilpotent_shear d _ _ _ (hq ▸ hy t.j)]
  · intro A B hA hB y hy
    have hb (i : ι) : linearRows B y i ^ p ^ u = 0 := by
      change iterateFrobenius R p u (∑ j, algebraMap F R (B i j) * y j) = 0
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro j _
      change (algebraMap F R (B i j) * y j) ^ p ^ u = 0
      rw [mul_pow, hy j, mul_zero]
    dsimp only [P] at *
    rw [linearRows_mul, hA _ hb, hB _ hy, Matrix.det_mul, mul_pow, map_mul, mul_assoc]

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueJetJacobian
section
/-! # The Jacobian of the chart equations in the parameter jet

The time variable is evaluated in the coefficient ring, while each parameter
coordinate is its branch value plus an independent nilpotent increment. The
linear row of each translated equation is its evaluated Jacobian row. Their
product to the top power has just the expected determinant coefficient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.JetRing

open MvPolynomial Matrix
open scoped Classical

variable {ι E B F : Type*} [CommRing E] [CommRing B]

/-- The coefficient algebra embeds in every truncated box, including the empty box. -/
theorem algebraMap_injective (d : ℕ) : Function.Injective (algebraMap B (Carrier ι B d)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  change mk d (C b : MvPolynomial ι B) = 0 at hb
  by_contra h
  obtain ⟨i, hi⟩ := (mem_truncIdeal d (C b : MvPolynomial ι B)).mp
    (Ideal.Quotient.eq_zero_iff_mem.mp hb) 0 (mem_support_iff.mpr (by simpa using h))
  simp at hi

noncomputable def shiftedValue (a : Option ι → B) : Option ι → MvPolynomial ι B
  | none => C (a none)
  | some i => C (a (some i)) + X i

/-- Evaluate the time variable and translate all parameter variables by their branch values. -/
noncomputable def shiftChart (φ : E →+* B) (a : Option ι → B) :
    MvPolynomial (Option ι) E →+* MvPolynomial ι B :=
  eval₂Hom (C.comp φ) (shiftedValue a)

/-- Evaluating at zero increments recovers the original evaluation. -/
theorem shiftChart_constant (φ : E →+* B) (a : Option ι → B) (f : MvPolynomial (Option ι) E) :
    constantCoeff (shiftChart φ a f) = eval₂Hom φ a f := by
  have h : (constantCoeff : MvPolynomial ι B →+* B).comp (shiftChart φ a) = eval₂Hom φ a := by
    apply ringHom_ext
    · intro c
      simp [shiftChart]
    · rintro (_ | i) <;> simp [shiftChart, shiftedValue]
  exact DFunLike.congr_fun h f

private theorem shiftChart_pderiv (φ : E →+* B) (a : Option ι → B) (i : ι)
    (f : MvPolynomial (Option ι) E) :
    pderiv i (shiftChart φ a f) = shiftChart φ a (pderiv (some i) f) := by
  have hx (j : Option ι) :
      pderiv i (shiftChart φ a (X j)) = shiftChart φ a (pderiv (some i) (X j)) := by
    rcases j with _ | j
    · simp [shiftChart, shiftedValue]
    · by_cases h : j = i
      · subst j
        simp [shiftChart, shiftedValue]
      · simp [shiftChart, shiftedValue, h]
  induction f using MvPolynomial.induction_on with
  | C c => simp [shiftChart]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f j hf => simp only [map_mul, pderiv_mul, hf, hx, map_add]

/-- The coefficient of an individual parameter increment is the evaluated partial derivative. -/
theorem shiftChart_linear_coeff (φ : E →+* B) (a : Option ι → B)
    (f : MvPolynomial (Option ι) E) (i : ι) :
    (shiftChart φ a f).coeff (Finsupp.single i 1) = eval₂Hom φ a (pderiv (some i) f) := by
  rw [← shiftChart_constant, ← shiftChart_pderiv, constantCoeff_eq, coeff_pderiv]
  simp

variable [Fintype ι] [DecidableEq ι] [Field F]

/-- The matrix of the parameter derivatives, evaluated at a branch point. -/
noncomputable def chartJacobian (φ : E →+* F) (a : Option ι → F)
    (g : ι → MvPolynomial (Option ι) E) : Matrix ι ι F :=
  fun i j => eval₂Hom φ a (pderiv (some j) (g i))

/-- The top-power product of the chart equations in the parameter jet is their
Jacobian determinant to that power times the socle monomial. The coefficient
map ψ may itself be a Taylor homomorphism into a ring with nilpotents. -/
theorem shiftChart_product (p u : ℕ) [ExpChar B p] (φ : E →+* F) (ψ : F →+* B)
    (a : Option ι → F) (g : ι → MvPolynomial (Option ι) E) (hg : ∀ i, eval₂Hom φ a (g i) = 0) :
    ∏ i, mk (p ^ u - 1) (shiftChart (ψ.comp φ) (ψ ∘ a) (g i)) ^ (p ^ u - 1) =
      algebraMap B _ (ψ ((chartJacobian φ a g).det ^ (p ^ u - 1))) *
        socle (ι := ι) (B := B) (p ^ u - 1) := by
  let d := p ^ u - 1
  let G (i : ι) := shiftChart (ψ.comp φ) (ψ ∘ a) (g i)
  have hG (i : ι) : constantCoeff (G i) = 0 := by
    dsimp only [G]
    rw [shiftChart_constant]
    exact (map_eval₂Hom φ a ψ (g i)).symm.trans ((congrArg ψ (hg i)).trans ψ.map_zero)
  have hcoeff (i j : ι) : (G i).coeff (Finsupp.single j 1) = ψ (chartJacobian φ a g i j) := by
    dsimp only [G]
    rw [shiftChart_linear_coeff]
    exact (map_eval₂Hom φ a ψ (pderiv (some j) (g i))).symm
  let Q := Carrier ι B d
  let ρ : F →+* Q := (algebraMap B Q).comp ψ
  let : Algebra F Q := ρ.toAlgebra
  have : ExpChar Q p := expChar_of_injective_ringHom (algebraMap_injective d) p
  have hx (i : ι) : (coord d i : Q) ^ p ^ u = 0 := by
    simpa only [d, Nat.sub_add_cancel (expChar_pow_pos B p u)] using coord_pow (B := B) d i
  change ∏ i, mk d (G i) ^ d = _
  rw [prod_pow_eq_linear d G hG]
  simp only [mk_linearPart, hcoeff]
  exact socle_determinant p u (chartJacobian φ a g) (fun i => (coord d i : Q)) hx

/-- A further test polynomial contributes its constant term to the Jacobian coefficient. -/
theorem top_shiftChart_product (p u : ℕ) [ExpChar B p] (φ : E →+* F) (ψ : F →+* B)
    (a : Option ι → F) (g : ι → MvPolynomial (Option ι) E) (hg : ∀ i, eval₂Hom φ a (g i) = 0)
    (f : MvPolynomial ι B) :
    top (p ^ u - 1) ((∏ i, mk (p ^ u - 1) (shiftChart (ψ.comp φ) (ψ ∘ a) (g i)) ^
      (p ^ u - 1)) * mk (p ^ u - 1) f) =
      ψ ((chartJacobian φ a g).det ^ (p ^ u - 1)) * constantCoeff f := by
  rw [shiftChart_product p u φ ψ a g hg, mul_assoc, mul_comm (socle _), mul_socle,
    ← Algebra.smul_def, map_smul, ← Algebra.smul_def, map_smul]
  simp [socle, top_monomial]

end Residue.JetRing

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0017
section


-- SOURCE OAI.Computability.BorderVNP.CoverHeckeCorrespondence
section
/-!
# The Hecke correspondence on the frame quotient

Lemma 5.2 of the border lower-bound paper uses right cosets, written
`Γ ∖ G`. The branches at a representative `x` are indexed by the right
cosets of the intersection subgroup in `Γ`. Their **sum** descends
to the frame quotient. The branch indexed by the identity is left
translation by the particular element `z`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open Finset

variable {G : Type*} [Group G]

/-- The space of right cosets, with the subgroup acting on the left. -/
abbrev Cosets (Γ : Subgroup G) := Quotient (QuotientGroup.rightRel Γ)

/-- The right coset containing a representative. -/
abbrev coset (Γ : Subgroup G) (x : G) : Cosets Γ := Quotient.mk _ x

/-- The subgroup of `Γ` consisting of the elements conjugated back into `Γ` by `z`. -/
def intersection (Γ : Subgroup G) (z : G) : Subgroup Γ :=
  Γ.comap ((MulAut.conj z).toMonoidHom.comp Γ.subtype)

/-- Right multiplication acts on the right cosets by permutations. -/
def rightMul (Γ : Subgroup G) (y : G) : Cosets Γ ≃ Cosets Γ where
  toFun := Quotient.map (· * y) fun _ _ h => QuotientGroup.rightRel_apply.mpr (by
    simpa [mul_assoc] using QuotientGroup.rightRel_apply.mp h)
  invFun := Quotient.map (· * y⁻¹) fun _ _ h => QuotientGroup.rightRel_apply.mpr (by
    simpa [mul_assoc] using QuotientGroup.rightRel_apply.mp h)
  left_inv := by rintro ⟨x⟩; change coset _ (x * y * y⁻¹) = coset Γ x; simp
  right_inv := by rintro ⟨x⟩; change coset _ (x * y⁻¹ * y) = coset Γ x; simp

/-- The individual branches are independent of the representatives of their *indices*. -/
def branch (Γ : Subgroup G) (z x : G) : Cosets (intersection Γ z) → Cosets Γ :=
  Quotient.lift (fun a : Γ => coset Γ (z * a * x)) fun a b h => by
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    have hi := QuotientGroup.rightRel_apply.mp h
    change z * ((b : G) * (a : G)⁻¹) * z⁻¹ ∈ Γ at hi
    simpa [mul_assoc] using hi

/-- The identity-index branch recovers the action of `z`. -/
theorem branch_identity (Γ : Subgroup G) (z x : G) :
    branch Γ z x (coset (intersection Γ z) 1) = coset Γ (z * x) := by
  change coset Γ (z * 1 * x) = _
  rw [mul_one]

/-- Changing the frame representative permutes the branches. -/
theorem branch_translate (Γ : Subgroup G) (z x : G) (a : Γ)
    (i : Cosets (intersection Γ z)) :
    branch Γ z (a * x) i = branch Γ z x (rightMul (intersection Γ z) a i) := by
  rcases i with ⟨b⟩
  change coset Γ (z * b * (a * x)) = coset Γ (z * ((b * a : Γ) : G) * x)
  simp [mul_assoc]

/-- Any symmetric sum of branch values is invariant under changing the frame representative. -/
theorem sum_branches_translate {M : Type*} [AddCommMonoid M] (Γ : Subgroup G)
    (z x : G) [Fintype (Cosets (intersection Γ z))] (a : Γ) (f : Cosets Γ → M) :
    ∑ i, f (branch Γ z (a * x) i) = ∑ i, f (branch Γ z x i) := by
  simp_rw [branch_translate Γ z x a]
  exact Equiv.sum_comp (rightMul (intersection Γ z) a) (fun i => f (branch Γ z x i))

/-- The finite Hecke average on the actual quotient, with normalized weights. -/
noncomputable def average (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]
    (f : Cosets Γ → ℝ) : Cosets Γ → ℝ :=
  Quotient.lift (fun x => (Fintype.card (Cosets (intersection Γ z)) : ℝ)⁻¹ *
    ∑ i, f (branch Γ z x i)) fun a b h => by
      congr 1
      let γ : Γ := ⟨b * a⁻¹, QuotientGroup.rightRel_apply.mp h⟩
      have hγ : (γ : G) * a = b := by simp [γ]
      rw [← hγ]
      exact (sum_branches_translate Γ z a γ f).symm

/-- Evaluation of the descended average at a representative. -/
theorem average_coset (Γ : Subgroup G) (z x : G) [Fintype (Cosets (intersection Γ z))]
    (f : Cosets Γ → ℝ) :
    average Γ z f (coset Γ x) = (Fintype.card (Cosets (intersection Γ z)) : ℝ)⁻¹ *
      ∑ i, f (branch Γ z x i) := rfl

end Hecke

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverHeckeCorrespondenceWords
section
/-!
# Finite rational motions from the Cesàro averages

Expand the Hecke correspondence of §5.2 into words of each length
strictly smaller than the averaging length. Distinct samples can give the
same group element. Each sample has a specified rational weight.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open Finset

variable {G I : Type*} [Group G]

/-- A word acts first by its first listed motion and last by its last listed motion. -/
def motion (step : I → G) : (n : ℕ) → (Fin n → I) → G
  | 0, _ => 1
  | n+1, w => motion step n (Fin.tail w) * step (w 0)

/-- All words remain in the subgroup containing their steps. -/
theorem motion_mem (U : Subgroup G) (step : I → G) (h : ∀ i, step i ∈ U)
    (n : ℕ) (w : Fin n → I) : motion step n w ∈ U := by
  induction n with
  | zero => exact U.one_mem
  | succ n ih => exact U.mul_mem (ih _) (h _)

variable (Γ : Subgroup G) (z : G)

/-- A representative motion for each of the Hecke branches. -/
noncomputable def step (i : Cosets (intersection Γ z)) : G := z * (i.out : G)

/-- Evaluating a branch by the motion selected for its index. -/
theorem branch_step (x : G) (i : Cosets (intersection Γ z)) :
    branch Γ z x i = coset Γ (step Γ z i * x) := by
  rw [← Quotient.out_eq i] at ⊢
  change coset Γ (z * i.out * x) = _
  rw [Quotient.out_eq]
  rfl

variable [Fintype (Cosets (intersection Γ z))]

/-- The j-fold Hecke iterate on a frame is the uniform average over all words of length j. -/
theorem iterate_words (f : Cosets Γ → ℝ) (j : ℕ) (x : G) :
    (average Γ z)^[j] f (coset Γ x) =
      ((Fintype.card (Cosets (intersection Γ z)) : ℝ)⁻¹)^j *
        ∑ w : Fin j → Cosets (intersection Γ z), f (coset Γ (motion (step Γ z) j w * x)) := by
  induction j generalizing x with
  | zero => simp [motion]
  | succ j ih =>
    let I := Cosets (intersection Γ z)
    rw [Function.iterate_succ_apply', average_coset]
    simp_rw [branch_step, ih, ← mul_sum]
    rw [← mul_assoc, pow_succ']
    congr 1
    let e := Fin.consEquiv (n := j) (fun _ => I)
    rw [← Fintype.sum_prod_type', ← e.sum_comp]
    apply sum_congr rfl
    rintro ⟨a, w⟩ _
    simp [motion, e, Fin.consEquiv, mul_assoc]

/-- The finite sample space for a Cesàro average of positive length. -/
abbrev Samples (I : Type*) (n : ℕ) := (j : Fin (n+1)) × (Fin j.val → I)

/-- Exact rational weight of one sample: choose the length uniformly and then each letter uniformly. -/
def weight (I : Type*) [Fintype I] (n : ℕ) (s : Samples I n) : ℚ :=
  ((n : ℚ) + 1)⁻¹ * ((Fintype.card I : ℚ)⁻¹)^s.1.val

/-- These rational weights are positive. -/
theorem weight_pos [Fintype I] [Nonempty I] (n : ℕ) (s : Samples I n) :
    0 < weight I n s := by unfold weight; positivity

/-- The rational sample weights sum to one. -/
theorem sum_weight [Fintype I] [Nonempty I] (n : ℕ) :
    ∑ s : Samples I n, weight I n s = 1 := by
  rw [Fintype.sum_sigma]
  have hc : (Fintype.card I : ℚ) ≠ 0 := by positivity
  simp [weight, mul_comm, inv_pow, hc, ne_of_gt (by positivity : 0 < (n : ℚ) + 1)]

/-- The rational distribution acts on all frames by the same table of group elements. -/
theorem cesaro_words (f : Cosets Γ → ℝ) (n : ℕ) (x : G) :
    ((n : ℝ)+1)⁻¹ * ∑ j : Fin (n+1), (average Γ z)^[j.val] f (coset Γ x) =
      ∑ s : Samples (Cosets (intersection Γ z)) n,
        (weight _ n s : ℝ) * f (coset Γ (motion (step Γ z) s.1.val s.2 * x)) := by
  simp_rw [iterate_words, Fintype.sum_sigma, weight, Rat.cast_mul, Rat.cast_inv, Rat.cast_add,
    Rat.cast_pow, Rat.cast_natCast, Rat.cast_one, mul_sum, mul_assoc]
  push_cast
  rfl

end Hecke

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverHeckeCorrespondenceDomain
section
/-!
# Fundamental domains for the two finite covering maps

Given a tile with boundary representatives already assigned as in §5.1, taking
one translated copy for each right coset gives a fundamental domain for the
smaller group. Conjugation gives the second domain in the Hecke correspondence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open Set MeasureTheory
open scoped Pointwise ENNReal

variable {G : Type*} [Group G] (Γ : Subgroup G)

/-- Boundary ties are resolved so that every orbit meets the chosen domain exactly once. -/
def ExactTile (D : Set G) : Prop := ∀ x : G, ∃! a : Γ, (a : G) * x ∈ D

/-- The domain for a subgroup is assembled from translates indexed by its right cosets. -/
noncomputable def expandedTile (S : Subgroup Γ) (D : Set G) : Set G :=
  ⋃ i : Cosets S, (i.out : G) • D

private theorem mem_expanded (S : Subgroup Γ) (D : Set G) (x : G) :
    x ∈ expandedTile Γ S D ↔ ∃ i : Cosets S, (i.out : G)⁻¹ * x ∈ D := by
  simp [expandedTile, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]

/-- The translates making up the expanded domain are disjoint as sets. -/
theorem disjoint_expandedTile (S : Subgroup Γ) {D : Set G} (hd : ExactTile Γ D) :
    Pairwise (fun i j : Cosets S => Disjoint ((i.out : G) • D) ((j.out : G) • D)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  rw [Set.mem_smul_set_iff_inv_smul_mem] at hi hj
  have e : i.out⁻¹ = j.out⁻¹ := (hd x).unique hi hj
  exact hij (Quotient.out_injective (inv_inj.mp e))

/-- The expanded domain has a unique representative for the action of the smaller group. -/
theorem exact_expandedTile (S : Subgroup Γ) {D : Set G} (hd : ExactTile Γ D) (x : G) :
    ∃! h : S, ((h : Γ) : G) * x ∈ expandedTile Γ S D := by
  obtain ⟨a, ha, hu⟩ := hd x
  let i := coset S a⁻¹
  have hi : i.out * a ∈ S := by
    have e : coset S a⁻¹ = coset S i.out := (Quotient.out_eq i).symm
    simpa using QuotientGroup.rightRel_apply.mp (Quotient.exact e)
  let h : S := ⟨i.out * a, hi⟩
  refine ⟨h, (mem_expanded Γ S D _).mpr ⟨i, ?_⟩, ?_⟩
  · change (i.out : G)⁻¹ * (((i.out : G) * a) * x) ∈ D
    simpa [mul_assoc] using ha
  · intro k hk
    obtain ⟨j, hj⟩ := (mem_expanded Γ S D _).mp hk
    have he : j.out⁻¹ * (k : Γ) = a := hu _ (by simpa [mul_assoc] using hj)
    have hkj : (k : Γ) = j.out * a := by rw [← he]; simp
    have hji : j = i := by
      rw [← Quotient.out_eq j]
      apply Eq.symm
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      simp [← hkj]
    apply Subtype.ext
    simpa [h, hji] using hkj

variable [MeasurableSpace G] [MeasurableMul₂ G]

/-- The expanded domain is Borel whenever the chosen tile is Borel. -/
theorem measurableSet_expandedTile (S : Subgroup Γ) [Countable (Cosets S)]
    {D : Set G} (hD : MeasurableSet D) : MeasurableSet (expandedTile Γ S D) :=
  MeasurableSet.iUnion fun _ => hD.const_smul _

/-- The expanded domain is a measure-theoretic fundamental domain. -/
theorem fundamental_expandedTile (S : Subgroup Γ) [Countable (Cosets S)] {D : Set G}
    (hD : MeasurableSet D) (hd : ExactTile Γ D) (μ : Measure G) :
    IsFundamentalDomain S (expandedTile Γ S D) μ :=
  IsFundamentalDomain.mk' (measurableSet_expandedTile Γ S hD).nullMeasurableSet
    (exact_expandedTile Γ S hd)

/-- Conjugation identifies the two intersection subgroups. -/
def conjugateIndex (z : G) : intersection Γ z ≃* intersection Γ z⁻¹ where
  toFun h := ⟨⟨z * ((h : Γ) : G) * z⁻¹, h.property⟩, by
    change z⁻¹ * (z * ((h : Γ) : G) * z⁻¹) * z⁻¹⁻¹ ∈ Γ
    simp [mul_assoc]⟩
  invFun h := ⟨⟨z⁻¹ * ((h : Γ) : G) * z, by
    have hp := h.property
    change z⁻¹ * ((h : Γ) : G) * z⁻¹⁻¹ ∈ Γ at hp
    rwa [inv_inv] at hp⟩, by
    change z * (z⁻¹ * ((h : Γ) : G) * z) * z⁻¹ ∈ Γ
    simp [mul_assoc]⟩
  left_inv h := by ext; change z⁻¹ * (z * _ * z⁻¹) * z = _; simp [mul_assoc]
  right_inv h := by ext; change z * (z⁻¹ * _ * z) * z⁻¹ = _; simp [mul_assoc]
  map_mul' a b := by ext; change z * (_ * _) * z⁻¹ = (z * _ * z⁻¹) * (z * _ * z⁻¹); simp [mul_assoc]

/-- Translating the domain by `z` turns a domain for `H` into one for `z H z⁻¹`. -/
theorem fundamental_translatedTile (z : G) [Countable (Cosets (intersection Γ z))]
    {D : Set G} (hD : MeasurableSet D) (hd : ExactTile Γ D) (μ : Measure G) :
    IsFundamentalDomain (intersection Γ z⁻¹) (z • expandedTile Γ (intersection Γ z) D) μ := by
  apply IsFundamentalDomain.mk' ((measurableSet_expandedTile Γ _ hD).const_smul z).nullMeasurableSet
  intro x
  obtain ⟨a, ha, hu⟩ := exact_expandedTile Γ (intersection Γ z) hd (z⁻¹ * x)
  let e := conjugateIndex Γ z
  have he (b : intersection Γ z) :
      e b • x ∈ z • expandedTile Γ (intersection Γ z) D ↔
        ((b : Γ) : G) * (z⁻¹ * x) ∈ expandedTile Γ (intersection Γ z) D := by
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    change z⁻¹ * ((z * _ * z⁻¹) * x) ∈ _ ↔ _
    simp [mul_assoc]
  refine ⟨e a, (he a).mpr ha, ?_⟩
  intro b hb
  obtain ⟨b, rfl⟩ := e.surjective b
  exact congrArg e (hu b ((he b).mp hb))

end Hecke

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverHeckeCorrespondenceHaar
section
/-!
# Haar stationarity of the finite Hecke correspondence

For a Borel tile with boundary choices, the normalized quotient Haar measure is
the image of ambient Haar restricted to the tile. The integral comparison uses
the two explicit domains for the subgroup conjugated by `z`; it does not
require measure preservation of any individual branch on the base quotient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open MeasureTheory Finset Set
open scoped ENNReal Pointwise

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (Γ : Subgroup G) (μ : Measure G) [μ.IsMulLeftInvariant]

private theorem integral_expanded (S : Subgroup Γ) [Fintype (Cosets S)]
    {D : Set G} (hD : MeasurableSet D) (hd : ExactTile Γ D) (f : G → ℝ≥0∞) :
    ∫⁻ x in expandedTile Γ S D, f x ∂μ =
      ∑ i : Cosets S, ∫⁻ x in D, f ((i.out : G) * x) ∂μ := by
  rw [expandedTile, lintegral_iUnion (fun i : Cosets S => hD.const_smul (i.out : G))
    (disjoint_expandedTile Γ S hd), tsum_fintype]
  apply sum_congr rfl
  intro i _
  exact ((measurePreserving_smul (i.out : G) μ).setLIntegral_comp_emb
    (measurableEmbedding_const_smul _) f D).symm

variable (z : G) [Countable Γ] [Fintype (Cosets (intersection Γ z))]
    [Fintype (Cosets (intersection Γ z⁻¹))]

private theorem integral_correspondence {D : Set G} (hD : MeasurableSet D)
    (hd : ExactTile Γ D) (f : G → ℝ≥0∞) (hf : ∀ (a : Γ) x, f ((a : G) * x) = f x) :
    ∑ i : Cosets (intersection Γ z), ∫⁻ x in D, f (step Γ z i * x) ∂μ =
      (Fintype.card (Cosets (intersection Γ z⁻¹)) : ℝ≥0∞) * ∫⁻ x in D, f x ∂μ := by
  let E := expandedTile Γ (intersection Γ z) D
  let E' := expandedTile Γ (intersection Γ z⁻¹) D
  have hi := integral_expanded Γ μ (intersection Γ z) hD hd (fun x => f (z * x))
  have ht : ∫⁻ x in E, f (z * x) ∂μ = ∫⁻ x in z • E, f x ∂μ :=
    (measurePreserving_smul z μ).setLIntegral_comp_emb (measurableEmbedding_const_smul _) f E
  have he : ∫⁻ x in z • E, f x ∂μ = ∫⁻ x in E', f x ∂μ :=
    (fundamental_translatedTile Γ z hD hd μ).setLIntegral_eq
      (fundamental_expandedTile Γ _ hD hd μ) f (fun a x => hf a.val x)
  have hj := integral_expanded Γ μ (intersection Γ z⁻¹) hD hd f
  simpa [step, mul_assoc, hf, E, E', nsmul_eq_mul] using hi.symm.trans (ht.trans (he.trans hj))

/-- Conjugate subgroups in the Hecke correspondence have equal indices in the lattice.
Here the ambient Haar measure is scaled to assign mass one to the base tile. -/
theorem card_intersection_inv {D : Set G} (hD : MeasurableSet D) (hd : ExactTile Γ D)
    (hn : μ D = 1) :
    Fintype.card (Cosets (intersection Γ z)) = Fintype.card (Cosets (intersection Γ z⁻¹)) := by
  have h := integral_correspondence Γ μ z hD hd (fun _ => 1) (fun _ _ => rfl)
  simpa [hn] using h

/-- Integrating the unnormalized Hecke sum over a fundamental domain multiplies the
integral of a nonnegative observable by the covering index. -/
theorem stationary_branch_integrals {D : Set G} (hD : MeasurableSet D)
    (hd : ExactTile Γ D) (hn : μ D = 1) (f : Cosets Γ → ℝ≥0∞) :
    ∑ i : Cosets (intersection Γ z), ∫⁻ x in D, f (branch Γ z x i) ∂μ =
      (Fintype.card (Cosets (intersection Γ z)) : ℝ≥0∞) * ∫⁻ x in D, f (coset Γ x) ∂μ := by
  simp_rw [branch_step]
  rw [card_intersection_inv Γ μ z hD hd hn]
  apply integral_correspondence Γ μ z hD hd (fun x => f (coset Γ x))
  intro a x
  apply congrArg f
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  simp

/-- The Haar measure on the frame quotient obtained from a fundamental tile. -/
noncomputable def tileHaar (D : Set G) : Measure (Cosets Γ) :=
  (μ.restrict D).map (coset Γ)

/-- The finite branch images of a tile, counted with multiplicity, give exactly
the index times the quotient Haar measure. -/
theorem sum_map_branches {D : Set G} (hD : MeasurableSet D)
    (hd : ExactTile Γ D) (hn : μ D = 1) :
    ∑ i : Cosets (intersection Γ z), (μ.restrict D).map (fun x => branch Γ z x i) =
      Fintype.card (Cosets (intersection Γ z)) • tileHaar Γ μ D := by
  ext A hA
  have hc : Measurable (coset Γ) := measurable_quotient_mk' (s := QuotientGroup.rightRel Γ)
  have hb (i : Cosets (intersection Γ z)) : Measurable (fun x => branch Γ z x i) := by
    simp_rw [branch_step]
    exact hc.comp (measurable_const_mul _)
  have hm := stationary_branch_integrals Γ μ z hD hd hn (A.indicator (fun _ => 1))
  have measure_preimage (g : G → Cosets Γ) (hg : Measurable g) :
      (∫⁻ x in D, A.indicator (fun _ => (1 : ℝ≥0∞)) (g x) ∂μ) =
        μ.restrict D (g ⁻¹' A) := by
    have eqfn : (fun x => A.indicator (fun _ => (1 : ℝ≥0∞)) (g x)) =
        (g ⁻¹' A).indicator (fun _ => 1) := by
      ext x
      by_cases h : g x ∈ A <;> simp [Set.indicator, h]
    rw [eqfn, lintegral_indicator (hA.preimage hg)]
    simp
  rw [measure_preimage (coset Γ) hc] at hm
  simp_rw [measure_preimage (fun x => branch Γ z x _) (hb _)] at hm
  simpa [_root_.sum_apply, Measure.map_apply, hb, hc, hA, tileHaar, _root_.smul_apply,
    nsmul_eq_mul] using hm

/-- Haar stationarity for the actual normalized real Hecke operator. -/
theorem integral_average {D : Set G} (hD : MeasurableSet D) (hd : ExactTile Γ D)
    (hn : μ D = 1) (f : Cosets Γ → ℝ) (hf : Measurable f)
    (hi : Integrable f (tileHaar Γ μ D)) :
    ∫ x, average Γ z f x ∂(tileHaar Γ μ D) = ∫ x, f x ∂(tileHaar Γ μ D) := by
  let I := Cosets (intersection Γ z)
  let ψ (i : I) (x : G) := branch Γ z x i
  let ν (i : I) := (μ.restrict D).map (ψ i)
  let m := tileHaar Γ μ D
  have hc : Measurable (coset Γ) := measurable_quotient_mk' (s := QuotientGroup.rightRel Γ)
  have hψ (i : I) : Measurable (ψ i) := by
    simp only [ψ, branch_step]
    exact hc.comp (measurable_const_mul _)
  have hmeas : Measurable (average Γ z f) := by
    apply measurable_from_quotient.mpr
    change Measurable (fun x => (Fintype.card I : ℝ)⁻¹ * ∑ i, f (ψ i x))
    exact measurable_const.mul (Finset.measurable_fun_sum _ (fun i _ => hf.comp (hψ i)))
  have hsum : ∑ i, ν i = (Fintype.card I : ℝ≥0∞) • m := by
    rw [Nat.cast_smul_eq_nsmul]
    exact sum_map_branches Γ μ z hD hd hn
  have hiν (i : I) : Integrable f (ν i) := by
    have h := hi.smul_measure (ENNReal.natCast_ne_top (Fintype.card I))
    change Integrable f ((Fintype.card I : ℝ≥0∞) • m) at h
    rw [← hsum, integrable_finsetSum_measure] at h
    exact h i (mem_univ i)
  have hind : Nonempty I := ⟨coset (intersection Γ z) 1⟩
  have hnI : (Fintype.card I : ℝ) ≠ 0 := by positivity
  change ∫ x, average Γ z f x ∂((μ.restrict D).map (coset Γ)) = ∫ x, f x ∂m
  rw [integral_map hc.aemeasurable hmeas.aestronglyMeasurable]
  change ∫ x in D, (Fintype.card I : ℝ)⁻¹ * ∑ i, f (ψ i x) ∂μ = _
  rw [integral_const_mul, integral_finsetSum (f := fun i x => f (ψ i x)) univ (fun i _ => (hiν i).comp_measurable (hψ i))]
  have hmap (i : I) : ∫ x in D, f (ψ i x) ∂μ = ∫ x, f x ∂(ν i) :=
    (integral_map (hψ i).aemeasurable (hiν i).aestronglyMeasurable).symm
  simp_rw [hmap]
  rw [← integral_finsetSum_measure (fun i _ => hiν i), hsum, integral_smul_measure]
  simp [hnI]

end Hecke

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeck
section
/-!
# Conditioning a deck translation on its residue

For the congruence quotient in §5.3 of *An explicit VNP family requires
superpolynomial border circuit size over every field*, the finite group
calculation works for any surjection of finite groups. The correlation on
a chosen residue is obtained from the two residue histograms. In §6 the
residues are refined one level at a time by minimizing this rational score.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverDeck

open Finset

variable {G H J : Type*} [Fintype G] [Fintype H] [DecidableEq H]

/-- The addresses with specified residue. -/
def fiber (π : G → H) (c : H) : Finset G :=
  univ.filter (fun x => π x = c)

/-- Sum of the entries whose addresses reduce to the given residue. -/
def histogram {R : Type*} [AddCommMonoid R] (π : G → H) (A : G → R) (c : H) : R :=
  ∑ x ∈ fiber π c, A x

/-- Uniform rational expectation conditional on one residue. -/
def residueMean (π : G → H) (f : G → ℚ) (c : H) : ℚ :=
  histogram π f c / (fiber π c).card

omit [Fintype H] in
private theorem nonempty_fiber (p : G → H) (hp : Function.Surjective p) (t : H) :
    (fiber p t).Nonempty := by
  obtain ⟨x, hx⟩ := hp t
  exact ⟨x, by simp [fiber, hx]⟩

section Group

variable [Group G] [Group H]

omit [Fintype H] in
private theorem sum_translate (π : G →* H) (A : G → ℚ) (c : H) (x : G) :
    (∑ h ∈ fiber π c, A (h * x)) = histogram π A (c * π x) := by
  apply sum_bij' (fun h _ => h * x) (fun y _ => y * x⁻¹)
  · intro h hh
    simp [fiber, map_mul, (mem_filter.mp hh).2]
  · intro y hy
    simp [fiber, map_mul, (mem_filter.mp hy).2]
  · intros; simp
  · intros; simp
  · intros; rfl

omit [Fintype H] in
/-- Each nonempty deck residue contains as many elements as the kernel. -/
theorem fiber_card_eq_kernel (π : G →* H) (hπ : Function.Surjective π) (c : H) :
    (fiber π c).card = (fiber π 1).card := by
  obtain ⟨x, rfl⟩ := hπ c
  have hc := sum_translate π (fun _ => 1) 1 x
  simpa [histogram, eq_comm] using hc

/-- Lemma 5.3. The expectation of the translated dot product on a fixed deck
residue is the dot product of two histograms divided by the kernel order. -/
theorem residueMean_correlation (π : G →* H) (hπ : Function.Surjective π)
    (A B : G → ℚ) (c : H) :
    residueMean π (fun h => ∑ x, A (h * x) * B x) c =
      (∑ v : H, histogram π A (c * v) * histogram π B v) / (fiber π 1).card := by
  unfold residueMean histogram
  rw [fiber_card_eq_kernel π hπ c]
  congr 1
  rw [sum_comm]
  simp_rw [← sum_mul, sum_translate π A c]
  rw [← sum_fiberwise univ π (fun x => histogram π A (c * π x) * B x)]
  apply sum_congr rfl
  intro v _
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]
  rfl

end Group

variable [DecidableEq J]

private theorem sum_children {R : Type*} [AddCommMonoid R] (π : G → H) (ρ : H → J)
    (f : G → R) (c : J) :
    (∑ v ∈ fiber ρ c, histogram π f v) = histogram (ρ ∘ π) f c := by
  unfold histogram fiber
  exact sum_fiberwise_eq_sum_filter univ _ π f |>.trans (by simp)

/-- Refining the residue of a uniform translation. Among the children of a
given residue one minimizes the exact rational conditional expectation and
attains a score at most the parent's. This applies to every level of the
congruence tower, including the last level of individual translations. -/
theorem exists_minimizing_child (π : G → H) (hπ : Function.Surjective π)
    (ρ : H → J) (hρ : Function.Surjective ρ) (f : G → ℚ) (c : J) :
    ∃ v ∈ fiber ρ c,
      (∀ w ∈ fiber ρ c, residueMean π f v ≤ residueMean π f w) ∧
        residueMean π f v ≤ residueMean (ρ ∘ π) f c := by
  obtain ⟨v, hv, hmin⟩ := exists_min_image (fiber ρ c) (residueMean π f) (nonempty_fiber ρ hρ c)
  refine ⟨v, hv, hmin, ?_⟩
  have hcard (w : H) : 0 < ((fiber π w).card : ℚ) := by
    exact_mod_cast card_pos.mpr (nonempty_fiber π hπ w)
  have htotal : 0 < ((fiber (ρ ∘ π) c).card : ℚ) := by
    exact_mod_cast card_pos.mpr (nonempty_fiber _ (hρ.comp hπ) c)
  have hsum (w : H) (hw : w ∈ fiber ρ c) :
      histogram π (fun _ => residueMean π f v) w ≤ histogram π f w := by
    simpa [histogram, nsmul_eq_mul, mul_comm] using
      (le_div_iff₀ (hcard w)).mp (hmin w hw)
  have hall := sum_le_sum hsum
  rw [sum_children, sum_children] at hall
  apply (le_div_iff₀ htotal).2
  simpa [histogram, nsmul_eq_mul, mul_comm] using hall

end CoverDeck

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckSelection
section
/-!
# Choosing deck digits by the exact squared-deviation score

For one finite candidate motion on p. 21, the centered norm is independent
of the subsequent deck translation. Only correlations between the previously
selected arrays and the translated candidate contribute to the varying term.
This module computes the exact conditional expected increment from residue
histograms and proves that a deterministic minimum on each list of children
preserves the parent's bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverDeck

open Finset

variable {G H J B : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
  [DecidableEq H] [Fintype B]

/-- The increment of the squared deviation when the next pack is moved by
translation `h`. Its mean at a relative bin `b` is uniform in the tile. -/
def increment (prior candidate : B → G → ℚ) (mean : B → ℚ) (h : G) : ℚ :=
  ∑ b, ∑ x,
    ((candidate b (h * x) - mean b)^2 +
      2 * prior b x * (candidate b (h * x) - mean b))

/-- The part of the increment invariant under the deck translation. -/
def offset (prior candidate : B → G → ℚ) (mean : B → ℚ) : ℚ :=
  ∑ b, ∑ x, ((candidate b x - mean b)^2 - 2 * prior b x * mean b)

omit [Fintype H] in
private theorem increment_expand (prior candidate : B → G → ℚ) (mean : B → ℚ) (h : G) :
    increment prior candidate mean h = offset prior candidate mean +
      2 * ∑ b, ∑ x, candidate b (h * x) * prior b x := by
  simp only [increment, offset, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  have hinv :
      (∑ x, (candidate b (h * x) - mean b)^2) = ∑ x, (candidate b x - mean b)^2 :=
    Equiv.sum_comp (Equiv.mulLeft h) (fun x => (candidate b x - mean b)^2)
  calc
    _ = (∑ x, (candidate b (h * x) - mean b)^2) -
        (∑ x, 2 * prior b x * mean b) +
        ∑ x, 2 * (candidate b (h * x) * prior b x) := by
      rw [← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [hinv, ← sum_sub_distrib, ← sum_add_distrib]

/-- The rational score evaluated for a residue, using two histograms for each
relative bin and a common kernel denominator. -/
def conditionalScore (π : G →* H) (prior candidate : B → G → ℚ) (mean : B → ℚ)
    (c : H) : ℚ :=
  offset prior candidate mean + 2 *
    ∑ b, (∑ v, histogram π (candidate b) (c * v) * histogram π (prior b) v) /
      (fiber π 1).card

/-- The computed score is the actual conditional expected increase of the
squared deviation used to choose motions in §6. -/
theorem conditionalScore_eq (π : G →* H) (hπ : Function.Surjective π)
    (prior candidate : B → G → ℚ) (mean : B → ℚ) (c : H) :
    conditionalScore π prior candidate mean c =
      residueMean π (increment prior candidate mean) c := by
  unfold conditionalScore
  simp_rw [← residueMean_correlation π hπ]
  simp_rw [residueMean, histogram, increment_expand]
  rw [sum_add_distrib, sum_const, ← mul_sum, sum_comm]
  have hk : (fiber π c).card ≠ 0 := by
    obtain ⟨x, hx⟩ := hπ c
    exact card_ne_zero.mpr ⟨x, by simp [fiber, hx]⟩
  have hn : ((fiber π c).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hn, mul_div_assoc]
  simp only [div_eq_mul_inv, sum_mul]

/-- Choose the first minimum from an ordered list of children. -/
def chooseResidue (score : H → ℚ) (children : List H) : Option H :=
  children.argmin score

/-- The deterministic choice computed from the histograms is a child and its
expected squared-deviation increment is no greater than at the previous level. -/
theorem chooseResidue_le_parent [DecidableEq J] (π : G →* H) (hπ : Function.Surjective π)
    (ρ : H → J) (hρ : Function.Surjective ρ) (prior candidate : B → G → ℚ) (mean : B → ℚ)
    (c : J) (children : List H) (hchildren : ∀ v, v ∈ children ↔ ρ v = c) :
    ∃ v, chooseResidue (conditionalScore π prior candidate mean) children = some v ∧
      ρ v = c ∧ residueMean π (increment prior candidate mean) v ≤
        residueMean (ρ ∘ π) (increment prior candidate mean) c := by
  obtain ⟨w, hw, _, hwle⟩ :=
    exists_minimizing_child (⇑π) hπ ρ hρ (increment prior candidate mean) c
  have hw' : w ∈ children := (hchildren w).2 (mem_filter.mp hw).2
  cases hh : children.argmin (conditionalScore π prior candidate mean) with
  | none =>
    exact False.elim (List.not_mem_nil (List.argmin_eq_none.mp hh ▸ hw'))
  | some v =>
    refine ⟨v, hh, (hchildren v).mp (List.argmin_mem hh), ?_⟩
    have hle := List.le_of_mem_argmin hw' hh
    rw [conditionalScore_eq π hπ, conditionalScore_eq π hπ] at hle
    exact hle.trans hwle

end CoverDeck

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckScoreMath
section
/-! # Comparing the natural dot products with the exact conditional variance score

The old centered array is its nonnegative physical count minus a binwise rational mean.
The omitted mean contributes the same amount for every possible translation. Thus
sorting by unsigned integer dot products orders the actual rational conditional scores.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

open CoverDeck Finset

variable {B G H : Type*} [Fintype B] [Fintype G] [Fintype H] [DecidableEq H] [Group G] [Group H]

/-- The natural numerator formed from raw physical count arrays. -/
def numerator (π : G →* H) (A C : B → G → ℕ) (c : H) : ℕ :=
  ∑ b, ∑ v, histogram π (C b) (c*v) * histogram π (A b) v

omit [Fintype B] [Fintype H] in
private theorem shifted_hist (π : G →* H) (hπ : Function.Surjective π) (f : G → ℕ)
    (s : ℚ) (v : H) : histogram π (fun g => (f g : ℚ) - s) v =
      ((histogram π f v : ℕ) : ℚ) - (fiber π 1).card * s := by
  simp only [histogram, sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.cast_sum]
  rw [fiber_card_eq_kernel π hπ v]

omit [Fintype B] [Fintype H] in
private theorem cast_hist (π : G →* H) (f : G → ℕ) (v : H) :
    histogram π (fun g => (f g : ℚ)) v = ((histogram π f v : ℕ) : ℚ) := by
  simp [histogram]

private theorem dot_shift (π : G →* H) (hπ : Function.Surjective π) (A C : G → ℕ) (s : ℚ) (c : H) :
    (∑ v, histogram π (fun g => (C g : ℚ)) (c*v) * histogram π (fun g => (A g : ℚ) - s) v) =
      ((∑ v, histogram π C (c*v)*histogram π A v : ℕ) : ℚ) -
        (∑ v, ((histogram π C v : ℕ) : ℚ)) * ((fiber π 1).card * s) := by
  simp only [cast_hist, shifted_hist π hπ, mul_sub, sum_sub_distrib, ← sum_mul, Nat.cast_sum, Nat.cast_mul]
  have he : (∑ i, ((histogram π C (c*i) : ℕ) : ℚ)) = ∑ i, ((histogram π C i : ℕ) : ℚ) :=
    Equiv.sum_comp (Equiv.mulLeft c) (fun v => ((histogram π C v : ℕ) : ℚ))
  rw [he]

/-- For a fixed candidate the exact rational score equals a translation-independent
offset plus a positive multiple of the nonnegative integer numerator. -/
theorem score_affine (π : G →* H) (hπ : Function.Surjective π) (A C : B → G → ℕ)
    (base mean : B → ℚ) :
    ∃ K : ℚ, ∀ c, conditionalScore π (fun b g => (A b g : ℚ) - base b)
      (fun b g => (C b g : ℚ)) mean c = K + 2 * (numerator π A C c : ℚ) / (fiber π 1).card := by
  let den : ℚ := (fiber π 1).card
  refine ⟨offset (fun b g => (A b g : ℚ) - base b) (fun b g => (C b g : ℚ)) mean -
    2 * (∑ b, (∑ v, ((histogram π (C b) v : ℕ) : ℚ)) * (den * base b)) / den, ?_⟩
  intro c
  simp only [conditionalScore, dot_shift π hπ, div_eq_mul_inv, ← sum_mul, sum_sub_distrib,
    numerator, Nat.cast_sum, Nat.cast_mul, den]
  ring

/-- The order computed from the unsigned dot products is exactly the order used by
the paper's conditional-expectation rule on centered arrays, ties included. -/
theorem score_le_iff (π : G →* H) (hπ : Function.Surjective π) (A C : B → G → ℕ)
    (base mean : B → ℚ) (c d : H) :
    conditionalScore π (fun b g => (A b g : ℚ) - base b) (fun b g => (C b g : ℚ)) mean c ≤
      conditionalScore π (fun b g => (A b g : ℚ) - base b) (fun b g => (C b g : ℚ)) mean d ↔
      numerator π A C c ≤ numerator π A C d := by
  obtain ⟨K,h⟩ := score_affine π hπ A C base mean
  have hn : 0 < (fiber π 1).card := Finset.card_pos.mpr ⟨1, by simp [fiber]⟩
  rw [h c, h d, add_le_add_iff_left, div_le_div_iff_of_pos_right (show (0:ℚ) < (fiber π 1).card by exact_mod_cast hn),
    mul_le_mul_iff_right₀ (show (0:ℚ) < 2 by norm_num), Nat.cast_le]

/-- The same comparison orders the actual conditional expected squared deviations. -/
theorem expected_le_iff (π : G →* H) (hπ : Function.Surjective π) (A C : B → G → ℕ)
    (base mean : B → ℚ) (c d : H) :
    residueMean π (increment (fun b g => (A b g : ℚ) - base b) (fun b g => (C b g : ℚ)) mean) c ≤
      residueMean π (increment (fun b g => (A b g : ℚ) - base b) (fun b g => (C b g : ℚ)) mean) d ↔
      numerator π A C c ≤ numerator π A C d := by
  rw [← conditionalScore_eq π hπ, ← conditionalScore_eq π hπ]
  exact score_le_iff π hπ A C base mean c d

end PackedDeckScore

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckCandidateMath
section
/-! # Exact finite-candidate comparison before deck refinement

For different candidates the centered norm in §6 varies. A full first-level
score retains the sum of squares, the translated correlation and the rational
mean correction. Positive and negative integer numerators are kept separately.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open CoverDeck Finset

variable {B G : Type*} [Fintype B] [Fintype G] [Group G]

/-- The positive terms in the cleared-denominator score for one finite candidate. -/
def positive (D : ℕ) (A C : B → G → ℕ) : ℕ :=
  ∑ t, (D * Fintype.card G * (∑ g, C t g * C t g) +
    2*D*(∑ g, A t g)*(∑ g, C t g))

/-- Cleared-denominator contribution of the previously centered mean plus the current mean. -/
def negative (T : B → ℕ) (C : B → G → ℕ) : ℕ :=
  ∑ t, 2*Fintype.card G * T t * ∑ g, C t g

/-- The exact score of a candidate before its deck digits are exposed. -/
def uniformScore (A C : B → G → ℕ) (base mean : B → ℚ) : ℚ :=
  (∑ h, increment (fun b g => (A b g : ℚ) - base b)
    (fun b g => (C b g : ℚ)) mean h) / Fintype.card G

private theorem unshifted (A C : B → G → ℕ) (base mean : B → ℚ) :
    uniformScore A C base mean =
      ∑ t, ((∑ g, (((C t g : ℚ) - mean t)^2 - 2*((A t g : ℚ) - base t)*mean t)) +
        2*((∑ g, (C t g : ℚ)) * ((∑ g, (A t g : ℚ)) - Fintype.card G * base t) / Fintype.card G)) := by
  let π : G →* PUnit.{1} := 1
  have hπ : Function.Surjective π := fun v => ⟨1, Subsingleton.elim ..⟩
  have h := conditionalScore_eq π hπ (fun b g => (A b g : ℚ) - base b)
    (fun b g => (C b g : ℚ)) mean PUnit.unit
  have hf (u : PUnit.{1}) : fiber π u = Finset.univ := by ext; simp [fiber]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simpa only [uniformScore, conditionalScore, offset, residueMean, histogram, hf, Finset.card_univ,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Fintype.card_unique, Nat.cast_one, one_mul] using h.symm

omit [Fintype B] [Group G] in
private theorem squareSum (A C : G → ℕ) (base mean : ℚ) :
    (∑ g, (((C g : ℚ)-mean)^2 - 2*((A g : ℚ)-base)*mean)) =
      (∑ g, (C g : ℚ)*(C g : ℚ)) - 2*(∑ g, (C g : ℚ))*mean +
        (Fintype.card G : ℚ)*mean^2 - 2*((∑ g, (A g : ℚ)) - Fintype.card G * base)*mean := by
  have term (g) : (((C g : ℚ)-mean)^2 - 2*((A g : ℚ)-base)*mean) =
      ((C g : ℚ)*(C g : ℚ) - (C g : ℚ)*(2*mean) + mean^2) - ((A g : ℚ)-base)*(2*mean) := by ring
  simp only [term, sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The exact rational score after multiplication by the common positive denominator
differs from the signed integer numerator by a candidate-independent constant. -/
theorem scaled_eq (D : ℕ) (T : B → ℕ) (A : B → G → ℕ) (base mean : B → ℚ)
    (hT : ∀ t, (D : ℚ)*(base t + mean t) = (T t : ℚ)) :
    ∃ K : ℚ, ∀ C : B → G → ℕ,
      (D : ℚ)*Fintype.card G * uniformScore A C base mean =
        K + ((positive D A C : ℕ) : ℚ) - ((negative T C : ℕ) : ℚ) := by
  let n : ℚ := Fintype.card G
  have hn : n ≠ 0 := by dsimp [n]; exact_mod_cast (Fintype.card_pos (α := G)).ne'
  refine ⟨∑ t, (D : ℚ)*n*(n*mean t^2 - 2*((∑ g, (A t g : ℚ))-n*base t)*mean t), ?_⟩
  intro C
  rw [unshifted, positive, negative]
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  rw [squareSum, ← hT t]
  change (D : ℚ)*n * (((∑ g, (C t g : ℚ)*(C t g : ℚ)) - 2*(∑ g, (C t g : ℚ))*mean t +
    n*mean t^2 - 2*((∑ g, (A t g : ℚ)) - n*base t)*mean t) +
    2*((∑ g, (C t g : ℚ))*((∑ g, (A t g : ℚ)) - n*base t)/n)) = _
  dsimp only [n] at hn ⊢
  field_simp
  ring

/-- Cross-addition of the two unsigned channels compares the complete rational scores. -/
theorem score_le_iff (D : ℕ) (hD : 0 < D) (T : B → ℕ) (A C C' : B → G → ℕ)
    (base mean : B → ℚ) (hT : ∀ t, (D : ℚ)*(base t+mean t) = T t) :
    uniformScore A C base mean ≤ uniformScore A C' base mean ↔
      positive D A C + negative T C' ≤ positive D A C' + negative T C := by
  obtain ⟨K,hK⟩ := scaled_eq D T A base mean hT
  have hn : (0:ℚ) < Fintype.card G := by exact_mod_cast (Fintype.card_pos (α := G))
  have hd : (0:ℚ) < D := by exact_mod_cast hD
  rw [← mul_le_mul_iff_right₀ (mul_pos hd hn), hK C, hK C']
  constructor
  · intro h
    exact_mod_cast (show ((positive D A C : ℕ) : ℚ) + negative T C' ≤
      ((positive D A C' : ℕ) : ℚ) + negative T C by linarith)
  · intro h
    have h' : ((positive D A C : ℕ) : ℚ) + negative T C' ≤ ((positive D A C' : ℕ) : ℚ) + negative T C := by
      exact_mod_cast h
    linarith

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckMeanMath
section
/-! # Integer numerators for the pack means

A fixed finite rational candidate distribution admits integer weights with
one positive denominator. Uniform deck posttranslation makes its mean
independent of the destination tile. Consequently the running mean
numerator needs only one weighted sum of the candidate bin totals per pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckMean

variable {J B G : Type*} [Fintype J]

/-- Common natural numerators for a finite rational probability distribution,
including candidates of probability zero. Their sum is the denominator. -/
theorem common_probability_denominator (prob : J → ℚ) (hn : ∀ c, 0 ≤ prob c)
    (hs : ∑ c, prob c = 1) :
    ∃ (P : ℕ) (pnum : J → ℕ), 0 < P ∧ ∑ c, pnum c = P ∧
      (∀ c, prob c = (pnum c : ℚ)/P) ∧ ∀ c, pnum c ≤ P := by
  let P := ∏ c, (prob c).den
  let pnum (c : J) := (prob c).num.natAbs * (P / (prob c).den)
  have hp : 0 < P := Finset.prod_pos (fun c _ => (prob c).den_pos)
  have hcast (c : J) : (pnum c : ℚ) = P * prob c := by
    have hdiv : (prob c).den ∣ P :=
      Finset.dvd_prod_of_mem (fun j : J => (prob j).den) (Finset.mem_univ c)
    have habs : ((prob c).num.natAbs : ℚ) = ((prob c).num : ℚ) := by
      simpa only [Int.cast_natCast] using congrArg (fun n : ℤ => (n : ℚ))
        (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hn c)))
    dsimp only [pnum]
    rw [Nat.cast_mul,Nat.cast_div_charZero hdiv,habs]
    calc
      _ = (P : ℚ) * (((prob c).num : ℚ) / (prob c).den) := by ring
      _ = _ := by rw [Rat.num_div_den]
  have hsum : ∑ c, pnum c = P := by
    have he : (∑ c, (pnum c : ℚ)) = P := by simp_rw [hcast]; rw [← Finset.mul_sum,hs,mul_one]
    exact_mod_cast he
  refine ⟨P,pnum,hp,hsum,?_,?_⟩
  · intro c
    apply (eq_div_iff (Nat.cast_ne_zero.mpr hp.ne')).mpr
    rw [hcast,mul_comm]
  · intro c
    exact (Finset.single_le_sum (fun j _ => Nat.zero_le (pnum j)) (Finset.mem_univ c)).trans_eq hsum

variable [Fintype G]

/-- The integer weighted bin total over all candidate motions and deck tiles. -/
def weighted (pnum : J → ℕ) (counts : J → B → G → ℕ) (b : B) : ℕ :=
  ∑ c, pnum c * ∑ g, counts c b g

/-- The weighted total is bounded by the common bin bound times the mass of
the integer candidate weights. -/
theorem weighted_le (pnum : J → ℕ) (counts : J → B → G → ℕ) (b : B) {R : ℕ}
    (h : ∀ c, ∑ g, counts c b g ≤ R) : weighted pnum counts b ≤ (∑ c, pnum c) * R := by
  simpa only [weighted,Finset.sum_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun c _ => Nat.mul_le_mul_left (pnum c) (h c))

variable [Group G]

/-- Expectation at tile `x` of an independently uniform deck translation of
the candidate chosen with rational probability `prob`. -/
def mean (prob : J → ℚ) (counts : J → B → G → ℕ) (b : B) (x : G) : ℚ :=
  ∑ c, prob c * ((∑ h, (counts c b (h*x) : ℚ)) / Fintype.card G)

/-- Deck averaging removes the dependence on the destination tile. -/
theorem mean_eq (prob : J → ℚ) (counts : J → B → G → ℕ) (b : B) (x : G) :
    mean prob counts b x = ∑ c, prob c * ((∑ g, (counts c b g : ℚ)) / Fintype.card G) := by
  apply Finset.sum_congr rfl
  intro c _
  have he : (∑ h, (counts c b (h*x) : ℚ)) = ∑ g, (counts c b g : ℚ) :=
    Equiv.sum_comp (Equiv.mulRight x) (fun g => (counts c b g : ℚ))
  rw [he]

/-- Multiplication by the candidate denominator times the deck order clears
the exact mean to its weighted natural numerator. -/
theorem scaled_mean {P : ℕ} (hp : 0 < P) {prob : J → ℚ} {pnum : J → ℕ}
    (hprob : ∀ c, prob c = (pnum c : ℚ)/P) (counts : J → B → G → ℕ) (b : B) (x : G) :
    ((P * Fintype.card G : ℕ) : ℚ) * mean prob counts b x = (weighted pnum counts b : ℚ) := by
  have hP : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hG : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [mean_eq,weighted,Nat.cast_mul,Nat.cast_sum,Finset.mul_sum,hprob]
  apply Finset.sum_congr rfl
  intro c _
  field_simp
  exact Finset.mul_sum ..

/-- Updating the prior numerator by one weighted table computes exactly the
scaled sum of the previous mean and the new pack mean. -/
theorem scaled_update {P : ℕ} (hp : 0 < P) {prob : J → ℚ} {pnum : J → ℕ}
    (hprob : ∀ c, prob c = (pnum c : ℚ)/P) (counts : J → B → G → ℕ)
    (old : B → ℕ) (base : B → ℚ)
    (hbase : ∀ b, ((P * Fintype.card G : ℕ) : ℚ) * base b = old b) (b : B) (x : G) :
    ((P * Fintype.card G : ℕ) : ℚ) * (base b + mean prob counts b x) =
      ((old b + weighted pnum counts b : ℕ) : ℚ) := by
  rw [mul_add,hbase,scaled_mean hp hprob,Nat.cast_add]

/-- Summing the weighted numerators of any prefix of packs gives the exact
scaled accumulated mean, even for different candidate weights sharing a denominator. -/
theorem scaled_prefix {A : Type*} (s : Finset A) {P : ℕ} (hp : 0 < P)
    {prob : A → J → ℚ} {pnum : A → J → ℕ}
    (hprob : ∀ a c, prob a c = (pnum a c : ℚ)/P) (counts : A → J → B → G → ℕ) (b : B) (x : G) :
    ((P * Fintype.card G : ℕ) : ℚ) * (∑ a ∈ s, mean (prob a) (counts a) b x) =
      ((∑ a ∈ s, weighted (pnum a) (counts a) b : ℕ) : ℚ) := by
  rw [Finset.mul_sum,Nat.cast_sum]
  exact Finset.sum_congr rfl fun a _ => scaled_mean hp (hprob a) (counts a) b x

end PackedDeckMean

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverFrameMixing
section
/-!
# The analytic steps in finite frame mixing

In the Hecke correspondence of Lemma 5.2, the individual branch values depend
on a choice of representative. Only the sum and the sum of squares need to be
continuous on the quotient. The variance identity forces every branch of a
stationary harmonic function to have the same value. Cesàro averaging then
converges in the uniform norm by compactness and telescoping.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverFrameMixing

open Filter Finset MeasureTheory Set
open scoped Topology

/-- A stationary finite correspondence fixes a harmonic function on every branch.
The assumptions concern the two symmetric sums that descend to the quotient. -/
theorem branch_eq_of_stationary {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [Fintype I]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (f : X → ℝ) (branch : X → I → ℝ) (hf : Continuous f)
    (hmean : ∀ x, ∑ i, branch x i = (Fintype.card I : ℝ) * f x)
    (hsecond : Continuous (fun x => ∑ i, (branch x i)^2))
    (hstationary : (∫ x, ∑ i, (branch x i)^2 ∂μ) =
      ∫ x, (Fintype.card I : ℝ) * (f x)^2 ∂μ) (x : X) (i : I) :
    branch x i = f x := by
  let gap (t : X) := (∑ j, (branch t j)^2) - (Fintype.card I : ℝ) * (f t)^2
  have hgap (t : X) : gap t = ∑ j, (branch t j - f t)^2 := by
    simp only [gap, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul,
      ← mul_sum, sum_const, card_univ, nsmul_eq_mul, hmean]
    ring
  have hn : 0 ≤ gap := fun t => by rw [hgap]; positivity
  have hc : Continuous gap := hsecond.sub (continuous_const.mul (hf.pow 2))
  have hInt : ∫ t, gap t ∂μ = 0 := by
    rw [show gap = (fun t => (∑ j, (branch t j)^2) - (Fintype.card I : ℝ) * (f t)^2) from rfl,
      integral_sub, hstationary, sub_self]
    · exact hsecond.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact (continuous_const.mul (hf.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hx : gap x = 0 := by
    by_contra hne
    exact (integral_pos_of_integrable_nonneg_ne_zero hc
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hn hne).ne'
      hInt
  have hi := single_le_sum (f := fun j => (branch x j - f x)^2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  rw [← hgap, hx] at hi
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cesàro average of the first positive number of iterates, starting with the identity. -/
noncomputable def mean (P : E →L[ℝ] E) (f : E) (n : ℕ) : E :=
  ((n : ℝ) + 1)⁻¹ • ∑ j ∈ range (n + 1), P^[j] f

private theorem sum_displace (P : E →L[ℝ] E) (f : E) (n : ℕ) :
    P (∑ j ∈ range n, P^[j] f) - ∑ j ∈ range n, P^[j] f = P^[n] f - f := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ, map_add, Function.iterate_succ_apply' P]
    rw [show P (∑ j ∈ range n, P^[j] f) = (P^[n] f - f) + ∑ j ∈ range n, P^[j] f from
      sub_eq_iff_eq_add.mp ih]
    abel

/-- Telescoping gives the difference of the last and first iterates divided by length. -/
theorem mean_displacement (P : E →L[ℝ] E) (f : E) (n : ℕ) :
    P (mean P f n) - mean P f n = ((n : ℝ) + 1)⁻¹ • (P^[n+1] f - f) := by
  rw [mean, map_smul, ← smul_sub, sum_displace]

private theorem iter_bound (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (f : E) (n : ℕ) :
    ‖P^[n] f‖ ≤ ‖f‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (hP _).trans ih

/-- A contraction has asymptotically fixed Cesàro averages. -/
theorem mean_asymptotically_fixed (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (f : E) :
    Tendsto (fun n => P (mean P f n) - mean P f n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (g := fun n : ℕ => ((n : ℝ) + 1)⁻¹ * (‖f‖ + ‖f‖))
    (fun _ => norm_nonneg _)
  · intro n
    rw [mean_displacement, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (iter_bound P hP f (n+1)) le_rfl)) (by positivity)
  · simpa [mul_comm] using ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))).inv_tendsto_atTop.const_mul (‖f‖ + ‖f‖)

/-- A continuous invariant statistic selects the limit of relatively compact
Cesàro averages. In the frame-space application the statistic is integration. -/
theorem mean_tendsto (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖)
    (A : E →L[ℝ] ℝ) (hA : ∀ x, A (P x) = A x) (f g : E)
    (hcompact : IsCompact (closure (range (mean P f))))
    (hfixed : ∀ x, P x = x → A x = A f → x = g) :
    Tendsto (mean P f) atTop (𝓝 g) := by
  apply hcompact.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => subset_closure (mem_range_self n))
  intro x _ hx
  obtain ⟨s, hs, hlim⟩ := hx.tendsto_subseq
  apply hfixed
  · have lim := ((P.continuous.continuousAt.tendsto.comp hlim).sub hlim)
    have lim0 := (mean_asymptotically_fixed P hP f).comp hs.tendsto_atTop
    exact sub_eq_zero.mp (tendsto_nhds_unique lim lim0)
  · have hiter (j : ℕ) : A (P^[j] f) = A f := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', hA, ih]
    have hav (n : ℕ) : A (mean P f n) = A f := by
      simp [mean, map_smul, map_sum, hiter, smul_eq_mul, inv_mul_cancel_left₀ (by positivity : (n:ℝ)+1≠0)]
    apply tendsto_nhds_unique (A.continuous.continuousAt.tendsto.comp hlim)
    simp [Function.comp_def, hav]

end CoverFrameMixing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverFrameCompactness
section
/-!
# Compactness of the averages on a homogeneous frame space

Small right translations move a continuous function little in the sup norm,
uniformly on a compact frame space. For a translation-equivariant contraction
the same bound holds for every Cesàro average. Open orbit maps then give
equicontinuity, so Arzelà–Ascoli supplies compactness in the sup norm.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverFrameMixing

open BoundedContinuousFunction Filter Finset Set
open scoped Topology

private theorem norm_iter_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (f : E) (j : ℕ) :
    ‖P^[j] f‖ ≤ ‖f‖ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply']; exact (hP _).trans ih

/-- Averages of iterates of a contraction preserve the sup-norm bound. -/
theorem norm_mean_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (f : E) (n : ℕ) :
    ‖mean P f n‖ ≤ ‖f‖ := by
  rw [mean, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((n : ℝ) + 1)⁻¹ * ∑ j ∈ range (n+1), ‖f‖ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (norm_sum_le _ _).trans (sum_le_sum (fun j _ => norm_iter_le P hP f j))
    _ = _ := by simp [nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity : (n:ℝ)+1≠0)]

private theorem mean_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (f g : E) (n : ℕ) :
    mean P (f - g) n = mean P f n - mean P g n := by
  have h (i : ℕ) : P^[i] (f - g) = P^[i] f - P^[i] g := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Function.iterate_succ_apply' P, ih, map_sub]
  simp only [mean, h, sum_sub_distrib, smul_sub]

variable {X G : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace G] [One G]

/-- Right translation of a bounded continuous function by a motion of the host. -/
noncomputable def translate (move : X → G → X) (hmove : Continuous (Function.uncurry move))
    (g : G) (f : X →ᵇ ℝ) : X →ᵇ ℝ :=
  mkOfCompact ⟨fun x => f (move x g), f.continuous.comp (hmove.comp (continuous_id.prodMk
    continuous_const))⟩

omit [One G] in
private theorem mean_translate (move : X → G → X) (hm : Continuous (Function.uncurry move))
    (P : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ))
    (heq : ∀ g f, P (translate move hm g f) = translate move hm g (P f))
    (g : G) (f : X →ᵇ ℝ) (n : ℕ) :
    mean P (translate move hm g f) n = translate move hm g (mean P f n) := by
  have h (j : ℕ) : P^[j] (translate move hm g f) = translate move hm g (P^[j] f) := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [Function.iterate_succ_apply' P, ih, heq]
  ext x
  simp only [mean, h]
  simp [translate]

/-- Translation equivariance of the operator controls all translated Cesàro averages. -/
theorem averages_equicontinuous (move : X → G → X) (hm : Continuous (Function.uncurry move))
    (h1 : ∀ x, move x 1 = x) (hop : ∀ x, IsOpenMap (move x))
    (P : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ)) (hP : ∀ f, ‖P f‖ ≤ ‖f‖)
    (heq : ∀ g f, P (translate move hm g f) = translate move hm g (P f)) (f : X →ᵇ ℝ) :
    Equicontinuous (fun (n : ℕ) (x : X) => mean P f n x) := by
  intro x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  let good : Set (X × G) := {p | dist (f p.1) (f (move p.1 p.2)) < ε}
  have ho : IsOpen good := isOpen_lt ((f.continuous.comp continuous_fst).dist
    (f.continuous.comp hm)) continuous_const
  obtain ⟨U, V, _, hv, hu, hone, huv⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (1:G))) ho (by
      rintro ⟨x,g⟩ ⟨_, rfl : g = 1⟩; simpa [good, h1] using hε)
  have hs : move x '' V ∈ 𝓝 x := (hop x V hv).mem_nhds ⟨1, hone rfl, h1 _⟩
  filter_upwards [hs] with y hy
  obtain ⟨g, hg, rfl⟩ := hy
  intro n
  have hdist : dist f (translate move hm g f) < ε :=
    (BoundedContinuousFunction.dist_lt_iff_of_compact hε).mpr
      (fun z => huv (show (z, g) ∈ U ×ˢ V from ⟨hu (mem_univ z), hg⟩))
  calc
    dist (mean P f n x) (mean P f n (move x g))
      ≤ dist (mean P f n) (translate move hm g (mean P f n)) :=
        BoundedContinuousFunction.dist_coe_le_dist (f := mean P f n) (g := translate move hm g (mean P f n)) x
    _ = ‖mean P (f - translate move hm g f) n‖ := by
      rw [← mean_translate move hm P heq, dist_eq_norm, mean_sub]
    _ ≤ ‖f - translate move hm g f‖ := norm_mean_le P hP _ _
    _ < ε := by rwa [← dist_eq_norm]

/-- Relative compactness in the uniform norm of all the frame averages. -/
theorem averages_compact (move : X → G → X) (hm : Continuous (Function.uncurry move))
    (h1 : ∀ x, move x 1 = x) (hop : ∀ x, IsOpenMap (move x))
    (P : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ)) (hP : ∀ f, ‖P f‖ ≤ ‖f‖)
    (heq : ∀ g f, P (translate move hm g f) = translate move hm g (P f)) (f : X →ᵇ ℝ) :
    IsCompact (closure (Set.range (mean P f))) := by
  apply BoundedContinuousFunction.arzela_ascoli (Icc (-‖f‖) ‖f‖) isCompact_Icc
  · rintro _ x ⟨n, rfl⟩
    have h := (BoundedContinuousFunction.norm_coe_le_norm (mean P f n) x).trans
      (norm_mean_le P hP f n)
    exact abs_le.mp h
  · intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [(Metric.equicontinuousAt_iff_right.mp
      (averages_equicontinuous move hm h1 hop P hP heq f x)) ε hε] with y h
    rintro ⟨_,n,rfl⟩
    exact h n

end CoverFrameMixing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverFrameOperator
section
/-!
# The Hecke operator on bounded continuous functions

The frame space is the right coset quotient, with its quotient topology.
The Hecke branches give a positive linear contraction on this space
and commute with its right translations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open BoundedContinuousFunction Set Finset
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (Γ : Subgroup G) (z : G)

private theorem coset_open : IsOpenMap (coset Γ) := by
  intro U hU
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  have heq : coset Γ ⁻¹' (coset Γ '' U) = ⋃ a : Γ, (fun g : G => (a:G) * g) '' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, mem_iUnion]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have ha := QuotientGroup.rightRel_apply.mp (Quotient.exact hxy)
      exact ⟨⟨x*y⁻¹, ha⟩, y, hy, by simp⟩
    · rintro ⟨a,y,hy,rfl⟩
      exact ⟨y,hy, Quotient.sound (QuotientGroup.rightRel_apply.mpr (by simp))⟩
  change IsOpen (coset Γ ⁻¹' (coset Γ '' U))
  rw [heq]
  exact isOpen_iUnion fun a => isOpenMap_mul_left _ _ hU

/-- The quotient map to the right cosets is continuous, open and surjective. -/
theorem coset_openQuotient : IsOpenQuotientMap (coset Γ) :=
  IsOpenQuotientMap.of_isOpenMap_isQuotientMap (coset_open Γ) isQuotientMap_quotient_mk'

/-- Right translations vary continuously in both the frame and the translating group element. -/
theorem rightMul_continuous :
    Continuous (Function.uncurry (fun (x : Cosets Γ) (g : G) => rightMul Γ g x)) := by
  apply ((coset_openQuotient Γ).prodMap IsOpenQuotientMap.id).isQuotientMap.continuous_iff.mpr
  exact (coset_openQuotient Γ).continuous.comp continuous_mul

/-- Small right translations fill neighborhoods of each frame. -/
theorem rightMul_openOrbit (x : Cosets Γ) : IsOpenMap (fun g => rightMul Γ g x) := by
  obtain ⟨a,rfl⟩ := (coset_openQuotient Γ).surjective x
  exact (coset_open Γ).comp (isOpenMap_mul_left a)

variable [Fintype (Cosets (intersection Γ z))]

theorem continuous_average (f : Cosets Γ →ᵇ ℝ) : Continuous (average Γ z f) := by
  apply (coset_openQuotient Γ).isQuotientMap.continuous_iff.mpr
  change Continuous (fun x : G => _ * ∑ i, f (branch Γ z x i))
  apply continuous_const.mul
  apply continuous_finsetSum
  rintro ⟨a⟩ _
  exact f.continuous.comp ((coset_openQuotient Γ).continuous.comp
    (continuous_const.mul continuous_id))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem card_pos : (0:ℝ) < Fintype.card (Cosets (intersection Γ z)) := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  exact_mod_cast Fintype.card_pos

omit [IsTopologicalGroup G] in
private theorem sum_estimate (f : Cosets Γ →ᵇ ℝ) (x : G) :
    ‖average Γ z f (coset Γ x)‖ ≤ ‖f‖ := by
  have h := card_pos Γ z
  rw [average_coset, norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos h]
  calc
    _ ≤ _ * (∑ _i : Cosets (intersection Γ z), ‖f‖) :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun i _ => f.norm_coe_le_norm _))
        (by positivity)
    _ = _ := by simp [nsmul_eq_mul, inv_mul_cancel_left₀ h.ne']

/-- The finite Hecke average as a linear contraction on bounded continuous functions. -/
noncomputable def operator [CompactSpace (Cosets Γ)] :
    (Cosets Γ →ᵇ ℝ) →L[ℝ] (Cosets Γ →ᵇ ℝ) :=
  let L : (Cosets Γ →ᵇ ℝ) →ₗ[ℝ] (Cosets Γ →ᵇ ℝ) := {
    toFun := fun f => mkOfCompact ⟨average Γ z f, continuous_average Γ z f⟩
    map_add' := by
      intro f g
      ext ⟨x⟩
      change _ * (∑ i, (f + g) (branch Γ z x i)) = _ * (∑ i, f (branch Γ z x i)) +
        _ * (∑ i, g (branch Γ z x i))
      simp only [_root_.add_apply, sum_add_distrib, mul_add]
    map_smul' := by
      intro c f
      ext ⟨x⟩
      change _ * (∑ i, (c • f) (branch Γ z x i)) = c * (_ * ∑ i, f (branch Γ z x i))
      simp only [_root_.smul_apply, smul_eq_mul, ← mul_sum]
      ring }
  L.mkContinuous 1 (by
    intro f
    rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg _)]
    rintro ⟨x⟩
    exact sum_estimate Γ z f x)

/-- Evaluation on an actual frame. -/
theorem operator_apply [CompactSpace (Cosets Γ)] (f : Cosets Γ →ᵇ ℝ) (x : Cosets Γ) :
    operator Γ z f x = average Γ z f x := rfl

/-- The sup norm contracts. -/
theorem operator_norm_le [CompactSpace (Cosets Γ)] (f : Cosets Γ →ᵇ ℝ) :
    ‖operator Γ z f‖ ≤ ‖f‖ := by
  rw [BoundedContinuousFunction.norm_le (norm_nonneg _)]
  rintro ⟨x⟩
  exact sum_estimate Γ z f x

/-- The branches commute with a common right translation of the frame. -/
theorem operator_translate [CompactSpace (Cosets Γ)] (g : G) (f : Cosets Γ →ᵇ ℝ) :
    operator Γ z (CoverFrameMixing.translate _ (rightMul_continuous Γ) g f) =
    CoverFrameMixing.translate _ (rightMul_continuous Γ) g (operator Γ z f) := by
  ext ⟨x⟩
  change _ * (∑ i, f (rightMul Γ g (branch Γ z x i))) = _ * (∑ i, f (branch Γ z (x*g) i))
  congr 1
  apply sum_congr rfl
  rintro ⟨a⟩ _
  change f (coset Γ (z*a*x*g)) = f (coset Γ (z*a*(x*g)))
  rw [mul_assoc]

/-- The Cesàro averages of the Hecke operator are relatively compact in the uniform norm. -/
theorem average_compact [CompactSpace (Cosets Γ)] (f : Cosets Γ →ᵇ ℝ) :
    IsCompact (closure (Set.range (CoverFrameMixing.mean (operator Γ z) f))) := by
  apply CoverFrameMixing.averages_compact _ (rightMul_continuous Γ) _ (rightMul_openOrbit Γ)
    (operator Γ z) (operator_norm_le Γ z) (operator_translate Γ z)
  rintro ⟨x⟩
  change coset Γ (x*1) = coset Γ x
  rw [mul_one]

end Hecke

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverFrameConvergence
section
/-!
# Ergodicity of the compact Hecke correspondence

For a compact frame quotient, preservation of full-support Haar measure and
density of the subgroup generated by the lattice and its commensurator element
force every harmonic continuous function to be constant. This identifies the
uniform limit of the actual Hecke Cesàro averages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open BoundedContinuousFunction MeasureTheory Set Finset Filter
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem branch_sum (f : Cosets Γ → ℝ) (x : G) :
    ∑ i, f (branch Γ z x i) = (Fintype.card (Cosets (intersection Γ z)) : ℝ) *
      average Γ z f (coset Γ x) := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  rw [average_coset, mul_inv_cancel_left₀ (by positivity)]

private def leftInvariants (f : Cosets Γ → ℝ) : Subgroup G where
  carrier := {a | ∀ x, f (coset Γ (a*x)) = f (coset Γ x)}
  one_mem' := by simp
  mul_mem' := by intro a b ha hb x; rw [mul_assoc, ha, hb]
  inv_mem' := by intro a ha x; simpa using (ha (a⁻¹*x)).symm

private theorem invariants_closed (f : Cosets Γ →ᵇ ℝ) : IsClosed (leftInvariants Γ f : Set G) := by
  have h : (leftInvariants Γ f : Set G) = ⋂ x : G, {a | f (coset Γ (a*x)) = f (coset Γ x)} := by
    ext a; simp [leftInvariants]
  rw [h]
  exact isClosed_iInter fun x => isClosed_eq (f.continuous.comp
    ((coset_openQuotient Γ).continuous.comp (continuous_id.mul continuous_const))) continuous_const

variable [CompactSpace (Cosets Γ)] [MeasurableSpace (Cosets Γ)] [OpensMeasurableSpace (Cosets Γ)]

/-- Harmonic functions of the finite Hecke correspondence are constant under density and stationarity. -/
theorem harmonic_const (μ : Measure (Cosets Γ)) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ x, operator Γ z f x ∂μ) = ∫ x, f x ∂μ)
    (hdense : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G))
    (f : Cosets Γ →ᵇ ℝ) (hfixed : operator Γ z f = f) :
    f = const (Cosets Γ) (f (coset Γ 1)) := by
  let value (x : Cosets Γ) i := f (branch Γ z x.out i)
  let card : ℝ := Fintype.card (Cosets (intersection Γ z))
  have hout (x : Cosets Γ) : coset Γ x.out = x := Quotient.out_eq x
  have hav (x : Cosets Γ) : ∑ i, value x i = card * f x := by
    rw [show (∑ i, value x i) = card * operator Γ z f (coset Γ x.out) from branch_sum Γ z _ _,
      hout, hfixed]
  have hs (x : Cosets Γ) : ∑ i, (value x i)^2 = card * operator Γ z (f*f) x := by
    calc
      _ = ∑ i, (f*f) (branch Γ z x.out i) := by simp [value, sq]
      _ = card * operator Γ z (f*f) (coset Γ x.out) := branch_sum Γ z _ _
      _ = _ := by rw [hout]
  have hv (x : Cosets Γ) (i) : value x i = f x := by
    apply CoverFrameMixing.branch_eq_of_stationary μ f value f.continuous hav
    · simp_rw [hs]
      exact continuous_const.mul (operator Γ z (f*f)).continuous
    · simp_rw [hs, integral_const_mul, hμ, sq, mul_apply]
      rfl
  have hzinv : z ∈ leftInvariants Γ f := by
    intro x
    have hx : coset Γ (coset Γ x).out = coset Γ x := Quotient.out_eq _
    obtain ⟨a,ha⟩ : ∃ a : Γ, x = (a:G) * (coset Γ x).out := by
      have hmem := QuotientGroup.rightRel_apply.mp (Quotient.exact hx)
      exact ⟨⟨x * (coset Γ x).out⁻¹, hmem⟩, by simp⟩
    have h := hv (coset Γ x) (coset (intersection Γ z) a)
    change f (coset Γ (z * a * (coset Γ x).out)) = f (coset Γ x) at h
    rwa [mul_assoc, ← ha] at h
  have hsub : Subgroup.closure ((Γ:Set G) ∪ {z}) ≤ leftInvariants Γ f := by
    rw [Subgroup.closure_le]
    rintro a (ha|rfl)
    · intro x
      apply congrArg f
      apply Quotient.sound
      exact QuotientGroup.rightRel_apply.mpr (by simpa [mul_assoc] using Γ.inv_mem ha)
    · exact hzinv
  have hall : ∀ a : G, a ∈ leftInvariants Γ f := fun a =>
    closure_minimal hsub (invariants_closed Γ f) (hdense a)
  ext ⟨a⟩
  change f (coset Γ a) = f (coset Γ 1)
  simpa only [mul_one] using (hall a : ∀ x, f (coset Γ (a*x)) = f (coset Γ x)) 1

/-- Integration as a bounded linear observable on the compact quotient. -/
noncomputable def observable (μ : Measure (Cosets Γ)) [IsFiniteMeasure μ] :
    (Cosets Γ →ᵇ ℝ) →L[ℝ] ℝ :=
  let L : (Cosets Γ →ᵇ ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ x, f x ∂μ
    map_add' := by
      intro f g
      exact integral_add (f.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (g.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    map_smul' := by intro c f; exact integral_const_mul c _ }
  L.mkContinuous (μ.real univ) (fun f => by
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall (f.norm_coe_le_norm)))

omit [IsTopologicalGroup G] in
/-- The observable gives the ordinary real integral against the quotient measure. -/
theorem observable_apply (μ : Measure (Cosets Γ)) [IsFiniteMeasure μ] (f : Cosets Γ →ᵇ ℝ) :
    observable Γ μ f = ∫ x, f x ∂μ := rfl

/-- Uniform convergence of the finite Hecke means to the Haar integral. -/
theorem frame_means_tendsto (μ : Measure (Cosets Γ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ x, operator Γ z f x ∂μ) = ∫ x, f x ∂μ)
    (hdense : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G)) (f : Cosets Γ →ᵇ ℝ) :
    Tendsto (CoverFrameMixing.mean (operator Γ z) f) atTop
      (𝓝 (const (Cosets Γ) (∫ x, f x ∂μ))) := by
  apply CoverFrameMixing.mean_tendsto _ (operator_norm_le Γ z) (observable Γ μ)
    (fun u => by simpa [observable_apply] using hμ u) _ _ (average_compact Γ z f)
  intro g hg hi
  have hc := harmonic_const Γ z μ hμ hdense g hg
  rw [observable_apply, observable_apply, hc] at hi
  exact hc.trans (congrArg (const (Cosets Γ)) (by simpa using hi))

end Hecke

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverFrameBins
section
/-!
# One rational distribution for all the frame bins

At every sufficiently large Cesàro length the finite rational distribution
on words approximates the Haar masses of every set in a prescribed finite
family of Borel continuity sets, uniformly in the starting frame. The upper
estimate uses a continuous thickening of the closure. The same estimate for
the complement gives the lower estimate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open BoundedContinuousFunction Finset Filter MeasureTheory Set
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]

/-- Expectation over the actual finite rational word distribution. -/
noncomputable def wordMean (n : ℕ) (x : G) (f : Cosets Γ → ℝ) : ℝ :=
  ∑ s : Samples (Cosets (intersection Γ z)) n, (weight _ n s : ℝ) *
    f (coset Γ (motion (step Γ z) s.1 s.2 * x))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem wordMean_mono {f h : Cosets Γ → ℝ} (le : f ≤ h) (n : ℕ) (x : G) :
    wordMean Γ z n x f ≤ wordMean Γ z n x h := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  apply sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left (le _) (Rat.cast_nonneg.mpr (weight_pos _ s).le)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem wordMean_compl (n : ℕ) (x : G) (B : Set (Cosets Γ)) :
    wordMean Γ z n x (Bᶜ.indicator (fun _ => 1)) + wordMean Γ z n x (B.indicator (fun _ => 1)) = 1 := by
  classical
  have hind (y : Cosets Γ) :
      Bᶜ.indicator (fun _ => (1 : ℝ)) y + B.indicator (fun _ => (1 : ℝ)) y = 1 := by
    by_cases h : y ∈ B <;> simp [Set.indicator, h]
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  simp only [wordMean, ← sum_add_distrib, ← mul_add, hind, mul_one]
  exact_mod_cast sum_weight (I := Cosets (intersection Γ z)) n

variable [CompactSpace (Cosets Γ)]

/-- The bounded-function average and the finite rational word expectation agree at every frame. -/
theorem mean_eq_wordMean (f : Cosets Γ →ᵇ ℝ) (n : ℕ) (x : G) :
    CoverFrameMixing.mean (operator Γ z) f n (coset Γ x) = wordMean Γ z n x f := by
  have it (i : ℕ) : (fun y => (operator Γ z)^[i] f y) = (average Γ z)^[i] f := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (average Γ z)]
      exact congrArg (average Γ z) ih
  rw [wordMean, ← cesaro_words]
  simp only [CoverFrameMixing.mean, _root_.smul_apply, smul_eq_mul,
    _root_.sum_apply, sum_fin_eq_sum_range]
  congr 1
  apply sum_congr rfl
  intro j hj
  simpa only [dite_eq_left (mem_range.mp hj)] using congrFun (it j) (coset Γ x)

variable [MeasurableSpace (Cosets Γ)] [OpensMeasurableSpace (Cosets Γ)]
    (μ : Measure (Cosets Γ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

private theorem eventually_upper [TopologicalSpace.PseudoMetrizableSpace (Cosets Γ)]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ x, operator Γ z f x ∂μ) = ∫ x, f x ∂μ)
    (hdense : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G))
    (B : Set (Cosets Γ)) (hB : μ (frontier B) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : G, wordMean Γ z n x (B.indicator (fun _ => 1)) < μ.real B + ε := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (Cosets Γ)
  have hpos (j : ℕ) : 0 < (1:ℝ) / (j+1) := by positivity
  let f (j : ℕ) : Cosets Γ →ᵇ ℝ := mkOfCompact
    ⟨fun y => (thickenedIndicator (hpos j) (closure B) y : ℝ),
      NNReal.continuous_coe.comp (thickenedIndicator (hpos j) (closure B)).continuous⟩
  have hconv : Tendsto (fun j => ∫ y, f j y ∂μ) atTop (𝓝 (μ.real B)) := by
    have h := tendsto_integral_thickenedIndicator_of_isClosed μ (isClosed_closure (s:=B))
      hpos tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [Measure.real_def, measure_closure_of_null_frontier hB] at h
  obtain ⟨j,hj⟩ := (hconv.eventually_lt_const (by linarith : μ.real B < μ.real B + ε / 2)).exists
  have hdom : B.indicator (fun _ => (1:ℝ)) ≤ f j := by
    intro y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      exact NNReal.coe_le_coe.mpr (one_le_thickenedIndicator_apply _ (hpos j) (subset_closure hy))
    · rw [indicator_of_notMem hy]
      exact (thickenedIndicator (hpos j) (closure B) y).coe_nonneg
  have hnear := Metric.tendsto_nhds.mp (frame_means_tendsto Γ z μ hμ hdense (f j)) (ε/2) (by linarith)
  filter_upwards [hnear] with n hn x
  have h := lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist (coset Γ x)) hn
  change dist (CoverFrameMixing.mean (operator Γ z) (f j) n (coset Γ x)) (∫ y, f j y ∂μ) < ε/2 at h
  rw [mean_eq_wordMean, Real.dist_eq] at h
  linarith [(abs_lt.mp h).2, wordMean_mono Γ z hdom n x]

/-- Lemma 5.2's uniform bin estimate on a compact metrizable frame quotient.
The same finite rational sample distribution works for every starting frame and every listed bin. -/
theorem finite_frame_bins [TopologicalSpace.PseudoMetrizableSpace (Cosets Γ)]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ x, operator Γ z f x ∂μ) = ∫ x, f x ∂μ)
    (hdense : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G))
    {I : Type*} [Finite I] (B : I → Set (Cosets Γ)) (hB : ∀ i, MeasurableSet (B i))
    (hnull : ∀ i, μ (frontier (B i)) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (i : I) (x : G),
      |wordMean Γ z n x ((B i).indicator (fun _ => 1)) - μ.real (B i)| < ε := by
  rw [Filter.eventually_all]
  intro i
  have hlo := eventually_upper Γ z μ hμ hdense (B i) (hnull i) hε
  have hhi := eventually_upper Γ z μ hμ hdense (B i)ᶜ (by simpa [frontier_compl] using hnull i) hε
  filter_upwards [hlo,hhi] with n lo hi x
  have hv := hi x
  rw [measureReal_compl (hB i), probReal_univ] at hv
  exact abs_lt.mpr ⟨by linarith [wordMean_compl Γ z n x (B i)], by linarith [lo x]⟩

end Hecke

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverFrameProducts
section
/-!
# Independently moving the factors of the product host

The discrete law consists of genuine atoms at the images of a starting frame
under finite rational words. Its weak convergence is uniform in starting
frames. The product of independently sampled words converges weakly to the
product Haar law, which gives a simultaneous estimate on any finite collection
of continuity bins in the full product space.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open BoundedContinuousFunction Filter Finset Set MeasureTheory
open scoped Topology ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]
    [MeasurableSpace (Cosets Γ)]

/-- The finite atomic measure of rational motions of one specified frame. -/
noncomputable def wordLaw (n : ℕ) (x : G) : ProbabilityMeasure (Cosets Γ) :=
  ⟨∑ s : Samples (Cosets (intersection Γ z)) n,
      ENNReal.ofReal (weight _ n s) • Measure.dirac (coset Γ (motion (step Γ z) s.1 s.2 * x)),
    ⟨by
      have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
      simp only [_root_.sum_apply, _root_.smul_apply, measure_univ,
        smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => Rat.cast_nonneg.mpr (weight_pos n s).le)]
      have hs : (∑ s : Samples (Cosets (intersection Γ z)) n, (weight _ n s : ℝ)) = 1 := by
        exact_mod_cast sum_weight (I := Cosets (intersection Γ z)) n
      rw [hs, ENNReal.ofReal_one]⟩⟩

variable [OpensMeasurableSpace (Cosets Γ)]

omit [IsTopologicalGroup G] in
/-- Integrating a continuous observable against the word law gives its rational sample mean. -/
theorem integral_wordLaw (f : Cosets Γ →ᵇ ℝ) (n : ℕ) (x : G) :
    (∫ u, f u ∂(wordLaw Γ z n x).toMeasure) = wordMean Γ z n x f := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  rw [wordLaw, ProbabilityMeasure.coe_mk, integral_finsetSum_measure]
  · simp only [wordMean, integral_smul_measure, integral_dirac' _ _ f.continuous.stronglyMeasurable,
      ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (weight_pos n _).le), smul_eq_mul]
  · intro s _
    exact (integrable_dirac' f.continuous.stronglyMeasurable (by simp)).smul_measure
      ENNReal.ofReal_ne_top

variable [CompactSpace (Cosets Γ)]
    (μ : Measure (Cosets Γ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

/-- Weak convergence even if the starting frame varies arbitrarily with the sample length. -/
theorem wordLaw_tendsto {Y : Type*} {l : Filter Y} {N : Y → ℕ} (x : Y → G)
    (hN : Tendsto N l atTop)
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ y, operator Γ z f y ∂μ) = ∫ y, f y ∂μ)
    (hd : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G)) :
    Tendsto (fun y => wordLaw Γ z (N y) (x y)) l (𝓝 μ.toProbabilityMeasure) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp only [integral_wordLaw, ← mean_eq_wordMean]
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hN (Metric.tendsto_nhds.mp (frame_means_tendsto Γ z μ hμ hd f) ε hε)] with y hy
  exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist
    (f := CoverFrameMixing.mean (operator Γ z) f (N y)) (g := const _ (∫ u, f u ∂μ))
    (coset Γ (x y))) hy

/-- Independent samples in all the factors of a product host. -/
noncomputable def productLaw {I : Type*} [Fintype I] (n : ℕ) (x : I → G) :
    ProbabilityMeasure (I → Cosets Γ) :=
  ProbabilityMeasure.pi (α := fun _ : I => Cosets Γ) (fun i : I => wordLaw Γ z n (x i))

private theorem product_tendsto {I : Type*} [Fintype I]
    [SecondCountableTopology (Cosets Γ)] [TopologicalSpace.PseudoMetrizableSpace (Cosets Γ)]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ y, operator Γ z f y ∂μ) = ∫ y, f y ∂μ)
    (hd : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G)) :
    Tendsto (fun s : ℕ × (I → G) => productLaw Γ z s.1 s.2)
      ((atTop : Filter ℕ) ×ˢ (⊤ : Filter (I → G)))
      (𝓝 (ProbabilityMeasure.pi (α := fun _ : I => Cosets Γ) (fun _ : I => μ.toProbabilityMeasure))) := by
  let F := (atTop : Filter ℕ) ×ˢ (⊤ : Filter (I → G))
  have hcoord (i : I) : Tendsto (fun s : ℕ × (I → G) => wordLaw Γ z s.1 (s.2 i)) F
      (𝓝 μ.toProbabilityMeasure) :=
    wordLaw_tendsto Γ z μ (fun (s : ℕ × (I → G)) => s.2 i) tendsto_fst hμ hd
  have ht := tendsto_pi_nhds.mpr hcoord
  exact (ProbabilityMeasure.continuous_pi (α := fun _ : I => Cosets Γ)).continuousAt.tendsto.comp ht

/-- The joint error in any finite collection of product bins is uniformly small,
including bins that couple several coordinates. The product law corresponds
to independent choices for all the surface factors. -/
theorem product_bin_estimate {I J : Type*} [Fintype I] [Finite J]
    [SecondCountableTopology (Cosets Γ)] [TopologicalSpace.PseudoMetrizableSpace (Cosets Γ)]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ y, operator Γ z f y ∂μ) = ∫ y, f y ∂μ)
    (hd : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G))
    (B : J → Set (I → Cosets Γ)) (hB : ∀ j, (Measure.pi (fun _ : I => μ)) (frontier (B j)) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j (x : I → G),
      |(productLaw Γ z n x).toMeasure.real (B j) -
        (Measure.pi (fun _ : I => μ)).real (B j)| < ε := by
  rw [Filter.eventually_all]
  intro j
  let L := (atTop : Filter ℕ) ×ˢ (⊤ : Filter (I → G))
  let target := ProbabilityMeasure.pi (α := fun _ : I => Cosets Γ) (fun _ : I => μ.toProbabilityMeasure)
  let law (s : ℕ × (I → G)) := productLaw Γ z s.1 s.2
  have ht : Tendsto law L (𝓝 target) :=
    product_tendsto Γ z μ hμ hd
  have he := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht (hB j)
  have hr := (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp he
  have hab := Metric.tendsto_nhds.mp hr ε hε
  change {s : ℕ × (I → G) | dist ((law s).toMeasure (B j)).toReal (target.toMeasure (B j)).toReal < ε} ∈ L at hab
  exact (Filter.mem_prod_top.mp hab : ∀ᶠ n in atTop, ∀ x,
    dist ((law (n,x)).toMeasure (B j)).toReal (target.toMeasure (B j)).toReal < ε)

end Hecke

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0016
section


-- SOURCE OAI.Computability.BorderVNP.ResidueBox
section
/-!
# Finite support of the Cartier tests

Section 10.2 of *An explicit VNP family requires superpolynomial border circuit size over every
field* uses the exponent box with nonnegative polynomial coordinates and one signed Laurent
coordinate. This file proves the support assertion for the actual product in (10.3) and for
the compression of an arbitrary test in the proof that the residue vector is nonzero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueBox

open scoped BigOperators Pointwise

variable {σ ι E : Type*} [CommSemiring E]

/-- Laurent exponent vectors, with `none` denoting the coordinate of `t`. -/
abbrev Exponent (σ : Type*) := Option σ → ℤ

/-- Finite Laurent polynomials in the coordinates of the curve chart. -/
abbrev Laurent (σ E : Type*) [CommSemiring E] := AddMonoidAlgebra E (Exponent σ)

/-- The support box of §10.2, with signed exponents allowed only in the last variable. -/
def InBox (H : ℕ) (e : Exponent σ) : Prop :=
  (- (H : ℤ) ≤ e none ∧ e none ≤ H) ∧ ∀ i, 0 ≤ e (some i) ∧ e (some i) ≤ H

/-- The radius of the box of tests, for degree bound `L` and sum of equation degrees `S`. -/
def radius (L S : ℕ) : ℕ := 4 * (L + S + 2)

/-- Including the exponent vectors of ordinary polynomials among signed vectors. -/
def polynomialExponents (ι : Type*) : (ι →₀ ℕ) →+ (ι → ℤ) where
  toFun e i := e i
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

/-- The polynomial chart equations embedded in the Laurent algebra. -/
noncomputable def toLaurent : MvPolynomial (Option σ) E →+* Laurent σ E :=
  AddMonoidAlgebra.mapDomainRingHom E (polynomialExponents _)

/-- Each coordinate of an embedded polynomial monomial is between zero and the total degree. -/
theorem polynomial_coordinate_bounds (g : MvPolynomial (Option σ) E)
    {e : Exponent σ} (he : e ∈ (toLaurent g).coeff.support) (i : Option σ) :
    0 ≤ e i ∧ e i ≤ g.totalDegree := by
  classical
  change e ∈ (g.coeff.mapDomain (polynomialExponents _)).support at he
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support he)
  change 0 ≤ (m i : ℤ) ∧ (m i : ℤ) ≤ g.totalDegree
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast
    (MvPolynomial.le_degreeOf_of_mem_support i hm).trans (g.degreeOf_le_totalDegree i)⟩

/-- The polynomial factor multiplying each test before Cartier extraction. -/
noncomputable def equationProduct [Fintype ι] (q : ℕ)
    (g : ι → MvPolynomial (Option σ) E) : Laurent σ E :=
  toLaurent (∏ i, g i ^ (q - 1))

/-- The interval of possible shifts of a test exponent, including possible cancellations. -/
theorem equationProduct_coordinate_bounds [Fintype ι] (q : ℕ)
    (g : ι → MvPolynomial (Option σ) E) {e : Exponent σ}
    (he : e ∈ (equationProduct q g).coeff.support) (i : Option σ) :
    0 ≤ e i ∧ e i ≤ ((q - 1) * ∑ j, (g j).totalDegree : ℕ) := by
  obtain ⟨hl, hu⟩ := polynomial_coordinate_bounds _ he i
  refine ⟨hl, hu.trans ?_⟩
  exact_mod_cast calc
    (∏ j, g j ^ (q - 1)).totalDegree ≤ ∑ j, (g j ^ (q - 1)).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ j, (q - 1) * (g j).totalDegree := Finset.sum_le_sum fun j _ =>
      MvPolynomial.totalDegree_pow _ _
    _ = _ := (Finset.mul_sum ..).symm

/-- The exponent inspected to compute the coefficient at `d` in the Cartier extraction. -/
def sourceIndex (q : ℕ) (d : Exponent σ) : Exponent σ :=
  fun i => q * d i + (q : ℤ) - 1

theorem sourceIndex_injective {q : ℕ} (hq : 0 < q) :
    Function.Injective (sourceIndex (σ := σ) q) := by
  intro x y h
  funext i
  have hi := congrFun h i
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  apply mul_left_cancel₀ hq'
  change (q : ℤ) * x i + q - 1 = (q : ℤ) * y i + q - 1 at hi
  omega

/-- The coefficient operator of (10.2). The coefficient map is inverse Frobenius,
or the identity when `q` is a power of the coefficient field's cardinality. -/
noncomputable def extract (q : ℕ) (hq : 0 < q) (root : E →+* E) (f : Laurent σ E) :
    Laurent σ E := .ofCoeff
  ((f.coeff.comapDomain (sourceIndex q) (sourceIndex_injective hq).injOn).mapRange root root.map_zero)

/-- Coefficient rule for the Laurent-polynomial extraction. -/
theorem extract_coeff (q : ℕ) (hq : 0 < q) (root : E →+* E) (f : Laurent σ E)
    (d : Exponent σ) : (extract q hq root f).coeff d = root (f.coeff (sourceIndex q d)) := rfl

private theorem mem_source_of_mem_extract {q : ℕ} {hq : 0 < q} {root : E →+* E}
    {f : Laurent σ E} {d : Exponent σ} (hd : d ∈ (extract q hq root f).coeff.support) :
    sourceIndex q d ∈ f.coeff.support := by
  rw [Finsupp.mem_support_iff] at hd ⊢
  intro hz
  exact hd ((extract_coeff ..).trans (by rw [hz, map_zero]))

/-- Each exponent before extraction is the sum of an exponent of the test and a
nonnegative shift whose coordinates are bounded by `(q − 1) S`. -/
theorem before_extraction_bounds [Fintype ι] (q : ℕ) (g : ι → MvPolynomial (Option σ) E)
    (f : Laurent σ E) {j : Exponent σ} (hj : j ∈ (f * equationProduct q g).coeff.support) :
    ∃ e ∈ f.coeff.support, ∀ i, e i ≤ j i ∧
      j i ≤ e i + ((q - 1) * ∑ k, (g k).totalDegree : ℕ) := by
  classical
  obtain ⟨e, he, a, ha, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hj)
  refine ⟨e, he, fun i => ?_⟩
  obtain ⟨hl, hu⟩ := equationProduct_coordinate_bounds q g ha i
  change e i ≤ e i + a i ∧ e i + a i ≤ _
  omega

private theorem extracted_nonnegative {q d : ℤ} (hq : 0 < q) (hl : 0 ≤ q * d + q - 1) :
    0 ≤ d := by
  by_contra! h
  have := mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) hq.le
  linarith

private theorem extracted_lower {q H d : ℤ} (hq : 1 ≤ q) (hH : 0 ≤ H)
    (hl : -H ≤ q * d + q - 1) : -H ≤ d := by
  by_contra! h
  have hd := mul_le_mul_of_nonneg_left (show d ≤ -H - 1 by omega) (by omega : 0 ≤ q)
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) hH]

private theorem extracted_upper {q S L d : ℤ} (hq : 2 ≤ q) (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hu : q * d + q - 1 ≤ 4 * (L + S + 2) + (q - 1) * S) :
    d + L ≤ 4 * (L + S + 2) := by
  by_contra! h
  have hd := mul_le_mul_of_nonneg_left (show 4 * (L + S + 2) - L + 1 ≤ d by omega)
    (by omega : 0 ≤ q)
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ 3 * L + 3 * S + 10 by omega)]

/-- The Laurent polynomial in a row of a residue pin matrix, as written in (10.3). -/
noncomputable def rowPolynomial [Fintype ι] (q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (a b : E)
    (e μ : Exponent σ) : Laurent σ E :=
  AddMonoidAlgebra.single μ a *
    extract q hq root (AddMonoidAlgebra.single e b * equationProduct q g)

/-- The coefficient of (10.3) before expressing it in the prime-field basis. -/
theorem rowPolynomial_coeff [Fintype ι] (q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (a b : E)
    (e μ k : Exponent σ) : (rowPolynomial q hq g root a b e μ).coeff k =
      a * root ((AddMonoidAlgebra.single e b * equationProduct q g).coeff
        (sourceIndex q (k - μ))) := by
  rw [rowPolynomial, AddMonoidAlgebra.coeff_single_mul_apply, extract_coeff]
  simp only [sub_eq_add_neg, add_comm k]

/-- The support of (10.3) stays in the same box. The shift `μ` has zero Laurent coordinate
and coordinate bounds `0 ≤ μᵢ ≤ L`, as follows in particular from its total degree bound. -/
theorem row_supported [Fintype ι] {q L : ℕ} (hq : 2 ≤ q)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (a b : E)
    (e μ : Exponent σ) (he : InBox (radius L (∑ k, (g k).totalDegree)) e)
    (hμt : μ none = 0) (hμ : ∀ i, 0 ≤ μ (some i) ∧ μ (some i) ≤ L)
    {k : Exponent σ} (hk : k ∈ (rowPolynomial q (by omega) g root a b e μ).coeff.support) :
    InBox (radius L (∑ j, (g j).totalDegree)) k := by
  classical
  let S := ∑ j, (g j).totalDegree
  let H := radius L S
  have hH : (H : ℤ) = 4 * ((L : ℤ) + S + 2) := by simp [H, radius]
  have hq' : (2 : ℤ) ≤ q := by exact_mod_cast hq
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp
    (AddMonoidAlgebra.support_coeff_single_mul_subset _ _ _ hk)
  have hs := mem_source_of_mem_extract hd
  obtain ⟨u, hu, hb⟩ := before_extraction_bounds q g _ hs
  have hue : u = e := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
  subst u
  have hh (i : Option σ) := hb i
  have hwidth : (((q - 1) * S : ℕ) : ℤ) = ((q : ℤ) - 1) * S := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have upper (i : Option σ) (hi : e i ≤ H) : d i + L ≤ H := by
    apply le_trans (extracted_upper hq' (Int.natCast_nonneg S) (Int.natCast_nonneg L) ?_) hH.ge
    have h := (hh i).2
    change (q : ℤ) * d i + q - 1 ≤ e i + (((q - 1) * S : ℕ) : ℤ) at h
    rw [hwidth] at h
    linarith
  constructor
  · change - (H : ℤ) ≤ μ none + d none ∧ μ none + d none ≤ H
    rw [hμt, zero_add]
    refine ⟨extracted_lower (by omega) (Int.natCast_nonneg H) (he.1.1.trans (hh none).1), ?_⟩
    have := upper none he.1.2
    omega
  · intro i
    have hpos := extracted_nonnegative (by omega : (0 : ℤ) < q) ((he.2 i).1.trans (hh _).1)
    have htop := upper _ (he.2 i).2
    have := hμ i
    change 0 ≤ μ (some i) + d (some i) ∧ μ (some i) + d (some i) ≤ H
    omega

/-- For any test in `E[X,t,t⁻¹]`, taking `Q` larger than the absolute values of its
exponents brings the extracted test into the fixed box, independently of the test's degree. -/
theorem large_extraction_supported [Fintype ι] {Q : ℕ} (hQ : 0 < Q) (L : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (f : Laurent σ E)
    (hpoly : ∀ e ∈ f.coeff.support, ∀ i, 0 ≤ e (some i))
    (hlarge : ∀ e ∈ f.coeff.support, ∀ i, (e i).natAbs < Q)
    {d : Exponent σ} (hd : d ∈ (extract Q hQ root (f * equationProduct Q g)).coeff.support) :
    InBox (radius L (∑ k, (g k).totalDegree)) d := by
  let S := ∑ k, (g k).totalDegree
  let H := radius L S
  have hQ' : (0 : ℤ) < Q := by exact_mod_cast hQ
  have hH : (H : ℤ) = 4 * ((L : ℤ) + S + 2) := by simp [H, radius]
  have hS : (0 : ℤ) ≤ S := Int.natCast_nonneg S
  have hwidth : (((Q - 1) * S : ℕ) : ℤ) = ((Q : ℤ) - 1) * S := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  obtain ⟨e, he, hspan⟩ := before_extraction_bounds Q g f (mem_source_of_mem_extract hd)
  have hsmall (i : Option σ) : - (Q : ℤ) < e i ∧ e i < Q := by
    have h := hlarge e he i
    omega
  have upper (i : Option σ) : d i ≤ S := by
    have hu := (hspan i).2
    change (Q : ℤ) * d i + Q - 1 ≤ e i + (((Q - 1) * S : ℕ) : ℤ) at hu
    rw [hwidth] at hu
    by_contra! hh
    have hm := mul_le_mul_of_nonneg_left (show (S : ℤ) + 1 ≤ d i by omega) hQ'.le
    nlinarith [(hsmall i).2]
  constructor
  · have hl := (hspan none).1
    change e none ≤ (Q : ℤ) * d none + Q - 1 at hl
    have hlow : -1 ≤ d none := by
      by_contra! hh
      have hm := mul_le_mul_of_nonneg_left (show d none ≤ -2 by omega) hQ'.le
      linarith [(hsmall none).1]
    have hu := upper none
    change - (H : ℤ) ≤ d none ∧ d none ≤ H
    omega
  · intro i
    have hpos := extracted_nonnegative hQ' ((hpoly e he i).trans (hspan _).1)
    have hu := upper (some i)
    change 0 ≤ d (some i) ∧ d (some i) ≤ H
    omega

/-- A positive power of any integer `p ≥ 2` suffices to compress a prescribed finite test
into the box. This auxiliary power may depend on the test. -/
theorem exists_large_extraction [Fintype ι] [Fintype σ] {p : ℕ} (hp : 2 ≤ p) (L : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (f : Laurent σ E)
    (hpoly : ∀ e ∈ f.coeff.support, ∀ i, 0 ≤ e (some i)) :
    ∃ u > 0, ∀ root : E →+* E, ∀ d ∈
      (extract (p ^ u) (pow_pos (by omega) _) root (f * equationProduct (p ^ u) g)).coeff.support,
      InBox (radius L (∑ k, (g k).totalDegree)) d := by
  classical
  let T := ∑ e ∈ f.coeff.support, ∑ i, (e i).natAbs
  refine ⟨T + 1, by omega, fun root d hd => ?_⟩
  apply large_extraction_supported _ L g root f hpoly _ hd
  intro e he i
  have hi := Finset.single_le_sum (fun j _ => Nat.zero_le (e j).natAbs) (Finset.mem_univ i)
  have he' := Finset.single_le_sum (fun e' _ => Nat.zero_le (∑ j, (e' j).natAbs)) he
  have h : (e i).natAbs ≤ T := hi.trans he'
  exact (h.trans (Nat.le_succ T)).trans_lt (Nat.lt_pow_self (by omega))

/-- In an interval shorter than the multiplicative group order, no distinct Laurent exponents
are congruent. The interval may start at a negative exponent. -/
theorem eq_of_modEq_of_mem_interval {lo W N a b : ℤ} (hW : W < N)
    (ha : lo ≤ a ∧ a ≤ lo + W) (hb : lo ≤ b ∧ b ≤ lo + W) (hab : a ≡ b [ZMOD N]) :
    a = b := by
  have h := (hab.sub_right lo).eq
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

end ResidueBox

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueBoxIndex
section
/-! # Finite indexing of the Laurent monomial tests in §10.2 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueBox

variable {σ : Type*}

/-- Index the signed parameter exponent by shifting it up by `H`, and retain the
nonnegative polynomial exponents as bounded natural numbers. -/
def boxEquiv (H : ℕ) :
    {e : Exponent σ // InBox H e} ≃ Fin (2 * H + 1) × (σ → Fin (H + 1)) where
  toFun x :=
    (⟨(x.1 none + H).toNat, by have := x.2.1.2; omega⟩,
     fun i => ⟨(x.1 (some i)).toNat, by have := (x.2.2 i).2; omega⟩)
  invFun y := ⟨fun i => match i with
    | none => (y.1.val : ℤ) - H
    | some k => (y.2 k).val, by
      constructor
      · have := y.1.isLt
        change - (H : ℤ) ≤ (y.1.val : ℤ) - H ∧ (y.1.val : ℤ) - H ≤ H
        omega
      · intro i
        have := (y.2 i).isLt
        change 0 ≤ ((y.2 i).val : ℤ) ∧ ((y.2 i).val : ℤ) ≤ H
        omega⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    cases i with
    | none =>
      change ((x.1 none + H).toNat : ℤ) - H = x.1 none
      have := x.2.1.1
      omega
    | some k =>
      change ((x.1 (some k)).toNat : ℤ) = x.1 (some k)
      exact Int.toNat_of_nonneg (x.2.2 k).1
  right_inv y := by
    apply Prod.ext
    · apply Fin.ext
      change (((y.1.val : ℤ) - H + H).toNat) = y.1.val
      simp
    · funext i
      apply Fin.ext
      exact Int.toNat_natCast _

/-- Finiteness of the actual subtype of box monomials used as row and column indices. -/
noncomputable instance boxFintype [Fintype σ] (H : ℕ) :
    Fintype {e : Exponent σ // InBox H e} := by
  classical
  exact Fintype.ofEquiv _ (boxEquiv H).symm

/-- The number of Laurent monomial tests in the residue pin vector. -/
theorem box_card [Fintype σ] (H : ℕ) :
    Fintype.card {e : Exponent σ // InBox H e} =
      (2 * H + 1) * (H + 1) ^ Fintype.card σ := by
  classical
  rw [Fintype.card_congr (boxEquiv H), Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

end ResidueBox

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueFourier
section
/-!
# Coefficient extraction for the residue matrices

The interpolation formula in §10.2 (page 38) reads a coefficient of a Laurent polynomial
using evaluations on the multiplicative grid of a finite extension. Each exponent lies in
a translated coordinate interval. Only its width matters, including in the Laurent
parameter where the translation can be negative.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open scoped BigOperators Classical

variable {ι E K : Type*} [Fintype ι] [Field E] [Field K]

/-- Evaluation of one Laurent monomial on a tuple of nonzero field elements. -/
def monomialValue (x : ι → Kˣ) (a : ι → ℤ) : K := ∏ i, (x i : K) ^ (a i)

/-- Evaluation after extending the field of coefficients. Exponents are signed in every
coordinate, so the last coordinate can represent the Laurent parameter. -/
noncomputable def gridValue (φ : E →+* K) (v : (ι → ℤ) →₀ E) (x : ι → Kˣ) : K :=
  ∑ a ∈ v.support, φ (v a) * monomialValue x a

/-- The product of a monomial and an inverse monomial has their exponent difference. -/
theorem monomialValue_mul_neg (x : ι → Kˣ) (a j : ι → ℤ) :
    monomialValue x a * monomialValue x (-j) = monomialValue x (a - j) := by
  unfold monomialValue
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact (zpow_add₀ (x i).ne_zero (a i) (-j i)).symm

variable [Fintype K]

/-- An integer power sums to zero on the nonzero field elements unless its exponent is
divisible by the group order. This includes inverse powers. -/
theorem sum_units_zpow (k : ℤ) :
    ∑ x : Kˣ, (x : K) ^ k =
      if (Fintype.card Kˣ : ℤ) ∣ k then (Fintype.card Kˣ : K) else 0 := by
  classical
  let χ : Kˣ →* K :=
    { toFun := fun x => (x : K) ^ k
      map_one' := by simp
      map_mul' := by intro x y; simp [mul_zpow] }
  have trivial : χ = 1 ↔ (Fintype.card Kˣ : ℤ) ∣ k := by
    constructor
    · intro h
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
      have horder : orderOf g = Fintype.card Kˣ :=
        (orderOf_eq_card_of_forall_mem_zpowers hg).trans Nat.card_eq_fintype_card
      rw [← horder, orderOf_dvd_iff_zpow_eq_one]
      apply Units.ext
      rw [Units.val_zpow_eq_zpow_val]
      exact DFunLike.congr_fun h g
    · intro h
      ext x
      have hd : (orderOf x : ℤ) ∣ k :=
        (Int.natCast_dvd_natCast.mpr orderOf_dvd_card).trans h
      simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.one_apply,
        ← Units.val_zpow_eq_zpow_val, orderOf_dvd_iff_zpow_eq_one.mp hd, Units.val_one]
  change ∑ x : Kˣ, χ x = _
  rw [sum_hom_units, trivial]
  split_ifs <;> simp

/-- Character orthogonality on the product grid. -/
theorem sum_monomialValue (a : ι → ℤ) :
    ∑ x : ι → Kˣ, monomialValue x a =
      if ∀ i, (Fintype.card Kˣ : ℤ) ∣ a i
      then (Fintype.card Kˣ : K) ^ Fintype.card ι else 0 := by
  classical
  change (∑ x : ι → Kˣ, ∏ i, (x i : K) ^ (a i)) = _
  rw [← Fintype.prod_sum (fun (i : ι) (u : Kˣ) => (u : K) ^ a i)]
  simp_rw [sum_units_zpow]
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The order of the multiplicative grid is invertible in its field, including in
characteristic two. -/
theorem card_units_ne_zero : (Fintype.card Kˣ : K) ≠ 0 := by
  have h : 1 ≤ Fintype.card K := Fintype.card_pos
  rw [Fintype.card_units, Nat.cast_sub h, FiniteField.cast_card_eq_zero, Nat.cast_one,
    zero_sub]
  exact neg_ne_zero.mpr one_ne_zero

/-- Extract a Laurent coefficient from grid values when its exponent is the unique
representative of its residue class in the support. The exponent being queried may
lie outside the support, in which case both sides vanish. -/
theorem coefficient_of_unique_residue (φ : E →+* K) (v : (ι → ℤ) →₀ E) (j : ι → ℤ)
    (unique : ∀ a ∈ v.support, (∀ i, (Fintype.card Kˣ : ℤ) ∣ a i - j i) → a = j) :
    φ (v j) = ((Fintype.card Kˣ : K) ^ Fintype.card ι)⁻¹ *
      ∑ x : ι → Kˣ, gridValue φ v x * monomialValue x (-j) := by
  classical
  let c : K := (Fintype.card Kˣ : K) ^ Fintype.card ι
  have hc : c ≠ 0 := pow_ne_zero _ card_units_ne_zero
  have sum_eq : (∑ x : ι → Kˣ, gridValue φ v x * monomialValue x (-j)) =
      c * φ (v j) := by
    simp only [gridValue, Finset.sum_mul, mul_assoc, monomialValue_mul_neg]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_monomialValue]
    rw [Finset.sum_eq_single j]
    · simp [c, mul_comm]
    · intro a ha hne
      have h : ¬∀ i, (Fintype.card Kˣ : ℤ) ∣ (a - j) i :=
        fun hdiv => hne (unique a ha hdiv)
      simp only [ite_eq_right_iff.mpr (fun h' => (h h').elim), mul_zero]
    · intro hj
      simp [Finsupp.notMem_support_iff.mp hj]
  rw [sum_eq]
  change φ (v j) = c⁻¹ * (c * φ (v j))
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- Page 38's multiplicative interpolation formula for a box of coordinate width less
than the number of nonzero field elements, allowing arbitrary signed translations. -/
theorem coefficient_on_box (φ : E →+* K) (v : (ι → ℤ) →₀ E) (j lo : ι → ℤ) (width : ℕ)
    (hwidth : width < Fintype.card Kˣ)
    (hj : ∀ i, lo i ≤ j i ∧ j i ≤ lo i + width)
    (hv : ∀ a ∈ v.support, ∀ i, lo i ≤ a i ∧ a i ≤ lo i + width) :
    φ (v j) = ((Fintype.card Kˣ : K) ^ Fintype.card ι)⁻¹ *
      ∑ x : ι → Kˣ, gridValue φ v x * monomialValue x (-j) := by
  apply coefficient_of_unique_residue
  intro a ha hdiv
  funext i
  exact ResidueBox.eq_of_modEq_of_mem_interval (by exact_mod_cast hwidth) (hv a ha i) (hj i)
    (Int.modEq_of_dvd (hdiv i)).symm

end ResidueFourier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueAmbientCartier
section
/-!
# Cartier on the Laurent polynomial parameter space

The ambient coefficient extractor of §10.1 is additive and moves a Frobenius power out
of a product. Composing extractions adds their iteration counts. These identities apply
before restriction to the curve and retain the signed exponent of the parameter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open ResidueBox
open scoped Classical

variable {K σ : Type*} [Field K] (p u : ℕ) [ExpChar K p] [PerfectRing K p]

/-- The ambient `Λ_q` of (10.2) for `q = p^u`. -/
noncomputable def ambientCartier (f : Laurent σ K) : Laurent σ K :=
  extract (p ^ u) (expChar_pow_pos K p u) (iterateFrobeniusEquiv K p u).symm.toRingHom f

/-- The output coefficient is the inverse Frobenius of the coefficient at the shifted index. -/
theorem ambientCartier_coeff (f : Laurent σ K) (d : Exponent σ) :
    (ambientCartier p u f).coeff d =
    (iterateFrobeniusEquiv K p u).symm (f.coeff (sourceIndex (p ^ u) d)) := rfl

/-- Extraction respects addition, including cancellation of Laurent monomials. -/
theorem ambientCartier_add (f g : Laurent σ K) :
    ambientCartier p u (f + g) = ambientCartier p u f + ambientCartier p u g := by
  ext d
  simp only [ambientCartier_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]

/-- Extracting from zero returns zero. -/
theorem ambientCartier_zero : ambientCartier p u (0 : Laurent σ K) = 0 := by
  ext d
  simp only [ambientCartier_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, map_zero]

/-- Two successive ambient extractions give the extraction at the product of their powers. -/
theorem ambientCartier_comp (v : ℕ) (f : Laurent σ K) :
    ambientCartier p u (ambientCartier p v f) = ambientCartier p (u + v) f := by
  ext d
  simp only [ambientCartier_coeff, iterateFrobeniusEquiv_symm_add_apply]
  congr 3
  funext i
  simp only [sourceIndex, pow_add, Nat.cast_mul]
  ring

private theorem sourceIndex_sub (q : ℕ) (d e : Exponent σ) :
    sourceIndex q (-e + d) = -(q • e) + sourceIndex q d := by
  funext i
  change (q : ℤ) * (-e i + d i) + q - 1 = -(q • e i) + ((q : ℤ) * d i + q - 1)
  rw [nsmul_eq_mul]
  ring

/-- A `q`-th power can be pulled through the ambient Cartier operator. -/
theorem ambientCartier_pow_mul (D f : Laurent σ K) :
    ambientCartier p u (D ^ p ^ u * f) = D * ambientCartier p u f := by
  let : ExpChar (Laurent σ K) p := expChar_of_injective_ringHom
    (f := AddMonoidAlgebra.singleZeroRingHom) (RingHom.injective _) p
  induction D using AddMonoidAlgebra.induction_linear with
  | zero => simp [zero_pow (expChar_pow_pos K p u).ne', ambientCartier_zero]
  | add D G hD hG => rw [add_pow_expChar_pow, add_mul, ambientCartier_add, hD, hG, add_mul]
  | single e b =>
    ext d
    rw [ambientCartier_coeff, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.coeff_single_mul_apply,
      AddMonoidAlgebra.coeff_single_mul_apply, ambientCartier_coeff, sourceIndex_sub, map_mul]
    exact congrArg (· * _) ((iterateFrobeniusEquiv K p u).symm_apply_apply b)

/-- On a monomial with exponents between `0` and `q−1`, the extractor reads just the
top corner of the box. -/
theorem ambientCartier_reduced_single (r : Option σ → ℕ) (hr : ∀ i, r i < p ^ u) :
    ambientCartier p u (AddMonoidAlgebra.single (fun i => (r i : ℤ)) (1 : K)) =
      if r = (fun _ => p ^ u - 1) then 1 else 0 := by
  classical
  let q := p ^ u
  have hq := expChar_pow_pos K p u
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hit (d : Exponent σ) :
      (fun i => (r i : ℤ)) = sourceIndex q d ↔ r = (fun _ => q - 1) ∧ d = 0 := by
    constructor
    · intro h
      have hd (i : Option σ) : d i = 0 := by
        have h' := congrFun h i
        change (r i : ℤ) = (q : ℤ) * d i + q - 1 at h'
        have hupper : (r i : ℤ) < q := by exact_mod_cast hr i
        rcases lt_trichotomy (d i) 0 with hh | hh | hh
        · have := mul_le_mul_of_nonneg_left (show d i ≤ -1 by omega) hq'.le
          linarith [Int.natCast_nonneg (r i)]
        · exact hh
        · have := mul_le_mul_of_nonneg_left (show 1 ≤ d i by omega) hq'.le
          linarith
      refine ⟨?_, funext hd⟩
      funext i
      have h' := congrFun h i
      change (r i : ℤ) = (q : ℤ) * d i + q - 1 at h'
      rw [hd, mul_zero, zero_add] at h'
      omega
    · rintro ⟨rfl, rfl⟩
      funext i
      change ((q - 1 : ℕ) : ℤ) = (q : ℤ) * 0 + q - 1
      rw [Nat.cast_sub (by omega), Nat.cast_one, mul_zero, zero_add]
  ext d
  rw [ambientCartier_coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  change (iterateFrobeniusEquiv K p u).symm (if _ = sourceIndex q d then 1 else 0) =
    (if r = (fun _ => q - 1) then (1 : Laurent σ K) else 0).coeff d
  rw [hit d]
  by_cases ht : r = (fun _ => q - 1)
  · by_cases hd : d = 0
    · simp [ht, hd]
    · simp [ht, hd, AddMonoidAlgebra.one_def]
  · simp [ht]

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueAmbientJet
section
/-!
# Top coefficients of truncated parameter jets

A linear functional reading the top monomial in a box of truncated variables also
reads the same coefficient after translation of polynomials of degree less than
the truncation order in each coordinate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open scoped BigOperators
open ResidueBox

variable {ι σ K B A : Type*}

/-- Translation by constants preserves the coefficient of the top box monomial on reduced
representatives. The hypothesis describes the values of the coefficient functional on the
monomial basis. -/
theorem jet_top_translate [Fintype ι] [CommRing B] [CommRing A] [Algebra B A]
    (n : ℕ) (top : A →ₗ[B] B) (v : ι → B) (ε : ι → A)
    (hbasis : ∀ b : ι → ℕ, (∀ i, b i ≤ n) →
      top (∏ i, ε i ^ b i) = if b = (fun _ => n) then 1 else 0)
    (r : ι → ℕ) (hr : ∀ i, r i ≤ n) :
    top (∏ i, (algebraMap B A (v i) + ε i) ^ r i) = if r = (fun _ => n) then 1 else 0 := by
  classical
  let s := Fintype.piFinset fun i => Finset.range (r i + 1)
  let c (b : ι → ℕ) := ∏ i, (v i ^ (r i - b i)) * (r i).choose (b i)
  have expand : (∏ i, (algebraMap B A (v i) + ε i) ^ r i) =
      ∑ b ∈ s, algebraMap B A (c b) * ∏ i, ε i ^ b i := by
    simp only [add_comm (algebraMap B A _), add_pow, Finset.prod_univ_sum, s]
    apply Finset.sum_congr rfl
    intro b _
    dsimp [c]
    rw [map_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_mul, map_natCast, map_pow]
    ring
  rw [expand, map_sum]
  have term (b : ι → ℕ) (hb : b ∈ s) :
      top (algebraMap B A (c b) * ∏ i, ε i ^ b i) =
        c b * (if b = (fun _ => n) then 1 else 0) := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, hbasis]
    intro i
    have := Finset.mem_range.mp (Fintype.mem_piFinset.mp hb i)
    exact Nat.le_trans (by omega) (hr i)
  by_cases h : r = (fun _ => n)
  · subst r
    rw [ite_eq_left rfl, Finset.sum_eq_single_of_mem (fun _ : ι => n)
      (Fintype.mem_piFinset.mpr (fun _ => Finset.mem_range.mpr (Nat.lt_succ_self _)))]
    · rw [term _ (Fintype.mem_piFinset.mpr (fun _ => Finset.mem_range.mpr (Nat.lt_succ_self _)))]
      simp [c]
    · intro b hb hn
      simp [term b hb, hn]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro b hb
    have hbn : b ≠ (fun _ => n) := by
      intro he
      apply h
      funext i
      have hi := Finset.mem_range.mp (Fintype.mem_piFinset.mp hb i)
      rw [congrFun he i] at hi
      exact le_antisymm (hr i) (by omega)
    simp [term b hb, hbn]

/-- The chart algebra polynomial in the parameter variables and Laurent in the base parameter. -/
abbrev Mixed (σ K : Type*) [CommSemiring K] := AddMonoidAlgebra K ((σ → ℕ) × ℤ)

/-- The exponent embedding distinguishes the invertible parameter from the polynomial variables. -/
def mixedIndex : ((σ → ℕ) × ℤ) →+ Exponent σ where
  toFun e := fun i => i.elim e.2 (fun k => (e.1 k : ℤ))
  map_zero' := by funext i; cases i <;> simp
  map_add' x y := by funext i; cases i <;> simp

/-- Embedding of the mixed chart algebra in the full algebra of signed exponent vectors. -/
noncomputable def mixedToLaurent [CommSemiring K] : Mixed σ K →+* Laurent σ K :=
  AddMonoidAlgebra.mapDomainRingHom K mixedIndex

/-- Distinct mixed Laurent polynomials remain distinct in the full Laurent algebra. -/
theorem mixedToLaurent_injective [CommSemiring K] :
    Function.Injective (mixedToLaurent (K := K) (σ := σ)) := by
  apply AddMonoidAlgebra.mapDomain_injective
  intro x y h
  apply Prod.ext
  · funext i
    exact Int.ofNat_inj.mp (congrFun h (some i))
  · exact congrFun h none

/-- The embedding preserves individual chart monomials and coefficients. -/
theorem mixedToLaurent_single [CommSemiring K] (e : (σ → ℕ) × ℤ) (c : K) :
    mixedToLaurent (AddMonoidAlgebra.single e c) = AddMonoidAlgebra.single (mixedIndex e) c :=
  AddMonoidAlgebra.mapDomain_single

/-- The value of a monomial, with integer powers at the unit parameter. -/
def mixedMonomial [Fintype σ] [CommRing B] (v : σ → B) (t : Bˣ) :
    Multiplicative ((σ → ℕ) × ℤ) →* B where
  toFun e := (↑(t ^ e.toAdd.2) : B) * ∏ i, v i ^ e.toAdd.1 i
  map_one' := by simp
  map_mul' e d := by
    change (↑(t ^ (e.toAdd.2 + d.toAdd.2)) : B) * ∏ i, v i ^ (e.toAdd.1 i + d.toAdd.1 i) = _
    simp only [zpow_add, Units.val_mul, pow_add, Finset.prod_mul_distrib]
    ring

/-- Evaluation on the affine chart, permitting the polynomial variables to vanish. -/
noncomputable def mixedEval [Fintype σ] [CommRing K] [CommRing B]
    (φ : K →+* B) (v : σ → B) (t : Bˣ) : Mixed σ K →+* B :=
  AddMonoidAlgebra.liftNCRingHom φ (mixedMonomial v t) (fun _ _ => Commute.all _ _)

/-- Formula for evaluation on a single chart monomial. -/
theorem mixedEval_single [Fintype σ] [CommRing K] [CommRing B] (φ : K →+* B)
    (v : σ → B) (t : Bˣ) (e : (σ → ℕ) × ℤ) (c : K) :
    mixedEval φ v t (AddMonoidAlgebra.single e c) = φ c * ((↑(t ^ e.2) : B) * ∏ i, v i ^ e.1 i) :=
  AddMonoidAlgebra.liftNCRingHom_single ..

/-- Evaluation commutes with a homomorphism of the target rings, including on negative
powers of the base parameter. -/
theorem mixedEval_map [Fintype σ] [CommRing K] [CommRing B] [CommRing A]
    (φ : K →+* B) (ψ : B →+* A) (v : σ → B) (t : Bˣ) (f : Mixed σ K) :
    ψ (mixedEval φ v t f) =
      mixedEval (ψ.comp φ) (fun i => ψ (v i)) (Units.map ψ.toMonoidHom t) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single e c =>
    rw [mixedEval_single, mixedEval_single, map_mul, map_mul, map_prod]
    simp only [map_pow, RingHom.comp_apply]
    have ht := congrArg Units.val (map_zpow (Units.map ψ.toMonoidHom) t e.2)
    rw [← ht]
    rfl

private theorem mixedEval_jet_pow [Fintype σ] [Field K] [CommRing B] [CommRing A] [Algebra B A]
    (p u : ℕ) [ExpChar A p] (φ : K →+* B) (v : σ → B) (t : Bˣ) (τ : Aˣ)
    (ε : Option σ → A) (hτ : (τ : A) = algebraMap B A (t : B) + ε none)
    (hε : ∀ i, ε i ^ p ^ u = 0) (f : Mixed σ K) :
    (mixedEval ((algebraMap B A).comp φ) (fun i => algebraMap B A (v i) + ε (some i)) τ f) ^ p ^ u =
      algebraMap B A ((mixedEval φ v t f) ^ p ^ u) := by
  let T := iterateFrobenius A p u
  rw [map_pow (algebraMap B A)]
  change T (mixedEval _ _ _ _) = T (algebraMap B A (mixedEval φ v t f))
  rw [mixedEval_map, mixedEval_map φ (algebraMap B A), mixedEval_map]
  congr 2
  · funext i
    change (algebraMap B A (v i) + ε (some i)) ^ p ^ u = (algebraMap B A (v i)) ^ p ^ u
    rw [add_pow_expChar_pow, hε, add_zero]
  · apply Units.ext
    change (τ : A) ^ p ^ u = (algebraMap B A (t : B)) ^ p ^ u
    rw [hτ, add_pow_expChar_pow, hε, add_zero]

/-- The ambient top coefficient after jet evaluation is the Frobenius power of the
point evaluation of `Λ_q f`. The ordinary chart coordinates may vanish, and the base
parameter may have negative exponents. The nilpotents and the functional can belong
to any truncated algebra satisfying the monomial basis identities. -/
theorem ambient_top_jet [Fintype σ] [Field K] [CommRing B] [CommRing A] [Algebra B A]
    (p u : ℕ) [ExpChar K p] [PerfectRing K p] [ExpChar B p] [ExpChar A p]
    (φ : K →+* B) (v : σ → B) (t : Bˣ) (τ : Aˣ) (ε : Option σ → A)
    (hτ : (τ : A) = algebraMap B A (t : B) + ε none) (hε : ∀ i, ε i ^ p ^ u = 0)
    (top : A →ₗ[B] B) (hbasis : ∀ b : Option σ → ℕ, (∀ i, b i ≤ p ^ u - 1) →
      top (∏ i, ε i ^ b i) = if b = (fun _ => p ^ u - 1) then 1 else 0) (f : Mixed σ K) :
    ∃ g : Mixed σ K, mixedToLaurent g = ambientCartier p u (mixedToLaurent f) ∧
      top (mixedEval ((algebraMap B A).comp φ) (fun i => algebraMap B A (v i) + ε (some i)) τ f) =
        (mixedEval φ v t g) ^ p ^ u := by
  classical
  let q := p ^ u
  have hq : 0 < q := expChar_pow_pos K p u
  let jet := mixedEval ((algebraMap B A).comp φ) (fun i => algebraMap B A (v i) + ε (some i)) τ
  let point := mixedEval φ v t
  change ∃ g : Mixed σ K, _ ∧ top (jet f) = (point g) ^ q
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp [ambientCartier_zero], by simp [zero_pow hq.ne']⟩
  | add f h hf hh =>
    obtain ⟨g, hg, ht⟩ := hf
    obtain ⟨k, hk, hu⟩ := hh
    exact ⟨g + k, by rw [map_add, map_add, ambientCartier_add, hg, hk],
      by rw [map_add, map_add, ht, hu, map_add, add_pow_expChar_pow (p := p)]⟩
  | single e c =>
    let d : (σ → ℕ) × ℤ := (fun i => e.1 i / q, e.2 / q)
    let r : Option σ → ℕ := fun i => i.elim (e.2 % q).toNat (fun k => e.1 k % q)
    let m : (σ → ℕ) × ℤ := (fun i => r (some i), r none)
    let D : Mixed σ K := AddMonoidAlgebra.single d ((iterateFrobeniusEquiv K p u).symm c)
    let M : Mixed σ K := AddMonoidAlgebra.single m 1
    have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
    have hrt : (r none : ℤ) = e.2 % q := Int.toNat_of_nonneg (Int.emod_nonneg _ hq'.ne')
    have hr (i : Option σ) : r i < q := by
      cases i with
      | none =>
        exact_mod_cast hrt.trans_lt (Int.emod_lt_of_pos _ hq')
      | some k => exact Nat.mod_lt _ hq
    have hfact : D ^ q * M = AddMonoidAlgebra.single e c := by
      rw [show D = AddMonoidAlgebra.single d _ by rfl, AddMonoidAlgebra.single_pow,
        show M = AddMonoidAlgebra.single m _ by rfl, AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1
      · apply Prod.ext
        · funext i
          change q • (e.1 i / q) + e.1 i % q = e.1 i
          rw [nsmul_eq_mul, add_comm]
          exact Nat.mod_add_div (e.1 i) q
        · change q • (e.2 / (q : ℤ)) + (r none : ℤ) = e.2
          rw [nsmul_eq_mul, hrt, Int.mul_ediv_add_emod]
      · exact (iterateFrobeniusEquiv K p u).apply_symm_apply _
    have hindex : mixedIndex m = fun i => (r i : ℤ) := by funext i; cases i <;> rfl
    have hM : ambientCartier p u (mixedToLaurent M) =
        if r = (fun _ => q - 1) then 1 else 0 := by
      change ambientCartier p u (mixedToLaurent (AddMonoidAlgebra.single m 1)) = _
      rw [mixedToLaurent_single, hindex]
      rw [ambientCartier_reduced_single p u r hr]
      dsimp only [q]
      split_ifs <;> rfl
    have htop : top (jet M) = if r = (fun _ => q - 1) then 1 else 0 := by
      have heval : jet M =
          ∏ i : Option σ, (algebraMap B A (i.elim (t : B) v) + ε i) ^ r i := by
        rw [Fintype.prod_option, show jet M = _ from mixedEval_single _ _ _ m (1 : K)]
        simp only [map_one, one_mul]
        change (↑(τ ^ (r none : ℤ)) : A) * _ = (algebraMap B A (t : B) + ε none) ^ r none * _
        rw [zpow_natCast, Units.val_pow_eq_pow_val, hτ]
        rfl
      rw [heval, jet_top_translate _ top _ ε hbasis r (fun i => Nat.le_sub_one_of_lt (hr i))]
    rw [← hfact, map_mul, map_pow, ambientCartier_pow_mul, hM, map_mul, map_pow,
      mixedEval_jet_pow p u φ v t τ ε hτ hε D, ← Algebra.smul_def, map_smul, htop, smul_eq_mul]
    by_cases h : r = (fun _ => q - 1)
    · exact ⟨D, by simp [h], by simp [h, point, q]⟩
    · exact ⟨0, by simp [h], by simp [h, zero_pow hq.ne']⟩

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResiduePinsBasis
section
/-!
# Coordinates of the finite test space

Each test coordinate consists of a ground-field basis element and an actual Laurent
monomial in the box of §10.2. A coefficient of (10.3) in this basis is one entry of
the matrix in (10.1). The matrix depends linearly on the scalar of the input monomial.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open ResidueBox Module Matrix
open scoped Matrix BigOperators Classical

variable {σ ι β E k : Type*} [Field E] [Field k] [Algebra k E] [Fintype σ] [Fintype ι] [Fintype β]

/-- The basis labels in (10.1), consisting of a constant basis label and a box exponent. -/
abbrev Index (β σ : Type*) (H : ℕ) := β × {e : Exponent σ // InBox H e}

/-- The test with a given basis scalar and monomial exponent. -/
noncomputable def test (B : Basis β k E) {H : ℕ} (i : Index β σ H) : Laurent σ E :=
  AddMonoidAlgebra.single i.2.val (B i.1)

/-- A supported Laurent polynomial is the sum of its single monomials over the finite box. -/
theorem sum_box_single (H : ℕ) (f : Laurent σ E)
    (hs : ∀ e ∈ f.coeff.support, InBox H e) :
    ∑ i : {e : Exponent σ // InBox H e}, AddMonoidAlgebra.single i.val (f.coeff i.val) = f := by
  classical
  apply AddMonoidAlgebra.coeffEquiv.injective
  ext e
  simp only [AddMonoidAlgebra.coeffEquiv_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single]
  by_cases he : InBox H e
  · rw [Finset.sum_eq_single ⟨e, he⟩]
    · simp
    · intro j _ hne
      exact Finsupp.single_eq_of_ne (fun h => hne (Subtype.ext h.symm))
    · simp
  · have hz : f.coeff e = 0 := Finsupp.notMem_support_iff.mp (fun h => he (hs e h))
    rw [hz]
    apply Finset.sum_eq_zero
    intro j _
    exact Finsupp.single_eq_of_ne (fun h => he (h.symm ▸ j.property))

/-- The box-indexed pin vector of a linear functional. -/
noncomputable def pin (B : Basis β k E) (H : ℕ) (ℓ : Laurent σ E →ₗ[k] k) : Index β σ H → k :=
  fun i => ℓ (test B i)

/-- The dual pairing of the prime-field coordinates with the pin vector recovers the
functional on any Laurent polynomial supported in the box. -/
theorem coordinates_pair (B : Basis β k E) (H : ℕ) (ℓ : Laurent σ E →ₗ[k] k)
    (f : Laurent σ E) (hs : ∀ e ∈ f.coeff.support, InBox H e) :
    (∑ i : Index β σ H, B.repr (f.coeff i.2.val) i.1 * pin B H ℓ i) = ℓ f := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc
    _ = ∑ e : {e : Exponent σ // InBox H e}, ℓ (AddMonoidAlgebra.single e.val (f.coeff e.val)) := by
      apply Finset.sum_congr rfl
      intro e _
      let L := ℓ.comp (AddMonoidAlgebra.lsingle (R := k) e.val)
      have h := congrArg L (B.sum_repr (f.coeff e.val))
      simpa only [map_sum, map_smul, smul_eq_mul, L, LinearMap.comp_apply,
        AddMonoidAlgebra.lsingle_apply, pin, test] using h
    _ = _ := by rw [← map_sum, sum_box_single H f hs]

/-- Prime-field-linear dependence of the entire matrix on the monomial scalar.
Each row is the coefficient vector of (10.3). -/
noncomputable def weights (B : Basis β k E) (H q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (μ : Exponent σ) :
    E →ₗ[k] Matrix (Index β σ H) (Index β σ H) k where
  toFun a i j := B.repr ((rowPolynomial q hq g root a (B i.1) i.2.val μ).coeff j.2.val) j.1
  map_add' a b := by
    ext i j
    simp only [rowPolynomial_coeff, add_mul, map_add, Finsupp.add_apply]
    rfl
  map_smul' r a := by
    ext i j
    simp only [rowPolynomial_coeff, smul_mul_assoc, map_smul, Finsupp.smul_apply]
    rfl

/-- Multiplication by the concrete coefficient matrix evaluates each transformed basis test. -/
theorem weights_mul_pin (B : Basis β k E) (L q : ℕ) (hq : 2 ≤ q)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (a : E)
    (μ : Exponent σ) (hμt : μ none = 0) (hμ : ∀ i, 0 ≤ μ (some i) ∧ μ (some i) ≤ L)
    (ℓ : Laurent σ E →ₗ[k] k) :
    let H := radius L (∑ t, (g t).totalDegree)
    weights B H q (by omega) g root μ a *ᵥ pin B H ℓ =
      fun i => ℓ (rowPolynomial q (by omega) g root a (B i.1) i.2.val μ) := by
  funext i
  apply coordinates_pair
  exact fun _ he => row_supported hq g root a (B i.1) i.2.val μ i.2.property hμt hμ he

/-- One nonzero test supported in the box suffices for nonvanishing of the concrete pin. -/
theorem exists_nonzero_pin (B : Basis β k E) (H : ℕ) (ℓ : Laurent σ E →ₗ[k] k)
    (f : Laurent σ E) (hs : ∀ e ∈ f.coeff.support, InBox H e) (hne : ℓ f ≠ 0) :
    ∃ i, pin B H ℓ i ≠ 0 := by
  by_contra! h
  apply hne
  rw [← coordinates_pair B H ℓ f hs]
  simp [h]

end ResiduePins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResiduePinsEval
section
/-!
# Branch evaluation of the finite test space

The coordinate functions may vanish on the branch. Only the parameter has an inverse.
Restriction from the full Laurent exponent array to the mixed chart therefore discards
terms with a negative polynomial-coordinate exponent. Every Laurent array used in the
pins lies in the chart, where evaluation is multiplicative.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox
open scoped BigOperators Classical

variable {σ E A : Type*} [CommSemiring E]

/-- The Laurent coefficient array is polynomial in all the non-parameter coordinates. -/
def chartSupported (f : Laurent σ E) : Prop := ∀ d ∈ f.coeff.support, ∀ i, 0 ≤ d (some i)

theorem mixedIndex_injective : Function.Injective (mixedIndex (σ := σ)) := by
  intro e d h
  apply Prod.ext
  · funext i
    exact Int.ofNat_inj.mp (congrFun h (some i))
  · exact congrFun h none

/-- Retain exactly the coefficients indexed by the mixed chart monomials. -/
noncomputable def restrictChart : Laurent σ E →+ Mixed σ E :=
  AddMonoidAlgebra.comapDomainAddMonoidHom mixedIndex mixedIndex_injective

/-- Restriction is a left inverse to the embedding of the mixed chart. -/
theorem restrictChart_embed (f : Mixed σ E) : restrictChart (mixedToLaurent f) = f := by
  apply AddMonoidAlgebra.coeff_injective
  exact Finsupp.comapDomain_mapDomain mixedIndex mixedIndex_injective f.coeff

/-- Reembedding a chart-supported coefficient array recovers all of it. -/
theorem embed_restrictChart (f : Laurent σ E) (hf : chartSupported f) :
    mixedToLaurent (restrictChart f) = f := by
  apply AddMonoidAlgebra.mapDomain_comapDomain (hf := mixedIndex_injective)
  intro d hd
  refine ⟨(fun i => (d (some i)).toNat, d none), ?_⟩
  funext i
  cases i with
  | none => rfl
  | some i => exact Int.toNat_of_nonneg (hf d hd i)

/-- A single monomial with nonnegative polynomial coordinates belongs to the chart. -/
theorem chartSupported_single (d : Exponent σ) (a : E) (hd : ∀ i, 0 ≤ d (some i)) :
    chartSupported (AddMonoidAlgebra.single d a) := by
  intro e he
  have : e = d := Finset.mem_singleton.mp (Finsupp.support_single_subset he)
  rwa [this]

/-- The embedded chart has no negative exponents in its polynomial coordinates. -/
theorem chartSupported_embed (f : Mixed σ E) : chartSupported (mixedToLaurent f) := by
  intro d hd
  change d ∈ (f.coeff.mapDomain mixedIndex).support at hd
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hd)
  exact fun i => Int.natCast_nonneg (e.1 i)

variable [Fintype σ]

/-- The additive extension of mixed-chart evaluation to signed exponent arrays. -/
noncomputable def evaluate {F : Type*} [CommRing F] [CommRing A]
    (φ : F →+* A) (x : σ → A) (t : Aˣ) : Laurent σ F →+ A :=
  (mixedEval φ x t).toAddMonoidHom.comp restrictChart

/-- Evaluation of an embedded chart polynomial is its ordinary mixed evaluation. -/
theorem evaluate_embed {F : Type*} [CommRing F] [CommRing A] (φ : F →+* A)
    (x : σ → A) (t : Aˣ) (f : Mixed σ F) :
    evaluate φ x t (mixedToLaurent f) = mixedEval φ x t f := by
  change mixedEval φ x t (restrictChart (mixedToLaurent f)) = _
  rw [restrictChart_embed]

/-- The monomial value of the basis test, allowing a negative time exponent. -/
theorem evaluate_test {k F β : Type*} [Field k] [Field F] [Algebra k F] [CommRing A]
    (φ : F →+* A) (x : σ → A) (t : Aˣ) (B : Module.Basis β k F)
    {H : ℕ} (i : Index β σ H) :
    evaluate φ x t (test B i) = φ (B i.1) *
      ((↑(t ^ i.2.val none) : A) * ∏ s, x s ^ (i.2.val (some s)).toNat) := by
  let d : (σ → ℕ) × ℤ := (fun s => (i.2.val (some s)).toNat, i.2.val none)
  have hd : mixedIndex d = i.2.val := by
    funext j
    cases j with
    | none => rfl
    | some s => exact Int.toNat_of_nonneg (i.2.property.2 s).1
  change evaluate φ x t (AddMonoidAlgebra.single i.2.val (B i.1)) = _
  rw [← hd, ← mixedToLaurent_single, evaluate_embed, mixedEval_single]
  rfl

/-- The extended evaluation is multiplicative on the actual chart. -/
theorem evaluate_mul {F : Type*} [CommRing F] [CommRing A] (φ : F →+* A)
    (x : σ → A) (t : Aˣ) (f g : Laurent σ F) (hf : chartSupported f) (hg : chartSupported g) :
    evaluate φ x t (f * g) = evaluate φ x t f * evaluate φ x t g := by
  conv_lhs => rw [← embed_restrictChart f hf, ← embed_restrictChart g hg, ← map_mul]
  rw [evaluate_embed, map_mul]
  rfl

omit [Fintype σ] in
/-- The output of the box test extraction has nonnegative polynomial coordinates. -/
theorem chartSupported_extracted_test {ι F : Type*} [Fintype ι] [CommSemiring F]
    (L q : ℕ) (hq : 2 ≤ q) (g : ι → MvPolynomial (Option σ) F) (root : F →+* F)
    (b : F) (e : Exponent σ) (he : InBox (radius L (∑ i, (g i).totalDegree)) e) :
    chartSupported (extract q (by omega) root (AddMonoidAlgebra.single e b * equationProduct q g)) := by
  intro d hd i
  have hrow : d ∈ (rowPolynomial q (by omega) g root 1 b e 0).coeff.support := by
    change d ∈ ((1 : Laurent σ F) * extract q (by omega) root
      (AddMonoidAlgebra.single e b * equationProduct q g)).coeff.support
    simpa only [one_mul] using hd
  exact ((row_supported hq g root 1 b e 0 he rfl (fun _ => ⟨le_rfl, Int.natCast_nonneg _⟩)
    hrow).2 i).1

end ResiduePins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueLaurent
section
/-! # Cartier extraction at a branch

Section 10 of *An explicit VNP family requires superpolynomial border circuit size
over every field* works in a completion κ((s)). We represent a differential
η = f(s) ds by its Laurent coefficient series f(s).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries
open scoped LaurentSeries PowerSeries

variable {K : Type*} [Field K]

private theorem frobenius_shift (p u : ℕ) [ExpChar K p] (D : LaurentSeries K) :
    D ^ p ^ u =
      single ((p ^ u : ℕ) * D.order : ℤ) 1 *
      ofPowerSeries ℤ K (PowerSeries.map (iterateFrobenius K p u)
        (PowerSeries.expand (p ^ u) (expChar_pow_pos K p u).ne' D.powerSeriesPart)) := by
  rw [PowerSeries.map_iterateFrobenius_expand p (expChar_pos K p).ne', map_pow,
    ← one_pow (p ^ u) (M := K), ← nsmul_eq_mul, ← single_pow, ← mul_pow]
  congr 1
  exact D.single_order_mul_powerSeriesPart.symm

/-- Frobenius raises the coefficient to the same power and multiplies its index by that power. -/
theorem coeff_pow_frobenius_mul (p u : ℕ) [ExpChar K p] (D : LaurentSeries K) (i : ℤ) :
    (D ^ p ^ u).coeff ((p ^ u : ℕ) * i) = D.coeff i ^ p ^ u := by
  let q := p ^ u
  have hq := expChar_pow_pos K p u
  have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
  by_cases h : i < D.order
  · rw [coeff_eq_zero_of_lt_order h, zero_pow hq.ne', coeff_eq_zero_of_lt_order]
    rw [order_pow, nsmul_eq_mul]
    exact mul_lt_mul_of_pos_left h hq'
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, i = D.order + k := ⟨(i - D.order).toNat, by omega⟩
    rw [hk, frobenius_shift p u D, coeff_single_mul, one_mul,
      show ((p ^ u : ℕ) : ℤ) * (D.order + k) - (p ^ u : ℕ) * D.order =
        (↑((p ^ u) * k) : ℤ) by push_cast; ring, ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map, PowerSeries.coeff_expand_mul, LaurentSeries.powerSeriesPart_coeff]
    rfl

/-- All other Laurent coefficients of a Frobenius power vanish. -/
theorem coeff_pow_frobenius_of_not_dvd (p u : ℕ) [ExpChar K p] (D : LaurentSeries K) (i : ℤ)
    (hi : ¬ ((p ^ u : ℕ) : ℤ) ∣ i) : (D ^ p ^ u).coeff i = 0 := by
  by_cases h : i < ((p ^ u : ℕ) : ℤ) * D.order
  · apply coeff_eq_zero_of_lt_order
    simpa [order_pow, nsmul_eq_mul] using h
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, i - ((p ^ u : ℕ) : ℤ) * D.order = k :=
      ⟨(i - ((p ^ u : ℕ) : ℤ) * D.order).toNat, by omega⟩
    have hd : ¬ p ^ u ∣ k := by
      intro hd
      apply hi
      rw [← sub_add_cancel i (((p ^ u : ℕ) : ℤ) * D.order), hk]
      exact dvd_add (Int.natCast_dvd_natCast.mpr hd) (dvd_mul_right _ _)
    rw [frobenius_shift p u D, coeff_single_mul, one_mul, hk, ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map, PowerSeries.coeff_expand_of_not_dvd _ _ _ hd, map_zero]



variable (p u : ℕ) [ExpChar K p] [PerfectRing K p]

/-- The Cartier operator on the coefficients of differentials in κ((s)) ds, for q = pᵘ. -/
noncomputable def cartier (η : LaurentSeries K) : LaurentSeries K :=
  ofSuppBddBelow (fun i : ℤ => (iterateFrobeniusEquiv K p u).symm
    (η.coeff ((p ^ u : ℕ) * i + (p ^ u : ℕ) - 1))) <| by
    refine ⟨min 0 η.order - 1, fun i hi => ?_⟩
    contrapose! hi
    rw [Function.notMem_support, coeff_eq_zero_of_lt_order, map_zero]
    have hq : (1 : ℤ) ≤ ((p ^ u : ℕ) : ℤ) := by exact_mod_cast expChar_pow_pos K p u
    have hi' : i + 1 ≤ 0 := by omega
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq) hi', min_le_right 0 η.order]

/-- The coefficient of sⁱ in the extracted differential. -/
theorem cartier_coeff (η : LaurentSeries K) (i : ℤ) :
    (cartier p u η).coeff i = (iterateFrobeniusEquiv K p u).symm
      (η.coeff ((p ^ u : ℕ) * i + (p ^ u : ℕ) - 1)) := rfl

/-- Residue of the differential η(s) ds at the chosen uniformizer. -/
def res (η : LaurentSeries K) : K := η.coeff (-1)

/-- Cartier extracts the inverse Frobenius of the residue. -/
theorem res_cartier (η : LaurentSeries K) :
    res (cartier p u η) = (iterateFrobeniusEquiv K p u).symm (res η) := by
  simp [res, cartier_coeff]

/-- Multiplication by a q-th power before Cartier becomes ordinary multiplication after it. -/
theorem cartier_pow_mul (D η : LaurentSeries K) :
    cartier p u (D ^ p ^ u * η) = D * cartier p u η := by
  ext k
  let q : ℤ := (p ^ u : ℕ)
  let j : ℤ := q * k + q - 1
  have hq : q ≠ 0 := by dsimp [q]; exact_mod_cast (expChar_pow_pos K p u).ne'
  let e := iterateFrobeniusEquiv K p u
  apply e.injective
  change e (e.symm ((D ^ p ^ u * η).coeff j)) = e ((D * cartier p u η).coeff k)
  rw [e.apply_symm_apply, coeff_mul, coeff_mul, map_sum]
  symm
  have indexEq {a b : ℤ} (hab : a + b = k) :
      j - q * a = q * b + q - 1 := by dsimp [j]; rw [← hab]; ring
  have leftDiv {a : ℤ} (h : (D ^ p ^ u).coeff a ≠ 0) : q ∣ a :=
    by_contra fun hn => h (coeff_pow_frobenius_of_not_dvd p u D a hn)
  apply Finset.sum_nbij' (fun ab : ℤ × ℤ => (q * ab.1, j - q * ab.1))
    (fun ab : ℤ × ℤ => (ab.1 / q, k - ab.1 / q))
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_antidiagonal, mem_support] at hab ⊢
    obtain ⟨ha, hb, hk⟩ := hab
    rw [coeff_pow_frobenius_mul, indexEq hk]
    exact ⟨pow_ne_zero _ ha, fun hz => hb (by rw [cartier_coeff, hz, map_zero]), by
      dsimp [j]; rw [← hk]; ring⟩
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_antidiagonal, mem_support] at hab ⊢
    obtain ⟨ha, hb, h⟩ := hab
    have hqa := Int.mul_ediv_cancel_of_dvd (leftDiv ha)
    have hkb : q * (k - a / q) + q - 1 = b := by
      dsimp [j] at h
      rw [mul_sub, hqa]
      omega
    refine ⟨?_, ?_, by omega⟩
    · rw [← hqa, coeff_pow_frobenius_mul] at ha
      exact fun hz => ha (by rw [hz, zero_pow (expChar_pow_pos K p u).ne'])
    · rw [cartier_coeff, hkb]
      simpa only [map_zero] using e.symm.injective.ne hb
  · rintro ⟨a, b⟩ hab
    have hk := (Finset.mem_antidiagonal.mp hab).2.2
    simp only [Int.mul_ediv_cancel_left _ hq, Prod.mk.injEq, true_and]
    omega
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, _, h⟩ := Finset.mem_antidiagonal.mp hab
    have hqa := Int.mul_ediv_cancel_of_dvd (leftDiv ((mem_support _ _).mp ha))
    simp only [hqa, Prod.mk.injEq, true_and]
    omega
  · rintro ⟨a, b⟩ hab
    have hk := (Finset.mem_antidiagonal.mp hab).2.2
    rw [map_mul, coeff_pow_frobenius_mul, indexEq hk, cartier_coeff]
    change D.coeff a ^ p ^ u * e (e.symm _) = _
    rw [e.apply_symm_apply]

omit [PerfectRing K p] in
/-- If A is regular, its nonconstant part vanishes to positive order. Raising it to
q cancels every pole of the test of order at most q, even when the monomials
which sum to A individually have poles. -/
theorem res_pow_mul_of_regular (A η : LaurentSeries K) (hA : 0 ≤ A.order)
    (hη : -((p ^ u : ℕ) : ℤ) ≤ η.order) :
    res (A ^ p ^ u * η) = A.coeff 0 ^ p ^ u * res η := by
  have : ExpChar (LaurentSeries K) p :=
    expChar_of_injective_ringHom (f := HahnSeries.C) HahnSeries.C_injective p
  let z := A.coeff 0
  let d := A - C z
  have hq := expChar_pow_pos K p u
  have cancel : res (d ^ p ^ u * η) = 0 := by
    by_cases hd : d = 0
    · simp [hd, res, zero_pow hq.ne']
    by_cases he : η = 0
    · simp [he, res]
    have hpos : 1 ≤ d.order := by
      apply (le_order_iff_forall hd).mpr
      intro j hj
      change (A - C z).coeff j = 0
      rw [coeff_sub, C_apply]
      rcases eq_or_lt_of_le (show j ≤ 0 by omega) with rfl | hj'
      · simp [z]
      · rw [coeff_eq_zero_of_lt_order (hj'.trans_le hA), coeff_single_of_ne hj'.ne, sub_zero]
    apply coeff_eq_zero_of_lt_order
    rw [order_mul (pow_ne_zero _ hd) he, order_pow, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hpos
      (show 0 ≤ ((p ^ u : ℕ) : ℤ) from Int.natCast_nonneg _)
    linarith
  have hr := sub_pow_expChar_pow (p := p) A (C z) u
  change (d ^ p ^ u * η).coeff (-1) = 0 at cancel
  rw [show d ^ p ^ u = A ^ p ^ u - C (z ^ p ^ u) by simpa [d] using hr,
    sub_mul, coeff_sub, C_apply, coeff_single_mul] at cancel
  simpa only [res, sub_zero, z] using sub_eq_zero.mp cancel

/-- Absolute trace of the Laurent residue, the functional used for the pins. -/
noncomputable def tracedRes [Algebra (ZMod p) K] (η : LaurentSeries K) : ZMod p :=
  Algebra.trace (ZMod p) K (res η)

/-- Absolute trace is invariant under the inverse coefficient Frobenius. -/
theorem tracedRes_cartier [Algebra (ZMod p) K] (η : LaurentSeries K) :
    tracedRes p (cartier p u η) = tracedRes p η := by
  rw [tracedRes, res_cartier, tracedRes]
  let e := (iterateFrobeniusEquiv K p u).symm
  have he : ∀ x : ZMod p, e (algebraMap (ZMod p) K x) = algebraMap (ZMod p) K x :=
    DFunLike.congr_fun (RingHom.ext_zmod (e.toRingHom.comp (algebraMap _ _)) (algebraMap _ _))
  exact Algebra.trace_eq_of_algEquiv (AlgEquiv.ofRingEquiv he) (res η)

/-- In the prime field the complete regular sum acts on every traced residue test
by its special value. This is the scalar equality behind (10.1). -/
theorem tracedRes_mul_cartier_of_regular [Algebra (ZMod p) K] (A η : LaurentSeries K)
    (z : ZMod p) (hz : A.coeff 0 = algebraMap (ZMod p) K z) (hA : 0 ≤ A.order)
    (hη : -((p ^ u : ℕ) : ℤ) ≤ η.order) :
    tracedRes p (A * cartier p u η) = z * tracedRes p η := by
  rw [← cartier_pow_mul, tracedRes_cartier, tracedRes, res_pow_mul_of_regular p u A η hA hη, hz]
  have hpow : (algebraMap (ZMod p) K z) ^ p ^ u = algebraMap (ZMod p) K z :=
    DFunLike.congr_fun (RingHom.ext_zmod
      ((iterateFrobenius K p u).comp (algebraMap (ZMod p) K)) (algebraMap (ZMod p) K)) z
  rw [hpow, ← Algebra.smul_def, map_smul, smul_eq_mul, tracedRes]

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueLaurentJet
section
/-! # Frobenius coordinates and truncated Taylor evaluation

Grouping all integer exponents modulo q = pᵘ gives a basis of κ((s)) over
its q-th powers. The truncated Taylor evaluation sends s to s + δ and keeps
all q-th powers fixed, for δᵠ = 0. This includes series with poles at s = 0.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries
open scoped LaurentSeries

variable {K : Type*} [Field K] (p u : ℕ) [ExpChar K p] [PerfectRing K p]

/-- The Laurent uniformizer s. -/
noncomputable def parameter (K : Type*) [Field K] : LaurentSeries K := single 1 1

private theorem parameter_pow (r : ℕ) : parameter K ^ r = single (r : ℤ) 1 := by
  simp [parameter, single_pow]

/-- The q-th roots of the coefficients in a fixed exponent class r modulo q. -/
noncomputable def sectionSeries (r : ℕ) (D : LaurentSeries K) : LaurentSeries K :=
  cartier p u (single (((p ^ u : ℕ) : ℤ) - 1 - r) 1 * D)

/-- Laurent coefficient formula for a Frobenius coordinate. -/
theorem sectionSeries_coeff (r : ℕ) (D : LaurentSeries K) (k : ℤ) :
    (sectionSeries p u r D).coeff k =
      (iterateFrobeniusEquiv K p u).symm (D.coeff ((p ^ u : ℕ) * k + r)) := by
  rw [sectionSeries, cartier_coeff, coeff_single_mul, one_mul]
  congr 2
  ring

private theorem sectionSeries_add (r : ℕ) (D E : LaurentSeries K) :
    sectionSeries p u r (D + E) = sectionSeries p u r D + sectionSeries p u r E := by
  ext k
  simp only [sectionSeries_coeff, coeff_add, map_add]

private theorem sectionSeries_zero (r : ℕ) : sectionSeries p u r (0 : LaurentSeries K) = 0 := by
  ext k
  simp only [sectionSeries_coeff, coeff_zero, map_zero]

omit [ExpChar K p] [PerfectRing K p] in
private theorem section_term_coeff (r : ℕ) (U : LaurentSeries K) (k : ℤ) :
    (parameter K ^ r * U ^ p ^ u).coeff k = (U ^ p ^ u).coeff (k - r) := by
  rw [parameter_pow, coeff_single_mul, one_mul]

omit [PerfectRing K p] in
private theorem section_term_other (r : ℕ) (U : LaurentSeries K) (k : ℤ)
    (hr : r < p ^ u) (hk : k % (p ^ u : ℕ) ≠ r) :
    (parameter K ^ r * U ^ p ^ u).coeff k = 0 := by
  rw [section_term_coeff]
  apply coeff_pow_frobenius_of_not_dvd
  rintro ⟨a, ha⟩
  apply hk
  rw [show k = r + (p ^ u : ℕ) * a by omega, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hr)]

/-- Unique reconstruction of a Laurent series from all its q Frobenius coordinates. -/
theorem sum_sections (D : LaurentSeries K) :
    ∑ r ∈ Finset.range (p ^ u), parameter K ^ r * sectionSeries p u r D ^ p ^ u = D := by
  ext k
  let q : ℤ := (p ^ u : ℕ)
  have hq : 0 < q := by dsimp [q]; exact_mod_cast expChar_pow_pos K p u
  let r := (k % q).toNat
  have hr : (r : ℤ) = k % q := Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')
  have hr' : r < p ^ u := by
    exact_mod_cast (show (r : ℤ) < ((p ^ u : ℕ) : ℤ) from hr.trans_lt (Int.emod_lt_of_pos _ hq))
  rw [coeff_sum, Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr')]
  · rw [section_term_coeff, hr]
    have hkr : q * (k / q) + k % q = k := Int.mul_ediv_add_emod k q
    rw [show k - k % q = q * (k / q) by omega, coeff_pow_frobenius_mul, sectionSeries_coeff,
      hr, hkr]
    exact (iterateFrobeniusEquiv K p u).apply_symm_apply _
  · intro b hb hbr
    apply section_term_other p u b _ k (Finset.mem_range.mp hb)
    rw [← hr]
    exact_mod_cast hbr.symm

private theorem section_coordinate (r i : ℕ) (hr : r < p ^ u) (hi : i < p ^ u)
    (U : LaurentSeries K) :
    sectionSeries p u i (parameter K ^ r * U ^ p ^ u) = if i = r then U else 0 := by
  ext k
  rw [sectionSeries_coeff]
  by_cases h : i = r
  · subst i
    rw [ite_eq_left rfl, section_term_coeff, add_sub_cancel_right, coeff_pow_frobenius_mul]
    exact (iterateFrobeniusEquiv K p u).symm_apply_apply _
  · rw [ite_eq_right h, section_term_other p u r U _ hr, map_zero, coeff_zero]
    rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _)
      (by exact_mod_cast hi)]
    exact_mod_cast h

/-- The last Frobenius coordinate is exactly the Cartier operator on differentials. -/
theorem section_last (D : LaurentSeries K) :
    sectionSeries p u (p ^ u - 1) D = cartier p u D := by
  ext k
  rw [sectionSeries_coeff, cartier_coeff, Nat.cast_sub (expChar_pow_pos K p u), Nat.cast_one]
  congr 2
  ring


variable {R : Type*} [CommRing R]

/-- Evaluation of the Frobenius expansion at v in a coefficient algebra. -/
noncomputable def jetAdd (f : LaurentSeries K →+* R) (v : R) : LaurentSeries K →+ R where
  toFun D := ∑ r ∈ Finset.range (p ^ u), v ^ r * f (sectionSeries p u r D ^ p ^ u)
  map_zero' := by simp [sectionSeries_zero, zero_pow (expChar_pow_pos K p u).ne']
  map_add' D E := by
    have : ExpChar (LaurentSeries K) p :=
      expChar_of_injective_ringHom (f := HahnSeries.C) HahnSeries.C_injective p
    simp only [sectionSeries_add, add_pow_expChar_pow, map_add, mul_add, Finset.sum_add_distrib]

private theorem jetAdd_term (f : LaurentSeries K →+* R) (v : R)
    (r : ℕ) (hr : r < p ^ u) (U : LaurentSeries K) :
    jetAdd p u f v (parameter K ^ r * U ^ p ^ u) = v ^ r * f (U ^ p ^ u) := by
  change ∑ i ∈ Finset.range _, _ = _
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr)]
  · rw [section_coordinate p u r r hr hr, ite_eq_left rfl]
  · intro i hi hir
    rw [section_coordinate p u r i hr (Finset.mem_range.mp hi), ite_eq_right hir,
      zero_pow (expChar_pow_pos K p u).ne', map_zero, mul_zero]

private theorem jetAdd_term_any (f : LaurentSeries K →+* R) (v : R)
    (hv : v ^ p ^ u = f (parameter K ^ p ^ u)) (r : ℕ) (U : LaurentSeries K) :
    jetAdd p u f v (parameter K ^ r * U ^ p ^ u) = v ^ r * f (U ^ p ^ u) := by
  let q := p ^ u
  let a := r / q
  let b := r % q
  have hr : b + q * a = r := Nat.mod_add_div _ _
  have hrem : b < q := Nat.mod_lt _ (expChar_pow_pos K p u)
  have rewriteTerm : parameter K ^ r * U ^ q =
      parameter K ^ b * (parameter K ^ a * U) ^ q := by
    rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, Nat.mul_comm a q, hr]
  rw [rewriteTerm, jetAdd_term p u f v b hrem, mul_pow, map_mul, ← mul_assoc, ← pow_mul,
    Nat.mul_comm a q, pow_mul, map_pow, ← hv, ← pow_mul, ← pow_add, hr]

/-- Frobenius coordinates define a ring homomorphism whenever the new parameter has
the same q-th power as the original one. -/
noncomputable def jetHom (f : LaurentSeries K →+* R) (v : R)
    (hv : v ^ p ^ u = f (parameter K ^ p ^ u)) : LaurentSeries K →+* R where
  __ := jetAdd p u f v
  map_one' := by
    change jetAdd p u f v 1 = 1
    simpa only [pow_zero, one_mul, one_pow, map_one] using
      jetAdd_term p u f v 0 (expChar_pow_pos K p u) 1
  map_mul' D E := by
    change jetAdd p u f v (D * E) = jetAdd p u f v D * jetAdd p u f v E
    let q := p ^ u
    let term (i : ℕ) (U : LaurentSeries K) := parameter K ^ i * U ^ q
    have hterm (i j : ℕ) (U V : LaurentSeries K) :
        jetAdd p u f v (term i U * term j V) =
          jetAdd p u f v (term i U) * jetAdd p u f v (term j V) := by
      change jetAdd p u f v (parameter K ^ i * U ^ q * (parameter K ^ j * V ^ q)) = _
      rw [mul_mul_mul_comm, ← pow_add, ← mul_pow, jetAdd_term_any p u f v hv]
      change v ^ (i + j) * f ((U * V) ^ q) =
        jetAdd p u f v (parameter K ^ i * U ^ q) * jetAdd p u f v (parameter K ^ j * V ^ q)
      rw [jetAdd_term_any p u f v hv, jetAdd_term_any p u f v hv, pow_add, mul_pow,
        map_mul, mul_mul_mul_comm]
    conv => lhs; rw [← sum_sections p u D, ← sum_sections p u E]
    conv => rhs; rw [← sum_sections p u D, ← sum_sections p u E]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm j i _ _

/-- On a monomial times a q-th power, the jet substitutes v for s and leaves the
q-th power in the coefficient ring. -/
theorem jetHom_term (f : LaurentSeries K →+* R) (v : R)
    (hv : v ^ p ^ u = f (parameter K ^ p ^ u)) (r : ℕ) (U : LaurentSeries K) :
    jetHom p u f v hv (parameter K ^ r * U ^ p ^ u) = v ^ r * f (U ^ p ^ u) :=
  jetAdd_term_any p u f v hv r U

/-- Evaluating s + δ for a nilpotent infinitesimal δ of order at most q. -/
noncomputable def taylorJet [ExpChar R p] (f : LaurentSeries K →+* R) (δ : R)
    (hδ : δ ^ p ^ u = 0) : LaurentSeries K →+* R :=
  jetHom p u f (f (parameter K) + δ) <| by rw [add_pow_expChar_pow, hδ, add_zero, map_pow]


/-- Polynomial of degree less than q representing the truncated Taylor expansion. -/
noncomputable def jetPolynomial (D : LaurentSeries K) : Polynomial (LaurentSeries K) :=
  ∑ r ∈ Finset.range (p ^ u),
    Polynomial.C (sectionSeries p u r D ^ p ^ u) * (Polynomial.X + Polynomial.C (parameter K)) ^ r

/-- The Taylor representative of a single Frobenius-basis term. -/
theorem jetPolynomial_term (r : ℕ) (hr : r < p ^ u) (U : LaurentSeries K) :
    jetPolynomial p u (parameter K ^ r * U ^ p ^ u) =
      Polynomial.C (U ^ p ^ u) * (Polynomial.X + Polynomial.C (parameter K)) ^ r := by
  rw [jetPolynomial, Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr)]
  · rw [section_coordinate p u r r hr hr, ite_eq_left rfl]
  · intro i hi hir
    rw [section_coordinate p u r i hr (Finset.mem_range.mp hi), ite_eq_right hir,
      zero_pow (expChar_pow_pos K p u).ne', map_zero, zero_mul]

/-- Evaluating the representative at a nilpotent element gives the Taylor homomorphism. -/
theorem eval_jetPolynomial [ExpChar R p] (f : LaurentSeries K →+* R) (δ : R)
    (hδ : δ ^ p ^ u = 0) (D : LaurentSeries K) :
    (jetPolynomial p u D).eval₂ f δ = taylorJet p u f δ hδ D := by
  change (jetPolynomial p u D).eval₂ f δ =
    ∑ r ∈ Finset.range (p ^ u), (f (parameter K) + δ) ^ r * f (sectionSeries p u r D ^ p ^ u)
  simp only [jetPolynomial, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_X]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm, mul_comm]

/-- The coefficient of the last surviving Taylor term, u^(q−1), is the q-th power
of the Laurent coefficient series of the Cartier differential. -/
theorem jetPolynomial_top_coeff (D : LaurentSeries K) :
    (jetPolynomial p u D).coeff (p ^ u - 1) = cartier p u D ^ p ^ u := by
  classical
  have hq := expChar_pow_pos K p u
  rw [jetPolynomial, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single_of_mem (p ^ u - 1) (Finset.mem_range.mpr (by omega))]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, section_last]
    simp
  · intro i hi hne
    have hlt : i < p ^ u - 1 := by have := Finset.mem_range.mp hi; omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt hlt]
    simp

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResiduePins
section
/-!
# The matrix eigenvector identity at a Laurent branch

The functional in Lemma 10.1 takes absolute trace of the residue after multiplying
by the test differential. The local input to the matrix construction is exactly
the curve-coordinate Cartier identity (10.2) and the bound on the poles of the tests.
The regularity requirement is on the complete polynomial sum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox Module Matrix
open scoped Matrix BigOperators Classical

variable {σ ι β E κ : Type*} [Field E] [Field κ] [Fintype σ] [Fintype ι] [Fintype β]
variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) κ]
variable (φ : E →+* LaurentSeries κ) (x : σ → LaurentSeries κ) (t : (LaurentSeries κ)ˣ)
variable (η₀ : LaurentSeries κ)

/-- Absolute trace of residue as an additive map on the branch. -/
noncomputable def traceResidueHom : LaurentSeries κ →+ ZMod p :=
  (Algebra.trace (ZMod p) κ).toAddMonoidHom.comp (HahnSeries.coeff.addMonoidHom (-1))

/-- The prime-field functional on the Laurent arrays used as finite tests. -/
noncomputable def testFunctional : Laurent σ E →ₗ[ZMod p] ZMod p :=
  ((traceResidueHom p).comp ((AddMonoidHom.mulRight η₀).comp (evaluate φ x t))).toZModLinearMap p

/-- Definition of the pin functional in the branch coordinate. -/
theorem testFunctional_apply (f : Laurent σ E) :
    testFunctional p φ x t η₀ f = tracedRes p (evaluate φ x t f * η₀) := rfl

variable [CharP κ p] [PerfectRing κ p]

/-- Compatibility (10.2) at one Frobenius power for the actual mixed coordinate algebra. -/
def CartierCompatibility (u : ℕ) (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) : Prop :=
  ∀ f : Mixed σ E,
    evaluate φ x t (extract (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) root
      (mixedToLaurent f * equationProduct (p ^ u) g)) * η₀ =
      cartier p u (mixedEval φ x t f * η₀)

omit [Algebra (ZMod p) E] [Algebra (ZMod p) κ] in
private theorem compatibility_of_supported (u : ℕ) (g : ι → MvPolynomial (Option σ) E)
    (root : E →+* E) (h : CartierCompatibility p φ x t η₀ u g root)
    (f : Laurent σ E) (hf : chartSupported f) :
    evaluate φ x t (extract (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) root
      (f * equationProduct (p ^ u) g)) * η₀ =
      cartier p u (evaluate φ x t f * η₀) := by
  have h' := h (restrictChart f)
  rwa [embed_restrictChart f hf] at h'

/-- The rows of (10.3) act on the traced residue pin as multiplication by the residue of
the complete regular polynomial, proving the eigenvector calculation of (10.1). -/
theorem eigenvector (B : Basis β (ZMod p) E) (L u : ℕ) (hq : 2 ≤ p ^ u)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E)
    (hCartier : CartierCompatibility p φ x t η₀ u g root)
    (A : Laurent σ E) (z : ZMod p)
    (hμ : ∀ μ ∈ A.coeff.support, μ none = 0 ∧ ∀ i, 0 ≤ μ (some i) ∧ μ (some i) ≤ L)
    (hregular : 0 ≤ (evaluate φ x t A).order)
    (hvalue : (evaluate φ x t A).coeff 0 = algebraMap (ZMod p) κ z)
    (hpole : ∀ i : Index β σ (radius L (∑ j, (g j).totalDegree)),
      -((p ^ u : ℕ) : ℤ) ≤ (evaluate φ x t (test B i) * η₀).order) :
    let H := radius L (∑ j, (g j).totalDegree)
    let Ω := pin B H (testFunctional p φ x t η₀)
    (∑ μ ∈ A.coeff.support, weights B H (p ^ u) (by omega) g root μ (A.coeff μ)) *ᵥ Ω =
      z • Ω := by
  let H := radius L (∑ j, (g j).totalDegree)
  let ℓ := testFunctional p φ x t η₀
  funext i
  let η := evaluate φ x t (test B i) * η₀
  have hi : chartSupported (test B i) :=
    chartSupported_single i.2.val (B i.1) fun j => (i.2.property.2 j).1
  have row (μ : Exponent σ) (hmem : μ ∈ A.coeff.support) :
      (weights B H (p ^ u) (by omega) g root μ (A.coeff μ) *ᵥ pin B H ℓ) i =
        traceResidueHom p (evaluate φ x t (.single μ (A.coeff μ)) * cartier p u η) := by
    obtain ⟨ht, hpos⟩ := hμ μ hmem
    rw [weights_mul_pin B L (p ^ u) hq g root (A.coeff μ) μ ht hpos ℓ]
    change tracedRes p (evaluate φ x t (AddMonoidAlgebra.single μ (A.coeff μ) *
      extract (p ^ u) (by omega) root (test B i * equationProduct (p ^ u) g)) * η₀) = _
    have hTest : chartSupported (extract (p ^ u) (by omega) root
        (test B i * equationProduct (p ^ u) g)) :=
      chartSupported_extracted_test L _ hq g root (B i.1) i.2.val i.2.property
    rw [evaluate_mul φ x t _ _ (chartSupported_single μ (A.coeff μ) (fun j => (hpos j).1))
      hTest, mul_assoc,
      compatibility_of_supported p φ x t η₀ u g root hCartier (test B i) hi]
    rfl
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  calc
    _ = ∑ μ ∈ A.coeff.support, traceResidueHom p
        (evaluate φ x t (.single μ (A.coeff μ)) * cartier p u η) :=
      Finset.sum_congr rfl row
    _ = tracedRes p (evaluate φ x t A * cartier p u η) := by
      rw [← map_sum, ← Finset.sum_mul, ← map_sum]
      exact congrArg (fun f => traceResidueHom p (evaluate φ x t f * cartier p u η))
        (AddMonoidAlgebra.sum_coeff_single A)
    _ = _ := tracedRes_mul_cartier_of_regular p u _ η z hvalue hregular (hpole i)

/-- A trace-one polynomial test, of any initial degree, implies that a coordinate of
the fixed finite pin vector is nonzero. Only this proof chooses a larger Frobenius power. -/
theorem nonzero_of_trace_one (B : Basis β (ZMod p) E) (L : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (root : ℕ → (E →+* E))
    (hCartier : ∀ u > 0, CartierCompatibility p φ x t η₀ u g (root u))
    (f : Mixed σ E) (hf : tracedRes p (mixedEval φ x t f * η₀) = 1) :
    ∃ i, pin B (radius L (∑ j, (g j).totalDegree)) (testFunctional p φ x t η₀) i ≠ 0 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨u, hu, hbox⟩ := exists_large_extraction hp L g (mixedToLaurent f) (chartSupported_embed f)
  let f' := extract (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) (root u)
    (mixedToLaurent f * equationProduct (p ^ u) g)
  apply exists_nonzero_pin B _ _ f' (hbox (root u))
  rw [testFunctional_apply, show evaluate φ x t f' * η₀ = cartier p u (mixedEval φ x t f * η₀)
    from hCartier u hu f, tracedRes_cartier, hf]
  exact one_ne_zero

end ResiduePins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueCartierIteration
section
/-!
# Iteration of the branch change-of-coordinates formula

Lemma 10.2 can be verified first for the characteristic power. At each successive
iteration, the pullout identity on the ambient chart adds the missing equation
powers. This gives exactly the exponent `p^u − 1` in every equation of the chart.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open ResidueBox
open scoped LaurentSeries BigOperators

variable {σ ι E K : Type*} [Field E] [Field K]

/-- Two successive extractions on a branch have the product Frobenius power. -/
theorem branchCartier_comp (p u v : ℕ) [ExpChar K p] [PerfectRing K p] (D : LaurentSeries K) :
    cartier p u (cartier p v D) = cartier p (u + v) D := by
  ext i
  simp only [cartier_coeff, iterateFrobeniusEquiv_symm_add_apply]
  congr 3
  simp only [pow_add, Nat.cast_mul]
  ring

/-- At the zeroth Frobenius iterate the Laurent polynomial coefficient operator is the identity. -/
theorem ambientCartier_iter_zero (p : ℕ) [ExpChar E p] [PerfectRing E p] (f : Laurent σ E) :
    ambientCartier p 0 f = f := by
  ext e
  rw [ambientCartier_coeff]
  apply (iterateFrobeniusEquiv E p 0).injective
  rw [RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_def, pow_zero, pow_one]
  congr 1
  funext i
  simp [sourceIndex]

/-- At the zeroth Frobenius iterate the Laurent series coefficient operator is the identity. -/
theorem branchCartier_iter_zero (p : ℕ) [ExpChar K p] [PerfectRing K p] (D : LaurentSeries K) :
    cartier p 0 D = D := by
  ext i
  rw [cartier_coeff]
  apply (iterateFrobeniusEquiv K p 0).injective
  rw [RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_def, pow_zero, pow_one]
  simp

private theorem equationProduct_eq_pow [Fintype ι] (q : ℕ)
    (g : ι → MvPolynomial (Option σ) E) :
    equationProduct q g = (toLaurent (∏ i, g i)) ^ (q - 1) := by
  rw [equationProduct, Finset.prod_pow, map_pow]

/-- The two weights before two ambient extractions give precisely the equation product
for their combined exponent. -/
theorem ambientCartier_equations_comp [Fintype ι] (p u v : ℕ)
    [ExpChar E p] [PerfectRing E p] (g : ι → MvPolynomial (Option σ) E) (f : Laurent σ E) :
    ambientCartier p u (ambientCartier p v (f * equationProduct (p ^ v) g) *
      equationProduct (p ^ u) g) =
    ambientCartier p (u + v) (f * equationProduct (p ^ (u + v)) g) := by
  simp only [equationProduct_eq_pow]
  let G := toLaurent (∏ i, g i)
  let a := p ^ u - 1
  let b := p ^ v - 1
  change ambientCartier p u (ambientCartier p v (f * G^b) * G^a) =
    ambientCartier p (u + v) (f * G ^ (p ^ (u + v) - 1))
  have hexp : a * p ^ v + b = p ^ (u + v) - 1 := by
    have hu := expChar_pow_pos E p u
    have hv := expChar_pow_pos E p v
    have ha : a + 1 = p ^ u := Nat.sub_add_cancel hu
    have hb : b + 1 = p ^ v := Nat.sub_add_cancel hv
    rw [pow_add, ← ha, add_mul, one_mul]
    omega
  rw [mul_comm _ (G ^ a), ← ambientCartier_pow_mul, ambientCartier_comp, ← pow_mul, ← hexp,
    pow_add]
  ring_nf

/-- The characteristic-power case of (10.2) implies all positive iterates, for the same
branch differential, chart equations and coefficient embedding. -/
theorem branch_formula_iterate [Fintype σ] [Fintype ι] (p : ℕ)
    [ExpChar E p] [PerfectRing E p] [ExpChar K p] [PerfectRing K p]
    (g : ι → MvPolynomial (Option σ) E) (φ : E →+* LaurentSeries K)
    (x : σ → LaurentSeries K) (t : (LaurentSeries K)ˣ) (η₀ : LaurentSeries K)
    (step : ∀ f : Mixed σ E, ∃ z : Mixed σ E,
      mixedToLaurent z =
        ambientCartier p 1 (mixedToLaurent f * equationProduct (p ^ 1) g) ∧
      cartier p 1 (mixedEval φ x t f * η₀) = mixedEval φ x t z * η₀)
    (u : ℕ) (f : Mixed σ E) : ∃ z : Mixed σ E,
      mixedToLaurent z = ambientCartier p u (mixedToLaurent f * equationProduct (p ^ u) g) ∧
      cartier p u (mixedEval φ x t f * η₀) = mixedEval φ x t z * η₀ := by
  induction u with
  | zero => exact ⟨f, by simp [equationProduct_eq_pow, ambientCartier_iter_zero],
      by rw [branchCartier_iter_zero]⟩
  | succ u ih =>
    obtain ⟨z, hpoly, hbranch⟩ := ih
    obtain ⟨w, hpol', hbranch'⟩ := step z
    refine ⟨w, ?_, ?_⟩
    · rw [hpol', hpoly, ambientCartier_equations_comp, Nat.add_comm 1 u]
    · rw [Nat.add_comm u 1, ← branchCartier_comp, hbranch, hbranch']

/-- The iterated formula supplies the change-of-coordinates input to the actual matrix pins. -/
theorem pin_compatibility_iterate [Fintype σ] [Fintype ι] (p : ℕ) [Fact p.Prime]
    [CharP E p] [PerfectRing E p] [CharP K p] [PerfectRing K p]
    (g : ι → MvPolynomial (Option σ) E) (φ : E →+* LaurentSeries K)
    (x : σ → LaurentSeries K) (t : (LaurentSeries K)ˣ) (η₀ : LaurentSeries K)
    (step : ∀ f : Mixed σ E, ∃ z : Mixed σ E,
      mixedToLaurent z =
        ambientCartier p 1 (mixedToLaurent f * equationProduct (p ^ 1) g) ∧
      cartier p 1 (mixedEval φ x t f * η₀) = mixedEval φ x t z * η₀)
    (u : ℕ) : ResiduePins.CartierCompatibility p φ x t η₀ u g
      (iterateFrobeniusEquiv E p u).symm.toRingHom := by
  intro f
  obtain ⟨z, hpoly, hbranch⟩ := branch_formula_iterate p g φ x t η₀ step u f
  change ResiduePins.evaluate φ x t (ambientCartier p u
    (mixedToLaurent f * equationProduct (p ^ u) g)) * η₀ = _
  rw [← hpoly, ResiduePins.evaluate_embed, hbranch]

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueCoefficientField
section
/-! # The coefficient field of a completed branch

Section 10.1 works in equal positive characteristic with a finite residue
field. The inverse Frobenius lifts in the residue field define compatible
lifts through every power of the maximal ideal. Their limit is a ring
section of reduction, which lifts precisely the roots of `T ^ |κ| - T`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

variable {R : Type*} [CommRing R] (I : Ideal R) (p : ℕ) [Fact p.Prime]
  [CharP R p] [CharP (R ⧸ I) p] [IsAdicComplete I R]

noncomputable def perfectionReduction : Perfection R p ≃+* Perfection (R ⧸ I) p :=
  RingEquiv.ofBijective (Perfection.map p (Ideal.Quotient.mk I))
    (Perfection.quotientMulEquiv p I).bijective

/-- Coherent Frobenius lifts in the complete ring give the coefficient-field section. -/
noncomputable def coefficientSection [PerfectRing (R ⧸ I) p] : (R ⧸ I) →+* R :=
  (Perfection.coeff R p 0).comp <| (perfectionReduction I p).symm.toRingHom.comp
    (Perfection.lift p _ _ (RingHom.id (R ⧸ I)))

/-- Reduction of a coefficient representative returns the prescribed residue. -/
theorem reduction_coefficientSection [PerfectRing (R ⧸ I) p] (a : R ⧸ I) :
    Ideal.Quotient.mk I (coefficientSection I p a) = a := by
  let x := Perfection.lift p (R ⧸ I) (R ⧸ I) (RingHom.id _) a
  exact congrArg (Perfection.coeff (R ⧸ I) p 0) ((perfectionReduction I p).apply_symm_apply x)

/-- In the finite residue field case these representatives are roots of the
same polynomial `T ^ |κ| - T` upstairs. -/
theorem coefficientSection_pow_card [I.IsMaximal] [Fintype (R ⧸ I)] (a : R ⧸ I) :
    coefficientSection I p a ^ Fintype.card (R ⧸ I) = coefficientSection I p a := by
  let := Ideal.Quotient.field I
  rw [← map_pow]
  exact congrArg (coefficientSection I p) (FiniteField.pow_card a)

end Residue

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0018
section


-- SOURCE OAI.Computability.BorderVNP.CrossingSelectorProfile
section
/-!
# Histogram wiring for a sum of network tensors

For a fixed histogram, each term has its own bank of copies. Within that
bank both ends of each cable use the increasing order of occurrences.
A binary selector specifies the word once and is copied on every spoke
from the origin. This section verifies the contraction of this wiring
in Definition 3.1 and Lemma 3.3 of the border-circuit manuscript.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A j : ℕ} {P : Type*}

/-- Copies assigned to the selected term. -/
def positions (w : Fin j → Fin A) (a : Fin A) : Finset (Fin j) :=
  Finset.univ.filter fun i => w i = a

/-- Multiplicity of each term in the selector word. -/
def histogram (w : Fin j → Fin A) (a : Fin A) : ℕ := (positions w a).card

/-- The external slots for term `a`, indexed in increasing occurrence order.
All internal ports of this term use the same ordinal indices. -/
def slots (w : Fin j → Fin A) (a : Fin A) {p : Fin A → ℕ} (h : histogram w = p) :
    Fin (p a) ≃o positions w a :=
  (positions w a).orderIsoOfFin (congrFun h a)

/-- The total width of any family of term cables is an integral linear
function of the specified histogram. -/
theorem cableWidth (w : Fin j → Fin A) {p : Fin A → ℕ} (h : histogram w = p)
    (width : Fin A → ℕ) :
    ∑ i, width (w i) = ∑ a, p a * width a := by
  subst p
  simpa [histogram, positions, nsmul_eq_mul] using
    (Finset.sum_fiberwise' Finset.univ w width).symm

/-- A fixed-width selector code using ordinary binary digits. -/
def encode (a : Fin A) : Fin (Nat.clog 2 A) → Fin 2 :=
  finFunctionFinEquiv.symm (a.castLE (Nat.le_pow_clog (by decide : 1 < 2) A))

/-- Reject a word if any block decodes to an unused term number. -/
def decode (s : Fin j → Fin (Nat.clog 2 A) → Fin 2) : Option (Fin j → Fin A) :=
  if h : ∀ i, (finFunctionFinEquiv (s i)).val < A then
    some (fun i => ⟨_, h i⟩)
  else none

/-- Each word has a unique valid fixed-width bit encoding. -/
theorem decode_eq_some_iff (s : Fin j → Fin (Nat.clog 2 A) → Fin 2) (w : Fin j → Fin A) :
    decode s = some w ↔ s = fun i => encode (w i) := by
  constructor
  · intro hs
    unfold decode at hs
    split at hs
    next h =>
      have heq := Option.some.inj hs
      funext i
      apply finFunctionFinEquiv.injective
      apply Fin.ext
      simpa [encode] using congrArg Fin.val (congrFun heq i)
    next => contradiction
  · rintro rfl
    simp [decode, encode]

/-- Broadcast the same valid bit word from the origin to every terminal. -/
def broadcast (w : Fin j → Fin A) : P → Fin j → Fin (Nat.clog 2 A) → Fin 2 :=
  fun _ i => encode (w i)

/-- The origin checks equality of the selector spokes and decodes one of them. -/
def readSpokes [Fintype P] (first : P) (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
    Option (Fin j → Fin A) :=
  if ∀ u, s u = s first then decode (s first) else none

/-- The origin accepts precisely one assignment of selector bits per word. -/
theorem readSpokes_eq_some_iff [Fintype P] (first : P)
    (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) (w : Fin j → Fin A) :
    readSpokes first s = some w ↔ s = broadcast w := by
  constructor
  · intro h
    unfold readSpokes at h
    split at h
    next hs => exact funext fun u => (hs u).trans ((decode_eq_some_iff _ _).mp h)
    next => contradiction
  · rintro rfl
    rw [readSpokes, ite_eq_left (show ∀ u, broadcast w u = broadcast w first from fun _ => rfl)]
    exact (decode_eq_some_iff _ _).mpr rfl

open scoped Classical in
/-- Contraction over all binary spokes sums each word once, even when
some field-valued local weights cancel. Unused codes contribute zero. -/
theorem sum_readSpokes [Fintype P] {R : Type*} [AddCommMonoid R] (first : P)
    (weight : (Fin j → Fin A) → R) :
    (∑ s, (readSpokes first s).elim 0 weight) = ∑ w, weight w := by
  classical
  have heq (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
      (readSpokes first s).elim 0 weight =
        ∑ w : Fin j → Fin A, if s = broadcast w then weight w else 0 := by
    cases h : readSpokes first s with
    | none =>
      have hn (w : Fin j → Fin A) : s ≠ broadcast w := fun hs =>
        (by simpa [h] using (readSpokes_eq_some_iff first s w).2 hs)
      simp [hn]
    | some w =>
      have htest (u : Fin j → Fin A) : s = broadcast u ↔ w = u := by
        rw [← readSpokes_eq_some_iff first, h, Option.some.injEq]
      simp [htest]
  simp_rw [heq]
  rw [Finset.sum_comm]
  simp

variable {X R : Type*} [CommSemiring R]

/-- With a fixed histogram each bank contracts its own internal assignments
using the external slots selected by the ordered occurrences. -/
def bankContraction {I : Fin A → Type*} [∀ a, Fintype (I a)] (p : Fin A → ℕ)
    (x : Fin j → X) (table : ∀ a, X → I a → R) (w : Fin j → Fin A) : R :=
  if h : histogram w = p then
    ∑ z : ∀ a, Fin (p a) → I a, ∏ a, ∏ i, table a (x (slots w a h i)) (z a i)
  else 0

/-- The contraction equals the ordinary product of the `j` selected
network tensors on their original external slots. -/
theorem bankContraction_eq {I : Fin A → Type*} [∀ a, Fintype (I a)] (p : Fin A → ℕ)
    (x : Fin j → X) (table : ∀ a, X → I a → R) (w : Fin j → Fin A) :
    bankContraction p x table w =
      if histogram w = p then ∏ i, ∑ z, table (w i) (x i) z else 0 := by
  classical
  unfold bankContraction
  split
  next h =>
    rw [← Fintype.prod_sum (fun (a : Fin A) (z : Fin (p a) → I a) =>
      ∏ i, table a (x (slots w a h i)) (z i))]
    calc
      _ = ∏ a, ∏ i, ∑ z, table a (x (slots w a h i)) z := by
        apply Finset.prod_congr rfl
        intro a _
        exact (Fintype.prod_sum _).symm
      _ = ∏ a, ∏ i ∈ (positions w a), ∑ z, table (w i) (x i) z := by
        apply Finset.prod_congr rfl
        intro a _
        rw [← Finset.prod_coe_sort (positions w a) (fun i => ∑ z, table (w i) (x i) z)]
        apply Fintype.prod_equiv (slots w a h).toEquiv
        intro i
        have hw : w (slots w a h i) = a := (Finset.mem_filter.mp (slots w a h i).property).2
        exact congrArg (fun b => ∑ z, table b (x (slots w a h i)) z) hw.symm
      _ = _ := Finset.prod_fiberwise Finset.univ w _
  next => rfl

open scoped Classical in
/-- The histogram network, including all binary selector spokes and the
ordinal banks of internal assignments, realizes the profile tensor of
Definition 3.1 with no multiplicity factors. -/
theorem profileContraction [Fintype P] {I : Fin A → Type*} [∀ a, Fintype (I a)]
    (first : P) (p : Fin A → ℕ) (x : Fin j → X) (table : ∀ a, X → I a → R) :
    (∑ s, (readSpokes first s).elim 0 (bankContraction p x table)) =
      ∑ w : Fin j → Fin A with histogram w = p, ∏ i, ∑ z, table (w i) (x i) z := by
  rw [sum_readSpokes]
  simp_rw [bankContraction_eq]
  rw [Finset.sum_filter]

end Crossing.Profile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingSelector
section
/-!
# Selector costs for the shortening from a border identity

In Lemma 3.3 the same fixed-width selector is sent from the center to each
of the `2 * D` terminals. A polynomial number of basis tensors, followed by
expansion of each tensor into at most `L ^ t` words, contributes only a
vanishing overhead per copy beyond the cost `2 * D * log₂ L`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter
open scoped Topology

/-- The stars-and-bars bound for degree-`t` basis terms is polynomial in `t`
for fixed positive coordinate dimension. -/
theorem basisCount_le_polynomial (t v : ℕ) (hv : 0 < v) :
    (t + v - 1).choose (v - 1) ≤ (t + 1) ^ v := by
  calc
    _ ≤ (t + v - 1 + 1 - (v - 1)) ^ (v - 1) := Nat.choose_le_sub_pow _ _
    _ = (t + 1) ^ (v - 1) := by congr 1; omega
    _ ≤ (t + 1) ^ v := Nat.pow_le_pow_right (by omega) (by omega)

/-- The equivalent degree-first count supplied by the span of tensor powers. -/
theorem powersCount_le_polynomial (v t : ℕ) (hv : 0 < v) :
    (v + t - 1).choose t ≤ (t + 1) ^ v := by
  rw [← Nat.choose_symm (show t ≤ v + t - 1 by omega),
    show v + t - 1 - t = v - 1 by omega, Nat.add_comm v t]
  exact basisCount_le_polynomial t v hv

/-- Number of selector bits for the expanded words, including the final
rounding to an integral cable width. -/
theorem selectorWidth_le (t v L : ℕ) (hL : 0 < L) :
    (Nat.clog 2 ((t + 1) ^ v * L ^ t) : ℝ) ≤
      v * Real.logb 2 (t + 1) + t * Real.logb 2 L + 1 := by
  let A := (t + 1) ^ v * L ^ t
  have hA : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (by dsimp [A]; positivity)
  have hceil := (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : 1 < (2 : ℝ))
    (show 1 ≤ (A : ℝ) by exact_mod_cast hA))).le
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.natCeil_logb_natCast] at hceil
  simpa [A, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.logb_mul
    (by positivity : (((t : ℝ) + 1) ^ v) ≠ 0) (by positivity : ((L : ℝ) ^ t) ≠ 0),
    Real.logb_pow] using hceil

/-- Per-copy logarithmic and rounding overhead tends to zero even with a
selector running separately to every terminal. -/
theorem selectorOverhead_tendsto (D v : ℕ) :
    Tendsto (fun t : ℕ => (2 * D * (v * Real.logb 2 ((t : ℝ) + 1) + 1)) / t)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun t : ℕ => Real.logb 2 t / t) atTop (𝓝 0) :=
    Real.isLittleO_logb_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun t : ℕ => (t : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hshift := (Real.tendsto_logb_nat_add_one_sub_logb (b := 2)).mul hinv
  have hshifted : Tendsto (fun t : ℕ => Real.logb 2 ((t : ℝ) + 1) / t) atTop (𝓝 0) := by
    convert hshift.add hlog using 1
    · ext t
      ring
    · norm_num
  convert ((hshifted.const_mul (v : ℝ)).add hinv).const_mul (2 * (D : ℝ)) using 1
  · ext t
    ring
  · simp

/-- Inequality (3.1) pays for the data cables and all selector cables at
every sufficiently large tensor power, for any number of terms up to the
polynomial-times-exponential expansion bound. -/
theorem eventually_selector_strict_saving (D m L v : ℕ) (w : ℝ) (hL : 0 < L)
    (hsave : w + 2 * D * Real.logb 2 L < 2 * D * m) :
    ∀ᶠ t : ℕ in atTop, ∀ A ≤ (t + 1) ^ v * L ^ t,
      (t : ℝ) * w + 2 * D * (Nat.clog 2 A : ℝ) < t * (2 * D * m) := by
  have hgap : 0 < 2 * (D : ℝ) * m - (w + 2 * D * Real.logb 2 L) := sub_pos.mpr hsave
  filter_upwards [(selectorOverhead_tendsto D v).eventually_lt_const hgap,
    eventually_gt_atTop (0 : ℕ)] with t hbudget ht
  intro A hA
  have hwidth : (Nat.clog 2 A : ℝ) ≤
      v * Real.logb 2 (t + 1) + t * Real.logb 2 L + 1 := by
    apply le_trans _ (selectorWidth_le t v L hL)
    exact_mod_cast Nat.clog_mono_right 2 hA
  have hdata := mul_le_mul_of_nonneg_left hwidth (by positivity : 0 ≤ 2 * (D : ℝ))
  have hbudget' := (div_lt_iff₀ (Nat.cast_pos.mpr ht : 0 < (t : ℝ))).mp hbudget
  linarith only [hdata, hbudget']

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingGeometry
section
/-!
# Displacing a junction on one side of a crossing

Section 4.4 moves a junction in the direction of the sum of its signed, orthogonal
terminals. The unchanged wires have unit length. Each bridge leaving the moved
junction, including the cut rank, now has length equal to the displacement.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open scoped RealInnerProductSpace

variable {s D : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Picking either antipode on each of a set of distinct coordinate axes gives orthonormal terminals. -/
theorem orthonormal_signed_terminals (axis : Fin s ↪ Fin D) (negative : Fin s → Bool) :
    Orthonormal ℝ fun i ↦ if negative i then -EuclideanSpace.single (axis i) (1 : ℝ)
      else EuclideanSpace.single (axis i) (1 : ℝ) := by
  have hbase : Orthonormal ℝ (fun i : Fin D ↦ EuclideanSpace.single i (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single
  apply (hbase.comp axis axis.injective).orthonormal_of_forall_eq_or_eq_neg
  intro i
  cases negative i <;> simp

/-- Unit direction from the origin toward the selected terminals. -/
noncomputable def junctionDirection (u : Fin s → E) : E :=
  (Real.sqrt s)⁻¹ • ∑ i, u i

private theorem terminal_inner_sum (u : Fin s → E) (hu : Orthonormal ℝ u) (i : Fin s) :
    ⟪u i, ∑ j, u j⟫ = 1 := by
  simpa only [one_smul] using hu.inner_right_fintype (fun _ ↦ (1 : ℝ)) i

/-- Each selected terminal has the same projection onto the displacement direction. -/
theorem terminal_inner_junctionDirection (u : Fin s → E) (hu : Orthonormal ℝ u) (i : Fin s) :
    ⟪u i, junctionDirection u⟫ = (Real.sqrt s)⁻¹ := by
  rw [junctionDirection, real_inner_smul_right, terminal_inner_sum u hu, mul_one]

/-- The orthonormality of the chosen terminals normalizes their sum by the square root of their count. -/
theorem norm_junctionDirection (u : Fin s → E) (hu : Orthonormal ℝ u) (hs : 0 < s) :
    ‖junctionDirection u‖ = 1 := by
  have hsq : ‖∑ i, u i‖ ^ 2 = (s : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp [terminal_inner_sum u hu]
  have hnorm : ‖∑ i, u i‖ = Real.sqrt s :=
    (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (hsq.trans (Real.sq_sqrt (Nat.cast_nonneg s)).symm)
  have hroot : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by exact_mod_cast hs)
  rw [junctionDirection, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hroot), hnorm,
    inv_mul_cancel₀ hroot.ne']

/-- Squared length of the wire from a terminal to the displaced junction. -/
theorem terminal_dist_displaced_sq (u : Fin s → E) (hu : Orthonormal ℝ u) (t : ℝ) (i : Fin s) :
    dist (u i) (t • junctionDirection u) ^ 2 = 1 - 2 * t / Real.sqrt s + t ^ 2 := by
  have hs : 0 < s := Fin.pos i
  rw [dist_eq_norm, norm_sub_sq_real, hu.1, real_inner_smul_right, terminal_inner_junctionDirection u hu,
    norm_smul, norm_junctionDirection u hu hs, mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- Total wire length after the selected junction moves. The first term counts the unchanged
terminal wires. The last term counts the moved bridges and the single rank index. -/
noncomputable def displacedCost (D : ℕ) (u : Fin s → E) (m b rankWidth t : ℝ) : ℝ :=
  ((2 * (D : ℝ) - s) * m) + m * ∑ i, dist (u i) (t • junctionDirection u) +
    (m * b + rankWidth) * dist (t • junctionDirection u) 0

/-- With the favorable choice of side from (4.4), moving its junction by
`0.04 / √D` saves at least `0.002 m` even after the rounded rank width is charged. -/
theorem displacedCost_le (u : Fin s → E) (hu : Orthonormal ℝ u) (hs : 0 < s)
    (hsD : s ≤ D) {m b rankWidth : ℝ} (hm : 0 ≤ m)
    (hgap : Real.sqrt D / 10 ≤ Real.sqrt s - b)
    (hrank : rankWidth ≤ 3 / 100 * m * Real.sqrt D) :
    displacedCost D u m b rankWidth (1 / (25 * Real.sqrt D)) ≤ 2 * D * m - m / 500 := by
  let t : ℝ := 1 / (25 * Real.sqrt D)
  have hD : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hs.trans_le hsD)
  have hS : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by exact_mod_cast hs)
  have ht : 0 < t := by dsimp [t]; positivity
  have hunit : t * Real.sqrt D = 1 / 25 := by dsimp [t]; field_simp
  have hsqrt : (s : ℝ) / Real.sqrt s = Real.sqrt s :=
    (div_eq_iff hS.ne').mpr (by rw [← sq, Real.sq_sqrt (Nat.cast_nonneg s)])
  have hsq : t ^ 2 * (D : ℝ) = (1 / 25 : ℝ) ^ 2 := by
    rw [← Real.sq_sqrt (Nat.cast_nonneg D), ← mul_pow, hunit]
  have hlen (i : Fin s) : dist (u i) (t • junctionDirection u) ≤
      1 - t / Real.sqrt s + t ^ 2 / 2 := by
    have he := terminal_dist_displaced_sq u hu t i
    rw [mul_div_assoc] at he
    nlinarith only [he, sq_nonneg (dist (u i) (t • junctionDirection u) - 1)]
  have htotal : ∑ i, dist (u i) (t • junctionDirection u) ≤
      (s : ℝ) * (1 - t / Real.sqrt s + t ^ 2 / 2) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using Finset.sum_le_sum (fun (i : Fin s) (_ : i ∈ Finset.univ) ↦ hlen i)
  have hquad : t ^ 2 * (s : ℝ) ≤ (1 / 25 : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hsD) (sq_nonneg t)).trans_eq hsq
  have hcost : (m * b + rankWidth) * t ≤ m * (Real.sqrt s - 7 / 100 * Real.sqrt D) * t := by
    apply mul_le_mul_of_nonneg_right _ ht.le
    nlinarith only [hrank, mul_le_mul_of_nonneg_left hgap hm]
  have hmain : (s : ℝ) * (t / Real.sqrt s) = t * Real.sqrt s := by
    calc
      _ = t * ((s : ℝ) / Real.sqrt s) := by ring
      _ = _ := by rw [hsqrt]
  rw [displacedCost, show 1 / (25 * Real.sqrt D) = t from rfl, dist_zero_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht, norm_junctionDirection u hu hs, mul_one]
  nlinarith only [mul_le_mul_of_nonneg_left htotal hm, hcost,
    mul_le_mul_of_nonneg_left hquad hm, congrArg (m * ·) hmain, congrArg (m * ·) hunit]

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingBudget
section
/-!
# Balanced cuts and the selector cost

In Section 4.4 the first crossing tensor has (D) terminal indices and (p)
bridge indices. A balanced cut splits these into two groups. Once (D ≥ 441),
the bound (p ≤ 1.05 √D) ensures that one group can pay for its bridge wires
after the junction moves. The final estimate also pays for broadcasting the
choice of a summand to all (2D) terminals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

private theorem bridge_le_twentieth {D p : ℕ} (hD : 441 ≤ D)
    (hp : (p : ℝ) ≤ 21 / 20 * Real.sqrt D) : (p : ℝ) ≤ D / 20 := by
  have h : 21 ≤ Real.sqrt D := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hD)
  nlinarith only [hp, mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (D : ℝ)),
    Real.mul_self_sqrt (Nat.cast_nonneg D)]

/-- Both groups in a balanced cut contain between thirty and seventy percent of the terminals. -/
theorem balanced_terminal_range {D p s b : ℕ} (hD : 441 ≤ D)
    (hp : (p : ℝ) ≤ 21 / 20 * Real.sqrt D) (hb : b ≤ p)
    (hlo : D + p ≤ 3 * (s + b)) (hhi : 3 * (s + b) ≤ 2 * (D + p)) :
    3 / 10 * (D : ℝ) ≤ s ∧ (s : ℝ) ≤ 7 / 10 * D := by
  have hlo' : (D : ℝ) + p ≤ 3 * (s + (b : ℝ)) := by exact_mod_cast hlo
  have hhi' : 3 * ((s : ℝ) + b) ≤ 2 * ((D : ℝ) + p) := by exact_mod_cast hhi
  have hb' : (b : ℝ) ≤ p := by exact_mod_cast hb
  have h := bridge_le_twentieth hD hp
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) b]

private theorem balanced_sqrt_sum {D s r : ℝ} (hD : 0 < D) (h : s + r = D)
    (hs : 3 / 10 * D ≤ s) (hr : 3 / 10 * D ≤ r) :
    13 / 10 * Real.sqrt D < Real.sqrt s + Real.sqrt r := by
  have hs₀ : 0 ≤ s := by linarith
  have hr₀ : 0 ≤ r := by linarith
  have hprod : 2 / 5 * D ≤ Real.sqrt s * Real.sqrt r := by
    rw [← Real.sqrt_mul hs₀]
    apply Real.le_sqrt_of_sq_le
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hr),
      congrArg (D * ·) h, sq_nonneg D]
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  nlinarith only [hD, h, hprod, Real.sq_sqrt hD.le, Real.sq_sqrt hs₀, Real.sq_sqrt hr₀]

/-- Either a balanced group or its complement satisfies the displacement margin (4.4). -/
theorem balanced_cut_side {D p s b : ℕ} (hD : 441 ≤ D)
    (hp : (p : ℝ) ≤ 21 / 20 * Real.sqrt D) (hs : s ≤ D) (hb : b ≤ p)
    (hlo : D + p ≤ 3 * (s + b)) (hhi : 3 * (s + b) ≤ 2 * (D + p)) :
    1 / 10 * Real.sqrt D ≤ Real.sqrt s - b ∨
      1 / 10 * Real.sqrt D ≤ Real.sqrt (D - s : ℕ) - (p - b : ℕ) := by
  obtain ⟨hlo', hhi'⟩ := balanced_terminal_range hD hp hb hlo hhi
  rw [Nat.cast_sub hs, Nat.cast_sub hb]
  have hd : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have h := balanced_sqrt_sum hd (show (s : ℝ) + (D - s) = D by ring) hlo' (by linarith)
  by_cases hside : 1 / 10 * Real.sqrt D ≤ Real.sqrt s - b
  · exact Or.inl hside
  · right
    linarith [Real.sqrt_nonneg (D : ℝ)]

/-- Rounding the rank index in (4.3) to an integral bit width costs at most one bit. -/
theorem rankBits_le {R m D : ℕ} (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (R : ℝ) ≤ (2 : ℝ) ^ (1 / 50 * m * Real.sqrt D)) :
    (Nat.clog 2 R : ℝ) ≤ 3 / 100 * m * Real.sqrt D := by
  rcases R with _ | R
  · simp
    positivity
  have hpos : 0 < ((R + 1 : ℕ) : ℝ) := by positivity
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hrank
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  rw [← Real.natCeil_logb_natCast]
  have hr : 0 ≤ Real.logb 2 ((R + 1 : ℕ) : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le R))
  have hc := Nat.ceil_lt_add_one hr
  linarith

/-- The term word broadcast in (3.1) costs less than the displacement saves. The
bound on the number of terms counts both the crossing choices and the balanced cuts. -/
theorem strict_selector_budget {m D p L : ℕ} {c₀ w : ℝ} (hm : 0 < m) (hD : 441 ≤ D)
    (hp : (p : ℝ) ≤ 21 / 20 * Real.sqrt D)
    (hc : 6 * c₀ ^ 2 < 1 / 500) (hdir : (D : ℝ) ≤ c₀ * Real.sqrt m)
    (hL : L ≤ 2 ^ (D + (D + p))) (hLpos : 0 < L)
    (hw : w ≤ 2 * D * m - m / 500) :
    w + 2 * D * Real.logb 2 L < 2 * D * m := by
  have hpm : p ≤ D := by
    have h : (p : ℝ) ≤ D := by linarith [bridge_le_twentieth hD hp, Nat.cast_nonneg (α := ℝ) D]
    exact_mod_cast h
  have hpow : (L : ℝ) ≤ (2 : ℝ) ^ (3 * D) := by
    exact_mod_cast hL.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show D + (D + p) ≤ 3 * D by omega))
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (show (0 : ℝ) < L by exact_mod_cast hLpos) hpow
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  push_cast at hlog
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) D) hdir 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] at hsq
  have hbudget := mul_lt_mul_of_pos_right hc (show (0 : ℝ) < m by exact_mod_cast hm)
  nlinarith only [hw, hbudget, hsq, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) D)]

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingLayout
section
/-!
# A shortening layout for each balanced summand

The side containing the selected junction is a subset of the disjoint union of the
terminal and bridge indices. The wire length below counts both antipodes separately,
the crossing bridges incident to the moved junction, and the rank cable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

variable {D p : ℕ}

/-- Terminal on the first side of a crossing with the prescribed orientation. Its
partner on the opposite side is the negative vector. -/
noncomputable def crossingTerminal (negative : Fin D → Bool) (i : Fin D) :
    EuclideanSpace ℝ (Fin D) :=
  if negative i then -EuclideanSpace.single i 1 else EuclideanSpace.single i 1

private theorem norm_crossingTerminal (negative : Fin D → Bool) (i : Fin D) :
    ‖crossingTerminal negative i‖ = 1 := by
  exact (orthonormal_signed_terminals (Function.Embedding.refl (Fin D)) negative).1 i

/-- Wire cost for a junction displaced to `z`. All other junctions are at the origin. -/
noncomputable def layoutCost (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (z : EuclideanSpace ℝ (Fin D)) (m rankWidth : ℝ) : ℝ :=
  m * ((∑ i, dist (-crossingTerminal negative i) 0) +
    (∑ i ∈ I.toLeftᶜ, dist (crossingTerminal negative i) 0) +
    ∑ i ∈ I.toLeft, dist (crossingTerminal negative i) z) +
    m * (∑ _ ∈ I.toRight, dist z 0) + rankWidth * dist z 0

private theorem layout_favorable_side (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (hD : 0 < D) {m rankWidth : ℝ} (hm : 0 ≤ m)
    (hgap : 1/10 * Real.sqrt D ≤ Real.sqrt I.toLeft.card - I.toRight.card)
    (hrank : rankWidth ≤ 3/100 * m * Real.sqrt D) :
    ∃ z : EuclideanSpace ℝ (Fin D), ‖z‖ ≤ 1 ∧ layoutCost negative I z m rankWidth ≤ 2 * D * m - m/500 := by
  let e := I.toLeft.orderIsoOfFin rfl
  let axis := e.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  let u (i : Fin I.toLeft.card) := crossingTerminal negative (axis i)
  have hu : Orthonormal ℝ u := orthonormal_signed_terminals axis (negative ∘ axis)
  have hsD : I.toLeft.card ≤ D := by simpa using I.toLeft.card_le_univ
  have hs : 0 < I.toLeft.card := by
    by_contra! hn
    rw [show I.toLeft.card = 0 by omega, Nat.cast_zero, Real.sqrt_zero] at hgap
    have : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hD)
    linarith [Nat.cast_nonneg (α := ℝ) I.toRight.card]
  let t : ℝ := 1 / (25 * Real.sqrt D)
  let z := t • junctionDirection u
  refine ⟨z, ?_, ?_⟩
  · have hd : 1 ≤ Real.sqrt D := by
      exact (Real.sqrt_one ▸ Real.sqrt_le_sqrt (show (1 : ℝ) ≤ D by exact_mod_cast hD))
    rw [show z = t • junctionDirection u from rfl, norm_smul, norm_junctionDirection u hu hs,
      Real.norm_eq_abs, abs_of_nonneg (by dsimp [t]; positivity), mul_one]
    exact (div_le_one (by positivity : 0 < 25 * Real.sqrt D)).mpr (by linarith)
  have hsave := displacedCost_le u hu hs hsD (b := I.toRight.card) hm (show Real.sqrt D / 10 ≤ _ by linarith) hrank
  have hsum : ∑ i ∈ I.toLeft, dist (crossingTerminal negative i) z = ∑ i, dist (u i) z := by
    rw [← Finset.sum_coe_sort]
    exact (e.toEquiv.sum_comp fun i ↦ dist (crossingTerminal negative i) z).symm
  have hc : ((I.toLeftᶜ.card : ℕ) : ℝ) = (D : ℝ) - I.toLeft.card := by
    simp [Finset.card_compl, Nat.cast_sub hsD]
  calc
    _ = displacedCost D u m I.toRight.card rankWidth t := by
      unfold layoutCost displacedCost
      rw [hsum]
      simp only [dist_zero_right, norm_neg, norm_crossingTerminal, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hc]
      change _ = (2 * D - I.toLeft.card) * m + m * (∑ i, dist (u i) z) + _ * ‖z‖
      ring
    _ ≤ _ := hsave

/-- For every balanced group cut in a crossing summand, one of the two groups can be
moved so that the complete layout saves `m/500` in wire length. Its rank cable
uses the integer number of bits needed to encode `R` possible states. -/
theorem balanced_layout_saving (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    {m R : ℕ} (hD : 441 ≤ D) (hp : (p : ℝ) ≤ 21/20 * Real.sqrt D)
    (hlo : D + p ≤ 3 * I.card) (hhi : 3 * I.card ≤ 2 * (D + p))
    (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (R : ℝ) ≤ (2 : ℝ) ^ (1 / 50 * m * Real.sqrt D)) :
    ∃ S : Finset (Fin D ⊕ Fin p), (S = I ∨ S = Iᶜ) ∧
      ∃ z : EuclideanSpace ℝ (Fin D), ‖z‖ ≤ 1 ∧ layoutCost negative S z m (Nat.clog 2 R) ≤
        2 * D * m - m/500 := by
  have hs : I.toLeft.card ≤ D := by simpa using I.toLeft.card_le_univ
  have hb : I.toRight.card ≤ p := by simpa using I.toRight.card_le_univ
  have hnum := balanced_cut_side hD hp hs hb
    (I.card_toLeft_add_card_toRight ▸ hlo) (I.card_toLeft_add_card_toRight ▸ hhi)
  have hwidth := rankBits_le hlarge hrank
  rcases hnum with h | h
  · exact ⟨I, Or.inl rfl, layout_favorable_side negative I (by omega) (Nat.cast_nonneg m) h hwidth⟩
  · have hl : Iᶜ.toLeft = I.toLeftᶜ := by ext i; simp
    have hr : Iᶜ.toRight = I.toRightᶜ := by ext i; simp
    rw [← show Iᶜ.toLeft.card = D - I.toLeft.card by simp [hl, Finset.card_compl],
      ← show Iᶜ.toRight.card = p - I.toRight.card by simp [hr, Finset.card_compl]] at h
    exact ⟨Iᶜ, Or.inr rfl, layout_favorable_side negative Iᶜ (by omega) (Nat.cast_nonneg m) h hwidth⟩

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingNetwork
section
/-!
# Placed bit-cable networks with external ports

Each cable carries a word of a fixed integral width. Both endpoint tables
read the same word, and the contraction sums once over all cable words.
A vertex table can read only its incident cables and its own external ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open scoped BigOperators

/-- A finite network layout in a Euclidean unit ball. Each external port is a bit bundle. -/
structure Network (D : ℕ) (P : Type*) (bits : P → ℕ) where
  /-- Local tensor sites. -/
  Site : Type
  /-- Internal cables. -/
  Edge : Type
  finiteSite : Fintype Site
  finiteEdge : Fintype Edge
  /-- Initial endpoint of an internal cable. -/
  src : Edge → Site
  /-- Final endpoint of an internal cable. -/
  dst : Edge → Site
  /-- Integral width of each internal cable. -/
  width : Edge → ℕ
  /-- Site at which an external port is attached. -/
  attach : P → Site
  /-- Euclidean position of each site. -/
  position : Site → EuclideanSpace ℝ (Fin D)
  in_ball : ∀ v, ‖position v‖ ≤ 1

attribute [instance] Network.finiteSite Network.finiteEdge

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- The bit strings on all external ports. -/
abbrev Ports (bits : P → ℕ) := ∀ p, Fin (bits p) → Bool

/-- The internal indices of a contraction, shared by the two endpoints. -/
abbrev Network.Assignment (N : Network D P bits) := ∀ e : N.Edge, Fin (N.width e) → Bool

/-- Exactly the internal and external indices visible to each local tensor. -/
abbrev Network.Tables (N : Network D P bits) (K : Type*) :=
  ∀ v : N.Site,
    (∀ e : {e : N.Edge // N.src e = v ∨ N.dst e = v}, Fin (N.width e.val) → Bool) →
    (∀ p : {p : P // N.attach p = v}, Fin (bits p.val) → Bool) → K

/-- Restrict a whole assignment to the local table at a site. -/
def Network.read {K : Type*} (N : Network D P bits) (table : N.Tables K)
    (a : N.Assignment) (x : Ports bits) (v : N.Site) : K :=
  table v (fun e => a e.val) (fun p => x p.val)

/-- The tensor computed on the external ports by summing all internal words. -/
noncomputable def Network.value {K : Type*} [CommSemiring K] (N : Network D P bits)
    (table : N.Tables K) (x : Ports bits) : K := by
  classical
  exact ∑ a : N.Assignment, ∏ v : N.Site, N.read table a x v

/-- Total width-weighted Euclidean length of the internal cables. -/
noncomputable def Network.cost (N : Network D P bits) : ℝ :=
  ∑ e : N.Edge, (N.width e : ℝ) * dist (N.position (N.src e)) (N.position (N.dst e))

/-- Fixed placements of the external ports may coincide. -/
def Network.PlacedAt (N : Network D P bits) (place : P → EuclideanSpace ℝ (Fin D)) : Prop :=
  ∀ p, N.position (N.attach p) = place p

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingProfileNetwork
section
/-!
# The fixed profile network

A selector cable runs from the origin to every terminal. Each terminal
sends the selected external blocks to the banks on zero-length cables.
The remaining cables are copies of the term cables, scaled by the term's
histogram entry. Sites, edge endpoints and positions are independent of
the word length and histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A D j : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

/-- Split a concatenation of equally long bit strings into its consecutive blocks. -/
def blocks {b n : ℕ} : (Fin (n * b) → Bool) ≃ (Fin n → Fin b → Bool) where
  toFun x i q := x (finProdFinEquiv (i, q))
  invFun y k := y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv x := by funext k; exact congrArg x (finProdFinEquiv.apply_symm_apply k)
  right_inv y := by funext i q; simp

/-- Unpack a whole word of binary selectors into `j` fixed-width codes. -/
def spokeBlocks {b n : ℕ} : (Fin (n * b) → Bool) ≃ (Fin n → Fin b → Fin 2) where
  toFun x i q := finTwoEquiv.symm (blocks x i q)
  invFun y := blocks.symm (fun i q => finTwoEquiv (y i q))
  left_inv x := by simp
  right_inv y := by simp

/-- External input for the `i`-th copy. -/
def externalBlock (x : Ports (fun p => j * bits p)) (i : Fin j) : Ports bits :=
  fun u => blocks (x u) i

variable (N : Fin A → Network D P bits)
variable (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)

/-- Physical layout of the histogram network. Only cable widths and the
external bundle size depend on the number of copies and histogram. -/
def network (j : ℕ) (p : Fin A → ℕ) : Network D P (fun u => j * bits u) where
  Site := Unit ⊕ P ⊕ (Σ a, (N a).Site)
  Edge := P ⊕ ((Fin A × P) ⊕ (Σ a, (N a).Edge))
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src
    | .inl _ => .inl ()
    | .inr (.inl (_, u)) => .inr (.inl u)
    | .inr (.inr ⟨a, e⟩) => .inr (.inr ⟨a, (N a).src e⟩)
  dst
    | .inl u => .inr (.inl u)
    | .inr (.inl (a, u)) => .inr (.inr ⟨a, (N a).attach u⟩)
    | .inr (.inr ⟨a, e⟩) => .inr (.inr ⟨a, (N a).dst e⟩)
  width
    | .inl _ => j * Nat.clog 2 A
    | .inr (.inl (a, u)) => p a * bits u
    | .inr (.inr ⟨a, e⟩) => p a * (N a).width e
  attach u := .inr (.inl u)
  position
    | .inl () => 0
    | .inr (.inl u) => place u
    | .inr (.inr ⟨a, v⟩) => (N a).position v
  in_ball
    | .inl () => by simp
    | .inr (.inl u) => hball u
    | .inr (.inr ⟨a, v⟩) => (N a).in_ball v

/-- All external ports occupy their prescribed locations. -/
theorem network_placedAt (j : ℕ) (p : Fin A → ℕ) :
    (network N place hball j p).PlacedAt place := fun _ => rfl

/-- Exact cost of the physical profile network, including the selector
spokes. The feeder cables have zero length. -/
theorem network_cost (hp : ∀ a, (N a).PlacedAt place) (j : ℕ) (p : Fin A → ℕ) :
    (network N place hball j p).cost =
      (j * Nat.clog 2 A : ℝ) * (∑ u, ‖place u‖) + ∑ a, (p a : ℝ) * (N a).cost := by
  classical
  have hplace (a : Fin A) (u : P) : (N a).position ((N a).attach u) = place u := hp a u
  unfold Network.cost
  dsimp (config := { instances := true }) only [network]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type]
  dsimp only
  simp [hplace, Nat.cast_mul, ← Finset.mul_sum, mul_assoc]

/-- Cost bound using the paper's per-term cap and the unit-ball placement
of the terminals. -/
theorem network_cost_le (hp : ∀ a, (N a).PlacedAt place) (j : ℕ) (p : Fin A → ℕ)
    (htotal : ∑ a, p a = j) (c : ℝ) (hc : ∀ a, (N a).cost ≤ c) :
    (network N place hball j p).cost ≤ j * (c + Fintype.card P * Nat.clog 2 A) := by
  rw [network_cost N place hball hp]
  have hnorm : ∑ u, ‖place u‖ ≤ (Fintype.card P : ℝ) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun u _ => hball u)
  have hbank : ∑ a, (p a : ℝ) * (N a).cost ≤ (j : ℝ) * c := by
    calc
      _ ≤ ∑ a, (p a : ℝ) * c := by gcongr with a; exact hc a
      _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, htotal]
  have hsel := mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ (j : ℝ) * Nat.clog 2 A)
  linarith only [hsel, hbank]

/-- Classify every assignment of the layout into selector spokes, feeders
at the terminals, and copies of the original internal cable assignments. -/
def assignmentEquiv (j : ℕ) (p : Fin A → ℕ) :
    (network N place hball j p).Assignment ≃
      ((P → Fin j → Fin (Nat.clog 2 A) → Fin 2) ×
        (∀ a, Fin (p a) → Ports bits) × (∀ a, Fin (p a) → (N a).Assignment)) where
  toFun y := (fun u => spokeBlocks (y (.inl u)),
    (fun a i u => blocks (y (.inr (.inl (a, u)))) i,
     fun a i e => blocks (y (.inr (.inr ⟨a, e⟩))) i))
  invFun z
    | .inl u => spokeBlocks.symm (z.1 u)
    | .inr (.inl (a, u)) => blocks.symm (fun i => z.2.1 a i u)
    | .inr (.inr ⟨a, e⟩) => blocks.symm (fun i => z.2.2 a i e)
  left_inv y := by
    funext e
    rcases e with u | ⟨a, u⟩ | ⟨a, e⟩
    · exact spokeBlocks.symm_apply_apply _
    · exact blocks.symm_apply_apply _
    · exact blocks.symm_apply_apply _
  right_inv := by
    rintro ⟨s, f, z⟩
    simp

end Crossing.Profile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingParallel
section
/-!
# Parallel products of placed networks

The indexed disjoint union of networks contracts to their ordinary tensor
product on separate external ports. Its length is the sum of the lengths of
the constituents. Multiplication by a scalar changes only one local table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators
variable {D : ℕ} {P I : Type} [Fintype I] {bits : P → ℕ} {K : Type*} [CommSemiring K]

/-- Disjoint union of the sites, cables and external slots of the factors. -/
def parallel (N : I → Network D P bits) : Network D (I × P) (fun ip => bits ip.2) where
  Site := Σ i, (N i).Site
  Edge := Σ i, (N i).Edge
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := ⟨e.1, (N e.1).src e.2⟩
  dst e := ⟨e.1, (N e.1).dst e.2⟩
  width e := (N e.1).width e.2
  attach ip := ⟨ip.1, (N ip.1).attach ip.2⟩
  position v := (N v.1).position v.2
  in_ball v := (N v.1).in_ball v.2

/-- Each constituent reads its own tagged cables and ports in the union. -/
def parallelTables (N : I → Network D P bits) (T : ∀ i, (N i).Tables K) :
    (parallel N).Tables K := fun v a x =>
  T v.1 v.2 (fun e => a ⟨⟨v.1, e.val⟩, e.property.imp
    (congrArg (Sigma.mk v.1)) (congrArg (Sigma.mk v.1))⟩)
    (fun p => x ⟨(v.1, p.val), congrArg (Sigma.mk v.1) p.property⟩)

/-- Independent tensor contraction is multiplication on disjoint external slots. -/
theorem parallel_value (N : I → Network D P bits) (T : ∀ i, (N i).Tables K)
    (x : Ports (fun ip : I × P => bits ip.2)) :
    (parallel N).value (parallelTables N T) x = ∏ i, (N i).value (T i) (fun p => x (i,p)) := by
  classical
  let e : (parallel N).Assignment ≃ (∀ i, (N i).Assignment) := Equiv.piCurry fun i (b : (N i).Edge) => Fin ((N i).width b) → Bool
  unfold value
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv e
  intro a
  apply Fintype.prod_sigma

/-- Length is additive under independent parallel use of the cables. -/
theorem parallel_cost (N : I → Network D P bits) : (parallel N).cost = ∑ i, (N i).cost :=
  Fintype.sum_sigma _

/-- Parallel factors retain the locations of their external slots. -/
theorem parallel_placedAt (N : I → Network D P bits) {p : P → EuclideanSpace ℝ (Fin D)}
    (hp : ∀ i, (N i).PlacedAt p) : (parallel N).PlacedAt (fun ip => p ip.2) := fun ip =>
  hp ip.1 ip.2

/-- Put the scalar at one local site without changing any cable. -/
noncomputable def scaleTable (N : Network D P bits) (v : N.Site) (c : K) (T : N.Tables K) :
    N.Tables K := by
  classical
  exact fun u a x => (if u = v then c else 1) * T u a x

/-- Scaling a single local table multiplies the whole tensor by that scalar. -/
theorem value_scaleTable (N : Network D P bits) (v : N.Site) (c : K) (T : N.Tables K)
    (x : Ports bits) : N.value (N.scaleTable v c T) x = c * N.value T x := by
  classical
  simp only [value, read, scaleTable, Finset.prod_mul_distrib, Finset.mul_sum]
  simp

end Crossing.Network

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingRebundle
section
/-!
# Combining the external bit strings of a parallel network

At each terminal, a local table reads the combined external port and forwards each block to
its original site. Every feeder has length zero when the copies share the terminal placement.
The sum over its words introduces no multiplicity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators

variable {D t : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable (N : Network D (Fin t × P) (fun ip => bits ip.2))

/-- Add one terminal site per port and one internal feeder from it to each old port.
The reference copy supplies the terminal's position in the unit ball. -/
def rebundle (base : Fin t) : Network D P (fun p => t * bits p) where
  Site := N.Site ⊕ P
  Edge := N.Edge ⊕ (Fin t × P)
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim (Sum.inl ∘ N.src) (Sum.inr ∘ Prod.snd)
  dst := Sum.elim (Sum.inl ∘ N.dst) (Sum.inl ∘ N.attach)
  width := Sum.elim N.width (fun ip => bits ip.2)
  attach := Sum.inr
  position := Sum.elim N.position (fun p => N.position (N.attach (base, p)))
  in_ball := by rintro (v | p); exact N.in_ball v; exact N.in_ball (N.attach (base, p))

/-- The input to each of the old ports is its contiguous slice of the terminal word. -/
def portSlices (x : Ports (fun p => t * bits p)) : Ports (fun ip : Fin t × P => bits ip.2) :=
  fun ip k => x ip.2 (finProdFinEquiv (ip.1, k))

/-- The original sites read their old external input from their new feeders. Each new terminal
checks that all its feeder words agree with the respective slices of its external word. -/
noncomputable def rebundleTables {K : Type*} [Zero K] [One K] (base : Fin t)
    (table : N.Tables K) : (N.rebundle base).Tables K := by
  classical
  intro v
  cases v with
  | inl v =>
    exact fun e _ => table v
      (fun f => e ⟨Sum.inl f.val, f.property.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩)
      (fun p => e ⟨Sum.inr p.val, Or.inr (congrArg Sum.inl p.property)⟩)
  | inr p =>
    exact fun e x => if ∀ i : Fin t, e ⟨Sum.inr (i, p), Or.inl rfl⟩ =
        fun k => x ⟨p, rfl⟩ (finProdFinEquiv (i, k)) then 1 else 0

/-- The rebundled network is attached to the same terminals. -/
theorem rebundle_placedAt (base : Fin t) {place : P → EuclideanSpace ℝ (Fin D)}
    (hp : N.PlacedAt (fun ip => place ip.2)) : (N.rebundle base).PlacedAt place :=
  fun p => hp (base, p)

/-- Feeder cables have coincident endpoints and contribute zero total length. -/
theorem rebundle_cost (base : Fin t) {place : P → EuclideanSpace ℝ (Fin D)}
    (hp : N.PlacedAt (fun ip => place ip.2)) : (N.rebundle base).cost = N.cost := by
  classical
  rw [cost]
  change (∑ e : N.Edge ⊕ (Fin t × P), _) = N.cost
  rw [Fintype.sum_sum_type]
  have h (ip) : N.position (N.attach ip) = place ip.2 := hp ip
  simp [rebundle, h, cost]

private def assignmentEquiv (base : Fin t) :
    (N.rebundle base).Assignment ≃ N.Assignment × Ports (fun ip : Fin t × P => bits ip.2) :=
  Equiv.sumPiEquivProdPi (fun e => Fin ((N.rebundle base).width e) → Bool)

private theorem rebundle_product {K : Type*} [CommSemiring K] (base : Fin t) (table : N.Tables K)
    (x : Ports (fun p => t * bits p)) (a : N.Assignment) (z : Ports (fun ip : Fin t × P => bits ip.2)) :
    (∏ v, (N.rebundle base).read (N.rebundleTables base table)
      ((assignmentEquiv N base).symm (a, z)) x v) =
      if z = portSlices x then ∏ v, N.read table a z v else 0 := by
  classical
  change (∏ v : N.Site ⊕ P, _) = _
  erw [Fintype.prod_sum_type]
  have hin (v : N.Site) :
      (N.rebundle base).read (N.rebundleTables base table)
        ((N.assignmentEquiv base).symm (a, z)) x (.inl v) = N.read table a z v := rfl
  have hout (p : P) :
      (N.rebundle base).read (N.rebundleTables base table)
        ((N.assignmentEquiv base).symm (a, z)) x (.inr p) =
          if ∀ i : Fin t, z (i, p) = portSlices x (i, p) then (1 : K) else 0 := by
    unfold read rebundleTables
    dsimp only
    split <;> split <;> first | rfl | contradiction
  simp_rw [hin, hout]
  rw [Fintype.prod_boole]
  have h : (∀ p, ∀ i : Fin t, z (i, p) = portSlices x (i, p)) ↔ z = portSlices x :=
    ⟨fun hall => funext (fun ip => hall ip.2 ip.1), fun he _ _ => congrFun he _⟩
  by_cases he : z = portSlices x
  · simp [he]
  · simp [he, h.not.mpr he]

/-- Summing all feeder assignments forces the unique assignment of terminal slices,
so the contraction computes exactly the original tensor on those slices. -/
theorem rebundle_value {K : Type*} [CommSemiring K] (base : Fin t) (table : N.Tables K)
    (x : Ports (fun p => t * bits p)) :
    (N.rebundle base).value (N.rebundleTables base table) x = N.value table (portSlices x) := by
  classical
  unfold value
  rw [← (assignmentEquiv N base).symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [rebundle_product]
  simp

end Crossing.Network

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingJunctionSites
section
/-!
# Three-junction networks for the balanced crossing terms

There is one external site at each signed coordinate vector. The two factors
on the first side have separate junctions; the opposite side is a third
junction. The rank cable joins the first two and the padded state bridges
join their respective factors to the opposite side.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

variable {D p : ℕ}

/-- Physical position of an antipodal external port. The second coordinate records its sign. -/
noncomputable def antipodalPosition (port : Fin D × Bool) : EuclideanSpace ℝ (Fin D) :=
  if port.2 then -EuclideanSpace.single port.1 1 else EuclideanSpace.single port.1 1

private theorem norm_antipodalPosition (port : Fin D × Bool) : ‖antipodalPosition port‖ = 1 := by
  cases port with | mk i sign => cases sign <;> simp [antipodalPosition]

/-- The first cut factor is identified by `true`, its complement by `false`.
`moveLeft` selects which of the two is placed at `z`. The opposite junction is at the origin. -/
noncomputable def junctionNetwork (m R : ℕ) (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1) :
    Network D (Fin D × Bool) (fun _ ↦ m) where
  Site := (Fin D × Bool) ⊕ (Unit ⊕ Bool)
  Edge := (Fin D × Bool) ⊕ (Fin p ⊕ Unit)
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src
    | .inl port => .inl port
    | .inr (.inl _) => .inr (.inl ())
    | .inr (.inr ()) => .inr (.inr true)
  dst
    | .inl (i,sign) => if sign = negative i then .inr (.inr (decide (.inl i ∈ I))) else .inr (.inl ())
    | .inr (.inl j) => .inr (.inr (decide (.inr j ∈ I)))
    | .inr (.inr ()) => .inr (.inr false)
  width
    | .inl _ => m
    | .inr (.inl _) => m
    | .inr (.inr ()) => Nat.clog 2 R
  attach port := .inl port
  position
    | .inl port => antipodalPosition port
    | .inr (.inl ()) => 0
    | .inr (.inr side) => if side = moveLeft then z else 0
  in_ball site := by
    rcases site with port | ⟨⟨⟩ | side⟩
    · exact (norm_antipodalPosition port).le
    · simp
    · change ‖if side = moveLeft then z else 0‖ ≤ 1
      split <;> simp_all

/-- Each external port remains at its prescribed signed coordinate, independent of the split and move. -/
theorem junctionNetwork_placedAt (m R : ℕ) (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1) :
    (junctionNetwork m R negative I moveLeft z hz).PlacedAt antipodalPosition := fun _ ↦ rfl

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenNetworkSew
section
/-!
# Replacing subnetworks with arbitrary exterior factors

The cables between a subnetwork and its exterior become ordinary shared edges
when the two are sewn together. Every external index of the subnetwork is summed
once, even if several ports are attached at the same site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {I : Type} [Fintype I] {free : P → ℕ} {join : I → ℕ}

/-- Attach a network with ports `I` to the corresponding ports in an exterior
network. Every join gets its own shared cable, retaining both attachment sites. -/
def sew (O : Network D (P ⊕ I) (Sum.elim free join)) (G : Network D I join) :
    Network D P free where
  Site := O.Site ⊕ G.Site
  Edge := I ⊕ (O.Edge ⊕ G.Edge)
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim (fun i => .inl (O.attach (.inr i))) <|
    Sum.elim (fun e => .inl (O.src e)) (fun e => .inr (G.src e))
  dst := Sum.elim (fun i => .inr (G.attach i)) <|
    Sum.elim (fun e => .inl (O.dst e)) (fun e => .inr (G.dst e))
  width := Sum.elim join (Sum.elim O.width G.width)
  attach p := .inl (O.attach (.inl p))
  position := Sum.elim O.position G.position
  in_ball := by rintro (v | v); exact O.in_ball v; exact G.in_ball v

/-- Combine the free indices of the exterior with the common joined indices. -/
def joinedPorts (x : Ports free) (s : Ports join) : Ports (Sum.elim free join)
  | .inl p => x p
  | .inr i => s i

variable {R : Type*} [CommSemiring R]

/-- Transport each local table to the sewn network by reading a joined port
from the shared cable at the appropriate endpoint. -/
def sewTables (O : Network D (P ⊕ I) (Sum.elim free join)) (G : Network D I join)
    (outer : O.Tables R) (inner : G.Tables R) : (O.sew G).Tables R := by
  intro v a x
  cases v with
  | inl v =>
    apply outer v
    · intro e
      exact a ⟨.inr (.inl e.val), e.property.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩
    · rintro ⟨p | i, hp⟩
      · exact x ⟨p, congrArg Sum.inl hp⟩
      · exact a ⟨.inl i, Or.inl (congrArg Sum.inl hp)⟩
  | inr v =>
    apply inner v
    · intro e
      exact a ⟨.inr (.inr e.val), e.property.imp (congrArg Sum.inr) (congrArg Sum.inr)⟩
    · intro i
      exact a ⟨.inl i.val, Or.inr (congrArg Sum.inr i.property)⟩

private def assignSplit (O : Network D (P ⊕ I) (Sum.elim free join)) (G : Network D I join) :
    (O.sew G).Assignment ≃ Ports join × (O.Assignment × G.Assignment) :=
  (Equiv.sumPiEquivProdPi _).trans <| Equiv.prodCongr (Equiv.refl _) (Equiv.sumPiEquivProdPi _)

/-- The contraction of the actual glued network factors into the two
subcontractions conditional on a single assignment to all joined ports. -/
theorem value_sew (O : Network D (P ⊕ I) (Sum.elim free join)) (G : Network D I join)
    (outer : O.Tables R) (inner : G.Tables R) (x : Ports free) :
    (O.sew G).value (O.sewTables G outer inner) x =
      ∑ s : Ports join, O.value outer (joinedPorts x s) * G.value inner s := by
  classical
  let block := fun (z : Ports join × (O.Assignment × G.Assignment)) =>
    (∏ v, O.read outer z.2.1 (joinedPorts x z.1) v) * ∏ v, G.read inner z.2.2 z.1 v
  calc
    _ = ∑ z, block z := by
      apply Fintype.sum_equiv (assignSplit O G) _ _
      intro a
      change (∏ v : O.Site ⊕ G.Site, (O.sew G).read (O.sewTables G outer inner) a x v) = _
      refine (Fintype.prod_sum_type (fun v : O.Site ⊕ G.Site =>
        (O.sew G).read (O.sewTables G outer inner) a x v)).trans ?_
      congr 1
      · apply Finset.prod_congr rfl
        intro v _
        apply congrArg (outer v _)
        funext p
        rcases p with ⟨p | i, h⟩ <;> rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.sum_prod_type]
      simp only [block, Network.value, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]

/-- Substituting a finite sum of profile tensors under arbitrary external
connections is exact on every remaining free input. -/
theorem value_sew_sum {J : Type*} [Fintype J]
    (O : Network D (P ⊕ I) (Sum.elim free join)) (outer : O.Tables R)
    (G : Network D I join) (inner : G.Tables R)
    (profile : J → Network D I join) (table : ∀ j, (profile j).Tables R)
    (hid : ∀ s, G.value inner s = ∑ j, (profile j).value (table j) s)
    (x : Ports free) :
    (O.sew G).value (O.sewTables G outer inner) x =
      ∑ j, (O.sew (profile j)).value (O.sewTables (profile j) outer (table j)) x := by
  classical
  simp only [value_sew, hid, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Cable cost is additive under attachment, including the widths and
distances of the hooks at the matching ports. -/
theorem cost_sew (O : Network D (P ⊕ I) (Sum.elim free join)) (G : Network D I join) :
    (O.sew G).cost = (∑ i, (join i : ℝ) *
      dist (O.position (O.attach (.inr i))) (G.position (G.attach i))) + (O.cost + G.cost) := by
  unfold Network.cost
  change (∑ e : I ⊕ (O.Edge ⊕ G.Edge), _) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

end Crossing.Network

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSubdivision
section
/-!
# Subdividing ordinary wires and pinning padding in Proposition 7.2

Each hop of a chosen route has its own internal cable index. An equality table at each
intermediate position compares the words on the two adjacent hops. The new zero-padded
cables have unary zero pins at both endpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- Ordered interior positions on every chosen route, including routes with no interior site. -/
structure WireRoutes (N : Network D P bits) where
  /-- Number of inserted equality sites on each internal edge. -/
  interior : N.Edge → ℕ
  /-- Location of each equality site in the specified unit ball. -/
  place : (e : N.Edge) → Fin (interior e) → {z : EuclideanSpace ℝ (Fin D) // ‖z‖ ≤ 1}

variable (N : Network D P bits) (routes : WireRoutes N)

/-- Distinct hops of the same original wire have distinct shared indices. -/
def subdivide : Network D P bits where
  Site := N.Site ⊕ ((e : N.Edge) × Fin (routes.interior e))
  Edge := (e : N.Edge) × Fin (routes.interior e + 1)
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src j := Fin.cases (.inl (N.src j.1)) (fun i ↦ .inr ⟨j.1, i⟩) j.2
  dst j := Fin.lastCases (.inl (N.dst j.1)) (fun i ↦ .inr ⟨j.1, i⟩) j.2
  width j := N.width j.1
  attach p := .inl (N.attach p)
  position := Sum.elim N.position (fun j ↦ (routes.place j.1 j.2).val)
  in_ball := by rintro (v | j); exact N.in_ball v; exact (routes.place j.1 j.2).property

/-- Extend an ordinary wire assignment by copying its word to every hop. -/
def hopLift (a : N.Assignment) : (N.subdivide routes).Assignment := fun j ↦ a j.1

/-- The first hop recovers the original wire's word. -/
def firstHop (z : (N.subdivide routes).Assignment) : N.Assignment := fun e ↦ z ⟨e, 0⟩

/-- Adjacent hop words agree at every inserted equality site. -/
def HopsAgree (z : (N.subdivide routes).Assignment) : Prop :=
  ∀ j : (e : N.Edge) × Fin (routes.interior e), z ⟨j.1, j.2.castSucc⟩ = z ⟨j.1, j.2.succ⟩

/-- The local comparisons determine every hop from the first one. -/
theorem hopsAgree_iff (z : (N.subdivide routes).Assignment) :
    N.HopsAgree routes z ↔ z = N.hopLift routes (N.firstHop routes z) := by
  constructor
  · intro hz
    funext j
    rcases j with ⟨e, i⟩
    change z ⟨e, i⟩ = z ⟨e, 0⟩
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (hz ⟨e, i⟩).symm.trans ih
  · intro hz j
    have h₁ := congrFun hz ⟨j.1, j.2.castSucc⟩
    have h₂ := congrFun hz ⟨j.1, j.2.succ⟩
    exact h₁.trans h₂.symm

/-- There is exactly one hop assignment above every original wire assignment. -/
theorem unique_hop_extension (a : N.Assignment) :
    ∃! z, N.HopsAgree routes z ∧ N.firstHop routes z = a := by
  refine ⟨N.hopLift routes a, ⟨fun _ ↦ rfl, rfl⟩, ?_⟩
  intro z hz
  exact ((N.hopsAgree_iff routes z).mp hz.1).trans (congrArg (N.hopLift routes) hz.2)

/-- Old sites read from their incident endpoint hop. Each inserted site is a binary equality
factor on consecutive hop words. A loop can read its source hop. -/
noncomputable def subdivideTables {K : Type*} [Zero K] [One K] (table : N.Tables K) :
    (N.subdivide routes).Tables K := by
  classical
  intro v a x
  cases v with
  | inl v =>
    apply table v
    · intro e
      if h : N.src e.val = v then
        exact a ⟨⟨e.val, 0⟩, Or.inl (congrArg Sum.inl h)⟩
      else
        have hd := e.property.resolve_left h
        exact a ⟨⟨e.val, Fin.last _⟩, Or.inr (by simp [subdivide, hd])⟩
    · exact fun p ↦ x ⟨p.val, congrArg Sum.inl p.property⟩
  | inr j =>
    exact if a ⟨⟨j.1, j.2.castSucc⟩, Or.inr (by simp [subdivide])⟩ =
      a ⟨⟨j.1, j.2.succ⟩, Or.inl (by simp [subdivide])⟩ then 1 else 0

variable {K : Type*} [CommSemiring K]

private theorem lifted_read (table : N.Tables K) (a : N.Assignment) (x : Ports bits) (v : N.Site) :
    (N.subdivide routes).read (N.subdivideTables routes table) (N.hopLift routes a) x (.inl v) =
      N.read table a x v := by
  change table v _ _ = table v _ _
  congr 1
  funext e
  by_cases he : N.src e.val = v <;> simp [he, hopLift]

private theorem hop_product (table : N.Tables K) (z : (N.subdivide routes).Assignment) (x : Ports bits) :
    (∏ v, (N.subdivide routes).read (N.subdivideTables routes table) z x v) =
      if N.HopsAgree routes z then ∏ v, N.read table (N.firstHop routes z) x v else 0 := by
  change (∏ v : N.Site ⊕ ((e : N.Edge) × Fin (routes.interior e)), _) = _
  erw [Fintype.prod_sum_type]
  change _ * (∏ j : (e : N.Edge) × Fin (routes.interior e),
    if z ⟨j.1, j.2.castSucc⟩ = z ⟨j.1, j.2.succ⟩ then (1 : K) else 0) = _
  rw [Fintype.prod_boole]
  by_cases hz : N.HopsAgree routes z
  · unfold HopsAgree at hz ⊢
    simp only [ite_eq_left hz, mul_one]
    apply Finset.prod_congr rfl
    intro v _
    conv_lhs => rw [(N.hopsAgree_iff routes z).mp hz]
    exact lifted_read N routes table _ x v
  · unfold HopsAgree at hz ⊢
    simp only [ite_eq_right hz, mul_zero]

/-- The routed network computes exactly the original tensor on every external port assignment,
over any commutative semiring, including a polynomial ring in the private entries. -/
theorem value_subdivide (table : N.Tables K) (x : Ports bits) :
    (N.subdivide routes).value (N.subdivideTables routes table) x = N.value table x := by
  classical
  unfold value
  simp_rw [hop_product]
  rw [← Finset.sum_filter]
  have himg : Finset.univ.filter (N.HopsAgree routes) = Finset.univ.image (N.hopLift routes) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hz
      exact ⟨N.firstHop routes z, ((N.hopsAgree_iff routes z).mp hz).symm⟩
    · rintro ⟨a, rfl⟩
      exact fun _ ↦ rfl
  have inj : Function.Injective (N.hopLift routes) :=
    fun _ _ he ↦ congrArg (N.firstHop routes) he
  rw [himg, Finset.sum_image inj.injOn]
  rfl

/-- Add the unused portions of directed cables. Every added word has two unary endpoint
factors at the requested locations, which may coincide with any other site positions. -/
def padCables {Q : Type} [Fintype Q] (extra : Q → ℕ)
    (place : Q → Bool → {z : EuclideanSpace ℝ (Fin D) // ‖z‖ ≤ 1}) : Network D P bits where
  Site := N.Site ⊕ (Q × Bool)
  Edge := N.Edge ⊕ Q
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim (.inl ∘ N.src) (fun q ↦ .inr (q, false))
  dst := Sum.elim (.inl ∘ N.dst) (fun q ↦ .inr (q, true))
  width := Sum.elim N.width extra
  attach p := .inl (N.attach p)
  position := Sum.elim N.position (fun p ↦ (place p.1 p.2).val)
  in_ball := by rintro (v | p); exact N.in_ball v; exact (place p.1 p.2).property

variable {Q : Type} [Fintype Q] (extra : Q → ℕ)
  (place : Q → Bool → {z : EuclideanSpace ℝ (Fin D) // ‖z‖ ≤ 1})

/-- The original tables use their original words. A pad at either endpoint contributes one
precisely when the whole extra word is zero. -/
noncomputable def padTables (table : N.Tables K) : (N.padCables extra place).Tables K := by
  classical
  intro v a x
  cases v with
  | inl v =>
    exact table v (fun e ↦ a ⟨.inl e.val, e.property.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩)
      (fun p ↦ x ⟨p.val, congrArg Sum.inl p.property⟩)
  | inr p =>
    have incident : (N.padCables extra place).src (.inr p.1) = .inr p ∨
        (N.padCables extra place).dst (.inr p.1) = .inr p := by
      rcases p with ⟨p, b⟩; cases b; exact Or.inl rfl; exact Or.inr rfl
    exact if a ⟨.inr p.1, incident⟩ = fun _ ↦ false then 1 else 0

private def padAssignments : (N.padCables extra place).Assignment ≃ N.Assignment × Ports extra :=
  Equiv.sumPiEquivProdPi _

private theorem pad_product (table : N.Tables K) (a : N.Assignment) (pad : Ports extra)
    (x : Ports bits) : (∏ v, (N.padCables extra place).read (N.padTables extra place table)
      ((padAssignments N extra place).symm (a, pad)) x v) =
    if pad = (fun _ _ ↦ false) then ∏ v, N.read table a x v else 0 := by
  change (∏ v : N.Site ⊕ (Q × Bool), _) = _
  erw [Fintype.prod_sum_type]
  change (∏ v, N.read table a x v) * (∏ p : Q × Bool,
    if pad p.1 = fun _ ↦ false then (1 : K) else 0) = _
  rw [Fintype.prod_boole]
  have hc : (∀ p : Q × Bool, pad p.1 = fun _ ↦ false) ↔ pad = fun _ _ ↦ false :=
    ⟨fun h ↦ funext fun q ↦ h (q, false), fun h p ↦ congrFun h p.1⟩
  by_cases h : pad = fun _ _ ↦ false
  · simp only [ite_eq_left (hc.mpr h), ite_eq_left h, mul_one]
  · simp only [ite_eq_right (h ∘ hc.mp), ite_eq_right h, mul_zero]

/-- Both zero pins force exactly one possible word on each padding cable. Summing those
words preserves the network value even in positive characteristic. -/
theorem value_padCables (table : N.Tables K) (x : Ports bits) :
    (N.padCables extra place).value (N.padTables extra place table) x = N.value table x := by
  classical
  unfold value
  rw [← (padAssignments N extra place).symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [pad_product]
  simp

/-- The complete layout with separate hop words, adjacent equality tests and zero padding
computes the original contraction on the same external input. -/
theorem value_routed_padded (table : N.Tables K) (x : Ports bits) :
    ((N.subdivide routes).padCables extra place).value
      ((N.subdivide routes).padTables extra place (N.subdivideTables routes table)) x =
      N.value table x :=
  (value_padCables ..).trans (N.value_subdivide routes table x)

end Crossing.Network

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCells
section
/-! # Contracting site boxes on a public grid

Proposition 7.2 retains every connection inside one cell in its private box. The only cable
records visible at other cells are the original edges joining distinct cells. This construction
realizes that operation for arbitrary bit widths and over any commutative semiring.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] (cell : N.Site → Cell)
variable (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Cross-cell cables have both of their ends in the public directory. -/
abbrev CrossingEdge := {e : N.Edge // cell (N.src e) ≠ cell (N.dst e)}

/-- A private cable lives in exactly one local box. -/
abbrev InsideEdge (c : Cell) := {e : N.Edge // cell (N.src e) = c ∧ cell (N.dst e) = c}

/-- Replace the fine sites by their cells, leaving just cross-cell cables exposed. -/
abbrev cellNetwork : Network D P bits where
  Site := Cell
  Edge := N.CrossingEdge cell
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := cell (N.src e.val)
  dst e := cell (N.dst e.val)
  width e := N.width e.val
  attach p := cell (N.attach p)
  position c := (position c).val
  in_ball c := (position c).property

/-- The bit assignments private to a particular cell. -/
abbrev InsideAssignment (c : Cell) := ∀ e : N.InsideEdge cell c, Fin (N.width e.val) → Bool

omit [Fintype Cell] [DecidableEq Cell] in
theorem bothEnds {v : N.Site} {e : N.Edge} (c : Cell) (hv : cell v = c)
    (he : N.src e = v ∨ N.dst e = v) (same : cell (N.src e) = cell (N.dst e)) :
    cell (N.src e) = c ∧ cell (N.dst e) = c := by
  cases he with
  | inl h => exact ⟨h ▸ hv, same.symm.trans (h ▸ hv)⟩
  | inr h => exact ⟨same.trans (h ▸ hv), h ▸ hv⟩

variable {R : Type*} [CommSemiring R]

/-- Inside a cell, sum all its private cable words once and read all exposed words at their
public endpoints. Only the tables of the fine vertices lying in this cell are used. -/
noncomputable def cellTables (table : N.Tables R) : (N.cellNetwork cell position).Tables R :=
  fun c boundary x =>
    ∑ localBits : N.InsideAssignment cell c,
    ∏ v : {v : N.Site // cell v = c},
      table v.val (fun e =>
        if same : cell (N.src e.val) = cell (N.dst e.val) then
          localBits ⟨e.val, N.bothEnds cell c v.property e.property same⟩
        else
          boundary ⟨⟨e.val, same⟩, by
            rcases e.property with h | h
            · exact Or.inl ((congrArg cell h).trans v.property)
            · exact Or.inr ((congrArg cell h).trans v.property)⟩)
        (fun p => x ⟨p.val, (congrArg cell p.property).trans v.property⟩)

/-- Assignments on the wires that remain exposed in the cell network. -/
abbrev CrossingAssignment := ∀ e : N.CrossingEdge cell, Fin (N.width e.val) → Bool

/-- Splitting all cable assignments into the public cables and the private cables of each
cell is a bijection, including loops and zero-width cables. -/
noncomputable def cellAssignmentEquiv :
    N.Assignment ≃ N.CrossingAssignment cell × (∀ c, N.InsideAssignment cell c) where
  toFun a := (fun e => a e.val, fun _ e => a e.val)
  invFun pair e :=
    if h : cell (N.src e) = cell (N.dst e) then pair.2 _ ⟨e, rfl, h.symm⟩ else pair.1 ⟨e,h⟩
  left_inv a := by
    funext e
    dsimp only
    split <;> rfl
  right_inv pair := by
    apply Prod.ext
    · funext e; simp only [dite_eq_right e.property]
    · funext c e
      have he := e.property.1.trans e.property.2.symm
      dsimp only
      rw [dite_eq_left he]
      obtain ⟨e, hsrc, hdst⟩ := e
      subst c
      rfl

private theorem univ_same {α : Type*} (f g : Fintype α) :
    @Finset.univ α f = @Finset.univ α g := congrArg (@Finset.univ α) (Subsingleton.elim f g)

omit [Fintype Cell] [DecidableEq Cell] in
private theorem read_private_eq (localBits : ∀ c, N.InsideAssignment cell c)
    (edge : N.Edge) {c d : Cell} (h : c = d)
    (hc : cell (N.src edge) = c ∧ cell (N.dst edge) = c)
    (hd : cell (N.src edge) = d ∧ cell (N.dst edge) = d) :
    localBits c ⟨edge, hc⟩ = localBits d ⟨edge, hd⟩ := by subst d; rfl

set_option maxHeartbeats 1000000 in
/-- Grouping the actual local tensors by cells leaves the entire contraction equal for each
setting of its external ports, including when the entries are polynomials in parameters. -/
theorem value_cellNetwork (table : N.Tables R) (x : Ports bits) :
    (N.cellNetwork cell position).value (N.cellTables cell position table) x = N.value table x := by
  classical
  symm
  let e := N.cellAssignmentEquiv cell
  let block (pair : N.CrossingAssignment cell × (∀ c, N.InsideAssignment cell c)) :=
    ∏ c : Cell, ∏ v : {v : N.Site // cell v = c}, N.read table (e.symm pair) x v.val
  calc
    _ = ∑ pair, block pair := by
      apply Fintype.sum_equiv e
      intro a
      simp only [block, Equiv.symm_apply_apply]
      exact (Fintype.prod_fiberwise cell (fun v => N.read table a x v)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold value
      apply Finset.sum_congr
      · exact univ_same _ _
      intro boundary _
      dsimp only [read, cellTables]
      rw [Fintype.prod_sum]
      apply Finset.sum_congr
      · exact univ_same _ _
      intro localBits _
      apply Finset.prod_congr
      · exact univ_same _ _
      intro c _
      apply Finset.prod_congr
      · exact univ_same _ _
      intro v _
      apply congrArg (fun s => table v.val s (fun p => x p.val))
      funext j
      by_cases hj : cell (N.src j.val) = cell (N.dst j.val)
      · dsimp only [e, cellAssignmentEquiv, Equiv.coe_fn_symm_mk]
        rw [dite_eq_left hj, dite_eq_left hj]
        exact N.read_private_eq cell localBits j.val (N.bothEnds cell c v.property j.property hj).1
          ⟨rfl, hj.symm⟩ (N.bothEnds cell c v.property j.property hj)
      · dsimp only [e, cellAssignmentEquiv, Equiv.coe_fn_symm_mk]
        rw [dite_eq_right hj, dite_eq_right hj]

end Crossing.Network

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseFanout
section
/-! # Splitting shared Boolean variables into bit wires

A constraint can refer to the same Boolean variable as many other constraints.
For each variable make a chain of ternary equality tensors, one for each use.
An external variable is pinned at its first endpoint. The first bit of a private
chain is summed freely. Every choice of private variables extends uniquely to
an assignment of nonzero equality factors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch

open scoped BigOperators Classical
open Crossing

/-- Incidence list of local factors on visible and private variables.
The slots of the factors are listed exactly once among the uses of their variables. -/
structure Layout (X W T : Type) where
  /-- Number of bit arguments to each local factor. -/
  arity : T → ℕ
  /-- Number of occurrences of each variable, possibly zero. -/
  fanout : X ⊕ W → ℕ
  /-- Assignment of variable occurrences to the slots of factors. -/
  slots : (Σ u, Fin (fanout u)) ≃ (Σ t, Fin (arity t))

namespace Layout

variable {X W T : Type} [Fintype X] [Fintype W] [Fintype T]
variable (L : Layout X W T)

/-- A junction that distributes a variable to one occurrence in a local factor. -/
abbrev Use := Σ u, Fin (L.fanout u)

/-- Successive wires that carry a variable past its junctions. -/
abbrev Spine := Σ u, Fin (L.fanout u + 1)

/-- The factor vertices, initial endpoints, junctions and final endpoints. -/
abbrev Site := T ⊕ ((X ⊕ W) ⊕ (L.Use ⊕ (X ⊕ W)))

/-- The chain wires and the separate wires from junctions to factor occurrences. -/
abbrev Edge := L.Spine ⊕ L.Use

abbrev start (u : X ⊕ W) : L.Site := .inr (.inl u)
abbrev junction (j : L.Use) : L.Site := .inr (.inr (.inl j))
abbrev finish (u : X ⊕ W) : L.Site := .inr (.inr (.inr u))

/-- The graph with one bit per internal wire and per external port. -/
noncomputable abbrev network : Crossing.Network 0 X (fun _ => 1) where
  Site := L.Site
  Edge := L.Edge
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim (fun j => Fin.cases (L.start j.1) (fun i => L.junction ⟨j.1, i⟩) j.2) L.junction
  dst := Sum.elim (fun j => Fin.lastCases (L.finish j.1) (fun i => L.junction ⟨j.1, i⟩) j.2)
    (fun j => .inl (L.slots j).1)
  width _ := 1
  attach x := L.start (.inl x)
  position _ := 0
  in_ball _ := by simp

variable {R : Type*} [CommSemiring R]

/-- Original factor values before splitting variables into wire occurrences. -/
abbrev Factors (R : Type*) := (t : T) → (Fin (L.arity t) → Bool) → R

/-- The original contraction, summed over the private variables only. -/
noncomputable def contract (f : L.Factors R) (x : X → Bool) : R :=
  ∑ w : W → Bool, ∏ t, f t fun i => Sum.elim x w (L.slots.symm ⟨t,i⟩).1

theorem wire_dst_factor (t : T) (i : Fin (L.arity t)) :
    L.network.dst (.inr (L.slots.symm ⟨t,i⟩)) = .inl t := by simp [network]

/-- Tables for the original factors and the new unary, binary and ternary copy sites. -/
noncomputable def tables (f : L.Factors R) : L.network.Tables R
  | .inl t => fun a _ => f t fun i =>
    a ⟨.inr (L.slots.symm ⟨t,i⟩), Or.inr (L.wire_dst_factor t i)⟩ 0
  | .inr (.inl (.inl x)) => fun a ports =>
    if a ⟨.inl ⟨.inl x,0⟩, Or.inl (by simp [network])⟩ 0 = ports ⟨x,rfl⟩ 0 then 1 else 0
  | .inr (.inl (.inr _)) => fun _ _ => 1
  | .inr (.inr (.inl ⟨u,i⟩)) => fun a _ =>
    let prev := a ⟨.inl ⟨u,i.castSucc⟩, Or.inr (by simp [network])⟩ 0
    let next := a ⟨.inl ⟨u,i.succ⟩, Or.inl (by simp [network])⟩ 0
    let leaf := a ⟨.inr ⟨u,i⟩, Or.inl rfl⟩ 0
    if prev = next ∧ prev = leaf then 1 else 0
  | .inr (.inr (.inr _)) => fun _ _ => 1

/-- The unique wire assignment induced by the original variable values. -/
def wires (x : X → Bool) (w : W → Bool) : L.network.Assignment :=
  fun e _ => Sum.elim (fun j : L.Spine => Sum.elim x w j.1)
    (fun j : L.Use => Sum.elim x w j.1) e

private noncomputable def extract (a : L.network.Assignment) (j : W) : Bool :=
  a (.inl ⟨.inr j, 0⟩) 0

private def Consistent (x : X → Bool) (a : L.network.Assignment) : Prop :=
  (∀ i : X, a (.inl ⟨.inl i,0⟩) 0 = x i) ∧ ∀ j : L.Use,
    a (.inl ⟨j.1,j.2.castSucc⟩) 0 = a (.inl ⟨j.1,j.2.succ⟩) 0 ∧
    a (.inl ⟨j.1,j.2.castSucc⟩) 0 = a (.inr j) 0

private theorem consistent_wires (x : X → Bool) (w : W → Bool) :
    L.Consistent x (L.wires x w) := ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

private theorem wires_extract (x : X → Bool) (a : L.network.Assignment)
    (h : L.Consistent x a) : L.wires x (L.extract a) = a := by
  have hc (u : X ⊕ W) (i : Fin (L.fanout u + 1)) :
      Sum.elim x (L.extract a) u = a (.inl ⟨u,i⟩) 0 := by
    induction i using Fin.induction with
    | zero => cases u with
      | inl j => exact (h.1 j).symm
      | inr j => rfl
    | succ i ih => exact ih.trans (h.2 ⟨u,i⟩).1
  funext e b
  have hb : b = 0 := Subsingleton.elim ..
  subst b
  cases e with
  | inl j => exact hc j.1 j.2
  | inr j => exact (hc j.1 j.2.castSucc).trans (h.2 j).2

private theorem product_read (f : L.Factors R) (x : X → Bool) (a : L.network.Assignment) :
    (∏ v, L.network.read (L.tables f) a (fun i _ => x i) v) =
      if L.Consistent x a then ∏ t, f t (fun i => a (.inr (L.slots.symm ⟨t,i⟩)) 0) else 0 := by
  classical
  simp only [network, Network.read, Fintype.prod_sum_type, tables, Finset.prod_const_one,
    mul_one, Consistent]
  simp [Finset.prod_boole, ← ite_and, mul_ite]
  congr 1
  exact propext and_comm

/-- Summing the network wires gives exactly the original contraction, over any commutative
semiring. Copying a variable adds no multiplicity. -/
theorem network_value (f : L.Factors R) (x : X → Bool) :
    L.network.value (L.tables f) (fun i _ => x i) = L.contract f x := by
  classical
  trans ∑ a : L.network.Assignment, if L.Consistent x a then
    ∏ t, f t (fun i => a (.inr (L.slots.symm ⟨t,i⟩)) 0) else 0
  · unfold Network.value
    apply Finset.sum_congr _ fun a _ => L.product_read f x a
    ext
    simp
  unfold contract
  rw [← Finset.sum_filter]
  apply Finset.sum_bij' (fun a _ => L.extract a) (fun w _ => L.wires x w)
  · intro _ _; exact Finset.mem_univ _
  · intro _ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.consistent_wires ..⟩
  · intro a h; exact L.wires_extract x a (Finset.mem_filter.mp h).2
  · intro _ _; rfl
  · intro a h
    have hw := L.wires_extract x a (Finset.mem_filter.mp h).2
    apply Finset.prod_congr rfl
    intro t _
    apply congrArg (f t)
    funext i
    exact (congrFun (congrFun hw (.inr (L.slots.symm ⟨t,i⟩))) 0).symm

/-- If the original factor tests force one private assignment, splitting all occurrences
preserves its coefficient and forces the corresponding internal wire assignment. This
identity also applies when the distinguished coefficient is zero. -/
theorem product_read_of_unique (f : L.Factors R) (x : X → Bool) (w₀ : W → Bool) (c : R)
    (hf : ∀ w : W → Bool,
      (∏ t, f t fun i => Sum.elim x w (L.slots.symm ⟨t,i⟩).1) = if w = w₀ then c else 0)
    (a : L.network.Assignment) :
    (∏ v, L.network.read (L.tables f) a (fun i _ => x i) v) =
      if a = L.wires x w₀ then c else 0 := by
  classical
  rw [L.product_read]
  by_cases ha : L.Consistent x a
  · rw [ite_eq_left ha]
    let w := L.extract a
    have hw : L.wires x w = a := L.wires_extract x a ha
    rw [← hw]
    change (∏ t, f t fun i => Sum.elim x w (L.slots.symm ⟨t,i⟩).1) = _
    rw [hf]
    by_cases he : w = w₀
    · simp [he]
    · have hne : L.wires x w ≠ L.wires x w₀ := fun h => he (congrArg L.extract h)
      simp [he, hne]
  · have hne : a ≠ L.wires x w₀ := fun h => ha (h ▸ L.consistent_wires x w₀)
    simp [ha, hne]

end Layout
end ParseBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchScalarExtension
section
/-! # Specialization of a network over the integer parameter ring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open Crossing

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Apply a coefficient map to each local table entry, preserving the physical wiring. -/
def mapTables (N : Network D P bits) (f : R →+* S) (t : N.Tables R) : N.Tables S :=
  fun v a x => f (t v a x)

/-- The equality of formal query polynomials from Lemma 2.3 specializes in every
characteristic. Scalar extensions and parameter substitutions commute with the
full finite contraction, including shared-index summation. -/
theorem value_mapTables (N : Network D P bits) (f : R →+* S) (t : N.Tables R) (x : Ports bits) :
    N.value (N.mapTables f t) x = f (N.value t x) := by
  classical
  simp only [Network.value, Network.read, mapTables, map_sum, map_prod]

end Crossing.Network

end BorderVNP
end Computability
end OAI
end
end
