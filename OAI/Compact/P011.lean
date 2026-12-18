module
-- Regrouped for the proof of MO-444412. See NOTICE and audit/.
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import OAI.Compact.P005
public import OAI.Compact.P007
public import OAI.Compact.P012
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Order.Compact
public import OAI.Compact.P017
public import OAI.Compact.P009
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import OAI.Compact.P013
public import OAI.Grouped.G003
public import OAI.Compact.P004
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Logic.Equiv.List
public import OAI.Fused.B0104
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

-- ORIGINAL MODULE OAI.Computability.VPVNP.Evaluator
section


/-!
# Counting a monomial in a finite algebra

The evaluator of Section 8.2 processes base-`Q` digits most significant first
using the linear maps for Frobenius and multiplication by a label. Once a
basis of the coefficient algebra containing `1` is given, an index path
through their matrices contributes a product of entries in the slice field.
The final prime-field coordinate of this product determines the number of
accepting branches.

`finiteAlgebra_pathCount` proves equation (8.2) for these branches, and
`digitProgram_length_le` bounds the number of linear steps. The construction
of a slice and the algorithms for querying individual matrix entries are
separate parts of Theorem 8.1 and Appendix D.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Evaluator

section Digits

variable (K : Type*) [Field K] [Fintype K]
variable {A : Type*} [CommRing A] [Algebra K A] {t : ℕ}

/-- The linear steps for one digit position. The `i`th digit is `d i`. -/
def digitSteps (X : Fin t → A) (d : Fin t → ℕ) : List (A →ₗ[K] A) :=
  (FiniteField.frobeniusAlgHom K A).toLinearMap ::
    (List.finRange t).flatMap (fun i => List.replicate (d i) (LinearMap.mulLeft K (X i)))

/-- The linear program for the low `width` base-`#K` digits of every exponent.
The recursive call on the quotients processes the more significant digits first. -/
def digitProgram (X : Fin t → A) : ℕ → (Fin t → ℕ) → List (A →ₗ[K] A)
  | 0, _ => []
  | width + 1, e =>
    digitProgram X width (fun i => e i / Fintype.card K) ++
      digitSteps K X (fun i => e i % Fintype.card K)

omit [Fintype K] in
private lemma apply_repeated_label (x v : A) (d : ℕ) :
    (List.replicate d (LinearMap.mulLeft K x)).foldl (fun a M => M a) v = v * x ^ d := by
  induction d generalizing v with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, List.foldl_cons, ih, pow_succ]
    change x * v * x ^ d = v * (x ^ d * x)
    ac_rfl

omit [Fintype K] in
private lemma apply_label_digits (X : Fin t → A) (d : Fin t → ℕ) (s : List (Fin t)) (v : A) :
    (s.flatMap fun i => List.replicate (d i) (LinearMap.mulLeft K (X i))).foldl
      (fun a M => M a) v = v * (s.map fun i => X i ^ d i).prod := by
  induction s generalizing v with
  | nil => simp
  | cons i s ih =>
    rw [List.flatMap_cons, List.foldl_append, apply_repeated_label, ih]
    simp [mul_assoc]

/-- A single digit raises the previous accumulator to the field cardinality and
then multiplies by the label monomial of this digit. -/
theorem digitSteps_eval (X : Fin t → A) (d : Fin t → ℕ) (v : A) :
    (digitSteps K X d).foldl (fun a M => M a) v =
      v ^ Fintype.card K * ∏ i, X i ^ d i := by
  rw [digitSteps, List.foldl_cons, apply_label_digits, Fin.prod_univ_def]
  rfl

private lemma digitProgram_eval_of_lt (X : Fin t → A) (width : ℕ) (e : Fin t → ℕ)
    (h : ∀ i, e i < Fintype.card K ^ width) :
    (digitProgram K X width e).foldl (fun a M => M a) 1 = ∏ i, X i ^ e i := by
  induction width generalizing e with
  | zero =>
    have he : ∀ i, e i = 0 := fun i => Nat.lt_one_iff.mp (by simpa using h i)
    simp [digitProgram, he]
  | succ width ih =>
    have hdiv (i : Fin t) : e i / Fintype.card K < Fintype.card K ^ width :=
      (Nat.div_lt_iff_lt_mul Fintype.card_pos).mpr (by simpa [pow_succ] using h i)
    rw [digitProgram, List.foldl_append, ih _ hdiv, digitSteps_eval,
      ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_mul, ← pow_add, Nat.mul_comm (e i / Fintype.card K), Nat.div_add_mod]

/-- For exponents given by `width` input bits, `width` base-`#K` digits suffice.
Starting the linear program at the unit returns the entire label monomial. -/
theorem digitProgram_eval (X : Fin t → A) (width : ℕ) (e : Fin t → ℕ)
    (h : ∀ i, e i < 2 ^ width) :
    (digitProgram K X width e).foldl (fun a M => M a) 1 = ∏ i, X i ^ e i :=
  digitProgram_eval_of_lt K X width e fun i =>
    (h i).trans_le (Nat.pow_le_pow_left (Fintype.one_lt_card (α := K)) width)

/-- Number of linear steps, including the Frobenius step, for one digit. -/
theorem digitSteps_length (X : Fin t → A) (d : Fin t → ℕ) :
    (digitSteps K X d).length = 1 + ∑ i, d i := by
  simp [digitSteps, List.length_flatMap, Fin.sum_univ_def, Nat.add_comm]

/-- The linear program executes at most one Frobenius and `t * (#K - 1)` label
multiplications per input bit. -/
theorem digitProgram_length_le (X : Fin t → A) (width : ℕ) (e : Fin t → ℕ) :
    (digitProgram K X width e).length ≤ width * (1 + t * (Fintype.card K - 1)) := by
  induction width generalizing e with
  | zero => simp [digitProgram]
  | succ width ih =>
    have h (i : Fin t) : e i % Fintype.card K ≤ Fintype.card K - 1 := by
      have := Nat.mod_lt (e i) (Fintype.card_pos (α := K))
      omega
    have hsum : ∑ i, e i % Fintype.card K ≤ t * (Fintype.card K - 1) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    rw [digitProgram, List.length_append, digitSteps_length, Nat.succ_mul]
    exact Nat.add_le_add (ih _) (Nat.add_le_add_left hsum 1)

end Digits

section Paths

/-- One index guess for each matrix factor, with a unique path when there are no factors. -/
def IndexPath (ι : Type*) : ℕ → Type _
  | 0 => PUnit
  | n + 1 => ι × IndexPath ι n

instance {ι : Type*} [Fintype ι] (n : ℕ) : Fintype (IndexPath ι n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih =>
    letI : Fintype (IndexPath ι n) := ih
    exact inferInstanceAs (Fintype (ι × IndexPath ι n))

variable {ι k : Type*} [Fintype ι] [DecidableEq ι]

/-- Product of entries along an index path. Ending at a different index contributes zero. -/
def pathWeight [Semiring k] :
    (ms : List (Matrix ι ι k)) → ι → ι → IndexPath ι ms.length → k
  | [], start, finish, _ => if start = finish then 1 else 0
  | m :: ms, start, finish, ⟨j, π⟩ => m start j * pathWeight ms j finish π

theorem sum_pathWeight [Semiring k] (ms : List (Matrix ι ι k)) (start finish : ι) :
    ∑ π, pathWeight ms start finish π = ms.prod start finish := by
  induction ms generalizing start with
  | nil =>
    change (∑ _ : PUnit, if start = finish then (1 : k) else 0) = (1 : Matrix ι ι k) start finish
    simp [Matrix.one_apply]
  | cons m ms ih =>
    change (∑ π : ι × IndexPath ι ms.length, m start π.1 * pathWeight ms π.1 finish π.2) =
      (m * ms.prod) start finish
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ih, Matrix.mul_apply]

variable {p : ℕ} [Fact p.Prime] [Field k] [Algebra (ZMod p) k]

/-- Distinguish all index paths and all admissible final choices, including paths of equal weight. -/
abbrev AcceptingBranches (coord : k →ₗ[ZMod p] ZMod p) (ms : List (Matrix ι ι k))
    (start finish : ι) :=
  (π : IndexPath ι ms.length) × Fin (coord (pathWeight ms start finish π)).val

/-- The integer path count, reduced modulo the prime, equals the prime-field coordinate of the
matrix product entry. The coordinate is applied once to the product of entries on each path. -/
theorem card_acceptingBranches_cast (coord : k →ₗ[ZMod p] ZMod p)
    (ms : List (Matrix ι ι k)) (start finish : ι) :
    (Fintype.card (AcceptingBranches coord ms start finish) : ZMod p) =
      coord (ms.prod start finish) := by
  rw [← sum_pathWeight ms start finish, map_sum]
  simp [AcceptingBranches, Fintype.card_sigma, Nat.cast_sum]
  rfl

end Paths

section Basis

variable {I K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable [Fintype I] [DecidableEq I]

/-- At a step from index `i` to `j`, read row `j`, column `i` of the
matrix of the linear map. Transposing puts these entries in path order. -/
noncomputable def transitionMatrices (b : Module.Basis I K A)
    (steps : List (A →ₗ[K] A)) : List (Matrix I I K) :=
  steps.map (fun f => (LinearMap.toMatrixAlgEquiv b f).transpose)

private theorem transition_product (b : Module.Basis I K A) (steps : List (A →ₗ[K] A)) :
    (transitionMatrices b steps).prod.transpose =
      LinearMap.toMatrixAlgEquiv b steps.reverse.prod := by
  induction steps with
  | nil => simp [transitionMatrices]
  | cons f fs ih =>
    simp only [transitionMatrices, List.map_cons, List.prod_cons, Matrix.transpose_mul,
      Matrix.transpose_transpose, List.reverse_cons, List.prod_append, List.prod_nil, mul_one,
      map_mul]
    rw [← ih]
    rfl

private theorem reverse_prod_apply (steps : List (A →ₗ[K] A)) (a : A) :
    steps.reverse.prod a = steps.foldl (fun v f => f v) a := by
  induction steps generalizing a with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.reverse_cons, List.prod_append, List.prod_singleton, List.foldl_cons,
      mul_apply_eq_comp]
    exact ih (f a)

/-- The matrix product entry from the basis element `1` to itself gives its
coordinate after the chronological sequence of linear maps. -/
theorem transitionMatrices_unit_entry (b : Module.Basis I K A) (u : I) (hunit : b u = 1)
    (steps : List (A →ₗ[K] A)) :
    (transitionMatrices b steps).prod u u = b.coord u (steps.foldl (fun v f => f v) 1) := by
  have h := congrArg (fun M : Matrix I I K => M u u) (transition_product b steps)
  simpa only [Matrix.transpose_apply, LinearMap.toMatrixAlgEquiv_apply, hunit, reverse_prod_apply,
    Module.Basis.coord_apply] using h

variable {p : ℕ} [Fact p.Prime]
variable [Algebra (ZMod p) K] [Algebra (ZMod p) A] [IsScalarTower (ZMod p) K A]

/-- The first coordinate over the slice field, followed by a prime-field
coordinate. This is the functional of Theorem 8.1. -/
noncomputable def primeFunctional (b : Module.Basis I K A) (u : I) (coord : K →ₗ[ZMod p] ZMod p) :
    A →ₗ[ZMod p] ZMod p :=
  coord.comp ((b.coord u).restrictScalars (ZMod p))

omit [Fintype I] [DecidableEq I] in
theorem primeFunctional_one (b : Module.Basis I K A) (u : I) (hunit : b u = 1)
    (coord : K →ₗ[ZMod p] ZMod p) (hcoord : coord 1 = 1) :
    primeFunctional b u coord 1 = 1 := by
  simp [primeFunctional, ← hunit, Module.Basis.coord_apply, hcoord]

end Basis

/-- Equation (8.2). For every vector of exponents fitting in `width` bits,
the integer number of accepting branches reduces to the prime-field
functional of the entire monomial. -/
theorem finiteAlgebra_pathCount {p : ℕ} [Fact p.Prime] {K A I : Type*}
    [Field K] [Fintype K] [CommRing A] [Algebra K A]
    [Algebra (ZMod p) K] [Algebra (ZMod p) A] [IsScalarTower (ZMod p) K A]
    [Fintype I] [DecidableEq I] (b : Module.Basis I K A) (u : I) (hunit : b u = 1)
    (coord : K →ₗ[ZMod p] ZMod p) {t : ℕ} (X : Fin t → A) (width : ℕ) (e : Fin t → ℕ)
    (hwidth : ∀ i, e i < 2 ^ width) :
    (Fintype.card (AcceptingBranches coord (transitionMatrices b (digitProgram K X width e)) u u) :
        ZMod p) = primeFunctional b u coord (∏ i, X i ^ e i) := by
  rw [card_acceptingBranches_cast, transitionMatrices_unit_entry b u hunit,
    digitProgram_eval _ _ _ _ hwidth]
  rfl

end Evaluator

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0109
section


-- SOURCE OAI.Computability.VPVNP.TensorFlatteningPoint
section
/-!
# Flattening rank as a tensor spectral point

For a party set with at least two elements, separating any one party
from the rest gives an additive, multiplicative, restriction-monotone rank.
Appendix A.1 uses this natural-valued homomorphism on restriction classes
to exclude the negative order unit from the comparison cone.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

namespace WireTensor

universe u v
variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nontrivial J]

/-- The matrix rank across a single-party cut, on mutual restriction classes. -/
noncomputable def flatteningRankHom (a : J) : RestrictionClass k J →+* ℕ where
  toFun := Quotient.lift (fun T => (flattening a T).rank)
    (fun _ _ h => le_antisymm (flattening_rank_mono a h.2) (flattening_rank_mono a h.1))
  map_zero' := by
    change (flattening a (diagonal (k := k) (Fin 0))).rank = 0
    apply flattening_zero_rank
    funext x
    exact (x a).elim0
  map_one' := flattening_unit_rank a
  map_add' x y := by
    obtain ⟨T, rfl⟩ := RestrictionClass.ofTensor_surjective x
    obtain ⟨U, rfl⟩ := RestrictionClass.ofTensor_surjective y
    exact flattening_directSum_rank a T U
  map_mul' x y := by
    obtain ⟨T, rfl⟩ := RestrictionClass.ofTensor_surjective x
    obtain ⟨U, rfl⟩ := RestrictionClass.ofTensor_surjective y
    exact (flattening_product_rank a T U).trans (rank_kronecker _ _)

@[simp] theorem flatteningRankHom_ofTensor (a : J) (T : Tensor.{u,v,0} k J) :
    flatteningRankHom a (RestrictionClass.ofTensor T) = (flattening a T).rank := rfl

theorem flatteningRankHom_monotone (a : J) : Monotone (flatteningRankHom (k := k) a) := by
  intro x y h
  obtain ⟨T, rfl⟩ := RestrictionClass.ofTensor_surjective x
  obtain ⟨U, rfl⟩ := RestrictionClass.ofTensor_surjective y
  exact flattening_rank_mono a ((RestrictionClass.ofTensor_le_iff T U).1 h)

/-- The spectral point measuring the rank across the chosen cut. -/
noncomputable def flatteningPoint (a : J) : SpectralPoint k J :=
  RestrictionClass.toSpectralPoint ((Nat.castRingHom ℝ).comp (flatteningRankHom a))
    (fun _ _ h => Nat.cast_le.mpr (flatteningRankHom_monotone a h))

@[simp] theorem coe_flatteningPoint_value (a : J) (T : Tensor.{u,v,0} k J) :
    ((flatteningPoint a).value T : ℝ) = (flattening a T).rank := rfl

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RealizedTransport
section
/-!
# Transport in spaces whose finite configurations are realized

Corollary 2.5 applies the spectral wire transport inequality to the four
endpoints and the two fractional points in one joint realization. Its
common positive scale cancels in both the fractional distances and the
transport bound.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open WireTensor

variable {k : Type*} [Field k]

/-- The six-point wire inequality implies the same inequality in any space
whose finite configurations are spectral up to scale. -/
theorem fractionTransport_of_realizable {X : Type*} [PseudoMetricSpace X]
    (hwire : ∀ (J : Type) [Fintype J] [Nontrivial J] (F : SpectralPoint k J),
      @FractionTransport J F.wirePseudoMetric)
    (hX : RealizableConfigurations k X) : FractionTransport X := by
  intro a b c d x y t ht₀ ht₁ hx hy
  let p : Fin 6 → X := ![a,b,c,d,x,y]
  obtain ⟨w⟩ := hX 6 p
  let D (i j : Fin 6) := w.spectrum.wireDistance (w.label i) (w.label j)
  have eqD (i j : Fin 6) : dist (p i) (p j) = w.scale * D i j := w.distances _ _
  have fract {i j z : Fin 6} (h : AtFraction (p i) (p j) t (p z)) :
      @AtFraction _ w.spectrum.wirePseudoMetric (w.label i) (w.label j) t (w.label z) := by
    obtain ⟨hl, hr⟩ := h
    rw [eqD, eqD] at hl hr
    constructor
    · exact mul_left_cancel₀ w.scale_pos.ne' (hl.trans (mul_left_comm _ _ _))
    · exact mul_left_cancel₀ w.scale_pos.ne' (hr.trans (mul_left_comm _ _ _))
  have bound := hwire w.Parties w.spectrum ht₀ ht₁
    (fract (i := 0) (j := 1) (z := 4) hx) (fract (i := 2) (j := 3) (z := 5) hy)
  change D 4 5 ≤ (1-t) * D 0 2 + t * D 1 3 at bound
  change dist (p 4) (p 5) ≤ (1-t) * dist (p 0) (p 2) + t * dist (p 1) (p 3)
  rw [eqD, eqD, eqD]
  calc
    _ ≤ w.scale * ((1-t) * D 0 2 + t * D 1 3) := mul_le_mul_of_nonneg_left bound w.scale_pos.le
    _ = _ := by ring

end WireGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralMidpointToCAT
section
/-!
# From midpoint comparison to CAT(0) comparison

Section 4.1 passes from (4.1) to the full geodesic inequality (4.2). Along a
constant-speed segment, subtracting the comparison quadratic from the squared
distance gives a continuous midpoint-convex function that vanishes at both
ends. At a maximum, express its parameter as the midpoint of an interval with
one end at a boundary point. The maximum is then at most half itself.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open scoped unitInterval
open VPVNP.SpectralGeometry

/-- A continuous midpoint-convex function vanishing at both ends of the unit interval is
nonpositive on the whole interval. -/
private theorem nonpos_of_midpoint_convex {f : I → ℝ} (hf : Continuous f)
    (h₀ : f 0 = 0) (h₁ : f 1 = 0)
    (hm : ∀ s m t : I, (m : ℝ) = ((s : ℝ) + t)/2 → 2 * f m ≤ f s + f t) :
    ∀ t, f t ≤ 0 := by
  obtain ⟨m, _, hmMax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  have hmax := isMaxOn_univ_iff.mp hmMax
  have hnonpos : f m ≤ 0 := by
    by_cases h : (m : ℝ) ≤ 1/2
    · let r : I := ⟨2 * (m : ℝ), mul_nonneg (by norm_num) m.property.1, by linarith⟩
      have hr := hm 0 m r (by change (m : ℝ) = (0 + 2*(m:ℝ))/2; ring)
      linarith only [hr, h₀, hmax r]
    · let l : I := ⟨2*(m:ℝ)-1, by linarith, by linarith [m.property.2]⟩
      have hl := hm l m 1 (by change (m : ℝ) = (2*(m:ℝ)-1+1)/2; ring)
      linarith only [hl, h₁, hmax l]
  exact fun t ↦ (hmax t).trans hnonpos

variable {X : Type*} [MetricSpace X]

/-- The squared midpoint comparison (4.1) implies the full CAT(0) inequality (4.2). -/
theorem hasCATZeroSegments_of_midpoint (hf : HasFractions X) (hT : FractionTransport X)
    (hm : ∀ x y z m : X, AtFraction x y (1/2) m →
      2 * dist z m ^ 2 + (1/2 : ℝ) * dist x y ^ 2 ≤ dist z x ^ 2 + dist z y ^ 2) :
    HasCATZeroSegments X := by
  intro a b t ht ht'
  have hfrac (x y : X) (s : I) : ∃! w, AtFraction x y (s : ℝ) w := by
    obtain ⟨w, hw⟩ := hf x y s s.property.1 s.property.2
    exact ⟨w, hw, fun u hu ↦ atFraction_unique hT s.property.1 s.property.2 hu hw⟩
  obtain ⟨g, hg₀, hg₁, hg⟩ := exists_constantSpeedSegment hfrac a b
  let u : I := ⟨t, ht, ht'⟩
  refine ⟨g u, fun z ↦ ?_⟩
  let f (s : I) := dist z (g s)^2 - ((1-(s:ℝ)) * dist z a^2 + s * dist z b^2 -
    s * (1-s) * dist a b^2)
  have hcg := continuous_of_constantSpeed a b hg
  have hcf : Continuous f := by dsimp [f]; fun_prop
  have h₀ : f 0 = 0 := by simp [f, hg₀]
  have h₁ : f 1 = 0 := by simp [f, hg₁]
  apply sub_nonpos.mp (nonpos_of_midpoint_convex hcf h₀ h₁ ?_ u)
  intro s m v hmid
  have hgm : AtFraction (g s) (g v) (1/2) (g m) := by
    constructor
    · rw [hg, hg, hmid, show (s:ℝ) - ((s:ℝ)+v)/2 = (1/2)*((s:ℝ)-v) by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      ring
    · rw [hg, hg, hmid, show ((s:ℝ)+v)/2 - v = (1/2)*((s:ℝ)-v) by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      ring
  have h := hm _ _ z _ hgm
  rw [hg, mul_pow, sq_abs] at h
  dsimp only [f]
  rw [hmid]
  linarith only [h]

end WireGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MarkedRelocation
section
/-!
# Relocation of one marked tensor index

In Lemma A.1 of *VP and VNP differ over every field*, exterior multiplication
and contraction on the marked index split its product with a wire. Dividing
by the wire value leaves two ratios of adjacent exterior dimensions. Their
bounds over tensor powers yield geometric interpolation of the endpoint
values.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.SpectralPoint

open WireGeometry
open scoped NNReal

universe u v

variable {k : Type u} {J : Type v} [Field k] [Fintype J]

private theorem divide_exterior_wire {x y z h p m u t : ℝ} (hh : 0 < h)
    (hp : 0 ≤ p) (hm : 0 ≤ m)
    (bound : x * h ^ t ≤ y * h ^ (u * t) * p ^ ((1 - u) * t) +
      z * m ^ (u * t) * h ^ ((1 - u) * t)) :
    x ≤ y * (p / h) ^ ((1 - u) * t) + z * (m / h) ^ (u * t) := by
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hh t)).mp
  calc
    x * h ^ t ≤ _ := bound
    _ = (y * (p / h) ^ ((1 - u) * t) + z * (m / h) ^ (u * t)) * h ^ t := by
      rw [show h ^ t = h ^ (u * t) * h ^ ((1 - u) * t) by rw [← Real.rpow_add hh]; congr 1; ring]
      rw [Real.div_rpow hp hh.le, Real.div_rpow hm hh.le]
      field_simp

private theorem geometric_bound_of_equal_values {x y z u : ℝ} (hx : 0 < x)
    (hy : x = y) (hz : x = z) : x ≤ y ^ (1 - u) * z ^ u := by
  rw [← hy, ← hz, ← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]

/-- Lemma A.1. Placing a marked tensor index at a fractional point gives a
spectral value bounded by the weighted geometric mean of the endpoint
placements. The bound also holds for zero coefficient arrays. -/
theorem value_marked_atFraction_le (F : SpectralPoint k J) (B : J → Type)
    [∀ j, Fintype (B j)] (I : Type) [Fintype I] (a b c : J)
    (T : ((j : J) → B j) → I → k) {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hfrac : @AtFraction J F.wirePseudoMetric a b u c) :
    (F.value (marked B I c T) : ℝ) ≤
      (F.value (marked B I a T) : ℝ) ^ (1 - u) * (F.value (marked B I b T) : ℝ) ^ u := by
  classical
  let v (j : J) : ℝ := F.value (marked B I j T)
  change v c ≤ v a ^ (1 - u) * v b ^ u
  have hnonneg (j : J) : 0 ≤ v j := (F.value _).coe_nonneg
  by_cases hz : F.value (marked B I c T) = 0
  · have hc : v c = 0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hz
    rw [hc]
    exact mul_nonneg (Real.rpow_nonneg (hnonneg a) _) (Real.rpow_nonneg (hnonneg b) _)
  have hpos (j : J) : 0 < v j := by
    apply lt_of_le_of_ne (hnonneg j)
    intro h
    exact hz ((F.value_marked_eq_zero_iff B I j c T).mp (NNReal.eq h.symm))
  have hI : Nonempty I := by
    rcases isEmpty_or_nonempty I with h | h
    · exact False.elim <| hz <| F.value_zero _ (funext fun x ↦ isEmptyElim ((x c).2 rfl))
    · exact h
  have hIpos := Fintype.card_pos (α := I)
  obtain ⟨hac, hcb⟩ := hfrac
  change F.wireDistance a c = u * F.wireDistance a b at hac
  change F.wireDistance c b = (1 - u) * F.wireDistance a b at hcb
  by_cases ht : F.wireDistance a b = 0
  · rw [ht, mul_zero] at hac hcb
    exact geometric_bound_of_equal_values (hpos c)
      (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (F.value_marked_eq_of_dist_zero B I a c T hac).symm)
      (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (F.value_marked_eq_of_dist_zero B I c b T hcb))
  by_cases hOne : Fintype.card I = 1
  · exact geometric_bound_of_equal_values (hpos c)
      (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (F.value_marked_eq_of_card_one B I c a T hOne))
      (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (F.value_marked_eq_of_card_one B I c b T hOne))
  have ht' : 0 < F.wireDistance a b := lt_of_le_of_ne (F.wireDistance_nonneg _ _) (Ne.symm ht)
  have hq : 2 ≤ Fintype.card I := by omega
  obtain ⟨hs₀, hs₁⟩ := relocation_log_bounds hq (hpos b) (hpos a) ht'
    (F.value_marked_move_le B I a b T) (by
      rw [F.wireDistance_comm a b]
      exact F.value_marked_move_le B I b a T)
  apply relocation_of_power_bounds hq (hpos b) (hpos a) ht' hu₀ hu₁ hs₀ hs₁
  intro n _ h hh hQ
  let Bn (j : J) := Fin n → B j
  let Q := Fintype.card I ^ n
  let Tn (x : (j : J) → Bn j) (i : Fin Q) := markedPowerTable n T x ((markedPowerIndex I n).symm i)
  have hv (j : J) : (F.value (marked Bn (Fin Q) j Tn) : ℝ) = v j ^ n := by
    simpa only [Bn, Q, Tn, v, NNReal.coe_pow] using
      congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (F.value_markedPower_fin B I j T n)
  have bound := F.value_marked_exterior_bound Bn hh hQ c a b Tn
  rw [hv, hv, hv, hac, hcb] at bound
  obtain ⟨hposH, _, _⟩ := VPVNP.ExteriorLevelRates.choose_adjacent_pos hh hQ
  exact divide_exterior_wire (by exact_mod_cast hposH) (by positivity) (by positivity) bound

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.TwoMarkedTransport
section
/-!
# Transporting two marked tensor indices

The two marked factors in Appendix A.3 may be placed at coincident parties.
To relocate one of them, keep the other as part of the background basis.
The two regroupings preserve every coefficient.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

open scoped Classical

universe u v
variable {k : Type u} {J : Type v} (B : J → Type) [∀ j, Fintype (B j)]
    (I K : Type) [Fintype I] [Fintype K]
    (T : ((j : J) → B j) → I → K → k)

/-- An array with a marked row at `a` and a marked column at `b`. -/
noncomputable def twoMarked (a b : J) : Tensor k J where
  Basis j := B j × (j = a → I) × (j = b → K)
  finiteBasis _ := inferInstance
  coeff x := T (fun j ↦ (x j).1) ((x a).2.1 rfl) ((x b).2.2 rfl)

/-- View the second marked leg as part of the background. -/
def holdSecond (b : J) (x : (j : J) → B j × (j = b → K)) (i : I) : k :=
  T (fun j ↦ (x j).1) i ((x b).2 rfl)

/-- View the first marked leg as part of the background. -/
def holdFirst (a : J) (x : (j : J) → B j × (j = a → I)) (j : K) : k :=
  T (fun t ↦ (x t).1) ((x a).2 rfl) j

theorem twoMarked_coeff_eq_zero_iff [Zero k] (a b : J) :
    (twoMarked B I K T a b).coeff = 0 ↔ T = 0 := by
  constructor
  · intro h
    funext x i j
    exact congrFun h (fun t ↦ (x t, fun _ ↦ i, fun _ ↦ j))
  · intro h
    subst T
    rfl

variable [Fintype J] [Field k]

theorem twoMarked_first_mutual (a b : J) :
    let P := twoMarked B I K T a b
    let U := marked (fun j ↦ B j × (j = b → K)) I a (holdSecond B I K T b)
    Restricts P U ∧ Restricts U P := by
  let e (j : J) : (B j × (j = b → K)) × (j = a → I) ≃ B j × (j = a → I) × (j = b → K) :=
    { toFun x := (x.1.1, x.2, x.1.2)
      invFun x := ((x.1, x.2.2), x.2.1)
      left_inv _ := rfl
      right_inv _ := rfl }
  exact restricts_of_reindex e (fun _ ↦ rfl)

theorem twoMarked_second_mutual (a b : J) :
    let P := twoMarked B I K T a b
    let U := marked (fun j ↦ B j × (j = a → I)) K b (holdFirst B I K T a)
    Restricts P U ∧ Restricts U P := by
  exact restricts_of_reindex
    (fun j ↦ Equiv.prodAssoc (B j) (j = a → I) (j = b → K)) (fun _ ↦ rfl)

/-- With trivial background and the identity coefficient table, the two
marked legs give the equality wire at their chosen parties. -/
theorem twoMarked_wire_mutual (a b : J) :
    let W := twoMarked (fun _ : J ↦ Unit) I I (fun _ i j ↦ if i = j then (1 : k) else 0) a b
    Restricts W (wire a b I) ∧ Restricts (wire a b I) W := by
  let e (j : J) : (j = a → I) × (j = b → I) ≃ Unit × (j = a → I) × (j = b → I) :=
    { toFun x := ((), x)
      invFun x := x.2
      left_inv _ := rfl
      right_inv _ := rfl }
  exact restricts_of_reindex e (fun _ ↦ rfl)

/-- Combining first-index and second-index relocation bounds gives the four
independent endpoint weights of (A.4). -/
theorem twoMarked_independent_bound (F : SpectralPoint k J)
    (a b : Bool → J) (c d : J) {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (first : (F.value (twoMarked B I K T c d) : ℝ) ≤
      (F.value (twoMarked B I K T (a false) d) : ℝ) ^ (1-u) *
      (F.value (twoMarked B I K T (a true) d) : ℝ) ^ u)
    (second : ∀ i, (F.value (twoMarked B I K T (a i) d) : ℝ) ≤
      (F.value (twoMarked B I K T (a i) (b false)) : ℝ) ^ (1-v) *
      (F.value (twoMarked B I K T (a i) (b true)) : ℝ) ^ v) :
    (F.value (twoMarked B I K T c d) : ℝ) ≤ ∏ i : Bool, ∏ j : Bool,
      (F.value (twoMarked B I K T (a i) (b j)) : ℝ) ^
        ((SpectralGeometry.independentCoupling hu hv).mass i j) := by
  have h₀ := Real.rpow_le_rpow (by positivity) (second false) (sub_nonneg.mpr hu.2)
  have h₁ := Real.rpow_le_rpow (by positivity) (second true) hu.1
  have h := first.trans (mul_le_mul h₀ h₁ (by positivity) (by positivity))
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at h
  simp only [Fintype.prod_bool, SpectralGeometry.independentCoupling, Bool.false_eq_true,
    ↓reduceIte]
  simpa only [mul_comm, mul_assoc, mul_left_comm] using h

/-- Equation (A.4). Relocation of each mark bounds the value at the two
fractional points by the independent product of all four endpoint values. -/
theorem SpectralPoint.value_twoMarked_atFraction_le (F : SpectralPoint k J)
    (a b : Bool → J) (c d : J) {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hc : @WireGeometry.AtFraction _ F.wirePseudoMetric (a false) (a true) u c)
    (hd : @WireGeometry.AtFraction _ F.wirePseudoMetric (b false) (b true) v d) :
    (F.value (twoMarked B I K T c d) : ℝ) ≤ ∏ i : Bool, ∏ j : Bool,
      (F.value (twoMarked B I K T (a i) (b j)) : ℝ) ^
        ((SpectralGeometry.independentCoupling hu hv).mass i j) := by
  apply twoMarked_independent_bound B I K T F a b c d hu hv
  · simp only [F.value_eq_of_mutual (twoMarked_first_mutual B I K T _ d)]
    exact F.value_marked_atFraction_le _ I _ _ _ _ hu.1 hu.2 hc
  · intro i
    simp only [F.value_eq_of_mutual (twoMarked_second_mutual B I K T (a i) _)]
    exact F.value_marked_atFraction_le _ K _ _ _ _ hv.1 hv.2 hd

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.TwoMarkedSplit
section
/-!
# Tensor nodes in the endpoint-coupling split

Appendix A.3 splits the first marked index while retaining the second.
The exterior column and row become background indices at the fixed endpoints,
so that a child is again a two-marked table with both marks free to move.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

open scoped Classical
open ExteriorLevels Lemmata.FockCircuits

universe u v

/-- A coefficient table with two movable indices and a finite background
basis at each party. The background may grow at successive splits. -/
structure TwoMarkedNode (k : Type u) (J : Type v) (I K : Type) where
  /-- Finite background basis at each party, separate from the two movable indices of the node. -/
  Basis : J → Type
  finiteBasis : ∀ j, Fintype (Basis j)
  /-- Tensor coefficients indexed by a background basis assignment and the two independently
  marked indices. -/
  coeff : ((j : J) → Basis j) → I → K → k

attribute [instance] TwoMarkedNode.finiteBasis

namespace TwoMarkedNode

variable {k : Type u} {J : Type v} {I K : Type} [Fintype I] [Fintype K]

/-- Place the two indices without moving any background index. -/
noncomputable def place (W : TwoMarkedNode k J I K) (a b : J) : Tensor k J :=
  twoMarked W.Basis I K W.coeff a b

/-- The root table is the identity on a pair of marked indices. -/
noncomputable def wire [Zero k] [One k] (q : ℕ) : TwoMarkedNode k J (Fin q) (Fin q) where
  Basis _ := Unit
  finiteBasis _ := inferInstance
  coeff _ i j := @ite k (i = j) (Classical.propDecidable _) 1 0

/-- Contract the old first index against the last argument of the operator.
Its column lives at `a₀`, its row at `a₁`, and the new first index can be
placed anywhere. -/
noncomputable def child [CommSemiring k] (W : TwoMarkedNode k J I K) (a₀ a₁ : J)
    {H : Type} [Fintype H] (operator : H → H → I → I → k) : TwoMarkedNode k J I K where
  Basis j := W.Basis j × (j = a₀ → H) × (j = a₁ → H)
  finiteBasis _ := inferInstance
  coeff x i l := ∑ j, W.coeff (fun p => (x p).1) j l *
    operator ((x a₁).2.2 rfl) ((x a₀).2.1 rfl) i j

/-- `true` chooses contraction after creation. The intermediate level is
one higher on that branch and one lower on the `false` branch. -/
noncomputable def exteriorOperator [CommRing k] {q : ℕ} (b : ℕ) (branch : Bool)
    (β α : Level q b) (i j : Fin q) : k :=
  if branch then
    ∑ γ : Level q (b+1), entry k (Fock.contract k j) β γ * entry k (Fock.create k i) γ α
  else
    ∑ γ : Level q (b-1), entry k (Fock.create k i) β γ * entry k (Fock.contract k j) γ α

/-- One exterior split in the binary tree of Appendix A.3. -/
noncomputable def exteriorChild [CommRing k] {q : ℕ} (W : TwoMarkedNode k J (Fin q) K)
    (a₀ a₁ : J) (b : ℕ) (branch : Bool) : TwoMarkedNode k J (Fin q) K :=
  W.child a₀ a₁ (exteriorOperator b branch)

variable [Fintype J] [Field k]

theorem value_wire (F : SpectralPoint k J) (q : ℕ) (a b : J) :
    F.value ((wire q).place a b) = F.value (WireTensor.wire a b (Fin q)) :=
  F.value_eq_of_mutual (twoMarked_wire_mutual (k := k) (Fin q) a b)

/-- At each placement the sum of the two child arrays represents the parent
times the identity wire on the exterior level. -/
theorem value_exterior_split {q : ℕ} (F : SpectralPoint k J) (W : TwoMarkedNode k J (Fin q) K)
    (a₀ a₁ x y : J) (b : ℕ) :
    F.value (W.place x y) * F.value (WireTensor.wire a₀ a₁ (Level q b)) ≤
      F.value ((W.exteriorChild a₀ a₁ b true).place x y) +
      F.value ((W.exteriorChild a₀ a₁ b false).place x y) := by
  let P := (W.exteriorChild a₀ a₁ b true).place x y
  let M := (W.exteriorChild a₀ a₁ b false).place x y
  let Z := Tensor.mk P.Basis P.finiteBasis (fun z => P.coeff z + M.coeff z)
  let U := tensorProduct (W.place x y) (WireTensor.wire a₀ a₁ (Level q b))
  let e (j : J) : Z.Basis j ≃ U.Basis j :=
    { toFun z := ((z.1.1, z.2), z.1.2)
      invFun z := ((z.1.1, z.2), z.1.2)
      left_inv _ := rfl
      right_inv _ := rfl }
  have h : Restricts U Z ∧ Restricts Z U := by
    apply restricts_of_reindex e
    intro z
    let α := (z a₀).1.2.1 rfl
    let β := (z a₁).1.2.2 rfl
    let i := (z x).2.1 rfl
    let t (j : Fin q) := W.coeff (fun p => (z p).1.1) j ((z y).2.2 rfl)
    change (∑ j, t j * exteriorOperator b true β α i j) +
      (∑ j, t j * exteriorOperator b false β α i j) =
      t i * (@ite k (α = β) (Classical.propDecidable _) 1 0)
    simp only [exteriorOperator, ↓reduceIte, Bool.false_eq_true]
    rw [matrix_car_apply]
    by_cases h : α = β <;> simp [h, eq_comm]
  rw [← F.value_tensorProduct, F.value_eq_of_mutual h]
  exact F.value_add_le (B := P.Basis) P.coeff M.coeff

end TwoMarkedNode
end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MarkedEndpointOperation
section
/-!
# Acting at a single endpoint of a marked tensor

Appendix A.3 places both exterior operators at the same endpoint of the first
marked leg. One wire supplies the exterior index held by the other endpoint.
The second marked leg and all background indices pass through unchanged.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor

open scoped Classical

variable {k : Type u} {J : Type v} [Field k] [Fintype J]

private def markedPairEquiv (B : J → Type) (I K : Type) (p y : J) :
    ((∀ j, B j) × I × K) ≃ ((j : J) → B j × (j = p → I) × (j = y → K)) where
  toFun v j := (v.1 j, fun _ ↦ v.2.1, fun _ ↦ v.2.2)
  invFun z := (fun j ↦ (z j).1, (z p).2.1 rfl, (z y).2.2 rfl)
  left_inv _ := rfl
  right_inv z := by
    funext j
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    all_goals funext h; subst j; rfl

private def wirePairEquiv (H : Type) (s p : J) :
    (H × H) ≃ ((j : J) → (j = s → H) × (j = p → H)) where
  toFun v _ := (fun _ ↦ v.1, fun _ ↦ v.2)
  invFun z := ((z s).1 rfl, (z p).2 rfl)
  left_inv _ := rfl
  right_inv z := by
    funext j
    apply Prod.ext <;> funext h <;> subst j <;> rfl

namespace TwoMarkedNode

variable {I K H : Type} [Fintype I] [Fintype K] [Fintype H]
  (W : TwoMarkedNode k J I K) (op : H → H → I → I → k)

/-- Apply the matrix to the old marked leg at the row endpoint, using a wire to
supply the column index. Coincident endpoints are allowed. -/
theorem child_same_right_restriction (s p y : J) :
    Restricts (tensorProduct (W.place p y) (WireTensor.wire s p H))
      ((W.child s p op).place p y) := by
  let P := W.place p y
  let U := tensorProduct P (WireTensor.wire s p H)
  let V := (W.child s p op).place p y
  let L (j : J) (o : V.Basis j) (z : U.Basis j) : k :=
    (if o.1.1 = z.1.1 ∧ o.2.2 = z.1.2.2 ∧ o.1.2.1 = z.2.1 then 1 else 0) *
      (if h : j = p then op (o.1.2.2 h) (z.2.2 h) (o.2.1 h) (z.1.2.1 h) else 1)
  refine ⟨L, ?_⟩
  funext o
  let e : (((∀ j, W.Basis j) × I × K) × (H × H)) ≃ ((j : J) → U.Basis j) :=
    ((markedPairEquiv W.Basis I K p y).prodCongr (wirePairEquiv H s p)).trans
      (Equiv.arrowProdEquivProdArrow J P.Basis (WireTensor.wire (k := k) s p H).Basis).symm
  let f (z : (j : J) → U.Basis j) := (∏ j, L j (o j) (z j)) * U.coeff z
  let bg (j : J) := (o j).1.1
  let idx := (o p).2.1 rfl
  let second := (o y).2.2 rfl
  let col := (o s).1.2.1 rfl
  let row := (o p).1.2.2 rfl
  have eval (b : ∀ j, W.Basis j) (old : I) (v : K) (r t : H) :
      f (e ((b,old,v),(r,t))) =
        (if bg = b ∧ second = v ∧ col = r then 1 else 0) *
          op row t idx old * (W.coeff b old v * (if r = t then 1 else 0)) := by
    change (∏ j, (if (o j).1.1 = b j ∧ (o j).2.2 = (fun _ ↦ v) ∧ (o j).1.2.1 = (fun _ ↦ r)
      then (1 : k) else 0) *
        (if h : j = p then op ((o j).1.2.2 h) t ((o j).2.1 h) old else 1)) *
      (W.coeff b old v * (if r = t then 1 else 0)) = _
    rw [Finset.prod_mul_distrib, Fintype.prod_boole]
    have hp : (∀ j, (o j).1.1 = b j ∧ (o j).2.2 = (fun _ ↦ v) ∧ (o j).1.2.1 = (fun _ ↦ r)) ↔
        bg = b ∧ second = v ∧ col = r := by
      constructor
      · intro h
        exact ⟨funext (fun j ↦ (h j).1), congrFun (h y).2.1 rfl, congrFun (h s).2.2 rfl⟩
      · rintro ⟨rfl,rfl,rfl⟩ j
        refine ⟨rfl, ?_, ?_⟩
        all_goals funext h; subst j; rfl
    simp only [hp]
    rw [Fintype.prod_dite_eq']
  change (∑ z, f z) = V.coeff o
  rw [← e.sum_comp f]
  simp_rw [Fintype.sum_prod_type, eval]
  simp [ite_mul, mul_ite, ite_and, V, place, twoMarked, child, bg, col, row, idx, second,
    mul_comm]

/-- At the column endpoint, swap the two exterior legs before applying the matrix. -/
theorem child_same_left_restriction (s p y : J) :
    Restricts (tensorProduct (W.place s y) (WireTensor.wire s p H))
      ((W.child s p op).place s y) := by
  have h := W.child_same_right_restriction (fun α β ↦ op β α) p s y
  refine ((Restricts.refl _).tensorProduct (wire_swap s p H).1).trans (h.trans ?_)
  let P := (W.child p s (fun α β ↦ op β α)).place s y
  let V := (W.child s p op).place s y
  let e (j : J) : V.Basis j ≃ P.Basis j :=
    { toFun z := ((z.1.1, z.1.2.2, z.1.2.1), z.2)
      invFun z := ((z.1.1, z.1.2.2, z.1.2.1), z.2)
      left_inv _ := rfl
      right_inv _ := rfl }
  exact (restricts_of_reindex (T := P) (U := V) e (fun _ ↦ rfl)).1

/-- Both operators can act at either endpoint. The single exterior wire costs
its dimension raised to the distance between the two fixed endpoints. -/
theorem value_child_same_le (F : SpectralPoint k J) (s p x y : J) (hx : x = s ∨ x = p)
    (hH : 0 < Fintype.card H) :
    (F.value ((W.child s p op).place x y) : ℝ) ≤
      (F.value (W.place x y) : ℝ) * (Fintype.card H : ℝ) ^ F.wireDistance s p := by
  have h : Restricts (tensorProduct (W.place x y) (WireTensor.wire s p H))
      ((W.child s p op).place x y) := by
    rcases hx with rfl | rfl
    · exact W.child_same_left_restriction op _ _ _
    · exact W.child_same_right_restriction op _ _ _
  have hb := NNReal.coe_le_coe.mpr (F.monotone h)
  rwa [F.value_tensorProduct, NNReal.coe_mul, F.value_wire_equiv _ _ (Fintype.equivFin H),
    F.value_wire_eq_rpow _ _ hH] at hb

end TwoMarkedNode
end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.TwoMarkedSplitBounds
section
/-!
# Endpoint estimates for the children of an exterior split

The second marked index is held in the background when applying the local
operations of Appendix A.2 to a child from Appendix A.3.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.TwoMarkedNode

open scoped Classical
open ExteriorLevels Lemmata.FockCircuits

universe u v
variable {k : Type u} {J : Type v} [Field k] [Fintype J]
variable {I K H : Type} [Fintype I] [Fintype K] [Fintype H]

/-- Regroup the second marked index with the background so that the child
has precisely the three movable roles used in the one-mark exterior split. -/
theorem child_splitMarkedTerm_mutual (W : TwoMarkedNode k J I K) (s p x y : J)
    (op : H → H → I → I → k) :
    let P := (W.child s p op).place x y
    let V := splitMarkedTerm (fun j => W.Basis j × (j = y → K)) I H x s p
      (holdSecond W.Basis I K W.coeff y) (fun i j β α => op β α i j)
    Restricts P V ∧ Restricts V P := by
  let P := (W.child s p op).place x y
  let V := splitMarkedTerm (fun j => W.Basis j × (j = y → K)) I H x s p
    (holdSecond W.Basis I K W.coeff y) (fun i j β α => op β α i j)
  let e (j : J) : V.Basis j ≃ P.Basis j :=
    { toFun z := ((z.1.1, z.2 (some false), z.2 (some true)), z.2 none, z.1.2)
      invFun z := ((z.1.1, z.2.2), fun r => match r with
        | none => z.2.1
        | some false => z.1.2.1
        | some true => z.1.2.2)
      right_inv _ := rfl
      left_inv z := by
        refine Prod.ext ?_ ?_
        · rfl
        funext r
        rcases r with _ | (_ | _) <;> rfl }
  exact restricts_of_reindex e (fun _ => rfl)

/-- The ordinary endpoint bound uses the exterior level itself as the
identity wire for either child. -/
theorem value_exteriorChild_same_le {q : ℕ} (W : TwoMarkedNode k J (Fin q) K)
    (F : SpectralPoint k J) (A B : Bool → J) (b : ℕ) (hbq : b < q) (s i j : Bool) :
    (F.value ((W.exteriorChild (A false) (A true) b s).place (A i) (B j)) : ℝ) ≤
      (q.choose b : ℝ) ^ F.wireDistance (A false) (A true) *
        (F.value (W.place (A i) (B j)) : ℝ) := by
  have hi : A i = A false ∨ A i = A true := by cases i <;> simp
  have hH : 0 < Fintype.card (Level q b) := by
    rw [card_level]
    exact Nat.choose_pos hbq.le
  simpa only [exteriorChild, card_level, mul_comm] using
    W.value_child_same_le (exteriorOperator b s) F (A false) (A true) (A i) (B j) hi hH

private theorem level_nonempty {q b : ℕ} (h : b ≤ q) : Nonempty (Level q b) :=
  Fintype.card_pos_iff.mp (by simpa only [card_level] using Nat.choose_pos h)

/-- At the column endpoint the positive branch is supplied from the row
endpoint through the level one degree higher. -/
theorem value_exteriorChild_plus_le {q : ℕ} (W : TwoMarkedNode k J (Fin q) K)
    (F : SpectralPoint k J) (A B : Bool → J) (b : ℕ) (hbq : b < q) (j : Bool) :
    (F.value ((W.exteriorChild (A false) (A true) b true).place (A false) (B j)) : ℝ) ≤
      (q.choose (b+1) : ℝ) ^ F.wireDistance (A false) (A true) *
        (F.value (W.place (A true) (B j)) : ℝ) := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Level q b) := level_nonempty hbq.le
  have : Nonempty (Level q (b+1)) := level_nonempty hbq
  let op := exteriorOperator (k := k) (q := q) b true
  have hc := F.value_eq_of_mutual (W.child_splitMarkedTerm_mutual (A false) (A true)
    (A false) (B j) op)
  have hp := F.value_eq_of_mutual (twoMarked_first_mutual W.Basis (Fin q) K W.coeff (A true) (B j))
  change (F.value ((W.child (A false) (A true) op).place (A false) (B j)) : ℝ) ≤
    _ * (F.value (twoMarked W.Basis (Fin q) K W.coeff (A true) (B j)) : ℝ)
  rw [hc, hp]
  have h := F.value_splitMarkedTerm_le_plus (fun p => W.Basis p × (p = B j → K))
    (Fin q) (Level q b) (Level q (b+1)) (A false) (A false) (A true) (A true)
    (holdSecond W.Basis (Fin q) K W.coeff (B j)) (fun i l β α => op β α i l)
    (fun i α z => entry k (Fock.create k i) z α)
    (fun l β z => entry k (Fock.contract k l) β z)
    (fun _ _ _ _ => by simp [op, exteriorOperator, mul_comm])
  simpa only [card_level, F.wireDistance_self, Real.rpow_zero, one_mul, mul_comm] using h

/-- At the row endpoint the negative branch is supplied from the column
endpoint through the level one degree lower. -/
theorem value_exteriorChild_minus_le {q : ℕ} (W : TwoMarkedNode k J (Fin q) K)
    (F : SpectralPoint k J) (A B : Bool → J) (b : ℕ) (hbq : b < q) (j : Bool) :
    (F.value ((W.exteriorChild (A false) (A true) b false).place (A true) (B j)) : ℝ) ≤
      (q.choose (b-1) : ℝ) ^ F.wireDistance (A false) (A true) *
        (F.value (W.place (A false) (B j)) : ℝ) := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Level q b) := level_nonempty hbq.le
  have : Nonempty (Level q (b-1)) := level_nonempty (by omega)
  let op := exteriorOperator (k := k) (q := q) b false
  have hc := F.value_eq_of_mutual (W.child_splitMarkedTerm_mutual (A false) (A true)
    (A true) (B j) op)
  have hp := F.value_eq_of_mutual (twoMarked_first_mutual W.Basis (Fin q) K W.coeff (A false) (B j))
  change (F.value ((W.child (A false) (A true) op).place (A true) (B j)) : ℝ) ≤
    _ * (F.value (twoMarked W.Basis (Fin q) K W.coeff (A false) (B j)) : ℝ)
  rw [hc, hp]
  have h := F.value_splitMarkedTerm_le_minus (fun p => W.Basis p × (p = B j → K))
    (Fin q) (Level q b) (Level q (b-1)) (A true) (A false) (A true) (A false)
    (holdSecond W.Basis (Fin q) K W.coeff (B j)) (fun i l β α => op β α i l)
    (fun l α z => entry k (Fock.contract k l) z α)
    (fun i β z => entry k (Fock.create k i) β z)
    (fun _ _ _ _ => by simp [op, exteriorOperator, mul_comm])
  simpa only [card_level, F.wireDistance_self, Real.rpow_zero, one_mul, mul_comm] using h

end WireTensor.TwoMarkedNode

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.WireCoupling
section
/-!
# Coupling the endpoint choices of two spectral wire intervals

The recursive split in Appendix A.3 keeps the two marked legs open at every
node. Dividing by the product of the ancestor diagonal-wire values gives a
subadditive binary tree, whose endpoint values obey the shrinking cost tables.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.SpectralPoint

open SpectralGeometry

variable {k J : Type*} [Field k] [Fintype J] (F : SpectralPoint k J)

/-- The four pairwise distances between the endpoint choices. -/
noncomputable def wireEndpointTable (A B : Bool → J) : EndpointTable :=
  fun i j => F.wireDistance (A i) (B j)

theorem wireEndpointTable_gap (A B : Bool → J) (j : Bool) :
    |columnGap (F.wireEndpointTable A B) j| ≤ F.wireDistance (A false) (A true) := by
  apply abs_le.mpr
  change -F.wireDistance (A false) (A true) ≤
      F.wireDistance (A false) (B j) - F.wireDistance (A true) (B j) ∧
      F.wireDistance (A false) (B j) - F.wireDistance (A true) (B j) ≤
      F.wireDistance (A false) (A true)
  have h₀ := F.wireDistance_triangle (A true) (A false) (B j)
  rw [F.wireDistance_comm (A true) (A false)] at h₀
  have h₁ := F.wireDistance_triangle (A false) (A true) (B j)
  constructor <;> linarith

private theorem endpoint_cost_eq_of_zero {u v : ℝ} (A B : Bool → J)
    (ht : F.wireDistance (A false) (A true) = 0) (ρ π : EndpointCoupling u v) :
    ρ.cost (F.wireEndpointTable A B) = π.cost (F.wireEndpointTable A B) := by
  have hgap (j) : columnGap (F.wireEndpointTable A B) j = 0 :=
    abs_nonpos_iff.mp (ht ▸ F.wireEndpointTable_gap A B j)
  apply sub_eq_zero.mp
  simp only [coupling_cost_sub, hgap, sub_self, mul_zero]

/-- The two-mark tensor at a path in the exterior split tree. Each level is
chosen from the endpoint table *before* the new branch is taken. -/
private noncomputable def couplingNode (q : ℕ) (t : ℝ) (A : Bool → J) (M : EndpointTable)
    (p : List Bool) : TwoMarkedNode k J (Fin q) (Fin q) :=
  p.reverseRecOn (TwoMarkedNode.wire q) fun pre branch W =>
    W.exteriorChild (A false) (A true) (couplingLevel q t (leafTable M pre)) branch

/-- Product of the values of the exterior-level wires along the ancestry. -/
private noncomputable def ancestry (q : ℕ) (t : ℝ) (M : EndpointTable) (p : List Bool) : ℝ :=
  p.reverseRecOn 1 fun pre _ D => D * (q.choose (couplingLevel q t (leafTable M pre)) : ℝ) ^ t

private theorem ancestry_pos {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t)
    {M : EndpointTable} (hgap : ∀ j, |columnGap M j| ≤ t) (p : List Bool) :
    0 < ancestry q t M p := by
  induction p using List.reverseRecOn with
  | nil => simp [ancestry]
  | append_singleton p b ih =>
    have hlev := couplingLevel_bounds hq ht (leafTable_columnGap_mem M p hgap)
    have hn := Nat.choose_pos hlev.2.1.le
    simpa only [ancestry, List.reverseRecOn_concat] using mul_pos ih
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) t)

private theorem level_wire_value (A : Bool → J) {q b : ℕ} (hb : b ≤ q) :
    (F.value (WireTensor.wire (A false) (A true) (ExteriorLevels.Level q b)) : ℝ) =
    (q.choose b : ℝ) ^ F.wireDistance (A false) (A true) := by
  rw [F.value_wire_equiv _ _ (Fintype.equivFin _), ExteriorLevels.card_level]
  exact F.value_wire_eq_rpow _ _ (Nat.choose_pos hb)

private theorem normalized_same {x y D H : ℝ} (hD : 0 < D) (hH : 0 < H)
    (h : x ≤ H*y) : x / (D*H) ≤ y/D := by
  apply (div_le_div_iff₀ (mul_pos hD hH) hD).2
  simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right h hD.le

private theorem normalized_cross {x y D H C t : ℝ} (hD : 0 < D) (hH : 0 < H) (hC : 0 ≤ C)
    (h : x ≤ C ^ t * y) : x / (D * H ^ t) ≤ (C/H) ^ t * (y/D) := by
  have ht := Real.rpow_pos_of_pos hH t
  rw [Real.div_rpow hC hH.le, div_mul_div_comm, mul_comm (H ^ t) D]
  exact div_le_div_of_nonneg_right h (mul_pos hD ht).le

private theorem normalized_split {x y z D H : ℝ} (hD : 0 < D) (hH : 0 < H)
    (h : x*H ≤ y+z) : x/D ≤ y/(D*H) + z/(D*H) := by
  rw [← add_div, div_le_div_iff₀ hD (mul_pos hD hH)]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right h hD.le

private theorem coupling_wire_power_bound {q : ℕ} (hq : 2 ≤ q)
    (A B : Bool → J) (c x : J) {u v : ℝ} (ρ π : EndpointCoupling u v)
    (ht : 0 < F.wireDistance (A false) (A true))
    (independent : ∀ W : TwoMarkedNode k J (Fin q) (Fin q), (F.value (W.place c x) : ℝ) ≤
      ∏ i, ∏ j, (F.value (W.place (A i) (B j)) : ℝ) ^ ρ.mass i j)
    (a : ℕ) :
    (q : ℝ) ^ F.wireDistance c x ≤ (2 : ℝ) ^ a *
      (q : ℝ) ^ (π.cost (F.wireEndpointTable A B) + 2 * F.wireDistance (A false) (A true) * (1/2)^a) := by
  let t := F.wireDistance (A false) (A true)
  let M := F.wireEndpointTable A B
  let W (p : List Bool) := couplingNode (k := k) q t A M p
  let D (p : List Bool) := ancestry q t M p
  let b (p : List Bool) := couplingLevel q t (leafTable M p)
  let H (p : List Bool) := (q.choose (b p) : ℝ) ^ t
  let V (p : List Bool) (i j : J) := (F.value ((W p).place i j) : ℝ) / D p
  have hgap : ∀ j, |columnGap M j| ≤ t := F.wireEndpointTable_gap A B
  have hD (p) : 0 < D p := ancestry_pos hq ht hgap p
  have hb (p) : 1 ≤ b p ∧ b p < q := by
    obtain ⟨h₁, h₂, _⟩ := couplingLevel_bounds hq ht (leafTable_columnGap_mem M p hgap)
    exact ⟨h₁, h₂⟩
  have hdim (p) : 0 < (q.choose (b p) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hb p).2.le)
  have hH (p) : 0 < H p := Real.rpow_pos_of_pos (hdim p) t
  have hV (p : List Bool) (s : Bool) (i j : J) : V (p ++ [s]) i j =
      (F.value (((W p).exteriorChild (A false) (A true) (b p) s).place i j) : ℝ) / (D p * H p) := by
    simp only [V, W, D, H, b, couplingNode, ancestry, List.reverseRecOn_concat]
  have hroot (i j : J) : V [] i j = (q : ℝ) ^ F.wireDistance i j := by
    simp only [V, W, D, couplingNode, ancestry, List.reverseRecOn_nil, div_one, TwoMarkedNode.value_wire]
    exact F.value_wire_eq_rpow _ _ (by omega)
  have hend := endpoint_tree_bounds hq ht a M hgap (fun p i j => V p (A i) (B j))
    (fun p i j => div_nonneg (NNReal.coe_nonneg _) (hD p).le) (fun i j => (hroot (A i) (B j)).le)
    (fun p _ s i j => by
      rw [hV]
      exact normalized_same (hD p) (hH p) ((W p).value_exteriorChild_same_le F A B (b p) (hb p).2 s i j))
    (fun p _ j => by
      rw [hV]
      exact normalized_cross (hD p) (hdim p) (Nat.cast_nonneg _)
        ((W p).value_exteriorChild_plus_le F A B (b p) (hb p).2 j))
    (fun p _ j => by
      rw [hV]
      exact normalized_cross (hD p) (hdim p) (Nat.cast_nonneg _)
        ((W p).value_exteriorChild_minus_le F A B (b p) (hb p).2 j))
  rw [← hroot c x]
  apply coupling_tree_bound ρ π M hgap (by exact_mod_cast (show 1 ≤ q by omega)) a (fun p => V p c x)
  · intro p _
    rw [hV, hV]
    apply normalized_split (hD p) (hH p)
    have h := TwoMarkedNode.value_exterior_split F (W p) (A false) (A true) c x (b p)
    have h' := NNReal.coe_le_coe.mpr h
    rw [NNReal.coe_mul, NNReal.coe_add, F.level_wire_value A (hb p).2.le] at h'
    exact h'
  · intro p hp
    exact normalized_endpoint_product_bound ρ (by exact_mod_cast (show 0 < q by omega)) (hD p)
      (fun _ _ => NNReal.coe_nonneg _) (independent (W p)) (hend p hp.le)

/-- The two-mark independent product inequality implies the bound for every endpoint coupling. -/
theorem wireDistance_endpointCoupling_of_product_bound (A B : Bool → J) (c x : J)
    {u v : ℝ} (ρ π : EndpointCoupling u v)
    (independent : ∀ q : ℕ, 2 ≤ q → ∀ W : TwoMarkedNode k J (Fin q) (Fin q),
      (F.value (W.place c x) : ℝ) ≤
      ∏ i, ∏ j, (F.value (W.place (A i) (B j)) : ℝ) ^ ρ.mass i j) :
    F.wireDistance c x ≤ π.cost (F.wireEndpointTable A B) := by
  rcases (F.wireDistance_nonneg (A false) (A true)).eq_or_lt with hzero | ht
  · have val (i j : J) : (F.value ((TwoMarkedNode.wire 2).place i j) : ℝ) = (2 : ℝ) ^ F.wireDistance i j := by
      rw [TwoMarkedNode.value_wire]
      exact F.value_wire_eq_rpow _ _ (by decide : 0 < 2)
    have h := normalized_endpoint_product_bound (N := F.wireEndpointTable A B) (D := 1)
      ρ (by norm_num : (0 : ℝ) < 2) (by norm_num) (fun _ _ => NNReal.coe_nonneg _)
      (independent 2 (by decide) (TwoMarkedNode.wire 2))
      (fun i j => by simp only [div_one, val, wireEndpointTable]; rfl)
    rw [div_one, val, F.endpoint_cost_eq_of_zero A B hzero.symm ρ π] at h
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h
  · apply le_of_dyadic_amplification
    intro a n hn
    have hq : 2 ≤ (2:ℕ)^n := (le_refl 2).trans
      (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hn)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      F.coupling_wire_power_bound hq A B c x ρ π ht (independent _ hq) a

/-- Equation (A.3). Every coupling of the endpoint choices bounds the
distance between the two fractional points. -/
theorem wireDistance_endpointCoupling (A B : Bool → J) (c x : J) {u v : ℝ}
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hc : @WireGeometry.AtFraction J F.wirePseudoMetric (A false) (A true) u c)
    (hx : @WireGeometry.AtFraction J F.wirePseudoMetric (B false) (B true) v x)
    (π : EndpointCoupling u v) :
    F.wireDistance c x ≤ π.cost (F.wireEndpointTable A B) := by
  apply F.wireDistance_endpointCoupling_of_product_bound A B c x (independentCoupling hu hv) π
  intro q _ W
  exact F.value_twoMarked_atFraction_le W.Basis (Fin q) (Fin q) W.coeff A B c x hu hv hc hx

/-- Pair the first endpoints and the second endpoints with equal interval parameter. -/
private def diagonalCoupling {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) : EndpointCoupling u u where
  mass i j := if i = j then (if i then u else 1-u) else 0
  nonneg i j := by cases i <;> cases j <;> simp [hu.1, hu.2]
  row₀ := by simp
  row₁ := by simp
  col₀ := by simp
  col₁ := by simp

/-- Lemma 2.2. Interpolating at the same fraction on two wire intervals
bounds the distance by the correspondingly weighted endpoint distances. -/
theorem fractionTransport :
    @WireGeometry.FractionTransport J F.wirePseudoMetric := by
  intro a b c d x y t ht₀ ht₁ hx hy
  let A (i : Bool) := if i then b else a
  let B (i : Bool) := if i then d else c
  have ht := And.intro ht₀ ht₁
  have e := F.wireDistance_endpointCoupling A B x y ht ht hx hy (diagonalCoupling ht)
  change F.wireDistance x y ≤ (1-t) * F.wireDistance a c + t * F.wireDistance b d
  simpa only [EndpointCoupling.cost, wireEndpointTable, A, B, diagonalCoupling,
    ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, zero_mul, add_zero] using e

end WireTensor.SpectralPoint

namespace WireGeometry

/-- The spectral transport inequality passes to every jointly realizable
finite configuration by cancellation of the realization's positive scale. -/
theorem realizable_fractionTransport {k X : Type*} [Field k] [PseudoMetricSpace X]
    (hX : RealizableConfigurations k X) : FractionTransport X :=
  fractionTransport_of_realizable (fun _ _ _ F => F.fractionTransport) hX

end WireGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.StarEmbedding
section
/-!
# Embedded old tensor classes

Adjoining the trivial center leg preserves parallel products and reflects
local restrictions. The old factors in a monomial of Theorem 2.4 can thus
be multiplied in the old party set, then embedded as one tensor class.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor.RestrictionClass

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]

/-- Embedding an old tensor induces a multiplicative map on restriction
classes which also preserves zero. -/
noncomputable def embedOldClass : RestrictionClass k J →*₀ RestrictionClass k (Option J) where
  toFun := Quotient.map embedOld fun _ _ h ↦ ⟨embedOld_restricts h.1, embedOld_restricts h.2⟩
  map_zero' := by
    change ofTensor (embedOld (diagonal (Fin 0))) = 0
    apply (ofTensor_eq_zero_iff _).2
    funext x
    simp [embedOld, diagonal]
  map_one' := by
    change ofTensor (embedOld unit) = ofTensor unit
    apply (ofTensor_eq_iff _ _).2
    let e (j : Option J) : (unit (k := k) (J := Option J)).Basis j ≃ (embedOld (unit.{u,v,0} (k := k) (J := J))).Basis j :=
      match j with
      | none => Equiv.refl _
      | some _ => Equiv.refl _
    exact restricts_of_reindex e (fun _ ↦ rfl)
  map_mul' a b := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    obtain ⟨U, rfl⟩ := ofTensor_surjective b
    exact (ofTensor_eq_iff _ _).2 (embedOld_product_mutual T U)

@[simp] theorem embedOldClass_ofTensor (T : Tensor.{u,v,0} k J) :
    embedOldClass (ofTensor T) = ofTensor (embedOld T) := rfl

/-- Embedding a trivial center leg preserves and reflects restriction. To
reflect a restriction, contract the demand with the unit covector and pull
it back to the singleton center basis of the supply. -/
@[simp] theorem embedOldClass_le_iff (x y : RestrictionClass k J) :
    embedOldClass x ≤ embedOldClass y ↔ x ≤ y := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  obtain ⟨U, rfl⟩ := ofTensor_surjective y
  change Restricts (embedOld U) (embedOld T) ↔ Restricts U T
  refine ⟨?_, embedOld_restricts⟩
  intro h
  obtain ⟨ξ, hξ⟩ := contractCenter_restricts h (fun _ ↦ 1)
  rw [contractCenter_embedOld_one] at hξ
  exact (restricts_contractCenter_embedOld U ξ).trans hξ

/-- Adjoining a trivial leg is faithful on tensor restriction classes. -/
theorem embedOldClass_injective : Function.Injective (embedOldClass (k := k) (J := J)) := by
  intro x y h
  exact le_antisymm ((embedOldClass_le_iff _ _).1 h.le) ((embedOldClass_le_iff _ _).1 h.ge)

/-- The concrete product indexed by `Fin n` represents the `n`-th power
in the semiring of restriction classes. -/
@[simp] theorem ofTensor_tensorPowerFin (n : ℕ) (T : Tensor.{u,v,0} k J) :
    ofTensor (tensorPowerFin n T) = ofTensor T ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    change ofTensor (tensorPowerFin 0 T) = ofTensor unit
    apply (ofTensor_eq_iff _ _).2
    apply restricts_of_reindex (fun j ↦ Equiv.ofUnique PUnit (Fin 0 → T.Basis j))
    intro x
    simp [tensorPowerFin, unit]
  | succ n ih =>
    rw [pow_succ', ← ih, ← ofTensor_tensorProduct]
    apply (ofTensor_eq_iff _ _).2
    apply restricts_of_reindex (fun j ↦ Fin.consEquiv (fun _ : Fin (n + 1) ↦ T.Basis j))
    intro x
    change (j : J) → T.Basis j × (Fin n → T.Basis j) at x
    change T.coeff (fun j ↦ (x j).1) * (∏ i, T.coeff (fun j ↦ (x j).2 i)) = _
    change _ = ∏ i, T.coeff (fun j ↦ Fin.cons (α := fun _ : Fin (n + 1) ↦ T.Basis j) (x j).1 (x j).2 i)
    rw [Fin.prod_univ_succ]
    simp

end WireTensor.RestrictionClass

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.TensorSpectralComparison
section
/-!
# Strict spectral comparison for tensor restrictions

Lemma 2.1 turns strict comparison at all spectral points into local linear
maps on every tensor power. The same number of copies of the supply tensor
works for every power. A flattening at a single party supplies the required
natural-valued rank on mutual-restriction classes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

open RestrictionClass

universe u v

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nontrivial J]

/-- One integer copy bound gives genuine local linear restrictions for all
powers, whenever all spectral points strictly prefer the supply tensor. -/
theorem tensor_strict_spectral_comparison
    {X Y : Tensor.{u,v,0} k J} (hY : Y.coeff ≠ 0)
    (h : ∀ F : SpectralPoint k J, F.value X < F.value Y) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ,
      Restricts (tensorProduct (diagonal (Fin K)) (tensorPowerFin m Y)) (tensorPowerFin m X) := by
  let a := Classical.choice (inferInstance : Nonempty J)
  let rank := flatteningRankHom (k := k) a
  let : CharZero (RestrictionClass k J) := rank.charZero
  have h' (F : RestrictionClass k J →+* ℝ) (hF : Monotone F) : F (ofTensor X) < F (ofTensor Y) :=
    h (toSpectralPoint F hF)
  obtain ⟨K, hK, hpow⟩ := Spectral.strict_spectral_comparison orderBounds rank (flatteningRankHom_monotone a)
    (fun hy => hY ((ofTensor_eq_zero_iff Y).mp hy)) h'
  refine ⟨K, hK, fun m => (ofTensor_le_iff _ _).mp ?_⟩
  simpa only [ofTensor_tensorProduct, ofTensor_diagonal_fin, ofTensor_tensorPowerFin] using hpow m

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ContractionClass
section
/-!
# Center contractions on restriction classes

The supremal contraction value descends to the extended-party restriction
classes. Its additivity evaluates the copy multiplicities on both sides of
the comparison in Theorem 2.4. Multiplication by an embedded old tensor
can also be evaluated, even with an arbitrary covector on the other factor.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open scoped NNReal

namespace WireTensor.SpectralPoint

open RestrictionClass

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J] (F : SpectralPoint k J)

/-- Real-valued supremal contraction on classes, preserving finite direct sums. -/
noncomputable def contractionClassValue : RestrictionClass k (Option J) →+ ℝ where
  toFun := Quotient.lift (fun T ↦ (F.contractionValue T : ℝ)) (fun _ _ h ↦
    congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) (le_antisymm (F.contractionValue_mono h.2)
      (F.contractionValue_mono h.1)))
  map_zero' := by
    change (F.contractionValue (diagonal (Fin 0)) : ℝ) = 0
    rw [F.contractionValue_zero]
    · rfl
    · funext x
      exact Fin.elim0 (x none)
  map_add' x y := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective x
    obtain ⟨U, rfl⟩ := ofTensor_surjective y
    change (F.contractionValue (directSum T U) : ℝ) = F.contractionValue T + F.contractionValue U
    rw [F.contractionValue_directSum, NNReal.coe_add]

@[simp] theorem contractionClassValue_ofTensor (T : Tensor.{u,v,0} k (Option J)) :
    F.contractionClassValue (ofTensor T) = (F.contractionValue T : ℝ) := rfl

theorem contractionClassValue_monotone : Monotone F.contractionClassValue := by
  intro x y h
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  obtain ⟨U, rfl⟩ := ofTensor_surjective y
  exact NNReal.coe_le_coe.mpr (F.contractionValue_mono ((ofTensor_le_iff T U).mp h))

@[simp] theorem contractionClassValue_one : F.contractionClassValue 1 = 1 := by
  change (F.contractionValue unit : ℝ) = 1
  rw [F.contractionValue_unit, NNReal.coe_one]

theorem contractionClassValue_nonneg (x : RestrictionClass k (Option J)) :
    0 ≤ F.contractionClassValue x := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  exact NNReal.coe_nonneg _

theorem one_le_contractionClassValue {x : RestrictionClass k (Option J)} (hx : x ≠ 0) :
    1 ≤ F.contractionClassValue x := by
  rw [← F.contractionClassValue_one]
  exact F.contractionClassValue_monotone (orderBounds.one_le hx)

/-- A natural-number copy factor gives that many times the single value. -/
@[simp] theorem contractionClassValue_copies (n : ℕ) (x : RestrictionClass k (Option J)) :
    F.contractionClassValue ((n : RestrictionClass k (Option J)) * x) = n * F.contractionClassValue x := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

/-- Evaluating a class with an embedded old factor leaves only the
contraction value of the remaining extended-party class. -/
theorem contractionClassValue_old_product (x : RestrictionClass k J) (y : RestrictionClass k (Option J)) :
    F.contractionClassValue (embedOldClass x * y) = ofSpectralPoint F x * F.contractionClassValue y := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  obtain ⟨U, rfl⟩ := ofTensor_surjective y
  rw [embedOldClass_ofTensor, ← ofTensor_tensorProduct, contractionClassValue_ofTensor,
    F.contractionValue_old_product, NNReal.coe_mul, contractionClassValue_ofTensor, ofSpectralPoint_ofTensor]

/-- A center leg of dimension one preserves the old spectral point on classes. -/
@[simp] theorem contractionClassValue_embedOldClass (x : RestrictionClass k J) :
    F.contractionClassValue (embedOldClass x) = ofSpectralPoint F x := by
  simpa only [mul_one, F.contractionClassValue_one] using F.contractionClassValue_old_product x 1

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SplitWires
section
/-!
# Contraction of a split pair of wires

In the first case of Theorem 2.4 of *VP and VNP differ over every field*,
the added party is the common endpoint of two bundles of binary wires.
Contracting with one covector gives a rectangular matrix on the old parties.
The identity covector on equal-size bundles recovers the old equality wire.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

namespace WireTensor

variable {k : Type u} {J : Type v} [CommSemiring k]

/-- Two wire bundles with a common new endpoint and outside endpoints `a` and `b`. -/
noncomputable def splitWires (a b : J) (I K : Type w) [Fintype I] [Fintype K] :
    Tensor k (Option J) :=
  tensorProduct (wire none (some a) I) (wire none (some b) K)

/-- The center keeps one independent index for each bundle. -/
def splitCenterEquiv (a b : J) (I K : Type w) [Fintype I] [Fintype K] :
    I × K ≃ (splitWires (k := k) a b I K).Basis none where
  toFun z := ((fun _ ↦ z.1, fun h ↦ nomatch h), (fun _ ↦ z.2, fun h ↦ nomatch h))
  invFun z := (z.1.1 rfl, z.2.1 rfl)
  left_inv _ := rfl
  right_inv z := by
    apply Prod.ext <;> apply Prod.ext <;> funext h
    all_goals first | rfl | cases h

/-- The old legs keep just the corresponding outside endpoint indices. -/
def splitLeafEquiv (a b : J) (I K : Type w) [Fintype I] [Fintype K] (j : J) :
    (j = a → I) × (j = b → K) ≃ (splitWires (k := k) a b I K).Basis (some j) where
  toFun z := (((fun h : some j = none ↦ nomatch h), fun h ↦ z.1 (Option.some.inj h)),
              ((fun h : some j = none ↦ nomatch h), fun h ↦ z.2 (Option.some.inj h)))
  invFun z := (fun h ↦ z.1.2 (congrArg some h), fun h ↦ z.2.2 (congrArg some h))
  left_inv _ := rfl
  right_inv z := by
    apply Prod.ext <;> apply Prod.ext <;> funext h
    all_goals first | rfl | cases h

/-- In endpoint bases a covector is a rectangular matrix of independent entries. -/
def splitMatrix (a b : J) (I K : Type w) [Fintype I] [Fintype K]
    (ξ : (splitWires (k := k) a b I K).Basis none → k) : Matrix I K k :=
  fun i j ↦ ξ (splitCenterEquiv a b I K (i, j))

/-- Exact readout of the matrix supplied by the center covector. -/
theorem contractCenter_splitWires_coeff (a b : J) (I K : Type w) [Fintype I] [Fintype K]
    (ξ : (splitWires (k := k) a b I K).Basis none → k)
    (x : (j : J) → (splitWires (k := k) a b I K).Basis (some j)) :
    (contractCenter (splitWires a b I K) ξ).coeff x =
      splitMatrix a b I K ξ ((x a).1.2 rfl) ((x b).2.2 rfl) := by
  classical
  let f (c : (splitWires (k := k) a b I K).Basis none) :=
    ξ c * (splitWires (k := k) a b I K).coeff (withCenter c x)
  change (∑ c, f c) = _
  rw [← (splitCenterEquiv (k := k) a b I K).sum_comp f, Fintype.sum_prod_type]
  change (∑ i : I, ∑ j : K, ξ (splitCenterEquiv a b I K (i, j)) *
    ((if i = (x a).1.2 rfl then 1 else 0) * if j = (x b).2.2 rfl then 1 else 0)) = _
  simp [mul_ite, splitMatrix]

/-- A tensor power of an equality wire is one wire whose index is the tuple
of the individual edge indices. -/
theorem wire_power_mutual [Fintype J] (a b : J) (I : Type w) [Fintype I] (n : ℕ) :
    Restricts (wire (k := k) a b (Fin n → I)) (tensorPowerFin n (wire a b I)) ∧
      Restricts (tensorPowerFin n (wire (k := k) a b I)) (wire a b (Fin n → I)) := by
  classical
  let e (j : J) : (Fin n → (j = a → I) × (j = b → I)) ≃
      (j = a → Fin n → I) × (j = b → Fin n → I) :=
    { toFun := fun z ↦ (fun h i ↦ (z i).1 h, fun h i ↦ (z i).2 h)
      invFun := fun z i ↦ (fun h ↦ z.1 h i, fun h ↦ z.2 h i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  apply restricts_of_reindex e
  intro x
  simp only [tensorPowerFin, wire, Fintype.prod_boole, funext_iff]
  split_ifs <;> first | rfl | contradiction

/-- The split monomial before regrouping the parallel binary factors. -/
noncomputable def binarySplit (a b : J) (u v : ℕ) : Tensor.{u,v,0} k (Option J) :=
  tensorProduct (tensorPowerFin u (wire none (some a) (Fin 2)))
    (tensorPowerFin v (wire none (some b) (Fin 2)))

/-- Regrouping powers of two binary wires into the two dyadic bundles. -/
theorem binary_splitWires_mutual [Fintype J] (a b : J) (u v : ℕ) :
    let M := binarySplit (k := k) a b u v
    let S := splitWires (k := k) a b (Fin (2 ^ u)) (Fin (2 ^ v))
    Restricts S M ∧ Restricts M S := by
  classical
  have bundle (j : J) (n : ℕ) :
      let W := wire (k := k) none (some j) (Fin (2 ^ n))
      let P := tensorPowerFin n (wire (k := k) none (some j) (Fin 2))
      Restricts W P ∧ Restricts P W := by
    let e : (Fin n → Fin 2) ≃ Fin (2 ^ n) := Fintype.equivOfCardEq (by simp)
    have h := wire_power_mutual (k := k) none (some j) (Fin 2) n
    exact ⟨(wire_restricts_of_embedding _ _ e.toEmbedding).trans h.1,
      h.2.trans (wire_restricts_of_embedding _ _ e.symm.toEmbedding)⟩
  exact ⟨(bundle a u).1.tensorProduct (bundle b v).1, (bundle a u).2.tensorProduct (bundle b v).2⟩

/-- Contraction gives exactly the matrix tensor after local basis changes at the leaves. -/
theorem splitWires_matrix_mutual [Fintype J] (a b : J) (I K : Type w) [Fintype I] [Fintype K]
    (ξ : (splitWires (k := k) a b I K).Basis none → k) :
    let T := contractCenter (splitWires a b I K) ξ
    let M := matrixTensor a b (splitMatrix a b I K ξ)
    Restricts T M ∧ Restricts M T := by
  apply restricts_of_reindex (splitLeafEquiv a b I K)
  intro x
  exact (contractCenter_splitWires_coeff a b I K ξ (fun j ↦ splitLeafEquiv a b I K j (x j))).symm

/-- Conversely every matrix on the two outside endpoints occurs as a center contraction. -/
theorem exists_splitWires_matrix [Fintype J] (a b : J) {I K : Type w} [Fintype I] [Fintype K]
    (M : Matrix I K k) :
    ∃ ξ, Restricts (contractCenter (splitWires a b I K) ξ) (matrixTensor a b M) ∧
      Restricts (matrixTensor a b M) (contractCenter (splitWires a b I K) ξ) := by
  let e := splitCenterEquiv (k := k) a b I K
  let ξ := fun c ↦ M (e.symm c).1 (e.symm c).2
  have hM : splitMatrix a b I K ξ = M := by
    ext i j
    change M (e.symm (e (i, j))).1 (e.symm (e (i, j))).2 = M i j
    rw [e.symm_apply_apply]
  exact ⟨ξ, by simpa only [hM] using splitWires_matrix_mutual a b I K ξ⟩

/-- Embedding an old wire preserves both endpoint bases and adds a trivial
factor at the center. This identifies old and enlarged wire values. -/
theorem embedOld_wire_mutual [Fintype J] (a b : J) (I : Type) [Fintype I] :
    Restricts (embedOld (wire (k := k) a b I)) (wire (some a) (some b) I) ∧
      Restricts (wire (k := k) (some a) (some b) I) (embedOld (wire a b I)) := by
  let e (j : Option J) :
      (wire (k := k) (some a) (some b) I).Basis j ≃ (embedOld (wire (k := k) a b I)).Basis j :=
    match j with
    | none =>
      { toFun := fun _ ↦ PUnit.unit
        invFun := fun _ ↦ ((fun h ↦ nomatch h), fun h ↦ nomatch h)
        left_inv := fun z ↦ by apply Prod.ext <;> funext h <;> cases h
        right_inv := fun _ ↦ rfl }
    | some j =>
      { toFun := fun z ↦ (fun h ↦ z.1 (congrArg some h), fun h ↦ z.2 (congrArg some h))
        invFun := fun z ↦ (fun h ↦ z.1 (Option.some.inj h), fun h ↦ z.2 (Option.some.inj h))
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  apply restricts_of_reindex e
  intro x
  rfl

section Field

variable {k : Type u} [Field k]

/-- Rank bound for the contraction matrix of the two dyadic bundles. -/
theorem rank_splitMatrix_le (a b : J) (u v : ℕ)
    (ξ : (splitWires (k := k) a b (Fin (2 ^ u)) (Fin (2 ^ v))).Basis none → k) :
    (splitMatrix a b (Fin (2 ^ u)) (Fin (2 ^ v)) ξ).rank ≤ 2 ^ min u v := by
  rcases le_total u v with h | h
  · rw [min_eq_left h]
    exact Matrix.rank_le_height _
  · rw [min_eq_right h]
    exact Matrix.rank_le_width _

namespace SpectralPoint

variable [Fintype J]
variable (F : SpectralPoint k J)

/-- An extension on all old tensors restricts to the original wire pseudometric
at every pair of old parties. -/
theorem wireDistance_extension (H : SpectralPoint k (Option J))
    (extendsOld : ∀ T, H.value (embedOld T) = F.value T) (a b : J) :
    H.wireDistance (some a) (some b) = F.wireDistance a b := by
  apply congrArg (fun z : NNReal ↦ Real.log (z : ℝ) / Real.log 2)
  exact (H.value_eq_of_mutual (embedOld_wire_mutual a b (Fin 2))).symm.trans (extendsOld _)

private theorem dyadic_wire_value (a b : J) (n : ℕ) :
    (F.value (wire a b (Fin (2 ^ n))) : ℝ) = (2 : ℝ) ^ ((n : ℝ) * F.wireDistance a b) := by
  rw [F.value_wire_eq_rpow a b (by positivity), Real.rpow_natCast_mul (by norm_num)]
  norm_cast

/-- The contracted value is bounded by the wire with the smaller dimension. -/
theorem value_splitWires_le_min (a b : J) (u v : ℕ)
    (ξ : (splitWires (k := k) a b (Fin (2 ^ u)) (Fin (2 ^ v))).Basis none → k) :
    (F.value (contractCenter (splitWires a b (Fin (2 ^ u)) (Fin (2 ^ v))) ξ) : ℝ) ≤
      (2 : ℝ) ^ ((min u v : ℕ) * F.wireDistance a b) := by
  let M := splitMatrix a b (Fin (2 ^ u)) (Fin (2 ^ v)) ξ
  have hm := (splitWires_matrix_mutual a b (Fin (2 ^ u)) (Fin (2 ^ v)) ξ).2
  rcases le_total u v with h | h
  · rw [min_eq_left h, ← F.dyadic_wire_value]
    exact_mod_cast F.monotone ((wire_restricts_matrixTensor_left a b M).trans hm)
  · rw [min_eq_right h, ← F.dyadic_wire_value]
    exact_mod_cast F.monotone ((wire_restricts_matrixTensor_right a b M).trans hm)

/-- Every joint center covector obeys the split target for arbitrary prescribed
nonnegative lengths whose sum equals the old wire distance. -/
theorem value_splitWires_le (a b : J) (u v : ℕ) {l₁ l₂ : ℝ}
    (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) (hs : l₁ + l₂ = F.wireDistance a b)
    (ξ : (splitWires (k := k) a b (Fin (2 ^ u)) (Fin (2 ^ v))).Basis none → k) :
    (F.value (contractCenter (splitWires a b (Fin (2 ^ u)) (Fin (2 ^ v))) ξ) : ℝ) ≤
      (2 : ℝ) ^ ((u : ℝ) * l₁ + (v : ℝ) * l₂) := by
  apply (F.value_splitWires_le_min a b u v ξ).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [← hs, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left u v) h₁)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right u v) h₂)

/-- With equal bundle widths the identity covector attains the split target. -/
theorem exists_splitWires_value_eq (a b : J) (n : ℕ) {l₁ l₂ : ℝ}
    (hs : l₁ + l₂ = F.wireDistance a b) :
    ∃ ξ, (F.value (contractCenter (splitWires a b (Fin (2 ^ n)) (Fin (2 ^ n))) ξ) : ℝ) =
      (2 : ℝ) ^ ((n : ℝ) * l₁ + (n : ℝ) * l₂) := by
  obtain ⟨ξ, h⟩ := exists_splitWires_matrix a b (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) k)
  rw [matrixTensor_one] at h
  rw [← mul_add, hs, ← F.dyadic_wire_value]
  exact ⟨ξ, congrArg (fun z : NNReal ↦ (z : ℝ)) (F.value_eq_of_mutual h)⟩

/-- The same bound for a monomial in the original binary wire generators times any
embedded old tensor. The covector can couple all binary indices. -/
theorem value_binarySplit_monomial_le (T : Tensor.{u,v,0} k J) (a b : J) (u v : ℕ) {l₁ l₂ : ℝ}
    (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) (hs : l₁ + l₂ = F.wireDistance a b)
    (ξ : (tensorProduct (embedOld T) (binarySplit a b u v)).Basis none → k) :
    (F.value (contractCenter (tensorProduct (embedOld T) (binarySplit a b u v)) ξ) : ℝ) ≤
      (F.value T : ℝ) * (2 : ℝ) ^ ((u : ℝ) * l₁ + (v : ℝ) * l₂) := by
  rw [contractCenter_old_product, F.value_tensorProduct, NNReal.coe_mul]
  apply mul_le_mul_of_nonneg_left _ (F.value T).coe_nonneg
  obtain ⟨η, hη⟩ := contractCenter_restricts (binary_splitWires_mutual (k := k) a b u v).1
    (fun y ↦ ξ (PUnit.unit, y))
  exact (NNReal.coe_le_coe.mpr (F.monotone hη)).trans (F.value_splitWires_le a b u v h₁ h₂ hs η)

/-- Equal multiplicities attain the monomial target, with the embedded old factor
passing through the contraction. -/
theorem exists_binarySplit_monomial_eq (T : Tensor.{u,v,0} k J) (a b : J) (n : ℕ) {l₁ l₂ : ℝ}
    (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) (hs : l₁ + l₂ = F.wireDistance a b) :
    ∃ ξ, (F.value (contractCenter (tensorProduct (embedOld T) (binarySplit a b n n)) ξ) : ℝ) =
      (F.value T : ℝ) * (2 : ℝ) ^ ((n : ℝ) * l₁ + (n : ℝ) * l₂) := by
  obtain ⟨η, hη⟩ := F.exists_splitWires_value_eq a b n hs
  obtain ⟨ξ, hξ⟩ := contractCenter_restricts (binary_splitWires_mutual (k := k) a b n n).2 η
  refine ⟨fun y ↦ ξ y.2, le_antisymm (F.value_binarySplit_monomial_le T a b n n h₁ h₂ hs _) ?_⟩
  rw [contractCenter_old_product, F.value_tensorProduct, NNReal.coe_mul, ← hη]
  exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (F.monotone hξ)) (F.value T).coe_nonneg

/-- The upper bound holds for the supremum of all joint contractions. -/
theorem contractionValue_binarySplit_monomial_le [Nonempty J]
    (T : Tensor.{u,v,0} k J) (a b : J) (u v : ℕ) {l₁ l₂ : ℝ}
    (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) (hs : l₁ + l₂ = F.wireDistance a b) :
    (F.contractionValue (tensorProduct (embedOld T) (binarySplit a b u v)) : ℝ) ≤
      (F.value T : ℝ) * (2 : ℝ) ^ ((u : ℝ) * l₁ + (v : ℝ) * l₂) := by
  apply (F.isLUB_contractionValue _).2
  rintro _ ⟨ξ, rfl⟩
  exact F.value_binarySplit_monomial_le T a b u v h₁ h₂ hs ξ

/-- The supremum for equal multiplicities is the target itself. -/
theorem contractionValue_binarySplit_monomial_eq [Nonempty J]
    (T : Tensor.{u,v,0} k J) (a b : J) (n : ℕ) {l₁ l₂ : ℝ}
    (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) (hs : l₁ + l₂ = F.wireDistance a b) :
    (F.contractionValue (tensorProduct (embedOld T) (binarySplit a b n n)) : ℝ) =
      (F.value T : ℝ) * (2 : ℝ) ^ ((n : ℝ) * l₁ + (n : ℝ) * l₂) := by
  apply le_antisymm (F.contractionValue_binarySplit_monomial_le T a b n n h₁ h₂ hs)
  obtain ⟨ξ, hξ⟩ := F.exists_binarySplit_monomial_eq T a b n h₁ h₂ hs
  rw [← hξ]
  exact NNReal.coe_le_coe.mpr (F.value_le_contractionValue _ ξ)

end SpectralPoint

namespace RestrictionClass

variable [Fintype J]

/-- On restriction classes the two bundles are the corresponding monomial
in the two added generators. -/
@[simp] theorem ofTensor_binarySplit (a b : J) (u v : ℕ) :
    ofTensor (binarySplit (k := k) a b u v) =
      (ofTensor (wire none (some a) (Fin 2))) ^ u * (ofTensor (wire none (some b) (Fin 2))) ^ v := by
  simp only [binarySplit, ofTensor_tensorProduct, ofTensor_tensorPowerFin]

end RestrictionClass

end Field

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.TensorExtensionMatching
section
/-!
# Prescribing added tensor values while extending the entire old spectrum

For the two cases of Theorem 2.4, the finite set of required generators
consists of the added star or the two added wires. The generator family
also contains every nonzero old restriction class. Multiplication folds
the old factors into one class before the contraction estimates are used.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open Filter Topology
namespace WireTensor.SpectralPoint

open RestrictionClass
variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]
variable (F : SpectralPoint k J)

/-- The contraction estimates for a finite family of added tensors imply
that one spectral point matches their prescribed values and extends the
original point on all old tensors. -/
theorem exists_extension_matching_of_rank {E : Type*} [Fintype E] [Nonempty E]
    (rank : RestrictionClass k (Option J) →+* ℕ) (hrank : Monotone rank)
    (extra : E → RestrictionClass k (Option J)) (cost : E → ℝ)
    (hExtra : ∀ i, extra i ≠ 0) (hcost : ∀ i, 0 < cost i)
    (upper : ∀ (x : RestrictionClass k J) (n : E → ℕ),
      F.contractionClassValue (embedOldClass x * ∏ i, extra i ^ n i) ≤
        ofSpectralPoint F x * ∏ i, cost i ^ n i)
    (balanced : ∀ (x : RestrictionClass k J) (e : ℕ), 0 < e →
      Tendsto (fun m : ℕ ↦ F.contractionClassValue ((embedOldClass x * ∏ i, extra i ^ e) ^ m)
        ^ (m : ℝ)⁻¹) atTop (𝓝 (ofSpectralPoint F x * ∏ i, cost i ^ e))) :
    ∃ H : SpectralPoint k (Option J), (∀ T, H.value (embedOld T) = F.value T) ∧
      ∀ i, ofSpectralPoint H (extra i) = cost i := by
  classical
  let : CharZero (RestrictionClass k (Option J)) := rank.charZero
  let Old := {x : RestrictionClass k J // x ≠ 0}
  let old : Old → RestrictionClass k J := Subtype.val
  let emb := (embedOldClass (k := k) (J := J)).toMonoidHom
  let eval := (ofSpectralPoint F).toMonoidHom
  let G : Old ⊕ E → RestrictionClass k (Option J) := Sum.elim (emb ∘ old) extra
  let target : Old ⊕ E → ℝ := Sum.elim (eval ∘ old) cost
  let required : Finset (Old ⊕ E) := Finset.univ.image Sum.inr
  have hG : ∀ i, G i ≠ 0 := by
    rintro (i | i)
    · change embedOldClass i.val ≠ 0
      exact fun h ↦ i.property (embedOldClass_injective (h.trans (map_zero _).symm))
    · exact hExtra i
  have ht : ∀ i, 0 < target i := by
    rintro (i | i)
    · have h := ofSpectralPoint_monotone F (orderBounds.one_le i.property)
      rw [map_one] at h
      exact zero_lt_one.trans_le h
    · exact hcost i
  have hmonomial (d : (Old ⊕ E) →₀ ℕ) :
      F.contractionClassValue (d.prod fun i n ↦ G i ^ n) ≤ d.prod fun i n ↦ target i ^ n := by
    dsimp only [G, target]
    rw [Spectral.fold_generatorMonomial emb old extra, Spectral.fold_generatorMonomial eval old cost]
    exact upper (∏ j ∈ d.support.toLeft, old j ^ d (.inl j)) (fun i ↦ d (.inr i))
  have hbalanced (s : Finset (Old ⊕ E)) (hs : required ⊆ s) (e : ℕ) (he : 0 < e) :
      Tendsto (fun m : ℕ ↦ F.contractionClassValue ((∏ i : s, G i ^ e) ^ m) ^ (m : ℝ)⁻¹)
        atTop (𝓝 (∏ i : s, target i ^ e)) := by
    have hall (i : E) : Sum.inr i ∈ s := hs (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hGfold := (Finset.prod_coe_sort s (fun i ↦ G i ^ e)).trans
      (Spectral.fold_generatorBalanced emb old extra s e hall)
    have htargetfold := (Finset.prod_coe_sort s (fun i ↦ target i ^ e)).trans
      (Spectral.fold_generatorBalanced eval old cost s e hall)
    rw [hGfold, htargetfold]
    exact balanced _ e he
  obtain ⟨H, hH, hmatch⟩ := Spectral.exists_matching_spectral_point orderBounds rank hrank G hG
    target ht required (Finset.univ_nonempty.image _) F.contractionClassValue
    F.contractionClassValue_monotone F.contractionClassValue_nonneg (fun x y ↦ (map_add _ x y).le)
    F.contractionClassValue_copies hmonomial hbalanced
  refine ⟨toSpectralPoint H hH, ?_, fun i ↦ ?_⟩
  · intro T
    apply NNReal.coe_injective
    change H (embedOldClass (ofTensor T)) = ofSpectralPoint F (ofTensor T)
    by_cases hz : ofTensor T = 0
    · rw [hz, map_zero, map_zero, map_zero]
    · exact hmatch (.inl ⟨ofTensor T, hz⟩)
  · obtain ⟨T, hT⟩ := ofTensor_surjective (extra i)
    rw [← hT, ofSpectralPoint_ofTensor, coe_toSpectralPoint_value, hT]
    exact hmatch (.inr i)

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SplitWireExtension
section
/-!
# Prescribing both distances to a new party

For the two new generators of Theorem 2.4(1), the contraction supremum of
any monomial is at most its prescribed value. Equal exponents on the two
new generators give equality at every power.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor.SpectralPoint

open RestrictionClass Filter
open scoped Topology

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]
variable (F : SpectralPoint k J)

private noncomputable def splitWireClass (a b : J) (i : Bool) : RestrictionClass k (Option J) :=
  ofTensor (wire none (some (if i then b else a)) (Fin 2))

private noncomputable def splitWireTarget (l₁ l₂ : ℝ) (i : Bool) : ℝ :=
  (2 : ℝ) ^ (if i then l₂ else l₁)

private theorem splitWireTarget_mul (l₁ l₂ : ℝ) (u v : ℕ) :
    splitWireTarget l₁ l₂ false ^ u * splitWireTarget l₁ l₂ true ^ v =
      (2 : ℝ) ^ ((u : ℝ) * l₁ + (v : ℝ) * l₂) := by
  simp only [splitWireTarget, Bool.false_eq_true, ↓reduceIte]
  rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
    ← Real.rpow_add (by norm_num)]
  congr 1
  ring

private theorem splitClass_upper (a b : J) {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (hs : l₁ + l₂ = F.wireDistance a b) (x : RestrictionClass k J) (u v : ℕ) :
    F.contractionClassValue (embedOldClass x * (splitWireClass a b false ^ u *
        splitWireClass a b true ^ v)) ≤
      ofSpectralPoint F x * (splitWireTarget l₁ l₂ false ^ u * splitWireTarget l₁ l₂ true ^ v) := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  simp only [splitWireClass, Bool.false_eq_true, ↓reduceIte, ← ofTensor_binarySplit,
    embedOldClass_ofTensor, ← ofTensor_tensorProduct, F.contractionClassValue_ofTensor,
    ofSpectralPoint_ofTensor, splitWireTarget_mul]
  exact F.contractionValue_binarySplit_monomial_le T a b u v h₁ h₂ hs

private theorem splitClass_balanced (a b : J) {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (hs : l₁ + l₂ = F.wireDistance a b) (x : RestrictionClass k J) (e : ℕ) :
    F.contractionClassValue (embedOldClass x * (splitWireClass a b false ^ e *
        splitWireClass a b true ^ e)) =
      ofSpectralPoint F x * (splitWireTarget l₁ l₂ false ^ e * splitWireTarget l₁ l₂ true ^ e) := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  simp only [splitWireClass, Bool.false_eq_true, ↓reduceIte, ← ofTensor_binarySplit,
    embedOldClass_ofTensor, ← ofTensor_tensorProduct, F.contractionClassValue_ofTensor,
    ofSpectralPoint_ofTensor, splitWireTarget_mul]
  exact F.contractionValue_binarySplit_monomial_eq T a b e h₁ h₂ hs

private theorem splitClass_power (a b : J) {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (hs : l₁ + l₂ = F.wireDistance a b) (x : RestrictionClass k J) (e m : ℕ) :
    F.contractionClassValue ((embedOldClass x * (splitWireClass a b false ^ e *
        splitWireClass a b true ^ e)) ^ m) =
      (ofSpectralPoint F x * (splitWireTarget l₁ l₂ false ^ e * splitWireTarget l₁ l₂ true ^ e)) ^ m := by
  simpa only [mul_pow, ← pow_mul, map_pow] using
    F.splitClass_balanced a b h₁ h₂ hs (x ^ m) (e * m)

private theorem splitWireClass_ne_zero (a b : J) (i : Bool) :
    splitWireClass (k := k) a b i ≠ 0 := by
  let W := wire (k := k) none (some (if i then b else a)) (Fin 2)
  change ofTensor W ≠ 0
  intro hz
  have he := congrFun ((ofTensor_eq_zero_iff _).mp hz) (fun _ ↦ (fun _ ↦ 0, fun _ ↦ 0))
  have h : W.coeff (fun _ ↦ (fun _ ↦ 0, fun _ ↦ 0)) ≠ 0 := by simp [W, wire]
  exact h he

private theorem splitClass_upper_prod (a b : J) {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (hs : l₁ + l₂ = F.wireDistance a b) (x : RestrictionClass k J) (n : Bool → ℕ) :
    F.contractionClassValue (embedOldClass x * ∏ i, splitWireClass a b i ^ n i) ≤
      ofSpectralPoint F x * ∏ i, splitWireTarget l₁ l₂ i ^ n i := by
  simp only [Fintype.prod_bool]
  rw [mul_comm (splitWireClass a b true ^ _), mul_comm (splitWireTarget l₁ l₂ true ^ _)]
  exact F.splitClass_upper a b h₁ h₂ hs x (n false) (n true)

private theorem splitClass_limit (a b : J) {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (hs : l₁ + l₂ = F.wireDistance a b) (x : RestrictionClass k J) (e : ℕ) :
    Tendsto (fun m : ℕ ↦
      F.contractionClassValue ((embedOldClass x * ∏ i, splitWireClass a b i ^ e) ^ m) ^ (m : ℝ)⁻¹)
      atTop (𝓝 (ofSpectralPoint F x * ∏ i, splitWireTarget l₁ l₂ i ^ e)) := by
  simp only [Fintype.prod_bool]
  rw [mul_comm (splitWireClass a b true ^ _), mul_comm (splitWireTarget l₁ l₂ true ^ _)]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  rw [F.splitClass_power a b h₁ h₂ hs x e m]
  symm
  apply Real.pow_rpow_inv_natCast _ hm.ne'
  have hx : 0 ≤ ofSpectralPoint F x := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective x
    exact NNReal.coe_nonneg _
  exact mul_nonneg hx (mul_nonneg (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
    (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _))

/-- A spectral value prescribed as a power of two fixes the corresponding wire distance. -/
private theorem wireDistance_eq_of_target {J' : Type*} [Fintype J'] (H : SpectralPoint k J')
    (i j : J') (l : ℝ) (h : (H.value (wire i j (Fin 2)) : ℝ) = (2 : ℝ) ^ l) :
    H.wireDistance i j = l := by
  change Real.log (H.value (wire i j (Fin 2))) / Real.log 2 = l
  rw [h, Real.log_rpow (by norm_num), mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']

omit [Nonempty J] in
/-- Theorem 2.4(1). An added party can realize prescribed nonnegative portions of
the old wire distance while preserving the value of every old tensor. -/
theorem exists_split_extension (a b : J) {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (hs : l₁ + l₂ = F.wireDistance a b) :
    ∃ H : SpectralPoint k (Option J), (∀ T, H.value (embedOld T) = F.value T) ∧
      H.wireDistance (some a) none = l₁ ∧ H.wireDistance none (some b) = l₂ := by
  let : Nonempty J := ⟨a⟩
  obtain ⟨H, hold, hmatch⟩ := F.exists_extension_matching_of_rank
    (flatteningRankHom (k := k) (none : Option J)) (flatteningRankHom_monotone _)
    (splitWireClass a b) (splitWireTarget l₁ l₂) (splitWireClass_ne_zero a b)
    (fun _ ↦ Real.rpow_pos_of_pos (by norm_num) _) (F.splitClass_upper_prod a b h₁ h₂ hs)
    (fun x e _ ↦ F.splitClass_limit a b h₁ h₂ hs x e)
  refine ⟨H, hold, ?_, wireDistance_eq_of_target H _ _ _ (hmatch true)⟩
  rw [H.wireDistance_comm]
  exact wireDistance_eq_of_target H _ _ _ (hmatch false)

omit [Nonempty J] in
/-- The fractional-point form of exact extension, used when adjoining points
for the geodesic completion in Corollary 2.5. -/
theorem exists_fraction_extension (a b : J) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ H : SpectralPoint k (Option J), (∀ T, H.value (embedOld T) = F.value T) ∧
      @WireGeometry.AtFraction (Option J) H.wirePseudoMetric (some a) (some b) t none := by
  have hd := F.wireDistance_nonneg a b
  obtain ⟨H, hold, hleft, hright⟩ := F.exists_split_extension a b
    (mul_nonneg ht hd) (mul_nonneg (sub_nonneg.mpr ht') hd) (by ring)
  refine ⟨H, hold, ?_⟩
  change H.wireDistance (some a) none = t * H.wireDistance (some a) (some b) ∧
    H.wireDistance none (some b) = (1 - t) * H.wireDistance (some a) (some b)
  rw [F.wireDistance_extension H hold]
  exact ⟨hleft, hright⟩

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMTapeSuccessorRecord
section


/-!
# Prepending a five-word successor record

The record fields are words 3 through 7 of the successor message. To
prepend them in increasing order, the machine visits them in decreasing
order. For each word it reverses the bits onto a scratch stack, then pops
them back to both the source and the record.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorFields

/-- Ports used to prepend successor words three through seven to the saved record while
restoring the word stacks. -/
inductive RecordPort where
  | tmp | record | word (i : Fin 8)
  deriving DecidableEq, Fintype

inductive CopyPort where
  | src | tmp | dst
  deriving DecidableEq

inductive CopyState where
  | read | save (b : Bool) | restore | putSource (b : Bool) | putRecord (b : Bool) | done
  deriving DecidableEq, Fintype

def copyCode : StackCode CopyPort CopyState
  | .read => .pop .src fun b => b.elim .restore .save
  | .save b => .push .tmp b .read
  | .restore => .pop .tmp fun b => b.elim .done .putSource
  | .putSource b => .push .src b (.putRecord b)
  | .putRecord b => .push .dst b .restore
  | .done => .halt true

private def frame (x tmp dst : List Bool) : Stacks CopyPort
  | .src => x
  | .tmp => tmp
  | .dst => dst

private theorem update_frame (x tmp dst bits : List Bool) (k : CopyPort) :
    Function.update (frame x tmp dst) k bits = match k with
      | .src => frame bits tmp dst
      | .tmp => frame x bits dst
      | .dst => frame x tmp bits := by
  cases k <;> funext j <;> cases j <;> rfl

local macro "copy_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [frame, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
    Option.elim_some, Option.elim_none, update_frame])

private theorem read_runs_record_aux (x tmp dst : List Bool) :
    StackRuns copyCode (2*x.length+1) .read (frame x tmp dst)
      .restore (frame [] (x.reverse ++ tmp) dst) := by
  induction x generalizing tmp with
  | nil => copy_step; exact .nil ..
  | cons b x ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    copy_step
    copy_step
    exact ih (b :: tmp)

private theorem restore_runs (x tmp dst : List Bool) :
    StackRuns copyCode (3*tmp.length+1) .restore (frame x tmp dst)
      .done (frame (tmp.reverse ++ x) [] (tmp.reverse ++ dst)) := by
  induction tmp generalizing x dst with
  | nil => copy_step; exact .nil ..
  | cons b tmp ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    copy_step
    copy_step
    copy_step
    exact ih (b :: x) (b :: dst)

private theorem copy_runs (x dst : List Bool) :
    StackRuns copyCode (5*x.length+2) .read (frame x [] dst) .done (frame x [] (x ++ dst)) := by
  have h := read_runs_record_aux x [] dst
  rw [List.append_nil] at h
  have h' := restore_runs [] x.reverse dst
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h'
  rw [show 5*x.length+2 = (2*x.length+1) + (3*x.length+1) by omega]
  exact h.trans h'

def normal : CopyState → Bool
  | .done => true
  | _ => false

def copyPorts {K : Type} (src dst tmp : K) : CopyPort → K
  | .src => src
  | .tmp => tmp
  | .dst => dst

/-- Prepend the contents of one bit stack to another, preserving their order
and restoring the source. The temporary stack must start empty. -/
def prependCopy {K : Type} (src dst tmp : K) : FiniteRoutine K :=
  FiniteRoutine.ofStackCode copyCode (copyPorts src dst tmp) .read normal

/-- Each bit costs two instructions to save it and three to restore and copy it.
The two empty pops finish the scans. Only the destination changes. -/
theorem prependCopy_runs {K : Type} [DecidableEq K] (src dst tmp : K)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) (s : Stacks K) (ht : s tmp = []) :
    (prependCopy src dst tmp).Runs (5 * (s src).length + 2) s
      (Function.update s dst (s src ++ s dst)) := by
  have inj : Function.Injective (copyPorts src dst tmp) := by
    intro i j h
    cases i <;> cases j <;> simp_all [copyPorts]
  apply FiniteRoutine.runs_ofStackCode_framed inj (normal := normal) rfl rfl
    (fun q h => by cases q <;> first | rfl | contradiction) (copy_runs (s src) (s dst))
  · intro i
    cases i <;> first | rfl | exact ht
  · intro i
    cases i <;> simp [copyPorts, frame, hsd, hdt.symm, ht]
  · intro i h
    exact Function.update_of_ne (Ne.symm (h .dst)) ..

def copyField {K : Type} (ports : RecordPort → K) (i : Fin 8) : FiniteRoutine K :=
  prependCopy (ports (.word i)) (ports .record) (ports .tmp)

private theorem copyField_runs {K : Type} [DecidableEq K] {ports : RecordPort → K}
    (hp : Function.Injective ports) (i : Fin 8) (s : Stacks K) (ht : s (ports .tmp) = []) :
    (copyField ports i).Runs (5*(s (ports (.word i))).length+2) s
      (Function.update s (ports .record) (s (ports (.word i)) ++ s (ports .record))) :=
  prependCopy_runs _ _ _ (hp.ne (by simp)) (hp.ne (by simp)) (hp.ne (by simp)) s ht

/-- A fixed routine for the record payload, independent of the word width. -/
def appendRecord {K : Type} (ports : RecordPort → K) : FiniteRoutine K :=
  ((((copyField ports 7).followedBy (copyField ports 6)).followedBy (copyField ports 5)).followedBy
    (copyField ports 4)).followedBy (copyField ports 3)

/-- Each word costs two empty pops and five instructions per bit. All
source and scratch stacks return to their initial contents. -/
theorem appendRecord_runs {K : Type} [DecidableEq K] {ports : RecordPort → K}
    (hp : Function.Injective ports) (s : Stacks K) {w : ℕ} (ht : s (ports .tmp) = [])
    (hlen : ∀ i : Fin 8, 3 ≤ i.val → (s (ports (.word i))).length = w) :
    (appendRecord ports).Runs (25*w+10) s (Function.update s (ports .record)
      (s (ports (.word 3)) ++ s (ports (.word 4)) ++ s (ports (.word 5)) ++ s (ports (.word 6))
        ++ s (ports (.word 7)) ++ s (ports .record))) := by
  let state (bits : List Bool) := Function.update s (ports .record) bits
  let word (i : Fin 8) := s (ports (.word i))
  have step (i : Fin 8) (hi : 3 ≤ i.val) (bits : List Bool) :
      (copyField ports i).Runs (5*w+2) (state bits) (state (word i ++ bits)) := by
    have ht' : state bits (ports .tmp) = [] := by simp [state, hp.eq_iff, ht]
    have hi' : state bits (ports (.word i)) = word i := by
      simp [state, word, hp.eq_iff]
    simpa only [hi', word, hlen i hi, state, Function.update_self, Function.update_idem] using
      copyField_runs hp i (state bits) ht'
  have h7 := step 7 (by decide) (s (ports .record))
  have h6 := FiniteRoutine.Runs.followedBy h7 (step 6 (by decide) _)
  have h5 := FiniteRoutine.Runs.followedBy h6 (step 5 (by decide) _)
  have h4 := FiniteRoutine.Runs.followedBy h5 (step 4 (by decide) _)
  have h3 := FiniteRoutine.Runs.followedBy h4 (step 3 (by decide) _)
  rw [show 25*w+10 = (5*w+2)+(5*w+2)+(5*w+2)+(5*w+2)+(5*w+2) by omega]
  simpa only [appendRecord, state, word, Function.update_eq_self, List.append_assoc] using h3

end RAMTape.SuccessorFields

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0134
section


-- SOURCE OAI.Computability.VPVNP.ParseOracleFlags
section
/-!
# A fixed flag table for the integer label coefficient oracle

In §8.1 each coefficient of `Bₓ` counts ordered parses with the requested leaves
and production multiplicities. The same incidence clauses and the same two columns
of event tags work for every word `x` and every nominated exponent vector.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

open OrderedParse HardnessCNF
open scoped Classical

variable {V H α : Type*} {D m k : ℕ}

/-- One unit of multiplicity for a tag, or zero for an absent tag. -/
noncomputable def tagUnit (tag : Option α) : α →₀ ℕ :=
  tag.elim 0 (fun a ↦ Finsupp.single a 1)

/-- Count occurrences by scanning the selected coordinates of a single tag column. -/
noncomputable def tallyFlags (tags : Fin k → Option α) (flags : Fin k → Bool) : α →₀ ℕ :=
  ∑ i, if flags i then tagUnit (tags i) else 0

/-- At each coordinate the tally is the number of selected flags carrying that tag. -/
theorem tallyFlags_apply [DecidableEq α] (tags : Fin k → Option α) (flags : Fin k → Bool) (a : α) :
    tallyFlags tags flags a = (Finset.univ.filter fun i ↦ flags i = true ∧ tags i = some a).card := by
  rw [tallyFlags, Finsupp.finsetSum_apply, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases flags i <;> cases tags i <;> simp [tagUnit, Finsupp.single_apply]

/-- Production label of an event in the finite rectangular table. A binary event
outside the degree or split range has no label. -/
def ParseEvent.grammarLabel? (D : ℕ) (event : ParseEvent V H) : Option (GrammarLabel V H D) :=
  match event.production with
  | .inl v => some (.inl (event.state, v))
  | .inr (b, i, j) =>
    if hd : event.layer < D then
      if hb : b < event.layer then some (.inr ⟨⟨event.layer, hd⟩, event.state, ⟨b, hb⟩, i, j⟩)
      else none
    else none

/-- The fixed advice used for the flag count. The two tag columns depend only on
the candidate event. The clauses additionally fix the root layer and state. -/
structure ParseOracleMetadata (V H : Type*) (D k : ℕ) where
  /-- The fixed CNF constraints on candidate event flags used to check parse incidence. -/
  clauses : CNF k
  /-- The optional terminal-variable tag counted when the flag at this address is selected. -/
  terminal : Fin k → Option V
  /-- The optional grammar production label counted when the flag at this address is selected. -/
  label : Fin k → Option (GrammarLabel V H D)

/-- Incidence plus the two queried multiplicities. No auxiliary Boolean witnesses
are introduced by the two counts. -/
def ParseOracleMetadata.Accepts (M : ParseOracleMetadata V H D k) (input : V →₀ ℕ)
    (e : GrammarLabel V H D →₀ ℕ) (flags : Fin k → Bool) : Prop :=
  Satisfies M.clauses flags ∧ tallyFlags M.terminal flags = input ∧ tallyFlags M.label flags = e

/-- Enumerate candidate events and attach their terminal and production tags, with incidence
clauses rooted at offset zero, layer `d` and state `h`. -/
noncomputable def parseOracleMetadata (V H : Type*) [Fintype V] [Fintype H] (D : ℕ)
    (d : Fin D) (h : H) : ParseOracleMetadata V H D (Fintype.card (EventCode V H D)) where
  clauses := incidenceCNF (EventCode.enumerate V H D) 0 d.val h
  terminal i := (EventCode.enumerate V H D i).leafVariable?
  label i := (EventCode.enumerate V H D i).grammarLabel? D

private theorem sum_terminal_events {t : ℕ} (p : OrderedParse V H t) (l : ℕ) (h : H) :
    ∑ e ∈ p.events l h, tagUnit e.leafVariable? = (p.leaves.map fun v ↦ Finsupp.single v 1).sum := by
  induction p generalizing l h with
  | leaf v => simp [events, rootEvent, leaves, ParseEvent.leafVariable?, tagUnit]
  | node b i j left right ih₁ ih₂ =>
    rw [events, Finset.sum_insert (rootEvent_notMem_children b i j left right l h),
      Finset.sum_union (disjoint_childEvents b i j left right l), ih₁, ih₂]
    simp [rootEvent, leaves, ParseEvent.leafVariable?, tagUnit]

private theorem sum_label_events {t : ℕ} (p : OrderedParse V H t) (hd : t < D) (l : ℕ) (h : H) :
    ∑ e ∈ p.events l h, tagUnit (e.grammarLabel? D) = histogram ⟨t, hd⟩ h p := by
  induction p generalizing l h with
  | leaf v => simp [events, rootEvent, histogram, ParseEvent.grammarLabel?, tagUnit]
  | @node t b i j left right ih₁ ih₂ =>
    rw [events, Finset.sum_insert (rootEvent_notMem_children b i j left right l h),
      Finset.sum_union (disjoint_childEvents b i j left right l), histogram]
    rw [ih₁ (leftDegree ⟨t+1, hd⟩ b).isLt, ih₂ (rightDegree ⟨t+1, hd⟩ b).isLt]
    simp [rootEvent, ParseEvent.grammarLabel?, tagUnit, hd, b.isLt, leftDegree, rightDegree,
      add_assoc]

variable [Fintype V] [Fintype H]

private theorem tally_enumerate (tags : ParseEvent V H → Option α)
    (z : Fin (Fintype.card (EventCode V H D)) → Bool) :
    tallyFlags (fun i ↦ tags (EventCode.enumerate V H D i)) z =
      ∑ e ∈ EventCode.selected V H D z, tagUnit (tags e) := by
  rw [EventCode.selected, Finset.sum_image (EventCode.enumerate_injective V H D).injOn,
    Finset.sum_filter]
  rfl

private theorem tally_satisfying (d : Fin D) (h : H)
    (z : {z // Satisfies (incidenceCNF (EventCode.enumerate V H D) 0 d.val h) z}) :
    let p := EventCode.satisfyingEquiv V H D d h z
    let M := parseOracleMetadata V H D d h
    tallyFlags M.terminal z.val = (p.leaves.map fun v ↦ Finsupp.single v 1).sum ∧
      tallyFlags M.label z.val = histogram d h p := by
  dsimp only [parseOracleMetadata]
  rw [tally_enumerate, tally_enumerate, ← EventCode.events_satisfyingEquiv V H D d h z]
  exact ⟨sum_terminal_events _ _ _, sum_label_events _ d.isLt _ _⟩

/-- The integer coefficient equals the count of passing flag words, with one such
word for each matching ordered parse. The metadata are fixed independently of both
arguments of the oracle, `x` and `e`. -/
theorem coeff_labelQuery_eq_flagCount (d : Fin D) (h : H) (x : Fin m → Bool)
    (e : GrammarLabel (Fin m × Bool) H D →₀ ℕ) :
    (labelQuery d h x).coeff e =
      ((Finset.univ.filter ((parseOracleMetadata (Fin m × Bool) H D d h).Accepts
        (pairedExponent x) e)).card : ℤ) := by
  let V := Fin m × Bool
  let E := EventCode.satisfyingEquiv V H D d h
  let M := parseOracleMetadata V H D d h
  have hcheck (z : {z // Satisfies M.clauses z}) : M.Accepts (pairedExponent x) e z.val ↔
      ((E z).leaves : Multiset V) = (List.ofFn (fun i ↦ (i, x i)) : Multiset V) ∧
        histogram d h (E z) = e := by
    obtain ⟨ht, hl⟩ := tally_satisfying d h z
    change (Satisfies M.clauses z.val ∧ tallyFlags M.terminal z.val = pairedExponent x ∧
      tallyFlags M.label z.val = e) ↔ _
    rw [ht, hl, pairedExponent, terminalExponents_eq_query_iff]
    exact and_iff_right z.property
  let : DecidableEq (GrammarLabel (Fin m × Bool) H D →₀ ℕ) := fun a b => Classical.propDecidable (a = b)
  rw [coeff_labelQuery_eq_card]
  congr 1
  symm
  refine Finset.card_bij
    (fun z hz ↦ E ⟨z, (Finset.mem_filter.mp hz).2.1⟩) ?_ ?_ ?_
  · intro z hz
    have ha := (Finset.mem_filter.mp hz).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcheck ⟨z, ha.1⟩).mp ha⟩
  · intro z _ w _ heq
    exact congrArg Subtype.val (E.injective heq)
  · intro p hp
    let z := E.symm p
    have hpass : M.Accepts (pairedExponent x) e z.val := by
      apply (hcheck z).mpr
      simpa [z] using (Finset.mem_filter.mp hp).2
    exact ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpass⟩, E.apply_symm_apply p⟩

end ParseGrammar

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralMidpointTower
section
/-!
# The countable union of finite spectral midpoint extensions

For Corollary 2.5, retain the original parties and index the new parties by
their creation times. A pair is scheduled at arbitrarily late stages, so a
stage at which both parties already exist adds their midpoint. Old distances
are preserved at every subsequent stage. Every finite list therefore has
its full distance matrix in one finite spectrum.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u

private def TowerStage (J : Type) : ℕ → Type
  | 0 => J
  | n + 1 => Option (TowerStage J n)

@[instance_reducible] private def stageFintype {J : Type} [Fintype J] : (n : ℕ) → Fintype (TowerStage J n)
  | 0 => inferInstanceAs (Fintype J)
  | n + 1 => @instFintypeOption _ (stageFintype n)

private theorem stageNontrivial {J : Type} [Nontrivial J] : (n : ℕ) → Nontrivial (TowerStage J n)
  | 0 => inferInstanceAs (Nontrivial J)
  | n + 1 => by
    let : Nontrivial (TowerStage J n) := stageNontrivial n
    exact inferInstanceAs (Nontrivial (Option (TowerStage J n)))

attribute [local instance] stageFintype stageNontrivial

variable {J : Type}

/-- A party named by its creation time first exists at the next stage. -/
private def birth : J ⊕ ℕ → ℕ
  | .inl _ => 0
  | .inr m => m + 1

open scoped Classical in
private noncomputable def representative [Inhabited J] : (n : ℕ) → J ⊕ ℕ → TowerStage J n
  | 0, x => x.elim (fun j : J ↦ j) (fun _ ↦ (default : J))
  | n + 1, x => if x = Sum.inr n then none else some (representative n x)

private theorem representative_old [Inhabited J] {x : J ⊕ ℕ} {n : ℕ} (hx : birth x ≤ n) :
    representative (n + 1) x = some (representative n x) := by
  have hne : x ≠ Sum.inr n := by rintro rfl; simp [birth] at hx
  simp [representative, hne]
  rfl

private theorem representative_new [Inhabited J] (n : ℕ) :
    representative (J := J) (n + 1) (.inr n) = none := by
  simp [representative]
  rfl

/-- The left unpairing coordinate encodes the pair and the right coordinate
can be chosen arbitrarily large. -/
private def scheduled [Encodable J] [Inhabited J] (n : ℕ) : (J ⊕ ℕ) × (J ⊕ ℕ) :=
  (Encodable.decode (α := (J ⊕ ℕ) × (J ⊕ ℕ)) n.unpair.1).getD (.inl default, .inl default)

private theorem scheduled_late [Encodable J] [Inhabited J] (x y : J ⊕ ℕ) :
    ∃ n, birth x ≤ n ∧ birth y ≤ n ∧ scheduled n = (x, y) := by
  let m := max (birth x) (birth y)
  let n := Nat.pair (Encodable.encode (x,y)) m
  exact ⟨n, (le_max_left _ _).trans (Nat.right_le_pair _ m),
    (le_max_right _ _).trans (Nat.right_le_pair _ m), by simp [scheduled, n]⟩

variable {k : Type u} [Field k] [Fintype J] [Inhabited J] [Encodable J]

private noncomputable def extendAt {A : Type} [Fintype A] (G : SpectralPoint k A) (a b : A) :
    SpectralPoint k (Option A) :=
  (G.exists_split_extension a b (div_nonneg (G.wireDistance_nonneg _ _) (by norm_num))
    (div_nonneg (G.wireDistance_nonneg _ _) (by norm_num)) (add_halves _)).choose

private theorem extendAt_spec {A : Type} [Fintype A] (G : SpectralPoint k A) (a b : A) :
    (∀ T, (extendAt G a b).value (embedOld T) = G.value T) ∧
    (extendAt G a b).wireDistance (some a) none = G.wireDistance a b / 2 ∧
    (extendAt G a b).wireDistance none (some b) = G.wireDistance a b / 2 :=
  (G.exists_split_extension a b (div_nonneg (G.wireDistance_nonneg _ _) (by norm_num))
    (div_nonneg (G.wireDistance_nonneg _ _) (by norm_num)) (add_halves _)).choose_spec

private noncomputable def stagePoint (F : SpectralPoint k J) :
    (n : ℕ) → SpectralPoint k (TowerStage J n)
  | 0 => F
  | n + 1 => extendAt (stagePoint F n) (representative n (scheduled n).1) (representative n (scheduled n).2)

private noncomputable def stageDist (F : SpectralPoint k J) (n : ℕ) (x y : J ⊕ ℕ) : ℝ :=
  (stagePoint F n).wireDistance (representative n x) (representative n y)

private theorem stageDist_stable (F : SpectralPoint k J) (n : ℕ) (x y : J ⊕ ℕ)
    (hx : birth x ≤ n) (hy : birth y ≤ n) : stageDist F (n+1) x y = stageDist F n x y := by
  simp only [stageDist, representative_old hx, representative_old hy]
  exact (stagePoint F n).wireDistance_extension _ (extendAt_spec _ _ _).1 _ _

private theorem stage_midpoint (F : SpectralPoint k J) (x y : J ⊕ ℕ) :
    ∃ n, birth x ≤ n ∧ birth y ≤ n ∧
      stageDist F (n+1) x (.inr n) = stageDist F n x y / 2 ∧
      stageDist F (n+1) (.inr n) y = stageDist F n x y / 2 := by
  obtain ⟨n, hx, hy, hpair⟩ := scheduled_late x y
  refine ⟨n, hx, hy, ?_⟩
  simp only [stageDist, representative_old hx, representative_old hy, representative_new, stagePoint, hpair]
  exact (extendAt_spec _ _ _).2

end WireTensor


namespace WireTensor.SpectralPoint

universe u

attribute [local instance] stageFintype stageNontrivial

open VPVNP.SpectralGeometry VPVNP.WireGeometry

variable {k : Type u} [Field k] {J : Type} [Fintype J] [Nontrivial J]

/-- The finite spectral pseudometric extends to a countable pseudometric
space with a midpoint for each pair. Each finite configuration of the new
space occurs, with scale one, in a finite spectral point. -/
theorem exists_midpoint_tower (F : SpectralPoint k J) :
    ∃ M : PseudoMetricSpace (J ⊕ ℕ),
      (∀ a b : J, @dist (J ⊕ ℕ) M.toDist (.inl a) (.inl b) = F.wireDistance a b) ∧
      @RealizableConfigurations k _ _ M ∧ ∀ a b, ∃ z, @AtFraction _ M a b (1 / 2) z := by
  classical
  let : Encodable J := Fintype.toEncodable J
  let : Inhabited J := Classical.inhabited_of_nonempty inferInstance
  let M := unionPseudoMetric birth (stageDist F) (stageDist_stable F)
    (fun n _ ↦ (stagePoint F n).wireDistance_self _)
    (fun n _ _ ↦ (stagePoint F n).wireDistance_comm _ _)
    (fun n _ _ _ ↦ (stagePoint F n).wireDistance_triangle _ _ _)
  refine ⟨M, fun _ _ ↦ rfl, ?_, ?_⟩
  · intro m f
    obtain ⟨n, _, hn⟩ := unionDist_finite_stage (stageDist_stable F) f
    exact ⟨{ Parties := TowerStage J n, spectrum := stagePoint F n, scale := 1,
             scale_pos := zero_lt_one, label := fun i ↦ representative n (f i),
             distances := fun i j ↦ (hn i j).trans (one_mul _).symm }⟩
  · intro x y
    obtain ⟨n, hx, hy, hl, hr⟩ := stage_midpoint F x y
    refine ⟨.inr n, ?_⟩
    have hn : birth (J := J) (.inr n) ≤ n + 1 := le_rfl
    change unionDist birth (stageDist F) x (.inr n) = (1 / 2) * unionDist birth (stageDist F) x y ∧
      unionDist birth (stageDist F) (.inr n) y = (1 - 1 / 2) * unionDist birth (stageDist F) x y
    rw [unionDist_eq_stage (stageDist_stable F) hx hy,
      unionDist_eq_stage (stageDist_stable F) (Nat.le_succ_of_le hx) hn,
      unionDist_eq_stage (stageDist_stable F) hn (Nat.le_succ_of_le hy), hl, hr]
    constructor <;> ring

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MotifBase
section
/-!
# Fixed base identities for wire motifs

In Theorem 6.1, a finite supply grid beats each demand grid point at every
spectral point. The supply witness may depend on the spectral point.
Taking the direct sum of the supply grid and applying strict comparison
yields one copy bound for all powers. Distributing the powers yields actual
ordinary sums of local maps. Each summand is indexed by one copy and an
ordered list of grid points, with widths added edge by edge.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifBase

open WireTensor WireTensor.RestrictionClass

universe u v
variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nontrivial J]
variable {D S : Type} [Fintype D] [Fintype S] {W Z : Type*} [Fintype W] [Finite Z]

/-- The ordinary tensor of binary equality wires with a given integer width profile. -/
noncomputable abbrev binaryWires {k : Type u} [CommSemiring k] {E : Type} [Fintype E]
    (a b : E → J) (width : E → ℕ) :
    Tensor.{u,v,0} k J := wireNetwork a b (fun e ↦ Fin (2 ^ width e))

/-- The supply widths of a selector are the totals of the selected grid profiles. -/
def payload {h : ℕ} (w : W → S → ℕ) (σ : Fin h → W) (e : S) : ℕ := ∑ i, w (σ i) e

/-- The base identity (6.2) before grouping repeated copies by payload. -/
def BaseIdentity (k : Type u) [CommSemiring k] {J : Type v} [Fintype J]
    (a b : D → J) (c d : S → J) (z : D → ℕ) (w : W → S → ℕ) (K h : ℕ) : Prop :=
  let X := binaryWires (k := k) a b (fun e ↦ h * z e)
  let T (σ : Fin K × (Fin h → W)) := binaryWires (k := k) c d (payload w σ.2)
  ∃ L : ∀ σ j, X.Basis j → (T σ).Basis j → k, X.coeff = ∑ σ, applyLocal (L σ) (T σ).coeff

/-- The supply profile in the strict width comparison can vary with the spectral point. -/
def StrictAtSpectrum (k : Type u) [Field k] {J : Type v} [Fintype J]
    (a b : D → J) (c d : S → J) (z : D → ℕ) (w : W → S → ℕ) : Prop :=
  ∀ F : SpectralPoint k J, ∃ i : W,
    (∑ e, (z e : ℝ) * F.wireDistance (a e) (b e)) <
      ∑ e, (w i e : ℝ) * F.wireDistance (c e) (d e)

private theorem selector_expansion {A : Type*} [CommSemiring A] (y : W → A) (K h : ℕ) :
    (K : A) * (∑ i, y i) ^ h =
      ∑ σ : Fin K × (Fin h → W), ∏ j, y (σ.2 j) := by
  rw [Fintype.sum_pow, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem copy_bound (a b : D → J) (c d : S → J) (z : D → ℕ) (w : W → S → ℕ)
    (hs : StrictAtSpectrum k a b c d z w) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ h : ℕ,
      binaryNetworkClass (k := k) a b z ^ h ≤
        (K : RestrictionClass k J) * (∑ i, binaryNetworkClass c d (w i)) ^ h := by
  classical
  let a₀ := Classical.choice (inferInstance : Nonempty J)
  let rank := flatteningRankHom (k := k) a₀
  let : CharZero (RestrictionClass k J) := rank.charZero
  let X := binaryNetworkClass (k := k) a b z
  let Y : RestrictionClass k J := ∑ i, binaryNetworkClass c d (w i)
  have comp (f : RestrictionClass k J →+* ℝ) (hf : Monotone f) : f X < f Y := by
    let F := toSpectralPoint f hf
    obtain ⟨i, hi⟩ := hs F
    have h₁ : f X < f (binaryNetworkClass c d (w i)) := by
      change (F.value (binaryWires a b z) : ℝ) < (F.value (binaryWires c d (w i)) : ℝ)
      rw [F.value_binary_wireNetwork, F.value_binary_wireNetwork]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hi
    change _ < f (∑ j, binaryNetworkClass c d (w j))
    rw [map_sum]
    exact h₁.trans_le (Finset.single_le_sum
      (fun j _ ↦ by simpa using hf (orderBounds.zero_le (binaryNetworkClass c d (w j))))
      (Finset.mem_univ i))
  have hy : Y ≠ 0 := by
    intro hY
    let F := flatteningPoint (k := k) a₀
    have hm := ofSpectralPoint_monotone F
    have hx := comp (ofSpectralPoint F) hm
    rw [hY, map_zero] at hx
    exact hx.not_ge (by simpa using hm (orderBounds.zero_le X))
  exact Spectral.strict_spectral_comparison orderBounds rank (flatteningRankHom_monotone a₀) hy comp

private theorem baseIdentity_of_bound (a b : D → J) (c d : S → J) (z : D → ℕ) (w : W → S → ℕ)
    {K h : ℕ} (bound : binaryNetworkClass (k := k) a b z ^ h ≤
      (K : RestrictionClass k J) * (∑ i, binaryNetworkClass c d (w i)) ^ h) :
    BaseIdentity k a b c d z w K h := by
  classical
  apply ordinary_sum_of_class_le
  change binaryNetworkClass (k := k) a b (fun e ↦ h * z e) ≤
    ∑ σ : Fin K × (Fin h → W), binaryNetworkClass c d (payload w σ.2)
  rw [binaryNetworkClass_pow]
  rw [selector_expansion] at bound
  have term (σ : Fin K × (Fin h → W)) :
      binaryNetworkClass (k := k) c d (payload w σ.2) =
        ∏ j, binaryNetworkClass c d (w (σ.2 j)) :=
    binaryNetworkClass_sum c d Finset.univ (fun j ↦ w (σ.2 j))
  simp_rw [term]
  exact bound

private theorem cast_mono {n m : ℕ} (h : n ≤ m) :
    (n : RestrictionClass k J) ≤ (m : RestrictionClass k J) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa only [Nat.cast_add, add_zero] using
    orderBounds.add_mono (le_refl (n : RestrictionClass k J)) (orderBounds.zero_le (r : _))

/-- A single copy count gives base identities for every demand profile in a
finite grid and every power, over the specified field. -/
theorem uniform_base_identity (a b : D → J) (c d : S → J) (z : Z → D → ℕ) (w : W → S → ℕ)
    (hs : ∀ j, StrictAtSpectrum k a b c d (z j) w) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ j h, BaseIdentity k a b c d (z j) w K h := by
  classical
  let := Fintype.ofFinite Z
  choose K _ hbound using fun j ↦ copy_bound a b c d (z j) w (hs j)
  let N := (∑ j, K j) + 1
  refine ⟨N, Nat.le_add_left _ _, fun j h ↦ baseIdentity_of_bound _ _ _ _ _ _ ?_⟩
  have hj : K j ≤ N := (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (K i))
    (Finset.mem_univ j)).trans (Nat.le_succ _)
  apply (hbound j h).trans
  simpa only [mul_comm] using
    orderBounds.mul_mono ((∑ i, binaryNetworkClass (k := k) c d (w i)) ^ h) (cast_mono hj)

open MotifGrid

variable {p : D → ℝ} {q : S → ℝ} {H R : ℝ}

/-- The weighted comparison (6.1) gives a simultaneous base identity on the
integer width grid at every positive denominator multiple. -/
theorem connected_grid_base_identity (G : StrictGrids p q H R) (a b : D → J)
    (P : MotifSelector.Supply J S) (hq : ∀ e, 0 < q e)
    (hcomp : ∀ F : SpectralPoint k J, distanceEnergy p (fun i ↦ F.wireDistance (a i) (b i)) ≤
      H * distanceEnergy q (fun i ↦ F.wireDistance (P.src i) (P.dst i)))
    {t : ℕ} (ht : 0 < t) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (z : G.demands) h, BaseIdentity k a b P.src P.dst
      (G.demandWidths t z) (G.supplyWidths t) K h := by
  apply uniform_base_identity
  intro z F
  exact G.integer_strict ht z _ _ (fun e ↦ F.wireDistance_nonneg _ _)
    (F.connected_distanceEnergy_pos P.src P.dst P.color_eq_of_connected q hq) (hcomp F)

/-- Choosing the denominator multiple before the tensor power makes the
selector fraction as small as prescribed. The same base identity works for
all rounded demand profiles and bounds the norm of every selector's payload. -/
theorem exists_base_block (G : StrictGrids p q H R) (a b : D → J)
    (P : MotifSelector.Supply J S) (hq : ∀ e, 0 < q e)
    (hcomp : ∀ F : SpectralPoint k J, distanceEnergy p (fun i ↦ F.wireDistance (a i) (b i)) ≤
      H * distanceEnergy q (fun i ↦ F.wireDistance (P.src i) (P.dst i)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (t h K : ℕ), 0 < t ∧ 0 < h ∧ 1 ≤ K ∧
      (MotifWidths.selectorBits K G.supplies.card h : ℝ) / (h * (t * G.denominator) : ℝ) < δ ∧
      (∀ z : G.demands, BaseIdentity k a b P.src P.dst
        (G.demandWidths t z) (G.supplyWidths t) K h) ∧
      ∀ σ : Fin h → G.supplies, widthNorm q (fun e ↦ (payload (G.supplyWidths t) σ e : ℝ)) ≤
        (h * (t * G.denominator) : ℕ) * R := by
  classical
  have atScale (t : ℕ) : ∃ K : ℕ, 1 ≤ K ∧ (0 < t → ∀ (z : G.demands) h,
      BaseIdentity k a b P.src P.dst (G.demandWidths t z) (G.supplyWidths t) K h) := by
    by_cases ht : 0 < t
    · obtain ⟨K, hK, hbase⟩ := connected_grid_base_identity G a b P hq hcomp ht
      exact ⟨K, hK, fun _ ↦ hbase⟩
    · exact ⟨1, le_rfl, fun h ↦ (ht h).elim⟩
  choose K hK hbase using atScale
  obtain ⟨t, h, ht, hh, hover⟩ := MotifWidths.exists_selector_block G.denominator
    G.supplies.card G.denominator_pos K hδ
  exact ⟨t, h, K t, ht, hh, hK t, hover, fun z ↦ hbase t ht z h,
    MotifWidths.base_payload_bound G hq t h⟩

end MotifBase

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.EvaluatorIndexChoice
section
/-!
# A binary machine choice below an input bound

The evaluator guesses a basis index after each linear step. It also makes a
final choice below the prime-field residue. This finite-control routine consumes
the little-endian bits of the bound and guesses one bit for each. Comparing
successive, more significant bits requires only one bit of state. A successful
choice writes the guessed bits in big-endian order onto the output stack.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Evaluator.IndexChoice

open RAMTape

/-- Finite control for a bounded binary guess. It retains the comparison with the bound as it
reads and writes successive bits. -/
inductive Phase where
  | read (less : Bool)
  | guess (less boundBit : Bool)
  | write (less guessBit : Bool)
  | finish (less : Bool)
  deriving DecidableEq, Fintype

def nextLess (less guessBit boundBit : Bool) : Bool :=
  if guessBit = boundBit then less else boundBit

/-- Each bit takes a pop, a two-way choice and a push. A final pop and
comparison either return to the continuation or halt in rejection. -/
def guessBelow {K : Type*} (bound dest : K) : Routine K Phase where
  entry := .read false
  code
    | .read less => .pop bound fun b ↦ some (b.elim (.finish less) (.guess less))
    | .guess less b => .choose (some (.write (nextLess less false b) false))
        (some (.write (nextLess less true b) true))
    | .write less b => .push dest b (some (.read less))
    | .finish true => .goto none
    | .finish false => .halt false

def below (less : Bool) (guess bound : List Bool) : Prop :=
  TapeWord.value guess < TapeWord.value bound ∨
    (TapeWord.value guess = TapeWord.value bound ∧ less = true)

private instance (less : Bool) (guess bound : List Bool) : Decidable (below less guess bound) :=
  inferInstanceAs (Decidable (_ ∨ _))

private theorem below_cons (less a b : Bool) (x y : List Bool) :
    below less (a :: x) (b :: y) ↔ below (nextLess less a b) x y := by
  cases less <;> cases a <;> cases b <;> simp [below, nextLess, TapeWord.value] <;> omega

variable {K : Type*} [DecidableEq K] (bound dest : K) (hne : bound ≠ dest)

/-- Replace the exhausted bound by the empty stack and prepend the guessed
bits, high bit first, to the destination. -/
def written (s : Stacks K) (bits : List Bool) : Stacks K :=
  Function.update (Function.update s bound []) dest (bits.reverse ++ s dest)

include hne in
private theorem written_step (s : Stacks K) (tail bits : List Bool) (b : Bool) :
    written bound dest (Function.update (Function.update s bound tail) dest (b :: s dest)) bits =
      written bound dest s (b :: bits) := by
  funext k
  by_cases hd : k = dest
  · subst k
    simp [written, List.append_assoc]
  · by_cases hb : k = bound
    · subst k
      simp [written, Function.update_of_ne hne]
    · simp [written, Function.update_of_ne, hd, hb]

include hne in
private theorem count_read (fuel : ℕ) (c : ℕ → Stacks K → ℕ) (less : Bool)
    (bs : List Bool) (s : Stacks K) (hs : s bound = bs) :
    (guessBelow bound dest).countFrom c (fuel + (3 * bs.length + 2)) (some (.read less)) s =
      ∑ f : Fin bs.length → Bool,
        if below less (List.ofFn f) bs then c fuel (written bound dest s (List.ofFn f)) else 0 := by
  induction bs generalizing less s with
  | nil =>
    have hup : Function.update s bound [] = s := by rw [← hs, Function.update_eq_self]
    cases less <;> simp [Routine.countFrom, guessBelow, hs, below, written, TapeWord.value, hup]
  | cons b bs ih =>
    let s' := Function.update s bound bs
    let out (a : Bool) := Function.update s' dest (a :: s dest)
    have hsrc (a) : out a bound = bs := by simp [out, s', Function.update_of_ne hne]
    have step (r : ℕ) :
        (guessBelow bound dest).countFrom c (r+3) (some (.read less)) s =
          (guessBelow bound dest).countFrom c r (some (.read (nextLess less false b))) (out false) +
          (guessBelow bound dest).countFrom c r (some (.read (nextLess less true b))) (out true) := by
      simp only [Routine.countFrom, guessBelow, hs, List.head?_cons, List.tail_cons, Option.elim_some]
      simp only [out, s', Function.update_of_ne hne.symm]
    rw [show fuel + (3 * (b :: bs).length + 2) = (fuel + (3 * bs.length + 2)) + 3 by
      simp only [List.length_cons]; omega, step, ih _ (out false) (hsrc false),
      ih _ (out true) (hsrc true)]
    let test (f : Fin (bs.length + 1) → Bool) :=
      if below less (List.ofFn f) (b :: bs) then c fuel (written bound dest s (List.ofFn f)) else 0
    change _ = ∑ f, test f
    rw [← (Fin.consEquiv (fun _ : Fin (bs.length + 1) ↦ Bool)).sum_comp test,
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simp only [Fin.consEquiv_apply, test, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, below_cons,
      out, s', written_step bound dest hne]

include hne in
/-- The continuation runs once per legal binary representation, at exactly
the same remaining fuel on all successful branches. -/
theorem count_guessBelow (c : ℕ → Stacks K → ℕ) (fuel : ℕ) (s : Stacks K) :
    (guessBelow bound dest).count c (fuel + (3 * (s bound).length + 2)) s =
      ∑ f : Fin (s bound).length → Bool,
        if TapeWord.value (List.ofFn f) < TapeWord.value (s bound) then
          c fuel (written bound dest s (List.ofFn f)) else 0 := by
  simpa only [Routine.count, guessBelow, below, Bool.false_eq_true, and_false, or_false] using
    count_read bound dest hne fuel c false (s bound) s rfl

include hne in
/-- With a bound encoded as one word, the integer count is the sum over the
legal index type. There are no duplicate representations or modulo aliases. -/
theorem count_guessBelow_fin {w : ℕ} (n : BurstRAM.Word w) (s : Stacks K)
    (hs : s bound = BurstRAM.wordBits n) (c : ℕ → Stacks K → ℕ) (fuel : ℕ) :
    (guessBelow bound dest).count c (fuel + (3*w + 2)) s =
      ∑ i : Fin n.val, c fuel (written bound dest s
        (BurstRAM.wordBits (Fin.castLE n.isLt.le i : BurstRAM.Word w))) := by
  classical
  let g (bs : List Bool) := if TapeWord.value bs < TapeWord.value (s bound) then
    c fuel (written bound dest s bs) else 0
  have hl : (s bound).length = w := hs ▸ BurstRAM.length_wordBits n
  have hr : ∀ m l : ℕ, m = l → (∑ x : Fin m → Bool, g (List.ofFn x)) =
      ∑ x : Fin l → Bool, g (List.ofFn x) := fun m _ h ↦ h ▸ rfl
  conv_lhs => rw [← hl, count_guessBelow bound dest hne]
  change (∑ x : Fin (s bound).length → Bool, g (List.ofFn x)) = _
  rw [hr _ _ hl, ← (RAMSerialization.wordBits w).sum_comp (fun x ↦ g (List.ofFn x))]
  dsimp only [g]
  rw [hs, TapeWord.value_wordBits]
  change (∑ i : BurstRAM.Word w, if TapeWord.value (BurstRAM.wordBits i) < n.val then
    c fuel (written bound dest s (BurstRAM.wordBits i)) else 0) = _
  rw [show (∑ i : BurstRAM.Word w, if TapeWord.value (BurstRAM.wordBits i) < n.val then
      c fuel (written bound dest s (BurstRAM.wordBits i)) else 0) =
    ∑ i : {i : BurstRAM.Word w // i.val < n.val}, c fuel (written bound dest s (BurstRAM.wordBits i.val)) by
      simp only [TapeWord.value_wordBits, ← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) _]
  let e : Fin n.val ≃ {i : BurstRAM.Word w // i.val < n.val} :=
    { toFun := fun i ↦ ⟨Fin.castLE n.isLt.le i, i.isLt⟩
      invFun := fun i ↦ ⟨i.val.val, i.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (e.sum_comp (fun i ↦ c fuel (written bound dest s (BurstRAM.wordBits i.val)))).symm

include hne in
/-- Returning with one successful leaf per legal final guess realizes the
representative of the prime-field residue as an integer path count. -/
theorem count_final_residue {w : ℕ} (n : BurstRAM.Word w) (s : Stacks K)
    (hs : s bound = BurstRAM.wordBits n) (fuel : ℕ) :
    (guessBelow bound dest).count (fun _ _ ↦ 1) (fuel + (3*w + 2)) s = n.val := by
  rw [count_guessBelow_fin bound dest hne n s hs]
  simp

include hne in
private theorem allStops_read (c : ℕ → Stacks K → Prop) (fuel : ℕ) (less : Bool)
    (bs : List Bool) (s : Stacks K) (hs : s bound = bs)
    (hc : ∀ xs : List Bool, xs.length = bs.length → below less xs bs →
      c fuel (written bound dest s xs)) :
    (guessBelow bound dest).AllStopsFrom c (fuel+(3*bs.length+2)) (some (.read less)) s := by
  induction bs generalizing less s with
  | nil =>
    have hup : Function.update s bound [] = s := by rw [← hs, Function.update_eq_self]
    cases less with
    | false => simp [Routine.AllStopsFrom, guessBelow, hs]
    | true =>
      have hv := hc [] rfl (by simp [below])
      simpa [Routine.AllStopsFrom, guessBelow, hs, written, hup] using hv
  | cons b bs ih =>
    let rest := Function.update s bound bs
    let out (a : Bool) := Function.update rest dest (a :: s dest)
    have hsrc (a) : out a bound = bs := by simp [out, rest, Function.update_of_ne hne]
    have recur (a : Bool) := ih (nextLess less a b) (out a) (hsrc a) (by
      intro xs hx hv
      simpa only [out, rest, written_step bound dest hne] using
        hc (a :: xs) (by simp [hx]) ((below_cons ..).mpr hv))
    rw [show fuel+(3*(b::bs).length+2) = (fuel+(3*bs.length+2))+3 by simp; omega]
    have step (r : ℕ) :
        (guessBelow bound dest).AllStopsFrom c (r+3) (some (.read less)) s ↔
        (guessBelow bound dest).AllStopsFrom c r (some (.read (nextLess less false b))) (out false) ∧
        (guessBelow bound dest).AllStopsFrom c r (some (.read (nextLess less true b))) (out true) := by
      simp only [Routine.AllStopsFrom, guessBelow, hs, List.head?_cons, List.tail_cons, Option.elim_some,
        out, rest, Function.update_of_ne hne.symm]
    exact (step _).mpr ⟨recur false, recur true⟩

include hne in
/-- Every nonrejecting branch returns a legal ordinal with the same residual
clock, while every illegal choice has already halted. -/
theorem allStops_guessBelow {w : ℕ} (n : BurstRAM.Word w) (s : Stacks K)
    (hs : s bound = BurstRAM.wordBits n) (c : ℕ → Stacks K → Prop) (fuel : ℕ)
    (hc : ∀ i : Fin n.val, c fuel (written bound dest s
      (BurstRAM.wordBits (Fin.castLE n.isLt.le i : BurstRAM.Word w)))) :
    (guessBelow bound dest).AllStops c (fuel+(3*w+2)) s := by
  have h := allStops_read bound dest hne c fuel false (BurstRAM.wordBits n) s hs (by
    intro xs hx hv
    rw [BurstRAM.length_wordBits] at hx
    have hh : TapeWord.value xs < n.val := by simpa [below, TapeWord.value_wordBits] using hv
    let i : Fin n.val := ⟨TapeWord.value xs, hh⟩
    have same : BurstRAM.wordBits (Fin.castLE n.isLt.le i : BurstRAM.Word w) = xs :=
      TapeWord.eq_of_length_value (by simp [hx]) (by simp [i, TapeWord.value_wordBits])
    simpa only [same] using hc i)
  simpa only [Routine.AllStops, guessBelow, BurstRAM.length_wordBits] using h

include hne in
private theorem stops_read (b : Bool) (bs : List Bool) (s : Stacks K)
    (hs : s bound = bs) (less : Bool) :
    StopsWithin ((guessBelow bound dest).close b) (3*bs.length+3) (some (.read less)) s := by
  induction bs generalizing s less with
  | nil => cases less <;> simp [StopsWithin, guessBelow, Routine.close, hs]
  | cons d ds ih =>
    let rest := Function.update s bound ds
    let out (a : Bool) := Function.update rest dest (a :: rest dest)
    have hsrc (a) : out a bound = ds := by simp [out, rest, Function.update_of_ne hne]
    have step (t : ℕ) : StopsWithin ((guessBelow bound dest).close b) (t+3) (some (.read less)) s ↔
        StopsWithin ((guessBelow bound dest).close b) t (some (.read (nextLess less false d))) (out false) ∧
        StopsWithin ((guessBelow bound dest).close b) t (some (.read (nextLess less true d))) (out true) := by
      simp only [StopsWithin, Routine.close, guessBelow, hs, List.head?_cons, List.tail_cons,
        Option.elim_some, out, rest]
    rw [show 3*(d::ds).length+3 = (3*ds.length+3)+3 by simp; omega, step]
    exact ⟨ih _ (hsrc false) _, ih _ (hsrc true) _⟩

include hne in
/-- Even illegal index guesses halt within the same linear instruction clock. -/
theorem guessBelow_stops (b : Bool) (s : Stacks K) :
    StopsWithin ((guessBelow bound dest).close b) (3*(s bound).length+3)
      (some (guessBelow bound dest).entry) s :=
  stops_read bound dest hne b (s bound) s rfl false

include hne in
/-- Close the returning routine as an accepting machine: its actual binary
branch tree has exactly the specified number of accepting leaves. -/
theorem final_residue_paths {w : ℕ} (n : BurstRAM.Word w) (s : Stacks K)
    (hs : s bound = BurstRAM.wordBits n) :
    stackPaths ((guessBelow bound dest).close true) (3*w+3)
      (some (guessBelow bound dest).entry) s = n.val := by
  rw [Routine.stackPaths_close]
  change (guessBelow bound dest).count _ _ s = _
  rw [show 3*w+3 = 1+(3*w+2) by omega,
    count_guessBelow_fin bound dest hne n s hs]
  simp

end Evaluator.IndexChoice

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.EvaluatorMatrixStep
section
/-!
# Streaming one matrix-index path of the finite algebra evaluator

A linear step chooses its next basis index once, reads that single matrix
entry, and multiplies the running weight. The routines before and after the
choice are deterministic. The count formula allows their costs to depend on
the index and passes the exact remaining fuel to the next matrix step.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Evaluator

open RAMTape

variable {K P Q : Type*} [DecidableEq K] (bound dest : K)
    (prepare : Routine K P) (advance : Routine K Q)

/-- The first routine prepares the basis dimension. After the binary choice,
the second routine queries the chosen entry and updates both the current index
and the field product, keeping only the data for the next step. -/
def matrixStep : Routine K ((P ⊕ IndexChoice.Phase) ⊕ Q) :=
  (prepare.followedBy (IndexChoice.guessBelow bound dest)).followedBy advance

/-- Count a machine step, with arbitrary subsequent computation. The per-index
postprocessing times need only admit a common bound. -/
theorem matrixStep_count {w : ℕ} (hne : bound ≠ dest) (n : BurstRAM.Word w)
    {s ready : Stacks K} {prepTime : ℕ} (hp : prepare.Runs prepTime s ready)
    (hb : ready bound = BurstRAM.wordBits n) (next : Fin n.val → Stacks K)
    (ticks : Fin n.val → ℕ) (ha : ∀ i, advance.Runs (ticks i)
      (IndexChoice.written bound dest ready (BurstRAM.wordBits (Fin.castLE n.isLt.le i))) (next i))
    (c : ℕ → Stacks K → ℕ) (fuel : ℕ) (ht : ∀ i, ticks i ≤ fuel) :
    (matrixStep bound dest prepare advance).count c (fuel + (3*w + 2) + prepTime) s =
      ∑ i, c (fuel - ticks i) (next i) := by
  rw [matrixStep, Routine.count_followedBy, Routine.count_followedBy, hp.count_eq,
    IndexChoice.count_guessBelow_fin bound dest hne n ready hb]
  apply Finset.sum_congr rfl
  intro i _
  have h := (ha i).count_eq c (fuel - ticks i)
  rwa [Nat.sub_add_cancel (ht i)] at h

/-- A common step budget allows every branch to be charged its own actual
query time. The delays are independent of the choice of continuation. -/
theorem matrixStep_count_of_bound {w : ℕ} (hne : bound ≠ dest) (n : BurstRAM.Word w)
    {s ready : Stacks K} {prepTime : ℕ} (hp : prepare.Runs prepTime s ready)
    (hb : ready bound = BurstRAM.wordBits n) (next : Fin n.val → Stacks K)
    {stepBound : ℕ} (ha : ∀ i, ∃ t, prepTime + (3*w + 2) + t ≤ stepBound ∧
      advance.Runs t (IndexChoice.written bound dest ready
        (BurstRAM.wordBits (Fin.castLE n.isLt.le i))) (next i))
    (hprep : prepTime + (3*w + 2) ≤ stepBound) (fuel : ℕ) (hfuel : stepBound ≤ fuel) :
    ∃ delay : Fin n.val → ℕ, (∀ i, delay i ≤ stepBound) ∧ ∀ c,
      (matrixStep bound dest prepare advance).count c fuel s =
        ∑ i, c (fuel - delay i) (next i) := by
  choose ticks htime hrun using ha
  let first := prepTime + (3*w + 2)
  refine ⟨fun i ↦ first + ticks i, htime, fun c ↦ ?_⟩
  have hn : fuel - first + (3*w+2) + prepTime = fuel := by dsimp [first]; omega
  have hh := matrixStep_count bound dest prepare advance hne n hp hb next ticks hrun c (fuel - first)
    (fun i ↦ by have := htime i; dsimp [first]; omega)
  simpa only [hn, Nat.sub_sub] using hh

/-- Convert the running field product to its prime-field residue. A failed
endpoint test sets the bound to zero. A successful endpoint test uses the
residue word as the bound and each legal choice accepts immediately. -/
def residueBranches (finalize : Routine K P) : Routine K ((P ⊕ IndexChoice.Phase) ⊕ Unit) :=
  (finalize.followedBy (IndexChoice.guessBelow bound dest)).followedBy (Routine.halt true)

/-- For the terminating routine the ordinary integer leaf count equals the
encoded residue, at every clock that covers its two routines and final halt. -/
theorem residueBranches_count (finalize : Routine K P) {w : ℕ} (hne : bound ≠ dest)
    (n : BurstRAM.Word w) {s ready : Stacks K} {t : ℕ} (hp : finalize.Runs t s ready)
    (hb : ready bound = BurstRAM.wordBits n) (c : ℕ → Stacks K → ℕ) (fuel : ℕ) :
    (residueBranches bound dest finalize).count c (fuel+1 + (3*w+2) + t) s = n.val := by
  rw [residueBranches, Routine.count_followedBy, Routine.count_followedBy, hp.count_eq,
    IndexChoice.count_guessBelow_fin bound dest hne n ready hb]
  simp [Routine.count, Routine.countFrom, Routine.halt]

end Evaluator

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSuccessorEnds
section
/-!
# Detecting the two ends of the site chain

A site has an outgoing edge when a bit in its address is zero. It has an
incoming edge when a bit is one. The scan saves and restores the address and
returns both edge-presence flags in finite control.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorEnds

open TapeWord BurstRAM

/-- States for scanning and restoring the site address while recording whether outgoing and
incoming edges exist. -/
inductive State where
  | read (outgoing incoming : Bool)
  | save (outgoing incoming bit : Bool)
  | restore (outgoing incoming : Bool)
  | put (outgoing incoming bit : Bool)
  | done (outgoing incoming : Bool)
  deriving DecidableEq, Fintype

variable {K : Type*}

/-- The control scans a site address once, then transfers its bits back. -/
def code (src tmp : K) : StackCode K State
  | .read o i => .pop src fun b => b.elim (.restore o i) fun x => .save (o || !x) (i || x) x
  | .save o i x => .push tmp x (.read o i)
  | .restore o i => .pop tmp fun b => b.elim (.done o i) (.put o i)
  | .put o i x => .push src x (.restore o i)
  | .done _ _ => .halt true

theorem any_zero (xs : List Bool) : xs.any (!·) = decide (value xs + 1 < 2 ^ xs.length) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have hb := value_lt xs
    rw [List.any_cons, ih]
    apply Bool.eq_iff_iff.mpr
    cases b <;> simp [value, pow_succ] <;> omega

theorem any_one (xs : List Bool) : xs.any id = decide (0 < value xs) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.any_cons, ih]
    apply Bool.eq_iff_iff.mpr
    cases b <;> simp [value]

variable [DecidableEq K] (src tmp : K)

private def bank (s : Stacks K) (x t : List Bool) : Stacks K :=
  Function.update (Function.update s tmp t) src x

private theorem bank_src (s : Stacks K) (x t : List Bool) : bank src tmp s x t src = x := by
  simp [bank]

private theorem bank_tmp (h : src ≠ tmp) (s : Stacks K) (x t : List Bool) :
    bank src tmp s x t tmp = t := by
  simp [bank, Function.update_of_ne (Ne.symm h)]

private theorem write_src (s : Stacks K) (x t v : List Bool) :
    Function.update (bank src tmp s x t) src v = bank src tmp s v t := by
  simp only [bank, Function.update_idem]

private theorem write_tmp (h : src ≠ tmp) (s : Stacks K) (x t v : List Bool) :
    Function.update (bank src tmp s x t) tmp v = bank src tmp s x v := by
  rw [bank, Function.update_comm h, Function.update_idem, bank]

local macro "end_step" h:term : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [bank_src, bank_tmp _ _ $h, List.head?_cons, List.tail_cons, List.head?_nil,
    List.tail_nil, Option.elim_some, Option.elim_none, write_src, write_tmp _ _ $h])

private theorem read_run (h : src ≠ tmp) (s : Stacks K) (x t : List Bool) (o i : Bool) :
    StackRuns (code src tmp) (2 * x.length + 1) (.read o i) (bank src tmp s x t)
      (.restore (o || x.any (!·)) (i || x.any id)) (bank src tmp s [] (x.reverse ++ t)) := by
  induction x generalizing t o i with
  | nil =>
    simp only [List.any_nil, Bool.or_false, List.reverse_nil, List.nil_append]
    end_step h
    exact .nil ..
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.any_cons, id_eq, ← Bool.or_assoc]
    end_step h
    end_step h
    exact ih _ _ _

private theorem restore_run (h : src ≠ tmp) (s : Stacks K) (x t : List Bool) (o i : Bool) :
    StackRuns (code src tmp) (2 * t.length + 1) (.restore o i) (bank src tmp s x t)
      (.done o i) (bank src tmp s (t.reverse ++ x) []) := by
  induction t generalizing x with
  | nil =>
    end_step h
    exact .nil ..
  | cons b t ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    end_step h
    end_step h
    exact ih _

/-- The entire bank is restored, including the address. The empty address
returns two false flags, as required for the single-site chain. -/
theorem run (h : src ≠ tmp) (s : Stacks K) (ht : s tmp = []) :
    StackRuns (code src tmp) (4 * (s src).length + 2) (.read false false) s
      (.done (decide (value (s src) + 1 < 2 ^ (s src).length)) (decide (0 < value (s src)))) s := by
  let xs := s src
  have hf := read_run src tmp h s xs [] false false
  have hr := restore_run src tmp h s [] xs.reverse (xs.any (!·)) (xs.any id)
  have hs : bank src tmp s xs [] = s := by
    simp [bank, xs, ← ht]
  simp only [Bool.false_or, List.append_nil, List.length_reverse, List.reverse_reverse, hs] at hf hr
  have hc := hf.trans hr
  rw [any_zero, any_one] at hc
  convert hc using 1
  dsimp [xs]
  omega

theorem word_run {d : ℕ} (h : src ≠ tmp) (s : Stacks K) (v : Word d)
    (hv : s src = wordBits v) (ht : s tmp = []) :
    StackRuns (code src tmp) (4 * d + 2) (.read false false) s
      (.done (decide (v.val + 1 < 2 ^ d)) (decide (0 < v.val))) s := by
  simpa only [hv, length_wordBits, value_wordBits] using run src tmp h s ht

end RAMTape.SuccessorEnds

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSuccessorTags
section
/-!
# Scanning the small integer tags of a successor message

Status and record-kind words use the values zero through three. Scanning a
little-endian word, the control remembers its low two bits and tests whether
any higher bit is set. The same scan tests whether a padding or clamp word
is zero. It works on arbitrary lists, including empty and malformed words.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorTags

open TapeWord

/-- Successor word classes for unsigned values zero through three and values at least four. -/
inductive Tag where
  | zero | one | two | three | large
  deriving DecidableEq

instance : Fintype Tag := derive_fintype% _

/-- The enumeration maps all values of at least four to its final constructor. -/

theorem Tag.ofNat_large {n : ℕ} (h : 4 ≤ n) : Tag.ofNat n = .large := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  rfl

/-- States for remembering the low two bits and detecting set higher bits during a
little-endian tag scan. -/
inductive State where
  | first
  | second (low : Bool)
  | high (tag : Tag)
  | done (tag : Tag)
  deriving DecidableEq, Fintype

/-- The transition on one actual bit. -/
def advance : State → Bool → State
  | .first, b => .second b
  | .second low, b => .high (Tag.ofNat (low.toNat + 2 * b.toNat))
  | .high t, b => .high (if b then .large else t)
  | .done t, _ => .done t

/-- The tag when the source word has been exhausted. -/
def finish : State → Tag
  | .first => .zero
  | .second b => Tag.ofNat b.toNat
  | .high t | .done t => t

private theorem high_fold (xs : List Bool) (t : Tag) :
    finish (xs.foldl advance (.high t)) = if value xs = 0 then t else .large := by
  induction xs generalizing t with
  | nil => rfl
  | cons b xs ih =>
    cases b <;> simp [advance, ih, value]

/-- The width-independent scan classifies the full unsigned word. -/
theorem finish_fold (word : List Bool) :
    finish (word.foldl advance .first) = Tag.ofNat (value word) := by
  cases word with
  | nil => rfl
  | cons low rest =>
    cases rest with
    | nil => simp [advance, finish, value]
    | cons b xs =>
      simp only [List.foldl_cons, advance, high_fold, value]
      by_cases h : value xs = 0
      · simp [h]
      · rw [ite_eq_right h]
        exact (Tag.ofNat_large (by omega)).symm

/-- On the empty pop, return the classification in finite control. -/
def code {K : Type*} (src : K) : StackCode K State
  | .done _ => .halt true
  | q => .pop src fun bit => bit.elim (.done (finish q)) (advance q)

def scanning : State → Prop
  | .done _ => False
  | _ => True

private theorem pop_eq {K : Type*} (src : K) (q : State) (hq : scanning q) :
    code src q = .pop src (fun bit => bit.elim (.done (finish q)) (advance q)) := by
  cases q <;> first | rfl | exact hq.elim

private theorem scan_runs {K : Type*} [DecidableEq K] (src : K) (base : Stacks K)
    (xs : List Bool) (q : State) (hq : scanning q) :
    StackRuns (code src) (xs.length + 1) q (Function.update base src xs)
      (.done (finish (xs.foldl advance q))) (Function.update base src []) := by
  induction xs generalizing q with
  | nil =>
    refine .cons (.pop (pop_eq src q hq)) ?_
    simp only [Function.update_self, List.head?_nil, List.tail_nil, Option.elim_none,
      Function.update_idem]
    exact .nil ..
  | cons b xs ih =>
    refine .cons (.pop (pop_eq src q hq)) ?_
    simp only [Function.update_self, List.head?_cons, List.tail_cons, Option.elim_some,
      Function.update_idem, List.foldl_cons]
    exact ih (advance q b) (by cases q <;> trivial)

/-- The designated stack is emptied in one pop per bit plus one empty pop. -/
theorem run {K : Type*} [DecidableEq K] (src : K) (s : Stacks K) :
    StackRuns (code src) ((s src).length + 1) .first s
      (.done (Tag.ofNat (value (s src)))) (Function.update s src []) := by
  simpa only [Function.update_eq_self, finish_fold] using
    scan_runs src s (s src) .first trivial

theorem word_run {K : Type*} [DecidableEq K] {w : ℕ} (src : K) (s : Stacks K)
    (a : BurstRAM.Word w) (h : s src = BurstRAM.wordBits a) :
    StackRuns (code src) (w + 1) .first s (.done (Tag.ofNat a.val)) (Function.update s src []) := by
  simpa only [h, BurstRAM.length_wordBits, value_wordBits] using run src s

end RAMTape.SuccessorTags

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeInputParametersLog
section
/-!
# Reading the ceiling binary logarithm from a padded word

After reversing the bit stack, skip the leading zeros. For each bit below
the leading one emit one mark. A final extra mark is needed exactly when
one of those lower bits was set.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.WordCeilLog

open TapeWord

/-- Labels for the padded word, its reversed copy, and the unary ceiling-log output. -/
inductive Port | word | tmp | out
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- States for reversing the word, skipping leading zeros, counting lower positions, and
rounding up if any lower bit is set. -/
inductive State
  | reverse | save (bit : Bool) | leading | lower (nonzero : Bool) | mark (nonzero : Bool)
  | extra | done
  deriving DecidableEq, Fintype

/-- Emit one unary mark per position below the highest set bit and one more if a lower bit is
set, giving the ceiling binary logarithm. -/
def code : StackCode Port State
  | .reverse => .pop .word fun b => b.elim .leading .save
  | .save b => .push .tmp b .reverse
  | .leading => .pop .tmp fun
      | none => .done
      | some false => .leading
      | some true => .lower false
  | .lower nz => .pop .tmp fun b => b.elim (if nz then .extra else .done) (fun v => .mark (nz || v))
  | .mark nz => .push .out true (.lower nz)
  | .extra => .push .out true .done
  | .done => .halt true

/-- Place the word, its temporary reversal, and accumulated output on the logarithm scanner’s
ports. -/
def store (word tmp out : List Bool) : Stacks Port
  | .word => word
  | .tmp => tmp
  | .out => out

private theorem write_store (w t o l : List Bool) (k : Port) :
    Function.update (store w t o) k l = match k with
      | .word => store l t o
      | .tmp => store w l o
      | .out => store w t l := by funext j; cases k <;> cases j <;> simp [store]

local macro "log_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
    Option.elim_some, Option.elim_none, write_store])

private theorem reverse_run (x t out : List Bool) :
    StackRuns code (2*x.length+1) .reverse (store x t out) .leading (store [] (x.reverse ++ t) out) := by
  induction x generalizing t with
  | nil => log_step; exact .nil ..
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    log_step
    log_step
    exact ih (b :: t)

private theorem lower_run (x out : List Bool) (nz : Bool) :
    let extra := (nz || x.any id).toNat
    StackRuns code (2*x.length+1+extra) (.lower nz) (store [] x out) .done
      (store [] [] (List.replicate (x.length+extra) true ++ out)) := by
  induction x generalizing nz out with
  | nil =>
    cases nz <;> simp only [List.length_nil, List.any_nil, Bool.or_false, Bool.toNat_false,
      Bool.toNat_true, Nat.mul_zero, Nat.zero_add, Nat.add_zero, List.replicate_zero, List.nil_append,
      List.replicate_one, List.singleton_append]
    · log_step; exact .nil ..
    · log_step; log_step; exact .nil ..
  | cons b xs ih =>
    have h := ih (true :: out) (nz || b)
    have he : (nz || (b::xs).any id) = ((nz || b) || xs.any id) := by simp [Bool.or_assoc]
    dsimp only
    rw [he]
    simp only [List.length_cons, Nat.mul_succ, Nat.succ_add, List.replicate_succ']
    rw [List.append_assoc, List.singleton_append]
    rw [show (2*xs.length+(nz || b || xs.any id).toNat).succ.succ.succ =
      (2*xs.length+1+(nz || b || xs.any id).toNat)+1+1 by omega]
    log_step
    log_step
    exact h

/-- If the most significant bit is set, the ceiling logarithm counts the
bits below it and tests whether any of them is set. -/
theorem clog_leading_one (x : List Bool) :
    Nat.clog 2 (value ((true :: x).reverse)) = x.length + (x.any id).toNat := by
  have hx : value x.reverse = 0 ↔ x.any id = false := by
    induction x with
    | nil => simp [value]
    | cons b xs ih =>
      cases b <;> simp [List.reverse_cons, value_append, value, ih]
  have hlt : value x.reverse < 2^x.length := by simpa using value_lt x.reverse
  simp only [List.reverse_cons, value_append, List.length_reverse, value, Nat.mul_zero,
    Bool.toNat_true, Nat.add_zero, Nat.mul_one]
  cases h : x.any id with
  | false => simp [hx.mpr h, Nat.clog_pow 2 _ (by decide)]
  | true =>
    have hp : 0 < value x.reverse := Nat.pos_of_ne_zero (fun he => by rw [hx.mp he] at h; contradiction)
    simp only [Bool.toNat_true]
    apply le_antisymm
    · apply Nat.clog_le_of_le_pow
      rw [pow_succ]
      omega
    · apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
      omega

private theorem leading_run (x out : List Bool) :
    ∃ t ≤ 2*x.length+2, StackRuns code t .leading (store [] x out) .done
      (store [] [] (List.replicate (Nat.clog 2 (value x.reverse)) true ++ out)) := by
  induction x with
  | nil =>
    refine ⟨1, by decide, ?_⟩
    simp only [List.reverse_nil, value, Nat.clog_zero_right, List.replicate_zero, List.nil_append]
    log_step
    exact .nil ..
  | cons b xs ih =>
    cases b with
    | false =>
      obtain ⟨t, ht, run⟩ := ih
      refine ⟨t+1, by simp only [List.length_cons, Nat.mul_succ]; omega, ?_⟩
      simp only [List.reverse_cons, value_append, value, Bool.toNat_false, Nat.mul_zero,
        Nat.add_zero]
      log_step
      exact run
    | true =>
      let k := (xs.any id).toNat
      have hk : k ≤ 1 := by unfold k; cases xs.any id <;> decide
      refine ⟨(2*xs.length+1+k)+1, by simp only [List.length_cons, Nat.mul_succ]; omega, ?_⟩
      rw [clog_leading_one]
      log_step
      simpa only [Bool.false_or] using lower_run xs out false

/-- Read every word, including zero and words with high padding, in linear time. -/
theorem runs (x out : List Bool) :
    ∃ t ≤ 4*x.length+3, StackRuns code t .reverse (store x [] out) .done
      (store [] [] (List.replicate (Nat.clog 2 (value x)) true ++ out)) := by
  obtain ⟨t, ht, run⟩ := leading_run x.reverse out
  have h := reverse_run x [] out
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at ht run h
  exact ⟨_, by omega, h.trans run⟩

end RAMTape.WordCeilLog

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeUnaryWordValue
section
/-!
# Binary word increment for the unary input routine

Reading one unary mark adds one to a fixed-width little-endian word. The scan
keeps a single carry bit in finite control, including the carry out of the
highest bit. The input-length and unit words both fit the allocated width.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.UnaryWord

open BurstRAM TapeWord

/-- Add the incoming carry to a little-endian bit list and retain the overflow bit. -/
def incScan : Bool → List Bool → List Bool × Bool
  | carry, [] => ([], carry)
  | carry, b :: bits =>
    let (rest, final) := incScan (b && carry) bits
    ((b ^^ carry) :: rest, final)

theorem incScan_length (carry : Bool) (bits : List Bool) :
    (incScan carry bits).1.length = bits.length := by
  induction bits generalizing carry with
  | nil => rfl
  | cons b bits ih => simp [incScan, ih]

theorem incScan_value (carry : Bool) (bits : List Bool) :
    value (incScan carry bits).1 + 2 ^ bits.length * (incScan carry bits).2.toNat =
      value bits + carry.toNat := by
  induction bits generalizing carry with
  | nil => simp [incScan, value]
  | cons b bits ih =>
    have h := ih (b && carry)
    have hdigit : (b ^^ carry).toNat + 2 * (b && carry).toNat = b.toNat + carry.toNat := by
      cases b <;> cases carry <;> decide
    simp only [incScan, value, List.length_cons, pow_succ, Nat.mul_right_comm _ 2 _]
    omega

/-- If the increment fits in the allocated word, the result retains its full value. -/
theorem incScan_value_of_lt (carry : Bool) (bits : List Bool)
    (hfit : value bits + carry.toNat < 2 ^ bits.length) :
    value (incScan carry bits).1 = value bits + carry.toNat := by
  have h := incScan_value carry bits
  cases hc : (incScan carry bits).2 <;> simp [hc] at h <;> omega

theorem zeros_value (k : ℕ) : value (List.replicate k false) = 0 :=
  TapeWord.value_zeros k

/-- Allocated word width for a program parameter `p` and unary input length `n`. -/
def width (p n : ℕ) : ℕ := (p + 1) * (n + 1)

theorem width_pos (p n : ℕ) : 0 < width p n := Nat.mul_pos (by omega) (by omega)

/-- The encoded length fits even for a zero program parameter. -/
def inputWord (p n : ℕ) : Word (width p n) :=
  ⟨n, by
    have hn : n + 1 ≤ width p n := Nat.le_mul_of_pos_left _ (by omega)
    exact (Nat.lt_of_succ_le hn).trans (Nat.lt_pow_self (by decide))⟩

@[simp] theorem inputWord_val (p n : ℕ) : (inputWord p n).val = n := rfl

/-- The word one is available for every input, including the empty input. -/
def unitWord (p n : ℕ) : Word (width p n) :=
  ⟨1, lt_of_le_of_lt (width_pos p n) (Nat.lt_pow_self (by decide))⟩

@[simp] theorem unitWord_val (p n : ℕ) : (unitWord p n).val = 1 := rfl

theorem zeros_wordBits (w : ℕ) : List.replicate w false = wordBits (0 : Word w) :=
  eq_of_length_value (by simp) (by simp [value_wordBits])

theorem unit_wordBits (p n : ℕ) :
    true :: List.replicate (width p n - 1) false = wordBits (unitWord p n) := by
  apply eq_of_length_value
  · simp only [List.length_cons, List.length_replicate, length_wordBits]
    have := width_pos p n
    omega
  · simp [value, value_wordBits]

end RAMTape.UnaryWord

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeBoundaryBits
section
/-!
# Bit-by-bit checks of adjacent RAM records

Two equal-width physical records are scanned together, from low to high bit
within each of the five fields. The finite control recognizes the tag, tracks
address and value equality, and tests the current value for zero. The same
scan also tests complete-slot equality for an outgoing message.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary

open BurstRAM RAMMemory RAMSort RAMSerialization RAMBoundary TapeWord

/-- Position in the tag scan, distinguishing the low bit, second bit, and remaining high bits. -/
inductive TagPhase where
  | low | second | high
  deriving DecidableEq

instance : Fintype TagPhase :=
  ⟨{.low, .second, .high}, fun p ↦ by cases p <;> simp⟩

/-- Finite summary of the two tags, field comparisons, and zero test accumulated while scanning
adjacent records. -/
structure Flags where
  /-- Position of the next tag bit in the low, second, or high part of the word. -/
  phase : TagPhase
  /-- Running test that the predecessor tag denotes an occupied slot. -/
  prevUsed : Bool
  /-- Running test that the current tag denotes an occupied slot. -/
  currUsed : Bool
  /-- Running test that the current tag denotes a read. -/
  currRead : Bool
  /-- Whether all address-bit pairs compared so far agree. -/
  addressEq : Bool
  /-- Whether all value-bit pairs compared so far agree. -/
  valueEq : Bool
  /-- Whether every current value bit examined so far is zero. -/
  currZero : Bool
  /-- Whether every pair of record bits examined so far agrees. -/
  allEqual : Bool
  deriving DecidableEq

set_option synthInstance.maxSize 4096 in
deriving instance Fintype for Flags

/-- Start at the low tag bit with empty comparisons and zero tests satisfied. -/
def initial : Flags := ⟨.low, false, false, false, true, true, true, true⟩

def payload (j : Fin 5) (s : Flags) (eq zero : Bool) : Flags :=
  {s with addressEq := if j = 1 then s.addressEq && eq else s.addressEq
          valueEq := if j = 2 then s.valueEq && eq else s.valueEq
          currZero := if j = 2 then s.currZero && zero else s.currZero
          allEqual := s.allEqual && eq}

def highTag (s : Flags) (az bz eq : Bool) : Flags :=
  {s with prevUsed := s.prevUsed && az, currUsed := s.currUsed && bz,
          currRead := s.currRead && bz, allEqual := s.allEqual && eq}

/-- One physical bit pair. After the first two tag bits, any set bit makes the
corresponding tag invalid. This requires only three phases for every width. -/
def stepField (j : Fin 5) (s : Flags) (a b : Bool) : Flags :=
  if j = 0 then
    match s.phase with
    | .low => {s with phase := .second, prevUsed := a, currUsed := b, currRead := !b,
                      allEqual := s.allEqual && (a == b)}
    | .second => {s with phase := .high, prevUsed := s.prevUsed || a, currUsed := s.currUsed || b,
                         currRead := s.currRead && b, allEqual := s.allEqual && (a == b)}
    | .high => highTag s (!a) (!b) (a == b)
  else payload j s (a == b) (!b)

/-- Update the boundary flags from one pair of bits at the given field index. -/
abbrev step := stepField

/-- Fold a paired-bit update over two words until either stream ends. -/
def foldWord (next : Flags → Bool → Bool → Flags) : Flags → List Bool → List Bool → Flags
  | s, a :: as, b :: bs => foldWord next (next s a b) as bs
  | s, _, _ => s

/-- Compare the bits of a single field using its field-specific flag update. -/
abbrev foldField (j : Fin 5) := foldWord (stepField j)

@[simp] theorem foldField_nil (j : Fin 5) (s : Flags) (ys : List Bool) :
    foldField j s [] ys = s := rfl

theorem foldField_cons (j : Fin 5) (s : Flags) (a b : Bool) (xs ys : List Bool) :
    foldField j s (a :: xs) (b :: ys) = foldField j (stepField j s a b) xs ys := rfl

/-- Scan the specified field indices in order, passing each comparison’s flags to the next. -/
def foldFields : List (Fin 5) → Flags → (Fin 5 → List Bool) → (Fin 5 → List Bool) → Flags
  | [], s, _, _ => s
  | j :: js, s, a, b => foldFields js (foldField j s (a j) (b j)) a b

variable {w : ℕ}

/-- The five fields of a physical slot, each encoded as a low-bit-first word. -/
def recordWords (a : RawSlot w) : List (List Bool) := List.ofFn fun i ↦ BurstRAM.wordBits (a i)

/-- Compare two complete physical slots from the initial flags in field order. -/
def foldRecord (a b : RawSlot w) : Flags :=
  foldFields (List.finRange 5) initial (fun i ↦ BurstRAM.wordBits (a i)) (fun i ↦ BurstRAM.wordBits (b i))

/-- Accept a read if its value matches an occupied predecessor at the same address, or is zero
when there is no such predecessor. -/
def checked (s : Flags) : Bool :=
  !s.currRead || (if s.prevUsed && s.addressEq then s.valueEq else s.currZero)

/-- For an occupied predecessor require complete record equality. For an unused predecessor
require an unused current slot. -/
def equalChecked (s : Flags) : Bool := if s.prevUsed then s.allEqual else !s.currUsed

private theorem same_cons (a b : Bool) (xs ys : List Bool) :
    decide (a :: xs = b :: ys) = ((a == b) && decide (xs = ys)) := by
  apply Bool.eq_iff_iff.mpr
  simp

private theorem zero_cons (a : Bool) (xs : List Bool) :
    decide (value (a :: xs) = 0) = (!a && decide (value xs = 0)) := by
  cases a <;> simp [value]

private theorem payload_append (j : Fin 5) (s : Flags) (ae az be bz : Bool) :
    payload j (payload j s ae az) be bz = payload j s (ae && be) (az && bz) := by
  by_cases h₁ : j = 1 <;> by_cases h₂ : j = 2 <;> simp [payload, h₁, h₂, Bool.and_assoc]

private theorem highTag_append (s : Flags) (az bz ae cz dz be : Bool) :
    highTag (highTag s az bz ae) cz dz be = highTag s (az && cz) (bz && dz) (ae && be) := by
  simp [highTag, Bool.and_assoc]

private theorem fold_payload (j : Fin 5) (hj : j ≠ 0) (s : Flags) (xs ys : List Bool)
    (hlen : xs.length = ys.length) :
    foldField j s xs ys = payload j s (decide (xs = ys)) (decide (value ys = 0)) := by
  induction xs generalizing ys s with
  | nil =>
    have : ys = [] := by simpa using hlen.symm
    subst ys
    simp [payload, value]
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      rw [foldField_cons, ih _ _ (Nat.succ.inj hlen), same_cons, zero_cons]
      simp only [stepField, hj, ite_false, payload_append]

private theorem fold_high (s : Flags) (h : s.phase = .high) (xs ys : List Bool)
    (hlen : xs.length = ys.length) : foldField 0 s xs ys =
      highTag s (decide (value xs = 0)) (decide (value ys = 0)) (decide (xs = ys)) := by
  induction xs generalizing ys s with
  | nil =>
    have : ys = [] := by simpa using hlen.symm
    subst ys
    simp [highTag, value]
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      rw [foldField_cons, ih _ (by simp [stepField, h, highTag]) _ (Nat.succ.inj hlen),
        same_cons, zero_cons, zero_cons]
      simp only [stepField, h, ite_true, highTag_append]

private theorem used_digits (lo hi : Bool) (n : ℕ) :
    ((lo || hi) && decide (n = 0)) =
      decide (0 < lo.toNat + 2 * (hi.toNat + 2 * n) ∧ lo.toNat + 2 * (hi.toNat + 2 * n) ≤ 3) := by
  apply Bool.eq_iff_iff.mpr
  cases lo <;> cases hi <;> simp <;> omega

private theorem read_digits (lo hi : Bool) (n : ℕ) :
    ((!lo && hi) && decide (n = 0)) = decide (lo.toNat + 2 * (hi.toNat + 2 * n) = 2) := by
  apply Bool.eq_iff_iff.mpr
  cases lo <;> cases hi <;> simp <;> omega

private def tagSummary (a b : ℕ) (eq : Bool) : Flags :=
  {initial with phase := .high, prevUsed := decide (0 < a ∧ a ≤ 3), currUsed := decide (0 < b ∧ b ≤ 3),
                currRead := decide (b = 2), allEqual := eq}

private theorem fold_tag (xs ys : List Bool) (hl : xs.length = ys.length) (hw : 2 ≤ xs.length) :
    foldField 0 initial xs ys = tagSummary (value xs) (value ys) (decide (xs = ys)) := by
  obtain ⟨a₀, a₁, xs, rfl⟩ : ∃ a₀ a₁ as, xs = a₀ :: a₁ :: as := by
    cases xs with
    | nil => simp at hw
    | cons a as => cases as <;> simp_all; omega
  obtain ⟨b₀, b₁, ys, rfl⟩ : ∃ b₀ b₁ bs, ys = b₀ :: b₁ :: bs := by
    cases ys with
    | nil => simp at hl
    | cons b bs => cases bs <;> simp_all
  rw [foldField_cons, foldField_cons, fold_high _ rfl _ _ (by simpa using hl)]
  simp only [tagSummary, highTag, stepField, initial, ite_true, Bool.true_and, used_digits, read_digits,
    value, same_cons]
  simp only [Bool.and_assoc]
  rfl

private theorem wordBits_eq {a b : Word w} : BurstRAM.wordBits a = BurstRAM.wordBits b ↔ a = b := by
  constructor
  · intro h
    apply Fin.ext
    simpa only [value_wordBits] using congrArg value h
  · rintro rfl
    rfl

private theorem fold_payload_word (j : Fin 5) (hj : j ≠ 0) (s : Flags) (a b : Word w) :
    foldField j s (BurstRAM.wordBits a) (BurstRAM.wordBits b) =
      payload j s (decide (a = b)) (decide (b.val = 0)) := by
  rw [fold_payload _ hj _ _ _ (by simp), value_wordBits, decide_eq_decide.mpr wordBits_eq]

private theorem fold_tag_word (hw : 2 ≤ w) (a b : Word w) :
    foldField 0 initial (BurstRAM.wordBits a) (BurstRAM.wordBits b) =
      tagSummary a.val b.val (decide (a = b)) := by
  rw [fold_tag _ _ (by simp) (by simpa using hw), value_wordBits, value_wordBits,
    decide_eq_decide.mpr wordBits_eq]

private abbrev Used {w : ℕ} (a : RawSlot w) : Prop := 0 < (a 0).val ∧ (a 0).val ≤ 3

private theorem used_tags {w : ℕ} {a : RawSlot w} (h : Used a) :
    (a 0).val = 1 ∨ (a 0).val = 2 ∨ (a 0).val = 3 := by
  unfold Used at h
  omega

private theorem unused_parse {w : ℕ} (hw : 2 ≤ w) (a : RawSlot w) (h : ¬Used a) :
    (parsedSlot hw a).record = none := by
  unfold Used at h
  have h₁ : (a 0).val ≠ 1 := by omega
  have h₂ : (a 0).val ≠ 2 := by omega
  have h₃ : (a 0).val ≠ 3 := by omega
  simp [parsedSlot, recordFormat]

private theorem parsed_read_iff {w : ℕ} (hw : 2 ≤ w) (a b : RawSlot w) :
    (readOK (parsedSlot hw a).record (parsedSlot hw b).record).1 = true ↔
      ((b 0).val = 2 → (if Used a ∧ a 1 = b 1 then b 2 = a 2 else (b 2).val = 0)) := by
  rw [readOK_spec]
  by_cases hb : Used b
  · rcases used_tags hb with ht | ht | ht
    · simp [parsedSlot, recordFormat, WordRecord.record, ht]
    · by_cases ha : Used a
      · rcases used_tags ha with h | h | h <;> by_cases he : a 1 = b 1 <;>
          simp [parsedSlot, recordFormat, WordRecord.record, ht, h, previousValue, he,
            Fin.val_inj]
      · rw [unused_parse hw a ha]
        simp [parsedSlot, recordFormat, WordRecord.record, ht, previousValue, ha]
    · simp [parsedSlot, recordFormat, WordRecord.record, ht]
  · have ht : (b 0).val ≠ 2 := fun he ↦ hb (by simp [Used, he])
    simp [unused_parse hw b hb, ht]

private theorem fields_iff {w : ℕ} (a b : RawSlot w) (h : (a 0).val = (b 0).val) :
    (a 1 = b 1 ∧ a 2 = b 2 ∧ a 3 = b 3 ∧ a 4 = b 4) ↔ a = b := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    funext i
    fin_cases i <;> first | exact Fin.ext h | assumption
  · rintro rfl
    simp

private theorem parsed_equal_iff {w : ℕ} (hw : 2 ≤ w) (a b : RawSlot w) :
    (equalSlot (parsedSlot hw a).record (parsedSlot hw b).record).1 = true ↔
      if Used a then a = b else ¬Used b := by
  rw [equalSlot_spec]
  by_cases ha : Used a
  · rw [ite_eq_left ha]
    constructor
    · intro he
      by_cases hb : Used b
      · rcases used_tags ha with ht | ht | ht <;> rcases used_tags hb with ht' | ht' | ht' <;>
          simp [parsedSlot, recordFormat, WordRecord.record, ht, ht', Fin.val_inj] at he
        all_goals exact (fields_iff a b (ht.trans ht'.symm)).1 he
      · rw [unused_parse hw b hb] at he
        rcases used_tags ha with ht | ht | ht <;> simp [parsedSlot, recordFormat, ht] at he
    · rintro rfl
      rfl
  · rw [ite_eq_right ha, unused_parse hw a ha]
    by_cases hb : Used b
    · rcases used_tags hb with ht | ht | ht <;> simp [parsedSlot, recordFormat, ht]
    · simp [unused_parse hw b hb, hb]

private theorem complete_equal (a b : RawSlot w) :
    ((((decide (a 0 = b 0) && decide (a 1 = b 1)) && decide (a 2 = b 2)) &&
      decide (a 3 = b 3)) && decide (a 4 = b 4)) = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨h₀, hs⟩
    exact (fields_iff a b (congrArg Fin.val h₀)).1 hs
  · rintro rfl
    simp

private theorem foldRecord_summary (hw : 2 ≤ w) (a b : RawSlot w) :
    foldRecord a b = ⟨.high, decide (Used a), decide (Used b), decide ((b 0).val = 2),
      decide (a 1 = b 1), decide (a 2 = b 2), decide ((b 2).val = 0), decide (a = b)⟩ := by
  rw [foldRecord, show List.finRange 5 = [0, 1, 2, 3, 4] from rfl]
  simp only [foldFields, fold_tag_word hw, fold_payload_word 1 (by decide), fold_payload_word 2 (by decide),
    fold_payload_word 3 (by decide), fold_payload_word 4 (by decide)]
  simp [payload, tagSummary, initial, Used, complete_equal]

/-- For arbitrary tuples, the read flag is precisely the word validator's decision. -/
theorem checked_foldRecord (hw : 2 ≤ w) (a b : RawSlot w) :
    checked (foldRecord a b) = (readOK (parsedSlot hw a).record (parsedSlot hw b).record).1 := by
  apply Bool.eq_iff_iff.mpr
  rw [parsed_read_iff, foldRecord_summary hw]
  by_cases hr : (b 0).val = 2 <;> by_cases ha : Used a <;> by_cases he : a 1 = b 1 <;>
    simp [checked, hr, ha, he, eq_comm (a := a 2)]

/-- Complete-slot equality ignores the payload when both tags parse as empty. -/
theorem equalChecked_foldRecord (hw : 2 ≤ w) (a b : RawSlot w) :
    equalChecked (foldRecord a b) = (equalSlot (parsedSlot hw a).record (parsedSlot hw b).record).1 := by
  apply Bool.eq_iff_iff.mpr
  rw [parsed_equal_iff, foldRecord_summary hw]
  change (if decide (Used a) then decide (a = b) else !decide (Used b)) = true ↔ _
  by_cases ha : Used a
  · rw [ite_eq_left (decide_eq_true ha), ite_eq_left ha, decide_eq_true_eq]
  · rw [ite_eq_right (fun h ↦ ha (of_decide_eq_true h)), ite_eq_right ha]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]

end RAMTape.Boundary

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeBoundaryDecision
section
/-!
# Decision of the RAM boundary tape pass

The pass retains the last physical record, including padding, and latches
every read check. Missing predecessor and successor fields are checked bit
by bit against zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary

open RAMBoundary RAMMemory RAMSort

variable {w B : ℕ}

/-- Flatten the five word encodings of one physical slot into its bit stream. -/
def recordBytes (x : RawSlot w) : List Bool := (recordWords x).flatten

/-- Concatenate the physical slot encodings in block order. -/
def blockBytes (xs : List (RawSlot w)) : List Bool := xs.flatMap recordBytes

@[simp] theorem length_recordBytes (x : RawSlot w) : (recordBytes x).length = 5 * w := by
  simp [recordBytes, recordWords]
  omega

@[simp] theorem length_blockBytes (xs : List (RawSlot w)) :
    (blockBytes xs).length = xs.length * (5 * w) := by
  simp [blockBytes, List.length_flatMap]

/-- Each visited record replaces the predecessor, even after a failed check. -/
def rows (previous : RawSlot w) (records : List (RawSlot w)) (ok : Bool) : RawSlot w × Bool :=
  match records with
  | [] => (previous, ok)
  | current :: rest => rows current rest (ok && checked (foldRecord previous current))

/-- An interior send is compared with the last physical record. At either
missing edge the transmitted bits must all be zero. -/
def decision (hasPrev hasNext : Bool) (previous sent : RawSlot w)
    (records : List (RawSlot w)) : Bool :=
  let result := rows previous records (hasPrev || (recordBytes previous).all (!·))
  result.2 && if hasNext then equalChecked (foldRecord result.1 sent) else (recordBytes sent).all (!·)

private theorem rows_last (previous : RawSlot w) (records : List (RawSlot w)) (ok : Bool) :
    (rows previous records ok).1 = records.getLast?.getD previous := by
  induction records generalizing previous ok with
  | nil => rfl
  | cons current rest ih => simp [rows, ih, List.getLast?_cons]

private theorem rows_check (hw : 2 ≤ w) (previous : RawSlot w) (records : List (RawSlot w))
    (ok : Bool) :
    (rows previous records ok).2 = true ↔ ok = true ∧
      PaddedCheck (parsedSlot hw previous).record (records.map fun r ↦ (parsedSlot hw r).record) := by
  induction records generalizing previous ok with
  | nil => simp [rows, PaddedCheck]
  | cons current rest ih =>
    rw [rows, ih, Bool.and_eq_true, checked_foldRecord hw, readOK_spec, List.map_cons]
    cases h : (parsedSlot hw current).record <;> simp [PaddedCheck, and_assoc]

/-- The tape decision is the parsed-slot scan conjoined with a zero-bit
test on each missing endpoint. The raw records may use any tag or payload. -/
theorem decision_scan (hw : 2 ≤ w) (hasPrev hasNext : Bool) (previous sent : RawSlot w)
    (block : Fin B → RawSlot w) :
    decision hasPrev hasNext previous sent (List.ofFn block) =
      ((hasPrev || (recordBytes previous).all (!·)) &&
        (scan (parsedSlot hw previous).record (if hasNext then some (parsedSlot hw sent).record else none)
          (fun i ↦ (parsedSlot hw (block i)).record)).1 &&
        (hasNext || (recordBytes sent).all (!·))) := by
  cases B with
  | zero =>
    cases hasNext with
    | false =>
      change (_ && _) = (_ && true && _)
      simp [rows]
    | true =>
      change (_ && equalChecked (foldRecord previous sent)) =
        (_ && (true && (equalSlot (parsedSlot hw sent).record (parsedSlot hw previous).record).1) && true)
      apply Bool.eq_iff_iff.mpr
      simp [rows, equalChecked_foldRecord hw, equalSlot_spec]
      grind only
  | succ b =>
    have hB : 0 < b + 1 := Nat.succ_pos b
    have hlast : (List.ofFn block).getLast? = some (block ⟨(b + 1) - 1, by omega⟩) := by
      rw [List.getLast?_eq_some_getLast (mt List.ofFn_eq_nil_iff.mp (Nat.ne_of_gt hB)),
        List.getLast_ofFn]
    apply Bool.eq_iff_iff.mpr
    simp only [decision, Bool.and_eq_true, rows_check hw, rows_last, hlast, Option.getD_some,
      List.map_ofFn, Function.comp_def, scan_ok_iff hB]
    cases hasNext <;> simp [equalChecked_foldRecord hw, equalSlot_spec, lastSlot, and_assoc]
    grind only

end RAMTape.Boundary

end VPVNP
end Computability
end OAI
end
end
