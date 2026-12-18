module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Source sections preserved. Import the prerequisites for this group once.
public import OAI.SpectralParts.Batch01
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.Order.Filter.Finite
public import OAI.SpectralParts.Batch02
public import Mathlib.Data.List.InsertIdx
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Tactic
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.Convex.Cone.Dual
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import all Init.Control.State
public import Mathlib.Logic.Equiv.Sum
public import Mathlib
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.Choose
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.List.Range
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

-- PART OAI.SpectralParts.P08
section


-- MODULE OAI.Fused.B0062x0
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickApproximation
section
/-! # Stabilization of products of truncated fermionic kernels

The forward expansion is an ordinary polynomial approximation at zero. The
reverse expansion uses the reciprocal polynomial variable with the sign and
degree shift determined by the pole order. Truncated kernels multiply in
these two presentations, and their coefficients stabilize in each degree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion
open Filter PowerSeries LaurentPolynomial
open scoped Polynomial PowerSeries BigOperators

def poleEmbed (rev : Bool) (k : ℕ) (P : Polynomial ℤ) : LaurentPolynomial ℤ :=
  if rev then LaurentPolynomial.C ((-1)^k) * (T (-(k:ℤ)) * invert P.toLaurent)
  else P.toLaurent

private theorem poleEmbed_mul (rev : Bool) (k l : ℕ) (P Q : Polynomial ℤ) :
    poleEmbed rev (k+l) (P*Q) = poleEmbed rev k P * poleEmbed rev l Q := by
  cases rev
  · simp [poleEmbed]
  · simp only [poleEmbed, ite_true, pow_add, map_mul, Nat.cast_add, neg_add, T_add]
    ring

/-- Coefficientwise approximation of the order-`k` pole with numerator `c`.
The polynomial witnesses use the ordinary variable even in the reverse chart. -/
def PoleApprox (rev : Bool) (k : ℕ) (c : ℤ) (p : ℕ → LaurentPolynomial ℤ) : Prop :=
  ∃ P : ℕ → Polynomial ℤ, (∀ N, p N = poleEmbed rev k (P N)) ∧
    ∀ n : ℕ, ∀ᶠ N in atTop, (P N).coeff n = c * forwardKernel k n

namespace PoleApprox

theorem constant (rev : Bool) (c : ℤ) :
    PoleApprox rev 0 c (fun _ ↦ LaurentPolynomial.C c) := by
  refine ⟨fun _ ↦ Polynomial.C c, fun N ↦ ?_, fun n ↦ Eventually.of_forall fun N ↦ ?_⟩
  · cases rev <;> simp [poleEmbed]
  · change (Polynomial.C c).coeff n = c * PowerSeries.coeff n _
    rw [Polynomial.coeff_C, invOneSubPow_zero]
    simp [mul_ite]

theorem mul {rev : Bool} {k l : ℕ} {c d : ℤ} {p q : ℕ → LaurentPolynomial ℤ}
    (hp : PoleApprox rev k c p) (hq : PoleApprox rev l d q) :
    PoleApprox rev (k+l) (c*d) (fun N ↦ p N*q N) := by
  obtain ⟨P,hP,cp⟩ := hp
  obtain ⟨Q,hQ,cq⟩ := hq
  refine ⟨fun N ↦ P N * Q N, fun N ↦ by dsimp only; rw [hP, hQ, poleEmbed_mul], fun n ↦ ?_⟩
  filter_upwards [(eventually_all_finset (Finset.HasAntidiagonal.antidiagonal n)).mpr
      (fun (t : ℕ × ℕ) _ ↦ (cp t.1).and (cq t.2))] with N hN
  rw [Polynomial.coeff_mul]
  change _ = (c*d)*coeff n (invOneSubPow ℤ (k+l)).val
  rw [invOneSubPow_add, Units.val_mul, PowerSeries.coeff_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [(hN t ht).1, (hN t ht).2]
  unfold forwardKernel
  ring

end PoleApprox

/-- A single kernel retaining precisely the first `n` nonnegative coefficients
in its chosen expansion variable. -/
def trimPole (rev : Bool) (k : ℕ) (c : ℤ) (n : ℕ) : LaurentPolynomial ℤ :=
  if rev then ∑ t ∈ Finset.range n,
    LaurentPolynomial.C ((-1)^k * c * forwardKernel k (t:ℤ)) * T (-(t:ℤ)-k)
  else ∑ t ∈ Finset.range n, LaurentPolynomial.C (c * forwardKernel k (t:ℤ)) * T t

private def approxPoly (k : ℕ) (c : ℤ) (n : ℕ) : Polynomial ℤ :=
  ∑ t ∈ Finset.range n, Polynomial.monomial t (c*forwardKernel k t)

private theorem trimPole_eq_embed (rev : Bool) (k : ℕ) (c : ℤ) (n : ℕ) :
    trimPole rev k c n = poleEmbed rev k (approxPoly k c n) := by
  cases rev
  · simp [trimPole, poleEmbed, approxPoly, map_sum]
  · simp only [trimPole, poleEmbed, ite_true, approxPoly, map_sum, Polynomial.toLaurent_C_mul_T,
      map_mul, invert_C, invert_T, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [sub_eq_add_neg, T_add]
    ring

theorem PoleApprox.trim (rev : Bool) (k : ℕ) (c : ℤ) (d : ℕ) :
    PoleApprox rev k c (fun N ↦ trimPole rev k c (N-d)) := by
  refine ⟨fun N ↦ approxPoly k c (N-d), fun N ↦ trimPole_eq_embed _ _ _ _, fun n ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (n+d+1)] with N hN
  have hn : n < N-d := by omega
  simp [approxPoly, Polynomial.coeff_monomial, Finsupp.single_apply, hn]

private theorem coeff_toLaurent_nat (P : Polynomial ℤ) (n : ℕ) :
    P.toLaurent.coeff n = P.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ n

private theorem coeff_toLaurent_neg (P : Polynomial ℤ) (n : ℕ) :
    P.toLaurent.coeff (.negSucc n) = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_image_support
  rintro ⟨a, _, ha⟩
  change (a:ℤ) = .negSucc n at ha
  omega

theorem PoleApprox.coeff {rev : Bool} {k : ℕ} {c : ℤ} {p : ℕ → LaurentPolynomial ℤ}
    (h : PoleApprox rev k c p) (s : ℤ) :
    ∀ᶠ N in atTop, (p N).coeff s = c * (if rev then reverseKernel else forwardKernel) k s := by
  obtain ⟨P,hP,cp⟩ := h
  have hcoeff (t : ℤ) : ∀ᶠ N in atTop, (P N).toLaurent.coeff t = c * forwardKernel k t := by
    cases t with
    | ofNat n => simpa only [Int.ofNat_eq_natCast, coeff_toLaurent_nat] using cp n
    | negSucc n => exact Eventually.of_forall fun N ↦ by rw [coeff_toLaurent_neg]; simp [forwardKernel]
  cases rev
  · simpa [hP, poleEmbed] using hcoeff s
  · filter_upwards [hcoeff (-s-k)] with N hN
    rw [hP]
    simp only [poleEmbed, ite_true, reverseKernel]
    change (AddMonoidAlgebra.single 0 ((-1:ℤ)^k) *
      (AddMonoidAlgebra.single (-(k:ℤ)) 1 * invert (P N).toLaurent)).coeff s = _
    simp only [AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add, neg_neg,
      one_mul, invert_apply]
    rw [show -((k:ℤ)+s) = -s-k by ring, hN]
    ring

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickClear
section
/-! # Clearing contraction kernels in a Laurent matrix entry

At a fixed degree, a Laurent polynomial residual uses finitely many
coefficients of the propagator. Clearing a pole of order `L` takes `L`
backward differences before this finite convolution.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion
open Filter LaurentPolynomial

/-- The coefficient action of a Laurent polynomial on a two-sided sequence. -/
def laurentAction (P : LaurentPolynomial ℤ) (f : ℤ → ℤ) (s : ℤ) : ℤ :=
  ∑ t ∈ P.coeff.support, f (s-t) * P.coeff t

theorem laurentAction_coeff (P Q : LaurentPolynomial ℤ) (s : ℤ) :
    (Q * P).coeff s = laurentAction P Q.coeff s := by
  simpa only [laurentAction, Finsupp.sum, sub_eq_add_neg] using
    AddMonoidAlgebra.coeff_mul_apply_right Q P s

/-- Coefficientwise stabilization is preserved by a fixed Laurent residual. -/
theorem eventually_coeff_mul_residual (p : ℕ → LaurentPolynomial ℤ) (f : ℤ → ℤ)
    (h : ∀ s, ∀ᶠ N : ℕ in atTop, (p N).coeff s = f s)
    (P : LaurentPolynomial ℤ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, (p N * P).coeff s = laurentAction P f s := by
  have hall : ∀ᶠ N : ℕ in atTop, ∀ t ∈ P.coeff.support, (p N).coeff (s-t) = f (s-t) :=
    (eventually_all_finset _).mpr (fun t _ => h (s-t))
  filter_upwards [hall] with N hN
  rw [laurentAction_coeff]
  exact Finset.sum_congr rfl fun t ht => congrArg (· * P.coeff t) (hN t ht)

/-- Multiplying by the clearing polynomial takes iterated backward differences. -/
theorem coeff_clear_pow (Q : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    ((1 - T 1)^L * Q).coeff s = (kernelDifference^[L] Q.coeff) s := by
  induction L generalizing s with
  | zero => simp
  | succ L ih =>
    rw [pow_succ', mul_assoc, sub_mul, one_mul, Function.iterate_succ_apply']
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    simp only [kernelDifference, T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, ← ih]
    rw [show -(1 : ℤ) + s = s - 1 by omega]

private theorem eventually_kernelDifference_iterate (p : ℕ → ℤ → ℤ) (f : ℤ → ℤ)
    (h : ∀ s, ∀ᶠ N : ℕ in atTop, p N s = f s) (L : ℕ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, (kernelDifference^[L] (p N)) s = (kernelDifference^[L] f) s := by
  induction L generalizing s with
  | zero => exact h s
  | succ L ih =>
    filter_upwards [ih s, ih (s-1)] with N h₁ h₂
    simp only [Function.iterate_succ_apply', kernelDifference, h₁, h₂]

/-- Clear the kernel denominator and then convolve with the finite residual. -/
theorem eventually_coeff_clear_residual (p : ℕ → LaurentPolynomial ℤ) (f : ℤ → ℤ)
    (h : ∀ s, ∀ᶠ N : ℕ in atTop, (p N).coeff s = f s)
    (P : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, ((1 - T 1)^L * (p N * P)).coeff s =
      laurentAction P (kernelDifference^[L] f) s := by
  simp_rw [← mul_assoc]
  apply eventually_coeff_mul_residual
  intro t
  simp_rw [coeff_clear_pow]
  exact eventually_kernelDifference_iterate (fun N => (p N).coeff) f h L t

/-- The residuals of an incompletely contracted term cancel after all its poles are cleared. -/
theorem laurentAction_kernel_partial_cancellation (P : LaurentPolynomial ℤ) (L k : ℕ)
    (h : k ≤ L) (s : ℤ) :
    laurentAction P (kernelDifference^[L] (forwardKernel k)) s =
      laurentAction P (kernelDifference^[L] (reverseKernel k)) s := by
  rw [kernel_partial_cancellation L k h]

/-- With one remaining simple pole, the residual multiplies the formal delta
by the sum of its coefficients. -/
theorem laurentAction_kernel_full_delta (P : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    laurentAction P (kernelDifference^[L] (forwardKernel (L+1))) s -
      laurentAction P (kernelDifference^[L] (reverseKernel (L+1))) s =
      ∑ t ∈ P.coeff.support, P.coeff t := by
  unfold laurentAction
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => by rw [← sub_mul, kernel_full_delta, one_mul]

/-- Differencing leaves a constant integral numerator in front of the kernel. -/
theorem iterate_kernelDifference_const_mul (a : ℤ) (f : ℤ → ℤ) (L : ℕ) :
    kernelDifference^[L] (fun s => a * f s) = fun s => a * (kernelDifference^[L] f) s := by
  induction L with
  | zero => rfl
  | succ L ih =>
    funext s
    simp only [Function.iterate_succ_apply', ih, kernelDifference, mul_sub]

theorem laurentAction_const_mul (P : LaurentPolynomial ℤ) (a : ℤ) (f : ℤ → ℤ) (s : ℤ) :
    laurentAction P (fun t => a * f t) s = a * laurentAction P f s := by
  simp only [laurentAction, Finset.mul_sum, mul_assoc]

/-- A common integral numerator survives the cutoff, clearing and convolution. -/
theorem eventually_coeff_clear_residual_const_mul (p : ℕ → LaurentPolynomial ℤ)
    (a : ℤ) (f : ℤ → ℤ) (h : ∀ s, ∀ᶠ N : ℕ in atTop, (p N).coeff s = a * f s)
    (P : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, ((1 - T 1)^L * (p N * P)).coeff s =
      a * laurentAction P (kernelDifference^[L] f) s := by
  simpa only [iterate_kernelDifference_const_mul, laurentAction_const_mul] using
    eventually_coeff_clear_residual p _ h P L s

/-- Forward and reverse cutoff terms cancel for any pole order at most the
clearing order, at every fixed degree and with a common Laurent residual. -/
theorem eventually_coeff_clear_partial (p q : ℕ → LaurentPolynomial ℤ) (a : ℤ)
    (k L : ℕ) (hk : k ≤ L)
    (hp : ∀ s, ∀ᶠ N : ℕ in atTop, (p N).coeff s = a * forwardKernel k s)
    (hq : ∀ s, ∀ᶠ N : ℕ in atTop, (q N).coeff s = a * reverseKernel k s)
    (P : LaurentPolynomial ℤ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, ((1 - T 1)^L * (p N * P)).coeff s -
      ((1 - T 1)^L * (q N * P)).coeff s = 0 := by
  filter_upwards [eventually_coeff_clear_residual_const_mul p a _ hp P L s,
    eventually_coeff_clear_residual_const_mul q a _ hq P L s] with N h₁ h₂
  rw [h₁, h₂, laurentAction_kernel_partial_cancellation P L k hk, sub_self]

/-- Forward and reverse cutoff terms with one pole left produce the delta
coefficient times the common numerator and the residual evaluated at one. -/
theorem eventually_coeff_clear_full (p q : ℕ → LaurentPolynomial ℤ) (a : ℤ) (L : ℕ)
    (hp : ∀ s, ∀ᶠ N : ℕ in atTop, (p N).coeff s = a * forwardKernel (L+1) s)
    (hq : ∀ s, ∀ᶠ N : ℕ in atTop, (q N).coeff s = a * reverseKernel (L+1) s)
    (P : LaurentPolynomial ℤ) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, ((1 - T 1)^L * (p N * P)).coeff s -
      ((1 - T 1)^L * (q N * P)).coeff s = a * ∑ t ∈ P.coeff.support, P.coeff t := by
  filter_upwards [eventually_coeff_clear_residual_const_mul p a _ hp P L s,
    eventually_coeff_clear_residual_const_mul q a _ hq P L s] with N h₁ h₂
  rw [h₁, h₂, ← mul_sub, laurentAction_kernel_full_delta]

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickMultiplier
section
/-! # Coefficients of the clearing polynomial

The signed binomial multiplier of the fermionic coefficient identity is the
finite-difference stencil for multiplication by a power of `1 - T 1`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Finset LaurentPolynomial

private theorem multiplier_succ_succ (L a : ℕ) :
    multiplier (L+1) (a+1) = multiplier L (a+1) - multiplier L a := by
  simp only [multiplier, pow_succ, Nat.choose_succ_succ, Nat.cast_add]
  ring

/-- The binomial multiplier gives the coefficients of the iterated backward difference. -/
theorem iterate_kernelDifference_eq_sum (f : ℤ → ℤ) (L : ℕ) (s : ℤ) :
    (kernelDifference^[L] f) s = ∑ a ∈ range (L+1), multiplier L a * f (s-a) := by
  induction L generalizing s with
  | zero => simp [multiplier]
  | succ L ih =>
    rw [Function.iterate_succ_apply', kernelDifference, ih, ih, sum_range_succ' (n := L+1)]
    simp_rw [multiplier_succ_succ, sub_mul]
    rw [sum_sub_distrib]
    have hsum : (∑ a ∈ range (L+1), multiplier L (a+1) * f (s-(a+1 : ℕ))) +
        multiplier L 0 * f (s-(0 : ℕ)) = ∑ a ∈ range (L+1), multiplier L a * f (s-a) := by
      rw [← sum_range_succ' (fun a ↦ multiplier L a * f (s-a))]
      rw [sum_range_succ]
      simp [multiplier]
    have hshift (a : ℕ) : s-(a+1 : ℕ) = s-1-a := by push_cast; ring
    simp only [hshift] at *
    simp only [multiplier, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.cast_zero, sub_zero] at *
    omega

/-- Padding the multiplier sum with zero coefficients gives the finite index
used in the integral coefficient identity. -/
theorem iterate_kernelDifference_eq_fin_sum (f : ℤ → ℤ) {L H : ℕ} (h : L ≤ H) (s : ℤ) :
    (kernelDifference^[L] f) s = ∑ a : Fin (H+1), multiplier L a * f (s-a) := by
  rw [iterate_kernelDifference_eq_sum, Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ multiplier L a * f (s-a))]
  apply sum_subset_zero_on_sdiff (Finset.range_mono (by omega))
  · intro a ha
    have hla : L < a := by simpa using (mem_sdiff.mp ha).2
    simp [multiplier, Nat.choose_eq_zero_of_lt hla]
  · intro _ _
    rfl

/-- Extract the signed binomial convolution from a cleared Laurent coefficient. -/
theorem coeff_clear_pow_multiplier (f : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ) :
    ((1 - T 1)^L * f).coeff s = ∑ a ∈ range (L+1), multiplier L a * f.coeff (s-a) := by
  rw [coeff_clear_pow, iterate_kernelDifference_eq_sum]

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickPoles
section
/-! # Pole orders of partial Wick contractions

A matched pair of derivative orders `i,j` contributes `i+j+1` poles.
Each unmatched field has strictly positive doubled energy, so a partial
matching of equal-size lists loses at least one pole.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

variable {α : Type*}

/-- Doubled energy of a list of possibly labeled differentiated fields. -/
def wordWeight (mode : α → ℕ) (l : List α) : ℕ := (l.map (fun x ↦ 2 * mode x + 1)).sum

theorem wordWeight_eq (mode : α → ℕ) (l : List α) :
    wordWeight mode l = 2 * (l.map mode).sum + l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [wordWeight, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

private theorem wordWeight_erase (mode : α → ℕ) (l : List α) (j : Fin l.length) :
    wordWeight mode (l.eraseIdx j.val) + (2 * mode l[j.val] + 1) = wordWeight mode l := by
  induction l with
  | nil => exact Fin.elim0 j
  | cons x l ih =>
    cases j using Fin.cases with
    | zero => simp [wordWeight, Nat.add_comm]
    | succ k =>
      have h := ih k
      simp only [wordWeight, List.map_cons, List.sum_cons, Fin.val_succ,
        List.eraseIdx_cons_succ, List.getElem_cons_succ] at *
      omega

namespace Matching

/-- Total Laurent pole order for the pairs in a Wick matching. -/
def poleOrder (mode : α → ℕ) : {l r : List α} → Matching l r → ℕ
  | [], _, _ => 0
  | _ :: _, _, .inl p => poleOrder mode p
  | x :: _, r, .inr ⟨j, p⟩ => mode x + mode r[j.val] + 1 + poleOrder mode p

/-- Matched and unmatched fields partition the doubled energy exactly. -/
theorem twice_poleOrder_add_residual (mode : α → ℕ) (l r : List α) (p : Matching l r) :
    2 * p.poleOrder mode + wordWeight mode p.residual = wordWeight mode l + wordWeight mode r := by
  induction l generalizing r with
  | nil => simp [poleOrder, residual, wordWeight]
  | cons x l ih =>
    rcases p with p | ⟨j, p⟩
    · have h := ih r p
      simp only [poleOrder, residual, wordWeight, List.map_cons, List.sum_cons] at *
      omega
    · have h := ih _ p
      have h' := wordWeight_erase mode r j
      simp only [poleOrder, residual, wordWeight, List.map_cons, List.sum_cons] at *
      omega

/-- The cleared order kills an incomplete contraction of two equally large blocks. -/
theorem poleOrder_le_of_residual_ne_nil (mode : α → ℕ) {l r : List α}
    (p : Matching l r) (hlr : l.length = r.length) (hp : p.residual ≠ []) :
    p.poleOrder mode ≤ order (wordWeight mode l) (wordWeight mode r) := by
  have h := p.twice_poleOrder_add_residual mode ..
  rw [wordWeight_eq, wordWeight_eq mode l, wordWeight_eq mode r] at h
  have hn : 0 < p.residual.length := List.length_pos_iff.mpr hp
  simp only [order, wordWeight_eq]
  omega

/-- A full contraction of two nonempty equal-size blocks leaves one pole. -/
theorem poleOrder_eq_of_residual_nil (mode : α → ℕ) {l r : List α}
    (p : Matching l r) (hlr : l.length = r.length) (hl : l ≠ []) (hp : p.residual = []) :
    p.poleOrder mode = order (wordWeight mode l) (wordWeight mode r) + 1 := by
  have h := p.twice_poleOrder_add_residual mode ..
  rw [hp] at h
  have hn : 0 < l.length := List.length_pos_iff.mpr hl
  simp only [show wordWeight mode [] = 0 from rfl, add_zero, wordWeight_eq] at h
  simp only [order, wordWeight_eq]
  omega

end Matching
end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickClearMatching
section
/-! # Coefficients of an individual cleared Wick matching

Both expansion orders have a common normal-ordered residual Laurent polynomial.
A complete matching has the empty residual, whose matrix element is the Kronecker delta.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion

open LaurentPolynomial Filter

private theorem sum_empty_residual (α β : State) :
    ∑ t ∈ (mixedNormal [] α β).coeff.support, (mixedNormal [] α β).coeff t =
      (if α = β then 1 else 0) := by
  by_cases h : α = β
  · simp only [mixedNormal, ite_eq_left h, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.support_single _ (one_ne_zero : (1 : ℤ) ≠ 0), Finset.sum_singleton,
      Finsupp.single_eq_same]
  · simp [mixedNormal, h]

/-- Coefficientwise stabilization of the two matching weights suffices for the cleared
matrix entry. The finite pole-order computation distinguishes full and partial matchings. -/
theorem Matching.eventually_clear_of_coeff {l r : List FieldLabel} (p : Matching l r)
    (hlen : l.length = r.length) (hne : l ≠ [])
    (f g : ℕ → LaurentPolynomial ℤ) (a : ℤ)
    (hf : ∀ t, ∀ᶠ N in atTop, (f N).coeff t = a * forwardKernel (p.poleOrder Prod.snd) t)
    (hg : ∀ t, ∀ᶠ N in atTop, (g N).coeff t = a * reverseKernel (p.poleOrder Prod.snd) t)
    (α β : State) (s : ℤ) :
    let L := order (wordWeight Prod.snd l) (wordWeight Prod.snd r)
    let P := mixedNormal p.residual α β
    ∀ᶠ N in atTop, ((1-T 1)^L * (f N * P)).coeff s -
      ((1-T 1)^L * (g N * P)).coeff s =
      if p.residual = [] then a * (if α = β then 1 else 0) else 0 := by
  dsimp only
  by_cases hp : p.residual = []
  · have hk := p.poleOrder_eq_of_residual_nil Prod.snd hlen hne hp
    rw [hk] at hf hg
    simpa only [hp, ite_true, sum_empty_residual] using
      eventually_coeff_clear_full f g a _ hf hg (mixedNormal p.residual α β) s
  · simpa only [ite_eq_right hp] using eventually_coeff_clear_partial f g a _ _
      (p.poleOrder_le_of_residual_ne_nil Prod.snd hlen hp) hf hg (mixedNormal p.residual α β) s

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickMatchingProduct
section
/-!
# Products of scalar contractions in a partial Wick matching

A multiplicative estimate for an individual pair extends to any signed
matching. The pole orders add. The numerator includes the permutation signs
from the positions of the two fields that are contracted.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion.Matching

open LaurentPolynomial
noncomputable section

/-- Lift a multiplicative scalar-kernel estimate to the signed weight of a
matching. Constant Laurent polynomials have order zero. -/
theorem weight_product_estimate {α : Type*} (mode : α → ℕ)
    (R : ℕ → ℤ → (ℕ → LaurentPolynomial ℤ) → Prop)
    (hC : ∀ c, R 0 c (fun _ ↦ C c))
    (hmul : ∀ {i j c d f g}, R i c f → R j d g → R (i+j) (c*d) (fun N ↦ f N * g N))
    (num : α → α → ℤ) (kern : ℕ → α → α → LaurentPolynomial ℤ)
    (l r : List α) (p : Matching l r)
    (hatom : ∀ x ∈ l, ∀ y ∈ r, R (mode x + mode y + 1) (num x y) (fun N ↦ kern N x y)) :
    R (p.poleOrder mode) (p.weight num) (fun N ↦ p.weight (kern N)) := by
  induction l generalizing r with
  | nil => simpa [poleOrder, weight] using hC 1
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · exact ih _ p (fun y hy ↦ hatom y (List.mem_cons_of_mem _ hy))
    · have htail := ih _ p (fun y hy z hz ↦
        hatom y (List.mem_cons_of_mem _ hy) z (List.mem_of_mem_eraseIdx hz))
      have hpair := hatom x List.mem_cons_self _ (List.getElem_mem j.isLt)
      have hsign := hC (((-1:ℤ)^l.length) * ((-1:ℤ)^j.val))
      have hprod := hmul (hmul hsign hpair) htail
      simpa only [poleOrder, weight, Nat.zero_add, map_mul, map_pow, map_neg, map_one,
        mul_assoc] using hprod

end
end Fermion.Matching

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickDeterminant
section
/-! # The full contractions in the fermionic crossing identity

In a complete matching the first field must be contracted. Removing this
field and its partner is precisely the minor occurring in Laplace expansion.
The signs from moving past fields of the left block total a triangular number.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open scoped BigOperators

variable {α k : Type*} [CommRing k]

/-- Scalar contribution of the Wick matchings with no unmatched fields. -/
def fullContractions (κ : α → α → k) (l r : List α) : k :=
  ∑ p : Matching l r, if p.residual.isEmpty then p.weight κ else 0

theorem fullContractions_cons (κ : α → α → k) (x : α) (l r : List α) :
    fullContractions κ (x :: l) r =
      ∑ j : Fin r.length, ((-1 : k) ^ l.length * ((-1 : k) ^ j.val * κ x r[j.val])) *
        fullContractions κ l (r.eraseIdx j.val) := by
  unfold fullContractions
  change (∑ p : Matching l r ⊕ (Σ j : Fin r.length, Matching l (r.eraseIdx j.val)), _) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp [Matching.residual, Matching.weight, Finset.mul_sum, mul_ite]

private theorem eraseIdx_ofFn {n : ℕ} (r : Fin (n+1) → α) (j : Fin (n+1)) :
    (List.ofFn r).eraseIdx j.val = List.ofFn (fun t ↦ r (j.succAbove t)) := by
  have hj : j.val < (List.ofFn r).length := by simpa using j.isLt
  apply List.ext_getElem
  · rw [List.length_eraseIdx_of_lt hj, List.length_ofFn, List.length_ofFn]; omega
  · intro i hi hi'
    have hin : i < n := by simpa using hi'
    let t : Fin n := ⟨i,hin⟩
    by_cases h : i < j.val
    · rw [List.getElem_eraseIdx_of_lt hi h]
      simp only [List.getElem_ofFn]
      exact congrArg r (j.succAbove_of_castSucc_lt t h).symm
    · rw [List.getElem_eraseIdx_of_ge hi (Nat.le_of_not_gt h)]
      simp only [List.getElem_ofFn]
      exact congrArg r (j.succAbove_of_le_castSucc t (Nat.le_of_not_gt h)).symm

private theorem fullContractions_step (κ : α → α → k) {n : ℕ}
    (l r : Fin (n+1) → α) :
    fullContractions κ (List.ofFn l) (List.ofFn r) =
      ∑ j : Fin (n+1), ((-1 : k)^n * ((-1 : k)^j.val * κ (l 0) (r j))) *
        fullContractions κ (List.ofFn (fun t ↦ l t.succ)) (List.ofFn (fun t ↦ r (j.succAbove t))) := by
  rw [List.ofFn_succ (f := l), fullContractions_cons]
  apply Fintype.sum_equiv (finCongr (List.length_ofFn (f := r)))
  intro j
  let s : Fin (n+1) := ⟨j.val, by simpa using j.isLt⟩
  simp only [List.length_ofFn, List.getElem_ofFn]
  rw [show (List.ofFn r).eraseIdx j.val = List.ofFn (fun t ↦ r (s.succAbove t)) from
    eraseIdx_ofFn r s]
  rfl

/-- Complete matchings contribute the determinant of the matrix of pairings,
with one sign for each interchange in interleaving the two blocks. -/
theorem fullContractions_eq_det (κ : α → α → k) (n : ℕ) (l r : Fin n → α) :
    fullContractions κ (List.ofFn l) (List.ofFn r) =
      (-1 : k) ^ n.choose 2 * (Matrix.of (fun i j ↦ κ (l i) (r j))).det := by
  induction n with
  | zero =>
    rw [Matrix.det_isEmpty, Nat.choose_eq_zero_of_lt (by decide : 0 < 2), pow_zero, mul_one]
    change (∑ _ : Unit, (1 : k)) = 1
    simp
  | succ n ih =>
    rw [fullContractions_step, Matrix.det_succ_row_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih, Nat.choose_succ_succ]
    simp only [Nat.choose_one_right, pow_add, Matrix.of_apply]
    rw [show (Matrix.of (fun i j ↦ κ (l i) (r j))).submatrix Fin.succ j.succAbove =
      Matrix.of (fun i s ↦ κ (l i.succ) (r (j.succAbove s))) from rfl]
    ring

private theorem sorted_ofFn (S : Finset ℕ) {n : ℕ} (h : S.card = n) :
    S.sort (· ≤ ·) = List.ofFn (S.orderEmbOfFin h) := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi hi'
    simp [Finset.orderEmbOfFin_apply]

/-- For two equal-cardinality occupation states, the scalar from the full
contractions is the manuscript's signed integral Pascal minor. -/
theorem fullContractions_kernelNumerator (I J : Finset ℕ) (h : J.card = I.card) :
    fullContractions kernelNumerator (I.sort (· ≤ ·)) (J.sort (· ≤ ·)) = pairing I J := by
  rw [sorted_ofFn I rfl, sorted_ofFn J h, fullContractions_eq_det]
  let A : Matrix (Fin I.card) (Fin I.card) ℤ :=
    Matrix.of (fun i j ↦ ((I.orderEmbOfFin rfl i + J.orderEmbOfFin h j).choose
      (I.orderEmbOfFin rfl i) : ℤ))
  let v (i : Fin I.card) : ℤ := (-1) ^ I.orderEmbOfFin rfl i
  change _ * (Matrix.of (fun i j ↦ v i * A i j)).det = _
  rw [Matrix.det_mul_column, pairing, stateMinor, dite_eq_left h, pairingSign, pow_add]
  have hs : (∑ i : Fin I.card, I.orderEmbOfFin rfl i) = ∑ i ∈ I, i := by
    conv_rhs => rw [← I.map_orderEmbOfFin_univ rfl]
    rw [Finset.sum_map]; rfl
  change _ * ((∏ i, (-1 : ℤ) ^ I.orderEmbOfFin rfl i) * A.det) = _ * A.det
  rw [Finset.prod_pow_eq_pow_sum, hs, mul_assoc]

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickPairing
section
/-! # Full contractions of the two tagged field blocks -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

/-- Independently relabeling the two words pulls the scalar kernel back
along the two relabelings. -/
theorem fullContractions_map {α β R : Type*} [CommRing R] (κ : β → β → R)
    (f g : α → β) (l r : List α) :
    fullContractions κ (l.map f) (r.map g) =
      fullContractions (fun x y ↦ κ (f x) (g y)) l r := by
  induction l generalizing r with
  | nil =>
    change (∑ _ : Unit, if (r.map g).isEmpty then (1 : R) else 0) =
      ∑ _ : Unit, if r.isEmpty then (1 : R) else 0
    simp
  | cons x l ih =>
    simp only [List.map_cons, fullContractions_cons]
    apply Fintype.sum_equiv (finCongr (List.length_map (f := g)))
    intro j
    simp only [List.length_map, List.getElem_map, List.eraseIdx_map, ih]
    rfl

/-- The field's Boolean tag selects its formal variable. The numerator of
a contracted pair depends only on the two derivative orders. -/
theorem fullContractions_tagged_kernelNumerator (I J : Finset ℕ) (h : J.card = I.card)
    (first second : Bool) :
    fullContractions (fun f g : Bool × ℕ ↦ kernelNumerator f.2 g.2)
      ((I.sort (· ≤ ·)).map (fun i ↦ (first, i)))
      ((J.sort (· ≤ ·)).map (fun j ↦ (second, j))) = pairing I J := by
  rw [fullContractions_map]
  exact fullContractions_kernelNumerator I J h

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.PascalTriangular
section
/-! # The energy filtration of the exterior Pascal matrix -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Finset Matrix

/-- A principal minor is lower triangular with every diagonal entry equal to one. -/
@[simp] theorem pascalMinor_self (I : Finset ℕ) : pascalMinor I I = 1 := by
  classical
  unfold pascalMinor stateMinor
  rw [dite_eq_left rfl]
  rw [Matrix.det_of_isLowerTriangular]
  · simp
  · intro i j hij
    change i < j at hij
    simp [Nat.choose_eq_zero_of_lt ((I.orderEmbOfFin rfl).strictMono hij)]

private theorem weight_enumeration (S : Finset ℕ) {k : ℕ} (h : S.card = k) :
    weight S = ∑ i : Fin k, (2 * S.orderEmbOfFin h i + 1) := by
  calc
    weight S = ∑ j ∈ univ.map (S.orderEmbOfFin h).toEmbedding, (2*j + 1) := by
      rw [S.map_orderEmbOfFin_univ]
      rfl
    _ = _ := sum_map _ _ _

/-- In any nonzero Pascal minor, either the occupation sets coincide or the
column occupation has strictly smaller energy than the row occupation. -/
theorem eq_or_weight_lt_of_pascalMinor_ne_zero {I J : Finset ℕ} (h : pascalMinor I J ≠ 0) :
    I = J ∨ weight J < weight I := by
  classical
  by_cases hc : J.card = I.card
  · simp only [pascalMinor, stateMinor, dite_eq_left hc, Matrix.det_apply', Matrix.of_apply] at h
    obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero h
    have hle (i : Fin I.card) : J.orderEmbOfFin hc i ≤ I.orderEmbOfFin rfl (σ i) := by
      by_contra! hn
      have hz := prod_eq_zero (s := univ) (mem_univ i)
        (f := fun j : Fin I.card ↦ (((I.orderEmbOfFin rfl (σ j)).choose (J.orderEmbOfFin hc j)) : ℤ))
        (by simp [Nat.choose_eq_zero_of_lt hn])
      exact hσ (by simp [hz])
    by_cases heq : ∀ i, J.orderEmbOfFin hc i = I.orderEmbOfFin rfl (σ i)
    · left
      symm
      apply eq_of_subset_of_card_le _ hc.ge
      intro n hn
      obtain ⟨i, hi⟩ := (J.orderIsoOfFin hc).surjective ⟨n, hn⟩
      have hi' : J.orderEmbOfFin hc i = n := congrArg Subtype.val hi
      rw [← hi', heq]
      exact I.orderEmbOfFin_mem rfl _
    · right
      push Not at heq
      obtain ⟨i, hi⟩ := heq
      rw [weight_enumeration J hc, weight_enumeration I rfl,
        ← Equiv.sum_comp σ (fun j ↦ 2 * I.orderEmbOfFin rfl j + 1)]
      apply sum_lt_sum (fun j _ ↦ by have := hle j; omega)
      exact ⟨i, mem_univ i, by have := hle i; omega⟩
  · simp [pascalMinor, stateMinor, hc] at h

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0062x2
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.FermionCutoff
section
/-!
# Finite truncations of the fermionic coefficient identity

For each multiplier monomial the matrix product in one order uses an
intermediate state of doubled energy at most `E+H+2s`. The reversed order
uses at most `E+H-2s`. These estimates apply directly to the integral field
coefficients, including cutoffs below zero.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Finset Filter
open scoped BigOperators

/-- The entrywise field identity after a sufficiently large finite cutoff
on occupied modes. The threshold may depend on the specific coefficients. -/
def TruncatedIdentity : Prop :=
  ∀ (i j α β : State) (_ : i.Nonempty) (_ : i.card = j.card) (s : ℤ),
    let L := order (weight i) (weight j)
    ∀ᶠ N : ℕ in atTop,
      pairing i j * (if α = β then 1 else 0) =
        ∑ a ∈ range (L+1), multiplier L a *
          ((∑ k ∈ (range N).powerset, blockMode i (-s-1-L+a) α k * blockMode j (s-a) k β) -
            (-1)^(i.card*j.card) * ∑ k ∈ (range N).powerset,
              blockMode j (s-a) α k * blockMode i (-s-1-L+a) k β)

private theorem states_subset {B : ℤ} {N : ℕ} (hN : B ≤ N) :
    states B ⊆ (range N).powerset := by
  intro S hS
  apply mem_powerset.mpr
  intro i hi
  have hw := mem_states.mp hS
  exact mem_range.mpr ((mode_lt_weight hi).trans_le (by omega))

/-- Mode cutoff and intermediate-energy cutoff give the same weighted matrix
entry. Only modes occupied by the field inputs and outputs can contribute. -/
theorem coefficientIdentity_of_truncated (h : TruncatedIdentity) :
    CoefficientIdentity pairing blockMode := by
  intro H E s i j hij α β
  have hi := label_weight_le i
  have hj := label_weight_le j
  have hβ := mem_states.mp β.property
  let L := order (weight i.val) (weight j.val)
  have hL : L ≤ H := by dsimp [L, order]; omega
  obtain ⟨N, hN, hN'⟩ := ((h i.val j.val α.val β.val (label_nonempty i) hij s).and
    (eventually_ge_atTop (max (E+H+2*s).toNat (E+H-2*s).toNat))).exists
  let term (U V : Finset State) (a : ℕ) : ℤ := multiplier L a *
    ((∑ k ∈ U, blockMode i.val (-s-1-L+a) α.val k * blockMode j.val (s-a) k β.val) -
      (-1)^(i.val.card*j.val.card) * ∑ k ∈ V,
        blockMode j.val (s-a) α.val k * blockMode i.val (-s-1-L+a) k β.val)
  have hc : α = β ↔ α.val = β.val := Subtype.ext_iff
  rw [if_congr hc rfl rfl, hN]
  dsimp only
  trans ∑ a : Fin (H+1), term (states (E+H+2*s)) (states (E+H-2*s)) a.val
  swap
  · apply sum_congr rfl
    intro a _
    dsimp only [term]
    rw [sum_coe_sort (states (E+H+2*s)) (fun k ↦ blockMode i.val (-s-1-L+a) α.val k *
      blockMode j.val (s-a) k β.val),
      sum_coe_sort (states (E+H-2*s)) (fun k ↦ blockMode j.val (s-a) α.val k *
        blockMode i.val (-s-1-L+a) k β.val)]
  rw [Fin.sum_univ_eq_sum_range]
  apply Finset.sum_subset_zero_on_sdiff (range_mono (Nat.succ_le_succ hL))
  · intro a ha
    have hla : L < a := by
      have hn := (mem_sdiff.mp ha).2
      simpa only [mem_range, not_lt, Nat.succ_le_iff] using hn
    simp [term, multiplier, Nat.choose_eq_zero_of_lt hla]
  · intro a ha
    have haL := mem_range_succ_iff.mp ha
    dsimp only [term]
    congr 1
    congr 1
    · apply (sum_subset (states_subset (B := E+H+2*s) (by omega)) ?_).symm
      intro k _ hk
      rw [mem_states] at hk
      by_cases hmk : blockMode j.val (s-a) k β.val = 0
      · simp [hmk]
      · have hw := weight_eq_of_blockMode_ne_zero hmk
        omega
    · congr 1
      apply (sum_subset (states_subset (B := E+H-2*s) (by omega)) ?_).symm
      intro k _ hk
      rw [mem_states] at hk
      by_cases hmk : blockMode i.val (-s-1-L+a) k β.val = 0
      · exact mul_eq_zero_of_right _ hmk
      · have hw := weight_eq_of_blockMode_ne_zero hmk
        omega

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.FermionBalanced
section
/-! # Energy conservation in the truncated crossing identity -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Finset
open scoped BigOperators

/-- The finite supercommutator entry, including its binomial multiplier. -/
noncomputable def truncatedRhs (i j α β : State) (s : ℤ) (N : ℕ) : ℤ :=
  let L := order (weight i) (weight j)
  ∑ a ∈ range (L+1), multiplier L a *
    ((∑ k ∈ (range N).powerset, blockMode i (-s-1-L+a) α k * blockMode j (s-a) k β) -
      (-1)^(i.card*j.card) * ∑ k ∈ (range N).powerset,
        blockMode j (s-a) α k * blockMode i (-s-1-L+a) k β)

/-- The two field weights determine the multiplier degree exactly. -/
theorem two_mul_order_add {i j : State} (hi : i.Nonempty) (hij : i.card = j.card) :
    2 * (order (weight i) (weight j) : ℤ) + 2 = (weight i : ℤ) + weight j := by
  have hw (S : State) : weight S = 2 * ∑ k ∈ S, k + S.card := by
    simp [weight, sum_add_distrib, mul_sum]
  have hp := card_pos.mpr hi
  simp only [order, hw]
  omega

/-- Each product order preserves total energy after extracting the two modes. -/
theorem truncatedRhs_eq_zero_of_weight_ne {i j α β : State}
    (hi : i.Nonempty) (hij : i.card = j.card) (hαβ : weight α ≠ weight β)
    (s : ℤ) (N : ℕ) : truncatedRhs i j α β s N = 0 := by
  let L := order (weight i) (weight j)
  have hL : 2 * (L : ℤ) + 2 = (weight i : ℤ) + weight j := two_mul_order_add hi hij
  have hz {I J : State} {b c : ℤ} (h : (weight I : ℤ) + weight J + 2*(b+c) = 0) :
      ∑ k ∈ (range N).powerset, blockMode I b α k * blockMode J c k β = 0 := by
    apply sum_eq_zero
    intro k _
    by_contra hne
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hne
    have hα := weight_eq_of_blockMode_ne_zero h₁
    have hβ := weight_eq_of_blockMode_ne_zero h₂
    omega
  unfold truncatedRhs
  dsimp only
  apply sum_eq_zero
  intro a _
  change multiplier L a * _ = 0
  rw [hz (I := i) (J := j) (b := -s-1-L+a) (c := s-a) (by omega),
      hz (I := j) (J := i) (b := s-a) (c := -s-1-L+a) (by omega)]
  simp

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.FermionScales
section
/-! # Logarithmic dimensions of the shifted fermionic crossing

At quadratic cutoffs the state-count asymptotic gives linear logarithmic
dimensions. Rounding the cutoffs and shifting the two intermediate energies
gives the two different square-root rates.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace Fermion

open Filter Real
open scoped Topology

private abbrev countCoefficient : ℝ := 2 * √fermionFreeEnergy / log 2

private theorem countCoefficient_pos : 0 < countCoefficient :=
  div_pos (mul_pos (by norm_num) (sqrt_pos.mpr fermionFreeEnergy_pos)) (log_pos (by norm_num))

private theorem tendsto_natCast_sq :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
  (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop

private theorem tendsto_floor_scaled (a : ℝ) :
    Tendsto (fun n : ℕ ↦ (⌊a * (n : ℝ) ^ 2⌋ : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a) := by
  have he : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_sq
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub he)
    (tendsto_const_nhds (x := a))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ hn', sub_mul, inv_mul_cancel₀ hn'.ne']
    linarith [Int.lt_floor_add_one (a * (n : ℝ)^2)]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)

/-- A positive quadratic energy rate determines the normalized logarithmic
state count, including for signed integer cutoffs which are eventually positive. -/
private theorem tendsto_states_log {B : ℕ → ℤ} {w : ℝ} (hw : 0 < w)
    (hB : Tendsto (fun n : ℕ ↦ (B n : ℝ) / 2 / (n : ℝ)^2) atTop
      (𝓝 (w / countCoefficient ^ 2))) :
    Tendsto (fun n : ℕ ↦ logb 2 ((states (B n)).card) / n) atTop (𝓝 (√w)) := by
  have hc := countCoefficient_pos
  let X (n : ℕ) : ℝ := (B n : ℝ) / 2
  have hp : 0 < w / countCoefficient ^ 2 := by positivity
  have hX : Tendsto X atTop atTop := by
    refine (hB.pos_mul_atTop hp tendsto_natCast_sq).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (by positivity)
  have hs : Tendsto (fun n : ℕ ↦ √(X n) / n) atTop (𝓝 (√w / countCoefficient)) := by
    simpa only [Real.sqrt_div (show 0 ≤ w from hw.le), Real.sqrt_sq hc.le,
      Real.sqrt_div' _ (sq_nonneg (_ : ℝ)), Real.sqrt_sq (Nat.cast_nonneg _)] using hB.sqrt
  have ha := (tendsto_logb_fermionCount_div_sqrt.comp hX).mul hs
  change Tendsto _ _ (𝓝 (countCoefficient * (√w / countCoefficient))) at ha
  rw [show countCoefficient * (√w / countCoefficient) = √w by rw [mul_comm, div_mul_cancel₀ _ hc.ne']] at ha
  refine ha.congr' ?_
  filter_upwards [hX.eventually_gt_atTop 0] with n hn
  change logb 2 (fermionCount (X n)) / √(X n) * (√(X n) / n) = _
  rw [states_eq_fermionStates]
  unfold fermionCount
  field_simp [ne_of_gt (sqrt_pos.mpr hn)]
  rfl

private def scaledCutoff (x : ℝ) (n : ℕ) : ℕ :=
  ⌊(2 * x ^ 2 / countCoefficient ^ 2) * (n : ℝ) ^ 2⌋₊

private def scaledShift (δ : ℝ) (n : ℕ) : ℤ :=
  ⌊(δ / countCoefficient ^ 2) * (n : ℝ) ^ 2⌋

private theorem scaledCutoff_le (x : ℝ) (n : ℕ) :
    (scaledCutoff x n : ℝ) ≤ (2 * x ^ 2 / countCoefficient ^ 2) * (n : ℝ)^2 :=
  Nat.floor_le (by positivity)

private theorem tendsto_scaledCutoff (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (scaledCutoff x n : ℝ) / 2 / (n : ℝ)^2) atTop
      (𝓝 (x ^ 2 / countCoefficient ^ 2)) := by
  have h := ((tendsto_nat_floor_mul_div_atTop
    (show 0 ≤ 2 * x ^ 2 / countCoefficient ^ 2 by positivity)).comp tendsto_natCast_sq).div_const 2
  convert h using 1
  · funext n
    dsimp [scaledCutoff]
    ring
  · congr 1
    ring

private theorem tendsto_scaledShift (δ : ℝ) :
    Tendsto (fun n : ℕ ↦ (scaledShift δ n : ℝ) / (n : ℝ)^2) atTop
      (𝓝 (δ / countCoefficient ^ 2)) :=
  tendsto_floor_scaled _

private theorem tendsto_shifted_cutoffs (t u δ : ℝ) :
    Tendsto (fun n : ℕ ↦ (((scaledCutoff u n : ℤ) + scaledCutoff t n +
      2 * scaledShift δ n : ℤ) : ℝ) / 2 / (n : ℝ)^2) atTop
        (𝓝 ((t^2 + u^2 + δ) / countCoefficient ^ 2)) ∧
    Tendsto (fun n : ℕ ↦ (((scaledCutoff u n : ℤ) + scaledCutoff t n -
      2 * scaledShift δ n : ℤ) : ℝ) / 2 / (n : ℝ)^2) atTop
        (𝓝 ((t^2 + u^2 - δ) / countCoefficient ^ 2)) := by
  have h := (tendsto_scaledCutoff t).add (tendsto_scaledCutoff u)
  constructor
  · convert h.add (tendsto_scaledShift δ) using 1
    · funext n
      push_cast
      ring
    · congr 1
      ring
  · convert h.sub (tendsto_scaledShift δ) using 1
    · funext n
      push_cast
      ring
    · congr 1
      ring

private theorem eventually_dim_pos {D : ℕ → ℕ} {l : ℝ} (hl : 0 < l)
    (h : Tendsto (fun n : ℕ ↦ logb 2 (D n) / n) atTop (𝓝 l)) :
    ∀ᶠ n in atTop, 0 < D n := by
  filter_upwards [h.eventually_const_lt hl] with n hn
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h] at hn

private theorem tendsto_logb_product {D Q : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (hD : Tendsto (fun n : ℕ ↦ logb 2 (D n) / n) atTop (𝓝 w))
    (hQ : Tendsto (fun n : ℕ ↦ logb 2 (Q n) / n) atTop (𝓝 0)) (hq : ∀ n, 0 < Q n) :
    Tendsto (fun n : ℕ ↦ logb 2 (Q n * D n : ℕ) / n) atTop (𝓝 w) := by
  refine (by simpa using hQ.add hD : Tendsto _ _ (𝓝 w)).congr' ?_
  filter_upwards [eventually_dim_pos hw hD] with n hn
  simp only [Nat.cast_mul, logb_mul (b := 2) (x := (Q n : ℝ)) (y := (D n : ℝ))
    (by exact_mod_cast (hq n).ne') (by exact_mod_cast hn.ne'), add_div]

/-- The label and state dimensions have the prescribed rates, and the two
tagged intermediate state spaces have the shifted square-root rates. -/
theorem exists_scaled_dimensions (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hlo : -(t^2 + u^2) < δ) (hhi : δ < t^2 + u^2) :
    ∃ (H E : ℕ → ℕ) (s : ℕ → ℤ),
      (∀ᶠ n in atTop, 0 < Fintype.card (Label (H n)) ∧ 0 < (states (E n)).card) ∧
      Tendsto (fun n : ℕ ↦ logb 2 (Fintype.card (Label (H n))) / n) atTop (𝓝 t) ∧
      Tendsto (fun n : ℕ ↦ logb 2 ((states (E n)).card) / n) atTop (𝓝 u) ∧
      Tendsto (fun n : ℕ ↦ logb 2 (((H n+1)^3 * (states ((E n : ℤ) + H n + 2*s n)).card : ℕ)) / n)
        atTop (𝓝 (√(t^2 + u^2 + δ))) ∧
      Tendsto (fun n : ℕ ↦ logb 2 (((H n+1)^3 * (states ((E n : ℤ) + H n - 2*s n)).card : ℕ)) / n)
        atTop (𝓝 (√(t^2 + u^2 - δ))) := by
  let H := scaledCutoff t
  let E := scaledCutoff u
  let s := scaledShift δ
  have hstate (x : ℝ) (hx : 0 < x) :
      Tendsto (fun n : ℕ ↦ logb 2 ((states (scaledCutoff x n)).card) / n) atTop (𝓝 x) := by
    have hx' := @tendsto_states_log (fun n ↦ (scaledCutoff x n : ℤ)) (x^2) (by positivity)
      (by simpa only [Int.cast_natCast] using tendsto_scaledCutoff x)
    simpa only [sqrt_sq hx.le] using hx'
  have hlabel := tendsto_label_log_of_states ht (hstate t ht)
  have htag := tendsto_logb_cube_overhead (by positivity : 0 ≤ 2 * t^2 / countCoefficient^2)
    (scaledCutoff_le t)
  obtain ⟨hp, hm⟩ := tendsto_shifted_cutoffs t u δ
  refine ⟨H, E, s, (eventually_dim_pos ht hlabel).and (eventually_dim_pos hu (hstate u hu)),
    hlabel, hstate u hu, ?_, ?_⟩
  · exact tendsto_logb_product (sqrt_pos.mpr (by linarith)) (tendsto_states_log (by linarith) hp)
      (by simpa only [H, Nat.cast_pow] using htag) (fun _ ↦ by positivity)
  · exact tendsto_logb_product (sqrt_pos.mpr (by linarith)) (tendsto_states_log (by linarith) hm)
      (by simpa only [H, Nat.cast_pow] using htag) (fun _ ↦ by positivity)

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Convex.FiniteConeClosed
section
namespace OAI

/-!
# Closed finitely generated cones
-/

open Topology

namespace MatrixMultiplication.AuxiliarySeparation

/-- A finite conic combination is a sum with nonnegative coefficients. -/
theorem mem_pointedCone_hull_range_iff {I E : Type*} [Fintype I]
    [AddCommGroup E] [Module ℝ E] (A : I → E) (x : E) :
    x ∈ PointedCone.hull ℝ (Set.range A) ↔
      ∃ c : I → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • A i = x := by
  rw [PointedCone.hull, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun i ↦ (c i : ℝ), fun i ↦ (c i).2, hc⟩
  · rintro ⟨c, hc, hcx⟩
    exact ⟨fun i ↦ ⟨c i, hc i⟩, hcx⟩

/-- The cone spanned by a finite linearly independent family is closed. -/
theorem isClosed_pointedCone_hull_range_of_linearIndependent
    {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : I → E) (hA : LinearIndependent ℝ A) :
    IsClosed (PointedCone.hull ℝ (Set.range A) : Set E) := by
  let f := Fintype.linearCombination ℝ A
  have hf : IsClosedEmbedding f :=
    LinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.mpr hA.fintypeLinearCombination_injective)
  have hnonneg : IsClosed {c : I → ℝ | ∀ i, 0 ≤ c i} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun i ↦ isClosed_le (continuous_const : Continuous fun _ : I → ℝ ↦ (0 : ℝ)) (continuous_apply i)
  have heq : (PointedCone.hull ℝ (Set.range A) : Set E) =
      f '' {c : I → ℝ | ∀ i, 0 ≤ c i} := by
    ext x
    change x ∈ PointedCone.hull ℝ (Set.range A) ↔ _
    rw [mem_pointedCone_hull_range_iff]
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    rfl
  rw [heq]
  exact hf.isClosedMap _ hnonneg

/-- A cone generated by a finite family of real vectors is closed. -/
theorem isClosed_pointedCone_hull_range
    {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : I → E) :
    IsClosed (PointedCone.hull ℝ (Set.range A) : Set E) := by
  classical
  let S := {s : Finset I // LinearIndependent ℝ (fun i : s ↦ A i)}
  have heq : (PointedCone.hull ℝ (Set.range A) : Set E) =
      ⋃ s : S, (PointedCone.hull ℝ (Set.range (fun i : s.1 ↦ A i)) : Set E) := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs, hx⟩ := exists_linearIndependent_subcone A hx
      exact Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hx⟩
    · intro hx
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx
      apply Submodule.span_mono _ hs
      rintro _ ⟨i, rfl⟩
      exact ⟨i.1, rfl⟩
  rw [heq]
  exact isClosed_iUnion_of_finite fun s : S ↦
    isClosed_pointedCone_hull_range_of_linearIndependent _ s.2

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

-- MODULE OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Convex.RationalCone
section
namespace OAI

/-!+# Rational nonnegative certificates

Finite rational linear systems with a nonnegative real solution have a
nonnegative rational solution. Affinely independent convex representations
allow a rational-linear projection to preserve the coefficients exactly.
-/

namespace MatrixMultiplication.AuxiliarySeparation

/-- Coordinatewise inclusion of rational vectors into real vectors. -/
def rationalVectorCast {J : Type*} (v : J → ℚ) : J → ℝ := fun j ↦ v j

@[simp] theorem rationalVectorCast_apply {J : Type*} (v : J → ℚ) (j : J) :
    rationalVectorCast v j = (v j : ℝ) := rfl

/-- In an affinely independent rational family, the coefficients of a real
convex representation of a rational point are rational. -/
theorem exists_rat_convex_weights_of_affineIndependent
    {I J : Type*} [Fintype I] (v : I → J → ℚ) (b : J → ℚ)
    (w : I → ℝ)
    (hpos : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (heq : ∑ i, w i • rationalVectorCast (v i) = rationalVectorCast b)
    (hind : AffineIndependent ℝ (fun i ↦ rationalVectorCast (v i))) :
    ∃ q : I → ℚ, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
      ∑ i, q i • v i = b := by
  classical
  obtain ⟨p, hp⟩ := exists_ratLinear_retraction
  have hpone : p 1 = 1 := by simpa using hp 1
  let q : I → ℚ := fun i ↦ p (w i)
  have hqsum : ∑ i, q i = 1 := by
    simpa only [q, map_sum, hpone] using congrArg p hsum
  have hqeq : ∑ i, q i • v i = b := by
    funext j
    have hj := congrFun heq j
    simp only [Finset.sum_apply, Pi.smul_apply, rationalVectorCast_apply,
      smul_eq_mul] at hj
    have hj' := congrArg p hj
    simp only [map_sum, hp] at hj'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    convert hj' using 1
    apply Finset.sum_congr rfl
    intro i _
    have hm := p.map_smul (v i j) (w i)
    simpa only [q, Rat.smul_def, smul_eq_mul, mul_comm] using hm.symm
  have hqsumReal : ∑ i, (q i : ℝ) = 1 := by exact_mod_cast hqsum
  have hqeqReal :
      ∑ i, (q i : ℝ) • rationalVectorCast (v i) = rationalVectorCast b := by
    funext j
    have hj := congrFun hqeq j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    simpa only [Finset.sum_apply, Pi.smul_apply, rationalVectorCast_apply,
      smul_eq_mul] using (show (∑ i, (q i : ℝ) * (v i j : ℝ)) = (b j : ℝ) by
        exact_mod_cast hj)
  have hqw : ∀ i, (q i : ℝ) = w i := by
    intro i
    exact hind.eq_of_sum_eq_sum (s := Finset.univ)
      (hqsumReal.trans hsum.symm) (hqeqReal.trans heq.symm) i (Finset.mem_univ i)
  refine ⟨q, ?_, hqsum, hqeq⟩
  intro i
  exact_mod_cast (hqw i ▸ hpos i : 0 ≤ (q i : ℝ))

/-- Taking the convex hull of rational vectors in real space does not create
new rational points. -/
theorem rationalVectorCast_mem_convexHull_descend
    {J : Type*} {s : Set (J → ℚ)} {b : J → ℚ}
    (h : rationalVectorCast b ∈ convexHull ℝ (rationalVectorCast '' s)) :
    b ∈ convexHull ℚ s := by
  classical
  obtain ⟨I, hI, z, w, hz, hind, hpos, hsum, heq⟩ :=
    eq_pos_convex_span_of_mem_convexHull h
  let : Fintype I := hI
  have hv : ∀ i, ∃ v ∈ s, rationalVectorCast v = z i := by
    intro i
    exact hz (Set.mem_range_self i)
  choose v hv hvc using hv
  obtain ⟨q, hqpos, hqsum, hqeq⟩ :=
    exists_rat_convex_weights_of_affineIndependent v b w (fun i ↦ (hpos i).le)
      hsum (by simpa only [hvc] using heq) (by simpa only [hvc] using hind)
  exact mem_convexHull_of_exists_fintype q v hqpos hqsum hv hqeq

/-- A rational point in the real cone generated by a finite rational family
already lies in the rational cone generated by that family. -/
theorem mem_rationalCone_of_nonneg_real_solution
    {I J : Type*} [Fintype I] (A : I → J → ℚ) (b : J → ℚ)
    (x : I → ℝ) (hxpos : ∀ i, 0 ≤ x i)
    (hxeq : ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    b ∈ PointedCone.hull ℚ (Set.range A) := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ i, x i)
  have hNpos : (0 : ℝ) < N :=
    (Finset.sum_nonneg fun i _ ↦ hxpos i).trans_lt hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hNrat : (N : ℚ) ≠ 0 := by exact_mod_cast hNne
  let scaled : J → ℚ := fun j ↦ b j / N
  let v : Option I → J → ℚ := fun i ↦ match i with
    | none => 0
    | some i => A i
  let w : Option I → ℝ := fun i ↦ match i with
    | none => 1 - (∑ i, x i) / N
    | some i => x i / N
  have hwpos : ∀ i, 0 ≤ w i := by
    intro i
    cases i with
    | none =>
      change 0 ≤ 1 - (∑ i, x i) / N
      exact sub_nonneg.mpr ((div_le_one hNpos).2 hN.le)
    | some i => exact div_nonneg (hxpos i) hNpos.le
  have hwsum : ∑ i, w i = 1 := by
    simp only [Fintype.sum_option, w, ← Finset.sum_div]
    ring
  have hweq : ∑ i, w i • rationalVectorCast (v i) = rationalVectorCast scaled := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_option, w, v, rationalVectorCast_apply, Pi.zero_apply,
      Rat.cast_zero, mul_zero, zero_add, scaled, Rat.cast_div, Rat.cast_natCast]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, hxeq]
  let s : Set (J → ℚ) := insert 0 (Set.range A)
  have hv : ∀ i, rationalVectorCast (v i) ∈ rationalVectorCast '' s := by
    intro i
    refine ⟨v i, ?_, rfl⟩
    cases i with
    | none => exact Set.mem_insert 0 _
    | some i => exact Set.mem_insert_of_mem 0 (Set.mem_range_self i)
  have hcReal : rationalVectorCast scaled ∈
      convexHull ℝ (rationalVectorCast '' s) :=
    mem_convexHull_of_exists_fintype w (fun i ↦ rationalVectorCast (v i))
      hwpos hwsum hv hweq
  have hcRat : scaled ∈ convexHull ℚ s :=
    rationalVectorCast_mem_convexHull_descend hcReal
  have hs : s ⊆ PointedCone.hull ℚ (Set.range A) := by
    intro a ha
    rcases ha with rfl | ha
    · exact Submodule.zero_mem _
    · exact PointedCone.subset_hull ha
  have hscaled : scaled ∈ PointedCone.hull ℚ (Set.range A) :=
    convexHull_min hs (PointedCone.convex _) hcRat
  have hscale : (N : ℚ) • scaled = b := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, scaled]
    field_simp
  rw [← hscale]
  exact PointedCone.smul_mem _ (Nat.cast_nonneg N) hscaled

/-- Nonnegative solvability of a finite rational linear system descends from
real coefficients to rational coefficients. The equation index type may be
infinite. -/
theorem exists_nonneg_rat_solution_of_real
    {I J : Type*} [Fintype I] (A : I → J → ℚ) (b : J → ℚ)
    (h : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    ∃ q : I → ℚ, (∀ i, 0 ≤ q i) ∧ ∀ j, ∑ i, q i * A i j = b j := by
  obtain ⟨x, hxpos, hxeq⟩ := h
  have hb := mem_rationalCone_of_nonneg_real_solution A b x hxpos hxeq
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℚ)).1 hb
  refine ⟨fun i ↦ (q i : ℚ), fun i ↦ (q i).property, ?_⟩
  intro j
  have hj := congrFun hq j
  simpa only [Finset.sum_apply, Pi.smul_apply, ← Nonneg.coe_smul, smul_eq_mul] using hj

/-- Clearing denominators turns a nonnegative real solution of a rational
system into a positive integer multiple with natural coefficients. -/
theorem exists_nat_scaled_solution_of_nonneg_real
    {I J : Type*} [Fintype I] (A : I → J → ℚ) (b : J → ℚ)
    (h : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℚ) * A i j = (D : ℚ) * b j := by
  obtain ⟨q, hqpos, hqeq⟩ := exists_nonneg_rat_solution_of_real A b h
  obtain ⟨D, hDpos, c, hc⟩ := exists_nat_mul_eq_nat q hqpos
  refine ⟨D, hDpos, c, fun j ↦ ?_⟩
  calc
    ∑ i, (c i : ℚ) * A i j = ∑ i, ((D : ℚ) * q i) * A i j := by simp only [hc]
    _ = (D : ℚ) * ∑ i, q i * A i j := by rw [Finset.mul_sum]; simp only [mul_assoc]
    _ = (D : ℚ) * b j := by rw [hqeq]

/-- Integer form of finite cone certificate extraction. This is the form used
when the selected additive relations have integral coefficients. -/
theorem exists_nat_scaled_int_solution_of_nonneg_real
    {I J : Type*} [Fintype I] (A : I → J → ℤ) (b : J → ℤ)
    (h : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℤ) * A i j = (D : ℤ) * b j := by
  obtain ⟨x, hxpos, hxeq⟩ := h
  obtain ⟨D, hDpos, c, hc⟩ :=
    exists_nat_scaled_solution_of_nonneg_real
      (fun i j ↦ (A i j : ℚ)) (fun j ↦ (b j : ℚ))
      ⟨x, hxpos, by simpa using hxeq⟩
  refine ⟨D, hDpos, c, fun j ↦ ?_⟩
  exact_mod_cast hc j

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

-- MODULE OAI.LinearAlgebra.MatrixMultiplication.ComplexArithmetic.Complexity
section
namespace OAI

/-! Complex arithmetic programs and asymptotic matrix multiplication costs. -/

noncomputable section

open scoped BigOperators

namespace MatrixMultiplication.Foundation

namespace Arithmetic

inductive Gate (Input Register : Type*) where
  | constant : ℂ → Gate Input Register
  | input : Input → Gate Input Register
  | add : Register → Register → Gate Input Register
  | sub : Register → Register → Gate Input Register
  | mul : Register → Register → Gate Input Register

namespace Gate

variable {Input Register : Type*}

def eval (inputs : Input → ℂ) (registers : Register → ℂ) : Gate Input Register → ℂ
  | .constant z => z
  | .input i => inputs i
  | .add i j => registers i + registers j
  | .sub i j => registers i - registers j
  | .mul i j => registers i * registers j

def cost : Gate Input Register → ℕ
  | .constant _ => 0
  | .input _ => 0
  | .add _ _ => 1
  | .sub _ _ => 1
  | .mul _ _ => 1

end Gate

inductive Program (Input : Type*) : ℕ → Type _ where
  | nil : Program Input 0
  | step {r : ℕ} : Program Input r → Gate Input (Fin r) → Program Input (r + 1)

namespace Program

variable {Input : Type*}

def eval : {r : ℕ} → Program Input r → (Input → ℂ) → Fin r → ℂ
  | 0, .nil, _ => Fin.elim0
  | _ + 1, .step p g, inputs =>
    Fin.cases (g.eval inputs (p.eval inputs)) (p.eval inputs)

def cost : {r : ℕ} → Program Input r → ℕ
  | 0, .nil => 0
  | _ + 1, .step p g => p.cost + g.cost

@[simp] theorem eval_step_zero {r : ℕ} (p : Program Input r)
    (g : Gate Input (Fin r)) (inputs : Input → ℂ) :
    (p.step g).eval inputs 0 = g.eval inputs (p.eval inputs) := rfl

@[simp] theorem eval_step_succ {r : ℕ} (p : Program Input r)
    (g : Gate Input (Fin r)) (inputs : Input → ℂ) (i : Fin r) :
    (p.step g).eval inputs i.succ = p.eval inputs i := rfl

@[simp] theorem cost_step {r : ℕ} (p : Program Input r)
    (g : Gate Input (Fin r)) : (p.step g).cost = p.cost + g.cost := rfl

end Program

abbrev MatrixInput (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n)

def matrixInputs {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : MatrixInput n → ℂ
  | .inl (i, j) => A i j
  | .inr (j, k) => B j k

structure MatrixAlgorithm (n : ℕ) where
  registers : ℕ
  program : Program (MatrixInput n) registers
  output : Fin n → Fin n → Fin registers

namespace MatrixAlgorithm

def eval {n : ℕ} (P : MatrixAlgorithm n)
    (A B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i k => P.program.eval (matrixInputs A B) (P.output i k)

def Correct {n : ℕ} (P : MatrixAlgorithm n) : Prop :=
  ∀ A B : Matrix (Fin n) (Fin n) ℂ, P.eval A B = A * B

def cost {n : ℕ} (P : MatrixAlgorithm n) : ℕ := P.program.cost

theorem correct_iff_entries {n : ℕ} (P : MatrixAlgorithm n) :
    P.Correct ↔ ∀ (A B : Matrix (Fin n) (Fin n) ℂ) (i k : Fin n),
      P.program.eval (matrixInputs A B) (P.output i k) = ∑ j, A i j * B j k := by
  constructor
  · intro h A B i k
    exact congrFun (congrFun (h A B) i) k
  · intro h A B
    funext i k
    exact h A B i k

end MatrixAlgorithm

def scalarAlgorithm : MatrixAlgorithm 1 where
  registers := 3
  program := ((Program.nil.step (.input (.inl (0, 0)))).step
    (.input (.inr (0, 0)))).step (.mul 1 0)
  output := fun _ _ => 0

theorem scalarAlgorithm_correct : scalarAlgorithm.Correct := by
  intro A B
  funext i k
  have hi : i = 0 := Subsingleton.elim _ _
  have hk : k = 0 := Subsingleton.elim _ _
  subst i
  subst k
  change A 0 0 * B 0 0 = (A * B) 0 0
  simp [Matrix.mul_apply]

@[simp] theorem scalarAlgorithm_cost : scalarAlgorithm.cost = 1 := rfl

def AdmissibleExponent (τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∃ P : MatrixAlgorithm n,
      P.Correct ∧ (P.cost : ℝ) ≤ C * (n : ℝ) ^ (τ + ε)

noncomputable def omega : ℝ := sInf {τ : ℝ | AdmissibleExponent τ}

end Arithmetic

namespace Tensor

def matrixMultiplication (a b c : ℕ) :
    Tensor ℂ (Fin a × Fin b) (Fin b × Fin c) (Fin c × Fin a) :=
  fun x y z => if x.2 = y.1 ∧ y.2 = z.1 ∧ z.2 = x.1 then 1 else 0

@[simp] theorem matrixMultiplication_matching (a b c : ℕ)
    (i : Fin a) (j : Fin b) (k : Fin c) :
    matrixMultiplication a b c (i, j) (j, k) (k, i) = 1 := by
  simp [matrixMultiplication]

end Tensor
end MatrixMultiplication.Foundation

end

end OAI
end

-- MODULE OAI.LinearAlgebra.MatrixMultiplication.Tensor.ComplexTensorBatching
section
namespace OAI

/-! Finite coefficient tensors and their algebraic transformations. -/

open scoped BigOperators

namespace MatrixMultiplication.Foundation
namespace Tensor

variable {K X Y Z U V W : Type*} [CommSemiring K]

def diagonal (ι : Type*) [DecidableEq ι] : Tensor K ι ι ι :=
  fun i j k => if i = j ∧ i = k then 1 else 0

theorem diagonal_rankAtMost (ι : Type*) [Fintype ι] [DecidableEq ι] :
    RankAtMost (diagonal (K := K) ι) (Fintype.card ι) := by
  let a : ι → ι → K := fun i j => if i = j then 1 else 0
  have heq : diagonal (K := K) ι =
      fun x y z => ∑ i, rankOne (a i) (a i) (a i) x y z := by
    funext x y z
    simp [diagonal, rankOne, a, mul_ite, ite_and]
    split_ifs <;> simp_all
  rw [heq]
  exact rankAtMost_sum_rankOne a a a

theorem RankAtMost.repeat_batch {S : Tensor K U V W} {k r R B : ℕ}
    (hbatch : RankAtMost (directSum (fun _ : Fin k => S)) r) (hfit : R ≤ B * k) :
    RankAtMost (directSum (fun _ : Fin R => S)) (B * r) := by
  classical
  let f : Fin R → Fin B × Fin k := fun i => finProdFinEquiv.symm (Fin.castLE hfit i)
  have hf : Function.Injective f := finProdFinEquiv.symm.injective.comp (Fin.castLE_injective hfit)
  have hbig := (diagonal_rankAtMost (K := K) (Fin B)).product hbatch
  simp only [Fintype.card_fin] at hbig
  rcases hbig with ⟨a, b, c, heq⟩
  let liftU : (Fin R × U) → Fin B × (Fin k × U) := fun x => ((f x.1).1, (f x.1).2, x.2)
  let liftV : (Fin R × V) → Fin B × (Fin k × V) := fun y => ((f y.1).1, (f y.1).2, y.2)
  let liftW : (Fin R × W) → Fin B × (Fin k × W) := fun z => ((f z.1).1, (f z.1).2, z.2)
  refine ⟨fun i x => a i (liftU x), fun i y => b i (liftV y),
    fun i z => c i (liftW z), ?_⟩
  funext x y z
  change directSum (fun _ : Fin R => S) x y z =
    ∑ i, rankOne (a i) (b i) (c i) (liftU x) (liftV y) (liftW z)
  have hentry := congrFun (congrFun (congrFun heq (liftU x)) (liftV y)) (liftW z)
  rw [← hentry]
  by_cases hxy : x.1 = y.1
  · by_cases hxz : x.1 = z.1
    · have hyz : y.1 = z.1 := hxy.symm.trans hxz
      simp [directSum, Tensor.product, diagonal, liftU, liftV, liftW, hxy, hyz]
    · have hn : f x.1 ≠ f z.1 := fun h => hxz (hf h)
      have hs : (f x.1).1 ≠ (f z.1).1 ∨ (f x.1).2 ≠ (f z.1).2 := by
        by_cases hfirst : (f x.1).1 = (f z.1).1
        · exact Or.inr (fun hsecond => hn (Prod.ext hfirst hsecond))
        · exact Or.inl hfirst
      rcases hs with hs | hs <;>
        simp [directSum, Tensor.product, diagonal, liftU, liftV, liftW, hxz, hs]
  · have hn : f x.1 ≠ f y.1 := fun h => hxy (hf h)
    have hs : (f x.1).1 ≠ (f y.1).1 ∨ (f x.1).2 ≠ (f y.1).2 := by
      by_cases hfirst : (f x.1).1 = (f y.1).1
      · exact Or.inr (fun hsecond => hn (Prod.ext hfirst hsecond))
      · exact Or.inl hfirst
    rcases hs with hs | hs <;>
      simp [directSum, Tensor.product, diagonal, liftU, liftV, liftW, hxy, hs]

theorem RankAtMost.batch_substitute [Fintype U] [Fintype V] [Fintype W]
    {T : Tensor K X Y Z} {S : Tensor K U V W} {r b : ℕ}
    (hT : RankAtMost T r)
    (hbatch : RankAtMost (directSum (fun _ : Fin r => S)) b) :
    RankAtMost (Tensor.product T S) b := by
  classical
  rcases hT with ⟨a, c, e, rfl⟩
  let A : (X × U) → (Fin r × U) → K :=
    fun x i => if x.2 = i.2 then a i.1 x.1 else 0
  let B : (Y × V) → (Fin r × V) → K :=
    fun y i => if y.2 = i.2 then c i.1 y.1 else 0
  let C : (Z × W) → (Fin r × W) → K :=
    fun z i => if z.2 = i.2 then e i.1 z.1 else 0
  have heq : Tensor.restrict A B C (directSum (fun _ : Fin r => S)) =
      Tensor.product (fun x y z => ∑ i, rankOne (a i) (c i) (e i) x y z) S := by
    funext x y z
    simp [Tensor.restrict, directSum, Tensor.product, rankOne, A, B, C,
      Fintype.sum_prod_type, ite_and, ite_mul, mul_ite, Finset.sum_mul]
  rw [← heq]
  exact hbatch.restrict A B C

theorem RankAtMost.batch_product [Fintype U] [Fintype V] [Fintype W]
    {T : Tensor K X Y Z} {S : Tensor K U V W} {R k r B : ℕ}
    (hT : RankAtMost T R)
    (hbatch : RankAtMost (directSum (fun _ : Fin k => S)) r)
    (hfit : R ≤ B * k) : RankAtMost (Tensor.product T S) (B * r) :=
  hT.batch_substitute (hbatch.repeat_batch hfit)

end Tensor
end MatrixMultiplication.Foundation

end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.DimensionLaw
section
/-! # Logarithmic dependence on wire dimension

Restricting a wire to fewer labels is monotone, and tensoring wires multiplies
the number of labels. Comparing powers with consecutive powers of two then
determines every positive-dimensional value from the binary wire.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Every nondecreasing wire price that adds on products of positive dimensions
equals its binary price times the logarithm of the dimension. -/
theorem dimension_price_eq_logb {p : ℕ → ℝ} (hmono : ∀ i j, 0 < i → i ≤ j → p i ≤ p j)
    (hone : p 1 = 0) (hmul : ∀ i j, 0 < i → 0 < j → p (i * j) = p i + p j)
    {q : ℕ} (hq : 0 < q) : p q = p 2 * Real.logb 2 q := by
  have hp (i : ℕ) (hi : 0 < i) (n : ℕ) : p (i ^ n) = n * p i := by
    induction n with
    | zero => simp [hone]
    | succ n ih => rw [pow_succ, hmul _ _ (pow_pos hi _) hi, ih, Nat.cast_succ, add_mul, one_mul]
  have hp2 : 0 ≤ p 2 := by simpa [hone] using hmono 1 2 (by decide) (by decide)
  have happrox (k : ℕ) : k * p q ≤ k * (p 2 * Real.logb 2 q) + p 2 ∧
      k * (p 2 * Real.logb 2 q) ≤ k * p q + p 2 := by
    let b := Nat.log 2 (q ^ k)
    have hlo : 2 ^ b ≤ q ^ k := Nat.pow_log_le_self _ (pow_pos hq _).ne'
    have hhi : q ^ k ≤ 2 ^ (b + 1) := (Nat.lt_pow_succ_log_self (by decide) _).le
    have hplo := hmono _ _ (pow_pos (by decide : 0 < 2) _) hlo
    have hphi := hmono _ _ (pow_pos hq _) hhi
    rw [hp _ (by decide) _, hp _ hq _] at hplo
    rw [hp _ hq _, hp _ (by decide) _, Nat.cast_add_one] at hphi
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (2 : ℝ) ^ b) (by exact_mod_cast hlo : (2 : ℝ)^b ≤ (q : ℝ)^k)
    have hu := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (q : ℝ)^k) (by exact_mod_cast hhi : (q : ℝ)^k ≤ (2 : ℝ)^(b+1))
    simp only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      Nat.cast_add_one, mul_one] at hl hu
    constructor <;> nlinarith only [hphi, hplo, mul_le_mul_of_nonneg_left hl hp2,
      mul_le_mul_of_nonneg_left hu hp2]
  apply eq_of_nat_mul_close (C := p 2)
  intro k
  rw [abs_le, mul_sub]
  obtain ⟨hu, hl⟩ := happrox k
  constructor <;> linarith

/-- Its multiplicative form applies to the normalized spectral value of a wire,
or of square matrix multiplication as a function of its order. -/
theorem dimension_value_eq_rpow {v : ℕ → ℝ} (hmono : Monotone v) (hone : v 1 = 1)
    (hmul : ∀ m n, v (m * n) = v m * v n) {q : ℕ} (hq : 0 < q) :
    v q = (q : ℝ) ^ (Real.logb 2 (v 2)) := by
  have hpos (n : ℕ) (hn : 0 < n) : 0 < v n := by
    have h := hmono (show 1 ≤ n from hn)
    linarith
  have h := dimension_price_eq_logb (p := fun n => Real.logb 2 (v n))
    (fun i j hi hij => Real.logb_le_logb_of_le (by norm_num) (hpos i hi) (hmono hij))
    (by simp [hone]) (fun i j hi hj => by rw [hmul, Real.logb_mul (hpos _ hi).ne' (hpos _ hj).ne']) hq
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hr := Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (hpos q hq)
  have hR := Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    (Real.rpow_pos_of_pos hq' (Real.logb 2 (v 2)))
  rw [Real.logb_rpow_eq_mul_logb_of_pos hq', ← h] at hR
  exact hr.symm.trans hR

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.IndependentSetPolynomial
section
/-! # Independent-set polynomials and their projections

The two endpoint maps give one orientation of every edge. The occupation
condition depends only on the unordered pair of endpoints.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace IndependentSetGraph

open scoped Classical BigOperators
variable {V E σ τ R : Type*} [CommSemiring R]

def independent (left right : E → V) (b : V → Bool) : Prop :=
  ∀ e, b (left e) = true → b (right e) ≠ true

def weightedSum [Fintype V] (left right : E → V) (w : V → Bool → R) : R :=
  ∑ b : V → Bool, if independent left right b then ∏ v, w v (b v) else 0

def polynomial (R : Type*) [CommSemiring R] [Fintype V] (left right : E → V) :
    MvPolynomial (V × Bool) R :=
  weightedSum left right (fun v b => MvPolynomial.X (v,b))

abbrev ProjectionAtom (R σ : Type*) := σ ⊕ R

def atomPolynomial (a : ProjectionAtom R σ) : MvPolynomial σ R :=
  a.elim MvPolynomial.X MvPolynomial.C

def project (p : σ → ProjectionAtom R τ) (f : MvPolynomial σ R) : MvPolynomial τ R :=
  MvPolynomial.aeval (fun i => atomPolynomial (p i)) f

@[simp] theorem project_X (p : σ → ProjectionAtom R τ) (i : σ) :
    project p (MvPolynomial.X i) = atomPolynomial (p i) := by simp [project]

@[simp] theorem project_C (p : σ → ProjectionAtom R τ) (c : R) :
    project p (MvPolynomial.C c) = MvPolynomial.C c := by simp [project]

theorem map_weightedSum {S : Type*} [CommSemiring S] [Fintype V] (φ : R →+* S)
    (left right : E → V) (w : V → Bool → R) :
    φ (weightedSum left right w) = weightedSum left right (fun v b => φ (w v b)) := by
  simp [weightedSum, map_sum, apply_ite, map_prod]

theorem project_polynomial [Fintype V] (p : V × Bool → ProjectionAtom R τ) (left right : E → V) :
    project p (polynomial R left right) =
      weightedSum left right (fun v b => atomPolynomial (p (v,b))) := by
  unfold project polynomial
  simp only [map_sum, weightedSum, apply_ite, map_prod, MvPolynomial.aeval_X, map_zero]

theorem polynomial_isHomogeneous [Fintype V] (left right : E → V) :
    (polynomial R left right).IsHomogeneous (Fintype.card V) := by
  unfold polynomial weightedSum
  apply MvPolynomial.IsHomogeneous.sum
  intro b _
  split
  · simpa using MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ : V => 1)
      (fun i _ => MvPolynomial.isHomogeneous_X (R := R) (i, b i))
  · exact MvPolynomial.isHomogeneous_zero _ _ _

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTreeTables
section
/-! # Pairing the state channels of a triangulated patch -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace PlanarPatch

open scoped BigOperators

/-- A channel index records the two endpoint states of an edge. -/
def statePair (A B : Type*) [Fintype A] [Fintype B] :
    Fin (Fintype.card (A × B)) ≃ A × B := (Fintype.equivFin (A × B)).symm

variable {K : Type*} [CommSemiring K]

/-- The triangle contraction table on the numbered channels of the three edges. -/
def pairingTable {A : Type*} (B : Type*) {C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (E : A → C → K) : TriTable K (Fintype.card (A × C))
      (Fintype.card (A × B)) (Fintype.card (B × C)) :=
  fun u v w ↦ triangleTable E (statePair A C u) (statePair A B v) (statePair B C w)

/-- Contracting the two child channels sums exactly once over the middle state. -/
theorem triEval_pairingTable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (E : A → C → K) (V : A → B → K) (W : B → C → K) (u : Fin (Fintype.card (A × C))) :
    triEval (pairingTable B E) (fun v ↦ V (statePair A B v).1 (statePair A B v).2)
      (fun w ↦ W (statePair B C w).1 (statePair B C w).2) u =
      E (statePair A C u).1 (statePair A C u).2 *
        ∑ z : B, V (statePair A C u).1 z * W z (statePair A C u).2 := by
  rw [← contract_triangleTable E V W]
  unfold triEval pairingTable
  apply Fintype.sum_equiv (statePair A B)
  intro v
  apply Fintype.sum_equiv (statePair B C)
  intro w
  rfl

end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.PriceSelection
section
/-!
# Doubling via the normalized spectrum

The rank bound makes the space of normalized spectral points compact. On the
multiplicative monoid of nonzero tensors, taking logarithms gives additive
real-valued maps. The subsequent selection argument uses the restriction
expansion from strict comparison and the permutation-stretch estimate.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section
open scoped NNReal

variable {A : Type*} [CommSemiring A] {res : A → A → Prop} {P : Submonoid A}

/-- The log price is nonnegative because every nonzero tensor restricts to the unit. -/
theorem one_le_spectral_value (f : normalizedSpectrum res) {t : A} (ht : res 1 t) :
    1 ≤ f.val t := by
  simpa only [f.property.2.1] using f.property.2.2.2.2 1 t ht

/-- The nonzero tensor classes use tensor product as their additive operation.
The logarithm is base two, as in the manuscript. -/
def spectralLogHom (hunit : ∀ t : P, res 1 t) (f : normalizedSpectrum res) :
    Additive P →+ ℝ where
  toFun x := Real.logb 2 (f.val x.toMul.val : ℝ)
  map_zero' := by simp [f.property.2.1]
  map_add' x y := by
    have hpos (t : P) : (f.val t.val : ℝ) ≠ 0 := by
      exact_mod_cast (zero_lt_one.trans_le (one_le_spectral_value f (hunit t))).ne'
    simp only [toMul_add, Submonoid.coe_mul, f.property.2.2.2.1, NNReal.coe_mul]
    exact Real.logb_mul (hpos x.toMul) (hpos y.toMul)

theorem spectralLogHom_nonneg (hunit : ∀ t : P, res 1 t) (f : normalizedSpectrum res)
    (x : Additive P) : 0 ≤ spectralLogHom hunit f x := by
  apply Real.logb_nonneg (by norm_num)
  exact_mod_cast one_le_spectral_value f (hunit x.toMul)

theorem continuous_spectralLogHom (hunit : ∀ t : P, res 1 t) (x : Additive P) :
    Continuous (fun f : normalizedSpectrum res => spectralLogHom hunit f x) :=
  continuous_log_price (hunit x.toMul)

/-- Every normalized point assigns log price one to the full binary diagonal. -/
theorem spectralLogHom_two (hunit : ∀ t : P, res 1 t) (f : normalizedSpectrum res)
    (h₂ : (2 : A) ∈ P) :
    spectralLogHom hunit f (Additive.ofMul (⟨2, h₂⟩ : P)) = 1 := by
  change Real.logb 2 (f.val 2 : ℝ) = 1
  have htwo : f.val 2 = (2 : ℝ≥0) := map_ofNat (normalizedSpectrum.toRingHom f) 2
  rw [htwo]
  exact Real.logb_self_eq_one (by norm_num)

/-- A spectral price is a common positive multiple of a normalized log
evaluation, or the zero price of a collapsed placement. -/
def IsSpectralPrice (hunit : ∀ t : P, res 1 t) (g : Additive P →+ ℝ) : Prop :=
  g = 0 ∨ ∃ (f : normalizedSpectrum res) (c : ℝ), 0 < c ∧ g = c • spectralLogHom hunit f

theorem IsSpectralPrice.nonneg {hunit : ∀ t : P, res 1 t} {g : Additive P →+ ℝ}
    (hg : IsSpectralPrice hunit g) (t : Additive P) : 0 ≤ g t := by
  rcases hg with rfl | ⟨f, c, hc, rfl⟩
  · rfl
  · exact mul_nonneg hc.le (spectralLogHom_nonneg hunit f t)

theorem IsSpectralPrice.mono {hunit : ∀ t : P, res 1 t} {g : Additive P →+ ℝ}
    (hg : IsSpectralPrice hunit g) {x y : Additive P} (hxy : res x.toMul.val y.toMul.val) :
    g x ≤ g y := by
  rcases hg with rfl | ⟨f, c, hc, rfl⟩
  · rfl
  · apply mul_le_mul_of_nonneg_left _ hc.le
    apply Real.logb_le_logb_of_le (by norm_num)
    · exact_mod_cast zero_lt_one.trans_le (one_le_spectral_value f (hunit x.toMul))
    · exact_mod_cast f.property.2.2.2.2 _ _ hxy

/-- The price selected from the actual normalized spectrum. The inputs from
tensor theory are finite rank, strict comparison and the ordinary-sum estimate
on positive powers of a diagonal times private products; all numerical
amplification, denominator clearing and compactness arguments are proved. -/
theorem spectral_price_of_permutation_stretch
    (hunit : ∀ t : P, res 1 t) (h₂ : (2 : A) ∈ P)
    (hfinite : ∀ t : A, ∃ n : ℕ, res t n)
    (hne : (normalizedSpectrum res).Nonempty)
    (ordinarySum : Additive P → (L : ℕ) → (Fin L → Additive P) → Prop)
    (compare : ExpandedStrictComparison (Set.range (spectralLogHom hunit))
      (fun x y => res x.toMul.val y.toMul.val) ordinarySum)
    (G : AddSubmonoid (Additive P)) (Δ u : Additive P) (hu : u ∈ G)
    (a b c : Additive P →+ ℝ) (ha : IsSpectralPrice hunit a)
    (hb : IsSpectralPrice hunit b) (hc : IsSpectralPrice hunit c)
    (lam C : ℝ) (hlam : 0 ≤ lam) (hC : 0 ≤ C)
    (hU : 0 < (lam • a + b + c) u)
    (stretch : ∀ x ∈ G, ∀ (m L : ℕ) (Z : Fin L → Additive P), 0 < m →
      ordinarySum (m • (Δ + x)) L Z → ∃ l,
        (lam • a + b + c) (m • (Δ + x)) ≤
          (lam • a + b + c) (Z l) + C * Real.logb 2 L) :
    ∃ g : Additive P →+ ℝ, IsSpectralPrice hunit g ∧
      (∀ t, g t ≤ (lam • a + b + c) t) ∧ ∀ t ∈ G, g t = (lam • a + b + c) t := by
  classical
  let h := lam • a + b + c
  let : CompactSpace (normalizedSpectrum res) :=
    isCompact_iff_compactSpace.mp (isCompact_normalizedSpectrum res hfinite)
  let : Nonempty (normalizedSpectrum res) := hne.to_subtype
  have hh (t : Additive P) : 0 ≤ h t :=
    add_nonneg (add_nonneg (mul_nonneg hlam (ha.nonneg t)) (hb.nonneg t)) (hc.nonneg t)
  have hmono {x y : Additive P} (hxy : res x.toMul.val y.toMul.val) : h x ≤ h y :=
    add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ha.mono hxy) hlam) (hb.mono hxy))
      (hc.mono hxy)
  have hfull (f : normalizedSpectrum res) : ∃ t, 0 < spectralLogHom hunit f t := by
    refine ⟨Additive.ofMul (⟨2,h₂⟩ : P), ?_⟩
    rw [spectralLogHom_two]
    norm_num
  obtain ⟨f, d, hd, hle, heq⟩ := select_spectral_price_of_finite_comparison
    (spectralLogHom hunit) h G Δ u (continuous_spectralLogHom hunit)
    (spectralLogHom_nonneg hunit) hh hu hU hfull (by
      intro x hx J Y hcover
      obtain ⟨i₀, _⟩ := hcover (Classical.choice inferInstance)
      apply finite_comparison_of_ordinary_sum compare h hmono hC (stretch x hx) (Fin.pos i₀) Y
      rintro _ ⟨q, rfl⟩
      exact hcover q)
  exact ⟨d • spectralLogHom hunit f, Or.inr ⟨f, d, hd, rfl⟩, hle, heq⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.SiteTensor.Product
section
/-!
# Products preserve tensor restriction

The site matrices for two restrictions act on paired basis indices by their
Kronecker products.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

variable {I F : Type*} [Fintype I] [CommSemiring F]
  {A B C D : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

/-- The tensor product of two local restrictions is a local restriction. -/
theorem restrict_product
    {X : (∀ i, A i) → F} {Y : (∀ i, B i) → F}
    {X' : (∀ i, C i) → F} {Y' : (∀ i, D i) → F}
    (hX : Crossing.IsRestriction X' X) (hY : Crossing.IsRestriction Y' Y) :
    Crossing.IsRestriction
      (fun a : ∀ i, C i × D i => X' (fun i => (a i).1) * Y' (fun i => (a i).2))
      (fun a : ∀ i, A i × B i => X (fun i => (a i).1) * Y (fun i => (a i).2)) := by
  classical
  obtain ⟨M, hM⟩ := hX
  obtain ⟨N, hN⟩ := hY
  refine ⟨fun i x a => M i x.1 a.1 * N i x.2 a.2, fun x => ?_⟩
  dsimp
  rw [hM, hN, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow I A B).symm _ _ fun a => ?_
  simp only [Finset.prod_mul_distrib]
  ac_rfl

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.SiteTensor.Restriction
section
/-!
# Composition and reindexing of tensor restrictions
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

open Crossing

variable {I : Type*} [Fintype I] {F : Type*} [CommSemiring F]
variable {A B C : I → Type*} [∀ i, Fintype (A i)]

/-- Relabeling the coordinate basis at each site gives a restriction. -/
theorem restrict_of_equiv {X : (∀ i, B i) → F} {Y : (∀ i, A i) → F}
    (e : ∀ i, B i ≃ A i) (h : ∀ x, X x = Y (fun i => e i (x i))) :
    IsRestriction X Y := by
  classical
  refine ⟨fun i b a => if a = e i b then 1 else 0, fun x => ?_⟩
  rw [h x]
  simp_rw [Fintype.prod_boole]
  have heq (a : ∀ i, A i) : (∀ i, a i = e i (x i)) ↔ a = fun i => e i (x i) :=
    funext_iff.symm
  simp [heq, mul_ite]

/-- Identity matrices give the reflexive restriction. -/
theorem restrict_refl (X : (∀ i, A i) → F) : IsRestriction X X :=
  restrict_of_equiv (fun i => Equiv.refl (A i)) fun _ => rfl

/-- Local matrix multiplication composes two restrictions. -/
theorem restrict_trans [∀ i, Fintype (B i)] {X : (∀ i, C i) → F}
    {Y : (∀ i, B i) → F} {Z : (∀ i, A i) → F}
    (hXY : IsRestriction X Y) (hYZ : IsRestriction Y Z) : IsRestriction X Z := by
  classical
  obtain ⟨M, hM⟩ := hXY
  obtain ⟨N, hN⟩ := hYZ
  refine ⟨fun i c a => ∑ b, N i b a * M i c b, fun x => ?_⟩
  rw [hM x]
  simp_rw [hN, Finset.sum_mul, Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib,
    mul_assoc]
  exact Finset.sum_comm

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.SiteTensor.SumDef
section
/-! # Direct sums in coordinates

The direct sum of tensors extends their coefficient functions by zero along the
two summand inclusions at every site and adds the resulting coefficients.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

noncomputable section

variable {X Y Z K : Type*} [Fintype X]

/-- Push coefficients forward by summing on fibers. -/
def pushCoeff [AddCommMonoid K] (f : X → Y) (T : X → K) (y : Y) : K :=
  ∑ x, if f x = y then T x else 0

/-- Successive pushes sum over the fibers of the composite. -/
theorem pushCoeff_comp [AddCommMonoid K] [Fintype Y]
    (g : Y → Z) (f : X → Y) (T : X → K) :
    pushCoeff g (pushCoeff f T) = pushCoeff (g ∘ f) T := by
  funext z
  unfold pushCoeff
  have hs (y : Y) : (if g y = z then ∑ x, if f x = y then T x else 0 else 0) =
      ∑ x, if g y = z then if f x = y then T x else 0 else 0 := by
    by_cases h : g y = z <;> simp [h]
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-- Fiberwise summation preserves addition. -/
theorem pushCoeff_add [AddCommMonoid K] (f : X → Y) (T U : X → K) :
    pushCoeff f (T + U) = pushCoeff f T + pushCoeff f U := by
  funext y
  simp only [pushCoeff, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp

/-- A bijection transports each coefficient to its new index. -/
theorem pushCoeff_equiv [AddCommMonoid K] (e : X ≃ Y) (T : X → K) (y : Y) :
    pushCoeff e T y = T (e.symm y) := by
  simp [pushCoeff, ← e.eq_symm_apply]

/-- Contracting a pushed tensor pulls the test coefficients back. -/
theorem sum_pushCoeff_mul [Semiring K] [Fintype Y] (f : X → Y) (T : X → K) (g : Y → K) :
    ∑ y, pushCoeff f T y * g y = ∑ x, T x * g (f x) := by
  simp only [pushCoeff, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

variable {I : Type*} [Fintype I] {A B : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [AddCommMonoid K]

/-- Block direct sum, with a copy of the summand label at every site. -/
def sumCoeff (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) (y : ∀ i, A i ⊕ B i) : K :=
  pushCoeff (fun x i => Sum.inl (x i)) T y + pushCoeff (fun x i => Sum.inr (x i)) U y

/-- The all-left block carries the first tensor. -/
theorem sumCoeff_inl [Nonempty I] (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (x : ∀ i, A i) : sumCoeff T U (fun i => Sum.inl (x i)) = T x := by
  have hl (y : ∀ i, A i) : (fun i => (Sum.inl (y i) : A i ⊕ B i)) =
      (fun i => Sum.inl (x i)) ↔ y = x := by
    simp [funext_iff]
  have hr (y : ∀ i, B i) : (fun i => (Sum.inr (y i) : A i ⊕ B i)) ≠
      (fun i => Sum.inl (x i)) := by
    intro h
    cases congrFun h (Classical.arbitrary I)
  simp [sumCoeff, pushCoeff, hl, hr]

/-- The all-right block carries the second tensor. -/
theorem sumCoeff_inr [Nonempty I] (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (x : ∀ i, B i) : sumCoeff T U (fun i => Sum.inr (x i)) = U x := by
  have hr (y : ∀ i, B i) : (fun i => (Sum.inr (y i) : A i ⊕ B i)) =
      (fun i => Sum.inr (x i)) ↔ y = x := by
    simp [funext_iff]
  have hl (y : ∀ i, A i) : (fun i => (Sum.inl (y i) : A i ⊕ B i)) ≠
      (fun i => Sum.inr (x i)) := by
    intro h
    cases congrFun h (Classical.arbitrary I)
  simp [sumCoeff, pushCoeff, hl, hr]

/-- Every mixed block has zero coefficient. -/
theorem sumCoeff_mixed (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (y : ∀ i, A i ⊕ B i)
    (hl : ∀ x : ∀ i, A i, (fun i => Sum.inl (x i)) ≠ y)
    (hr : ∀ x : ∀ i, B i, (fun i => Sum.inr (x i)) ≠ y) :
    sumCoeff T U y = 0 := by
  simp [sumCoeff, pushCoeff, hl, hr]

end

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.SliceRestriction
section
/-!
# Restriction from the two private slice tensors

Let `U`, `B`, and `C` index coordinates of the common site and the two groups
of private sites. A basis vector of either slice space can have arbitrary
coefficients across all sites of that group. The restriction below acts only
on the common site, so it respects each private site individually.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation

variable {K U B C I J : Type*} [Field K]

/-- The span of the coordinate slices, hence of all contractions on the other sites. -/
def sliceSpace {A D : Type*} (rows : A → D → K) : Submodule K (D → K) :=
  Submodule.span K (Set.range rows)

/-- The private slice space on the group `B`. -/
def leftSliceSpace (T : Tensor K U B C) : Submodule K (B → K) :=
  sliceSpace (fun p : U × C => fun b => T p.1 b p.2)

/-- The private slice space on the group `C`. -/
def rightSliceSpace (T : Tensor K U B C) : Submodule K (C → K) :=
  sliceSpace (fun p : U × B => T p.1 p.2)

private def leftSlice (T : Tensor K U B C) (u : U) (c : C) : leftSliceSpace T :=
  ⟨fun b => T u b c, Submodule.subset_span ⟨(u, c), rfl⟩⟩

/-- Contracting the `B`-coordinates at fixed `u` yields a vector in the
`C` slice space. -/
private theorem dualSlice_mem [Fintype B] (T : Tensor K U B C) (u : U)
    (f : (B → K) →ₗ[K] K) :
    (fun c => f (fun b => T u b c)) ∈ rightSliceSpace T := by
  classical
  have h : (fun c => f (fun b => T u b c)) =
      ∑ b, f (Pi.single b 1) • T u b := by
    funext c
    conv_lhs => rw [pi_eq_sum_univ' (fun b => T u b c)]
    simp [mul_comm]
  rw [h]
  exact Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(u, b), rfl⟩)

private theorem basisExpansion {D : Type*} {W : Submodule K (D → K)}
    [Fintype I] (basis : Module.Basis I K W) (v : W) (d : D) :
    ∑ i, basis.repr v i * (basis i).val d = v.val d := by
  have h := congrArg (fun w : W => w.val d) (basis.sum_repr v)
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] using h

/-- Coordinate form of the local map from the product of the slice tensors.
The two basis indices are both input labels at the common site. -/
theorem sliceProduct_coefficients [Fintype B] [Fintype I] [Fintype J]
    (T : Tensor K U B C)
    (left : Module.Basis I K (leftSliceSpace T))
    (right : Module.Basis J K (rightSliceSpace T)) :
    ∃ A : U → I × J → K, ∀ u b c,
      ∑ i, ∑ j, A u (i, j) * ((left i).val b * (right j).val c) = T u b c := by
  classical
  choose f hf using fun i => (left.coord i).exists_extend
  let v (u : U) (i : I) : rightSliceSpace T :=
    ⟨fun c => f i (fun b => T u b c), dualSlice_mem T u (f i)⟩
  refine ⟨fun u p => right.repr (v u p.1) p.2, ?_⟩
  intro u b c
  calc
    _ = ∑ i, (∑ j, right.repr (v u i) j * (right j).val c) * (left i).val b := by
      simp only [Finset.sum_mul]
      congr 1
      funext i
      congr 1
      funext j
      ring
    _ = ∑ i, left.repr (leftSlice T u c) i * (left i).val b := by
      apply Finset.sum_congr rfl
      intro i _
      rw [basisExpansion]
      have he := DFunLike.congr_fun (hf i) (leftSlice T u c)
      exact congrArg (· * (left i).val b) he
    _ = T u b c := basisExpansion left (leftSlice T u c) b

/-- Multiplying the private tensors and applying a matrix at the common site
restricts their product to `T`. The maps on `B` and `C` are the canonical
identifications with the products with one-dimensional auxiliary legs. -/
theorem restrict_private_slice_product [Fintype B] [Fintype C] [Fintype I] [Fintype J]
    [DecidableEq B] [DecidableEq C]
    (T : Tensor K U B C)
    (left : Module.Basis I K (leftSliceSpace T))
    (right : Module.Basis J K (rightSliceSpace T)) :
    ∃ A : U → I × J → K,
      Tensor.restrict A
        (fun b (x : B × Unit) => if x.1 = b then (1 : K) else 0)
        (fun c (y : Unit × C) => if y.2 = c then (1 : K) else 0)
        (Tensor.product (fun i b (_ : Unit) => (left i).val b)
          (fun j (_ : Unit) c => (right j).val c)) = T := by
  obtain ⟨A, hA⟩ := sliceProduct_coefficients T left right
  refine ⟨A, ?_⟩
  funext u b c
  simpa [Tensor.restrict, Tensor.product, Fintype.sum_prod_type, mul_ite, ite_mul]
    using hA u b c

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- PART OAI.SpectralParts.P10
section


-- MODULE OAI.Fused.B0056x3
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.TourOptions
section
/-! # The option rows of the Hamiltonian tour graph

A row records a position, a tail, and a distinct head. At position zero only
tail zero is allowed. Lexicographically orienting conflicting triples
gives each forbidden pair a single edge.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

abbrev TourOption (m : ℕ) :=
  {v : Fin m × Fin m × Fin m // v.2.1 ≠ v.2.2 ∧ ((v.1 : ℕ) = 0 → (v.2.1 : ℕ) = 0)}

namespace TourOption

variable {m : ℕ}
abbrev pos (a : TourOption m) := a.val.1
abbrev src (a : TourOption m) := a.val.2.1
abbrev dst (a : TourOption m) := a.val.2.2

@[ext] theorem ext {a b : TourOption m} (hp : pos a = pos b) (hs : src a = src b)
    (hd : dst a = dst b) : a = b := Subtype.ext (Prod.ext hp (Prod.ext hs hd))

def conflict (a b : TourOption m) : Prop :=
  a ≠ b ∧ (pos a = pos b ∨ src a = src b ∨
    (finRotate m (pos a) = pos b ∧ dst a ≠ src b) ∨
    (finRotate m (pos b) = pos a ∧ dst b ≠ src a))

theorem conflict_symm {a b : TourOption m} (hc : conflict a b) : conflict b a := by
  unfold conflict at *
  grind

/-- The lexicographic index of a position, tail, and head. -/
def code (a : TourOption m) : Fin (m * (m * m)) :=
  finProdFinEquiv (pos a, finProdFinEquiv (src a, dst a))

theorem code_injective : Function.Injective (code : TourOption m → _) := by
  intro a b h
  have he := finProdFinEquiv.injective h
  have hsd := finProdFinEquiv.injective (Prod.mk.inj he).2
  exact TourOption.ext (Prod.mk.inj he).1 (Prod.mk.inj hsd).1 (Prod.mk.inj hsd).2

abbrev Edge (m : ℕ) := {e : TourOption m × TourOption m //
  code e.1 < code e.2 ∧ conflict e.1 e.2}

abbrev left (e : Edge m) := e.val.1
abbrev right (e : Edge m) := e.val.2

theorem independent_iff (x : TourOption m → Bool) :
    independent left right x ↔
      ∀ a b, x a = true → x b = true → ¬ conflict a b := by
  constructor
  · intro hi a b ha hb hc
    have hne := code_injective.ne hc.1
    rcases lt_or_gt_of_ne hne with h | h
    · exact hi ⟨(a,b), h, hc⟩ ha hb
    · exact hi ⟨(b,a), h, conflict_symm hc⟩ hb ha
  · intro h e ha hb
    exact h _ _ ha hb e.property.2

end TourOption

variable {m : ℕ} [NeZero m]

/-- Rooted tours list their successive vertices, beginning at zero. -/
abbrev RootedTour (m : ℕ) [NeZero m] := {π : Equiv.Perm (Fin m) // π 0 = 0}

omit [NeZero m] in
theorem next_ne (hm : 2 ≤ m) (t : Fin m) : finRotate m t ≠ t :=
  Equiv.Perm.mem_support.mp ((support_finRotate_of_le hm).symm ▸ Finset.mem_univ t)

open TourOption

/-- The arc at a position in a rooted enumeration. -/
def tourArc (hm : 2 ≤ m) (π : RootedTour m) (t : Fin m) : TourOption m :=
  ⟨(t, π.val t, π.val (finRotate m t)), π.val.injective.ne (Ne.symm (next_ne hm t)),
    fun ht => by have ht' : t = 0 := Fin.ext ht; simp [ht', π.property]⟩

def tourBits (π : RootedTour m) (a : TourOption m) : Bool :=
  decide (src a = π.val (pos a) ∧ dst a = π.val (finRotate m (pos a)))

private theorem bits_on_iff (π : RootedTour m) (a : TourOption m) :
    tourBits π a = true ↔ src a = π.val (pos a) ∧ dst a = π.val (finRotate m (pos a)) := by
  simp [tourBits]

private theorem bits_at (hm : 2 ≤ m) (π : RootedTour m) (t : Fin m) :
    tourBits π (tourArc hm π t) = true := (bits_on_iff ..).2 ⟨rfl, rfl⟩

private theorem bits_injective (hm : 2 ≤ m) :
    Function.Injective (tourBits : RootedTour m → TourOption m → Bool) := by
  intro π ρ h
  apply Subtype.ext
  apply Equiv.ext
  intro t
  have hbit := bits_at hm π t
  rw [h] at hbit
  exact ((bits_on_iff ..).1 hbit).1

def coveringOptions (x : TourOption m → Bool) : Prop :=
  ∀ t, ∃ a, pos a = t ∧ x a = true

private theorem bits_valid (hm : 2 ≤ m) (π : RootedTour m) :
    independent left right (tourBits π) ∧ coveringOptions (tourBits π) := by
  refine ⟨(independent_iff _).2 ?_, fun t => ⟨tourArc hm π t, rfl, bits_at hm π t⟩⟩
  intro a b ha hb hconf
  obtain ⟨has,had⟩ := (bits_on_iff ..).1 ha
  obtain ⟨hbs,hbd⟩ := (bits_on_iff ..).1 hb
  have heq (hp : pos a = pos b) : a = b := TourOption.ext hp (by rw [has,hbs,hp]) (by rw [had,hbd,hp])
  obtain ⟨hne, hc | hc | ⟨hp, he⟩ | ⟨hp, he⟩⟩ := hconf
  · exact hne (heq hc)
  · exact hne (heq (π.val.injective (has.symm.trans (hc.trans hbs))))
  · exact he (by rw [had,hbs,hp])
  · exact he (by rw [hbd,has,hp])

private theorem bits_surject_onto_valid (hm : 2 ≤ m) (x : TourOption m → Bool)
    (hi : independent left right x) (hc : coveringOptions x) :
    ∃ π : RootedTour m, tourBits π = x := by
  choose s hs hsx using hc
  have hconf := (independent_iff x).1 hi
  have huniq {t : Fin m} {a : TourOption m} (ht : pos a = t) (ha : x a = true) : a = s t := by
    by_contra hne
    exact hconf a (s t) ha (hsx t) ⟨hne, Or.inl (ht.trans (hs t).symm)⟩
  have hinj : Function.Injective (fun t => src (s t)) := by
    intro t u h
    by_contra hne
    have hsu : s t ≠ s u := fun he => hne ((hs t).symm.trans ((congrArg pos he).trans (hs u)))
    exact hconf (s t) (s u) (hsx t) (hsx u) ⟨hsu, Or.inr (Or.inl h)⟩
  let π := Equiv.ofBijective (fun t => src (s t)) ⟨hinj, Finite.surjective_of_injective hinj⟩
  have hroot : π 0 = 0 := Fin.ext ((s 0).property.2 (by rw [show (s 0).val.1 = 0 from hs 0]; rfl))
  have hhead (t : Fin m) : dst (s t) = src (s (finRotate m t)) := by
    by_contra hbad
    have hne : s t ≠ s (finRotate m t) := fun he =>
      next_ne hm t ((hs _).symm.trans ((congrArg pos he.symm).trans (hs t)))
    exact hconf _ _ (hsx t) (hsx _) ⟨hne, Or.inr (Or.inr (Or.inl ⟨by rw [hs,hs],hbad⟩))⟩
  refine ⟨⟨π,hroot⟩, ?_⟩
  funext a
  apply Bool.eq_iff_iff.mpr
  rw [bits_on_iff]
  constructor
  · rintro ⟨hs',hd'⟩
    have he := TourOption.ext (hs (pos a)).symm hs' (hd'.trans (hhead _).symm)
    exact he ▸ hsx (pos a)
  · intro ha
    have he := huniq (t := pos a) rfl ha
    exact ⟨congrArg src he, (congrArg dst he).trans (hhead _)⟩

/-- The occupied options contribute exactly the product of the tour's arc weights. -/
private theorem bits_weight {R : Type*} [CommMonoid R] (hm : 2 ≤ m) (π : RootedTour m)
    (w : Fin m → Fin m → R) :
    (∏ a : TourOption m, if tourBits π a then w (src a) (dst a) else 1) =
      ∏ t, w (π.val t) (π.val (finRotate m t)) := by
  symm
  apply Fintype.prod_of_injective (tourArc hm π)
  · exact fun _ _ he => congrArg pos he
  · intro a ha
    have hbits : tourBits π a ≠ true := by
      intro h
      obtain ⟨hs,hd⟩ := (bits_on_iff ..).1 h
      exact ha ⟨pos a, TourOption.ext rfl hs.symm hd.symm⟩
    simp [hbits]
  · intro t
    rw [bits_at hm π t]
    rfl

/-- Summing the independent choices that cover all positions gives the rooted
tour enumerator, with no factorial or characteristic-dependent multiplicity. -/
theorem sum_coveringOptions {R : Type*} [CommSemiring R] (hm : 2 ≤ m) (w : Fin m → Fin m → R) :
    (∑ x : TourOption m → Bool, if independent left right x ∧ coveringOptions x then
      ∏ a, (if x a then w (src a) (dst a) else 1) else 0) =
      ∑ π : RootedTour m, ∏ t, w (π.val t) (π.val (finRotate m t)) := by
  symm
  apply Fintype.sum_of_injective tourBits (bits_injective hm)
  · intro x hx
    split_ifs with h
    · exact (hx (bits_surject_onto_valid hm x h.1 h.2)).elim
    · rfl
  · intro π
    rw [ite_eq_left (bits_valid hm π), bits_weight hm]

end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.TourMarkerCancellation
section
/-! # Forcing an occupied option at each position by signed markers -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

variable {O T E R : Type*} [Fintype O] [Fintype T] [CommRing R]

abbrev markedLeft (left : E → O) : E ⊕ O → O ⊕ T :=
  Sum.elim (Sum.inl ∘ left) Sum.inl

abbrev markedRight (right : E → O) (pos : O → T) : E ⊕ O → O ⊕ T :=
  Sum.elim (Sum.inl ∘ right) (Sum.inr ∘ pos)

def markedWeight (w : O → R) : O ⊕ T → Bool → R :=
  Sum.elim (fun o b => if b then w o else 1) (fun _ b => if b then -1 else 1)

/-- After summing the marker bits, a covered position contributes one and
an uncovered position contributes zero, in every characteristic. -/
theorem marked_weightedSum (left right : E → O) (pos : O → T) (w : O → R) :
    weightedSum (markedLeft left) (markedRight right pos) (markedWeight w) =
      ∑ x : O → Bool, if independent left right x ∧ (∀ t, ∃ o, pos o = t ∧ x o = true) then
        ∏ o, (if x o then w o else 1) else 0 := by
  let occ (x : O → Bool) (t : T) : Prop := ∃ o, pos o = t ∧ x o = true
  let v (x : O → Bool) (t : T) (y : Bool) : R :=
    if occ x t → y ≠ true then (if y then -1 else 1) else 0
  have hmark (x : O → Bool) : (∑ y : T → Bool, ∏ t, v x t (y t)) = if ∀ t, occ x t then 1 else 0 := by
    rw [← Fintype.prod_sum]
    have hf (t : T) : (∑ y, v x t y) = if occ x t then 1 else 0 := by
      by_cases ht : occ x t <;> simp [v, ht]
    simp only [hf]
    exact Fintype.prod_boole
  let eqv := (Equiv.sumArrowEquivProdArrow O T Bool).symm
  let F (b : O ⊕ T → Bool) := if independent (markedLeft left) (markedRight right pos) b then
    ∏ i, markedWeight w i (b i) else 0
  trans (∑ b, F b)
  · unfold weightedSum F
    congr 1
    ext b
    simp
  rw [← eqv.sum_comp F, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  have hi (y : T → Bool) :
      independent (markedLeft left) (markedRight right pos) (eqv (x,y)) ↔
        independent left right x ∧ ∀ t, occ x t → y t ≠ true := by
    change (∀ e : E ⊕ O, _) ↔ _
    rw [Sum.forall]
    change (_ ∧ ∀ o, x o = true → y (pos o) ≠ true) ↔ _
    apply and_congr_right
    intro _
    exact ⟨fun h t ⟨o, he, hx⟩ => he ▸ h o hx, fun h o ho => h _ ⟨o,rfl,ho⟩⟩
  let W := ∏ o, (if x o then w o else 1)
  have hterm (y : T → Bool) :
      F (eqv (x,y)) = if independent left right x then W * ∏ t, v x t (y t) else 0 := by
    simp only [F, hi, Fintype.prod_sum_type, markedWeight, Sum.elim_inl, Sum.elim_inr,
      eqv, Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr]
    rw [show (∏ t, v x t (y t)) = if ∀ t, occ x t → y t ≠ true then
        ∏ t, (if y t then (-1:R) else 1) else 0 from Fintype.prod_ite_zero ..]
    split_ifs <;> simp_all [W]
    congr 1
  simp only [hterm]
  by_cases h : independent left right x
  · simp only [h, ite_true, true_and, ← Finset.mul_sum, hmark]
    by_cases hz : ∀ t, occ x t <;> simp [occ] at hz ⊢ <;> simp_all [occ, W]
  · simp [h]

/-- Occupied options carry the prescribed projection atoms, and a selected
marker has weight minus one. -/
def markedProjection {σ : Type*} (w : O → ProjectionAtom R σ) :
    (O ⊕ T) × Bool → ProjectionAtom R σ
  | (.inl o, true) => w o
  | (.inr _, true) => .inr (-1)
  | (_, false) => .inr 1

theorem project_markedPolynomial {σ : Type*} (left right : E → O)
    (pos : O → T) (w : O → ProjectionAtom R σ) :
    project (markedProjection w) (polynomial R (markedLeft left) (markedRight right pos)) =
      ∑ x : O → Bool, if independent left right x ∧ (∀ t, ∃ o, pos o = t ∧ x o = true) then
        ∏ o, (if x o then atomPolynomial (w o) else 1) else 0 := by
  rw [project_polynomial]
  have hw : (fun (v : O ⊕ T) b => atomPolynomial (markedProjection w (v,b))) =
      markedWeight (fun o => atomPolynomial (w o)) := by
    funext v b
    cases v <;> cases b <;> simp [markedProjection, markedWeight, atomPolynomial]
  rw [hw, marked_weightedSum]


end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.IndependentSetChoices
section
/-! # A finite table of local options as an independent-set projection

Each row has a clique of options and a signed marker. Distinct rows may
forbid any directed pair of options. The surviving choices select one
option in every row, with exactly the weights assigned to those options.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

variable {I : Type*} {A : I → Type*}

abbrev ChoiceVertex (A : I → Type*) := (Σ i, A i) ⊕ I

abbrev OptionPair (conflict : (Σ i, A i) → (Σ i, A i) → Prop) :=
  {e : (Σ i, A i) × (Σ i, A i) //
    e.1 ≠ e.2 ∧ (e.1.1 = e.2.1 ∨ conflict e.1 e.2)}

abbrev ChoiceEdge (conflict : (Σ i, A i) → (Σ i, A i) → Prop) :=
  OptionPair conflict ⊕ (Σ i, A i)

variable (conflict : (Σ i, A i) → (Σ i, A i) → Prop)

def choiceLeft : ChoiceEdge conflict → ChoiceVertex A := markedLeft (fun e => e.val.1)

def choiceRight : ChoiceEdge conflict → ChoiceVertex A := markedRight (fun e => e.val.2) Sigma.fst

theorem choice_no_loops (e : ChoiceEdge conflict) : choiceLeft conflict e ≠ choiceRight conflict e := by
  cases e with
  | inl e => exact fun h => e.property.1 (Sum.inl.inj h)
  | inr _ => exact Sum.inl_ne_inr

/-- A selector specifies one option in every row. -/
def selectorBits (s : ∀ i, A i) (a : Σ i, A i) : Bool := decide (a.2 = s a.1)

@[simp] private theorem selectorBits_on (s : ∀ i, A i) (a : Σ i, A i) :
    selectorBits s a = true ↔ a.2 = s a.1 := by simp [selectorBits]

private theorem selectorBits_injective : Function.Injective (selectorBits (A := A)) := by
  intro s t h
  funext i
  have hs := (selectorBits_on s ⟨i, s i⟩).2 rfl
  rw [h] at hs
  exact (selectorBits_on t _).1 hs

def compatibleSelector (s : ∀ i, A i) : Prop :=
  ∀ i j, i ≠ j → ¬conflict ⟨i, s i⟩ ⟨j, s j⟩

private abbrev pairLeft (e : OptionPair conflict) := e.val.1
private abbrev pairRight (e : OptionPair conflict) := e.val.2

private theorem independent_selectorBits (s : ∀ i, A i) :
    independent (pairLeft conflict) (pairRight conflict) (selectorBits s) ↔ compatibleSelector conflict s := by
  constructor
  · intro hi i j hij hc
    have hne : (⟨i,s i⟩ : Sigma A) ≠ ⟨j,s j⟩ := fun h => hij (congrArg Sigma.fst h)
    exact hi ⟨(⟨i,s i⟩, ⟨j,s j⟩), hne, Or.inr hc⟩ ((selectorBits_on s ⟨i,s i⟩).2 rfl)
      ((selectorBits_on s ⟨j,s j⟩).2 rfl)
  · rintro h ⟨⟨⟨i,a⟩, ⟨j,b⟩⟩, hne, hbad⟩ ha hb
    have ha' : a = s i := (selectorBits_on s ⟨i,a⟩).1 ha
    have hb' : b = s j := (selectorBits_on s ⟨j,b⟩).1 hb
    subst a b
    have hij : i ≠ j := by rintro rfl; exact hne rfl
    exact hbad.elim hij (h i j hij)

private theorem covering_selector {x : (Σ i, A i) → Bool}
    (hi : independent (pairLeft conflict) (pairRight conflict) x)
    (hc : ∀ i, ∃ a : Sigma A, a.1 = i ∧ x a = true) :
    ∃ s, selectorBits s = x := by
  have hs (i : I) : ∃ a : A i, x ⟨i,a⟩ = true := by
    obtain ⟨⟨j,a⟩, he, hx⟩ := hc i
    cases he
    exact ⟨a,hx⟩
  choose s hs using hs
  refine ⟨s, ?_⟩
  funext a
  obtain ⟨i,a⟩ := a
  apply Bool.eq_iff_iff.mpr
  rw [selectorBits_on]
  change a = s i ↔ x ⟨i,a⟩ = true
  constructor
  · rintro rfl; exact hs i
  · intro ha
    by_contra hne
    have hne' : (⟨i,a⟩ : Sigma A) ≠ ⟨i,s i⟩ := fun h => hne (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    exact hi ⟨(⟨i,a⟩, ⟨i,s i⟩), hne', Or.inl rfl⟩ ha (hs i)

variable [Fintype I] [∀ i, Fintype (A i)]

private theorem selector_weight {R : Type*} [CommMonoid R] (s : ∀ i, A i) (w : Sigma A → R) :
    (∏ a, if selectorBits s a then w a else 1) = ∏ i, w ⟨i,s i⟩ := by
  symm
  apply Fintype.prod_of_injective (fun i => (⟨i,s i⟩ : Sigma A))
  · exact fun _ _ h => congrArg Sigma.fst h
  · rintro ⟨i,a⟩ ha
    have hne : a ≠ s i := by rintro rfl; exact ha ⟨i,rfl⟩
    simp [selectorBits, hne]
  · intro i
    simp [selectorBits]

/-- The graph projection enumerates all compatible tuples of local options. -/
theorem choice_projection {R σ : Type*} [CommRing R] (w : Sigma A → ProjectionAtom R σ) :
    project (markedProjection w) (polynomial R (choiceLeft conflict) (choiceRight conflict)) =
      ∑ s : ∀ i, A i, if compatibleSelector conflict s then
        ∏ i, atomPolynomial (w ⟨i,s i⟩) else 0 := by
  let : DecidableEq (Sigma A) := Classical.decEq _
  rw [choiceLeft, choiceRight, project_markedPolynomial]
  symm
  apply Fintype.sum_of_injective selectorBits selectorBits_injective
  · intro x hx
    split_ifs with h
    · exact (hx (covering_selector conflict h.1 h.2)).elim
    · rfl
  · intro s
    have hc (i : I) : ∃ a : Sigma A, a.1 = i ∧ selectorBits s a = true :=
      ⟨⟨i,s i⟩, rfl, (selectorBits_on s _).2 rfl⟩
    change _ = if independent (pairLeft conflict) (pairRight conflict) (selectorBits s) ∧ _ then _ else _
    simp only [hc, implies_true, and_true, independent_selectorBits, selector_weight]

theorem choice_vertex_card : Fintype.card (ChoiceVertex A) = Fintype.card (Sigma A) + Fintype.card I :=
  Fintype.card_sum

theorem choice_edge_card_le : Fintype.card (ChoiceEdge conflict) ≤
    Fintype.card (Sigma A)^2 + Fintype.card (Sigma A) := by
  have he := Fintype.card_le_of_injective (Subtype.val : OptionPair conflict → _) Subtype.val_injective
  rw [Fintype.card_sum, sq]
  exact Nat.add_le_add_right (he.trans_eq (Fintype.card_prod _ _)) _

end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.RootedHamiltonian
section
/-! # Rooted lists and full-cycle successor permutations -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

abbrev HamiltonianPerm (m : ℕ) := {p : Equiv.Perm (Fin m) // p.IsCycleOn Set.univ}

/-- The directed Hamiltonian-cycle polynomial in its successor-permutation convention. -/
def hamiltonianCyclePolynomial (R : Type*) [CommSemiring R] (m : ℕ) :
    MvPolynomial (Fin m × Fin m) R :=
  ∑ p : HamiltonianPerm m, ∏ a : Fin m, MvPolynomial.X (a, p.val a)

variable {m : ℕ} [NeZero m]

private theorem rotate_pow_zero (t : Fin m) : (finRotate m ^ t.val) 0 = t := by
  rw [Equiv.Perm.coe_pow, ← finCycle_eq_finRotate_iterate]
  simp [finCycle]

private def successorPerm (hm : 2 ≤ m) (π : RootedTour m) : HamiltonianPerm m := by
  let p := π.val * finRotate m * π.val⁻¹
  refine ⟨p, ?_⟩
  have hr : (finRotate m).IsCycleOn Set.univ := by
    have hs := (isCycle_finRotate_of_le hm).isCycleOn
    convert hs using 1
    ext a
    change True ↔ finRotate m a ≠ a
    exact iff_of_true trivial (Equiv.Perm.mem_support.mp ((support_finRotate_of_le hm).symm ▸ Finset.mem_univ a))
  simpa [p] using hr.conj (g := π.val)

private theorem successorPerm_apply (hm : 2 ≤ m) (π : RootedTour m) (t : Fin m) :
    (successorPerm hm π).val (π.val t) = π.val (finRotate m t) := by
  change (π.val * finRotate m * π.val⁻¹) (π.val t) = _
  simp [Equiv.Perm.mul_apply]

private theorem successorPerm_injective (hm : 2 ≤ m) : Function.Injective (successorPerm hm) := by
  intro π ρ he
  apply Subtype.ext
  apply Equiv.ext
  intro t
  have hav (τ : RootedTour m) : ((successorPerm hm τ).val ^ t.val) 0 = τ.val t := by
    change ((τ.val * finRotate m * τ.val⁻¹) ^ t.val) 0 = _
    have hzero : τ.val⁻¹ 0 = 0 := τ.val.injective (by simp [τ.property])
    rw [conj_pow, Equiv.Perm.mul_apply, hzero, Equiv.Perm.mul_apply, rotate_pow_zero]
  rw [← hav π, he, hav]

private theorem successorPerm_surjective (hm : 2 ≤ m) : Function.Surjective (successorPerm hm) := by
  intro p
  let orbit (t : Fin m) := (p.val ^ t.val) 0
  have hf : p.val.IsCycleOn (Finset.univ : Finset (Fin m)) := by simpa using p.property
  have hsur : Function.Surjective orbit := by
    intro a
    obtain ⟨n, hn, ha⟩ := hf.exists_pow_eq (Finset.mem_univ 0) (Finset.mem_univ a)
    exact ⟨⟨n, by simpa using hn⟩, ha⟩
  let e := Equiv.ofBijective orbit ⟨Finite.injective_iff_surjective.mpr hsur, hsur⟩
  let π : RootedTour m := ⟨e, by change (p.val ^ (0 : Fin m).val) 0 = 0; simp⟩
  refine ⟨π, Subtype.ext (Equiv.ext fun a => ?_)⟩
  obtain ⟨t, rfl⟩ := π.val.surjective a
  rw [successorPerm_apply]
  change (p.val ^ (finRotate m t).val) 0 = p.val ((p.val ^ t.val) 0)
  rw [← Equiv.Perm.mul_apply, ← pow_succ']
  apply (hf.pow_apply_eq_pow_apply (Finset.mem_univ 0)).mpr
  simpa [finRotate_apply, Fin.val_add, Fin.val_one, Nat.add_mod_mod] using Nat.mod_modEq (t.val + 1) m

theorem rootedTour_sum_eq_cycles {R : Type*} [CommMonoid R] [AddCommMonoid R] (hm : 2 ≤ m)
    (w : Fin m → Fin m → R) :
    (∑ π : RootedTour m, ∏ t, w (π.val t) (π.val (finRotate m t))) =
      ∑ p : HamiltonianPerm m, ∏ i, w i (p.val i) := by
  let e := Equiv.ofBijective (successorPerm hm) ⟨successorPerm_injective hm, successorPerm_surjective hm⟩
  rw [← e.sum_comp (fun p => ∏ i, w i (p.val i))]
  apply Finset.sum_congr rfl
  intro π _
  rw [← Equiv.prod_comp π.val (fun i => w i ((e π).val i))]
  apply Finset.prod_congr rfl
  intro t _
  exact congrArg (w (π.val t)) (successorPerm_apply hm π t).symm

end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.IndependentSetTours
section
/-! # The option-and-marker graph projects onto Hamiltonian cycle

This is the initial graph of the binary-witness construction. Its two
weights distinguish absence and presence. The signed marker cancellation
takes place integrally, before any field specialization.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

abbrev TourVertex (m : ℕ) := TourOption m ⊕ Fin m
abbrev TourEdge (m : ℕ) := TourOption.Edge m ⊕ TourOption m

def tourLeft (m : ℕ) : TourEdge m → TourVertex m := markedLeft TourOption.left

def tourRight (m : ℕ) : TourEdge m → TourVertex m := markedRight TourOption.right TourOption.pos

theorem tour_no_loops (m : ℕ) (e : TourEdge m) : tourLeft m e ≠ tourRight m e := by
  cases e with
  | inl e => exact fun h => e.property.2.1 (Sum.inl.inj h)
  | inr a => exact Sum.inl_ne_inr

/-- Occupied options keep their edge variable. All other substitutions are
constants, with a minus sign on an occupied marker. -/
def tourProjection (R : Type*) [CommRing R] (m : ℕ) :
    TourVertex m × Bool → ProjectionAtom R (Fin m × Fin m) :=
  markedProjection (fun a => .inl (a.src, a.dst))

/-- The option-and-marker homogeneous independent-set polynomial
projects to the directed Hamiltonian-cycle polynomial. -/
theorem tour_projection (R : Type*) [CommRing R] {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    project (tourProjection R m) (polynomial R (tourLeft m) (tourRight m)) =
      hamiltonianCyclePolynomial R m := by
  rw [tourProjection, tourLeft, tourRight, project_markedPolynomial]
  refine Eq.trans ?_ ((sum_coveringOptions hm (fun a b => MvPolynomial.X (R := R) (a,b))).trans
    (rootedTour_sum_eq_cycles hm (fun a b => MvPolynomial.X (R := R) (a,b))))
  congr 1
  · ext x
    simp
  · funext x
    by_cases h : independent TourOption.left TourOption.right x ∧ coveringOptions x <;>
      simp_all [coveringOptions, atomPolynomial]


theorem tour_option_card_le (m : ℕ) : Fintype.card (TourOption m) ≤ m^3 := by
  have h := Fintype.card_le_of_injective (Subtype.val : TourOption m → _) Subtype.val_injective
  simpa [Fintype.card_prod, pow_succ, Nat.mul_assoc] using h

theorem tour_vertex_card_ge (m : ℕ) : m ≤ Fintype.card (TourVertex m) := by
  simp [TourVertex]

theorem tour_vertex_card_le (m : ℕ) : Fintype.card (TourVertex m) ≤ m^3 + m := by
  rw [Fintype.card_sum, Fintype.card_fin]
  exact Nat.add_le_add_right (tour_option_card_le m) _

theorem tour_edge_card_le (m : ℕ) : Fintype.card (TourEdge m) ≤ m^6 + m^3 := by
  have he := Fintype.card_le_of_injective (Subtype.val : TourOption.Edge m → _) Subtype.val_injective
  rw [Fintype.card_prod] at he
  rw [Fintype.card_sum]
  have h := tour_option_card_le m
  apply Nat.add_le_add _ h
  exact he.trans ((Nat.mul_le_mul h h).trans_eq (by ring))

end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.ChoiceTable
section
/-! # Polynomial-size local choices for a weighted verifier

A compatible selector takes one option in each block. Its product contains
the public input variables and the signed scalar readout of the verifier.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetGraph
open scoped BigOperators Classical
open Filter

structure ChoiceTable (R σ : Type*) where
  Block : Type
  Option : Block → Type
  [blockFintype : Fintype Block]
  [optionFintype : ∀ i, Fintype (Option i)]
  conflict : Sigma Option → Sigma Option → Prop
  w : Sigma Option → ProjectionAtom R σ

attribute [instance] ChoiceTable.blockFintype ChoiceTable.optionFintype

/-- Total number of local choices and their blocks. -/
def ChoiceTable.size {R σ : Type*} (t : ChoiceTable R σ) : ℕ :=
  Fintype.card t.Block + Fintype.card (Sigma t.Option)

def ChoiceTable.polynomial {R σ : Type*} [CommRing R] (t : ChoiceTable R σ) : MvPolynomial σ R :=
  ∑ s : ∀ i, t.Option i, if compatibleSelector t.conflict s then
    ∏ i, atomPolynomial (t.w ⟨i, s i⟩) else 0

/-- Local options for the family use at most polynomially many entries. -/
def HasPolynomialChoicePresentation {σ : ℕ → Type*} (R : Type*) [CommRing R]
    (f : (n : ℕ) → MvPolynomial (σ n) R) : Prop :=
  ∃ C b : ℕ, 0 < C ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
    ∃ t : ChoiceTable R (σ n), t.polynomial = f n ∧ t.size ≤ C * n ^ b

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ProfileNetworkGrouping
section
/-! # Grouping contraction assignments by a fixed profile

The copies of each summand occupy one block. Within that block they appear in the order of
their positions in the word. This gives the same assignment type for all words of a fixed
profile while retaining the original position for each local table.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace WordsOfContent

variable {A : Type*} [DecidableEq A] {j : ℕ} {π : A → ℕ}

/-- The positions bearing letter `a`, enumerated in increasing order. -/
def occurrence (w : WordsOfContent (Fin j) A π) (a : A) :
    Fin (π a) ≃o {i : Fin j // w.1 i = a} :=
  Fintype.orderIsoFinOfCardEq _ (w.2 a)

/-- Reorder assignments within a word into a block for each summand. -/
def assignmentEquiv (w : WordsOfContent (Fin j) A π) (S : A → Type*) :
    ((i : Fin j) → S (w.1 i)) ≃ ((a : A) → Fin (π a) → S a) :=
  Equiv.piCongrFiberwise (f := w.1) fun a ↦
    (Equiv.piCongrRight fun i : {i : Fin j // w.1 i = a} ↦ Equiv.cast (congrArg S i.2)).trans
      (Equiv.arrowCongr (w.occurrence a).toEquiv.symm (Equiv.refl _))

/-- The `k`-th entry of a block is the assignment at the `k`-th occurrence of its letter. -/
theorem assignmentEquiv_apply (w : WordsOfContent (Fin j) A π) (S : A → Type*)
    (v : (i : Fin j) → S (w.1 i)) (a : A) (k : Fin (π a)) :
    w.assignmentEquiv S v a k =
      cast (congrArg S (w.occurrence a k).2) (v (w.occurrence a k).1) := rfl

/-- A word and its ordered assignments, with all assignment blocks now independent of the word. -/
def profileAssignmentEquiv (π : A → ℕ) (j : ℕ) (S : A → Type*) :
    (Σ w : WordsOfContent (Fin j) A π, (i : Fin j) → S (w.1 i)) ≃
      WordsOfContent (Fin j) A π × ((a : A) → Fin (π a) → S a) :=
  (Equiv.sigmaCongrRight (fun w ↦ assignmentEquiv w S)).trans (Equiv.sigmaEquivProd _ _)

variable {R : Type*}

private theorem prod_occurrences [Fintype A] [CommMonoid R]
    (w : WordsOfContent (Fin j) A π) (f : Fin j → R) :
    ∏ i, f i = ∏ a, ∏ k, f (w.occurrence a k).1 := by
  let e : (Σ a, Fin (π a)) ≃ Fin j :=
    (Equiv.sigmaCongrRight fun a ↦ (w.occurrence a).toEquiv).trans (Equiv.sigmaFiberEquiv w.1)
  exact (e.prod_comp f).symm.trans (Fintype.prod_sigma (fun i ↦ f (e i)))

/-- The product of position-dependent local table entries after sorting assignments by label. -/
theorem contraction_prod_blocks [Fintype A] [CommMonoid R]
    (w : WordsOfContent (Fin j) A π) {S : A → Type*}
    (entry : (a : A) → Fin j → S a → R) (v : (i : Fin j) → S (w.1 i)) :
    ∏ i, entry (w.1 i) i (v i) =
      ∏ a, ∏ k, entry a (w.occurrence a k).1 (w.assignmentEquiv S v a k) := by
  rw [prod_occurrences w]
  apply Finset.prod_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  intro k _
  rw [assignmentEquiv_apply]
  generalize w.occurrence a k = p
  rcases p with ⟨i, rfl⟩
  rfl

/-- Regroup the fixed-profile contraction into a sum over words and one common ordered
block-assignment space. Local entries may depend on the word and the original position. -/
theorem contraction_sum_blocks [Fintype A] [CommSemiring R]
    (π : A → ℕ) (j : ℕ) {S : A → Type*} [∀ a, Fintype (S a)]
    (entry : WordsOfContent (Fin j) A π → (a : A) → Fin j → S a → R) :
    (∑ v : (Σ w : WordsOfContent (Fin j) A π, (i : Fin j) → S (w.1 i)),
      ∏ i, entry v.1 (v.1.1 i) i (v.2 i)) =
      ∑ w : WordsOfContent (Fin j) A π, ∑ v : ((a : A) → Fin (π a) → S a),
        ∏ a, ∏ k, entry w a (w.occurrence a k).1 (v a k) := by
  classical
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro w _
  apply Fintype.sum_equiv (w.assignmentEquiv S)
  exact contraction_prod_blocks w (entry w)

end WordsOfContent

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0056x5
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.ProfileBroadcast
section
/-! # Selector cables of a fixed-profile contraction

The center chooses a word with the specified multiplicities. Every endpoint gets one copy of its
binary encoding. Invalid words and inconsistent copies contribute zero.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Crossing

open scoped BigOperators Classical

noncomputable section

variable {W S V F : Type*} [Fintype W] [Fintype S] [Fintype V] [CommSemiring F]

/-- An endpoint reads one selector cable and rejects invalid codes. -/
def readSelector (code : W ↪ S) (g : W → F) (c : S) : F :=
  if h : ∃ w, code w = c then g h.choose else 0

omit [Fintype S] in
@[simp] theorem readSelector_code (code : W ↪ S) (g : W → F) (w : W) :
    readSelector code g (code w) = g w := by
  simp [readSelector]

/-- Sum over independently assigned selector cables. The center enforces a common code. -/
def selectorBroadcast (code : W ↪ S) (g : Option V → W → F) : F :=
  ∑ cable : V → S,
    (∑ w, if cable = fun _ ↦ code w then g none w else 0) *
      ∏ v, readSelector code (g (some v)) (cable v)

theorem selectorBroadcast_eq (code : W ↪ S) (g : Option V → W → F) :
    selectorBroadcast code g = ∑ w, ∏ i, g i w := by
  unfold selectorBroadcast
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Fintype.prod_option]

/-- Coordinates of the selector cable. Order is the order of the external slots. -/
def profileCode {A : Type*} [DecidableEq A] {π : A → ℕ} {b j : ℕ} (code : A ↪ (Fin b → Bool)) :
    WordsOfContent (Fin j) A π ↪ (Fin j → Fin b → Bool) where
  toFun w i := code (w.1 i)
  inj' := fun _ _ h ↦ Subtype.ext (funext fun i ↦ code.injective (congrFun h i))

end

end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StudentTail
section
/-! # Student upper tail as a Gaussian scale mixture

Conditioning on the independent chi radius of the denominator expresses the
Student upper tail as an average of standard normal upper tails.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open MeasureTheory

section

/-- The upper tail for `d` degrees of freedom, obtained by conditioning the
Student ratio on its chi-distributed denominator. -/
def studentTail (d : ℕ) (s : ℝ) : ℝ :=
  ∫ h : ℝ, chiDensity d h * normalTail (s / Real.sqrt d * h)

private lemma norm_chiDensity_mul_normalTail_le {d : ℕ} (hd : 0 < d) (k h : ℝ) :
    ‖chiDensity d h * normalTail (k * h)‖ ≤ chiDensity d h := by
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (chiDensity_nonneg hd h) (normalTail_nonneg _))]
  exact mul_le_of_le_one_right (chiDensity_nonneg hd h) (normalTail_le_one _)

lemma integrable_chiDensity_mul_normalTail {d : ℕ} (hd : 0 < d) (k : ℝ) :
    Integrable (fun h ↦ chiDensity d h * normalTail (k * h)) := by
  apply (integrable_chiDensity hd).mono'
  · exact ((measurable_chiDensity d).mul
      (normalTail_continuous.measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
  · exact ae_of_all _ (norm_chiDensity_mul_normalTail_le hd k)

theorem studentTail_continuous {d : ℕ} (hd : 0 < d) : Continuous (studentTail d) := by
  unfold studentTail
  apply continuous_of_dominated (bound := chiDensity d)
  · exact fun s ↦ (integrable_chiDensity_mul_normalTail hd (s / Real.sqrt d)).aestronglyMeasurable
  · exact fun s ↦ ae_of_all _ (norm_chiDensity_mul_normalTail_le hd (s / Real.sqrt d))
  · exact integrable_chiDensity hd
  · exact ae_of_all _ fun h ↦ continuous_const.mul
      (normalTail_continuous.comp ((continuous_id.div_const _).mul continuous_const))

theorem studentTail_nonneg (d : ℕ) (s : ℝ) : 0 ≤ studentTail d s := by
  rcases d.eq_zero_or_pos with rfl | hd
  · simp [studentTail, chiDensity, chiNormalizer]
  · exact integral_nonneg fun h ↦ mul_nonneg (chiDensity_nonneg hd h) (normalTail_nonneg _)

theorem studentTail_le_one {d : ℕ} (hd : 0 < d) (s : ℝ) : studentTail d s ≤ 1 := by
  rw [← integral_chiDensity hd]
  exact integral_mono (integrable_chiDensity_mul_normalTail hd (s / Real.sqrt d))
    (integrable_chiDensity hd) fun h ↦ mul_le_of_le_one_right (chiDensity_nonneg hd h) (normalTail_le_one _)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StudentRatio
section
/-! # Student tails as probabilities of Gaussian ratios -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open MeasureTheory ProbabilityTheory Set

section

/-- The upper tail of the ratio of a standard normal to an independent
normalized Gaussian radius, including the threshold endpoint. -/
theorem gaussianRatio_tail {d : ℕ} (hd : 0 < d) (s : ℝ) :
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (gaussianReal 0 1)).real
      {p | s ≤ Real.sqrt d * p.2 / ‖p.1‖} = studentTail d s := by
  let B : Set (EuclideanSpace ℝ (Fin d) × ℝ) := {p | s ≤ Real.sqrt d * p.2 / ‖p.1‖}
  have hB : MeasurableSet B := measurableSet_le measurable_const (by fun_prop)
  let f (r : ℝ) := (gaussianReal 0 1).real {z | s ≤ Real.sqrt d * z / r}
  have hd' : 0 < Real.sqrt d := by positivity
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  calc
    _ = ∫ x : EuclideanSpace ℝ (Fin d), f ‖x‖ ∂stdGaussian _ := by
      change (((stdGaussian _).prod (gaussianReal 0 1)) B).toReal = _
      rw [Measure.prod_apply hB, ← integral_toReal (measurable_measure_prodMk_left hB).aemeasurable
        (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
      rfl
    _ = ∫ r, chiDensity d r * f r := integral_stdGaussian_norm_eq_chi hd _
    _ = studentTail d s := by
      apply integral_congr_ae
      filter_upwards with r
      by_cases hr : 0 < r
      · have hs : {z : ℝ | s ≤ Real.sqrt d * z / r} = Ici (s / Real.sqrt d * r) := by
          ext z
          simp only [mem_ofPred_eq, mem_Ici, le_div_iff₀ hr]
          rw [div_mul_eq_mul_div, div_le_iff₀ hd', mul_comm _ z]
        dsimp only [f]
        rw [hs]
        exact congrArg (chiDensity d r * ·) (measureReal_congr Ioi_ae_eq_Ici.symm)
      · simp [chiDensity, chiKernel, hr]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0057
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.PermutationCover
section
/-! # Covering ordered pairs by permutations

The counting argument in the permutation-stretch lemma applies to any finite
transitive action. We count lists missing each prescribed ordered pair and
take a union bound before retaining the distinct entries of a successful list.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset

variable (G X : Type*) [Group G] [Fintype G] [Fintype X] [MulAction G X]
    [MulAction.IsPretransitive G X]

/-- The number of group elements sending a fixed point to a given target
times the size of the homogeneous space is the order of the group. -/
theorem card_smul_fiber_mul_card (x y : X) [DecidableEq X] :
    Fintype.card {g : G // g • x = y} * Fintype.card X = Fintype.card G := by
  classical
  have h (z : X) :
      Fintype.card {g : G // g • x = z} = Fintype.card {g : G // g • x = y} := by
    obtain ⟨t, ht⟩ := MulAction.exists_smul_eq G z y
    exact Fintype.card_congr ((Equiv.mulLeft t).subtypeEquiv (fun g => by
      change g • x = z ↔ (t * g) • x = y
      rw [mul_smul, ← ht]
      exact (MulAction.injective t).eq_iff.symm))
  have hsum := Fintype.card_congr (Equiv.sigmaFiberEquiv (fun g : G => g • x))
  rw [Fintype.card_sigma] at hsum
  simpa [h, mul_comm] using hsum

/-- If the union bound for lists of length `M` is strictly less than one,
there is a set of at most `M` group elements carrying every point to every
other point. -/
theorem exists_action_cover_of_missedPairs_lt_one [Nonempty X] (M : ℕ)
    (hM : (Fintype.card X : ℝ)^2 * (1 - 1 / (Fintype.card X : ℝ))^M < 1) :
    ∃ P : Finset G, P.card ≤ M ∧ ∀ x y : X, ∃ g ∈ P, g • x = y := by
  classical
  let N : ℝ := Fintype.card X
  let Q : ℝ := Fintype.card G
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (Fintype.card_pos (α := X))
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast (Fintype.card_pos (α := G))
  let misses (p : X × X) : Finset G := univ.filter (fun g => g • p.1 ≠ p.2)
  have hmisses (p : X × X) : ((misses p).card : ℝ) = Q * (1 - 1 / N) := by
    let good := Fintype.card {g : G // g • p.1 = p.2}
    have hgood : (good : ℝ) * N = Q := by
      dsimp [good, N, Q]
      exact_mod_cast card_smul_fiber_mul_card G X p.1 p.2
    have htotal : good + (misses p).card = Fintype.card G := by
      simpa [good, misses, Fintype.card_subtype] using
        (card_filter_add_card_filter_not (s := univ) (fun g : G => g • p.1 = p.2))
    have ht : (good : ℝ) + (misses p).card = Q := by dsimp [Q]; exact_mod_cast htotal
    field_simp [hN.ne']
    nlinarith [congrArg (fun t : ℝ => t * N) ht]
  let bad (p : X × X) : Finset (Fin M → G) := Fintype.piFinset (fun _ => misses p)
  have hbad (p : X × X) : ((bad p).card : ℝ) = (Q * (1 - 1 / N))^M := by
    rw [show (bad p).card = (misses p).card ^ M from Fintype.card_piFinset_const _ _, Nat.cast_pow,
      hmisses]
  have hcount : (((univ.biUnion bad).card : ℕ) : ℝ) ≤ N^2 * (Q * (1 - 1 / N))^M := by
    calc
      _ ≤ ((∑ p, (bad p).card : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
      _ = _ := by simp [Nat.cast_sum, hbad, Fintype.card_prod, N, pow_two]
  have hall : (univ.biUnion bad).card < Fintype.card (Fin M → G) := by
    have hp : 0 < Q^M := pow_pos hQ _
    change N^2 * (1 - 1 / N)^M < 1 at hM
    have hlt : (((univ.biUnion bad).card : ℕ) : ℝ) < Q^M := calc
      _ ≤ _ := hcount
      _ = (N^2 * (1 - 1 / N)^M) * Q^M := by rw [mul_pow]; ring
      _ < Q^M := by simpa using mul_lt_mul_of_pos_right hM hp
    rw [Fintype.card_pi_const]
    dsimp [Q] at hlt
    exact_mod_cast hlt
  obtain ⟨f, hf⟩ : ∃ f, f ∉ univ.biUnion bad := by
    by_contra! h
    exact (card_lt_iff_ne_univ _).mp hall (eq_univ_of_forall h)
  refine ⟨univ.image f, ?_, fun x y => ?_⟩
  · simpa using card_image_le (s := univ) (f := f)
  · have hxy : f ∉ bad (x,y) := fun h => hf (mem_biUnion.mpr ⟨(x,y), mem_univ _, h⟩)
    have hex : ∃ j, f j • x = y := by
      by_contra! h
      exact hxy (Fintype.mem_piFinset.mpr (fun i => mem_filter.mpr ⟨mem_univ _, h i⟩))
    obtain ⟨j, hj⟩ := hex
    exact ⟨f j, mem_image_of_mem f (mem_univ _), hj⟩

/-- The cover size in the proof of the permutation-stretch lemma, with the
manuscript's base-two logarithm. -/
theorem exists_small_action_cover [Nonempty X] :
    ∃ P : Finset G,
      P.card ≤ ⌈3 * (Fintype.card X : ℝ) * Real.logb 2 (2 * (Fintype.card X : ℝ))⌉₊ ∧
      ∀ x y : X, ∃ g ∈ P, g • x = y :=
  exists_action_cover_of_missedPairs_lt_one G X _ (missedPairs_lt_one _ Fintype.card_pos)

/-- The small cover consists of actual coordinate permutations of a prescribed
word type. Constant letter counts give the balanced words of the manuscript. -/
theorem exists_word_permutation_cover (ι α : Type*) [Fintype ι] [Fintype α] [DecidableEq α]
    (counts : α → ℕ) [Nonempty (WordsOfContent ι α counts)] :
    let N := Fintype.card (WordsOfContent ι α counts)
    ∃ P : Finset (Equiv.Perm ι), P.card ≤ ⌈3 * (N : ℝ) * Real.logb 2 (2 * (N : ℝ))⌉₊ ∧
      ∀ x y : WordsOfContent ι α counts, ∃ π ∈ P, ∀ i, x.1 (π.symm i) = y.1 i := by
  classical
  obtain ⟨P, hc, h⟩ := exists_small_action_cover (Equiv.Perm ι) (WordsOfContent ι α counts)
  refine ⟨P, hc, fun x y => ?_⟩
  obtain ⟨π, hπ, hxy⟩ := h x y
  exact ⟨π, hπ, fun i => congrArg (fun w : WordsOfContent ι α counts => w.1 i) hxy⟩

open Filter
open scoped Topology

/-- The balanced-word permutation covers in the stretch argument. Along the
multiples `m = R * k`, their base-two logarithms divided by `m` tend to
`log₂ R`. The covering equation has the orientation used in the restriction
at the common site. -/
theorem exists_balanced_permutation_covers {R : ℕ} (hR : 0 < R) :
    ∃ P : (k : ℕ) → Finset (Equiv.Perm (Fin (R * k))),
      (∀ k (i j : BalancedWords R k), ∃ π ∈ P k, j.1 ∘ π = i.1) ∧
      Tendsto (fun k : ℕ => Real.logb 2 (P k).card / ((R : ℝ) * k)) atTop (𝓝 (Real.logb 2 R)) := by
  classical
  let W := BalancedWords R
  have hpos (k : ℕ) : 0 < Fintype.card (W k) := Nat.pos_of_mul_pos_right
    ((card_balancedWords_mul_factorial R k) ▸ Nat.factorial_pos _)
  let (k : ℕ) : Nonempty (W k) := Fintype.card_pos_iff.mp (hpos k)
  choose P hsize hcover using
    (fun k : ℕ => exists_small_action_cover (Equiv.Perm (Fin (R * k))) (W k))
  refine ⟨P, ?_, ?_⟩
  · intro k i j
    obtain ⟨π, hπ, eq⟩ := hcover k i j
    refine ⟨π, hπ, funext fun t => ?_⟩
    have ht := (congrArg (fun w : W k => w.1 (π t)) eq).symm
    change j.1 (π t) = i.1 (π.symm (π t)) at ht
    simpa using ht
  · have hlo (k : ℕ) : Fintype.card (W k) ≤ (P k).card := by
      let x : W k := Classical.choice (Fintype.card_pos_iff.mp (hpos k))
      have hsurj : Function.Surjective (fun p : P k => p.1 • x) := by
        intro y
        obtain ⟨p, hp, h⟩ := hcover k x y
        exact ⟨⟨p, hp⟩, h⟩
      simpa using Fintype.card_le_of_surjective _ hsurj
    have htop : Tendsto (fun k : ℕ => R * k) atTop atTop := by
      exact tendsto_atTop_mono (f := fun k : ℕ => k) (fun k => Nat.le_mul_of_pos_left k hR) tendsto_id
    have herr := (tendsto_permutationCover_error R).comp htop
    let A : ℝ := Real.logb 2 (4 * (1 + Real.logb 2 R))
    have hupper : Tendsto (fun k : ℕ => Real.logb 2 R +
        (A + Real.logb 2 (R * k : ℕ)) / (R * k : ℕ)) atTop (𝓝 (Real.logb 2 R)) := by
      simpa [A, Function.comp_def] using (tendsto_const_nhds (x := Real.logb 2 R)).add herr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_logb_card_balancedWords_div_length hR) hupper
    · filter_upwards with k
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos k)
        (by exact_mod_cast hlo k)
    · filter_upwards [eventually_gt_atTop 0] with k hk
      have hlen : 0 < (R : ℝ) * (k : ℝ) := by positivity
      have h := permutationCover_logb_le hR (Nat.mul_pos hR hk) (hpos k)
        ((hpos k).trans_le (hlo k)) (card_balancedWords_le R k) (hsize k)
      apply (div_le_iff₀ hlen).mpr
      push_cast at h ⊢
      dsimp only [A]
      field_simp
      linarith

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StretchLimit
section
/-! # Passing to the limit in the permutation stretch

The two upper bounds on the selected summand apply to the same word. After
adding the first with weight `λ` to the second, the sum of the prices of the
letters is bounded by length times the highest letter price. This makes the
bound uniform in the choice of word and permits the limit in Lemma `stretch`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Real
open scoped BigOperators Topology

/-- The selected summand estimates of the permutation stretch imply the
ordinary-sum bound for the combined price `λ a + b + c`. Here `bc` is `b+c`,
`N` is the balanced-word count, and `M` counts the covering permutations.
The word length runs through the multiples `R * k` of the alphabet size. -/
theorem permutationStretch_sum_bound {R L : ℕ} (hR : 0 < R) (hL : 0 < L)
    {lam D E aX bcX : ℝ} (hlam : 0 ≤ lam)
    (a bc : Fin L → ℝ) (N M : ℕ → ℕ)
    (hincrement : bcX = aX + E * logb 2 R)
    (hN : Tendsto (fun k : ℕ ↦ logb 2 (N k) / ((R : ℝ) * k)) atTop (𝓝 (logb 2 R)))
    (hM : Tendsto (fun k : ℕ ↦ logb 2 (M k) / ((R : ℝ) * k)) atTop (𝓝 (logb 2 R)))
    (hselect : ∀ k : ℕ, 0 < k → ∃ (w : Fin (R * k) → Fin L) (z : ℝ),
      (R : ℝ) * k * (aX - D * logb 2 R) + (D + E) * logb 2 (N k) ≤
        z + D * ((R : ℝ) * k) * logb 2 L ∧
      z ≤ (∑ j, a (w j)) + E * logb 2 (M k) ∧
      z ≤ (∑ j, bc (w j)) + E * ((R : ℝ) * k) * logb 2 L) :
    ∃ i : Fin L, lam * aX + bcX ≤ lam * a i + bc i + ((lam + 1) * D + E) * logb 2 L := by
  classical
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun l => lam * a l + bc l)
    Finset.univ_nonempty
  refine ⟨i, ?_⟩
  let P := aX - D * logb 2 R
  let bound (k : ℕ) := (lam + 1) *
      (P + (D + E) * (logb 2 (N k) / ((R : ℝ) * k)) - D * logb 2 L) -
      lam * E * (logb 2 (M k) / ((R : ℝ) * k)) - E * logb 2 L
  have hbound : ∀ᶠ k : ℕ in atTop, bound k ≤ lam * a i + bc i := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    obtain ⟨w, z, hlow, ha, hbc⟩ := hselect k hk
    have hlength : 0 < (R : ℝ) * k := by positivity
    have hwords : lam * (∑ j, a (w j)) + (∑ j, bc (w j)) ≤
        ((R : ℝ) * k) * (lam * a i + bc i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      calc
        _ ≤ ∑ _j : Fin (R * k), (lam * a i + bc i) :=
          Finset.sum_le_sum fun j _ => hi (w j) (Finset.mem_univ _)
        _ = _ := by simp [mul_add]
    change (R : ℝ) * k * P + _ ≤ _ at hlow
    apply (mul_le_mul_iff_right₀ hlength).mp
    dsimp only [bound]
    have hcancel : (logb 2 (N k) / ((R : ℝ) * k)) * ((R : ℝ) * k) = logb 2 (N k) :=
      div_mul_cancel₀ _ hlength.ne'
    linarith only [hwords, hbc, mul_le_mul_of_nonneg_left ha hlam,
      mul_le_mul_of_nonneg_left hlow (show 0 ≤ lam + 1 by positivity),
      congrArg (fun x => lam * E * x) (div_mul_cancel₀ (logb 2 (M k)) hlength.ne'),
      congrArg (fun x => (lam + 1) * (D + E) * x) hcancel]
  have hlim : Tendsto bound atTop (𝓝 ((lam + 1) * (P + (D + E) * logb 2 R - D * logb 2 L) -
      lam * E * logb 2 R - E * logb 2 L)) := by
    dsimp only [bound]
    exact (((((hN.const_mul (D + E)).const_add P).sub_const (D * logb 2 L)).const_mul
      (lam + 1)).sub (hM.const_mul (lam * E))).sub_const _
  have hfinal := le_of_tendsto hlim hbound
  dsimp only [P] at hfinal
  linarith only [hfinal, hincrement]

/-- Apply the stretch limit to the actual balanced words and their coordinate
permutation covers. For every cover it suffices to establish the three finite
price estimates for one common product word. -/
theorem permutationStretch_sum_bound_of_covers {R L : ℕ} (hR : 0 < R) (hL : 0 < L)
    {lam D E aX bcX : ℝ} (hlam : 0 ≤ lam) (a bc : Fin L → ℝ)
    (hincrement : bcX = aX + E * logb 2 R)
    (hselect : ∀ k : ℕ, 0 < k → ∀ P : Finset (Equiv.Perm (Fin (R * k))),
      (∀ i j : BalancedWords R k, ∃ perm ∈ P, j.1 ∘ perm = i.1) →
      ∃ (w : Fin (R * k) → Fin L) (z : ℝ),
        (R : ℝ) * k * (aX - D * logb 2 R) +
            (D + E) * logb 2 (Fintype.card (BalancedWords R k)) ≤
          z + D * ((R : ℝ) * k) * logb 2 L ∧
        z ≤ (∑ j, a (w j)) + E * logb 2 P.card ∧
        z ≤ (∑ j, bc (w j)) + E * ((R : ℝ) * k) * logb 2 L) :
    ∃ i : Fin L, lam * aX + bcX ≤ lam * a i + bc i + ((lam + 1) * D + E) * logb 2 L := by
  obtain ⟨P, hcover, hlimit⟩ := exists_balanced_permutation_covers hR
  exact permutationStretch_sum_bound hR hL hlam a bc
    (fun k => Fintype.card (BalancedWords R k)) (fun k => (P k).card) hincrement
    (tendsto_logb_card_balancedWords_div_length hR) hlimit
    (fun k hk => hselect k hk (P k) (hcover k))

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PatchPrice
section
/-! # Prices on a Euclidean patch and their infinitesimal limits

The synchronized convexity inequality can be used within a bounded patch.
At an interior point every fixed finite configuration lies in the patch
after a sufficiently small dilation.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter Set
open scoped Classical Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint convexity of placed prices when all the endpoints belong to a patch. -/
def JointlyConvexPriceOn (C : Set E) (δ : Finset E → ℝ) : Prop :=
  ∀ (P : Finset (E × E)), P.Nonempty → (∀ p ∈ P, p.1 ∈ C ∧ p.2 ∈ C) →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      δ (P.image fun p ↦ a • p.1 + b • p.2) ≤
        a * δ (P.image Prod.fst) + b * δ (P.image Prod.snd)

/-- All rescaled finite prices at the same point have the specified limits. -/
def IsTangentPriceAt (δ : Finset E → ℝ) (y : E) (D : Finset E → ℝ) : Prop :=
  ∀ S : Finset E, S.Nonempty → Tendsto (fun h : ℝ ↦ δ (S.image (fun w ↦ y + h • w)) / h)
    (𝓝[>] 0) (𝓝 (D S))

theorem eventually_patch_image_subset {C : Set E} {y : E} (hy : y ∈ interior C) (S : Finset E) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (S.image (fun w ↦ y + h • w) : Set E) ⊆ C := by
  have hx (x : E) : Tendsto (fun h : ℝ ↦ y + h • x) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    have hc : Continuous (fun h : ℝ ↦ y + h • x) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [(eventually_all_finset S).mpr fun x _ ↦ (hx x) (mem_interior_iff_mem_nhds.mp hy)]
    with h hh
  intro z hz
  obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hz
  exact hh x hx'

/-- Synchronized interpolation specializes to convexity in the dilation parameter
on any interval for which the dilated sites stay in the patch. -/
theorem JointlyConvexPriceOn.convexOn_dilation {C : Set E} {δ : Finset E → ℝ}
    (hc : JointlyConvexPriceOn C δ) (S : Finset E) (hS : S.Nonempty) (y : E) {I : Set ℝ}
    (hI : Convex ℝ I) (hloc : ∀ t ∈ I, ∀ x ∈ S, y + t • x ∈ C) :
    ConvexOn ℝ I (fun t ↦ δ (S.image (fun x ↦ y + t • x))) := by
  refine ⟨hI, ?_⟩
  intro t ht s hs a b ha hb hab
  let P := S.image (fun x ↦ (y + t • x, y + s • x))
  have hP : ∀ p ∈ P, p.1 ∈ C ∧ p.2 ∈ C := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hloc t ht x hx, hloc s hs x hx⟩
  have h := hc P (hS.image _) hP a b ha hb hab
  have haff (x : E) : a • (y + t • x) + b • (y + s • x) = y + (a * t + b * s) • x := by
    rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul,
      hab, one_smul, add_smul]
  simpa only [P, Finset.image_image, Function.comp_def, haff, smul_eq_mul] using h

/-- The tangent price exists simultaneously on all finite configurations at an
interior point. Nonnegativity bounds the convex secant slopes from below. -/
theorem exists_tangentPriceAt {C : Set E} {δ : Finset E → ℝ} (hc : JointlyConvexPriceOn C δ)
    {y : E} (hy : y ∈ interior C) (hy0 : δ {y} = 0)
    (hnonneg : ∀ (S : Finset E), S.Nonempty → (S : Set E) ⊆ C → 0 ≤ δ S) :
    ∃ D : Finset E → ℝ, IsTangentPriceAt δ y D := by
  have hex (S : Finset E) (hS : S.Nonempty) :
      ∃ l : ℝ, 0 ≤ l ∧ Tendsto (fun h : ℝ ↦ δ (S.image (fun w ↦ y + h • w)) / h)
        (𝓝[>] 0) (𝓝 l) := by
    obtain ⟨R, hR, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (eventually_patch_image_subset hy S)
    have hI (t : ℝ) (ht : t ∈ Icc 0 R) : (S.image (fun x ↦ y + t • x) : Set E) ⊆ C := by
      rcases ht.1.eq_or_lt with h | h
      · subst t
        simpa [Finset.image_const hS] using interior_subset hy
      · exact hsub ⟨h, ht.2⟩
    apply exists_tangentPrice hR (hc.convexOn_dilation S hS y (convex_Icc _ _)
      (fun t ht x hx ↦ hI t ht (Finset.mem_image_of_mem _ hx)))
    · simpa [Finset.image_const hS] using hy0
    · exact fun t ht ↦ hnonneg _ (hS.image _) (hI t ht)
  refine ⟨fun S ↦ if hS : S.Nonempty then (hex S hS).choose else 0, ?_⟩
  intro S hS
  simpa [hS] using (hex S hS).choose_spec.2

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TangentProperties
section
/-! # Structural properties of tangent diagonal prices

Blowing up a patch at an interior point preserves its finite price
inequalities and makes the limiting price homogeneous.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    {δ D : Finset E → ℝ} {y : E}

theorem IsTangentPriceAt.monotone (ht : IsTangentPriceAt δ y D) (hy : y ∈ interior C)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → (T : Set E) ⊆ C → δ S ≤ δ T)
    ⦃S T : Finset E⦄ (hS : S.Nonempty) (hST : S ⊆ T) : D S ≤ D T := by
  apply le_of_tendsto_of_tendsto (ht S hS) (ht T (hS.mono hST))
  filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy T] with h (hh : 0 < h) hTC
  apply div_le_div_of_nonneg_right _ hh.le
  exact hmono (hS.image _) (Finset.image_subset_image hST) hTC

theorem IsTangentPriceAt.intersectingSubmodular (ht : IsTangentPriceAt δ y D)
    (hy : y ∈ interior C)
    (hsubmod : ∀ ⦃A B : Finset E⦄, (A : Set E) ⊆ C → (B : Set E) ⊆ C → (A ∩ B).Nonempty →
      δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B) :
    IntersectingSubmodular D := by
  intro A B hI
  have hA := hI.mono Finset.inter_subset_left
  have hB := hI.mono Finset.inter_subset_right
  have hU := hA.mono (Finset.subset_union_left (s₂ := B))
  apply le_of_tendsto_of_tendsto ((ht _ hU).add (ht _ hI)) ((ht _ hA).add (ht _ hB))
  filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy A,
    eventually_patch_image_subset hy B] with h (hh : 0 < h) hAC hBC
  let g := fun x : E ↦ y + h • x
  have hinj : Function.Injective g := (add_right_injective y).comp (smul_right_injective E hh.ne')
  have heq := Finset.image_inter A B hinj
  have hsub := hsubmod hAC hBC (heq ▸ hI.image g)
  simp only [← add_div]
  apply div_le_div_of_nonneg_right _ hh.le
  change δ ((A ∪ B).image g) + δ ((A ∩ B).image g) ≤ _
  rw [Finset.image_union, heq]
  exact hsub

theorem IsTangentPriceAt.jointlyConvex (ht : IsTangentPriceAt δ y D)
    (hy : y ∈ interior C) (hj : JointlyConvexPriceOn C δ) : JointlyConvexPrice D := by
  intro P hP a b ha hb hab
  let M (p : E × E) := a • p.1 + b • p.2
  apply le_of_tendsto_of_tendsto (ht (P.image M) (hP.image _))
    (((ht (P.image Prod.fst) (hP.image _)).const_mul a).add
      ((ht (P.image Prod.snd) (hP.image _)).const_mul b))
  filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy (P.image Prod.fst),
    eventually_patch_image_subset hy (P.image Prod.snd)] with h (hh : 0 < h) h₁ h₂
  let g := fun x : E ↦ y + h • x
  let mapPair := fun p : E × E ↦ (g p.1, g p.2)
  have hin : ∀ p ∈ P.image mapPair, p.1 ∈ C ∧ p.2 ∈ C := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨h₁ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq)),
      h₂ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq))⟩
  have hineq := hj (P.image mapPair) (hP.image _) hin a b ha hb hab
  have hmap (p : E × E) : a • (g p.1) + b • (g p.2) = g (M p) := by
    dsimp [g, M]
    rw [smul_add, smul_add, smul_add, smul_comm a h, smul_comm b h]
    calc
      _ = (a • y + b • y) + (h • a • p.1 + h • b • p.2) := by abel
      _ = _ := by rw [← add_smul, hab, one_smul]
  simp only [Finset.image_image, Function.comp_def, mapPair, hmap] at hineq
  change δ ((P.image M).image g) / _ ≤ a * (δ ((P.image Prod.fst).image g) / _) +
    b * (δ ((P.image Prod.snd).image g) / _)
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ hh.le
  simpa only [Finset.image_image, Function.comp_def] using hineq

theorem IsTangentPriceAt.homogeneous (ht : IsTangentPriceAt δ y D)
    (S : Finset E) (hS : S.Nonempty) (t : ℝ) (htpos : 0 < t) :
    D (S.image (t • ·)) = t * D S := by
  have hlim := tangentPrice_rescale (f := fun h : ℝ ↦ δ (S.image fun x ↦ y + h • x))
    (ht S hS) htpos
  apply tendsto_nhds_unique (ht _ (hS.image _))
  simpa only [Finset.image_image, Function.comp_def, smul_smul, mul_comm t] using hlim

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PatchHull
section
/-! # Finite convex hulls inside a patch

Keeping all occupied sites fixed and moving one extra index along a straight
segment yields the convexity of its price sublevel within the patch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    {δ : Finset E → ℝ}

theorem JointlyConvexPriceOn.price_insert_of_mem_convexHull (hj : JointlyConvexPriceOn C δ)
    (hc : Convex ℝ C)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → (T : Set E) ⊆ C → δ S ≤ δ T)
    (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C)
    {z : E} (hz : z ∈ convexHull ℝ (S : Set E)) : δ (insert z S) = δ S := by
  have hzC := convexHull_min hSC hc hz
  have hsub : (↑(insert z S) : Set E) ⊆ C := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hzC hSC
  refine le_antisymm ?_ (hmono hS (Finset.subset_insert _ _) hsub)
  let L := {w : E | δ (insert w S) ≤ δ S}
  have hSL : (S : Set E) ⊆ C ∩ L := fun x hx ↦ ⟨hSC hx, by simp [L, Finset.insert_eq_of_mem hx]⟩
  suffices hCL : Convex ℝ (C ∩ L) from (convexHull_min hSL hCL hz).2
  intro x hx y hy a b ha hb hab
  refine ⟨hc hx.1 hy.1 ha hb hab, ?_⟩
  let P := S.image (fun s ↦ (s, s))
  have hin : ∀ p ∈ insert (x,y) P, p.1 ∈ C ∧ p.2 ∈ C := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨hx.1, hy.1⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨hSC hs, hSC hs⟩
  have h := hj (insert (x,y) P) (Finset.insert_nonempty _ _) hin a b ha hb hab
  have hid (s : E) : a • s + b • s = s := by rw [← add_smul, hab, one_smul]
  simp [P, Finset.image_image, Function.comp_def, hid] at h
  change δ (insert (a • x + b • y) S) ≤ δ S
  calc
    _ ≤ a * δ (insert x S) + b * δ (insert y S) := h
    _ ≤ a * δ S + b * δ S := add_le_add
      (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = _ := by rw [← add_mul, hab, one_mul]

theorem JointlyConvexPriceOn.price_union_of_subset_convexHull (hj : JointlyConvexPriceOn C δ)
    (hc : Convex ℝ C)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → (T : Set E) ⊆ C → δ S ≤ δ T)
    (S T : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) : δ (S ∪ T) = δ S := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert z T hz ih =>
    have hT' : (T : Set E) ⊆ convexHull ℝ (S : Set E) :=
      fun _ hy ↦ hT (Finset.mem_insert_of_mem hy)
    have hsub : (S : Set E) ⊆ ↑(S ∪ T) := Finset.subset_union_left
    have hUC : (↑(S ∪ T) : Set E) ⊆ C := by
      simpa only [Finset.coe_union] using Set.union_subset hSC (hT'.trans (convexHull_min hSC hc))
    rw [Finset.union_insert, hj.price_insert_of_mem_convexHull hc hmono _
      (hS.mono Finset.subset_union_left) hUC (convexHull_mono hsub (hT (Finset.mem_insert_self z T))),
      ih hT']

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.EuclideanPrice
section
/-! # Diagonal price inequalities on an embedded Euclidean patch

These properties are the inputs to the geometric part of the flat
diagonal law. Joint convexity and the metric bounds are only needed within
the embedded patch. Monotonicity and intersecting submodularity are properties
of the price on finite collections of sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped Classical

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure DiagonalPriceLawsOn (C : Set E) (δ : Finset E → ℝ) : Prop where
  monotone : Monotone δ
  submodular : IntersectingSubmodular δ
  jointlyConvex : JointlyConvexPriceOn C δ
  wire : ∀ a ∈ C, ∀ b ∈ C, δ {a, b} = dist a b
  triangle_le : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, δ {a, b, c} ≤
    (dist a b + dist b c + dist c a) / 2

namespace DiagonalPriceLawsOn

variable {C : Set E} {δ : Finset E → ℝ} (H : DiagonalPriceLawsOn C δ)

include H

theorem mono_patch {C' : Set E} (h : C' ⊆ C) : DiagonalPriceLawsOn C' δ where
  monotone := H.monotone
  submodular := H.submodular
  jointlyConvex P hP hPC := H.jointlyConvex P hP fun p hp ↦ ⟨h (hPC p hp).1, h (hPC p hp).2⟩
  wire a ha b hb := H.wire a (h ha) b (h hb)
  triangle_le a ha b hb c hc := H.triangle_le a (h ha) b (h hb) c (h hc)

theorem singleton {a : E} (ha : a ∈ C) : δ {a} = 0 := by
  simpa using H.wire a ha a ha

theorem pair {a b : E} (ha : a ∈ C) (hb : b ∈ C) : δ {a,b} = dist a b := by
  exact H.wire a ha b hb

theorem nonneg (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C) : 0 ≤ δ S := by
  obtain ⟨x, hx⟩ := hS
  exact (H.singleton (hSC hx)).symm.le.trans (H.monotone (Finset.singleton_subset_iff.mpr hx))

end DiagonalPriceLawsOn

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PatchPullback
section
/-! # Restricting finite prices to an affine subspace -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open scoped Classical

/-- Intersecting submodularity pulls back along an injection of sites. -/
theorem IntersectingSubmodular.pullback {E F : Type*} [DecidableEq E] [DecidableEq F]
    {δ : Finset F → ℝ} (h : IntersectingSubmodular δ) (f : E → F) (hf : Function.Injective f) :
    IntersectingSubmodular (fun S ↦ δ (S.image f)) := by
  intro A B hI
  simpa only [Finset.image_union, Finset.image_inter A B hf] using
    h (A := A.image f) (B := B.image f) (Finset.image_inter A B hf ▸ hI.image f)

/-- Monotonicity of prices is preserved under a relabeling or an identification of sites. -/
theorem monotone_price_image {E F : Type*} [DecidableEq F] {δ : Finset F → ℝ}
    (h : Monotone δ) (f : E → F) : Monotone (fun S : Finset E ↦ δ (S.image f)) :=
  fun _ _ hST ↦ h (Finset.image_subset_image hST)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint convexity pulls back by any affine map carrying the source patch into
the target patch. In particular this applies to an affine isometry onto the
affine span of a finite configuration. -/
theorem JointlyConvexPriceOn.pullback {C : Set E} {C' : Set F} {δ : Finset F → ℝ}
    (hj : JointlyConvexPriceOn C' δ) (f : E →ᵃ[ℝ] F) (hf : Set.MapsTo f C C') :
    JointlyConvexPriceOn C (fun S ↦ δ (S.image f)) := by
  intro P hP hPC a b ha hb hab
  let pair := fun p : E × E ↦ (f p.1, f p.2)
  have hmap : ∀ p ∈ P.image pair, p.1 ∈ C' ∧ p.2 ∈ C' := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hf (hPC q hq).1, hf (hPC q hq).2⟩
  have h := hj (P.image pair) (hP.image _) hmap a b ha hb hab
  have hcomb (p : E × E) : f (a • p.1 + b • p.2) = a • f p.1 + b • f p.2 := by
    rw [show a = 1-b by linarith, ← AffineMap.lineMap_apply_module, ← AffineMap.lineMap_apply_module]
    exact f.apply_lineMap _ _ _
  simpa only [pair, Finset.image_image, Function.comp_def, hcomb] using h

/-- Restrict all the diagonal price laws along an affine isometric embedding. -/
theorem DiagonalPriceLawsOn.comp_affineIsometry {C : Set F} {δ : Finset F → ℝ}
    (H : DiagonalPriceLawsOn C δ) (f : E →ᵃⁱ[ℝ] F) :
    DiagonalPriceLawsOn (f ⁻¹' C) (fun S ↦ δ (S.image f)) where
  monotone := monotone_price_image H.monotone f
  submodular := H.submodular.pullback f f.injective
  jointlyConvex := H.jointlyConvex.pullback f.toAffineMap (fun _ hx ↦ hx)
  wire a ha b hb := by simpa using H.wire (f a) ha (f b) hb
  triangle_le := by
    intro a ha b hb c hc
    simpa using H.triangle_le (f a) ha (f b) hb (f c) hc

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PriceContinuity
section
/-! # Uniform support bounds control polytope prices

A fixed polytope containing the unit ball absorbs errors in support values.
Separation of a point from a finite convex hull detects inclusion by testing
against unit vectors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open scoped RealInnerProductSpace Classical Pointwise
open Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem mem_hull_of_forall_unit (T : Finset E) (hT : T.Nonempty) (x : E)
    (h : ∀ u : E, ‖u‖ = 1 → ∃ y ∈ convexHull ℝ (T : Set E), ⟪u, x⟫ ≤ ⟪u, y⟫) :
    x ∈ convexHull ℝ (T : Set E) := by
  by_contra hx
  obtain ⟨f, c, hf, hfx⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (T.finite_toSet.isClosed_convexHull ℝ) hx
  let w := (InnerProductSpace.toDual ℝ E).symm f
  have hw (y : E) : ⟪w, y⟫ = f y := InnerProductSpace.toDual_symm_apply
  have hpos : 0 < ‖w‖ := by
    by_contra! hn
    have hw0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
    have hz (y : E) : f y = 0 := by simpa [hw0] using (hw y).symm
    obtain ⟨t, ht⟩ := hT
    exact (lt_irrefl (0 : ℝ)) (by simpa [hz] using (hf t (subset_convexHull ℝ _ ht)).trans hfx)
  obtain ⟨y, hy, hxy⟩ := h (‖w‖⁻¹ • w) (by simp [norm_smul, hpos.ne'])
  simp only [real_inner_smul_left, hw] at hxy
  exact (not_le.mpr ((hf y hy).trans hfx)) (le_of_mul_le_mul_left hxy (inv_pos.mpr hpos))

private theorem subset_hull_add_of_support_le (S T Q : Finset E) (hS : S.Nonempty)
    (hT : T.Nonempty) (hQ : Q.Nonempty)
    (hball : closedBall (0 : E) 1 ⊆ convexHull ℝ (Q : Set E))
    (ε : ℝ)
    (h : ∀ u ∈ sphere (0 : E) 1, support S hS u ≤ support T hT u + ε) :
    (S : Set E) ⊆ convexHull ℝ ((T + Q.image (ε • ·) : Finset E) : Set E) := by
  intro x hx
  apply mem_hull_of_forall_unit _ (hT.add (hQ.image _))
  intro u hu
  have hus : u ∈ sphere (0 : E) 1 := by simpa using hu
  obtain ⟨y, hy, hsup⟩ := T.exists_mem_eq_sup' hT (fun y ↦ ⟪u, y⟫)
  refine ⟨y + ε • u, ?_, ?_⟩
  · rw [Finset.coe_add, Finset.coe_image, convexHull_add]
    have hscale : ε • u ∈ convexHull ℝ ((fun y : E ↦ ε • y) '' (Q : Set E)) := by
      change ε • u ∈ convexHull ℝ (ε • (Q : Set E))
      rw [convexHull_smul]
      exact Set.smul_mem_smul_set (hball (sphere_subset_closedBall hus))
    exact Set.add_mem_add (subset_convexHull ℝ (T : Set E) hy) hscale
  · have hl : ⟪u, x⟫ ≤ support S hS u := S.le_sup' _ hx
    have hr : support T hT u = ⟪u, y⟫ := hsup
    simpa only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
      one_pow, mul_one, hr] using hl.trans (h u hus)

/-- Uniform support approximation on the unit sphere bounds the price error by
the same error times the price of a fixed polytope containing the unit ball. -/
theorem exists_price_lipschitz_of_jointConvex (δ : Finset E → ℝ)
    (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r →
      δ (S.image (r • ·)) = r * δ S) :
    ∃ C : ℝ, ∀ ε > 0, ∀ S T : Finset E, ∀ hS : S.Nonempty, ∀ hT : T.Nonempty,
      (∀ u ∈ sphere (0 : E) 1, |support S hS u - support T hT u| ≤ ε) →
          |δ S - δ T| ≤ C * ε := by
  obtain ⟨Q, hQball, _⟩ := (convex_closedBall (0 : E) 1).exists_subset_interior_convexHull_finset_of_isCompact
    (isCompact_closedBall _ _) (t := Set.univ) Filter.univ_mem
  have hball := hQball.trans interior_subset
  have hQ : Q.Nonempty := by
    by_contra! h
    subst Q
    simpa using hball (show (0 : E) ∈ closedBall 0 1 by simp)
  refine ⟨δ Q, ?_⟩
  intro ε he S T hS hT h
  have hdir (A B : Finset E) (hA : A.Nonempty) (hB : B.Nonempty)
      (hAB : ∀ u ∈ sphere (0 : E) 1, support A hA u ≤ support B hB u + ε) :
      δ A ≤ δ B + ε * δ Q := by
    let P := B + Q.image (ε • ·)
    have hP : P.Nonempty := hB.add (hQ.image _)
    have hsub := subset_hull_add_of_support_le A B Q hA hB hQ hball ε hAB
    calc
      δ A ≤ δ (P ∪ A) := hmono hA Finset.subset_union_right
      _ = δ P := price_union_of_subset_convexHull δ hjoint hmono P A hP hsub
      _ ≤ δ B + δ (Q.image (ε • ·)) := price_add_le_of_jointConvex δ hjoint hscale
        B _ hB (hQ.image _)
      _ = _ := by rw [hscale Q hQ ε he]
  have hST := hdir S T hS hT (fun u hu ↦ by linarith [(abs_le.mp (h u hu)).2])
  have hTS := hdir T S hT hS (fun u hu ↦ by linarith [(abs_le.mp (h u hu)).1])
  rw [mul_comm]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.WidthPartition
section
/-! # Splitting mean width over the maximizing sites

The normal cones cover all directions and have Gaussian-null pairwise overlaps.
This yields the sum of the marginal integrals at the end of the flat diagonal law.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Translate the sites so that the specified vertex is the origin. -/
def centeredSites (S : Finset E) (v : E) : Finset E := S.image (· - v)

theorem mem_normalConeAtZero_centeredSites (S : Finset E) (v u : E) :
    u ∈ normalConeAtZero (centeredSites S v) ↔ ∀ w ∈ S, ⟪u, w⟫ ≤ ⟪u, v⟫ := by
  simp [normalConeAtZero, centeredSites, inner_sub_right]

theorem sum_normalCone_indicators {S : Finset E} (h0 : 0 ∈ S) (u : E)
    (htie : ∀ x ∈ S, ∀ y ∈ S, ⟪u, x⟫ = ⟪u, y⟫ → x = y) :
    ∑ v ∈ S, (normalConeAtZero (centeredSites S v)).indicator (fun g ↦ max ⟪g, v⟫ 0) u =
      support S ⟨0, h0⟩ u := by
  obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup' (s := S) ⟨0, h0⟩ (fun x ↦ ⟪u, x⟫)
  change support S ⟨0, h0⟩ u = ⟪u, v⟫ at hmax
  have hu : ∀ w ∈ S, ⟪u, w⟫ ≤ ⟪u, v⟫ := fun w hw ↦
    (S.le_sup' (fun x ↦ ⟪u, x⟫) hw).trans_eq hmax
  rw [Finset.sum_eq_single_of_mem v hv]
  · rw [Set.indicator_of_mem ((mem_normalConeAtZero_centeredSites S v u).mpr hu)]
    exact (max_eq_left ((support_nonneg_of_zero_mem h0 u).trans_eq hmax)).trans hmax.symm
  · intro w hw hne
    apply Set.indicator_of_notMem
    intro h
    have hle := (mem_normalConeAtZero_centeredSites S w u).mp h v hv
    exact hne (htie w hw v hv (le_antisymm (hu w hw) hle))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Summing over all original sites gives the width exactly when the origin is
among the sites. The Gaussian hyperplanes on which the maximizer ties are null. -/
theorem sum_normalCone_marginals {S : Finset E} (h0 : 0 ∈ S) :
    ∑ v ∈ S, Real.sqrt (2 * Real.pi) *
      ∫ u in normalConeAtZero (centeredSites S v), max ⟪u, v⟫ 0 ∂stdGaussian E =
      meanWidth S ⟨0, h0⟩ := by
  rw [← Finset.mul_sum]
  unfold meanWidth
  congr 1
  simp_rw [← integral_indicator (measurableSet_normalConeAtZero _)]
  rw [← integral_finsetSum]
  · exact integral_congr_ae ((ae_no_ties S).mono fun u hu ↦ sum_normalCone_indicators h0 u hu)
  · intro v _
    exact ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const (𝕜 := ℝ) v |>.sup
      (integrable_const 0)).indicator (measurableSet_normalConeAtZero _)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.LocalPatch
section
/-!
# Local comparison at a site of a convex Euclidean patch

To estimate the increment when a new site separates from an old one, shrink
the configuration about the old site. The contracted points lie in its convex
hull. On dividing by the step size, the prices of the contracted configurations
converge to the tangent mean widths. Taking the dilation to infinity isolates
the directions that support the original site.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Normalized prices of translated and contracted finite configurations have
the specified Gaussian mean width as their tangent price at `y`. -/
def HasTangentMeanWidth (δ : Finset E → ℝ) (y : E) : Prop :=
  ∀ (U : Finset E) (hU : U.Nonempty),
    Tendsto (fun h : ℝ ↦ δ (U.image (fun w ↦ y + h • w)) / h)
      (𝓝[>] 0) (𝓝 (meanWidth U hU))

variable (δ : Finset E → ℝ)
  (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
  (hsub : IntersectingSubmodular δ)
  {S : Finset E}
  (hhull : ∀ T : Finset E, (T : Set E) ⊆ convexHull ℝ (S : Set E) →
    δ (S ∪ T) = δ S)

include hmono hsub hhull

omit [BorelSpace E] in
/-- At a fixed dilation `M`, the price increment at a site is bounded to
first order by the width increment of the centered dilate. -/
theorem eventually_price_increment_div_le_dilated {y : E} (hy : y ∈ S) (v : E)
    (htangent : HasTangentMeanWidth δ y) {M : ℝ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    let U := (centeredSites S y).image (M • ·)
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (δ (insert (y + h • v) S) - δ S) / h ≤
      meanWidth (insert v U) (Finset.insert_nonempty _ _) -
      meanWidth U ((Finset.Nonempty.image (⟨y, hy⟩ : S.Nonempty) _).image _) + ε := by
  let U := (centeredSites S y).image (M • ·)
  have hU : U.Nonempty := (Finset.Nonempty.image (⟨y, hy⟩ : S.Nonempty) _).image _
  have hlim := (htangent (insert v U) (Finset.insert_nonempty _ _)).sub (htangent U hU)
  have happ := hlim.eventually_lt_const (lt_add_of_pos_right _ hε)
  filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hM), happ] with h hh hbound
  let P := U.image (fun w ↦ y + h • w)
  have hPS : (P : Set E) ⊆ convexHull ℝ (S : Set E) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    rw [smul_smul]
    apply segment_subset_convexHull (s := (S : Set E)) hy ha
    rw [segment_eq_image']
    exact Set.mem_image_of_mem _ ⟨mul_nonneg hh.1.le hM.le, ((lt_div_iff₀ hM).mp hh.2).le⟩
  have hinc := price_increment_le_of_hull_patch δ hmono hsub hhull (hU.image _) hPS
    (y + h • v)
  simp only [Finset.image_insert, ← sub_div] at hbound
  exact (div_le_div_of_nonneg_right hinc hh.1.le).trans hbound.le

/-- Upper right marginal price at a site in terms of the positive part of the
motion projected onto directions supporting that site. -/
theorem eventually_price_increment_div_le_normalCone {y : E} (hy : y ∈ S)
    (v : E) (htangent : HasTangentMeanWidth δ y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (δ (insert (y + h • v) S) - δ S) / h ≤
      Real.sqrt (2 * Real.pi) *
        (∫ u in normalConeAtZero (centeredSites S y), max ⟪u, v⟫ 0 ∂stdGaussian E) + ε := by
  have h0 : 0 ∈ centeredSites S y := Finset.mem_image.mpr ⟨y, hy, sub_self y⟩
  have hlim := tendsto_meanWidth_insert_smul_sub h0 v
  have happ := hlim.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨M, hM, hnear⟩ := ((eventually_gt_atTop (0 : ℝ)).and happ).exists
  filter_upwards [eventually_price_increment_div_le_dilated δ hmono hsub hhull hy v htangent
    hM (half_pos hε)] with h hbound
  linarith

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FlatPatch
section
/-! # Passing from interior tangent prices to the price of a Euclidean patch

At a positive dilation, the marginal bound at each occupied site involves its
normal cone. These cones partition the Gaussian directions up to null sets.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Dilation about the origin preserves the normal cone at the corresponding site. -/
theorem normalConeAtZero_centeredSites_smul (S : Finset E) (v : E) {t : ℝ} (ht : 0 < t) :
    normalConeAtZero (centeredSites (S.image (t • ·)) (t • v)) =
      normalConeAtZero (centeredSites S v) := by
  ext u
  simp [mem_normalConeAtZero_centeredSites, real_inner_smul_right, ht]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private def marginal (S : Finset E) (v : E) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ u in normalConeAtZero (centeredSites S v),
    max ⟪u, v⟫ 0 ∂stdGaussian E

/-- The collective dilation increment is at most the sum of the individual
normal-cone marginals, even when several of the new sites coincide. -/
private theorem eventually_dilation_increment_div_le
    (δ : Finset E → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    {S : Finset E} (h0 : 0 ∈ S) (t : ℝ)
    (hlocal : ∀ v ∈ S, ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (δ (insert (t • v + h • v) (S.image (t • ·))) - δ (S.image (t • ·))) / h ≤
        marginal S v + ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (δ (S.image ((t + h) • ·)) - δ (S.image (t • ·))) / h ≤ meanWidth S ⟨0, h0⟩ + ε := by
  intro ε hε
  have hS : S.Nonempty := ⟨0, h0⟩
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  filter_upwards [self_mem_nhdsWithin, (eventually_all_finset S).mpr
    (fun v hv ↦ hlocal v hv (ε / S.card) (div_pos hε hcard))]
    with h (hh : 0 < h) hbound
  have hc := conditioning_image_le hmono hsub (hS.image (t • ·)) S ((t + h) • ·)
  calc
    _ ≤ (∑ v ∈ S, (δ (insert ((t + h) • v) (S.image (t • ·))) - δ (S.image (t • ·)))) / h :=
      div_le_div_of_nonneg_right (by linarith only [hc]) hh.le
    _ = ∑ v ∈ S, (δ (insert (t • v + h • v) (S.image (t • ·))) -
        δ (S.image (t • ·))) / h := by rw [Finset.sum_div]; simp_rw [add_smul]
    _ ≤ ∑ v ∈ S, (marginal S v + ε / S.card) := Finset.sum_le_sum hbound
    _ = meanWidth S ⟨0, h0⟩ + ε := by
      rw [Finset.sum_add_distrib, show ∑ v ∈ S, marginal S v = meanWidth S ⟨0, h0⟩ from
        sum_normalCone_marginals h0, Finset.sum_const, nsmul_eq_mul]
      field_simp

/-- The patch reduction of the flat diagonal law. Translate a relative interior
site to the origin and include it in `S`. The tangent hypothesis is used only at
strictly interior dilations of its vertices. The hull condition concerns the
dilated configurations inside the given patch. -/
theorem flatDiagonalLaw_of_tangentMeanWidth
    (δ : Finset E → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    {S : Finset E} (h0 : 0 ∈ S) (hzero : δ {0} = 0)
    (hhull : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ T : Finset E,
      (T : Set E) ⊆ convexHull ℝ (S.image (t • ·) : Set E) →
      δ (S.image (t • ·) ∪ T) = δ (S.image (t • ·)))
    (hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ δ (S.image (t • ·))))
    (hcont : ContinuousOn (fun t : ℝ ↦ δ (S.image (t • ·))) (Icc 0 1))
    (htan : ∀ t ∈ Ico (0 : ℝ) 1, ∀ v ∈ S, HasTangentMeanWidth δ (t • v)) :
    δ S = meanWidth S ⟨0, h0⟩ := by
  have hS : S.Nonempty := ⟨0, h0⟩
  have htan₀ : HasTangentMeanWidth δ 0 := by simpa using htan 0 ⟨le_rfl, zero_lt_one⟩ 0 h0
  have h := convexPatch_price_eq_of_eventually_increment_le hconv hcont
    (by simpa [Finset.image_const hS] using hzero) (by simpa using htan₀ S hS) ?_
  · simpa using h
  · intro t ht
    apply eventually_dilation_increment_div_le δ hmono hsub h0 t
    intro v hv ε hε
    have hy := Finset.mem_image_of_mem (t • ·) hv
    have hlocal := eventually_price_increment_div_le_normalCone δ
      (fun _ _ _ h ↦ hmono h) hsub (hhull t ht) hy v
      (htan t ⟨ht.1.le, ht.2⟩ v hv) hε
    simpa only [marginal, normalConeAtZero_centeredSites_smul S v ht.1] using hlocal

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TriangleWidth
section
/-! # Gaussian mean width of segments and triangles -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem normalized_integral_abs_inner (x : E) :
    Real.sqrt (2 * Real.pi) * ∫ u, |⟪u, x⟫| ∂(stdGaussian E) = 2 * ‖x‖ := by
  let L := innerSL ℝ x
  have hmap : (stdGaussian E).map L = (gaussianReal 0 1).map (‖x‖ * ·) := by
    rw [IsGaussian.map_eq_gaussianReal, gaussianReal_map_const_mul,
      integral_strongDual_stdGaussian, variance_dual_stdGaussian]
    simp [L, Real.toNNReal_of_nonneg (sq_nonneg ‖x‖)]
  have hi : (∫ u, |⟪u, x⟫| ∂(stdGaussian E)) =
      ‖x‖ * ∫ t : ℝ, |t| ∂(gaussianReal 0 1) := by
    calc
      _ = ∫ t : ℝ, |t| ∂((stdGaussian E).map L) := by
        rw [integral_map L.continuous.aemeasurable (by fun_prop)]
        simp only [L, innerSL_apply_apply, real_inner_comm x]
      _ = ∫ t : ℝ, |‖x‖ * t| ∂(gaussianReal 0 1) := by
        rw [hmap, integral_map (by fun_prop) (by fun_prop)]
      _ = _ := by simp [abs_mul, integral_const_mul]
  rw [hi, mul_left_comm, normalized_integral_abs_gaussianReal, mul_comm]

private theorem twice_range_of_three (a b c : ℝ) :
    2 * (max a (max b c) + max (-a) (max (-b) (-c))) =
      |a - b| + |b - c| + |c - a| := by
  grind [abs_eq_max_neg]

private theorem integral_precomp_neg (f : E → ℝ) (hf : AEStronglyMeasurable f (stdGaussian E)) :
    (∫ u, f (-u) ∂(stdGaussian E)) = ∫ u, f u ∂(stdGaussian E) := by
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have he := stdGaussian_map e
  calc
    _ = ∫ u, f u ∂((stdGaussian E).map e) :=
      (integral_map e.continuous.aemeasurable (by simpa only [he] using hf)).symm
    _ = _ := by rw [he]

/-- The Gaussian mean width of three vertices equals their half-perimeter, allowing
repeated or collinear vertices. -/
theorem meanWidth_triangle [DecidableEq E] (a b c : E) :
    meanWidth {a, b, c} (Finset.insert_nonempty _ _) =
      (dist a b + dist b c + dist c a) / 2 := by
  let f (u : E) := max ⟪u, a⟫ (max ⟪u, b⟫ ⟪u, c⟫)
  have hproj (v : E) : Integrable (fun u : E ↦ ⟪u, v⟫) (stdGaussian E) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const v
  have hf : Integrable f (stdGaussian E) := (hproj a).sup ((hproj b).sup (hproj c))
  have hf' : Integrable (fun u ↦ f (-u)) (stdGaussian E) := by
    simp only [f, inner_neg_left]
    exact (hproj a).neg.sup ((hproj b).neg.sup (hproj c).neg)
  have hwidth (u : E) :
      2 * (f u + f (-u)) = |⟪u, a - b⟫| + |⟪u, b - c⟫| + |⟪u, c - a⟫| := by
    simpa only [f, inner_neg_left, inner_sub_right] using
      twice_range_of_three ⟪u, a⟫ ⟪u, b⟫ ⟪u, c⟫
  have heq := congrArg (fun g : E → ℝ ↦ ∫ u, g u ∂(stdGaussian E)) (funext hwidth)
  rw [integral_const_mul, integral_add hf hf', integral_precomp_neg f hf.aestronglyMeasurable,
    integral_add ((hproj (a - b)).abs.fun_add (hproj (b - c)).abs) (hproj (c - a)).abs,
    integral_add (hproj (a - b)).abs (hproj (b - c)).abs] at heq
  have hs : support {a, b, c} (Finset.insert_nonempty _ _) = f := by
    funext u
    simp only [support, Finset.sup'_insert (Finset.insert_nonempty _ _),
      Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton, f]
  unfold meanWidth
  rw [hs]
  simp only [dist_eq_norm]
  linarith only [congrArg (Real.sqrt (2 * Real.pi) * ·) heq,
    normalized_integral_abs_inner (a - b), normalized_integral_abs_inner (b - c),
    normalized_integral_abs_inner (c - a)]

/-- A segment has normalized mean width equal to its length. -/
theorem meanWidth_pair [DecidableEq E] (a b : E) :
    meanWidth {a, b} (Finset.insert_nonempty _ _) = dist a b := by
  simpa [dist_comm b a] using meanWidth_triangle a b b

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.MinkowskiSupport
section
/-! # Support functions of Minkowski sums and continuity of Gaussian mean width -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Metric Filter
open scoped RealInnerProductSpace Pointwise Classical

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support functions add under Minkowski addition of finite configurations. -/
theorem support_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) (u : E) :
    support (S + T) (hS.add hT) u = support S hS u + support T hT u := by
  unfold support
  apply le_antisymm
  · apply Finset.sup'_le
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    rw [inner_add_right]
    exact add_le_add (S.le_sup' (fun v ↦ ⟪u, v⟫) hx) (T.le_sup' (fun v ↦ ⟪u, v⟫) hy)
  · obtain ⟨x, hx, ex⟩ := Finset.exists_mem_eq_sup' hS (fun v ↦ ⟪u, v⟫)
    obtain ⟨y, hy, ey⟩ := Finset.exists_mem_eq_sup' hT (fun v ↦ ⟪u, v⟫)
    rw [ex, ey, ← inner_add_right]
    exact (S + T).le_sup' (fun v ↦ ⟪u, v⟫) (Finset.add_mem_add hx hy)

/-- Support function restricted to the unit sphere, with its uniform topology. -/
def sphereSupport (S : Finset E) (hS : S.Nonempty) : C(sphere (0 : E) 1, ℝ) where
  toFun u := support S hS u
  continuous_toFun := Continuous.finset_sup'_apply hS (fun _ _ ↦
    continuous_subtype_val.inner continuous_const)

/-- The continuous functions generating the triangle approximation space. -/
def triangleSupports (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Set C(sphere (0 : E) 1, ℝ) :=
  {f | ∃ a b c : E, f = sphereSupport {a, b, c} (Finset.insert_nonempty _ _)}

theorem sphereSupport_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    sphereSupport (S + T) (hS.add hT) = sphereSupport S hS + sphereSupport T hT := by
  ext u
  exact support_add S T hS hT u

theorem sphereSupport_zero : sphereSupport ({0} : Finset E) (Finset.singleton_nonempty _) = 0 := by
  ext u
  simp [sphereSupport, support]

theorem support_smul_direction (S : Finset E) (hS : S.Nonempty) (u : E) {a : ℝ} (ha : 0 ≤ a) :
    support S hS (a • u) = a * support S hS u := by
  unfold support
  simpa only [real_inner_smul_left, Function.comp_def] using
    (Finset.apply_sup'_eq_sup'_comp hS (a * ·)
      (fun b c ↦ mul_max_of_nonneg b c ha) (f := fun x ↦ ⟪u, x⟫)).symm

/-- Adjoining sites in the convex hull preserves the support function. -/
theorem support_union_of_subset_convexHull {S T : Finset E} (hS : S.Nonempty)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) (u : E) :
    support (S ∪ T) (hS.mono Finset.subset_union_left) u = support S hS u := by
  have hc : Convex ℝ {v : E | ⟪u, v⟫ ≤ support S hS u} :=
    convex_halfSpace_le (innerSL ℝ u).toLinearMap.isLinear _
  have hbound : (S : Set E) ⊆ {v : E | ⟪u, v⟫ ≤ support S hS u} :=
    fun _ hx ↦ Finset.le_sup' (fun w : E ↦ ⟪u, w⟫) hx
  apply le_antisymm
  · apply Finset.sup'_le
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hbound h
    · exact convexHull_min hbound hc (hT h)
  · apply Finset.sup'_le
    intro x hx
    exact Finset.le_sup' _ (Finset.mem_union_left T hx)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- Adjoining finitely many points in the convex hull preserves mean width. -/
theorem meanWidth_union_of_subset_convexHull {S T : Finset E} (hS : S.Nonempty)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) :
    meanWidth (S ∪ T) (hS.mono Finset.subset_union_left) = meanWidth S hS := by
  simp only [meanWidth, funext (support_union_of_subset_convexHull hS hT)]

theorem meanWidth_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    meanWidth (S + T) (hS.add hT) = meanWidth S hS + meanWidth T hT := by
  simp only [meanWidth, support_add S T hS hT, integral_add (integrable_support S hS) (integrable_support T hT),
    mul_add]

/-- Uniform error on unit directions bounds the error in Gaussian mean width. -/
theorem abs_meanWidth_sub_le (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) {ε : ℝ}
    (hclose : ∀ u ∈ sphere (0 : E) 1, |support S hS u - support T hT u| ≤ ε) :
    |meanWidth S hS - meanWidth T hT| ≤
      (Real.sqrt (2 * Real.pi) * ∫ u : E, ‖u‖ ∂stdGaussian E) * ε := by
  have pointwise (u : E) : |support S hS u - support T hT u| ≤ ε * ‖u‖ := by
    by_cases hu : u = 0
    · simp [hu, support]
    let w := NormedSpace.normalize u
    have hw : w ∈ sphere (0 : E) 1 := by simp [w, NormedSpace.norm_normalize hu]
    have heq : ‖u‖ • w = u := NormedSpace.norm_smul_normalize u
    calc
      _ = ‖u‖ * |support S hS w - support T hT w| := by
        conv_lhs => rw [← heq]
        rw [support_smul_direction _ _ _ (norm_nonneg u), support_smul_direction _ _ _ (norm_nonneg u),
          ← mul_sub, abs_mul, abs_norm]
      _ ≤ ε * ‖u‖ := (mul_le_mul_of_nonneg_left (hclose w hw) (norm_nonneg u)).trans_eq (mul_comm _ _)
  have integralBound := norm_integral_le_of_norm_le
    (f := fun u ↦ support S hS u - support T hT u)
    ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).norm.const_mul ε)
    (Eventually.of_forall pointwise)
  simp only [Real.norm_eq_abs, integral_const_mul] at integralBound
  rw [meanWidth, meanWidth, ← mul_sub, ← integral_sub (integrable_support S hS) (integrable_support T hT),
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left integralBound (Real.sqrt_nonneg _)).trans_eq (by ring)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpineBall
section
/-!
# The Gaussian cost of adjoining tips to the spine ball

The proof of the Student bound conditions on an increasing resolution of the unit
ball in the spine. A tip of height `a` changes the support in the direction
`(g,z)` from `s(g)` to `max (s(g)) (a*z)`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

section Convergence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ι : Type*} [Fintype ι]

/-- Dominated convergence in the spine-ball inequality. The finite supports
are nonnegative since their sets contain the origin, and bounded by the
support of the whole ball. -/
theorem tendsto_spineConditioning_integral (s : ℕ → Ω → ℝ) (H : Ω → ℝ) (tip : ι → Ω → ℝ)
    (hs : ∀ n, AEStronglyMeasurable (s n) μ) (hH : Integrable H μ)
    (htip : ∀ i, Integrable (tip i) μ)
    (hs0 : ∀ n x, 0 ≤ s n x) (hsH : ∀ n x, s n x ≤ H x)
    (hlim : ∀ x, Tendsto (fun n ↦ s n x) atTop (𝓝 (H x))) :
    Tendsto (fun n ↦ (∫ x, s n x ∂μ) +
        ∑ i, ∫ x, max (tip i x - s n x) 0 ∂μ) atTop
      (𝓝 ((∫ x, H x ∂μ) + ∑ i, ∫ x, max (tip i x - H x) 0 ∂μ)) := by
  apply Tendsto.add
  · apply tendsto_integral_of_dominated_convergence H hs hH
    · exact fun n ↦ ae_of_all μ fun x ↦ by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hs0 n x)] using hsH n x
    · exact ae_of_all μ hlim
  · apply tendsto_finsetSum
    intro i _
    apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖tip i x‖)
    · exact fun n ↦ ((htip i).aestronglyMeasurable.sub (hs n)).sup aestronglyMeasurable_const
    · exact (htip i).norm
    · refine fun n ↦ ae_of_all μ fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
      exact max_le ((sub_le_self _ (hs0 n x)).trans (le_abs_self _)) (abs_nonneg _)
    · exact ae_of_all μ fun x ↦ (tendsto_const_nhds.sub (hlim x)).max tendsto_const_nhds

/-- Adjoining one point changes the integral of the support by the expected
positive part of the difference. -/
theorem integral_max_sub_integral {s b : Ω → ℝ} (hs : Integrable s μ) (hb : Integrable b μ) :
    (∫ x, max (s x) (b x) ∂μ) - (∫ x, s x ∂μ) = ∫ x, max (b x - s x) 0 ∂μ := by
  have hm : Integrable (fun x ↦ max (s x) (b x)) μ := hs.sup hb
  rw [← integral_sub hm hs]
  apply integral_congr_ae
  exact ae_of_all μ fun x ↦ by
    change max (s x) (b x) - s x = max (b x - s x) 0
    by_cases h : s x ≤ b x
    · rw [max_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    · rw [max_eq_left (le_of_not_ge h), sub_self, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]

end Convergence

section SpineBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {X ι : Type*} [DecidableEq X] [Fintype ι]

/-- The independent Gaussian spine and page-normal coordinates, respectively. -/
noncomputable abbrev spineGaussian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] :=
  (stdGaussian E).prod (gaussianReal 0 1)

/-- The expression in parentheses on the right side of equation `eq:spine-ball`. -/
noncomputable def spineBallExpectation (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (a : ι → ℝ) : ℝ :=
  (∫ w : E × ℝ, ‖w.1‖ ∂spineGaussian E) +
  ∑ i, ∫ w : E × ℝ, max (a i * w.2 - ‖w.1‖) 0 ∂spineGaussian E

/-- Equation `eq:spine-ball`, obtained from intersecting submodularity
and the two instances of the finite-set flat diagonal law on each page. -/
theorem diagonal_le_spineBall (δ : Finset X → ℝ) (hmono : Monotone δ)
    (hsub : IntersectingSubmodular δ) (spine : E → X) (tip : ι → X) (a : ι → ℝ)
    (hbase : ∀ B : Finset E, 0 ∈ B → (∀ x ∈ B, ‖x‖ ≤ 1) →
      δ (B.image spine) = Real.sqrt (2 * Real.pi) *
        ∫ w : E × ℝ, spineSupport B w.1 ∂spineGaussian E)
    (hpage : ∀ (i : ι) (B : Finset E), 0 ∈ B → (∀ x ∈ B, ‖x‖ ≤ 1) →
      δ (insert (tip i) (B.image spine)) = Real.sqrt (2 * Real.pi) *
        ∫ w : E × ℝ, max (spineSupport B w.1) (a i * w.2) ∂spineGaussian E) :
    δ (Finset.univ.image tip) ≤ Real.sqrt (2 * Real.pi) * spineBallExpectation E a := by
  obtain ⟨B, hzero, hball, hnet⟩ := exists_spineSupport_net E
  let s (n : ℕ) (w : E × ℝ) := spineSupport (B n) w.1
  have hs (n : ℕ) : AEStronglyMeasurable (s n) (spineGaussian E) :=
    ((continuous_spineSupport (B n)).comp continuous_fst).aestronglyMeasurable
  have hn : Integrable (fun w : E × ℝ ↦ ‖w.1‖) (spineGaussian E) :=
    (IsGaussian.integrable_id (μ := stdGaussian E)).norm.comp_fst _
  have hz (i : ι) : Integrable (fun w : E × ℝ ↦ a i * w.2) (spineGaussian E) :=
    ((IsGaussian.integrable_id (μ := gaussianReal 0 1)).comp_snd _).const_mul (a i)
  have hs0 n (w : E × ℝ) : 0 ≤ s n w := spineSupport_nonneg (B n) w.1
  have hsN n (w : E × ℝ) : s n w ≤ ‖w.1‖ := spineSupport_le_norm (hball n) w.1
  have hsi (n : ℕ) : Integrable (s n) (spineGaussian E) := by
    refine hn.mono' (hs n) (ae_of_all _ fun w ↦ ?_)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hs0 n w)] using hsN n w
  have hlim := tendsto_spineConditioning_integral s (fun w ↦ ‖w.1‖)
    (fun i w ↦ a i * w.2) hs hn hz hs0 hsN (fun w ↦ hnet w.1)
  unfold spineBallExpectation
  apply ge_of_tendsto' (tendsto_const_nhds.mul hlim)
  intro n
  calc
    δ (Finset.univ.image tip)
      ≤ δ ((B n).image spine) +
          ∑ i, (δ (insert (tip i) ((B n).image spine)) - δ ((B n).image spine)) :=
        conditioning_image_le hmono hsub (Finset.Nonempty.image ⟨0, hzero n⟩ _) Finset.univ tip
    _ = _ := by
      simp_rw [hpage _ _ (hzero n) (hball n), hbase _ (hzero n) (hball n), ← mul_sub]
      rw [mul_add, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      exact integral_max_sub_integral (hsi n) (hz i)

omit [BorelSpace E] in
/-- Price comparison for the book tips after substituting the spine-ball
estimate for the diagonal. The premise is the normalized spectral price
bound, multiplied through by the diagonal price. -/
theorem tipPrice_le_spineBall {m a : ι → ℝ} {L D : ℝ} (hL : 0 ≤ L)
    (hprice : ∑ i, a i * m i ≤ L * D)
    (hball : D ≤ Real.sqrt (2 * Real.pi) * spineBallExpectation E a) :
    ∑ i, a i * m i ≤ L * Real.sqrt (2 * Real.pi) * spineBallExpectation E a := by
  simpa only [mul_assoc] using hprice.trans (mul_le_mul_of_nonneg_left hball hL)

end SpineBall

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpinePageWidth
section
/-!
# Finite spine and page widths

The restriction of a Gaussian direction to the spine is its first coordinate.
A tip at height `a` contributes `a * z` to the maximum defining the support,
where `z` is the independent normal coordinate.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory
open scoped Classical RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The support of points embedded horizontally in the Euclidean page. -/
theorem support_spine_base {B : Finset E} (h0 : 0 ∈ B) (u : Book.Lift E) :
    support (B.image Book.horizontal) (Finset.Nonempty.image ⟨0, h0⟩ _) u =
      spineSupport B u.ofLp.1 := by
  simp only [support, Finset.sup'_image, spineSupport, Finset.insert_eq_of_mem h0,
    Function.comp_apply, Book.horizontal, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
    inner_zero_right, add_zero]
  congr 1
  funext x
  simp [Book.horizontal]

/-- The support after adjoining a page-normal tip to the finite spine. -/
theorem support_spine_tip {B : Finset E} (h0 : 0 ∈ B) (a : ℝ) (u : Book.Lift E) :
    support (insert (WithLp.toLp 2 (0, a)) (B.image Book.horizontal)) (Finset.insert_nonempty _ _) u =
      max (spineSupport B u.ofLp.1) (a * u.ofLp.2) := by
  calc
    _ = max ⟪u, WithLp.toLp 2 (0, a)⟫
        (support (B.image Book.horizontal) (Finset.Nonempty.image ⟨0, h0⟩ _) u) :=
      Finset.sup'_insert (Finset.Nonempty.image ⟨0, h0⟩ Book.horizontal) _
    _ = _ := by rw [support_spine_base h0, max_comm]; simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem meanWidth_page_integral
    (S : Finset (Book.Lift E)) (hS : S.Nonempty) :
    meanWidth S hS = Real.sqrt (2 * Real.pi) *
      ∫ w : E × ℝ, support S hS (WithLp.toLp 2 w) ∂spineGaussian E := by
  unfold meanWidth
  rw [← stdGaussian_prod_gaussianReal_map E]
  exact congrArg _ (integral_map_equiv (MeasurableEquiv.toLp 2 (E × ℝ)) (support S hS))


/-- Gaussian mean width of the finite spine alone, in the page coordinates. -/
theorem meanWidth_spine_base {B : Finset E} (h0 : 0 ∈ B) :
    meanWidth (B.image Book.horizontal) (Finset.Nonempty.image ⟨0, h0⟩ _) =
      Real.sqrt (2 * Real.pi) * ∫ w : E × ℝ, spineSupport B w.1 ∂spineGaussian E := by
  rw [meanWidth_page_integral]
  simp only [support_spine_base h0]

/-- Gaussian mean width of the finite spine together with the tip of height `a`. -/
theorem meanWidth_spine_tip {B : Finset E} (h0 : 0 ∈ B) (a : ℝ) :
    meanWidth (insert (WithLp.toLp 2 (0, a)) (B.image Book.horizontal)) (Finset.insert_nonempty _ _) =
      Real.sqrt (2 * Real.pi) * ∫ w : E × ℝ, max (spineSupport B w.1) (a * w.2)
        ∂spineGaussian E := by
  rw [meanWidth_page_integral]
  simp only [support_spine_tip h0]

/-- The spine-ball bound assuming the finite diagonal law on each of the individual pages. -/
theorem diagonal_le_spineBall_of_meanWidth {X ι : Type*} [DecidableEq X] [Fintype ι]
    (δ : Finset X → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    (spine : E → X) (tip : ι → X) (a : ι → ℝ)
    (hbase : ∀ (B : Finset E) (h0 : 0 ∈ B), (∀ x ∈ B, ‖x‖ ≤ 1) →
      δ (B.image spine) = meanWidth (B.image Book.horizontal) (Finset.Nonempty.image ⟨0, h0⟩ _))
    (hpage : ∀ (i : ι) (B : Finset E), 0 ∈ B → (∀ x ∈ B, ‖x‖ ≤ 1) →
      δ (insert (tip i) (B.image spine)) =
        meanWidth (insert (WithLp.toLp 2 (0, a i)) (B.image Book.horizontal))
          (Finset.insert_nonempty _ _)) :
    δ (Finset.univ.image tip) ≤ Real.sqrt (2 * Real.pi) * spineBallExpectation E a :=
  diagonal_le_spineBall δ hmono hsub spine tip a
    (fun B h0 hB => (hbase B h0 hB).trans (meanWidth_spine_base h0))
    (fun i B h0 hB => (hpage i B h0 hB).trans (meanWidth_spine_tip h0 (a i)))

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookSpineBall
section
/-!
# The spine-ball inequality for the three-page book

The union of a page and a second page is a full Euclidean flat. Applying
the finite flat diagonal law on each such flat supplies the two support
integrals used in the bound for the tips.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open scoped Classical NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Equation `eq:spine-ball` for actual book points, under the flat
diagonal law and the monotone, intersecting-submodular diagonal price. -/
theorem book_tips_le_spineBall (δ : Finset (Book E) → ℝ) (hmono : Monotone δ)
    (hsub : IntersectingSubmodular δ)
    (hflat : ∀ (e : Book.Lift E → Book E), Isometry e →
      ∀ (S : Finset (Book.Lift E)) (hS : S.Nonempty), δ (S.image e) = meanWidth S hS)
    (a : Fin 3 → ℝ≥0) :
    δ (Finset.univ.image (fun i ↦ bookPoint i (a i) (0 : E))) ≤
      Real.sqrt (2 * Real.pi) * spineBallExpectation E (fun i ↦ (a i : ℝ)) := by
  let spine (x : E) := bookPoint 0 0 x
  have hbaseImage (i j : Fin 3) (B : Finset E) :
      (B.image Book.horizontal).image (bookPlane i j) = B.image spine := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro p _
    exact (bookPlane_nonneg i j p 0).trans (bookPoint_zero i 0 p)
  apply diagonal_le_spineBall_of_meanWidth δ hmono hsub spine
  · intro B h0 _
    rw [← hbaseImage 0 1]
    exact hflat _ (bookPlane_isometry (by decide : (0 : Fin 3) ≠ 1)) _ _
  · intro i B h0 _
    obtain ⟨j, hji⟩ := exists_ne i
    have hp := hflat _ (bookPlane_isometry hji.symm)
      (insert (WithLp.toLp 2 (0, (a i : ℝ))) (B.image Book.horizontal)) (Finset.insert_nonempty _ _)
    simpa only [Finset.image_insert, bookPlane_nonneg, hbaseImage] using hp

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0058x0
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.TriangleMeasure
section
/-! # Hemisphere projections determined by triangle supports -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "Sph" => Metric.sphere (0 : E) 1

private theorem integrable_sphere {ρ : Measure Sph} [IsFiniteMeasure ρ]
    {f : Sph → ℝ} (hf : Continuous f) : Integrable f ρ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem hemisphere_hinge_limit (ρ : Measure Sph) [IsFiniteMeasure ρ] (v w : E) :
    Tendsto (fun a : ℝ => ∫ x : Sph, max (max 0 (a * ⟪(x:E), v⟫)) ⟪(x:E), w⟫ -
      max 0 (a * ⟪(x:E), v⟫) ∂ρ) atTop
      (𝓝 (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂ρ)) := by
  let H := {x : Sph | ⟪(x:E), v⟫ ≤ 0}
  have hH : MeasurableSet H := measurableSet_le (by fun_prop) measurable_const
  rw [← integral_indicator hH]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : Sph => |⟪(x:E), w⟫|)
  · exact .of_forall fun a => by fun_prop
  · refine .of_forall fun a => ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
    calc
      _ ≤ max 0 ⟪(x:E), w⟫ := by grind
      _ ≤ _ := max_le (abs_nonneg _) (le_abs_self _)
  · exact integrable_sphere (by fun_prop)
  · refine ae_of_all _ fun x => ?_
    by_cases hx : ⟪(x:E), v⟫ ≤ 0
    · rw [indicator_of_mem (show x ∈ H from hx)]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
      simp [max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha hx)]
    · rw [indicator_of_notMem (show x ∉ H from hx)]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (⟪(x:E), w⟫ / ⟪(x:E), v⟫)] with a ha
      have hle := (div_le_iff₀ (lt_of_not_ge hx)).mp ha
      simp [max_eq_left (hle.trans (le_max_right 0 _))]

private theorem abs_projection_hemisphere_eq {μ ν : Measure Sph}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν)
    (v w : E) : (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, |⟪(x:E), w⟫| ∂μ) =
      ∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, |⟪(x:E), w⟫| ∂ν := by
  have hinge (b : E) : (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), b⟫ ∂μ) =
      ∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), b⟫ ∂ν := by
    refine tendsto_nhds_unique (hemisphere_hinge_limit μ v b)
      ((hemisphere_hinge_limit ν v b).congr fun a => ?_)
    rw [integral_sub (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)),
      integral_sub (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop))]
    have h0 := h (a • v) 0
    simp only [inner_zero_right, max_eq_left (le_max_left _ _), real_inner_smul_right] at h0
    simpa only [real_inner_smul_right, h0] using congrArg
      (· - ∫ x : Sph, max 0 (a * ⟪(x:E), v⟫) ∂ν) (h (a • v) b).symm
  have ha (x : Sph) : |⟪(x:E), w⟫| = max 0 ⟪(x:E), w⟫ + max 0 ⟪(x:E), -w⟫ := by
    rw [inner_neg_right]
    rcases le_total 0 ⟪(x:E), w⟫ with h | h <;> simp [h, neg_nonpos.mpr, neg_nonneg.mpr, abs_of_nonpos, abs_of_nonneg]
  simp_rw [ha]
  rw [integral_add (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)),
      integral_add (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)), hinge, hinge]

/-- Finite triangle integrals determine every even moment of the projections of
each closed hemisphere restriction. -/
theorem hemisphere_moments_eq_of_triangle_integrals {μ ν : Measure Sph}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν)
    (z v : E) (j : ℕ) :
    (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, ⟪(x:E), z⟫ ^ (2*j) ∂μ) =
    ∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, ⟪(x:E), z⟫ ^ (2*j) ∂ν := by
  let H := {x : Sph | ⟪(x:E), v⟫ ≤ 0}
  let α := μ.restrict H
  let β := ν.restrict H
  let ρ := α + β
  let : IsFiniteMeasure α := inferInstanceAs (IsFiniteMeasure (μ.restrict H))
  let : IsFiniteMeasure β := inferInstanceAs (IsFiniteMeasure (ν.restrict H))
  let : IsFiniteMeasure ρ := inferInstanceAs (IsFiniteMeasure (α + β))
  let : α.HaveLebesgueDecomposition ρ := Measure.haveLebesgueDecomposition_of_sigmaFinite α ρ
  let : β.HaveLebesgueDecomposition ρ := Measure.haveLebesgueDecomposition_of_sigmaFinite β ρ
  let w (x : Sph) := (α.rnDeriv ρ x).toReal - (β.rnDeriv ρ x).toReal
  have hα : α ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hβ : β ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hw : Integrable w ρ := by
    have ha := (integrable_toReal_rnDeriv_mul_iff hα).mpr (integrable_const (1:ℝ))
    have hb := (integrable_toReal_rnDeriv_mul_iff hβ).mpr (integrable_const (1:ℝ))
    simpa [w, Pi.sub_def] using ha.sub hb
  have hd {f : Sph → ℝ} (hf : Continuous f) :
      (∫ x, w x * f x ∂ρ) = (∫ x, f x ∂α) - ∫ x, f x ∂β := by
    simp only [w, sub_mul]
    rw [integral_sub ((integrable_toReal_rnDeriv_mul_iff hα).mpr (integrable_sphere hf))
      ((integrable_toReal_rnDeriv_mul_iff hβ).mpr (integrable_sphere hf)),
      integral_toReal_rnDeriv_mul hα, integral_toReal_rnDeriv_mul hβ]
  have he := even_moments_zero_of_abs_projections (u := fun x : Sph => (x:E)) hw
    continuous_subtype_val (fun x => by simp) (fun g => ?_) z j
  · rw [hd (by fun_prop)] at he
    exact sub_eq_zero.mp he
  · rw [hd (by fun_prop)]
    exact sub_eq_zero.mpr (abs_projection_hemisphere_eq h v g)

theorem eq_of_triangle_integrals (μ ν : Measure Sph)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν) : μ = ν :=
  sphereMeasure_eq_of_hemisphere_even_moments μ ν (hemisphere_moments_eq_of_triangle_integrals h)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Facet
section
/-! # The limiting gradient on the common facet

At a point in the relative interior of the common facet, the distance function
restricts to the Euclidean distance from a point at positive normal height.
This identifies each unit outward-facing limiting subgradient with the normal.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {C : Set E} {f : E → ℝ} {p e g : E} {r : ℝ}

/-- A subgradient of the distance function at a relative interior point of the
facet annihilates each tangent direction. The neighborhood hypothesis says that
the two charts agree on the facet and that the indicated line stays in it locally. -/
theorem facet_tangential_inner_eq_zero (hr : 0 < r) (he : ‖e‖ = 1)
    (hsupp : ∀ z ∈ C, r + ⟪g, z - p⟫_ℝ ≤ f z)
    {v : E} (hv : ⟪v, e⟫_ℝ = 0)
    (hfacet : ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ C ∧
      f (p + t • v) = ‖(p + t • v) - (p + r • e)‖) :
    ⟪g, v⟫_ℝ = 0 := by
  let c := ⟪g, v⟫_ℝ
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < r + t * c :=
    (isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))).mem_nhds
      (by simpa using hr)
  let Q := fun t : ℝ ↦ t ^ 2 * (‖v‖ ^ 2 - c ^ 2) - t * (2 * r * c)
  have hmin : IsLocalMin Q 0 := by
    filter_upwards [hfacet, hpos] with t ht hrt
    have h := hsupp _ ht.1
    rw [ht.2, add_sub_cancel_left, add_sub_add_left_eq_sub, real_inner_smul_right] at h
    have hsq := pow_le_pow_left₀ hrt.le h 2
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, hv,
      norm_smul, norm_smul, he] at hsq
    simp only [Real.norm_eq_abs, mul_one, mul_zero, sub_zero, mul_pow, sq_abs] at hsq
    change Q 0 ≤ Q t
    dsimp [Q]
    dsimp [c] at *
    nlinarith
  have hQ : HasDerivAt Q (-(2 * r * c)) 0 := by
    dsimp [Q]
    convert! ((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖v‖ ^ 2 - c ^ 2)).sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (2 * r * c))) using 1
    simp
  have h := hmin.hasDerivAt_eq_zero hQ
  change c = 0
  rcases mul_eq_zero.mp (by linarith : 2 * r * c = 0) with hzero | hzero
  · nlinarith
  · exact hzero

/-- A unit vector orthogonal to all tangent directions and pointing outwards
is the outward unit normal. -/
theorem eq_normal_of_unit_tangential_zero (hg : ‖g‖ = 1) (he : ‖e‖ = 1)
    (hge : 0 ≤ ⟪g, e⟫_ℝ) (htan : ∀ v : E, ⟪v, e⟫_ℝ = 0 → ⟪g, v⟫_ℝ = 0) :
    g = e := by
  have hproj : ⟪g - ⟪g, e⟫_ℝ • e, e⟫_ℝ = 0 := by
    simp [inner_sub_left, real_inner_smul_left, he]
  have ht := htan _ hproj
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hg] at ht
  have hone : ⟪g, e⟫_ℝ = 1 := by nlinarith
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have h := norm_sub_sq_real g e
  rw [hg, he, hone] at h
  nlinarith [norm_nonneg (g - e)]

/-- If all gradients along a sequence approaching the relative interior of
the facet are unit and have nonnegative normal component, they converge to the
outward unit normal. -/
theorem facet_gradient_tendsto_normal [FiniteDimensional ℝ E] {y G : ℕ → E}
    (hr : 0 < r) (he : ‖e‖ = 1)
    (hy : Tendsto y atTop (𝓝 p)) (hf : Tendsto (fun j ↦ f (y j)) atTop (𝓝 r))
    (hunit : ∀ j, ‖G j‖ = 1) (hout : ∀ j, 0 ≤ ⟪G j, e⟫_ℝ)
    (hsupp : ∀ j z, z ∈ C → f (y j) + ⟪G j, z - y j⟫_ℝ ≤ f z)
    (hfacet : ∀ v : E, ⟪v, e⟫_ℝ = 0 → ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ C ∧
      f (p + t • v) = ‖(p + t • v) - (p + r • e)‖) :
    Tendsto G atTop (𝓝 e) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨g, hg, ms, hms, hlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq
    (x := fun k ↦ G (ns k)) (fun k ↦ by simpa [Metric.mem_sphere] using hunit (ns k))
  have hge : 0 ≤ ⟪g, e⟫_ℝ := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (hlim.inner tendsto_const_nhds) (fun k ↦ hout (ns (ms k)))
  have hs : ∀ z ∈ C, r + ⟪g, z - p⟫_ℝ ≤ f z := by
    intro z hz
    have hsub := hns.comp hms.tendsto_atTop
    exact le_of_tendsto_of_tendsto' ((hf.comp hsub).add
      (hlim.inner (tendsto_const_nhds.sub (hy.comp hsub)))) tendsto_const_nhds
      (fun k ↦ hsupp (ns (ms k)) z hz)
  have heq := eq_normal_of_unit_tangential_zero (by simpa [Metric.mem_sphere] using hg)
    he hge (fun v hv ↦ facet_tangential_inner_eq_zero hr he hs hv (hfacet v hv))
  exact ⟨ms, heq ▸ hlim⟩

/-- Equation (book-cross-distance), using the gradient information at the
outward differentiability points. Rademacher's theorem supplies the sequence,
and the strong convexity inequality is the CAT(0) squared-distance bound in
the Euclidean chart. -/
theorem facet_sq_distance_lower_bound [FiniteDimensional ℝ E]
    (hlip : LipschitzOnWith 1 f C) (hc : ConvexOn ℝ C f)
    (hcat : StrongConvexOn C 2 (fun z ↦ f z ^ 2))
    (hp : p ∈ interior C) (hr : 0 < r) (hfp : f p = r) (he : ‖e‖ = 1)
    (hout : ∀ y ∈ interior C, 0 < ⟪y - p, e⟫_ℝ → 0 < f y →
      DifferentiableAt ℝ f y → ‖gradient f y‖ = 1 ∧ 0 ≤ ⟪e, gradient f y⟫_ℝ)
    (hfacet : ∀ v : E, ⟪v, e⟫_ℝ = 0 → ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ C ∧
      f (p + t • v) = ‖(p + t • v) - (p + r • e)‖)
    {z : E} (hz : z ∈ C) :
    r ^ 2 + 2 * r * ⟪e, z - p⟫_ℝ + ‖z - p‖ ^ 2 ≤ f z ^ 2 := by
  obtain ⟨y, hy, hyj⟩ := exists_differentiable_seq_above_facet hlip hp (hfp ▸ hr) he
  have hym j := interior_subset (hyj j).1
  have hd j := (hyj j).2.2.2.hasGradientAt
  have hf : Tendsto (fun j ↦ f (y j)) atTop (𝓝 r) := by
    rw [← hfp]
    exact (hlip.continuousOn _ (interior_subset hp)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hy, Eventually.of_forall hym⟩)
  have hgrad j := hout _ (hyj j).1 (hyj j).2.1 (hyj j).2.2.1 (hyj j).2.2.2
  apply sq_distance_support_of_tendsto_gradient hcat hym hd hy hf _ hz
  exact facet_gradient_tendsto_normal hr he hy hf (fun j ↦ (hgrad j).1)
    (fun j ↦ by simpa only [real_inner_comm (gradient f (y j)) e] using (hgrad j).2)
    (fun j _ h ↦ convex_support_of_hasGradientAt hc (hym j) (hd j) h) hfacet

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FacetIntegral
section
/-! # The cross-distance lower bound from the outward width increment

The limiting-gradient argument uses the normal-cone integral comparison
in the tangent model at the exterior differentiability points of the page.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Book MeasureTheory Filter Set
open scoped InnerProductSpace Topology

/-- The normal-cone comparison in the book theorem implies the squared lower
bound on the distance to a point of normal height `r` on the other page. -/
theorem facet_sq_distance_of_outward_integral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace (LiftSphere E)] [BorelSpace (LiftSphere E)]
    (σ : Measure (LiftSphere E)) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    {C K : Set E} {f : E → ℝ} {p e : E} {r : ℝ}
    (hlip : LipschitzOnWith 1 f C) (hc : ConvexOn ℝ C f)
    (hcat : StrongConvexOn C 2 (fun z ↦ f z ^ 2))
    (hp : p ∈ interior C) (hr : 0 < r) (hfp : f p = r) (he : ‖e‖ = 1)
    (hK : IsCompact K) (hbelow : ∀ z ∈ K, ⟪e, z - p⟫_ℝ ≤ 0)
    (hcmp : ∀ y ∈ interior C, 0 < ⟪y - p, e⟫_ℝ → 0 < f y → DifferentiableAt ℝ f y →
      ∫ n in normalCone K y, outwardWeight e n ∂σ ≤
      ∫ n in normalCone K y ∩ {n | ⟪(n : Lift E), liftedDirection (gradient f y) (f y)⟫_ℝ ≤ 0},
        outwardWeight e n ∂σ)
    (hfacet : ∀ v : E, ⟪v, e⟫_ℝ = 0 → ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ C ∧
      f (p + t • v) = ‖(p + t • v) - (p + r • e)‖)
    {z : E} (hz : z ∈ C) :
    r ^ 2 + 2 * r * ⟪e, z - p⟫_ℝ + ‖z - p‖ ^ 2 ≤ f z ^ 2 := by
  apply facet_sq_distance_lower_bound hlip hc hcat hp hr hfp he _ hfacet hz
  intro y hy hout hpos hd
  have hg : ‖gradient f y‖ ≤ 1 := by
    simpa [gradient] using norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hy) hlip
  refine unit_gradient_of_outward_integral σ hK he hpos hg (fun w hw ↦ ?_)
    (hcmp y hy hout hpos hd)
  rw [real_inner_comm e (y - p), inner_sub_right] at hout
  have h := hbelow w hw
  rw [inner_sub_right] at h ⊢
  linarith

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0062x4
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.CrossingShortening
section
/-!
# A fixed-format shortening from strict spectral comparison

The terminals and pair costs here are concrete. The only spectral inputs to the
final theorem are the price gap and its implication, by strict spectral comparison,
for restrictions of tensor powers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace Crossing

noncomputable section

/-- The center's coordinate is trivial; each signed endpoint carries a bit string. -/
def AxisLeg {D : ℕ} (m : ℕ) : AxisSite D → Type
  | none => Unit
  | some _ => BitString m

/-- `C_{D,m}` as a tensor with a separate coordinate at every site. -/
def crossingTensor (F : Type*) [CommSemiring F] (D m : ℕ)
    (x : ∀ i : AxisSite D, AxisLeg m i) : F :=
  crossingEntry F (x none) (fun i => x (some (i, false))) (fun i => x (some (i, true)))

/-- A wire on the given pair. Its order only names its two ends. -/
def axisWire {D : ℕ} (e : AxisPair D) (width : ℕ) : Wire (AxisSite D) :=
  ⟨e.val.out.1, e.val.out.2, endpoints_ne e, width⟩

/-- The fixed-format hypothesis of the shortening criterion, witnessed by networks all
of whose wires join marked positions. Arbitrary local tables are allowed. -/
def ShortenedCrossing (F : Type*) [CommSemiring F] (D m : ℕ) : Prop :=
  ∃ (A : ℕ) (budget : ℝ) (count : Fin A → ℕ)
      (wires : (a : Fin A) → Fin (count a) → Wire (AxisSite D))
      (T : (a : Fin A) → LocalTables (B := AxisLeg m) (wires a) F),
    0 < A ∧
    (∀ x, crossingTensor F D m x = ∑ a, network (wires a) (T a) x) ∧
    (∀ a, ∑ t, wireCost (fun p q => dist (axisPoint p) (axisPoint q)) (wires a t) ≤ budget) ∧
    budget + 2 * D * Real.logb 2 A < 2 * D * m

/-- A strict spectral comparison giving the stated repeated restrictions supplies
a concrete shortening, after paying for selection among all powers of the wires. -/
theorem exists_shortenedCrossing {F X : Type*} [CommSemiring F] [TopologicalSpace X]
    [CompactSpace X] {D : ℕ} (hD : 2 ≤ D)
    (price : AxisPair D → X → ℝ) (crossing : X → ℝ)
    (hprice : ∀ e, Continuous (price e)) (hcrossing : Continuous crossing)
    (hnonneg : ∀ e x, 0 ≤ price e x)
    (hstrict : ∀ x, ∃ e, crossing x < (2 * D / axisLength e) * price e x)
    (comparison : ∀ (m : ℕ), 0 < m → ∀ b : AxisPair D → ℕ, (∀ e, 0 < b e) →
      (∀ x, ∃ e, (m : ℝ) * crossing x < b e * price e x) →
      ∃ K : ℕ, 0 < K ∧ ∀ j : ℕ, 0 < j → RestrictsWirePower (crossingTensor F D (m * j))
        (fun e => axisWire e (b e)) K j) :
    ∃ n : ℕ, 0 < n ∧ ShortenedCrossing F D n := by
  classical
  let i : Fin D := ⟨0, by omega⟩
  have : Nonempty (AxisPair D) := ⟨⟨Sym2.mk none (some (i, true)), by simp⟩⟩
  obtain ⟨m, hm, b, hb, hcover, hbudget⟩ := exists_shorter_wire_products (by omega : 0 < D)
    axisLength axisLength_pos price crossing hprice hcrossing hnonneg hstrict
  obtain ⟨K, hK, hres⟩ := comparison m hm b hb hcover
  obtain ⟨j, hj, v, hcost, hsave⟩ := hbudget K hK
  let wire e := axisWire e (b e)
  obtain ⟨T, hT⟩ := restriction_copiesOfWirePower wire (crossingTensor F D (m * j)) (hres j hj)
  let W := Fin K × (Fin j → AxisPair D)
  let ord := Fintype.equivFin W
  refine ⟨m * j, Nat.mul_pos hm hj, Fintype.card W, v, fun _ => j,
    fun a => wire ∘ (ord.symm a).2, fun a => T (ord.symm a).1 (ord.symm a).2, ?_, ?_, ?_, ?_⟩
  · have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    exact Fintype.card_pos
  · intro x
    rw [hT, ← Fintype.sum_prod_type']
    exact (ord.symm.sum_comp _).symm
  · exact fun a => hcost (ord.symm a).2
  · simpa [W, mul_assoc] using hsave

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ProfileAmplification
section
/-!
# Amplifying a fixed-format sum of crossing networks

Expanding a tensor power assigns one network to each word of summand indices. Concatenating
the wires of that word and multiplying its local tables realizes its summand. A common block
of copies amortizes the cost of rounding selector tags to an integral bit width.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Crossing

open scoped BigOperators Classical

noncomputable section

/-- An exact sum of networks with a common bound on their individual costs. -/
structure CrossingNetworkSum (F : Type*) [CommSemiring F] (D m A : ℕ) (budget : ℝ) where
  count : Fin A → ℕ
  wires : (a : Fin A) → Fin (count a) → Wire (AxisSite D)
  tables : (a : Fin A) → LocalTables (B := AxisLeg m) (wires a) F
  realizes : ∀ x, crossingTensor F D m x = ∑ a, network (wires a) (tables a) x
  cost_le : ∀ a, ∑ i, wireCost (fun p q => dist (axisPoint p) (axisPoint q)) (wires a i) ≤ budget

variable {F : Type*} [CommSemiring F] {A D m : ℕ} {budget : ℝ}

def axisLegBlock {t : ℕ} (i : AxisSite D) (x : AxisLeg (m * t) i) (r : Fin t) :
    AxisLeg m i := match i with
  | none => ()
  | some _ => fun s => x (finProdFinEquiv (s, r))

theorem crossingTensor_blocks (t : ℕ) (x : ∀ i : AxisSite D, AxisLeg (m * t) i) :
    crossingTensor F D (m * t) x =
      ∏ r : Fin t, crossingTensor F D m (fun i => axisLegBlock i (x i) r) := by
  exact crossingEntry_tensorPower F () (fun i => x (some (i, false))) (fun i => x (some (i, true)))

/-- A tensor power of an exact sum has one network for every word of summands. Its wires
are the concatenation of the chosen networks' wires and their costs add. -/
def CrossingNetworkSum.amplify (S : CrossingNetworkSum F D m A budget) (t : ℕ) :
    CrossingNetworkSum F D (t * m) (A ^ t) (t * budget) := by
  rw [Nat.mul_comm t m]
  let ord : (Fin t → Fin A) ≃ Fin (A ^ t) := Fintype.equivFinOfCardEq (by simp)
  let block := @axisLegBlock D m t
  have hprod (w : Fin t → Fin A) := exists_parallelNetwork
    (fun r => S.count (w r)) (fun r => S.wires (w r)) (fun r => S.tables (w r)) block
  choose c W T hentry hcost using hprod
  refine ⟨c ∘ ord.symm, W ∘' ord.symm, T ∘' ord.symm, ?_, ?_⟩
  · intro x
    rw [crossingTensor_blocks]
    simp_rw [S.realizes, Fintype.prod_sum]
    calc
      _ = ∑ w : Fin t → Fin A, network (W w) (T w) x :=
        Finset.sum_congr rfl fun w _ => (hentry w x).symm
      _ = _ := (ord.symm.sum_comp _).symm
  · intro a
    change ∑ i, wireCost _ (W (ord.symm a) i) ≤ _
    rw [hcost]
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ)
      (fun r _ => S.cost_le (ord.symm a r))

/-- Blocking a shortened crossing gives fixed binary tags and a positive relative saving,
including their broadcast from the origin to all endpoints. -/
theorem ShortenedCrossing.exists_profile_block (hs : ShortenedCrossing F D m) (hD : 0 < D)
    (hm : 0 < m) : ∃ (M A b : ℕ) (budget ν : ℝ),
      0 < M ∧ 0 < A ∧ 0 < ν ∧ ν < 1 ∧ budget + 2 * D * b ≤ (1 - ν) * 2 * D * M ∧
      Nonempty (Fin A ↪ (Fin b → Bool)) ∧ Nonempty (CrossingNetworkSum F D M A budget) := by
  obtain ⟨A, w, c, W, T, hA, hentry, hcost, hshort⟩ := hs
  let S : CrossingNetworkSum F D m A w := ⟨c, W, T, hentry, hcost⟩
  obtain ⟨t, b, ν, ht, hb, hν, hν', hbudget⟩ := exists_profile_selector_block hA hD hm hshort
  exact ⟨t * m, A ^ t, b, t * w, ν, Nat.mul_pos ht hm, pow_pos hA t, hν, hν', hbudget,
    ⟨profileSelectorTag hb⟩, ⟨S.amplify t⟩⟩

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0079x1
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarTreeNames
section
/-! # Canonical rooted tree certificates for planar port graphs

This is the distance-and-naming step of the proof of the map-labels lemma.
The distance tests force the graph distance. The least port leading closer
to the root determines one parent edge, even in the presence of parallel edges.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V E : Type*}

/-- A zero test, a unit difference bound on edges, and descent at every nonroot. -/
structure DistanceChecks (G : SimpleGraph V) (r : V) (d : V → ℕ) : Prop where
  zero : ∀ v, d v = 0 ↔ v = r
  step : ∀ ⦃v w⦄, G.Adj v w → d v ≤ d w + 1
  descend : ∀ v, v ≠ r → ∃ w, G.Adj v w ∧ d w < d v

/-- True graph distances satisfy all three local tests on a connected graph. -/
theorem distanceChecks_dist {G : SimpleGraph V} (hG : G.Connected) (r : V) :
    DistanceChecks G r (fun v => G.dist v r) := by
  refine ⟨fun v => hG.dist_eq_zero_iff, ?_, ?_⟩
  · intro v w hvw
    simpa only [SimpleGraph.dist_eq_one_iff_adj.mpr hvw, add_comm] using
      hG.dist_triangle (u := v) (v := w) (w := r)
  · intro v hne
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v r
    cases p with
    | nil => exact False.elim (hne rfl)
    | cons e p =>
      exact ⟨_, e, (G.dist_le p).trans_lt (by simp [← hp])⟩

/-- Local descent provides a path to the root, and successive edge bounds
bound the recorded distance by the length of every such path. -/
theorem DistanceChecks.eq_dist {G : SimpleGraph V} {r : V} {d : V → ℕ} (h : DistanceChecks G r d) :
    d = fun v => G.dist v r := by
  have path_le {v w : V} (p : G.Walk v w) : d v ≤ p.length + d w := by
    induction p with
    | nil => simp
    | cons e p ih =>
      have := h.step e
      simp only [SimpleGraph.Walk.length_cons]
      omega
  have descend (v : V) : ∃ p : G.Walk v r, p.length ≤ d v := by
    induction v using (measure d).wf.induction with
    | h v ih =>
      by_cases he : v = r
      · subst v; exact ⟨.nil, Nat.zero_le _⟩
      obtain ⟨w, e, hw⟩ := h.descend v he
      obtain ⟨p, hp⟩ := ih _ hw
      exact ⟨p.cons e, by simpa only [SimpleGraph.Walk.length_cons] using (by omega : p.length + 1 ≤ d v)⟩
  funext v
  obtain ⟨p,hp⟩ := descend v
  obtain ⟨q,hq⟩ := p.reachable.exists_walk_length_eq_dist
  exact le_antisymm (by simpa [hq, (h.zero r).mpr rfl] using path_le q) ((G.dist_le p).trans hp)

/-- The far endpoint of a port's oriented wire. -/
def otherEnd (G : PortGraph V E) {v : V} (p : G.Port v) : V := G.vertex p.1.1 (!p.1.2)

private theorem exists_port_of_adj (G : PortGraph V E) {v w : V}
    (h : (underlying G.tail G.head).Adj v w) : ∃ p : G.Port v, otherEnd G p = w := by
  obtain ⟨_, e, ⟨ht, hh⟩ | ⟨hh, ht⟩⟩ := h
  · exact ⟨⟨(e, false), ht⟩, hh⟩
  · exact ⟨⟨(e, true), ht⟩, hh⟩

/-- The selected parent port leads closer and has the least local number among
all ports doing so. -/
def IsParentPort (G : PortGraph V E) (portNum : (v : V) → G.Port v → ℕ) (d : V → ℕ)
    (v : V) (p : G.Port v) : Prop :=
  d (otherEnd G p) < d v ∧ ∀ q : G.Port v, d (otherEnd G q) < d v → portNum v p ≤ portNum v q

theorem existsUnique_parentPort (G : PortGraph V E) (portNum : (v : V) → G.Port v → ℕ)
    (hinj : ∀ v, Function.Injective (portNum v)) {r : V} {d : V → ℕ}
    (hd : DistanceChecks (underlying G.tail G.head) r d) (v : V) (hne : v ≠ r) :
    ∃! p, IsParentPort G portNum d v p := by
  classical
  obtain ⟨w, h, hw⟩ := hd.descend v hne
  obtain ⟨p, hp⟩ := exists_port_of_adj G h
  let desc := fun (n : ℕ) => ∃ q : G.Port v, portNum v q = n ∧ d (otherEnd G q) < d v
  have hex : ∃ n, desc n := ⟨_, p, rfl, hp ▸ hw⟩
  obtain ⟨q, hq, hlt⟩ := Nat.find_spec hex
  have hmin : IsParentPort G portNum d v q :=
    ⟨hlt, fun q' hq' => hq ▸ Nat.find_min' hex ⟨q', rfl, hq'⟩⟩
  exact ⟨q, hmin, fun q' hq' => hinj v (le_antisymm (hq'.2 q hlt) (hmin.2 q' hq'.1))⟩

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarTreeTotals
section
/-! # Certifying totals and preorder labels by parent and child equations

A parent map with strictly decreasing depth at every nonroot gives two
well-founded recursions. Totals are computed from the leaves upward and
preorder labels from the root downward. The root's total counts the
contribution of each vertex exactly once.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Children of a vertex exclude the root regardless of its stored parent. -/
def treeChildren (r : V) (parent : V → V) (v : V) : Finset V :=
  univ.filter fun w => w ≠ r ∧ parent w = v

/-- Each reported subtree total is the local contribution plus the child totals. -/
def SubtreeTotals (r : V) (parent : V → V) (weight total : V → ℕ) : Prop :=
  ∀ v, total v = weight v + ∑ w ∈ treeChildren r parent v, total w

/-- All subtree equations have a unique simultaneous solution. Strict descent
toward the root is enough; the stored parent of the root is never consulted. -/
theorem existsUnique_subtreeTotals (r : V) (parent : V → V) (depth weight : V → ℕ)
    (hdepth : ∀ v, v ≠ r → depth (parent v) < depth v) :
    ∃! total, SubtreeTotals r parent weight total := by
  let rank (v : V) := (∑ w, depth w) - depth v
  have less {v w : V} (hw : w ∈ treeChildren r parent v) : rank w < rank v := by
    obtain ⟨hne, he⟩ := (mem_filter.mp hw).2
    have hlt := hdepth w hne
    rw [he] at hlt
    have hle : depth w ≤ ∑ x, depth x := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ w)
    dsimp [rank]
    omega
  let wf := (measure rank).wf
  let total : V → ℕ := wf.fix fun v ih =>
    weight v + ∑ w : treeChildren r parent v, ih w.val (less w.property)
  have ht : SubtreeTotals r parent weight total := by
    intro v
    dsimp only [total]
    rw [WellFounded.fix_eq]
    exact congrArg (weight v + ·) (sum_coe_sort _ _)
  refine ⟨total, ht, fun t ht' => funext fun v => ?_⟩
  induction v using wf.induction with
  | h v ih =>
    rw [ht' v, ht v]
    exact congrArg (weight v + ·) (sum_congr rfl (fun _ h => ih _ (less h)))

/-- Summing the equations charges every nonroot total once at its parent.
Cancellation leaves exactly the root total. -/
theorem root_total_eq_sum {r : V} {parent : V → V} {weight total : V → ℕ}
    (ht : SubtreeTotals r parent weight total) : total r = ∑ v, weight v := by
  have hchildren (v : V) : treeChildren r parent v = (univ.erase r).filter (parent · = v) := by
    ext w
    simp [treeChildren]
  have h := congrArg (fun t : V → ℕ => ∑ v, t v) (funext ht)
  change ∑ v, total v = ∑ v, (weight v + ∑ w ∈ treeChildren r parent v, total w) at h
  simp only [sum_add_distrib, hchildren, sum_fiberwise] at h
  have := sum_erase_add univ total (mem_univ r)
  omega

/-- Unit local contributions count the vertices at the root. -/
theorem root_subtreeSize_eq_card {r : V} {parent : V → V} {size : V → ℕ}
    (hs : SubtreeTotals r parent (fun _ => 1) size) : size r = Fintype.card V := by
  simpa using root_total_eq_sum hs

/-- The root is numbered one. Each child's name skips the parent and all
subtrees at earlier parent-side slots. -/
def PreorderNames (r : V) (parent : V → V) (slot size name : V → ℕ) : Prop :=
  name r = 1 ∧ ∀ w, w ≠ r → name w = name (parent w) + 1 +
    ∑ u ∈ (treeChildren r parent (parent w)).filter (fun u => slot u < slot w), size u

/-- The downward preorder equations have a unique solution for fixed sizes
and parent-side port order. -/
theorem existsUnique_preorderNames (r : V) (parent : V → V) (depth slot size : V → ℕ)
    (hdepth : ∀ v, v ≠ r → depth (parent v) < depth v) :
    ∃! name, PreorderNames r parent slot size name := by
  let offset (w : V) := ∑ u ∈ (treeChildren r parent (parent w)).filter (fun u => slot u < slot w), size u
  let wf := (measure depth).wf
  let name : V → ℕ := wf.fix fun v ih =>
    if h : v = r then 1 else ih (parent v) (hdepth v h) + 1 + offset v
  have eqn (v : V) : name v = if v = r then 1 else name (parent v) + 1 + offset v := by
    dsimp only [name]
    rw [WellFounded.fix_eq]
    split <;> simp_all
  have hn : PreorderNames r parent slot size name :=
    ⟨by simpa using eqn r, fun w hw => by simpa [hw, offset] using eqn w⟩
  refine ⟨name, hn, fun f hf => funext fun v => ?_⟩
  induction v using wf.induction with
  | h v ih =>
    by_cases hv : v = r
    · subst v; exact hf.1.trans hn.1.symm
    rw [hf.2 v hv, hn.2 v hv, ih (parent v) (hdepth v hv)]

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPortParents
section
/-! # Parent edges and child order from numbered ports

At each nonroot the least port leading closer to the root fixes the parent
edge. The port at its other end gives the child's place in the parent's
local order. Both ends retain their wire and orientation, including on
graphs with loops and parallel wires.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open scoped Classical

variable {V E : Type*} (G : PortGraph V E)

/-- The port of the same wire at its opposite end. -/
def reversePort {v : V} (p : G.Port v) : G.Port (otherEnd G p) :=
  ⟨(p.val.1, !p.val.2), rfl⟩

@[simp] theorem otherEnd_reversePort {v : V} (p : G.Port v) :
    otherEnd G (reversePort G p) = v := by
  simpa [otherEnd, reversePort] using p.property

variable (portNum : (v : V) → G.Port v → ℕ)
  (hinj : ∀ v, Function.Injective (portNum v)) {r : V} {d : V → ℕ}
  (hd : DistanceChecks (underlying G.tail G.head) r d)

/-- The port with the least number among those leading toward the root. -/
noncomputable def canonicalParentPort (v : V) (hv : v ≠ r) : G.Port v :=
  (existsUnique_parentPort G portNum hinj hd v hv).choose

theorem canonicalParentPort_spec (v : V) (hv : v ≠ r) :
    IsParentPort G portNum d v (canonicalParentPort G portNum hinj hd v hv) :=
  (existsUnique_parentPort G portNum hinj hd v hv).choose_spec.1

theorem eq_canonicalParentPort (v : V) (hv : v ≠ r) (p : G.Port v)
    (hp : IsParentPort G portNum d v p) : p = canonicalParentPort G portNum hinj hd v hv :=
  (existsUnique_parentPort G portNum hinj hd v hv).choose_spec.2 p hp

/-- Follow the canonical port toward the root; the root is its own parent. -/
noncomputable def canonicalParent (v : V) : V :=
  if hv : v ≠ r then otherEnd G (canonicalParentPort G portNum hinj hd v hv) else r

@[simp] theorem canonicalParent_root : canonicalParent G portNum hinj hd r = r := by
  simp [canonicalParent]

theorem canonicalParent_eq_otherEnd (v : V) (hv : v ≠ r) :
    canonicalParent G portNum hinj hd v =
      otherEnd G (canonicalParentPort G portNum hinj hd v hv) := by
  simp [canonicalParent, hv]

theorem canonicalParent_depth_lt (v : V) (hv : v ≠ r) :
    d (canonicalParent G portNum hinj hd v) < d v := by
  rw [canonicalParent_eq_otherEnd G portNum hinj hd v hv]
  exact (canonicalParentPort_spec G portNum hinj hd v hv).1

/-- A child's slot is numbered at its parent. The root has no sibling order
to participate in and is assigned zero. -/
noncomputable def canonicalSiblingSlot (v : V) : ℕ :=
  if hv : v ≠ r then
    portNum _ (reversePort G (canonicalParentPort G portNum hinj hd v hv))
  else 0

theorem canonicalSiblingSlot_eq (v : V) (hv : v ≠ r) :
    canonicalSiblingSlot G portNum hinj hd v =
      portNum _ (reversePort G (canonicalParentPort G portNum hinj hd v hv)) := by
  simp [canonicalSiblingSlot, hv]

include hinj in
private theorem otherEnd_eq_of_number_eq {s t : V} (p : G.Port s) (q : G.Port t)
    (hst : s = t) (hn : portNum s p = portNum t q) : otherEnd G p = otherEnd G q := by
  subst t
  exact congrArg (otherEnd G) (hinj s hn)

/-- Distinct children of one parent occupy distinct positions in its port order. -/
theorem canonicalSiblingSlot_injective {v w : V} (hv : v ≠ r) (hw : w ≠ r)
    (hp : canonicalParent G portNum hinj hd v = canonicalParent G portNum hinj hd w)
    (hs : canonicalSiblingSlot G portNum hinj hd v = canonicalSiblingSlot G portNum hinj hd w) :
    v = w := by
  rw [canonicalParent_eq_otherEnd G portNum hinj hd v hv,
    canonicalParent_eq_otherEnd G portNum hinj hd w hw] at hp
  rw [canonicalSiblingSlot_eq G portNum hinj hd v hv,
    canonicalSiblingSlot_eq G portNum hinj hd w hw] at hs
  simpa only [otherEnd_reversePort] using
    otherEnd_eq_of_number_eq G portNum hinj
      (reversePort G (canonicalParentPort G portNum hinj hd v hv))
      (reversePort G (canonicalParentPort G portNum hinj hd w hw)) hp hs

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarCertificateCounts
section
/-! # Bounds for the subtree counts in a planar map certificate

Every child contributes its entire count to its parent. At the root, summing
the local counts groups each wire by its tail and each marked dart by its
incident vertex. This keeps parallel wires and the two ports of a loop distinct.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
  {r : V} {parent : V → V} {depth weight total : V → ℕ}

/-- Nonnegative subtree totals increase along every parent edge. -/
theorem subtreeTotal_le_parent (ht : SubtreeTotals r parent weight total) {v : V} (hv : v ≠ r) :
    total v ≤ total (parent v) := by
  have hmem : v ∈ treeChildren r parent (parent v) := by simp [treeChildren, hv]
  calc
    total v ≤ ∑ w ∈ treeChildren r parent (parent v), total w :=
      single_le_sum (fun _ _ => Nat.zero_le _) hmem
    _ ≤ total (parent v) := by rw [ht (parent v)]; omega

/-- Following decreasing depths to the root bounds every accepted count. -/
theorem subtreeTotal_le_root (hd : ∀ w, w ≠ r → depth (parent w) < depth w)
    (ht : SubtreeTotals r parent weight total) (v : V) : total v ≤ total r := by
  induction v using (measure depth).wf.induction with
  | h v ih =>
    by_cases hv : v = r
    · exact hv ▸ le_rfl
    · exact (subtreeTotal_le_parent ht hv).trans (ih _ (hd v hv))

theorem subtreeSize_le_card (hd : ∀ w, w ≠ r → depth (parent w) < depth w)
    (ht : SubtreeTotals r parent (fun _ => 1) total) (v : V) : total v ≤ Fintype.card V :=
  (subtreeTotal_le_root hd ht v).trans_eq (root_subtreeSize_eq_card ht)

variable {A E : Type*} {s : Finset A} {owner : A → V}

/-- Assigning each object to one owner counts exactly the selected objects at the root. -/
theorem rootTotal_eq_card_fibers
    (ht : SubtreeTotals r parent (fun v => (s.filter (fun a => owner a = v)).card) total) :
    total r = s.card :=
  (root_total_eq_sum ht).trans (card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm

/-- Each certified subtree counts at most all the selected objects. -/
theorem subtreeTotal_le_card_fibers (hd : ∀ w, w ≠ r → depth (parent w) < depth w)
    (ht : SubtreeTotals r parent (fun v => (s.filter (fun a => owner a = v)).card) total)
    (v : V) : total v ≤ s.card :=
  (subtreeTotal_le_root hd ht v).trans_eq (rootTotal_eq_card_fibers ht)

variable [Fintype E] (G : PortGraph V E)

omit [Fintype V] in
/-- The local number of outgoing ports is exactly the number of wires with
this tail, even when the other endpoint is the same vertex. -/
theorem count_tail_ports (v : V) :
    (univ.filter (fun p : G.Port v => p.val.2 = false)).card =
      (univ.filter (fun e => G.tail e = v)).card := by
  apply card_bij (fun p _ => p.val.1)
  · intro p hp
    obtain ⟨⟨e, b⟩, hb⟩ := p
    have h : b = false := (mem_filter.mp hp).2
    subst b
    exact mem_filter.mpr ⟨mem_univ _, hb⟩
  · intro p hp q hq he
    exact Subtype.ext (Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))
  · intro e he
    exact ⟨⟨(e, false), (mem_filter.mp he).2⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩

omit [Fintype V] in
/-- Restricting a dart marking to one vertex can be read on just its incident ports. -/
theorem count_marked_ports [DecidableEq E] (marked : Finset (E × Bool)) (v : V) :
    (univ.filter (fun p : G.Port v => p.val ∈ marked)).card =
      (marked.filter (fun p => G.vertex p.1 p.2 = v)).card := by
  apply card_bij (fun p _ => p.val)
  · exact fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).2, p.property⟩
  · exact fun _ _ _ _ => Subtype.ext
  · intro p hp
    obtain ⟨hm, hv⟩ := mem_filter.mp hp
    exact ⟨⟨p, hv⟩, mem_filter.mpr ⟨mem_univ _, hm⟩, rfl⟩

/-- Each directed wire contributes once at its tail, including a loop. -/
theorem subtreeTailTotal_le_card (hd : ∀ w, w ≠ r → depth (parent w) < depth w)
    (ht : SubtreeTotals r parent (fun v => (univ.filter (fun e => G.tail e = v)).card) total)
    (v : V) : total v ≤ Fintype.card E :=
  subtreeTotal_le_card_fibers hd ht v

/-- Each marked face minimum is one dart. The bound holds for any set of
marked darts, including the empty marking of a dartless map. -/
theorem subtreeFaceTotal_le_card (marked : Finset (E × Bool))
    (hd : ∀ w, w ≠ r → depth (parent w) < depth w)
    (ht : SubtreeTotals r parent
      (fun v => (marked.filter (fun p => G.vertex p.1 p.2 = v)).card) total)
    (v : V) : total v ≤ Fintype.card (E × Bool) :=
  (subtreeTotal_le_card_fibers hd ht v).trans (card_le_univ marked)

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPreorderIntervals
section
/-! # Preorder names from the local tree equations

Starting at a vertex's preorder name, the next positions run through the
consecutive intervals belonging to its children, in increasing port order.
At the root these intervals together with the root position fill the entire
range of vertex names.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (root : V) (parent : V → V) (slot size name : V → ℕ)
    (hslot : ∀ v, Set.InjOn slot ↑(treeChildren root parent v))
    (hsize : ∀ v, size v = 1 + ∑ w ∈ treeChildren root parent v, size w)
    (hrootSize : size root = Fintype.card V) (hrootName : name root = 1)
    (hname : ∀ w, w ≠ root → name w = name (parent w) + 1 +
      ∑ u ∈ (treeChildren root parent (parent w)).filter (fun u => slot u < slot w), size u)

include hslot hsize hrootSize hrootName hname

/-- The names form the entire interval from one to the number of vertices. -/
theorem preorderName_image_eq :
    Finset.univ.image name = Finset.Ico 1 (1 + Fintype.card V) := by
  classical
  have cover (v : V) : ∀ k < size v, ∃ x, name x = name v + k := by
    induction v using (measure size).wf.induction with
    | h v ih =>
      intro k hk
      cases k with
      | zero => exact ⟨v, by simp⟩
      | succ k =>
        have hs := hsize v
        have hk' : k < ∑ w ∈ treeChildren root parent v, size w := by omega
        obtain ⟨w, hw, hleft, hright⟩ :=
          exists_slot_interval _ slot size (hslot v) hk'
        have hw' : w ≠ root ∧ parent w = v := (Finset.mem_filter.mp hw).2
        have hle := Finset.single_le_sum (f := size) (fun _ _ => Nat.zero_le _) hw
        have hlt : size w < size v := by omega
        let offset := ∑ u ∈ (treeChildren root parent v).filter (fun u => slot u < slot w), size u
        change offset ≤ k at hleft
        change k < offset + size w at hright
        have hn : name w = name v + 1 + offset := by simpa only [hw'.2] using hname w hw'.1
        obtain ⟨x, hx⟩ := ih w hlt (k - offset) (by omega)
        exact ⟨x, by omega⟩
  have sub : Finset.Ico 1 (1 + Fintype.card V) ⊆ Finset.univ.image name := by
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Ico.mp hj
    obtain ⟨x, hx⟩ := cover root (j - 1) (by omega)
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, by omega⟩
  apply (Finset.eq_of_subset_of_card_le sub ?_).symm
  simpa using (Finset.card_image_le (s := Finset.univ) (f := name))

/-- The local preorder numbering equations give an injective vertex name. -/
theorem preorderName_injective : Function.Injective name := by
  have himg := preorderName_image_eq root parent slot size name hslot hsize hrootSize hrootName hname
  have injOn := Finset.injOn_of_card_image_eq (s := Finset.univ) (f := name)
    (by rw [himg]; simp)
  exact fun _ _ h => injOn (Finset.mem_univ _) (Finset.mem_univ _) h

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarNamingCertificates
section
/-! # Unique locally certified vertex names

These are the tree-based records in the proof of the map-labels lemma. The
numbered ports determine the parent map from reported distances alone, so
the size and preorder tests can use the children recognized at each vertex.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V E : Type*} (G : PortGraph V E) (r : V)

/-- Reachability in a rooted port graph gives connectivity of its underlying
simple graph. Loop steps in a walk can be discarded. -/
theorem underlying_connected_of_connectedFrom (h : G.ConnectedFrom r) :
    (underlying G.tail G.head).Connected := by
  apply (underlying G.tail G.head).connected_iff_exists_forall_reachable.mpr
  refine ⟨r, fun v => ?_⟩
  induction h v with
  | refl => exact .rfl
  | @tail x y hxy hstep ih =>
    by_cases he : x = y
    · simpa [← he] using ih
    obtain ⟨e, b, h₁, h₂⟩ := hstep
    apply ih.trans (SimpleGraph.Adj.reachable ?_)
    refine ⟨he, e, ?_⟩
    cases b with
    | false => exact Or.inl ⟨h₁, h₂⟩
    | true => exact Or.inr ⟨h₂, h₁⟩

variable [Fintype V] [DecidableEq V]
variable (portNum : (v : V) → G.Port v → ℕ) (hinj : ∀ v, Function.Injective (portNum v))

/-- The integers each vertex supplies to the tree tests. -/
structure TreeNameRecord (V : Type*) where
  distance : V → ℕ
  size : V → ℕ
  name : V → ℕ

/-- Check the distance locally, choose the least closer port, then check both
the subtree sizes and one-based preorder names by their local equations. -/
structure TreeNameChecks (rec : TreeNameRecord V) : Prop where
  distances : DistanceChecks (underlying G.tail G.head) r rec.distance
  sizes : SubtreeTotals r (canonicalParent G portNum hinj distances) (fun _ => 1) rec.size
  names : PreorderNames r (canonicalParent G portNum hinj distances)
    (canonicalSiblingSlot G portNum hinj distances) rec.size rec.name

/-- Every connected rooted port graph admits exactly one passing set of tree records. -/
theorem existsUnique_treeNameRecord (hconn : G.ConnectedFrom r) :
    ∃! rec, TreeNameChecks G r portNum hinj rec := by
  let d := fun v => (underlying G.tail G.head).dist v r
  have hd : DistanceChecks (underlying G.tail G.head) r d :=
    distanceChecks_dist (underlying_connected_of_connectedFrom G r hconn) r
  let parent := canonicalParent G portNum hinj hd
  let slot := canonicalSiblingSlot G portNum hinj hd
  have hdepth (v : V) (hv : v ≠ r) : d (parent v) < d v := canonicalParent_depth_lt _ _ _ _ v hv
  obtain ⟨size, hs, hsu⟩ := existsUnique_subtreeTotals r parent d (fun _ => 1) hdepth
  obtain ⟨name, hn, hnu⟩ := existsUnique_preorderNames r parent d slot size hdepth
  refine ⟨⟨d, size, name⟩, ⟨hd, hs, hn⟩, ?_⟩
  rintro ⟨d', size', name'⟩ ⟨h₁, h₂, h₃⟩
  obtain rfl : d' = d := h₁.eq_dist
  obtain rfl : size' = size := hsu _ h₂
  obtain rfl : name' = name := hnu _ h₃
  rfl

variable {G r portNum hinj} {rec : TreeNameRecord V} (h : TreeNameChecks G r portNum hinj rec)

include h in
theorem TreeNameChecks.size_root : rec.size r = Fintype.card V := root_subtreeSize_eq_card h.sizes

include h in
private theorem TreeNameChecks.slot_injOn (v : V) :
    Set.InjOn (canonicalSiblingSlot G portNum hinj h.distances)
      ↑(treeChildren r (canonicalParent G portNum hinj h.distances) v) := by
  intro a ha b hb he
  obtain ⟨ha₁, ha₂⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨hb₁, hb₂⟩ := (Finset.mem_filter.mp hb).2
  exact canonicalSiblingSlot_injective _ _ _ _ ha₁ hb₁ (ha₂.trans hb₂.symm) he

include h in
/-- The verified preorder name supplies an injective key for the patch ordering. -/
theorem TreeNameChecks.name_injective : Function.Injective rec.name :=
  preorderName_injective r _ _ _ _ h.slot_injOn h.sizes h.size_root h.names.1 h.names.2

include h in
/-- Exactly the integer names one through the vertex count occur. -/
theorem TreeNameChecks.image_names :
    Finset.univ.image rec.name = Finset.Ico 1 (1 + Fintype.card V) :=
  preorderName_image_eq r _ _ _ _ h.slot_injOn h.sizes h.size_root h.names.1 h.names.2

include h in
theorem TreeNameChecks.name_le_card (v : V) : rec.name v ≤ Fintype.card V := by
  have hv := Finset.mem_image_of_mem rec.name (Finset.mem_univ v)
  rw [h.image_names] at hv
  have := (Finset.mem_Ico.mp hv).2
  omega

include h in
theorem TreeNameChecks.distance_lt_card (hconn : G.ConnectedFrom r) (v : V) :
    rec.distance v < Fintype.card V := by
  obtain ⟨p, hp, heq⟩ :=
    (underlying_connected_of_connectedFrom G r hconn).exists_path_of_dist v r
  simpa only [h.distances.eq_dist, ← heq] using hp.length_lt

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchAveraging
section
/-! # Boundary averaging after planar separator deletions

In the proof of the map-labels lemma, the components left after deleting
vertices have total edge boundary at most four times the number of deletions.
Each boundary edge joins a unique surviving component to a deleted vertex.
Parallel edges are counted separately through their identifiers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open Finset
open scoped BigOperators

variable {V E : Type*} [DecidableEq V] [Fintype E]

/-- The edge identifiers incident to a vertex, ignoring their orientation. -/
def incidentEdges (tail head : E → V) (v : V) : Finset E :=
  univ.filter fun e => tail e = v ∨ head e = v

/-- The edge count is bounded by the port degree used in the manuscript:
a loop contributes two ports but only one edge identifier. -/
theorem card_incidentEdges_le_ports (G : PortGraph V E) (v : V) :
    (incidentEdges G.tail G.head v).card ≤ Fintype.card (G.Port v) := by
  let port (e : incidentEdges G.tail G.head v) : G.Port v :=
    if h : G.tail e = v then ⟨(e, false), h⟩
    else ⟨(e, true), ((mem_filter.mp e.property).2).resolve_left h⟩
  have hport (e : incidentEdges G.tail G.head v) : (port e).val.1 = e.val := by
    dsimp [port]
    split <;> rfl
  simpa using Fintype.card_le_of_injective port (fun e f hef =>
    Subtype.ext ((hport e).symm.trans ((congrArg (fun p : G.Port v => p.val.1) hef).trans (hport f))))

/-- Membership of a surviving block is constant across every surviving edge. -/
def EdgeClosed (tail head : E → V) (S P : Finset V) : Prop :=
  ∀ e, tail e ∈ S → head e ∈ S → (tail e ∈ P ↔ head e ∈ P)

omit [Fintype E] in
/-- A union of components of the induced simple graph is closed across the
original edges, including loops. -/
theorem edgeClosed_of_adj (tail head : E → V) (S P : Finset V)
    (hclosed : ∀ x ∈ P, ∀ y ∈ S, (underlying tail head).Adj x y → y ∈ P) :
    EdgeClosed tail head S P := by
  intro e ht hh
  by_cases he : tail e = head e
  · rw [he]
  have hadj : (underlying tail head).Adj (tail e) (head e) :=
    ⟨he, e, Or.inl ⟨rfl, rfl⟩⟩
  exact ⟨fun h => hclosed _ h _ hh hadj, fun h => hclosed _ h _ ht hadj.symm⟩

/-- The total boundary of separated blocks is charged to edges incident to
deleted vertices. The parameter `Δ` bounds their number at each such vertex. -/
theorem sum_boundary_le_deleted (tail head : E → V) (R D : Finset V)
    (blocks : Finset (Finset V)) (Δ : ℕ)
    (hcover : blocks.biUnion id = R \ D)
    (hdisj : (blocks : Set (Finset V)).PairwiseDisjoint id)
    (hclosed : ∀ P ∈ blocks, EdgeClosed tail head (R \ D) P)
    (hdeg : ∀ v ∈ D, (incidentEdges tail head v).card ≤ Δ) :
    ∑ P ∈ blocks, (boundary tail head R P).card ≤ Δ * D.card := by
  classical
  have hsurv {P : Finset V} (hP : P ∈ blocks) : P ⊆ R \ D := by
    rw [← hcover]
    exact fun _ hv => mem_biUnion.mpr ⟨P, hP, hv⟩
  have hcross {P : Finset V} (hP : P ∈ blocks) {e : E} (he : e ∈ boundary tail head R P) :
      (tail e ∈ P ∧ head e ∈ D) ∨ (head e ∈ P ∧ tail e ∈ D) := by
    simp only [boundary, mem_filter, mem_univ, true_and, mem_sdiff] at he
    obtain ⟨ht, hr, hn⟩ | ⟨hh, hr, hn⟩ := he
    · refine Or.inl ⟨ht, by_contra fun hd => hn ?_⟩
      exact (hclosed P hP e (hsurv hP ht) (mem_sdiff.mpr ⟨hr, hd⟩)).mp ht
    · refine Or.inr ⟨hh, by_contra fun hd => hn ?_⟩
      exact (hclosed P hP e (mem_sdiff.mpr ⟨hr, hd⟩) (hsurv hP hh)).mpr hh
  have hdist : (blocks : Set (Finset V)).PairwiseDisjoint (boundary tail head R) := by
    intro P hP Q hQ hne
    have hpq := disjoint_left.mp (hdisj hP hQ hne)
    apply disjoint_left.mpr
    intro e he he'
    rcases hcross hP he with ⟨ht, hd⟩ | ⟨hh, hd⟩ <;>
      rcases hcross hQ he' with ⟨ht', hd'⟩ | ⟨hh', hd'⟩
    · exact hpq ht ht'
    · exact (mem_sdiff.mp (hsurv hQ hh')).2 hd
    · exact (mem_sdiff.mp (hsurv hQ ht')).2 hd
    · exact hpq hh hh'
  have hsub : blocks.biUnion (boundary tail head R) ⊆ D.biUnion (incidentEdges tail head) := by
    intro e he
    obtain ⟨P, hP, he'⟩ := mem_biUnion.mp he
    rcases hcross hP he' with ⟨_, hd⟩ | ⟨_, hd⟩
    · exact mem_biUnion.mpr ⟨head e, hd, by simp [incidentEdges]⟩
    · exact mem_biUnion.mpr ⟨tail e, hd, by simp [incidentEdges]⟩
  rw [← card_biUnion hdist, Nat.mul_comm]
  exact (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ hdeg)

/-- If the deletion charge fits the boundary budget of the surviving vertices,
one of the nonempty connected blocks is a candidate. -/
theorem exists_candidate_of_deletions (tail head : E → V) (R D : Finset V)
    (blocks : Finset (Finset V)) (K : ℕ) (ε : ℝ) (hsurv : (R \ D).Nonempty)
    (hcover : blocks.biUnion id = R \ D)
    (hdisj : (blocks : Set (Finset V)).PairwiseDisjoint id)
    (hclosed : ∀ P ∈ blocks, EdgeClosed tail head (R \ D) P)
    (hblock : ∀ P ∈ blocks, P.Nonempty ∧ Connected tail head P ∧ P.card ≤ K)
    (hdeg : ∀ v ∈ D, (incidentEdges tail head v).card ≤ 4)
    (hbudget : 4 * (D.card : ℝ) ≤ ε * (R \ D).card) :
    ∃ P ∈ blocks, Candidate tail head K ε R P := by
  classical
  have hbound := sum_boundary_le_deleted tail head R D blocks 4 hcover hdisj hclosed hdeg
  have hsum : ∑ P ∈ blocks, P.card = (R \ D).card := by
    simpa only [id_eq, ← hcover] using (card_biUnion hdisj).symm
  have hb : blocks.Nonempty := by
    obtain ⟨v, hv⟩ := hsurv
    rw [← hcover] at hv
    obtain ⟨P, hP, _⟩ := mem_biUnion.mp hv
    exact ⟨P, hP⟩
  by_contra! hbad
  have hlarge (P : Finset V) (hP : P ∈ blocks) : ε * P.card < (boundary tail head R P).card := by
    have hsub : P ⊆ R \ D := by
      rw [← hcover]
      exact fun _ hv => mem_biUnion.mpr ⟨P, hP, hv⟩
    obtain ⟨hne, hconn, hsize⟩ := hblock P hP
    exact lt_of_not_ge fun h => hbad P hP ⟨hne, hsub.trans sdiff_subset, hconn, hsize, h⟩
  have ht := sum_lt_sum_of_nonempty hb hlarge
  rw [← mul_sum, ← Nat.cast_sum, hsum, ← Nat.cast_sum] at ht
  have hn : ((∑ P ∈ blocks, (boundary tail head R P).card : ℕ) : ℝ) ≤ 4 * D.card := by
    exact_mod_cast hbound
  exact (not_lt_of_ge (hn.trans hbudget)) ht

/-- The deletion fraction `ε / (4 + ε)` leaves at least one vertex and pays
for every component boundary at degree four. -/
theorem budget_of_deletion_fraction {R D : Finset V} {ε : ℝ}
    (hR : R.Nonempty) (hD : D ⊆ R) (hε : 0 ≤ ε)
    (hsmall : (D.card : ℝ) ≤ ε / (4 + ε) * R.card) :
    (R \ D).Nonempty ∧ 4 * (D.card : ℝ) ≤ ε * (R \ D).card := by
  have hden : 0 < 4 + ε := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hden] at hsmall
  have hcard : ((R \ D).card : ℝ) + D.card = R.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hD
  have hbudget : 4 * (D.card : ℝ) ≤ ε * (R \ D).card := by
    rw [← hcard, mul_add] at hsmall
    linarith only [hsmall]
  refine ⟨?_, hbudget⟩
  by_contra he
  have hz := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)
  rw [hz, Nat.cast_zero, mul_zero] at hbudget
  have hpos : 0 < (R.card : ℝ) := by exact_mod_cast card_pos.mpr hR
  rw [hz, Nat.cast_zero, zero_add] at hcard
  linarith

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarPatchWiring
section
/-! # Placing port equality checks on triangulation edges

One separator table checks every original wire with those endpoints. This
includes parallel wires in either direction. A wire having a singleton state
space is automatically consistent.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace PortGraph

variable {n : ℕ} {E K : Type*} [CommSemiring K]
variable (G : PortGraph (Fin n) E) (A : E → Type*) (S : ℕ → Type*)
variable (read : (i : Fin n) → S i.val → G.State A i)

/-- Sorted integer endpoints used to assign a wire its triangulation edge. -/
def sortedEnds (e : E) : ℕ × ℕ :=
  (min (G.tail e).val (G.head e).val, max (G.tail e).val (G.head e).val)

def checkForward (u v : ℕ) (x : S u) (y : S v) : Prop :=
  ∀ (e : E) (hu : (G.tail e).val = u) (hv : (G.head e).val = v),
    read (G.tail e) (hu.symm ▸ x) ⟨(e,false),rfl⟩ =
      read (G.head e) (hv.symm ▸ y) ⟨(e,true),rfl⟩

/-- Local equality factor at a triangulation edge. Each direction checks the
fiber of wires with the indicated tail and head. -/
def edgeFactor (u v : ℕ) (x : S u) (y : S v) : K :=
  if G.checkForward A S read u v x y ∧ G.checkForward A S read v u y x then 1 else 0

/-- At fixed vertex states, the product of the edge tables is the indicator
of compatibility of every original wire assignment. -/
theorem wiring_eq_prod_edgeFactor {lo hi : ℕ} (T : PlanarPatch.Triangulation lo hi)
    (hT : ∀ e, ¬ Subsingleton (A e) → G.sortedEnds e ∈ T.edges) (s : ∀ i, S i) :
    G.wiring (K := K) A (fun i ↦ read i (s i.val)) =
      ∏ uv ∈ T.edges, G.edgeFactor A S read uv.1 uv.2 (s uv.1) (s uv.2) := by
  unfold wiring edgeFactor
  rw [Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · rintro h ⟨u,v⟩ _
    constructor <;> rintro e ht hh <;> dsimp only at ht hh <;> subst u <;> subst v <;> exact h e
  · intro h e
    by_cases hs : Subsingleton (A e)
    · exact hs.elim _ _
    · have he := h (G.sortedEnds e) (hT e hs)
      by_cases ht : (G.tail e).val ≤ (G.head e).val
      · rw [show G.sortedEnds e = ((G.tail e).val,(G.head e).val) from
          Prod.ext (min_eq_left ht) (max_eq_right ht)] at he
        exact he.1 e rfl rfl
      · have hn := le_of_not_ge ht
        rw [show G.sortedEnds e = ((G.head e).val,(G.tail e).val) from
          Prod.ext (min_eq_right hn) (max_eq_left hn)] at he
        exact he.2 e rfl rfl

/-- Reindex the vertex states by local bijections. The contraction becomes the
sum of vertex-table products times their triangulation edge factors. -/
theorem contraction_eq_triangulation [Fintype E] [∀ e, Fintype (A e)] [∀ i, Fintype (S i)]
    (eqv : ∀ i : Fin n, S i.val ≃ G.State A i) (U : ∀ i, G.State A i → K)
    {lo hi : ℕ} (T : PlanarPatch.Triangulation lo hi)
    (hT : ∀ e, ¬ Subsingleton (A e) → G.sortedEnds e ∈ T.edges)
    (extend : ((i : Fin n) → S i.val) → (i : ℕ) → S i)
    (hext : ∀ x (i : Fin n), extend x i.val = x i) :
    G.contraction U = ∑ x : (i : Fin n) → S i.val,
      (∏ i, U i (eqv i (x i))) *
        ∏ uv ∈ T.edges, G.edgeFactor A S (fun i ↦ eqv i) uv.1 uv.2
          (extend x uv.1) (extend x uv.2) := by
  refine (G.contraction_eq_wiring A U).trans ?_
  symm
  let e : ((i : Fin n) → S i.val) ≃ ((i : Fin n) → G.State A i) := Equiv.piCongrRight eqv
  let B (x : (i : Fin n) → S i.val) := (∏ i, U i (eqv i (x i))) *
    ∏ uv ∈ T.edges, G.edgeFactor A S (fun i ↦ eqv i) uv.1 uv.2 (extend x uv.1) (extend x uv.2)
  let D (y : (i : Fin n) → G.State A i) := G.wiring A y * ∏ i,U i (y i)
  have h (x : (i : Fin n) → S i.val) : B x = D (e x) := by
    have hw := G.wiring_eq_prod_edgeFactor (K := K) A S (fun i ↦ eqv i) T hT (extend x)
    simp only [hext] at hw
    change _ = G.wiring A (fun i ↦ eqv i (x i)) * ∏ i, U i (eqv i (x i))
    rw [hw, mul_comm]
  refine (Fintype.sum_equiv e B D h).trans ?_
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext x
  simp
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentPortTree
section
/-! # Internal port graph of a pruned trivalent tensor tree

A role is the address of a trivalent table in the ordered tree. Left and
right children are encoded by appending `false` and `true`, respectively.
Each nonroot role supplies one wire directed to its parent. Boundary stubs
have no role, including the free output at the root.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch.TrivalentTree

variable {K V : Type*} {d : V → ℕ} {q i j : ℕ}

/-- The addresses of all branch constructors of the pruned tree. -/
def branchAddresses : {q : ℕ} → TrivalentTree K d q → Finset (List Bool)
  | _, .port _ => ∅
  | _, .branch _ l r =>
    insert [] ((l.branchAddresses.image (List.cons false)) ∪
      (r.branchAddresses.image (List.cons true)))

@[simp] theorem nil_mem_branchAddresses (B : TriTable K q i j)
    (l : TrivalentTree K d i) (r : TrivalentTree K d j) :
    [] ∈ (branch B l r).branchAddresses := Finset.mem_insert_self ..

@[simp] theorem left_mem_branchAddresses (B : TriTable K q i j)
    (l : TrivalentTree K d i) (r : TrivalentTree K d j) (p : List Bool) :
    false :: p ∈ (branch B l r).branchAddresses ↔ p ∈ l.branchAddresses := by
  simp [branchAddresses]

@[simp] theorem right_mem_branchAddresses (B : TriTable K q i j)
    (l : TrivalentTree K d i) (r : TrivalentTree K d j) (p : List Bool) :
    true :: p ∈ (branch B l r).branchAddresses ↔ p ∈ r.branchAddresses := by
  simp [branchAddresses]

theorem card_branchAddresses (t : TrivalentTree K d q) : t.branchAddresses.card = t.vertices := by
  induction t with
  | port => rfl
  | branch B l r hl hr =>
    have hd : Disjoint (l.branchAddresses.image (List.cons false))
        (r.branchAddresses.image (List.cons true)) := by
      refine Finset.disjoint_left.mpr ?_
      rintro _ h h'
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h
      simp at h'
    simp [branchAddresses, Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ List.cons_injective, hl, hr, vertices]

/-- Deleting the last step of an internal address stays in the internal tree. -/
theorem dropLast_mem_branchAddresses (t : TrivalentTree K d q) {p : List Bool}
    (hp : p ∈ t.branchAddresses) : p.dropLast ∈ t.branchAddresses := by
  induction t generalizing p with
  | port => simp [branchAddresses] at hp
  | branch B l r hl hr =>
    cases p with
    | nil => simp
    | cons b p =>
      by_cases h : p = []
      · subst p
        simp
      · rw [List.dropLast_cons_of_ne_nil h]
        cases b
        · exact (left_mem_branchAddresses ..).mpr (hl ((left_mem_branchAddresses ..).mp hp))
        · exact (right_mem_branchAddresses ..).mpr (hr ((right_mem_branchAddresses ..).mp hp))

/-- Each role carries one ternary table of the given tree. -/
abbrev Role (t : TrivalentTree K d q) := {p // p ∈ t.branchAddresses}

/-- Each internal wire is indexed by its child role, which differs from the root. -/
abbrev InternalWire (t : TrivalentTree K d q) := {v : t.Role // v.val ≠ []}

theorem card_role (t : TrivalentTree K d q) : Fintype.card t.Role = t.vertices :=
  (Fintype.card_coe _).trans t.card_branchAddresses

/-- The output and the labeled input stubs are external. The remaining wires
join each table to the table reached by dropping its last left/right step. -/
def internalGraph (t : TrivalentTree K d q) : PortGraph t.Role t.InternalWire where
  tail e := e.val
  head e := ⟨e.val.val.dropLast, t.dropLast_mem_branchAddresses e.val.property⟩

/-- The role at the root exists whenever pruning retains two or more input stubs. -/
theorem root_mem_of_two_labels (t : TrivalentTree K d q) (h : 2 ≤ t.labels.length) :
    [] ∈ t.branchAddresses := by
  cases t with
  | port => simp [labels] at h
  | branch => exact nil_mem_branchAddresses ..

/-- Parent wires and address lengths give the internal graph its rooted tree structure. -/
def rootedTreeData (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses) :
    PortGraph.RootedTreeData t.internalGraph (⟨[], h⟩ : t.Role) where
  edge :=
    { toFun := fun v => ⟨v.val, fun e => v.property (Subtype.ext e)⟩
      invFun := fun e => ⟨e.val, fun v => e.property (congrArg Subtype.val v)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  side _ := false
  at_child _ := rfl
  depth v := v.val.length
  toward_root v := by
    change v.val.val.dropLast.length < v.val.val.length
    have hn : v.val.val ≠ [] := fun e => v.property (Subtype.ext e)
    have hp := List.length_pos_iff.mpr hn
    rw [List.length_dropLast]
    omega

end PlanarPatch.TrivalentTree

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentRoleCoefficients
section
/-! # Local tables at the internal addresses of a trivalent tree -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch.TrivalentTree

variable {K V : Type*} {d : V → ℕ} {q i j : ℕ}

/-- The local tensor with its output, ordered input dimensions, and subtrees. -/
structure BranchData (K : Type*) {V : Type*} (d : V → ℕ) where
  q : ℕ
  i : ℕ
  j : ℕ
  coeff : TriTable K q i j
  left : TrivalentTree K d i
  right : TrivalentTree K d j

section
variable (B : TriTable K q i j) (l : TrivalentTree K d i) (r : TrivalentTree K d j)

def rootRole : (branch B l r).Role :=
  ⟨[], nil_mem_branchAddresses ..⟩

def leftRole (v : l.Role) : (branch B l r).Role :=
  ⟨false :: v.val, (left_mem_branchAddresses ..).mpr v.property⟩

def rightRole (v : r.Role) : (branch B l r).Role :=
  ⟨true :: v.val, (right_mem_branchAddresses ..).mpr v.property⟩

@[simp] theorem rootRole_val : (rootRole B l r).val = [] := rfl

@[simp] theorem leftRole_val (v : l.Role) : (leftRole B l r v).val = false :: v.val := rfl

@[simp] theorem rightRole_val (v : r.Role) : (rightRole B l r v).val = true :: v.val := rfl

/-- An internal address is the root or an internal address in exactly one child. -/
def branchRoleEquiv : (branch B l r).Role ≃ Unit ⊕ (l.Role ⊕ r.Role) where
  toFun
    | ⟨[], _⟩ => .inl ()
    | ⟨false :: p, h⟩ => .inr (.inl ⟨p, (left_mem_branchAddresses ..).mp h⟩)
    | ⟨true :: p, h⟩ => .inr (.inr ⟨p, (right_mem_branchAddresses ..).mp h⟩)
  invFun
    | .inl _ => rootRole B l r
    | .inr (.inl v) => leftRole B l r v
    | .inr (.inr v) => rightRole B l r v
  left_inv := by
    rintro ⟨_ | ⟨b,p⟩, _⟩
    · rfl
    · cases b <;> rfl
  right_inv := by
    rintro (⟨⟩ | (v | v)) <;> rfl

@[simp] theorem branchRoleEquiv_rootRole :
    branchRoleEquiv B l r (rootRole B l r) = .inl () := rfl

@[simp] theorem branchRoleEquiv_leftRole (v : l.Role) :
    branchRoleEquiv B l r (leftRole B l r v) = .inr (.inl v) := rfl

@[simp] theorem branchRoleEquiv_rightRole (v : r.Role) :
    branchRoleEquiv B l r (rightRole B l r v) = .inr (.inr v) := rfl

@[simp] theorem branchRoleEquiv_symm_root :
    (branchRoleEquiv B l r).symm (.inl ()) = rootRole B l r := rfl

@[simp] theorem branchRoleEquiv_symm_left (v : l.Role) :
    (branchRoleEquiv B l r).symm (.inr (.inl v)) = leftRole B l r v := rfl

@[simp] theorem branchRoleEquiv_symm_right (v : r.Role) :
    (branchRoleEquiv B l r).symm (.inr (.inr v)) = rightRole B l r v := rfl

end

/-- Recover the actual ordered coefficient tensor at an internal address. -/
def branchAt : {q : ℕ} → (t : TrivalentTree K d q) → t.Role → BranchData K d
  | _, .port _, ⟨_, h⟩ => False.elim (Finset.notMem_empty _ h)
  | _, .branch B l r, ⟨[], _⟩ => ⟨_, _, _, B, l, r⟩
  | _, .branch _ l _, ⟨false :: p, h⟩ =>
    l.branchAt ⟨p, (left_mem_branchAddresses ..).mp h⟩
  | _, .branch _ _ r, ⟨true :: p, h⟩ =>
    r.branchAt ⟨p, (right_mem_branchAddresses ..).mp h⟩

section
variable (B : TriTable K q i j) (l : TrivalentTree K d i) (r : TrivalentTree K d j)

@[simp] theorem branchAt_rootRole :
    (branch B l r).branchAt (rootRole B l r) = ⟨q, i, j, B, l, r⟩ := rfl

@[simp] theorem branchAt_leftRole (v : l.Role) :
    (branch B l r).branchAt (leftRole B l r v) = l.branchAt v := rfl

@[simp] theorem branchAt_rightRole (v : r.Role) :
    (branch B l r).branchAt (rightRole B l r v) = r.branchAt v := rfl

end

/-- A uniform bound on the tree dimensions applies to the output at every role. -/
theorem branchAt_q_le (t : TrivalentTree K d q) {m : ℕ} (h : t.Bounded m)
    (v : t.Role) : (t.branchAt v).q ≤ m := by
  induction t with
  | port => exact False.elim (Finset.notMem_empty _ v.property)
  | branch B l r hl hr =>
    obtain ⟨v | (v | v), rfl⟩ := (branchRoleEquiv B l r).symm.surjective v
    · cases v
      exact h.1
    · exact hl h.2.1 v
    · exact hr h.2.2 v

end PlanarPatch.TrivalentTree

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Convex.Farkas
section
namespace OAI

/-!
# Finite rational cone duality

A finite family of integral vectors admits a normalized nonnegative linear
functional whenever the negative normalizing vector has no positive integral
multiple in the monoid generated by the family.
-/

namespace MatrixMultiplication.AuxiliarySeparation

/-- Closed-cone separation followed by rational certificate extraction yields
a normalized nonnegative linear functional. -/
theorem exists_normalized_nonneg_linear_of_no_nat_certificate_of_isClosed
    {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℤ) (u : J → ℤ)
    (hclosed : IsClosed (PointedCone.hull ℝ
      (Set.range (fun i j ↦ (A i j : ℝ))) : Set (J → ℝ)))
    (hno : ¬ ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℤ) * A i j = -(D : ℤ) * u j) :
    ∃ L : (J → ℝ) →ₗ[ℝ] ℝ,
      L (fun j ↦ (u j : ℝ)) = 1 ∧
      ∀ i, 0 ≤ L (fun j ↦ (A i j : ℝ)) := by
  classical
  let C : ProperCone ℝ (J → ℝ) :=
    { toSubmodule := PointedCone.hull ℝ (Set.range (fun i j ↦ (A i j : ℝ)))
      isClosed' := hclosed }
  have houtside : -(fun j ↦ (u j : ℝ)) ∉ C := by
    intro hmem
    obtain ⟨x, hx⟩ :=
      (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).1 hmem
    have hreal : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
        ∀ j, ∑ i, x i * (A i j : ℝ) = ((-u j : ℤ) : ℝ) := by
      refine ⟨fun i ↦ (x i : ℝ), fun i ↦ (x i).property, fun j ↦ ?_⟩
      have hj := congrFun hx j
      simpa only [Finset.sum_apply, Pi.smul_apply, ← Nonneg.coe_smul,
        smul_eq_mul, Pi.neg_apply, Int.cast_neg] using hj
    obtain ⟨D, hD, c, hc⟩ :=
      exists_nat_scaled_int_solution_of_nonneg_real A (fun j ↦ -u j) hreal
    exact hno ⟨D, hD, c, fun j ↦ by simpa only [mul_neg, neg_mul] using hc j⟩
  obtain ⟨f, hf, hfu⟩ := C.hyperplane_separation_point houtside
  have hpos : 0 < f (fun j ↦ (u j : ℝ)) := by
    simpa only [map_neg, neg_neg, neg_lt_zero] using hfu
  refine ⟨(f (fun j ↦ (u j : ℝ)))⁻¹ • f.toLinearMap, ?_, fun i ↦ ?_⟩
  · simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]
    exact inv_mul_cancel₀ hpos.ne'
  · change 0 ≤ (f (fun j ↦ (u j : ℝ)))⁻¹ * f (fun j ↦ (A i j : ℝ))
    exact mul_nonneg (inv_nonneg.mpr hpos.le)
      (hf _ (PointedCone.subset_hull (Set.mem_range_self i)))

/-- A finite integral cone either contains a positive integer multiple of the
negative normalizing vector, or admits a linear functional which is
nonnegative on the generators and takes value one on that vector. -/
theorem exists_normalized_nonneg_linear_of_no_nat_certificate
    {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℤ) (u : J → ℤ)
    (hno : ¬ ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℤ) * A i j = -(D : ℤ) * u j) :
    ∃ L : (J → ℝ) →ₗ[ℝ] ℝ,
      L (fun j ↦ (u j : ℝ)) = 1 ∧
      ∀ i, 0 ≤ L (fun j ↦ (A i j : ℝ)) :=
  exists_normalized_nonneg_linear_of_no_nat_certificate_of_isClosed A u
    (isClosed_pointedCone_hull_range _) hno

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

-- MODULE OAI.LinearAlgebra.MatrixMultiplication.ComplexArithmetic.Programs
section
namespace OAI

/-! Complex arithmetic programs and asymptotic matrix multiplication costs. -/

noncomputable section

namespace MatrixMultiplication.Foundation.Arithmetic

namespace Gate

variable {Input R S : Type*}

def mapRegister (f : R → S) : Gate Input R → Gate Input S
  | .constant z => .constant z
  | .input i => .input i
  | .add i j => .add (f i) (f j)
  | .sub i j => .sub (f i) (f j)
  | .mul i j => .mul (f i) (f j)

theorem eval_mapRegister (g : Gate Input R) (f : R → S)
    (inputs : Input → ℂ) (registers : S → ℂ) :
    (g.mapRegister f).eval inputs registers = g.eval inputs (fun i => registers (f i)) := by
  cases g <;> rfl

@[simp] theorem cost_mapRegister (g : Gate Input R) (f : R → S) :
    (g.mapRegister f).cost = g.cost := by
  cases g <;> rfl

end Gate

namespace Program

variable {Input : Type*}

def oldIndex (r s : ℕ) (i : Fin r) : Fin (r + s) := ⟨s + i.val, by omega⟩

def newIndex (r s : ℕ) (i : Fin s) : Fin (r + s) := ⟨i.val, by omega⟩

@[simp] theorem oldIndex_zero (r : ℕ) (i : Fin r) : oldIndex r 0 i = i := by
  apply Fin.ext
  simp [oldIndex]

@[simp] theorem oldIndex_succ (r s : ℕ) (i : Fin r) :
    oldIndex r (s + 1) i = (oldIndex r s i).succ := by
  apply Fin.ext
  simp only [oldIndex, Fin.val_succ]
  omega

@[simp] theorem newIndex_zero (r s : ℕ) : newIndex r (s + 1) 0 = 0 := by
  apply Fin.ext
  rfl

@[simp] theorem newIndex_succ (r s : ℕ) (i : Fin s) :
    newIndex r (s + 1) i.succ = (newIndex r s i).succ := by
  apply Fin.ext
  rfl

def append {r : ℕ} (p : Program Input r) : {s : ℕ} → Program Input s → Program Input (r + s)
  | 0, .nil => p
  | s + 1, .step q g => (p.append q).step (g.mapRegister (newIndex r s))

theorem eval_append_new {r s : ℕ} (p : Program Input r) (q : Program Input s)
    (inputs : Input → ℂ) :
    ∀ i : Fin s, (p.append q).eval inputs (newIndex r s i) = q.eval inputs i := by
  induction q with
  | nil => intro i; exact Fin.elim0 i
  | @step s q g ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [append, newIndex_zero, eval_step_zero, Gate.eval_mapRegister]
      rw [funext ih]
    · simpa only [append, newIndex_succ, eval_step_succ] using ih j

theorem eval_append_old {r s : ℕ} (p : Program Input r) (q : Program Input s)
    (inputs : Input → ℂ) :
    ∀ i : Fin r, (p.append q).eval inputs (oldIndex r s i) = p.eval inputs i := by
  induction q with
  | nil => intro i; simp [append]
  | @step s q g ih =>
    intro i
    simpa only [append, oldIndex_succ, eval_step_succ] using ih i

@[simp] theorem cost_append {r s : ℕ} (p : Program Input r) (q : Program Input s) :
    (p.append q).cost = p.cost + q.cost := by
  induction q with
  | nil => simp [append, cost]
  | @step s q g ih => simp [append, ih, Nat.add_assoc]

end Program

inductive Expression (Input : Type*) where
  | constant : ℂ → Expression Input
  | input : Input → Expression Input
  | add : Expression Input → Expression Input → Expression Input
  | sub : Expression Input → Expression Input → Expression Input
  | mul : Expression Input → Expression Input → Expression Input

namespace Expression

variable {Input : Type*}

def eval (inputs : Input → ℂ) : Expression Input → ℂ
  | .constant z => z
  | .input i => inputs i
  | .add e f => e.eval inputs + f.eval inputs
  | .sub e f => e.eval inputs - f.eval inputs
  | .mul e f => e.eval inputs * f.eval inputs

def cost : Expression Input → ℕ
  | .constant _ => 0
  | .input _ => 0
  | .add e f => e.cost + f.cost + 1
  | .sub e f => e.cost + f.cost + 1
  | .mul e f => e.cost + f.cost + 1

structure Compiled (e : Expression Input) where
  registers : ℕ
  program : Program Input registers
  output : Fin registers
  correct : ∀ inputs, program.eval inputs output = e.eval inputs
  cost_eq : program.cost = e.cost

def compile : (e : Expression Input) → Compiled e
  | .constant z =>
    { registers := 1
      program := Program.nil.step (.constant z)
      output := 0
      correct := fun _ => rfl
      cost_eq := rfl }
  | .input i =>
    { registers := 1
      program := Program.nil.step (.input i)
      output := 0
      correct := fun _ => rfl
      cost_eq := rfl }
  | .add e f =>
    let p := compile e
    let q := compile f
    { registers := p.registers + q.registers + 1
      program := (p.program.append q.program).step
        (.add (Program.oldIndex _ _ p.output) (Program.newIndex _ _ q.output))
      output := 0
      correct := by
        intro inputs
        simp only [Program.eval_step_zero, Gate.eval, Program.eval_append_old,
          Program.eval_append_new, p.correct, q.correct, eval]
      cost_eq := by
        simp only [Program.cost_step, Program.cost_append, Gate.cost, p.cost_eq, q.cost_eq, cost] }
  | .sub e f =>
    let p := compile e
    let q := compile f
    { registers := p.registers + q.registers + 1
      program := (p.program.append q.program).step
        (.sub (Program.oldIndex _ _ p.output) (Program.newIndex _ _ q.output))
      output := 0
      correct := by
        intro inputs
        simp only [Program.eval_step_zero, Gate.eval, Program.eval_append_old,
          Program.eval_append_new, p.correct, q.correct, eval]
      cost_eq := by
        simp only [Program.cost_step, Program.cost_append, Gate.cost, p.cost_eq, q.cost_eq, cost] }
  | .mul e f =>
    let p := compile e
    let q := compile f
    { registers := p.registers + q.registers + 1
      program := (p.program.append q.program).step
        (.mul (Program.oldIndex _ _ p.output) (Program.newIndex _ _ q.output))
      output := 0
      correct := by
        intro inputs
        simp only [Program.eval_step_zero, Gate.eval, Program.eval_append_old,
          Program.eval_append_new, p.correct, q.correct, eval]
      cost_eq := by
        simp only [Program.cost_step, Program.cost_append, Gate.cost, p.cost_eq, q.cost_eq, cost] }

end Expression
end MatrixMultiplication.Foundation.Arithmetic

end

end OAI
end

-- MODULE OAI.LinearAlgebra.MatrixMultiplication.Tensor.ComplexMatrixTensor
section
namespace OAI

/-! Finite coefficient tensors and their algebraic transformations. -/

open scoped BigOperators

namespace MatrixMultiplication.Foundation
namespace Tensor

variable {K A B C D E F : Type*} [CommSemiring K]

def matrixCoefficients (A B C : Type*) [DecidableEq A] [DecidableEq B] [DecidableEq C] :
    Tensor K (A × B) (B × C) (C × A) :=
  fun x y z => if x.2 = y.1 ∧ y.2 = z.1 ∧ z.2 = x.1 then 1 else 0

theorem matrixMultiplication_eq_matrixCoefficients (a b c : ℕ) :
    matrixMultiplication a b c = matrixCoefficients (K := ℂ) (Fin a) (Fin b) (Fin c) := rfl

theorem contract_matrixCoefficients [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (left : A × B → K) (right : B × C → K) (i : A) (k : C) :
    contract (matrixCoefficients A B C) left right (k, i) =
      ∑ j, left (i, j) * right (j, k) := by
  simp [contract, matrixCoefficients, Fintype.sum_prod_type, ite_and, ite_mul]

theorem matrixCoefficients_product [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [DecidableEq D] [DecidableEq E] [DecidableEq F]
    (x : (A × D) × (B × E)) (y : (B × E) × (C × F)) (z : (C × F) × (A × D)) :
    product (matrixCoefficients (K := K) A B C) (matrixCoefficients D E F)
      ((x.1.1, x.2.1), (x.1.2, x.2.2))
      ((y.1.1, y.2.1), (y.1.2, y.2.2))
      ((z.1.1, z.2.1), (z.1.2, z.2.2)) =
      matrixCoefficients (A × D) (B × E) (C × F) x y z := by
  simp only [product, matrixCoefficients, Prod.ext_iff]
  split_ifs <;> simp_all

theorem matrixCoefficients_cyclic [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (x : B × C) (y : C × A) (z : A × B) :
    matrixCoefficients (K := K) A B C z x y = matrixCoefficients B C A x y z := by
  have h : (z.2 = x.1 ∧ x.2 = y.1 ∧ y.2 = z.1) ↔
      (x.2 = y.1 ∧ y.2 = z.1 ∧ z.2 = x.1) :=
    ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩
  simp only [matrixCoefficients, h]

theorem matrixCoefficients_rank_of_product [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [DecidableEq D] [DecidableEq E] [DecidableEq F] {r : ℕ}
    (hproduct : RankAtMost (product (matrixCoefficients (K := K) A B C)
      (matrixCoefficients D E F)) r) :
    RankAtMost (matrixCoefficients (K := K) (A × D) (B × E) (C × F)) r := by
  have h := hproduct.pullback
    (fun x : (A × D) × (B × E) => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
    (fun y : (B × E) × (C × F) => ((y.1.1, y.2.1), (y.1.2, y.2.2)))
    (fun z : (C × F) × (A × D) => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
  have heq : pullback
      (fun x : (A × D) × (B × E) => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
      (fun y : (B × E) × (C × F) => ((y.1.1, y.2.1), (y.1.2, y.2.2)))
      (fun z : (C × F) × (A × D) => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
      (product (matrixCoefficients (K := K) A B C) (matrixCoefficients D E F)) =
      matrixCoefficients (K := K) (A × D) (B × E) (C × F) := by
    funext x y z
    exact matrixCoefficients_product x y z
  rw [heq] at h
  exact h

theorem matrixCoefficients_product_rank [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [DecidableEq D] [DecidableEq E] [DecidableEq F] {r s : ℕ}
    (hT : RankAtMost (matrixCoefficients (K := K) A B C) r)
    (hS : RankAtMost (matrixCoefficients (K := K) D E F) s) :
    RankAtMost (matrixCoefficients (K := K) (A × D) (B × E) (C × F)) (r * s) :=
  matrixCoefficients_rank_of_product (hT.product hS)

theorem matrixCoefficients_batch_rank [DecidableEq A] [DecidableEq B] [Fintype B]
    {R k r batches : ℕ}
    (houter : RankAtMost (matrixCoefficients (K := K) A A A) R)
    (hbatch : RankAtMost (directSum (fun _ : Fin k => matrixCoefficients (K := K) B B B)) r)
    (hfit : R ≤ batches * k) :
    RankAtMost (matrixCoefficients (K := K) (A × B) (A × B) (A × B)) (batches * r) :=
  matrixCoefficients_rank_of_product (houter.batch_product hbatch hfit)

theorem matrixCoefficients_power [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (n : ℕ) (x : (Fin n → A) × (Fin n → B))
    (y : (Fin n → B) × (Fin n → C)) (z : (Fin n → C) × (Fin n → A)) :
    Tensor.power (matrixCoefficients (K := K) A B C) n
      (fun i => (x.1 i, x.2 i)) (fun i => (y.1 i, y.2 i)) (fun i => (z.1 i, z.2 i)) =
      matrixCoefficients (Fin n → A) (Fin n → B) (Fin n → C) x y z := by
  simp only [Tensor.power, matrixCoefficients, Fintype.prod_boole, forall_and, ← funext_iff]

theorem matrixCoefficients_cyclic_rank [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {r : ℕ} (h : RankAtMost (matrixCoefficients (K := K) A B C) r) :
    RankAtMost (matrixCoefficients (K := K) B C A) r := by
  rcases h with ⟨a, b, c, heq⟩
  refine ⟨b, c, a, ?_⟩
  funext x y z
  rw [← matrixCoefficients_cyclic (K := K) x y z]
  rw [congrFun (congrFun (congrFun heq z) x) y]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [rankOne]
  ring

end Tensor
end MatrixMultiplication.Foundation

end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.IndependentSetIncidence
section
/-! # Incidence subdivision and the signed projection to independent sets

The left vertices are the original vertices and the right vertices are the
original edges. Summing a right vertex of weights (1,-1) enforces coverage
by an endpoint. Complementing the original bits turns a vertex cover into an
independent set.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetGraph

open scoped Classical BigOperators

variable {m n : ℕ} {R : Type*} [CommRing R]

/-- Bipartite incidence after subdividing every edge once. -/
def incidence (l r : Fin n → Fin m) (i : Fin m) (e : Fin n) : Prop := l e = i ∨ r e = i

private def edgeTerm (a b c : Bool) : R :=
  if c then (if a || b then 0 else -1) else 1

private theorem sum_edgeTerm (a b : Bool) :
    (∑ c, edgeTerm (R := R) a b c) = if a || b then 1 else 0 := by
  cases a <;> cases b <;> simp [edgeTerm]

private theorem incidenceTerm (l r : Fin n → Fin m) (a : Fin m → Bool) (c : Fin n → Bool) :
    (if IndependentSetGrid.Independent (incidence l r) (a,c) then
      ∏ j, (if c j then (-1:R) else 1) else 0) = ∏ e, edgeTerm (a (l e)) (a (r e)) (c e) := by
  have term (j) : edgeTerm (a (l j)) (a (r j)) (c j) =
      (if c j then (-1:R) else 1) *
        (if c j = true → a (l j) = false ∧ a (r j) = false then 1 else 0) := by
    cases ha : a (l j) <;> cases hb : a (r j) <;> cases hc : c j <;> simp_all [edgeTerm]
  simp_rw [term, Finset.prod_mul_distrib, Fintype.prod_boole]
  have iffcond : IndependentSetGrid.Independent (incidence l r) (a,c) ↔
      ∀ i, c i = true → a (l i) = false ∧ a (r i) = false := by
    constructor
    · intro h e he
      constructor
      · cases ha : a (l e)
        · rfl
        · exact False.elim (h _ _ (Or.inl rfl) ha he)
      · cases ha : a (r e)
        · rfl
        · exact False.elim (h _ _ (Or.inr rfl) ha he)
    · intro h i e hi ha he
      rcases hi with hli | hri
      · exact Bool.noConfusion ((hli ▸ (h e he).1).symm.trans ha)
      · exact Bool.noConfusion ((hri ▸ (h e he).2).symm.trans ha)
  rw [iffcond]
  split <;> simp

/-- The unsigned endpoint bits on the subdivided graph have the two weights
interchanged. The internal edge vertices have weights (1,-1). -/
theorem generatingSum_incidence (l r : Fin n → Fin m) (w : Fin m → Bool → R) :
    IndependentSetGrid.generatingSum (incidence l r) (fun i b => w i (!b))
      (fun _ b => if b then -1 else 1) = weightedSum l r w := by
  classical
  unfold IndependentSetGrid.generatingSum weightedSum
  rw [Fintype.sum_prod_type]
  let e : (Fin m → Bool) ≃ (Fin m → Bool) := Equiv.piCongrRight (fun _ => Equiv.boolNot)
  have heq : (fun a b : Fin m => Classical.propDecidable (a = b)) = instDecidableEqFin m :=
    Subsingleton.elim _ _
  rw [heq]
  apply Fintype.sum_equiv e
  intro a
  let W := ∏ i, w i (!(a i))
  have row (c : Fin n → Bool) :
      (if IndependentSetGrid.Independent (incidence l r) (a,c) then
        W * ∏ j, (if c j then (-1:R) else 1) else 0) =
        W * ∏ i, edgeTerm (a (l i)) (a (r i)) (c i) := by
    rw [← incidenceTerm l r]
    split <;> simp
  change (∑ c : Fin n → Bool, if IndependentSetGrid.Independent (incidence l r) (a,c) then
    W * ∏ j, (if c j then (-1:R) else 1) else 0) = _
  simp_rw [row, ← Finset.mul_sum, ← Fintype.prod_sum, sum_edgeTerm, Fintype.prod_boole]
  have hgood : (∀ i, (a (l i) || a (r i)) = true) ↔ independent l r (e a) := by
    simp only [independent]
    change _ ↔ ∀ i, (!a (l i)) = true → (!a (r i)) ≠ true
    constructor
    · intro h i
      have hi := h i
      cases hl : a (l i) <;> cases hr : a (r i) <;> simp_all
    · intro h i
      have hi := h i
      cases hl : a (l i) <;> cases hr : a (r i) <;> simp_all
  by_cases hh : independent l r (e a)
  · simp [hgood.mpr hh, hh, W, e]
  · have hbad := fun hc => hh (hgood.mp hc)
    simp only [ite_eq_right_of_eq_false _ _ (eq_false hbad), mul_zero, ite_eq_right_of_eq_false _ _ (eq_false hh)]


variable {V E : Type*} [Fintype V] [Fintype E]

def endpoint (l : E → V) (j : Fin (Fintype.card E)) : Fin (Fintype.card V) :=
  Fintype.equivFin V (l ((Fintype.equivFin E).symm j))

/-- Incidence graph numbered on finite ordinals. -/
def numberedIncidence (l r : E → V) := incidence (endpoint l) (endpoint r)

/-- The old vertex bit is complemented. The subdividing vertices have weights (1,-1). -/
def numberedProjection :
    ((Fin (Fintype.card V) ⊕ Fin (Fintype.card E)) × Bool) → ProjectionAtom R (V × Bool)
  | (.inl i, b) => .inl ((Fintype.equivFin V).symm i, !b)
  | (.inr _, b) => .inr (if b then -1 else 1)

private theorem weightedSum_endpoint (l r : E → V) (w : V → Bool → R) :
    weightedSum (endpoint l) (endpoint r) (fun i => w ((Fintype.equivFin V).symm i)) =
      weightedSum l r w := by
  classical
  let e := Fintype.equivFin V
  let a : (Fin (Fintype.card V) → Bool) ≃ (V → Bool) :=
    e.symm.arrowCongr (Equiv.refl Bool)
  unfold weightedSum
  have hfin : (fun i j : Fin (Fintype.card V) => Classical.propDecidable (i = j)) =
      instDecidableEqFin (Fintype.card V) := Subsingleton.elim _ _
  rw [hfin]
  apply Fintype.sum_equiv a
  intro x
  have hc : independent (endpoint l) (endpoint r) x ↔ independent l r (a x) := by
    change (∀ j, x (e (l ((Fintype.equivFin E).symm j))) = true →
      x (e (r ((Fintype.equivFin E).symm j))) ≠ true) ↔
      (∀ j, x (e (l j)) = true → x (e (r j)) ≠ true)
    constructor
    · intro h j
      simpa using h (Fintype.equivFin E j)
    · intro h j
      exact h ((Fintype.equivFin E).symm j)
  rw [hc]
  split
  · apply Fintype.prod_equiv e.symm
    intro i
    change w (e.symm i) (x i) = w (e.symm i) (x (e (e.symm i)))
    rw [e.apply_symm_apply]
  · rfl

theorem project_numbered_polynomial (l r : E → V) :
    project (numberedProjection (R := R) (V := V) (E := E))
      (IndependentSetGrid.polynomial (numberedIncidence l r)) = polynomial R l r := by
  classical
  have map_eq : ∀ (p : (Fin (Fintype.card V) ⊕ Fin (Fintype.card E)) × Bool →
      ProjectionAtom R (V × Bool)), project p (IndependentSetGrid.polynomial (numberedIncidence l r)) =
      IndependentSetGrid.generatingSum (numberedIncidence l r)
        (fun i b => atomPolynomial (p (.inl i,b))) (fun j b => atomPolynomial (p (.inr j,b))) := by
    intros
    simp [project, IndependentSetGrid.polynomial, IndependentSetGrid.generatingSum,
      map_sum, apply_ite, map_prod]
  rw [map_eq]
  convert (generatingSum_incidence (endpoint l) (endpoint r)
    (fun i b => MvPolynomial.X ((Fintype.equivFin V).symm i,b) :
      Fin (Fintype.card V) → Bool → MvPolynomial (V × Bool) R)).trans
    (weightedSum_endpoint l r (fun i b => MvPolynomial.X (i,b))) using 1
  · apply congrArg
    funext j b
    cases b <;> simp [numberedProjection, atomPolynomial]
  · rfl

theorem row_degree_le (l r : E → V) (D : ℕ)
    (hdegree : ∀ v, Fintype.card {e // l e = v ∨ r e = v} ≤ D) (i : Fin (Fintype.card V)) :
    Fintype.card {j // numberedIncidence l r i j} ≤ D := by
  let f : {j // numberedIncidence l r i j} →
      {e // l e = (Fintype.equivFin V).symm i ∨ r e = (Fintype.equivFin V).symm i} :=
    fun j => ⟨(Fintype.equivFin E).symm j, j.property.imp
      (fun h => (Fintype.equivFin V).eq_symm_apply.mpr h)
      (fun h => (Fintype.equivFin V).eq_symm_apply.mpr h)⟩
  exact (Fintype.card_le_of_injective f (fun _ _ h =>
    Subtype.ext ((Fintype.equivFin E).symm.injective (congrArg Subtype.val h)))).trans (hdegree _)

theorem column_degree_le (l r : E → V) (j : Fin (Fintype.card E)) :
    Fintype.card {i // numberedIncidence l r i j} ≤ 2 := by
  classical
  let f (i : {i // numberedIncidence l r i j}) : Bool := decide (endpoint l j = i.1)
  have hinj : Function.Injective f := by
    intro a b h
    change decide (endpoint l j = a.1) = decide (endpoint l j = b.1) at h
    have he : endpoint l j = a.1 ↔ endpoint l j = b.1 := by simpa using h
    have ha := a.property
    have hb := b.property
    change endpoint l j = a.1 ∨ endpoint r j = a.1 at ha
    change endpoint l j = b.1 ∨ endpoint r j = b.1 at hb
    apply Subtype.ext
    by_cases hla : endpoint l j = a.1
    · exact hla.symm.trans (he.mp hla)
    · exact (ha.resolve_left hla).symm.trans (hb.resolve_left (hla ∘ he.mpr))
  simpa using Fintype.card_le_of_injective f hinj

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.IndependentSetPadding
section
/-! # Padding a bipartite independent-set polynomial with isolated rows

Specializing the two variables of each new row to its empty- and occupied-state
weights, one and zero, recovers the polynomial on the original graph.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
section

namespace IndependentSetGraph

/-- Successive variable-or-constant substitutions form one projection over the same semiring. -/
theorem project_comp {R σ τ υ : Type*} [CommSemiring R]
    (p : σ → ProjectionAtom R τ) (q : τ → ProjectionAtom R υ) (f : MvPolynomial σ R) :
    project q (project p f) = project (fun x => (p x).elim q Sum.inr) f := by
  unfold project
  rw [MvPolynomial.comp_aeval_apply]
  congr 1
  ext x
  cases h : p x <;> simp [atomPolynomial, h]

end IndependentSetGraph

namespace IndependentSetGrid

open IndependentSetGraph
open scoped Classical BigOperators

variable {m n : ℕ} {R : Type*} [CommSemiring R]

/-- Place all old rows first and add isolated rows at the end. -/
def padded (E : Fin m → Fin n → Prop) (t : ℕ) : Fin (m+t) → Fin n → Prop :=
  Fin.append E (fun _ _ => False)

/-- Force each isolated padding vertex to be unoccupied. -/
def paddingProjection (m n t : ℕ) : ((Fin (m+t) ⊕ Fin n) × Bool) →
    ProjectionAtom R ((Fin m ⊕ Fin n) × Bool)
  | (.inl i, b) => Fin.append (fun j => Sum.inl (.inl j, b))
      (fun _ => Sum.inr (if b then 0 else 1)) i
  | (.inr j, b) => Sum.inl (.inr j, b)

/-- Ignoring the extra bits gives exactly the original edge conditions. -/
theorem independent_padded_iff (E : Fin m → Fin n → Prop) (t : ℕ) (b : Bits (m+t) n) :
    Independent (padded E t) b ↔ Independent E (b.1 ∘ Fin.castAdd t, b.2) := by
  constructor
  · intro h i j hij
    exact h (i.castAdd t) j (by simpa [padded] using hij)
  · intro h i
    induction i using Fin.addCases with
    | left i => simpa [padded] using h i
    | right i => simp [padded]

private def extendBits (t : ℕ) (b : Bits m n) : Bits (m+t) n :=
  (Fin.append b.1 (fun _ => false), b.2)

/-- In the weighted sum, the new rows contribute a single all-false assignment. -/
theorem generatingSum_padded (E : Fin m → Fin n → Prop) (t : ℕ)
    (row : Fin m → Bool → R) (col : Fin n → Bool → R) :
    generatingSum (padded E t) (Fin.append row (fun _ b => if b then 0 else 1)) col =
      generatingSum E row col := by
  classical
  symm
  unfold generatingSum
  apply Fintype.sum_of_injective (extendBits t)
  · intro b b' h
    apply Prod.ext
    · funext i
      simpa [extendBits] using congrArg (fun z : Bits (m+t) n => z.1 (i.castAdd t)) h
    · exact congrArg (fun z : Bits (m+t) n => z.2) h
  · intro b hb
    have hbad : ∃ i : Fin t, b.1 (i.natAdd m) = true := by
      by_contra! h
      apply hb
      refine ⟨(b.1 ∘ Fin.castAdd t, b.2), Prod.ext ?_ rfl⟩
      funext i
      induction i using Fin.addCases with
      | left i => simp [extendBits]
      | right i => simpa [extendBits] using (Bool.eq_false_iff.mpr (h i)).symm
    obtain ⟨i, hi⟩ := hbad
    have hprod : (∏ j : Fin (m+t), (Fin.append row (fun _ b => if b then 0 else 1)) j (b.1 j)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ (i.natAdd m))
      simp [hi]
    simp [hprod]
  · intro b
    rw [independent_padded_iff, Fin.prod_univ_add]
    have hr : (extendBits t b).1 ∘ Fin.castAdd t = b.1 := by ext i; simp [extendBits]
    rw [hr]
    simp [extendBits]

/-- Projection from the padded polynomial to the original one, keeping both weights
of every original vertex. -/
theorem project_padded_polynomial (E : Fin m → Fin n → Prop) (t : ℕ) :
    project (paddingProjection (R := R) m n t) (polynomial (padded E t)) = polynomial E := by
  classical
  unfold project polynomial
  simp only [generatingSum, map_sum, apply_ite, map_prod, map_mul, map_zero, MvPolynomial.aeval_X]
  convert! generatingSum_padded E t (fun i b => MvPolynomial.X (R := R) (Sum.inl i, b))
    (fun j b => MvPolynomial.X (Sum.inr j, b)) using 1
  unfold generatingSum
  apply Finset.sum_congr rfl
  intro b _
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  induction i using Fin.addCases with
  | left i => simp [paddingProjection, atomPolynomial]
  | right i => cases b.1 (i.natAdd m) <;> simp [paddingProjection, atomPolynomial]

/-- Every term of the grid polynomial contains one variable per row and column. -/
theorem polynomial_isHomogeneous (E : Fin m → Fin n → Prop) :
    (polynomial (R := R) E).IsHomogeneous (m+n) := by
  unfold polynomial generatingSum
  apply MvPolynomial.IsHomogeneous.sum
  intro b _
  split
  · apply MvPolynomial.IsHomogeneous.mul
    · simpa using MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ : Fin m => 1)
        (fun i _ => MvPolynomial.isHomogeneous_X (R := R) (Sum.inl i, b.1 i))
    · simpa using MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ : Fin n => 1)
        (fun j _ => MvPolynomial.isHomogeneous_X (R := R) (Sum.inr j, b.2 j))
  · exact MvPolynomial.isHomogeneous_zero _ _ _

/-- Setting all occupied weights to zero and unoccupied weights to one leaves
only the empty independent set. -/
theorem polynomial_eval_empty (E : Fin m → Fin n → Prop) :
    MvPolynomial.eval (fun x : (Fin m ⊕ Fin n) × Bool => if x.2 then (0 : R) else 1)
      (polynomial E) = 1 := by
  classical
  let empty : Bits m n := (fun _ => false, fun _ => false)
  have hempty : Independent E empty := by simp [Independent, empty]
  unfold polynomial generatingSum
  simp only [map_sum, apply_ite, map_mul, map_prod, MvPolynomial.eval_X, map_zero]
  rw [Finset.sum_eq_single empty]
  · simp [hempty, empty]
  · intro b _ hne
    by_cases hr : ∀ i, b.1 i = false
    · have hc : ∃ j, b.2 j = true := by
        by_contra! h
        exact hne (Prod.ext (funext hr) (funext fun j => Bool.eq_false_iff.mpr (h j)))
      obtain ⟨j, hj⟩ := hc
      have hz : (∏ k, (if b.2 k then (0 : R) else 1)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        simp [hj]
      simp [hz]
    · obtain ⟨i, hi⟩ := not_forall.mp hr
      have hz : (∏ k, (if b.1 k then (0 : R) else 1)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [Bool.eq_true_of_not_eq_false hi]
      simp [hz]
  · simp

/-- The grid polynomial over a nontrivial coefficient semiring has total degree
equal to the number of vertices, including any isolated rows. -/
theorem polynomial_totalDegree [Nontrivial R] (E : Fin m → Fin n → Prop) :
    (polynomial (R := R) E).totalDegree = m+n := by
  apply (polynomial_isHomogeneous E).totalDegree
  intro hz
  simpa [hz] using (polynomial_eval_empty (R := R) E)

end IndependentSetGrid
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

-- MODULE OAI.LinearAlgebra.SpectralBooks.NatSpectralExponent
section
/-! # Natural diagonal evaluations

Monotonicity on positive integer diagonals and multiplicativity force their
evaluation to be a single power, determined by the binary diagonal.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Real
open scoped NNReal

variable {A : Type*} [Semiring A] (v : A →* ℝ≥0)
  (hmono : ∀ {a b : ℕ}, 0 < a → a ≤ b → v (a : A) ≤ v (b : A))

include hmono in
theorem spectral_natCast_one_le (n : ℕ) (hn : 0 < n) : 1 ≤ v (n : A) := by
  simpa using hmono (a := 1) (b := n) (by decide) hn

include hmono in
/-- Positive integer diagonals have a nonnegative logarithmic price. -/
theorem spectral_natCast_logb_nonneg (n : ℕ) (hn : 0 < n) : 0 ≤ logb 2 (v (n : A)) :=
  logb_nonneg (by norm_num) (by exact_mod_cast spectral_natCast_one_le v hmono n hn)

include hmono in
private theorem spectral_natCast_logb_mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    logb 2 (v (a : A)) ≤ logb 2 (v (b : A)) :=
  logb_le_logb_of_le (by norm_num)
    (by exact_mod_cast zero_lt_one.trans_le (spectral_natCast_one_le v hmono a ha))
    (by exact_mod_cast hmono ha hab)

include hmono in
/-- The logarithmic price of the `n`-diagonal is the binary price times
`log₂ n`. -/
theorem spectral_natCast_logb (n : ℕ) (hn : 0 < n) :
    logb 2 (v (n : A)) = logb 2 (v (2 : A)) * logb 2 n := by
  refine dimension_price_eq_logb (p := fun i => logb 2 (v (i : A)))
    (fun _ _ => spectral_natCast_logb_mono v hmono) (by simp) ?_ hn
  intro i j hi hj
  have hpos {k : ℕ} (hk : 0 < k) : (v (k : A) : ℝ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (spectral_natCast_one_le v hmono k hk)).ne'
  rw [Nat.cast_mul, map_mul, NNReal.coe_mul, logb_mul (hpos hi) (hpos hj)]

include hmono in
/-- The diagonal exponent is `log₂(v 2)` over every semiring carrying a
monotone multiplicative evaluation on positive integer diagonals. -/
theorem spectral_natCast_eq_rpow (n : ℕ) (hn : 0 < n) :
    v (n : A) = (n : ℝ≥0) ^ logb 2 (v (2 : A)) := by
  apply NNReal.eq
  rw [NNReal.coe_rpow, NNReal.coe_natCast]
  have hv : 0 < (v (n : A) : ℝ) := by
    exact_mod_cast zero_lt_one.trans_le (spectral_natCast_one_le v hmono n hn)
  apply (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)).injOn
      (show 0 < (v (n : A) : ℝ) from hv) (Real.rpow_pos_of_pos (by exact_mod_cast hn : 0 < (n : ℝ)) _)
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
  exact spectral_natCast_logb v hmono n hn

end SpectralBooks
end LinearAlgebra
end OAI
end
end

