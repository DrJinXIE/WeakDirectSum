module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Source sections preserved. Import the prerequisites for this group once.
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Tactic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.SeparationQuotient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Algebra.IsSimpleRing
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.Lattice
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Probability.CDF
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib
public import OAI.Grouped.G004
public import OAI.Grouped.G013
public import OAI.Grouped.G008
public import FixedPointTheorems.BrouwerProof
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import OAI.SpectralParts.Batch01

@[expose] public section

-- PART OAI.SpectralParts.P02
section


-- MODULE OAI.Fused.B0042x1
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.SectorChord
section
/-!
# Comparing affine chords with parallel displacements

Contract one chord toward a center chosen to land its initial point at the
interior base of the other chord. At a sufficiently small scale this center
lies in the parameter domain, so Busemann convexity compares the two speeds.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set Filter
open scoped Topology

variable {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : Set E} (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1 - t) • p + t • q)) = t * dist (H p) (H q))
    (hcon : ∀ z ∈ C, ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H ((1-t) • z + t • p)) (H ((1-t) • z + t • q)) ≤ t * dist (H p) (H q))

include hseg hcon

/-- Comparing proportional chords when the chord on the left starts in the interior. -/
theorem convex_chord_dist_le {p q r s : E} (hp : p ∈ interior C)
    (hq : q ∈ C) (hr : r ∈ C) (hs : s ∈ C) {c : ℝ} (hc : 0 < c)
    (he : q - p = c • (s - r)) : dist (H p) (H q) ≤ c * dist (H r) (H s) := by
  let z (t : ℝ) := (1-t)⁻¹ • (p - t • r)
  have hcont : ContinuousAt z 0 := by dsimp [z]; fun_prop (disch := norm_num)
  have hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ C := by
    apply eventually_nhdsWithin_of_eventually_nhds
    apply hcont (mem_interior_iff_mem_nhds.1 ?_)
    simpa [z] using hp
  have ht₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  have htc : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < c :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hc)
  have ht₀ : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hz,ht₁,htc,ht₀⟩ := (hz.and (ht₁.and (htc.and ht₀))).exists
  have hbase : (1-t) • z t + t • r = p := by
    simp [z, smul_smul, sub_ne_zero.mpr ht₁.ne']
  have htI : t / c ∈ Icc 0 1 := ⟨div_nonneg ht₀.le hc.le, (div_le_one hc).2 htc.le⟩
  have htq : (t / c) • (q - p) = t • (s - r) := by
    rw [he, smul_smul, div_mul_cancel₀ _ hc.ne']
  have hend : (1-t) • z t + t • s = (1 - t/c) • p + (t/c) • q := by
    calc
      (1-t) • z t + t • s = ((1-t) • z t + t • r) + t • (s-r) := by rw [smul_sub]; abel
      _ = p + (t / c) • (q - p) := by rw [hbase, htq]
      _ = _ := by rw [smul_sub, sub_smul, one_smul]; abel
  have h := hcon (z t) hz r hr s hs t ⟨ht₀.le,ht₁.le⟩
  rw [hbase, hend, hseg p (interior_subset hp) q hq _ htI] at h
  have h' := mul_le_mul_of_nonneg_left h hc.le
  rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at h'
  apply le_of_mul_le_mul_left _ ht₀
  convert h' using 1
  ring

/-- Proportional chords with both bases in the interior have equal rescaled lengths. -/
theorem convex_chord_dist_eq {p q r s : E} (hp : p ∈ interior C)
    (hq : q ∈ C) (hr : r ∈ interior C) (hs : s ∈ C) {c : ℝ} (hc : 0 < c)
    (he : q - p = c • (s-r)) : dist (H p) (H q) = c * dist (H r) (H s) := by
  refine le_antisymm (convex_chord_dist_le H hseg hcon hp hq (interior_subset hr) hs hc he) ?_
  have he' : s - r = c⁻¹ • (q-p) := by rw [he, inv_smul_smul₀ hc.ne']
  have h := convex_chord_dist_le H hseg hcon hr hs (interior_subset hp) hq (inv_pos.mpr hc) he'
  simpa only [mul_inv_cancel_left₀ hc.ne'] using mul_le_mul_of_nonneg_left h hc.le

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SectorBoundary
section
/-!
# Extending a seminorm description from the interior

Moving both endpoints toward a fixed interior point gives interior chords.
Their image endpoints tend to the original endpoints by the constant-speed law.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Topology

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace X]

/-- An affine constant-speed map on a convex set with nonempty interior inherits
the interior seminorm distance formula on every chord of the set. -/
theorem convex_chord_dist_boundary {C : Set E} (hC : Convex ℝ C)
    (hI : (interior C).Nonempty) (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1-t) • p + t • q)) = t * dist (H p) (H q))
    (N : Seminorm ℝ E) (hN : ∀ p ∈ interior C, ∀ q ∈ interior C,
      dist (H p) (H q) = N (p-q)) :
    ∀ p ∈ C, ∀ q ∈ C, dist (H p) (H q) = N (p-q) := by
  obtain ⟨o, ho⟩ := hI
  let chord (x : E) (t : ℝ) := (1-t) • x + t • o
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have hzero : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim (x : E) (hx : x ∈ C) :
      Tendsto (fun t ↦ H (chord x t)) (𝓝[>] 0) (𝓝 (H x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h := hzero.mul_const (dist (H x) (H o))
    simp only [zero_mul] at h
    apply h.congr'
    filter_upwards [hsmall] with t ht
    exact (hseg x hx o (interior_subset ho) t ⟨ht.1.le, ht.2.le⟩).symm.trans (dist_comm _ _)
  have hint (x : E) (hx : x ∈ C) (t : ℝ) (ht : t ∈ Ioo 0 1) :
      chord x t ∈ interior C :=
    hC.openSegment_self_interior_subset_interior hx ho
      ⟨1-t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel _ _, rfl⟩
  intro p hp q hq
  have hnorm := ((tendsto_const_nhds (x := (1 : ℝ))).sub hzero).mul_const (N (p-q))
  apply tendsto_nhds_unique ((hlim p hp).dist (hlim q hq))
  simp only [sub_zero, one_mul] at hnorm
  apply hnorm.congr'
  filter_upwards [hsmall] with t ht
  rw [hN _ (hint p hp t ht) _ (hint q hq t ht)]
  simp only [chord, add_sub_add_right_eq_sub, ← smul_sub, map_smul_eq_mul,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le)]

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SectorTriangleSeminorm
section
/-!
# A seminorm from parallel chords of a convex domain

An interior neighborhood contains a homothetic copy of each finite
configuration. Proportionality for parallel chords makes the rescaled distance
independent of the copy and turns the triangle inequality into subadditivity.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set Topology

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace X]

private theorem seminorm_of_interior_chords {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (H : E → X)
    (hchord : ∀ {p q r s : E}, p ∈ U → q ∈ U → r ∈ U → s ∈ U →
      ∀ {c : ℝ}, 0 < c → q - p = c • (s - r) → dist (H p) (H q) = c * dist (H r) (H s)) :
    ∃ N : Seminorm ℝ E, ∀ p ∈ U, ∀ q ∈ U, dist (H p) (H q) = N (p - q) := by
  classical
  obtain ⟨o, ho⟩ := hne
  have shrink (v : E) : ∀ᶠ t : ℝ in 𝓝[>] 0, o + t • v ∈ U := by
    have hlim : Tendsto (fun t : ℝ ↦ o + t • v) (𝓝[>] 0) (𝓝 o) := by
      simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).smul_const v).const_add o
    exact hlim (hU.mem_nhds ho)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  choose k hk hkU using fun v ↦ (hpos.and (shrink v)).exists
  let f (v : E) := dist (H o) (H (o + k v • v)) / k v
  have rep {p q : E} (hp : p ∈ U) (hq : q ∈ U) {c : ℝ} (hc : 0 < c) (v : E)
      (he : q - p = c • v) : dist (H p) (H q) = c * f v := by
    calc
      _ = (c / k v) * dist (H o) (H (o + k v • v)) := by
        apply hchord hp hq ho (hkU v) (div_pos hc (hk v))
        rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ (hk v).ne', he]
      _ = _ := by dsimp [f]; ring
  have fzero : f 0 = 0 := by simp [f]
  have fneg (v : E) : f (-v) = f v := by
    have h := rep (hkU v) ho (hk v) (-v) (by simp)
    rw [dist_comm, rep ho (hkU v) (hk v) v (by simp)] at h
    exact (mul_left_cancel₀ (hk v).ne' h).symm
  have fpos (a : ℝ) (ha : 0 < a) (v : E) : f (a • v) = a * f v := by
    let t := k (a • v)
    have ht : 0 < t := hk _
    have h : o + t • (a • v) ∈ U := hkU _
    have hd := rep ho h ht (a • v) (by simp)
    rw [rep ho h (mul_pos ht ha) v (by rw [add_sub_cancel_left, smul_smul]), mul_assoc] at hd
    exact (mul_left_cancel₀ ht.ne' hd).symm
  have fadd (v w : E) : f (v + w) ≤ f v + f w := by
    obtain ⟨t, ht, hv, hvw⟩ := (hpos.and ((shrink v).and (shrink (v+w)))).exists
    have hd := dist_triangle (H o) (H (o+t • v)) (H (o+t • (v+w)))
    rw [rep ho hvw ht (v+w) (by simp), rep ho hv ht v (by simp),
      rep hv hvw ht w (by simp [smul_add]), ← mul_add] at hd
    exact le_of_mul_le_mul_left hd ht
  refine ⟨Seminorm.of f fadd (fun a v ↦ ?_), fun p hp q hq ↦ ?_⟩
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · have h := fpos (-a) (neg_pos.mpr ha) v
      rw [neg_smul, fneg] at h
      simpa [Real.norm_eq_abs, abs_of_neg ha] using h
    · simp [fzero]
    · rw [Real.norm_of_nonneg ha.le, fpos a ha]
  · change dist (H p) (H q) = f (p-q)
    rw [dist_comm]
    simpa using rep hq hp zero_lt_one (p-q) (by simp)

/-- A constant-speed affine parametrization of a convex domain with nonempty
interior in a Busemann convex space induces a seminorm on its difference space. -/
theorem convex_seminorm_of_affine {C : Set E} (hC : Convex ℝ C)
    (hI : (interior C).Nonempty) (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1 - t) • p + t • q)) = t * dist (H p) (H q))
    (hcon : ∀ z ∈ C, ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H ((1-t) • z + t • p)) (H ((1-t) • z + t • q)) ≤ t * dist (H p) (H q)) :
    ∃ N : Seminorm ℝ E, ∀ p ∈ C, ∀ q ∈ C, dist (H p) (H q) = N (p-q) := by
  obtain ⟨N, hN⟩ := seminorm_of_interior_chords isOpen_interior hI H
    (fun {_ _ _ _} hp hq hr hs {_} hc he ↦ convex_chord_dist_eq H hseg hcon hp (interior_subset hq)
      hr (interior_subset hs) hc he)
  exact ⟨N, convex_chord_dist_boundary hC hI H hseg N hN⟩

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SectorSeminorm
section
/-! # The seminorm on the parameter quadrant of an unbounded sector -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set

variable {X : Type*} [PseudoMetricSpace X]

/-- The distance on a Busemann convex affine sector extends to a seminorm
on the difference space of its parameters. -/
theorem quadrant_seminorm_of_affine (H : (ℝ × ℝ) → X)
    (hseg : ∀ p q : ℝ × ℝ, 0 ≤ p → 0 ≤ q → ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1 - t) • p + t • q)) = t * dist (H p) (H q))
    (hcon : ∀ z p q : ℝ × ℝ, 0 ≤ z → 0 ≤ p → 0 ≤ q → ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H ((1-t) • z + t • p)) (H ((1-t) • z + t • q)) ≤ t * dist (H p) (H q)) :
    ∃ N : Seminorm ℝ (ℝ × ℝ), ∀ p q, 0 ≤ p → 0 ≤ q → dist (H p) (H q) = N (p - q) := by
  have hC : Convex ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
    (convex_Ici _).prod (convex_Ici _)
  have hI : (interior (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))).Nonempty := by
    refine ⟨(1,1), ?_⟩
    rw [interior_prod_eq, interior_Ici]
    change 0 < (1 : ℝ) ∧ 0 < (1 : ℝ)
    norm_num
  obtain ⟨N, hN⟩ := convex_seminorm_of_affine hC hI H
    (fun p hp q hq ↦ hseg p q hp hq) (fun z hz p hp q hq ↦ hcon z p q hz hp hq)
  exact ⟨N, fun p q hp hq ↦ hN p hp q hq⟩

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Rank
section
/-! # The height and radical tests for rectangular matrix multiplication

The load at a site is the sum of its incident logarithmic wire dimensions.
This file proves the equivalence of the two numerical tests in the rectangular
rank theorem, including the cases of zero loads and saturated flattenings.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped BigOperators Topology
noncomputable section

/-- The three site loads for the cyclically ordered wires. -/
def loads (w12 w23 w31 : ℝ) : Fin 3 → ℝ := ![w31 + w12, w12 + w23, w23 + w31]

/-- Inequality (height-bound), tested at independently chosen positive heights. -/
def HeightTest (m : Fin 3 → ℝ) (L : ℝ) : Prop :=
  ∀ a : Fin 3 → ℝ, (∀ i, 0 < a i) →
    ∑ i, a i * m i ≤ L * (∑ i, Real.sqrt (1 + a i ^ 2) - 1)

/-- The flattening and radical inequalities of the rectangular rank theorem. -/
def RadicalTest (m : Fin 3 → ℝ) (L : ℝ) : Prop :=
  (∀ i, m i ≤ L) ∧ L ≤ ∑ i, Real.sqrt (L ^ 2 - m i ^ 2)

/-- The diagonal-price upper bound is positive for every triple of heights. -/
theorem heightDenom_pos (a : Fin 3 → ℝ) : 0 < ∑ i, Real.sqrt (1 + a i ^ 2) - 1 := by
  have h i : 1 ≤ Real.sqrt (1 + a i ^ 2) := by
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg (a i)])
  rw [Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

theorem HeightTest.mono {m : Fin 3 → ℝ} {L U : ℝ} (h : HeightTest m L) (hLU : L ≤ U) :
    HeightTest m U := by
  intro a ha
  exact (h a ha).trans (mul_le_mul_of_nonneg_right hLU (heightDenom_pos a).le)

private theorem le_at_right_endpoint {f g : ℝ → ℝ} {x : ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ y, x < y → f y ≤ g y) : f x ≤ g x := by
  apply le_of_tendsto_of_tendsto (b := 𝓝[>] x) hf.continuousAt.continuousWithinAt
    hg.continuousAt.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with y hy using h y hy

/-- Zero-height sites are obtained by approaching from positive heights. -/
theorem HeightTest.nonnegHeights {m : Fin 3 → ℝ} {L : ℝ} (h : HeightTest m L)
    (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ i, a i * m i ≤ L * (∑ i, Real.sqrt (1 + a i ^ 2) - 1) := by
  let f (t : ℝ) := ∑ i, (a i + t) * m i
  let g (t : ℝ) := L * (∑ i, Real.sqrt (1 + (a i + t) ^ 2) - 1)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have bound : f 0 ≤ g 0 := le_at_right_endpoint hf hg
    (fun t ht => h (fun i => a i + t) (fun i => add_pos_of_nonneg_of_pos (ha i) ht))
  simpa [f, g] using bound

theorem HeightTest.nonneg {m : Fin 3 → ℝ} {L : ℝ} (h : HeightTest m L) : 0 ≤ L := by
  have hzero := h.nonnegHeights (fun _ => 0) (fun _ => le_rfl)
  norm_num [Fin.sum_univ_three] at hzero
  linarith

/-- Sending one height to infinity gives the corresponding flattening inequality. -/
theorem HeightTest.load_le {m : Fin 3 → ℝ} {L : ℝ} (h : HeightTest m L) (i : Fin 3) :
    m i ≤ L := by
  by_contra! hsmall
  let x := (2 * L + 1) / (m i - L)
  have hx : 0 < x := div_pos (by linarith [h.nonneg]) (sub_pos.mpr hsmall)
  have hax := h.nonnegHeights (fun j => if j = i then x else 0)
    (fun j => by split <;> positivity)
  have hbound : x * m i ≤ L * (Real.sqrt (1 + x ^ 2) + 1) := by
    fin_cases i <;> simp [Fin.sum_univ_three] at hax ⊢ <;> linarith
  have hs : Real.sqrt (1 + x ^ 2) ≤ 1 + x := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith
  have hden : x * (m i - L) = 2 * L + 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hsmall.ne')
  nlinarith [mul_le_mul_of_nonneg_left hs h.nonneg]

private theorem minimizing_height {p b : ℝ} (hb : 0 ≤ b) (hbp : b < p) :
    let r := Real.sqrt (p ^ 2 - b ^ 2)
    p * Real.sqrt (1 + (b / r) ^ 2) - (b / r) * b = r := by
  dsimp only
  let r := Real.sqrt (p ^ 2 - b ^ 2)
  have hdiff : 0 < p ^ 2 - b ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hbp) (show 0 < p + b by linarith)]
  have hr : 0 < r := Real.sqrt_pos.2 hdiff
  have hrsq : r ^ 2 = p ^ 2 - b ^ 2 := Real.sq_sqrt hdiff.le
  have hs : Real.sqrt (1 + (b / r) ^ 2) = p / r := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (div_nonneg (hb.trans hbp.le) hr.le)).mpr
    field_simp
    nlinarith
  change p * Real.sqrt (1 + (b / r) ^ 2) - (b / r) * b = r
  rw [hs]
  field_simp
  nlinarith

/-- Minimize each summand after increasing the rank parameter, then let it decrease to
its original value. This also handles sites with load equal to that parameter. -/
theorem HeightTest.radicalTest {m : Fin 3 → ℝ} {L : ℝ} (h : HeightTest m L)
    (hm : ∀ i, 0 ≤ m i) : RadicalTest m L := by
  refine ⟨h.load_le, ?_⟩
  apply le_at_right_endpoint (f := id) (g := fun p => ∑ i, Real.sqrt (p ^ 2 - m i ^ 2))
    continuous_id (by fun_prop)
  intro p hp
  let a i := m i / Real.sqrt (p ^ 2 - m i ^ 2)
  have htest := (h.mono hp.le).nonnegHeights a (fun i => div_nonneg (hm i) (Real.sqrt_nonneg _))
  have hmin : ∀ i, p * Real.sqrt (1 + a i ^ 2) - a i * m i = Real.sqrt (p ^ 2 - m i ^ 2) :=
    fun i => minimizing_height (hm i) (lt_of_le_of_lt (h.load_le i) hp)
  change p ≤ _
  simp only [← hmin, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- The converse variational inequality follows from the two-dimensional Cauchy inequality. -/
theorem RadicalTest.heightTest {m : Fin 3 → ℝ} {L : ℝ} (h : RadicalTest m L)
    (hm : ∀ i, 0 ≤ m i) : HeightTest m L := by
  intro a ha
  have hL := (hm 0).trans (h.1 0)
  have hterm (i) : a i * m i + Real.sqrt (L ^ 2 - m i ^ 2) ≤
      L * Real.sqrt (1 + a i ^ 2) := by
    let r := Real.sqrt (L ^ 2 - m i ^ 2)
    have hr : r ^ 2 = L ^ 2 - m i ^ 2 := Real.sq_sqrt (by
      nlinarith [mul_nonneg (sub_nonneg.mpr (h.1 i)) (add_nonneg hL (hm i))])
    have hs : Real.sqrt (1 + a i ^ 2) ^ 2 = 1 + a i ^ 2 := Real.sq_sqrt (by positivity)
    change a i * m i + r ≤ _
    apply le_of_sq_le_sq _ (mul_nonneg hL (Real.sqrt_nonneg _))
    calc
      (a i * m i + r) ^ 2 ≤ (a i * m i + r) ^ 2 + (a i * r - m i) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = (a i ^ 2 + 1) * (m i ^ 2 + r ^ 2) := by ring
      _ = _ := by rw [hr, mul_pow, hs]; ring
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  linarith [h.2]

theorem heightTest_iff_radicalTest {m : Fin 3 → ℝ} {L : ℝ} (hm : ∀ i, 0 ≤ m i) :
    HeightTest m L ↔ RadicalTest m L := ⟨(·.radicalTest hm), (·.heightTest hm)⟩

/-- Replacing log asymptotic rank by the logarithm of a larger rank measure
preserves both inequalities. -/
theorem RadicalTest.mono {m : Fin 3 → ℝ} {L U : ℝ} (h : RadicalTest m L)
    (hm : ∀ i, 0 ≤ m i) (hLU : L ≤ U) : RadicalTest m U :=
  ((h.heightTest hm).mono hLU).radicalTest hm

/-- For three equal loads of size two the radical inequality gives the
superquadratic exponent constant. -/
theorem square_lower_bound {L : ℝ} (h : RadicalTest (fun _ => 2) L) :
    3 / Real.sqrt 2 ≤ L := by
  have hL : 2 ≤ L := h.1 0
  have hrad := h.2
  simp only [Fin.sum_univ_three] at hrad
  have hsq := Real.sq_sqrt (show 0 ≤ L ^ 2 - 2 ^ 2 by nlinarith [sq_nonneg (L - 2)])
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))).mpr
  apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  rw [mul_pow, h2]
  nlinarith [sq_le_sq' (by linarith [Real.sqrt_nonneg (L ^ 2 - 2 ^ 2)] :
    -(3 * Real.sqrt (L ^ 2 - 2 ^ 2)) ≤ L) (by linarith : L ≤ 3 * Real.sqrt (L ^ 2 - 2 ^ 2))]

theorem loads_nonneg {w12 w23 w31 : ℝ} (h12 : 0 ≤ w12) (h23 : 0 ≤ w23)
    (h31 : 0 ≤ w31) (i : Fin 3) : 0 ≤ loads w12 w23 w31 i := by
  fin_cases i <;> dsimp [loads] <;> positivity

/-- The sum of the three wire weights always passes the radical test. -/
theorem radicalTest_of_totalWireLoad_le {w12 w23 w31 L : ℝ}
    (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h31 : 0 ≤ w31) (htotal : w12 + w23 + w31 ≤ L) :
    RadicalTest (loads w12 w23 w31) L := by
  let m := loads w12 w23 w31
  have hbound (i : Fin 3) : m i ≤ L := by fin_cases i <;> dsimp [m, loads] <;> linarith
  have hterm (i : Fin 3) : L - m i ≤ Real.sqrt (L ^ 2 - m i ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    have hprod : 0 ≤ m i * (L - m i) :=
      mul_nonneg (loads_nonneg h12 h23 h31 i) (sub_nonneg.mpr (hbound i))
    nlinarith
  refine ⟨hbound, ?_⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  simp only [Fin.sum_univ_three] at hsum ⊢
  dsimp [m, loads] at hsum ⊢
  linarith

/-- At square order the log-rank bound is proportional to the base-two
logarithm of the order, including order one. -/
theorem square_log_lower_bound {b L : ℝ} (h : HeightTest (loads b b b) L) :
    3 / Real.sqrt 2 * b ≤ L := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : Real.sqrt (1 + (2 * Real.sqrt 2) ^ 2) = 3 := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)).mpr
    nlinarith
  have hh := h (fun _ => 2 * Real.sqrt 2) (fun _ => by positivity)
  simp only [Fin.sum_univ_three, loads, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, hden] at hh
  change 2 * Real.sqrt 2 * (b + b) + 2 * Real.sqrt 2 * (b + b) +
    2 * Real.sqrt 2 * (b + b) ≤ L * (3 + 3 + 3 - 1) at hh
  have heq : 3 / Real.sqrt 2 = 3 * Real.sqrt 2 / 2 := by
    field_simp
    nlinarith
  rw [heq]
  linarith

/-- A square tensor with the finite height bound at rank measure r has
rank measure at least the stated power of its order. -/
theorem square_rpow_lower_bound {n r : ℝ} (hn : 0 < n) (hr : 0 < r)
    (h : let b := Real.logb 2 n; HeightTest (loads b b b) (Real.logb 2 r)) :
    n ^ (3 / Real.sqrt 2) ≤ r := by
  apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (Real.rpow_pos_of_pos hn _) hr).mp
  rw [Real.logb_rpow_eq_mul_logb_of_pos hn]
  exact square_log_lower_bound h

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Elongated
section
/-! The exact threshold of the radical test for weights `(1,1,t)` (Section 6). -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

private theorem elongated_test_iff (t L : ℝ) :
    RadicalTest (loads 1 1 t) L ↔
      2 ≤ L ∧ 1 + t ≤ L ∧ L ≤ Real.sqrt (L ^ 2 - 2 ^ 2) +
        2 * Real.sqrt (L ^ 2 - (1 + t) ^ 2) := by
  norm_num [RadicalTest, loads, Fin.forall_fin_succ, Fin.sum_univ_succ, add_comm t 1]
  constructor
  · rintro ⟨⟨hs, h₂, _⟩, h⟩
    exact ⟨h₂, hs, by linarith⟩
  · rintro ⟨h₂, hs, h⟩
    exact ⟨⟨hs, h₂, hs⟩, by linarith⟩

/-- The radical test at exponent two cuts off at exactly `√3 - 1`. -/
theorem radicalTest_loads_two_iff {t : ℝ} (ht : 0 ≤ t) :
    RadicalTest (loads 1 1 t) 2 ↔ t ≤ Real.sqrt 3 - 1 := by
  rw [elongated_test_iff]
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))
  have hsNonneg := Real.sqrt_nonneg 3
  norm_num
  constructor
  · rintro ⟨hle, h⟩
    have hrad := Real.sq_sqrt (show 0 ≤ 4 - (1 + t) ^ 2 by nlinarith)
    nlinarith [Real.sqrt_nonneg (4 - (1 + t) ^ 2)]
  · intro h
    have hslt : Real.sqrt 3 ≤ 2 := by nlinarith
    have hsq : (1 + t) ^ 2 ≤ 3 := by
      nlinarith [sq_le_sq' (show -Real.sqrt 3 ≤ 1 + t by linarith)
        (show 1 + t ≤ Real.sqrt 3 by linarith)]
    have hrad := Real.sq_sqrt (show 0 ≤ 4 - (1 + t) ^ 2 by linarith)
    exact ⟨by linarith, by nlinarith [Real.sqrt_nonneg (4 - (1 + t) ^ 2)]⟩

private theorem normalized_summand_strict {m L K : ℝ}
    (hm : 0 < m) (hmL : m ≤ L) (hLK : L < K) :
    Real.sqrt (L ^ 2 - m ^ 2) / L < Real.sqrt (K ^ 2 - m ^ 2) / K := by
  have hL := hm.trans_le hmL
  have hK := hL.trans hLK
  have normalize (x : ℝ) (hx : 0 < x) :
      Real.sqrt (x ^ 2 - m ^ 2) / x = Real.sqrt (1 - (m / x) ^ 2) := by
    rw [show 1 - (m / x) ^ 2 = (x ^ 2 - m ^ 2) / x ^ 2 by field_simp]
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hx.le]
  rw [normalize L hL, normalize K hK]
  have hratio : m / K < m / L := div_lt_div_of_pos_left hm hL hLK
  have hmax : m / L ≤ 1 := (div_le_one hL).2 hmL
  have hnonneg : 0 ≤ m / K := by positivity
  apply Real.sqrt_lt_sqrt
  · nlinarith [sq_le_sq' (show -(1 : ℝ) ≤ m / L by linarith) hmax]
  · nlinarith [sq_lt_sq' (show -(m / L) < m / K by linarith) hratio]

/-- At and above `√3 - 1`, the closed-form expression in (6.2) is the least
real number admitted by the radical test. -/
theorem isLeast_radicalTest_elongated {t : ℝ} (ht : Real.sqrt 3 - 1 ≤ t) :
    IsLeast {L : ℝ | RadicalTest (loads 1 1 t) L}
      (t * (t + 2) / Real.sqrt (t ^ 2 + 2 * t - 1)) := by
  let s := 1 + t
  let u := Real.sqrt (s ^ 2 - 2)
  have hsq3 := Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))
  have hroot : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs : Real.sqrt 3 ≤ s := by dsimp [s]; linarith
  have hs₀ : 0 < s := (Real.sqrt_pos.2 (by norm_num : 0 < (3 : ℝ))).trans_le hs
  have hs3 : 3 ≤ s ^ 2 := by nlinarith [sq_le_sq' (show -s ≤ Real.sqrt 3 by linarith) hs]
  have hu₂ : u ^ 2 = s ^ 2 - 2 := Real.sq_sqrt (by linarith)
  have hu : 1 ≤ u := by
    nlinarith only [hu₂, hs3, show 0 ≤ u from Real.sqrt_nonneg _]
  have hu₀ : 0 < u := by linarith
  have huv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu₀.ne'
  have hv₀ : 0 < u⁻¹ := inv_pos.mpr hu₀
  have hv : u⁻¹ ≤ u := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) hv₀.le]
  let K := u + u⁻¹
  have hformula : t * (t + 2) / Real.sqrt (t ^ 2 + 2 * t - 1) = K := by
    rw [show t ^ 2 + 2 * t - 1 = s ^ 2 - 2 by dsimp [s]; ring]
    change t * (t + 2) / u = u + u⁻¹
    apply (div_eq_iff hu₀.ne').mpr
    dsimp [s] at hu₂
    nlinarith only [hu₂, huv]
  rw [hformula]
  have hK₀ : 0 < K := add_pos hu₀ hv₀
  have hK₂ : K ^ 2 - 2 ^ 2 = (u - u⁻¹) ^ 2 := by dsimp [K]; nlinarith only [huv]
  have hKs : K ^ 2 - s ^ 2 = (u⁻¹) ^ 2 := by dsimp [K]; nlinarith only [hu₂, huv]
  have hKtwo : 2 ≤ K := le_of_sq_le_sq (by linarith only [hK₂, sq_nonneg (u - u⁻¹)]) hK₀.le
  have hsK : s ≤ K := le_of_sq_le_sq (by linarith only [hKs, sq_nonneg (u⁻¹)]) hK₀.le
  have h₁ : Real.sqrt (K ^ 2 - 2 ^ 2) = u - u⁻¹ := by
    rw [hK₂, Real.sqrt_sq (sub_nonneg.mpr hv)]
  have h₂ : Real.sqrt (K ^ 2 - s ^ 2) = u⁻¹ := by
    rw [hKs, Real.sqrt_sq hv₀.le]
  have heq : K = Real.sqrt (K ^ 2 - 2 ^ 2) + 2 * Real.sqrt (K ^ 2 - s ^ 2) := by
    rw [h₁, h₂]
    dsimp [K]
    ring
  constructor
  · exact (elongated_test_iff ..).2 ⟨hKtwo, hsK, heq.le⟩
  · intro L hL
    obtain ⟨hLtwo, hsL, hsum⟩ := (elongated_test_iff ..).1 hL
    change L ≤ Real.sqrt (L ^ 2 - 2 ^ 2) + 2 * Real.sqrt (L ^ 2 - s ^ 2) at hsum
    by_contra! hLK
    have hL₀ : 0 < L := by linarith
    have hl := (le_div_iff₀ hL₀).2 (show 1 * L ≤ _ by simpa using hsum)
    have hk := (div_eq_iff hK₀.ne').2 (show _ = 1 * K by simpa using heq.symm)
    rw [add_div, mul_div_assoc] at hl hk
    linarith [normalized_summand_strict (by norm_num : (0 : ℝ) < 2) hLtwo hLK,
      normalized_summand_strict hs₀ hsL hLK]

/-- The complete solution of the radical inequality at elongated weights. -/
theorem radicalTest_elongated_iff {t L : ℝ} (ht : 0 ≤ t) :
    RadicalTest (loads 1 1 t) L ↔
      (if t ≤ Real.sqrt 3 - 1 then 2 else t * (t + 2) / Real.sqrt (t ^ 2 + 2 * t - 1)) ≤ L := by
  have hm : ∀ i, 0 ≤ loads 1 1 t i := by
    intro i
    fin_cases i <;> simp [loads] <;> linarith
  split_ifs with hc
  · exact ⟨fun h => ((elongated_test_iff ..).1 h).1,
      fun h => ((radicalTest_loads_two_iff ht).2 hc).mono hm h⟩
  · have hmin := isLeast_radicalTest_elongated (le_of_lt (lt_of_not_ge hc))
    exact ⟨fun h => hmin.2 h, fun h => hmin.1.mono hm h⟩

/-- With an aspect at least one, the threshold strictly exceeds the largest flattening. -/
theorem flattening_lt_elongated_threshold {t : ℝ} (ht : 1 ≤ t) :
    1 + t < t * (t + 2) / Real.sqrt (t ^ 2 + 2 * t - 1) := by
  have harg : 0 < t ^ 2 + 2 * t - 1 := by nlinarith [sq_nonneg t]
  apply (lt_div_iff₀ (Real.sqrt_pos.2 harg)).2
  have hs := Real.sq_sqrt harg.le
  have hsq : ((1 + t) * Real.sqrt (t ^ 2 + 2 * t - 1)) ^ 2 < (t * (t + 2)) ^ 2 := by
    rw [mul_pow, hs]
    ring_nf
    linarith
  nlinarith [mul_nonneg (show 0 ≤ t by linarith) (show 0 ≤ t + 2 by linarith),
    mul_nonneg (show 0 ≤ 1 + t by linarith) (Real.sqrt_nonneg (t ^ 2 + 2 * t - 1))]

/-- The dual exponent attached to the arithmetic exponent at weights `(1,1,t)`. -/
def dualExponent (ω : ℝ → ℝ) : ℝ :=
  sSup {t : ℝ | t ∈ Set.Icc 0 1 ∧ ω t = 2}

/-- The rectangular radical test implies the upper bound for the dual exponent. -/
theorem dualExponent_le_of_radicalTest {ω : ℝ → ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, RadicalTest (loads 1 1 t) (ω t)) :
    dualExponent ω ≤ Real.sqrt 3 - 1 := by
  unfold dualExponent
  rcases Set.eq_empty_or_nonempty {t : ℝ | t ∈ Set.Icc 0 1 ∧ ω t = 2} with hEmpty | hNonempty
  · rw [hEmpty, Real.sSup_empty]
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ)), Real.sqrt_nonneg 3]
  · apply csSup_le hNonempty
    rintro t ⟨ht, hω⟩
    exact (radicalTest_loads_two_iff ht.1).1 (hω ▸ h t ht)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.Pascal
section
/-! # Pascal minors in the integral fermion pairing -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Matrix Finset

/-- Minor on increasing lists of occupied modes, extended by zero when the
lists have different cardinalities. -/
noncomputable def stateMinor (f : ℕ → ℕ → ℤ) (I J : Finset ℕ) : ℤ :=
  if h : J.card = I.card then
    (Matrix.of fun i j : Fin I.card ↦ f (I.orderEmbOfFin rfl i) (J.orderEmbOfFin h j)).det
  else 0

/-- Exterior minor of the lower-triangular Pascal matrix. -/
noncomputable def pascalMinor := stateMinor (fun i j ↦ (i.choose j : ℤ))

/-- Sign contributed by interleaving the fermions and differentiating the
first field of each contracted pair. -/
def pairingSign (I : Finset ℕ) : ℤ := (-1) ^ (I.card.choose 2 + ∑ i ∈ I, i)

/-- Integral coefficient of the fully contracted fermion fields. -/
noncomputable def pairing (I J : Finset ℕ) : ℤ :=
  pairingSign I * stateMinor (fun i j ↦ ((i+j).choose i : ℤ)) I J

/-- The scalar product of two truncated Pascal rows is the symmetric
binomial coefficient of their indices. -/
theorem pascal_gram_entry {N i j : ℕ} (hi : i < N) :
    (∑ k ∈ range N, (i.choose k : ℤ) * (j.choose k : ℤ)) = ((i + j).choose i : ℤ) := by
  have hN : (∑ k ∈ range N, i.choose k * j.choose k) =
      ∑ k ∈ range (i+1), i.choose k * j.choose k := by
    symm
    apply sum_subset_zero_on_sdiff (range_mono hi) <;> simp_all [Nat.choose_eq_zero_of_lt]
  exact_mod_cast hN.trans (by
    rw [Nat.add_comm i j, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro k hk
    rw [Nat.choose_symm (mem_range_succ_iff.mp hk), mul_comm])

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0042x3
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.FiniteMetricModel
section
/-! # Finite metric configurations for spectral norm rigidity -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Every finite labeled configuration of `E` occurs isometrically in `X`. -/
def FiniteMetricModel (X E : Type*) [PseudoMetricSpace X] [PseudoMetricSpace E] : Prop :=
  ∀ {I : Type} [Fintype I] (p : I → E), ∃ q : I → X, ∀ i j, dist (q i) (q j) = dist (p i) (p j)

/-- The finite-configuration form of the manuscript's norm rigidity criterion.
Translations into the sector let us use scale one here. -/
def SectorNormRigidity (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    FiniteMetricModel X E → Nonempty (InnerProductSpace ℝ E)

/-- A separate positive scale is allowed for each finite configuration. -/
def ScaledFiniteMetricModel (X E : Type*) [PseudoMetricSpace X] [PseudoMetricSpace E] : Prop :=
  ∀ {I : Type} [Fintype I] (p : I → E), ∃ c : ℝ, 0 < c ∧ ∃ q : I → X,
    ∀ i j, dist (q i) (q j) = c * dist (p i) (p j)

/-- Norm rigidity for finite configurations realized at independent positive scales. -/
def ScaledSectorNormRigidity (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    ScaledFiniteMetricModel X E → Nonempty (InnerProductSpace ℝ E)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SectorQuadratic
section
/-!
# The Euclidean distance identity in a seminormed sector

After taking the separated quotient of the sector seminorm, every finite
configuration of this normed space can be translated into the positive
quadrant. Consequently the manuscript's finite-configuration norm rigidity
criterion applies even when the sector has a kernel.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

private theorem finite_translate_quadrant {I : Type} [Fintype I] (p : I → ℝ × ℝ) :
    ∃ k : ℝ × ℝ, ∀ i, 0 ≤ p i + k := by
  classical
  refine ⟨(∑ i, |(p i).1|, ∑ i, |(p i).2|), fun i ↦ ⟨?_, ?_⟩⟩
  · have hs : |(p i).1| ≤ ∑ j, |(p j).1| := Finset.single_le_sum
      (fun j _ ↦ abs_nonneg (p j).1) (Finset.mem_univ i)
    change 0 ≤ (p i).1 + ∑ j, |(p j).1|
    linarith [neg_le_abs (p i).1]
  · have hs : |(p i).2| ≤ ∑ j, |(p j).2| := Finset.single_le_sum
      (fun j _ ↦ abs_nonneg (p j).2) (Finset.mem_univ i)
    change 0 ≤ (p i).2 + ∑ j, |(p j).2|
    linarith [neg_le_abs (p i).2]

private theorem seminorm_sq_of_quotient_rigidity {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (N : Seminorm ℝ V)
    (hquot : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (π : V →ₗ[ℝ] E), Function.Surjective π → (∀ z, ‖π z‖ = N z) →
      Nonempty (InnerProductSpace ℝ E))
    (x y : V) (s t : ℝ) :
    N (s • x - t • y) ^ 2 = s ^ 2 * N x ^ 2 + t ^ 2 * N y ^ 2 +
      s * t * (N (x-y) ^ 2 - N x ^ 2 - N y ^ 2) := by
  classical
  let := N.toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace ℝ V := ⟨fun a z ↦ (map_smul_eq_mul N a z).le⟩
  let E := SeparationQuotient V
  let π : V →ₗ[ℝ] E := (SeparationQuotient.mkCLM ℝ V).toLinearMap
  have hπ : Function.Surjective π := SeparationQuotient.surjective_mk
  let : FiniteDimensional ℝ E := FiniteDimensional.of_surjective π hπ
  have hnorm (z : V) : ‖π z‖ = N z := rfl
  have hpar : ∀ x y : E, ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ =
      2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) := by
    let : InnerProductSpace ℝ E := (hquot E π hπ hnorm).some
    exact parallelogram_law_with_norm_mul ℝ
  let : InnerProductSpace ℝ E := InnerProductSpace.ofNorm ℝ hpar
  simp only [← hnorm, map_sub, map_smul, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right, mul_pow, sq_abs]
  ring

/-- Polarization of the sector seminorm. The expression at the right permits
computing the cosine coefficient from the three distances at parameter one. -/
theorem quadrant_seminorm_sq_of_rigidity {X : Type*} [MetricSpace X]
    (hX : SectorNormRigidity X) (H : ℝ × ℝ → X) (N : Seminorm ℝ (ℝ × ℝ))
    (hN : ∀ p q, 0 ≤ p → 0 ≤ q → dist (H p) (H q) = N (p - q))
    (x y : ℝ × ℝ) (s t : ℝ) :
    N (s • x - t • y) ^ 2 = s ^ 2 * N x ^ 2 + t ^ 2 * N y ^ 2 +
      s * t * (N (x-y) ^ 2 - N x ^ 2 - N y ^ 2) := by
  classical
  apply seminorm_sq_of_quotient_rigidity N _ x y s t
  intro E _ _ _ π hπ hnorm
  apply hX E
  intro I _ p
  choose v hv using fun i ↦ hπ (p i)
  obtain ⟨k, hk⟩ := finite_translate_quadrant v
  refine ⟨fun i ↦ H (v i + k), fun i j ↦ ?_⟩
  rw [hN _ _ (hk i) (hk j), add_sub_add_right_eq_sub, ← hv, ← hv, dist_eq_norm,
    ← map_sub, hnorm]

/-- Every finite set of coordinates can be moved into a patch by one translation
and positive dilation. If the pullback distances on this patch come from a seminorm,
scaled finite-configuration rigidity polarizes that seminorm on the entire plane. -/
theorem patch_seminorm_sq_of_rigidity {X : Type*} [MetricSpace X]
    (hX : ScaledSectorNormRigidity X) {C : Set (ℝ × ℝ)}
    (hfit : ∀ {I : Type} [Fintype I] (p : I → ℝ × ℝ),
      ∃ k : ℝ × ℝ, ∃ s : ℝ, 0 < s ∧ ∀ i, k + s • p i ∈ C)
    (H : ℝ × ℝ → X) (N : Seminorm ℝ (ℝ × ℝ))
    (hN : ∀ p ∈ C, ∀ q ∈ C, dist (H p) (H q) = N (p - q))
    (x y : ℝ × ℝ) (s t : ℝ) :
    N (s • x - t • y) ^ 2 = s ^ 2 * N x ^ 2 + t ^ 2 * N y ^ 2 +
      s * t * (N (x-y) ^ 2 - N x ^ 2 - N y ^ 2) := by
  classical
  apply seminorm_sq_of_quotient_rigidity N _ x y s t
  intro E _ _ _ π hπ hnorm
  apply hX E
  intro I _ p
  choose v hv using fun i ↦ hπ (p i)
  obtain ⟨k, s, hs, hk⟩ := hfit v
  refine ⟨s, hs, fun i ↦ H (k + s • v i), fun i j ↦ ?_⟩
  rw [hN _ (hk i) _ (hk j), add_sub_add_left_eq_sub, ← smul_sub, map_smul_eq_mul,
    Real.norm_of_nonneg hs.le, ← hv, ← hv, dist_eq_norm, ← map_sub, hnorm]

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Shorten
section
/-! # Moving the two crossing centers at smooth unit vectors

The shifted crossing supplies a lower bound on the larger of the two placement costs.
Testing it on small displacements gives the manuscript's squared dual norm inequality.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open Filter Topology
section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The limiting cost inequality for two shifted crossing factorizations, with arbitrary
centers on the two cuts. Each displayed cost accounts for one half of its symmetric placement. -/
def ShiftedCrossingCost (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∀ (x y : E), ‖x‖ = 1 → ‖y‖ = 1 → ∀ t u δ : ℝ, 0 < t → 0 < u →
    -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 → ∀ p m : E,
    t + u ≤ max (t * ‖x - p‖ + u * ‖y - p‖ + ‖p‖ * Real.sqrt (t ^ 2 + u ^ 2 + δ))
      (t * ‖x - m‖ + u * ‖-y - m‖ + ‖m‖ * Real.sqrt (t ^ 2 + u ^ 2 - δ))

private theorem exists_positive_direction (L : E →L[ℝ] ℝ) {r : ℝ}
    (hr : 0 ≤ r) (h : r < ‖L‖) : ∃ z : E, r * ‖z‖ < L z := by
  obtain ⟨z, hz⟩ := L.exists_mul_lt_of_lt_opNorm hr h
  rw [Real.norm_eq_abs, lt_abs] at hz
  rcases hz with h | h
  · exact ⟨z, h⟩
  · exact ⟨-z, by simpa using h⟩

private theorem eventually_cost_lt {x y z : E} {f g : E →L[ℝ] ℝ} {t u r : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    (hz : r * ‖z‖ < t * f z + u * g z) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ‖ε • z‖ * r < t + u := by
  let cost (ε : ℝ) := t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ε * (‖z‖ * r)
  have dx : HasDerivAt (fun ε : ℝ => ‖x - ε • z‖) (-f z) 0 := by
    simpa [HasLineDerivAt, sub_eq_add_neg] using hf.hasLineDerivAt (-z)
  have dy : HasDerivAt (fun ε : ℝ => ‖y - ε • z‖) (-g z) 0 := by
    simpa [HasLineDerivAt, sub_eq_add_neg] using hg.hasLineDerivAt (-z)
  have hd : HasDerivAt cost (t * -f z + u * -g z + ‖z‖ * r) 0 := by
    simpa [cost, Pi.add_def] using ((dx.const_mul t).add (dy.const_mul u)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (‖z‖ * r))
  have hs := hd.hasDerivWithinAt (s := Set.Ioi (0 : ℝ)) |>.limsup_slope_le'
    (Set.notMem_Ioi.mpr le_rfl) (show t * -f z + u * -g z + ‖z‖ * r < 0 by linarith)
  filter_upwards [hs, self_mem_nhdsWithin] with ε hε hpos
  have hp : 0 < ε := hpos
  rw [slope_def_field, sub_zero, div_lt_iff₀ hp, zero_mul, sub_lt_zero] at hε
  simpa [cost, norm_smul, Real.norm_eq_abs, abs_of_pos hp, mul_assoc, hx, hy] using hε

/-- Equation (crossing-dual) at the smooth unit vectors. A failed inequality provides
a single shift and directions along which both placement costs strictly decrease. -/
theorem ShiftedCrossingCost.smooth_dual {x y : E} {f g : E →L[ℝ] ℝ}
    (cost : ShiftedCrossingCost E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) := by
  let A := ‖t • f + u • g‖
  let B := ‖t • f - u • g‖
  let S := t ^ 2 + u ^ 2
  have htf : ‖t • f‖ ≤ t := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos ht] using
      mul_le_mul_of_nonneg_left (hf.le_of_lipschitz lipschitzWith_one_norm) ht.le
  have hug : ‖u • g‖ ≤ u := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hu] using
      mul_le_mul_of_nonneg_left (hg.le_of_lipschitz lipschitzWith_one_norm) hu.le
  have hA : A ≤ t + u := (norm_add_le _ _).trans (add_le_add htf hug)
  have hB : B ≤ t + u := (norm_sub_le _ _).trans (add_le_add htf hug)
  have hA₀ : 0 ≤ A := norm_nonneg _
  have hB₀ : 0 ≤ B := norm_nonneg _
  have hA₂ : A ^ 2 ≤ 2 * S := by
    dsimp [S]; nlinarith [sq_le_sq' (by linarith : -(t + u) ≤ A) hA, sq_nonneg (t-u)]
  have hB₂ : B ^ 2 ≤ 2 * S := by
    dsimp [S]; nlinarith [sq_le_sq' (by linarith : -(t + u) ≤ B) hB, sq_nonneg (t-u)]
  change A ^ 2 + B ^ 2 ≤ 2 * S
  by_contra! hfail
  let δ := (A ^ 2 - B ^ 2) / 2
  have hmin : -S < δ := by dsimp [δ]; linarith
  have hmax : δ < S := by dsimp [δ]; linarith
  have hplus : Real.sqrt (S + δ) < A := by
    nlinarith [Real.sq_sqrt (show 0 ≤ S + δ by linarith), show S + δ < A ^ 2 by dsimp [δ]; linarith,
      Real.sqrt_nonneg (S + δ)]
  have hminus : Real.sqrt (S - δ) < B := by
    nlinarith [Real.sq_sqrt (show 0 ≤ S - δ by linarith), show S - δ < B ^ 2 by dsimp [δ]; linarith,
      Real.sqrt_nonneg (S - δ)]
  obtain ⟨p, hp⟩ := exists_positive_direction _ (Real.sqrt_nonneg _) hplus
  obtain ⟨m, hm⟩ := exists_positive_direction _ (Real.sqrt_nonneg _) hminus
  have hg' : HasFDerivAt (‖·‖) (-g) (-y) := by
    simpa using hg.hasFDerivAt_norm_smul_neg (show (-1 : ℝ) < 0 by norm_num)
  have ep := eventually_cost_lt hx hy hf hg (t := t) (u := u) (z := p) (by simpa using hp)
  have em := eventually_cost_lt hx (norm_neg y ▸ hy) hf hg' (t := t) (u := u) (z := m)
    (by simpa [sub_eq_add_neg] using hm)
  obtain ⟨ε, h₁, h₂⟩ := (ep.and em).exists
  exact (not_lt_of_ge (cost x y hx hy t u δ ht hu hmin hmax (ε • p) (ε • m)))
    (max_lt h₁ h₂)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Selector
section
/-! # Integral wire widths and the selector cost

In the missing-flat argument, a rational wire multiplicity is scaled to an
integral number of bits. A further tensor power pays for the choice among
`K * L^j` networks using the strict saving in total length.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Scale every positive rational wire multiplicity to a positive bit width. -/
theorem exists_common_wire_width {E : Type*} [Fintype E] (w : E → ℚ) (hw : ∀ e, 0 < w e) :
    ∃ m : ℕ, 0 < m ∧ ∃ b : E → ℕ, ∀ e, 0 < b e ∧ (b e : ℚ) = m * w e := by
  classical
  let d (e : E) := (w e).den
  let rest (e : E) := ∏ i ∈ Finset.univ.erase e, d i
  refine ⟨∏ i, d i, Finset.prod_pos (fun i _ => (w i).den_pos), fun e =>
    rest e * (w e).num.toNat, ?_⟩
  intro e
  have hn := Rat.num_pos.mpr (hw e)
  have hnum : ((w e).num.toNat : ℚ) = (w e).num := by
    exact_mod_cast Int.toNat_of_nonneg hn.le
  have hd : rest e * d e = ∏ i, d i := Finset.prod_erase_mul _ _ (Finset.mem_univ e)
  refine ⟨Nat.mul_pos (Finset.prod_pos fun i _ => (w i).den_pos) (by omega), ?_⟩
  rw [← hd, Nat.cast_mul, Nat.cast_mul, hnum, mul_assoc]
  congr 1
  exact (Rat.den_mul_eq_num (w e)).symm

private theorem exists_nat_mul_gt (a : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ n : ℕ, 0 < n ∧ a < c * n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (a / c) 0)
  have hpos : (0 : ℝ) < n := (le_max_right _ _).trans_lt hn
  have hlt := (div_lt_iff₀ hc).mp ((le_max_left _ _).trans_lt hn)
  exact ⟨n, by exact_mod_cast hpos, by simpa [mul_comm] using hlt⟩

/-- Once the bit width pays for the exponential factor `L^j`, some positive
power pays for the remaining constant `K` in the number of summands. -/
theorem exists_selector_power {D m K L : ℕ} {γ : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hm : 2 * (D : ℝ) * Real.logb 2 L < γ * m) :
    ∃ j : ℕ, 0 < j ∧
      (2 * (D : ℝ) - γ) * m * j + 2 * D * Real.logb 2 ((K * L ^ j : ℕ) : ℝ) <
        2 * D * m * j := by
  obtain ⟨j, hj, hpower⟩ := exists_nat_mul_gt (2 * (D : ℝ) * Real.logb 2 K) (sub_pos.mpr hm)
  refine ⟨j, hj, ?_⟩
  have hKn : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hLn : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [Nat.cast_mul, Nat.cast_pow, Real.logb_mul hKn (pow_ne_zero _ hLn), Real.logb_pow]
  linarith only [hpower]

/-- The Euclidean cost of a scaled wire is bounded by its scaled length budget. -/
theorem scaled_wire_cost_le {w : ℚ} {b m : ℕ} {ℓ B : ℝ}
    (hb : (b : ℚ) = m * w) (hℓ : (w : ℝ) * ℓ ≤ B) : (b : ℝ) * ℓ ≤ B * m := by
  have h : (b : ℝ) = m * (w : ℝ) := by exact_mod_cast hb
  rw [h, mul_assoc, mul_comm B]
  exact mul_le_mul_of_nonneg_left hℓ (Nat.cast_nonneg _)

/-- A product of `j` wires has cost at most the sum of their common budgets. -/
theorem product_wire_cost_le {E : Type*} {b : E → ℕ} {ℓ : E → ℝ} {B : ℝ}
    (hwire : ∀ e, (b e : ℝ) * ℓ e ≤ B) {j : ℕ} (edges : Fin j → E) :
    ∑ i, (b (edges i) : ℝ) * ℓ (edges i) ≤ B * j := by
  calc
    _ ≤ ∑ _i : Fin j, B := Finset.sum_le_sum fun i _ ↦ hwire (edges i)
    _ = B * j := by simp [mul_comm]

/-- Choose the common wire scale before learning the prefactor `K` from
strict spectral comparison, as required by the shortening criterion. -/
theorem exists_selector_format {E : Type*} [Fintype E] (w : E → ℚ) (hw : ∀ e, 0 < w e)
    {D L : ℕ} (hL : 0 < L) {γ : ℝ} (hγ : 0 < γ) :
    ∃ m : ℕ, 0 < m ∧ ∃ b : E → ℕ,
      (∀ e, 0 < b e ∧ (b e : ℚ) = m * w e) ∧
      2 * (D : ℝ) * Real.logb 2 L < γ * m ∧
      ∀ K : ℕ, 0 < K → ∃ j : ℕ, 0 < j ∧
        (2 * (D : ℝ) - γ) * m * j + 2 * D * Real.logb 2 ((K * L ^ j : ℕ) : ℝ) <
          2 * D * m * j := by
  obtain ⟨q, hq, bits, hbits⟩ := exists_common_wire_width w hw
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨n, hn, hbudget⟩ := exists_nat_mul_gt (2 * (D : ℝ) * Real.logb 2 L) (mul_pos hγ hq')
  have hm : 2 * (D : ℝ) * Real.logb 2 L < γ * ((n * q : ℕ) : ℝ) := by
    simpa [Nat.cast_mul, mul_left_comm, mul_comm, mul_assoc] using hbudget
  refine ⟨n * q, Nat.mul_pos hn hq, fun e ↦ n * bits e, ?_, hm, ?_⟩
  · intro e
    refine ⟨Nat.mul_pos hn (hbits e).1, ?_⟩
    simp only [Nat.cast_mul, (hbits e).2, mul_assoc]
  · exact fun _ hK ↦ exists_selector_power hK hL hm

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Alternative
section
/-!
# Rational wire widths for a missing flat

In the proof of the characteristic-wise alternative, the compact space `X` is the spectrum,
`price e` is the normalized binary price of a candidate pair, and `crossing` is the log-price of
the crossing tensor. A pair witnessing a strict comparison may vary with the spectral point.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set Filter Topology

/-- Rationally reducing every upper wire width preserves the strict covering inequality on the
entire compact spectrum. The proof takes a neighborhood of the whole spectrum at scale one. -/
theorem exists_rational_wire_widths {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    (cap : E → ℝ) (hcap : ∀ e, 0 < cap e) (price : E → X → ℝ) (crossing : X → ℝ)
    (hprice : ∀ e, Continuous (price e)) (hcrossing : Continuous crossing)
    (hnonneg : ∀ e x, 0 ≤ price e x)
    (hstrict : ∀ x, ∃ e, crossing x < cap e * price e x) :
    ∃ w : E → ℚ, (∀ e, 0 < w e ∧ (w e : ℝ) < cap e) ∧
      ∀ x, ∃ e, crossing x < w e * price e x := by
  let U : Set (ℝ × X) := ⋃ e, {p | crossing p.2 < p.1 * cap e * price e p.2}
  have hU : IsOpen U := by
    refine isOpen_iUnion fun e ↦ isOpen_lt (hcrossing.comp continuous_snd) ?_
    exact (continuous_fst.mul continuous_const).mul ((hprice e).comp continuous_snd)
  have hone : ({1} : Set ℝ) ×ˢ (univ : Set X) ⊆ U := by
    rintro ⟨t, x⟩ ⟨(rfl : t = 1), -⟩
    obtain ⟨e, he⟩ := hstrict x
    exact mem_iUnion_of_mem e (by simpa using he)
  obtain ⟨u, v, hu, _, h1, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hU hone
  have hu' : u ∈ 𝓝[<] (1 : ℝ) := nhdsWithin_le_nhds (hu.mem_nhds (h1 rfl))
  obtain ⟨t, htu, ht0, ht1⟩ := Filter.nonempty_of_mem
    (inter_mem hu' (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from zero_lt_one)))
  have hbound (e) : t * cap e < cap e := mul_lt_of_lt_one_left (hcap e) ht1
  choose w hw using fun e ↦ exists_rat_btwn (hbound e)
  refine ⟨w, fun e ↦ ⟨?_, (hw e).2⟩, ?_⟩
  · exact_mod_cast (mul_pos ht0 (hcap e)).trans (hw e).1
  · intro x
    obtain ⟨e, he⟩ := mem_iUnion.mp (huv (mk_mem_prod htu (hv (mem_univ x))))
    exact ⟨e, he.trans_le (mul_le_mul_of_nonneg_right (hw e).1.le (hnonneg e x))⟩

/-- For finitely many pairs the rational choice saves the same positive amount of Euclidean
length on every pair, while still beating the crossing at every spectral point. -/
theorem exists_wire_length_saving {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [Fintype E] [Nonempty E] {D : ℕ} (hD : 0 < D) (len : E → ℝ)
    (hlen : ∀ e, 0 < len e) (price : E → X → ℝ) (crossing : X → ℝ)
    (hprice : ∀ e, Continuous (price e)) (hcrossing : Continuous crossing)
    (hnonneg : ∀ e x, 0 ≤ price e x)
    (hstrict : ∀ x, ∃ e, crossing x < (2 * D / len e) * price e x) :
    ∃ (w : E → ℚ) (γ : ℝ), 0 < γ ∧ (∀ e, 0 < w e ∧ (w e : ℝ) * len e ≤ 2 * D - γ) ∧
      ∀ x, ∃ e, crossing x < w e * price e x := by
  obtain ⟨w, hw, hcover⟩ := exists_rational_wire_widths (fun e ↦ 2 * D / len e)
    (fun e ↦ div_pos (by positivity) (hlen e)) price crossing hprice hcrossing hnonneg hstrict
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_max_image (fun e ↦ (w e : ℝ) * len e)
    Finset.univ_nonempty
  refine ⟨w, 2 * D - w a * len a, sub_pos.mpr ((lt_div_iff₀ (hlen a)).mp (hw a).2),
    fun e ↦ ⟨(hw e).1, ?_⟩, hcover⟩
  simpa using ha e (Finset.mem_univ e)

/-- Starting with the pointwise ratio obstruction, choose a single bit width and a list of
integer-width wires covering the spectrum. For every comparison prefactor `K`, some power has
strictly smaller cost than the direct diameters, even after all summand indices are broadcast. -/
theorem exists_shorter_wire_products {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [Fintype E] [Nonempty E] {D : ℕ} (hD : 0 < D) (len : E → ℝ)
    (hlen : ∀ e, 0 < len e) (price : E → X → ℝ) (crossing : X → ℝ)
    (hprice : ∀ e, Continuous (price e)) (hcrossing : Continuous crossing)
    (hnonneg : ∀ e x, 0 ≤ price e x)
    (hstrict : ∀ x, ∃ e, crossing x < (2 * D / len e) * price e x) :
    ∃ m : ℕ, 0 < m ∧ ∃ b : E → ℕ, (∀ e, 0 < b e) ∧
      (∀ x, ∃ e, m * crossing x < b e * price e x) ∧
      ∀ K : ℕ, 0 < K → ∃ j : ℕ, 0 < j ∧ ∃ budget : ℝ,
        (∀ edges : Fin j → E, ∑ i, b (edges i) * len (edges i) ≤ budget) ∧
        budget + 2 * D * Real.logb 2 ((K * Fintype.card E ^ j : ℕ) : ℝ) < 2 * D * m * j := by
  obtain ⟨w, γ, hγ, hw, hcover⟩ := exists_wire_length_saving hD len hlen price crossing
    hprice hcrossing hnonneg hstrict
  obtain ⟨m, hm, b, hb, _, hamp⟩ := exists_selector_format (D := D) w (fun e ↦ (hw e).1)
    (Fintype.card_pos (α := E)) hγ
  refine ⟨m, hm, b, fun e ↦ (hb e).1, ?_, ?_⟩
  · intro x
    obtain ⟨e, he⟩ := hcover x
    have heq : (b e : ℝ) = m * (w e : ℝ) := by exact_mod_cast (hb e).2
    refine ⟨e, ?_⟩
    rw [heq, mul_assoc]
    exact mul_lt_mul_of_pos_left he (by exact_mod_cast hm)
  · intro K hK
    obtain ⟨j, hj, hcost⟩ := hamp K hK
    refine ⟨j, hj, _, ?_, hcost⟩
    exact product_wire_cost_le (fun e ↦ scaled_wire_cost_le (hb e).2 (hw e).2)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Width
section
/-!
# Mean width of a finite Euclidean configuration

We use the Gaussian normalization of the manuscript. The first variation when a
site leaves the origin is an integral over the directions supported at the origin.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support function of a finite nonempty set of sites. -/
def support (S : Finset E) (hS : S.Nonempty) (u : E) : ℝ :=
  S.sup' hS (fun x ↦ ⟪u, x⟫)

theorem support_insert (S : Finset E) (hS : S.Nonempty) (v u : E) :
    support (insert v S) (Finset.insert_nonempty v S) u =
      max ⟪u, v⟫ (support S hS u) :=
  Finset.sup'_insert hS _

theorem support_smul (S : Finset E) (hS : S.Nonempty) (u : E) {a : ℝ} (ha : 0 ≤ a) :
    support (S.image (a • ·)) (hS.image _) u = a * support S hS u := by
  unfold support
  rw [Finset.sup'_image]
  simpa only [Function.comp_apply, real_inner_smul_right] using
    (Finset.apply_sup'_eq_sup'_comp hS (a * ·)
      (fun b c ↦ mul_max_of_nonneg b c ha) (f := fun x ↦ ⟪u, x⟫)).symm

theorem support_nonneg_of_zero_mem {S : Finset E} (h0 : 0 ∈ S) (u : E) :
    0 ≤ support S ⟨0, h0⟩ u := by
  simpa only [support, inner_zero_right] using S.le_sup' (fun x ↦ ⟪u, x⟫) h0

/-- Directions at which the origin supports the given configuration. -/
def normalConeAtZero (S : Finset E) : Set E :=
  {u | ∀ x ∈ S, ⟪u, x⟫ ≤ 0}

theorem mem_normalConeAtZero_iff {S : Finset E} (h0 : 0 ∈ S) (u : E) :
    u ∈ normalConeAtZero S ↔ support S ⟨0, h0⟩ u = 0 := by
  change (∀ x ∈ S, ⟪u, x⟫ ≤ 0) ↔ _
  rw [← Finset.sup'_le_iff ⟨0, h0⟩ (fun x ↦ ⟪u, x⟫)]
  exact ⟨(le_antisymm · (support_nonneg_of_zero_mem h0 u)), Eq.le⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem measurableSet_normalConeAtZero (S : Finset E) : MeasurableSet (normalConeAtZero S) := by
  have heq : normalConeAtZero S = ⋂ x ∈ (S : Set E), {u : E | ⟪u, x⟫ ≤ 0} := by
    ext
    simp [normalConeAtZero]
  rw [heq]
  exact .biInter S.countable_toSet fun x _ ↦
    measurableSet_le (f := fun u : E ↦ ⟪u, x⟫) (by fun_prop) measurable_const

/-- Gaussian mean width, normalized to give a segment its Euclidean length. -/
def meanWidth (S : Finset E) (hS : S.Nonempty) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ u, support S hS u ∂stdGaussian E

theorem integrable_support (S : Finset E) (hS : S.Nonempty) :
    Integrable (support S hS) (stdGaussian E) := by
  have heq : support S hS = S.sup' hS (fun x u ↦ ⟪u, x⟫) := by
    funext u
    exact (Finset.sup'_apply hS (fun (x u : E) ↦ ⟪u, x⟫) u).symm
  rw [heq]
  refine Finset.sup'_induction hS _ (p := fun f : E → ℝ ↦ Integrable f (stdGaussian E))
    (fun _ hf _ hg ↦ hf.sup hg) (fun x _ ↦ ?_)
  exact (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const x

omit [BorelSpace E] in
theorem meanWidth_smul (S : Finset E) (hS : S.Nonempty) {a : ℝ} (ha : 0 ≤ a) :
    meanWidth (S.image (a • ·)) (hS.image _) = a * meanWidth S hS := by
  simp only [meanWidth, support_smul S hS _ ha, integral_const_mul, ← mul_assoc]
  rw [mul_comm (Real.sqrt _)]

/-- The exact width increment upon adjoining a site to a dilation. -/
theorem meanWidth_insert_smul_sub (S : Finset E) (hS : S.Nonempty) (v : E)
    {a : ℝ} (ha : 0 ≤ a) :
    meanWidth (insert v (S.image (a • ·))) (Finset.insert_nonempty _ _) -
      meanWidth (S.image (a • ·)) (hS.image _) =
    Real.sqrt (2 * Real.pi) *
      ∫ u, max (⟪u, v⟫ - a * support S hS u) 0 ∂stdGaussian E := by
  unfold meanWidth
  rw [← mul_sub, ← integral_sub (integrable_support _ _) (integrable_support _ _)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [support_insert _ (hS.image _), support_smul S hS u ha]
  rcases le_total ⟪u, v⟫ (a * support S hS u) with h | h
  · simp [max_eq_right h, max_eq_right (sub_nonpos.mpr h)]
  · simp [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]

private theorem tendsto_max_sub_mul (b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun a : ℝ ↦ max (b - a * s) 0) atTop
      (𝓝 (if s = 0 then max b 0 else 0)) := by
  by_cases h : s = 0
  · simp [h]
  · simp only [h, ite_false]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (b / s)] with a ha
    exact (max_eq_right (sub_nonpos.mpr ((div_le_iff₀ (lt_of_le_of_ne hs (Ne.symm h))).mp ha))).symm

/-- The large-dilation limit in the width-marginal formula, using the equivalent
Gaussian integral of the support function. -/
theorem tendsto_meanWidth_insert_smul_sub {S : Finset E} (h0 : 0 ∈ S) (v : E) :
    Tendsto (fun a : ℝ ↦
      meanWidth (insert v (S.image (a • ·))) (Finset.insert_nonempty _ _) -
        meanWidth (S.image (a • ·)) (Finset.Nonempty.image ⟨0, h0⟩ _)) atTop
      (𝓝 (Real.sqrt (2 * Real.pi) *
        ∫ u in normalConeAtZero S, max ⟪u, v⟫ 0 ∂stdGaussian E)) := by
  have hS : S.Nonempty := ⟨0, h0⟩
  have hv : Integrable (fun u : E ↦ ⟪u, v⟫) (stdGaussian E) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const v
  rw [← integral_indicator (measurableSet_normalConeAtZero S)]
  apply Filter.Tendsto.congr' _ (tendsto_const_nhds.mul
    (tendsto_integral_filter_of_dominated_convergence (fun u : E ↦ max ⟪u, v⟫ 0)
      (μ := stdGaussian E) (F := fun (a : ℝ) u ↦ max (⟪u, v⟫ - a * support S hS u) 0)
      ?_ ?_ (hv.sup (integrable_const 0)) ?_))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    exact (meanWidth_insert_smul_sub S hS v ha).symm
  · exact .of_forall fun a ↦
      ((hv.sub ((integrable_support S hS).const_mul a)).sup (integrable_const 0)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    refine ae_of_all _ fun u ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (sub_le_self _ (mul_nonneg ha (support_nonneg_of_zero_mem h0 u))) le_rfl
  · refine ae_of_all _ fun u ↦ ?_
    simpa only [Set.indicator_apply, mem_normalConeAtZero_iff h0] using
      tendsto_max_sub_mul ⟪u, v⟫ (support_nonneg_of_zero_mem h0 u)

/-- Right derivative at the instant when the added site separates from the origin. -/
theorem hasDerivWithinAt_meanWidth_insert {S : Finset E} (h0 : 0 ∈ S) (v : E) :
    HasDerivWithinAt
      (fun h : ℝ ↦ meanWidth (insert (h • v) S) (Finset.insert_nonempty _ _))
      (Real.sqrt (2 * Real.pi) *
        ∫ u in normalConeAtZero S, max ⟪u, v⟫ 0 ∂stdGaussian E) (Set.Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi]
  apply ((tendsto_meanWidth_insert_smul_sub h0 v).comp tendsto_inv_nhdsGT_zero).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : (0 : ℝ) < h := hh
  have hS : S.Nonempty := ⟨0, h0⟩
  have hmove := meanWidth_smul (insert (h • v) S) (Finset.insert_nonempty _ _)
    (inv_nonneg.mpr hp.le)
  simp only [Finset.image_insert, inv_smul_smul₀ hp.ne'] at hmove
  simp only [Function.comp_apply, slope_def_field, zero_smul, Finset.insert_eq_of_mem h0,
    sub_zero, hmove, meanWidth_smul S hS (inv_nonneg.mpr hp.le)]
  ring

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.WidthLimit
section
/-! # Continuity of Gaussian mean width for finite configurations -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {A E : Type*} [Fintype A] [Nonempty A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Mean width converges when each site of a fixed finite configuration converges.
The limiting configuration may have coincident sites. -/
theorem tendsto_meanWidth_image [DecidableEq E] {f : ℕ → A → E} {g : A → E}
    (hf : ∀ i, Tendsto (fun n ↦ f n i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ meanWidth (Finset.univ.image (f n)) (Finset.univ_nonempty.image _))
      atTop (𝓝 (meanWidth (Finset.univ.image g) (Finset.univ_nonempty.image _))) := by
  let R := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖g i‖ + 1
  have hR : ∀ᶠ n in atTop, ∀ i, ‖f n i‖ ≤ R := by
    apply eventually_all.mpr
    intro i
    have hi : ‖g i‖ < ‖g i‖ + 1 := lt_add_one _
    filter_upwards [(hf i).norm.eventually_lt_const hi] with n hn
    exact hn.le.trans (Finset.le_sup' (fun j ↦ ‖g j‖ + 1) (Finset.mem_univ i))
  unfold meanWidth
  apply tendsto_const_nhds.mul
  apply tendsto_integral_filter_of_dominated_convergence (fun u : E ↦ ‖u‖ * R)
  · exact .of_forall fun n ↦ (integrable_support _ _).aestronglyMeasurable
  · filter_upwards [hR] with n hn
    refine ae_of_all _ fun u ↦ ?_
    simp only [support, Finset.sup'_image, Function.comp_apply]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ ⟪u, f n i⟫)
    rw [hi]
    exact (norm_inner_le_norm u (f n i)).trans (mul_le_mul_of_nonneg_left (hn i) (norm_nonneg u))
  · exact (IsGaussian.integrable_fun_id (μ := stdGaussian E)).norm.mul_const R
  · refine ae_of_all _ fun u ↦ ?_
    simp only [support, Finset.sup'_image, Function.comp_apply]
    exact Tendsto.finset_sup'_nhds_apply Finset.univ_nonempty
      fun i _ ↦ tendsto_const_nhds.inner (hf i)

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0043x0
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.DualNorming
section
/-! # Norming by derivatives of the norm

The derivative of a norm at any nonzero differentiability point also occurs
at the normalization of that point. In finite dimension these derivatives
approximate the norm of every vector from below.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Real


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivatives of the norm at its differentiable unit vectors. -/
def smoothNormDerivatives (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (E →L[ℝ] ℝ) :=
  {f | ∃ x : E, ‖x‖ = 1 ∧ HasFDerivAt (fun z : E => ‖z‖) f x}

theorem smoothNormDerivatives_norm_le_one {f : E →L[ℝ] ℝ}
    (hf : f ∈ smoothNormDerivatives E) : ‖f‖ ≤ 1 := by
  obtain ⟨x, _, hx⟩ := hf
  rw [← hx.fderiv]
  exact NNReal.coe_one ▸ norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm (E := E))

theorem exists_smoothNormDerivative_gt [FiniteDimensional ℝ E] [Nontrivial E]
    (v : E) {r : ℝ} (hr : r < ‖v‖) :
    ∃ f ∈ smoothNormDerivatives E, r < f v := by
  obtain ⟨x, hxv, hx⟩ := Metric.dense_iff.mp (dense_differentiableAt_norm (E := E))
    v ((‖v‖ - r) / 2) (by linarith)
  change DifferentiableAt ℝ (fun z : E => ‖z‖) x at hx
  have hx0 : x ≠ 0 := fun h => not_differentiableAt_norm_zero E (h ▸ hx)
  let f := fderiv ℝ (fun z : E => ‖z‖) x
  have hmem : f ∈ smoothNormDerivatives E :=
    ⟨‖x‖⁻¹ • x, norm_smul_inv_norm (𝕜 := ℝ) hx0,
      hx.hasFDerivAt.hasFDerivAt_norm_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hx0))⟩
  refine ⟨f, hmem, ?_⟩
  have hdiff : f (x - v) ≤ ‖x - v‖ := calc
    f (x - v) ≤ ‖f (x - v)‖ := le_norm_self _
    _ ≤ ‖f‖ * ‖x - v‖ := f.le_opNorm _
    _ ≤ 1 * ‖x - v‖ := by gcongr; exact smoothNormDerivatives_norm_le_one hmem
    _ = ‖x - v‖ := one_mul _
  rw [map_sub, show f x = ‖x‖ from hx.fderiv_norm_self] at hdiff
  rw [Metric.mem_ball, dist_eq_norm] at hxv
  have htri := norm_sub_norm_le v x
  rw [norm_sub_rev] at htri
  linarith

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.DualHull
section
/-! # The closed convex hull of norming functionals

In finite dimension every linear functional on the dual is evaluation at a
vector. Separation then shows that the dual unit ball is contained in the
closed convex hull of any family which recovers the norm pointwise.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem mem_closure_convexHull_of_norming {S : Set (E →L[ℝ] ℝ)}
    (hS : ∀ x : E, ∀ r < ‖x‖, ∃ g ∈ S, r < g x) {f : E →L[ℝ] ℝ} (hf : ‖f‖ ≤ 1) :
    f ∈ closure (convexHull ℝ S) := by
  by_contra hout
  obtain ⟨L, r, hsep, hr⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ S).closure isClosed_closure hout
  let L' : Module.Dual ℝ (Module.Dual ℝ E) :=
    L.toLinearMap.comp LinearMap.toContinuousLinearMap.toLinearMap
  let x := (Module.evalEquiv ℝ E).symm L'
  have heval (g : E →L[ℝ] ℝ) : g x = L g :=
    Module.apply_evalEquiv_symm_apply ℝ E g.toLinearMap L'
  have hfx : f x ≤ ‖x‖ := calc
    f x ≤ ‖f x‖ := le_abs_self _
    _ ≤ 1 * ‖x‖ := f.le_of_opNorm_le hf x
    _ = ‖x‖ := one_mul _
  rw [← heval f] at hr
  obtain ⟨g, hg, hrg⟩ := hS x r (hr.trans_le hfx)
  rw [heval g] at hrg
  exact (hsep g (subset_closure (subset_convexHull ℝ S hg))).not_gt hrg

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Dual
section
/-!
# Extending the crossing inequality to the dual ball

For fixed weights the sum of the squared norms on the two crossing cuts is jointly
convex and continuous. It therefore obeys any uniform bound on the product
of the closed convex hulls of the test functionals.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A uniform crossing bound on test vectors extends to their closed convex hull. -/
theorem crossingBound_closure_convexHull (S : Set E) (t u C : ℝ)
    (h : ∀ f ∈ S, ∀ g ∈ S, ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ C)
    {f g : E} (hf : f ∈ closure (convexHull ℝ S)) (hg : g ∈ closure (convexHull ℝ S)) :
    ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ C := by
  let plus : E × E →ₗ[ℝ] E := t • LinearMap.fst ℝ E E + u • LinearMap.snd ℝ E E
  let minus : E × E →ₗ[ℝ] E := t • LinearMap.fst ℝ E E - u • LinearMap.snd ℝ E E
  let A := {p : E × E | ‖t • p.1 + u • p.2‖ ^ 2 + ‖t • p.1 - u • p.2‖ ^ 2 ≤ C}
  have hsq : ConvexOn ℝ univ (fun x : E ↦ ‖x‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2
  have hplus : ConvexOn ℝ univ (fun p : E × E ↦ ‖plus p‖ ^ 2) := hsq.comp_linearMap plus
  have hminus : ConvexOn ℝ univ (fun p : E × E ↦ ‖minus p‖ ^ 2) := hsq.comp_linearMap minus
  have hc : Convex ℝ A := by
    simpa [A, plus, minus] using (hplus.add hminus).convex_le C
  have hclosed : IsClosed A := isClosed_le (by fun_prop) continuous_const
  have hp : (f, g) ∈ closure (convexHull ℝ (S ×ˢ S)) := by
    rw [convexHull_prod, closure_prod_eq]
    exact ⟨hf, hg⟩
  have hs : S ×ˢ S ⊆ A := fun {p} hmem ↦ h p.1 hmem.1 p.2 hmem.2
  exact closure_minimal (convexHull_min hs hc) hclosed hp

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- The dual unit ball is the closed convex hull of the derivatives at smooth unit vectors. -/
theorem closure_convexHull_smoothNormDerivatives :
    closure (convexHull ℝ (smoothNormDerivatives E)) = Metric.closedBall 0 1 := by
  apply Subset.antisymm
  · apply closure_minimal _ Metric.isClosed_closedBall
    apply convexHull_min _ (convex_closedBall ..)
    intro f hf
    simpa using smoothNormDerivatives_norm_le_one hf
  · exact fun _ hf ↦ mem_closure_convexHull_of_norming
      (fun x _ hr ↦ exists_smoothNormDerivative_gt x hr) (by simpa using hf)

/-- The crossing-dual inequality at smooth unit vectors controls all dual vectors
of norm at most one, with the same weights and bound. -/
theorem dualBall_crossingBound_of_smooth (t u : ℝ)
    (h : ∀ (x y : E) (f g : E →L[ℝ] ℝ), ‖x‖ = 1 → ‖y‖ = 1 →
      HasFDerivAt (fun z : E ↦ ‖z‖) f x → HasFDerivAt (fun z : E ↦ ‖z‖) g y →
      ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2))
    (f g : E →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) := by
  apply crossingBound_closure_convexHull (smoothNormDerivatives E) t u
  · rintro a ⟨x, hx, ha⟩ b ⟨y, hy, hb⟩
    exact h x y a b hx hy ha hb
  · simpa [closure_convexHull_smoothNormDerivatives] using hf
  · simpa [closure_convexHull_smoothNormDerivatives] using hg

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Increment
section
/-!
# Intersecting submodularity of diagonal prices

The proof of Lemma `lem:submod` in the manuscript uses two integer weight
specializations to obtain a one-site inequality. We verify the weights on
their specified supports and the telescoping argument for finite sets.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset

section Increments

variable {α : Type*} [DecidableEq α] (δ : Finset α → ℝ)

/-- The one-site inequality (equation `eq:width-increment`). -/
def DiminishingIncrements : Prop :=
  ∀ ⦃I A : Finset α⦄ ⦃z : α⦄, I.Nonempty → I ⊆ A → z ∉ A →
    δ (insert z A) - δ A ≤ δ (insert z I) - δ I

/-- The price inequality for finite sets with nonempty intersection. -/
def IntersectingSubmodular : Prop :=
  ∀ ⦃A B : Finset α⦄, (A ∩ B).Nonempty → δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B

variable {δ}

/-- Adjoin a finite family of new sites successively to both sets. -/
theorem diminishingIncrements_union (h : DiminishingIncrements δ)
    {I A : Finset α} (hne : I.Nonempty) (hIA : I ⊆ A)
    (S : Finset α) (hdis : Disjoint S A) :
    δ (A ∪ S) - δ A ≤ δ (I ∪ S) - δ I := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert z S hz ih =>
    obtain ⟨hzA, hSA⟩ := Finset.disjoint_insert_left.mp hdis
    have step := h (I := I ∪ S) (A := A ∪ S) (z := z) (hne.mono (Finset.subset_union_left (s₂ := S)))
      (Finset.union_subset_union hIA (Finset.Subset.refl S))
      (by simpa only [Finset.mem_union, not_or] using And.intro hzA hz)
    rw [Finset.union_insert, Finset.union_insert]
    linarith [ih hSA]

/-- Intersecting submodularity is equivalent to the one-site increment inequality. -/
theorem intersectingSubmodular_iff_diminishingIncrements :
    IntersectingSubmodular δ ↔ DiminishingIncrements δ := by
  constructor
  · intro h I A z hI hIA hz
    have hinter : A ∩ insert z I = I := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      grind
    have hunion : A ∪ insert z I = insert z A := by
      rw [Finset.union_insert, Finset.union_eq_left.mpr hIA]
    have h' := h (A := A) (B := insert z I) (by simpa only [hinter] using hI)
    rw [hinter, hunion] at h'
    linarith
  · intro h A B hAB
    have h' := diminishingIncrements_union h hAB Finset.inter_subset_left
      (B \ A) Finset.sdiff_disjoint
    have heq : (A ∩ B) ∪ (B \ A) = B := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      grind
    rw [heq, Finset.union_sdiff_self_eq_union] at h'
    linarith

end Increments

section IntegerWeights

variable {ι : Type*} [Fintype ι]

/-- On the support selected by coefficient extraction, the first local
weights sum to `(g - h)²`. Here `ι` indexes the sites other than site 1. -/
theorem firstWeight_eq_sq (g h v₁ : ℤ) (v : ι → ℤ)
    (hs : g = h + ∑ j, v j - Fintype.card ι * v₁) :
    g ^ 2 + (-h ^ 2 + 2 * h * (Fintype.card ι * v₁)) +
      ∑ j, -(2 * h * v j) = (g - h) ^ 2 := by
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hs]
  ring

/-- The first specialization retains precisely `g = h`. -/
theorem firstWeight_eq_zero_iff (g h v₁ : ℤ) (v : ι → ℤ)
    (hs : g = h + ∑ j, v j - Fintype.card ι * v₁) :
    g ^ 2 + (-h ^ 2 + 2 * h * (Fintype.card ι * v₁)) +
      ∑ j, -(2 * h * v j) = 0 ↔ g = h := by
  rw [firstWeight_eq_sq g h v₁ v hs]
  simp [sub_eq_zero]

/-- On the remaining support, the second local weights also sum to a
sum of squares in the integers. -/
theorem secondWeight_eq_sum_sq (v₁ : ℤ) (v : ι → ℤ)
    (hs : ∑ j, v j = Fintype.card ι * v₁) :
    ∑ j, v j ^ 2 - Fintype.card ι * v₁ ^ 2 = ∑ j, (v j - v₁) ^ 2 := by
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [mul_right_comm (2 : ℤ) _ v₁]
  rw [← Finset.mul_sum, hs]
  simp
  ring

/-- The second specialization retains precisely the common choices of all labels. -/
theorem secondWeight_eq_zero_iff (v₁ : ℤ) (v : ι → ℤ)
    (hs : ∑ j, v j = Fintype.card ι * v₁) :
    ∑ j, v j ^ 2 - Fintype.card ι * v₁ ^ 2 = 0 ↔ ∀ j, v j = v₁ := by
  rw [secondWeight_eq_sum_sq v₁ v hs, Finset.sum_sq_eq_zero_iff]
  simp [sub_eq_zero]

end IntegerWeights

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IncrementDegeneration
section
/-!
# Local diagonal specializations for the common-label increment

After coefficient extraction, the surviving coordinates satisfy an integer
equation. Two successive local rescalings, with Laurent powers allowed at
the individual sites, give polynomial curves on this support. Their final
value at zero is the coefficient of the product of two independent diagonals.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Polynomial

section

private theorem exists_weight_polynomial (F : Type*) [Field F]
    (S T : Prop) [Decidable S] [Decidable T] (e : ℤ) (hne : S → 0 ≤ e)
    (hz : S ∧ e = 0 ↔ T) :
    ∃ P : F[X], (∀ t : F, t ≠ 0 → P.eval t = (if S then 1 else 0) * t ^ e) ∧
      P.eval 0 = if T then 1 else 0 := by
  by_cases hS : S
  · refine ⟨X ^ e.toNat, ?_, ?_⟩
    · intro t _
      simp only [eval_X_pow, hS, ite_true, one_mul]
      rw [← zpow_natCast, Int.toNat_of_nonneg (hne hS)]
    · by_cases he : e = 0
      · simp [he, hz.mp ⟨hS, he⟩]
      · have he' : e.toNat ≠ 0 := by have := hne hS; omega
        have hT : ¬T := fun h ↦ he (hz.mpr h).2
        simp [zero_pow he', hT]
  · have hT : ¬T := fun h ↦ hS (hz.mpr h).1
    exact ⟨0, by simp [hS], by simp [hT]⟩

private theorem zpow_sum_eq_prod {F ι : Type*} [Field F] (t : F) (ht : t ≠ 0)
    (s : Finset ι) (w : ι → ℤ) : t ^ (∑ j ∈ s, w j) = ∏ j ∈ s, t ^ w j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [hj, zpow_add₀ ht, ih]

/-- The first polynomial path uses the local rescalings at the new site, at
site 1 and at the remaining sites, respectively. Its fiber at zero enforces
`g = h` and the averaging equation on the old intersection. -/
theorem firstDiagonalSpecialization (F : Type*) [Field F] {ι : Type*} [Fintype ι]
    (g h a : ℤ) (v : ι → ℤ) :
    ∃ P : F[X],
      (∀ t : F, t ≠ 0 → P.eval t =
        (if g = h + ∑ j, v j - Fintype.card ι * a then 1 else 0) *
          (t ^ (g ^ 2) * t ^ (-h ^ 2 + 2 * h * (Fintype.card ι * a)) *
            ∏ j, t ^ (-(2 * h * v j)))) ∧
      P.eval 0 = if g = h ∧ ∑ j, v j = Fintype.card ι * a then 1 else 0 := by
  let e := g ^ 2 + (-h ^ 2 + 2 * h * (Fintype.card ι * a)) + ∑ j, -(2 * h * v j)
  have hweight (hs : g = h + ∑ j, v j - Fintype.card ι * a) : e = (g - h) ^ 2 :=
    firstWeight_eq_sq g h a v hs
  obtain ⟨P, hP, hP₀⟩ := exists_weight_polynomial F
    (g = h + ∑ j, v j - Fintype.card ι * a)
    (g = h ∧ ∑ j, v j = Fintype.card ι * a) e
    (fun hs ↦ hweight hs ▸ sq_nonneg _) (by
      constructor
      · rintro ⟨hs, he⟩
        obtain heq := (firstWeight_eq_zero_iff g h a v hs).mp he
        exact ⟨heq, by linarith⟩
      · rintro ⟨heq, hc⟩
        have hs : g = h + ∑ j, v j - Fintype.card ι * a := by rw [hc, add_sub_cancel_right, heq]
        exact ⟨hs, (firstWeight_eq_zero_iff g h a v hs).mpr heq⟩)
  refine ⟨P, fun t ht ↦ ?_, hP₀⟩
  rw [hP t ht]
  simp only [e, zpow_add₀ ht, zpow_sum_eq_prod t ht]

/-- On the first special fiber, a second local rescaling specializes to the
product of the common `h`-label diagonal and the independent common `a`-label
diagonal. Each listed power is local to a single site. -/
theorem secondDiagonalSpecialization (F : Type*) [Field F] {ι : Type*} [Fintype ι]
    (g h a : ℤ) (v : ι → ℤ) [Decidable (∀ j, v j = a)] :
    ∃ P : F[X],
      (∀ t : F, t ≠ 0 → P.eval t =
        (if g = h ∧ ∑ j, v j = Fintype.card ι * a then 1 else 0) *
          (t ^ (-(Fintype.card ι : ℤ) * a ^ 2) * ∏ j, t ^ (v j ^ 2))) ∧
      P.eval 0 = if g = h ∧ ∀ j, v j = a then 1 else 0 := by
  let e := -(Fintype.card ι : ℤ) * a ^ 2 + ∑ j, v j ^ 2
  have hweight (hc : ∑ j, v j = Fintype.card ι * a) : e = ∑ j, (v j - a) ^ 2 := by
    rw [← secondWeight_eq_sum_sq a v hc]
    dsimp [e]
    ring
  obtain ⟨P, hP, hP₀⟩ := exists_weight_polynomial F
    (g = h ∧ ∑ j, v j = Fintype.card ι * a) (g = h ∧ ∀ j, v j = a) e
    (fun hs ↦ hweight hs.2 ▸ Finset.sum_nonneg (fun j _ ↦ sq_nonneg _)) (by
      constructor
      · rintro ⟨⟨hg, hc⟩, he⟩
        refine ⟨hg, ?_⟩
        rw [hweight hc, Finset.sum_sq_eq_zero_iff] at he
        simpa [sub_eq_zero] using he
      · rintro ⟨hg, hv⟩
        have hc : ∑ j, v j = Fintype.card ι * a := by simp [hv]
        exact ⟨⟨hg, hc⟩, by simp [hweight hc, hv]⟩)
  refine ⟨P, fun t ht ↦ ?_, hP₀⟩
  rw [hP t ht]
  simp only [e, zpow_add₀ ht, zpow_sum_eq_prod t ht]

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IncrementLimit
section
/-! # Passing from finite diagonal labels to the one-site increment inequality -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- The finite diagonal comparison for labels of size `q` implies the one-site
increment bound. Here `a, az, i, iz` are the prices of `A, A ∪ {z}, I, I ∪ {z}`
respectively. Restricting to `q = 2^n` bounds the logarithmic overhead independently of `n`. -/
theorem priceIncrement_of_finite_diagonal {r : ℕ} (hr : 0 < r) {a az i iz : ℝ}
    (hiz : 0 ≤ iz)
    (hfinite : ∀ q : ℕ, 2 ≤ q →
      (az + i) * Real.logb 2 q ≤ a * Real.logb 2 q +
        iz * Real.logb 2 (2 * r * (q - 1) + 1 : ℕ)) :
    az - a ≤ iz - i := by
  by_contra! h
  have hgap : 0 < az + i - a - iz := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((iz * Real.logb 2 (2 * r : ℕ)) / (az + i - a - iz))
  let n := m + 1
  let q := 2 ^ n
  have hq : 2 ≤ q := by
    dsimp [q, n]
    rw [pow_succ]
    have : 0 < (2 : ℕ) ^ m := by positivity
    omega
  have hlogq : Real.logb 2 q = n := by
    simp [q, Nat.cast_pow, Real.logb_pow]
  have hsize : 2 * r * (q - 1) + 1 ≤ 2 * r * q := by
    have heq : q = (q - 1) + 1 := by omega
    conv_rhs => rw [heq, Nat.mul_add, Nat.mul_one]
    omega
  have hlogL : Real.logb 2 (2 * r * (q - 1) + 1 : ℕ) ≤
      Real.logb 2 (2 * r : ℕ) + n := by
    rw [← hlogq, ← Real.logb_mul (by positivity) (by positivity)]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact_mod_cast hsize
  have hcomp := (hfinite q hq).trans (add_le_add_right (mul_le_mul_of_nonneg_left hlogL hiz) _)
  rw [hlogq] at hcomp
  have hlarge : iz * Real.logb 2 (2 * r : ℕ) < n * (az + i - a - iz) := by
    exact (div_lt_iff₀ hgap).mp (hm.trans_le (by exact_mod_cast Nat.le_succ m))
  linarith

/-- Intersecting submodularity follows from the finite diagonal comparison on
overlaps of at least two sites, and the single wire bound on one-site overlaps.
The two cases are those in the proof of Lemma `lem:submod`. -/
theorem intersectingSubmodular_of_finite_diagonal {α : Type*} [DecidableEq α]
    (δ : Finset α → ℝ)
    (hnonneg : ∀ S : Finset α, S.Nonempty → 0 ≤ δ S)
    (hsingle : ∀ x : α, δ {x} = 0)
    (hwire : ∀ (A : Finset α) (x z : α), x ∈ A → z ∉ A →
      δ (insert z A) ≤ δ A + δ {x, z})
    (hfinite : ∀ (I A : Finset α) (z : α), 2 ≤ I.card → I ⊆ A → z ∉ A →
      ∀ q : ℕ, 2 ≤ q →
        (δ (insert z A) + δ I) * Real.logb 2 q ≤ δ A * Real.logb 2 q +
          δ (insert z I) * Real.logb 2 (2 * I.card * (q - 1) + 1 : ℕ)) :
    IntersectingSubmodular δ := by
  apply intersectingSubmodular_iff_diminishingIncrements.mpr
  intro I A z hI hIA hz
  have hcard := Finset.card_pos.mpr hI
  by_cases htwo : 2 ≤ I.card
  · exact priceIncrement_of_finite_diagonal hcard (hnonneg _ (Finset.insert_nonempty _ _))
      (hfinite I A z htwo hIA hz)
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show I.card = 1 by omega)
    have hw := hwire A x z (hIA (Finset.mem_singleton_self x)) hz
    rw [hsingle, sub_zero, Finset.pair_comm z x]
    linarith

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpineConditioning
section
/-!
# Conditioning a finite family of tips on a spine

These are the finite, deterministic inequalities used before taking
expectations in the proof of Theorem `thm:student`. Tips may coincide with each other or
with points of the spine.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {α ι : Type*} [DecidableEq α] {δ : Finset α → ℝ}

/-- The price of adding all the tips to the spine is bounded by the
sum of their individual increments at the spine. -/
theorem conditioning_union_image_le_of_nonempty
    (hmono : ∀ ⦃S T : Finset α⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ) {B : Finset α} (hB : B.Nonempty)
    (s : Finset ι) (tip : ι → α) :
    δ (B ∪ s.image tip) ≤ δ B + ∑ i ∈ s, (δ (insert (tip i) B) - δ B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.image_insert, Finset.union_insert, Finset.sum_insert hi]
    by_cases hx : tip i ∈ B ∪ s.image tip
    · rw [Finset.insert_eq_of_mem hx]
      have hinc : δ B ≤ δ (insert (tip i) B) := hmono hB (Finset.subset_insert _ _)
      linarith
    · have hinc := intersectingSubmodular_iff_diminishingIncrements.mp hsub
          (I := B) (A := B ∪ s.image tip) hB Finset.subset_union_left hx
      linarith

/-- Conditioning with monotonicity on all finite sets. -/
theorem conditioning_union_image_le (hmono : Monotone δ)
    (hsub : IntersectingSubmodular δ) {B : Finset α} (hB : B.Nonempty)
    (s : Finset ι) (tip : ι → α) :
    δ (B ∪ s.image tip) ≤ δ B + ∑ i ∈ s, (δ (insert (tip i) B) - δ B) :=
  conditioning_union_image_le_of_nonempty (fun _ _ _ h => hmono h) hsub hB s tip

/-- The conditioning bound for the tips alone, including repeated tips. -/
theorem conditioning_image_le (hmono : Monotone δ)
    (hsub : IntersectingSubmodular δ) {B : Finset α} (hB : B.Nonempty)
    (s : Finset ι) (tip : ι → α) :
    δ (s.image tip) ≤ δ B + ∑ i ∈ s, (δ (insert (tip i) B) - δ B) :=
  (hmono Finset.subset_union_right).trans (conditioning_union_image_le hmono hsub hB s tip)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookIndependence
section
/-!
# Independence across the two doubled cubes

This is the finite-set argument in equation `eq:book-independence`. A
diagonal price is defined on nonempty finite sets. The overlap of the
two pages contains the corners of the common inner cube.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {α : Type*} [DecidableEq α] {δ : Finset α → ℝ}

/-- For a monotone price, intersecting submodularity gives diminishing
returns for adjoining any finite set, including sets that meet the base. -/
theorem intersectingSubmodular_union_increment (hs : IntersectingSubmodular δ)
    (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    {I A : Finset α} (hne : I.Nonempty) (hIA : I ⊆ A) (S : Finset α) :
    δ (A ∪ S) - δ A ≤ δ (I ∪ S) - δ I := by
  have hI : I ⊆ A ∩ (I ∪ S) := Finset.subset_inter hIA Finset.subset_union_left
  have hh := hs (hne.mono hI)
  rw [← Finset.union_assoc, Finset.union_eq_left.mpr hIA] at hh
  linarith [hm hne hI]

/-- In both larger cubes, adjoining the inner corners and finitely many points
of the cube to its outer corners has price at most `2D`. The inner corners have price
`D`, and all corners together have price at least `3D`. These corner prices imply the
book independence equation for the finite sets `L` and `N`. -/
theorem book_independence_of_corner_bounds (hs : IntersectingSubmodular δ)
    (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (K B C L N : Finset α) (hK : K.Nonempty) (D : ℝ)
    (hinner : δ K = D) (hleft : δ (K ∪ L ∪ B) ≤ 2 * D)
    (hright : δ (K ∪ N ∪ C) ≤ 2 * D) (hboth : 3 * D ≤ δ (K ∪ B ∪ C)) :
    δ (K ∪ L ∪ N) = δ (K ∪ L) + δ (K ∪ N) - δ K := by
  have hL := intersectingSubmodular_union_increment hs hm hK
    (Finset.subset_union_left (s₁ := K) (s₂ := L)) N
  have hB := intersectingSubmodular_union_increment hs hm
    (hK.mono (Finset.subset_union_left (s₂ := L)))
    (Finset.subset_union_left (s₁ := K ∪ L) (s₂ := N)) B
  have hNC : K ∪ N ⊆ K ∪ L ∪ N ∪ B := by
    apply Finset.union_subset
    · exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
    · exact Finset.subset_union_right.trans Finset.subset_union_left
  have hC := intersectingSubmodular_union_increment hs hm
    (hK.mono (Finset.subset_union_left (s₂ := N))) hNC C
  have hcover : K ∪ B ∪ C ⊆ K ∪ L ∪ N ∪ B ∪ C := by
    exact Finset.union_subset_union_left
      (Finset.union_subset_union_left
        (Finset.subset_union_left.trans Finset.subset_union_left))
  have lower := hm (hK.mono (Finset.subset_union_left.trans Finset.subset_union_left)) hcover
  linarith

/-- In both larger cubes, adjoining the inner corners and finitely many points
of the cube to its outer corners has price `2D`. The inner corners have price
`D`, and all corners together have price `3D`. These corner prices imply the
book independence equation for the finite sets `L` and `N`. -/
theorem book_independence (hs : IntersectingSubmodular δ)
    (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (K B C L N : Finset α) (hK : K.Nonempty) (D : ℝ)
    (hinner : δ K = D) (hleft : δ (K ∪ L ∪ B) = 2 * D)
    (hright : δ (K ∪ N ∪ C) = 2 * D) (hboth : δ (K ∪ B ∪ C) = 3 * D) :
    δ (K ∪ L ∪ N) = δ (K ∪ L) + δ (K ∪ N) - δ K :=
  book_independence_of_corner_bounds hs hm K B C L N hK D hinner hleft.le hright.le hboth.ge

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SegmentAdditivity
section
/-! # Adding a segment to a polytope

The homogeneous-flat part of the flat diagonal law glues together translated
vertex lists along the direction of a segment. Intersecting submodularity
controls the price of every successive translate.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [DecidableEq E]

private def translates (S : Finset E) (v : E) : ℕ → Finset E
  | 0 => S
  | n + 1 => S ∪ (translates S v n + {v})

private theorem subset_translates (S : Finset E) (v : E) (n : ℕ) :
    S ⊆ translates S v n := by
  cases n with
  | zero => rfl
  | succ n => exact Finset.subset_union_left

private theorem mem_lastTranslate {S : Finset E} {x : E} (hx : x ∈ S) (v : E) (n : ℕ) :
    x + n • v ∈ translates S v n := by
  induction n with
  | zero => simpa [translates] using hx
  | succ n ih =>
    apply Finset.mem_union_right
    rw [succ_nsmul, ← add_assoc]
    exact Finset.add_mem_add ih (Finset.mem_singleton_self _)

private theorem price_translates_le (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (htrans : ∀ (S : Finset E), S.Nonempty → ∀ v : E, δ (S + {v}) = δ S)
    (hsubmod : IntersectingSubmodular δ) (S : Finset E) (hS : S.Nonempty) (v : E) (n : ℕ) :
    δ (translates S v n) ≤ δ S + n * (δ (S ∪ (S + {v})) - δ S) := by
  induction n with
  | zero => simp [translates]
  | succ n ih =>
    let P := translates S v n
    have hSP : S ⊆ P := subset_translates S v n
    have hP := hS.mono hSP
    let X := P + {v}
    let B := S ∪ (S + {v})
    have hSX : S + {v} ⊆ X := Finset.add_subset_add_right hSP
    have hSB : S + {v} ⊆ B := Finset.subset_union_right
    have hSI : S + {v} ⊆ X ∩ B := Finset.subset_inter hSX hSB
    have hS' : (S + {v}).Nonempty := hS.add (Finset.singleton_nonempty _)
    have hU : X ∪ B = translates S v (n+1) := by
      change X ∪ (S ∪ (S + {v})) = S ∪ X
      ext x
      simp only [Finset.mem_union]
      grind
    have hstep := hsubmod (A := X) (B := B) (hS'.mono hSI)
    have hinter := hmono hS' hSI
    have hX : δ X = δ P := htrans P hP v
    rw [hU, hX] at hstep
    rw [htrans S hS v] at hinter
    dsimp [B, P] at hstep
    push_cast
    linarith

variable [NormedSpace ℝ E]

/-- For a translation-invariant, monotone, intersecting-submodular price which is
subadditive for Minkowski addition and agrees with distance on pairs, adding
a segment of displacement `v` increases the price by exactly `‖v‖`. -/
theorem price_add_segment (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (htrans : ∀ (S : Finset E), S.Nonempty → ∀ v : E, δ (S + {v}) = δ S)
    (hsubmod : IntersectingSubmodular δ)
    (hsubadd : ∀ (S T : Finset E), S.Nonempty → T.Nonempty → δ (S + T) ≤ δ S + δ T)
    (hpair : ∀ x y : E, δ {x, y} = dist x y)
    (S : Finset E) (hS : S.Nonempty) (v : E) :
    δ (S + {0, v}) = δ S + ‖v‖ := by
  have hseg : S + {0, v} = S ∪ (S + {v}) := by
    rw [show ({0, v} : Finset E) = {0} ∪ {v} by simp, Finset.add_union]
    change S + 0 ∪ (S + {v}) = _
    rw [add_zero]
  apply le_antisymm
  · simpa [hpair] using hsubadd S {0, v} hS (Finset.insert_nonempty _ _)
  rw [hseg]
  obtain ⟨x, hx⟩ := hS
  by_contra! hlt
  have hgap : 0 < ‖v‖ - (δ (S ∪ (S + {v})) - δ S) := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (δ S / (‖v‖ - (δ (S ∪ (S + {v})) - δ S)))
  have hlarge := (div_lt_iff₀ hgap).mp hn
  have hupper := price_translates_le δ hmono htrans hsubmod S ⟨x, hx⟩ v n
  have hmem : ({x, x + n • v} : Finset E) ⊆ translates S v n := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨subset_translates S v n hx, mem_lastTranslate hx v n⟩
  have hlower := hmono (Finset.insert_nonempty _ _) hmem
  rw [hpair, dist_eq_norm', add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
    Real.norm_natCast] at hlower
  linarith

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PatchIncrement
section
/-! # Bounding the price of an insertion by its price on an inner patch -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical

/-- Monotonicity extends the one-site inequality to insertions already present in the
larger configuration. -/
theorem price_increment_le_of_subset {α : Type*} (δ : Finset α → ℝ)
    (hmono : ∀ ⦃S T : Finset α⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ) {I A : Finset α}
    (hI : I.Nonempty) (hIA : I ⊆ A) (z : α) :
    δ (insert z A) - δ A ≤ δ (insert z I) - δ I := by
  by_cases hz : z ∈ A
  · rw [Finset.insert_eq_of_mem hz, sub_self, sub_nonneg]
    exact hmono hI (Finset.subset_insert z I)
  · exact intersectingSubmodular_iff_diminishingIncrements.mp hsub hI hIA hz

/-- If every point of the patch lies in the convex hull of the configuration,
its insertion cost bounds the insertion cost for the whole configuration. -/
theorem price_increment_le_of_hull_patch {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ)
    {S P : Finset E}
    (hhull : ∀ T : Finset E, (T : Set E) ⊆ convexHull ℝ (S : Set E) → δ (S ∪ T) = δ S)
    (hP : P.Nonempty)
    (hPS : (P : Set E) ⊆ convexHull ℝ (S : Set E)) (z : E) :
    δ (insert z S) - δ S ≤ δ (insert z P) - δ P := by
  have h := price_increment_le_of_subset δ hmono hsub hP (Finset.subset_union_right (s₁ := S)) z
  rw [hhull P hPS] at h
  exact (sub_le_sub_right (hmono (Finset.insert_nonempty z S)
    (Finset.insert_subset_insert z Finset.subset_union_left)) _).trans h

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PatchContinuity
section
/-! # Continuity of the price of moving sites

An extra site can inherit a binary common label from any occupied site for the
cost of a single wire. Summing these relocation costs gives continuity even
when sites collide or approach the boundary of a convex patch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Classical Topology
section

variable {E ι : Type*} [PseudoMetricSpace E] {C : Set E}

private theorem patchPrice_sub_le (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ)
    (hpair : ∀ x ∈ C, ∀ y ∈ C, δ {x, y} = dist x y)
    (S : Finset ι) (hS : S.Nonempty) (x y : ι → E)
    (hx : ∀ i ∈ S, x i ∈ C) (hy : ∀ i ∈ S, y i ∈ C) :
    δ (S.image y) - δ (S.image x) ≤ ∑ i ∈ S, dist (x i) (y i) := by
  let B := S.image x
  have he : S.image y ⊆ B ∪ S.image y := Finset.subset_union_right
  have hupper := (hmono (hS.image _) he).trans
    (conditioning_union_image_le_of_nonempty hmono hsub (hS.image x) S y)
  refine (sub_le_iff_le_add'.mpr hupper).trans (Finset.sum_le_sum fun i hi => ?_)
  have hxi : {x i} ⊆ B := Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hi)
  have hsingle : δ {x i} = 0 := by simpa using hpair _ (hx i hi) _ (hx i hi)
  have h := price_increment_le_of_subset δ hmono hsub (Finset.singleton_nonempty _) hxi (y i)
  simpa only [hpair _ (hy i hi) _ (hx i hi), hsingle, sub_zero, dist_comm (y i)] using h

/-- Transport bound for a list of sites moving within the patch, with repetitions allowed. -/
theorem patchPrice_dist_le (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ)
    (hpair : ∀ x ∈ C, ∀ y ∈ C, δ {x, y} = dist x y)
    (S : Finset ι) (hS : S.Nonempty) (x y : ι → E)
    (hx : ∀ i ∈ S, x i ∈ C) (hy : ∀ i ∈ S, y i ∈ C) :
    dist (δ (S.image x)) (δ (S.image y)) ≤ ∑ i ∈ S, dist (x i) (y i) := by
  rw [Real.dist_eq, abs_le]
  constructor
  · linarith [patchPrice_sub_le δ hmono hsub hpair S hS x y hx hy]
  · simpa only [dist_comm] using patchPrice_sub_le δ hmono hsub hpair S hS y x hy hx

/-- A finite configuration moving continuously in a patch has a continuous diagonal price. -/
theorem continuousOn_price_image {A : Type*} [TopologicalSpace A] {I : Set A}
    (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsub : IntersectingSubmodular δ)
    (hpair : ∀ x ∈ C, ∀ y ∈ C, δ {x, y} = dist x y)
    (S : Finset ι) (hS : S.Nonempty) (f : ι → A → E)
    (hC : ∀ i ∈ S, ∀ t ∈ I, f i t ∈ C) (hf : ∀ i ∈ S, ContinuousOn (f i) I) :
    ContinuousOn (fun t => δ (S.image fun i => f i t)) I := by
  intro t ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (g := fun s => ∑ i ∈ S, dist (f i s) (f i t))
    (.of_forall fun _ => dist_nonneg)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact patchPrice_dist_le δ hmono hsub hpair S hS (fun i => f i s) (fun i => f i t)
      (fun i hi => hC i hi s hs) (fun i hi => hC i hi t ht)
  · simpa using tendsto_finsetSum S (fun i hi => tendsto_iff_dist_tendsto_zero.mp (hf i hi t ht))

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Book
section
/-!
# The metric of the three-page book

The positive coordinate axes in three-dimensional ℓ¹ realize the metric
tripod. Taking its Euclidean metric product with the spine identifies the
three copies of the spine. We compute the distances used for the three tips
and the two base points in the finite-rank argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open WithLp
open scoped NNReal

/-- The three positive coordinate rays, with their common origin and path metric. -/
abbrev Tripod :=
  {x : PiLp 1 (fun _ : Fin 3 => ℝ) // ∃ (i : Fin 3) (r : ℝ≥0), x = PiLp.single (β := fun _ : Fin 3 => ℝ) 1 i (r : ℝ)}

/-- The point at height `r` on arm `i`. -/
def tripodPoint (i : Fin 3) (r : ℝ≥0) : Tripod :=
  ⟨PiLp.single (β := fun _ : Fin 3 => ℝ) 1 i (r : ℝ), i, r, rfl⟩

theorem tripodPoint_zero (i j : Fin 3) : tripodPoint i 0 = tripodPoint j 0 := by
  apply Subtype.ext
  change PiLp.single (β := fun _ : Fin 3 => ℝ) 1 i (0 : ℝ) = PiLp.single (β := fun _ : Fin 3 => ℝ) 1 j (0 : ℝ)
  apply PiLp.ext
  intro k
  simp [PiLp.single_apply]

theorem tripod_dist_same (i : Fin 3) (r s : ℝ≥0) :
    dist (tripodPoint i r) (tripodPoint i s) = |(r : ℝ) - s| := by
  exact PiLp.dist_single_same 1 (fun _ : Fin 3 => ℝ) i (r : ℝ) (s : ℝ)

theorem tripod_dist_of_ne {i j : Fin 3} (hij : i ≠ j) (r s : ℝ≥0) :
    dist (tripodPoint i r) (tripodPoint j s) = (r : ℝ) + s := by
  change dist (PiLp.single (β := fun _ : Fin 3 => ℝ) 1 i (r : ℝ) : PiLp 1 (fun _ : Fin 3 => ℝ))
    (PiLp.single (β := fun _ : Fin 3 => ℝ) 1 j (s : ℝ)) = _
  rw [PiLp.dist_eq_of_L1]
  have h (k : Fin 3) : dist (PiLp.single (β := fun _ : Fin 3 => ℝ) 1 i (r : ℝ) k) (PiLp.single (β := fun _ : Fin 3 => ℝ) 1 j (s : ℝ) k) =
      (if k = i then (r : ℝ) else 0) + (if k = j then (s : ℝ) else 0) := by
    by_cases hi : k = i
    · subst k
      simp [hij]
    · by_cases hj : k = j
      · subst k
        simp [hi, Real.dist_eq]
      · simp [hi, hj]
  simp_rw [h]
  simp [Finset.sum_add_distrib]

/-- The book with spine `E`. For Euclidean `E` this has the Euclidean product metric. -/
abbrev Book (E : Type*) := WithLp 2 (Tripod × E)

/-- Page coordinates. Height zero gives the same point in every page. -/
def bookPoint {E : Type*} (i : Fin 3) (r : ℝ≥0) (p : E) : Book E :=
  toLp 2 (tripodPoint i r, p)

theorem bookPoint_zero {E : Type*} (i j : Fin 3) (p : E) :
    bookPoint i 0 p = bookPoint j 0 p := by
  simp only [bookPoint, tripodPoint_zero i j]

theorem book_dist {E : Type*} [PseudoMetricSpace E] (i j : Fin 3) (r s : ℝ≥0) (p q : E) :
    dist (bookPoint i r p) (bookPoint j s q) =
      Real.sqrt ((if i = j then |(r : ℝ) - s| else (r : ℝ) + s) ^ 2 + dist p q ^ 2) := by
  rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (2 : ENNReal).toReal)]
  change (dist (tripodPoint i r) (tripodPoint j s) ^ (2 : ENNReal).toReal +
      dist p q ^ (2 : ENNReal).toReal) ^ (1 / (2 : ENNReal).toReal) = _
  rw [Real.sqrt_eq_rpow]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  by_cases h : i = j
  · subst j
    simp [tripod_dist_same]
  · simp [h, tripod_dist_of_ne h]

theorem book_dist_distinct_tips {E : Type*} [PseudoMetricSpace E] {i j : Fin 3}
    (hij : i ≠ j) (r s : ℝ≥0) (p : E) :
    dist (bookPoint i r p) (bookPoint j s p) = (r : ℝ) + s := by
  rw [book_dist]
  simp only [ite_eq_right_iff.mpr (fun h => (hij h).elim), dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  exact Real.sqrt_sq (add_nonneg r.2 s.2)

/-- The Euclidean triangle with spine endpoints at ±1 and a tip of height `r`
has half-perimeter `1 + √(1 + r²)`. -/
theorem book_triangle_half_perimeter (i : Fin 3) (r : ℝ≥0) :
    (dist (bookPoint i 0 (-1 : ℝ)) (bookPoint i 0 1) +
      dist (bookPoint i 0 (1 : ℝ)) (bookPoint i r 0) +
      dist (bookPoint i r (0 : ℝ)) (bookPoint i 0 (-1))) / 2 =
      1 + Real.sqrt (1 + (r : ℝ) ^ 2) := by
  simp only [book_dist, ite_true, eq_self, NNReal.coe_zero, sub_zero, zero_sub, abs_neg,
    NNReal.abs_eq, Real.dist_eq]
  norm_num [add_comm]
  ring

/-- The signed-height chart through pages `i` and `j`. Nonnegative heights
belong to page `i`, and negative heights belong to page `j`. -/
def bookPlane {E : Type*} (i j : Fin 3) (x : WithLp 2 (E × ℝ)) : Book E :=
  if 0 ≤ x.snd then bookPoint i x.snd.toNNReal x.fst
  else bookPoint j (-x.snd).toNNReal x.fst

theorem bookPlane_nonneg {E : Type*} (i j : Fin 3) (p : E) (r : ℝ≥0) :
    bookPlane i j (toLp 2 (p, (r : ℝ))) = bookPoint i r p := by
  change (if 0 ≤ (r : ℝ) then _ else _) = _
  simp

theorem bookPlane_isometry {E : Type*} [SeminormedAddCommGroup E] {i j : Fin 3} (hij : i ≠ j) :
    Isometry (bookPlane (E := E) i j) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [WithLp.prod_dist_eq_of_L2 x y, add_comm]
  unfold bookPlane
  split_ifs with hx hy hy <;> rw [book_dist]
  · simp [Real.toNNReal_of_nonneg hx, Real.toNNReal_of_nonneg hy, Real.dist_eq]
  · have hny : 0 ≤ -y.snd := by linarith
    simp [hij, Real.toNNReal_of_nonneg hx, Real.toNNReal_of_nonneg hny,
      Real.dist_eq, sq_abs, sub_eq_add_neg]
  · have hnx : 0 ≤ -x.snd := by linarith
    simp only [hij.symm, ite_false, Real.toNNReal_of_nonneg hy, Real.toNNReal_of_nonneg hnx,
      Real.dist_eq, sq_abs, NNReal.coe_mk]
    congr 2
    ring
  · have hnx : 0 ≤ -x.snd := by linarith
    have hny : 0 ≤ -y.snd := by linarith
    simp only [eq_self, ite_true, Real.toNNReal_of_nonneg hnx, Real.toNNReal_of_nonneg hny,
      Real.dist_eq, sq_abs, NNReal.coe_mk]
    congr 2
    ring

/-- A point on the spine of the two-dimensional book. -/
def bookSpine (p : ℝ) : Book ℝ := bookPoint 0 0 p

/-- The two points at coordinates ±1 on the spine. -/
def bookBase : Finset (Book ℝ) := {bookSpine (-1), bookSpine 1}

/-- The tip belonging to party `i` in the rectangular rank test. -/
def bookTip (r : Fin 3 → ℝ≥0) (i : Fin 3) : Book ℝ := bookPoint i (r i) 0

theorem bookTip_dist (r : Fin 3 → ℝ≥0) {i j : Fin 3} (hij : i ≠ j) :
    dist (bookTip r i) (bookTip r j) = (r i : ℝ) + r j :=
  book_dist_distinct_tips hij _ _ _

theorem bookSpine_dist : dist (bookSpine (-1)) (bookSpine 1) = 2 := by
  norm_num [bookSpine, book_dist, Real.dist_eq]

/-- The diagonal price bound of the planar book test, from its metric and
the planar half-perimeter law for each of the three triangles. -/
theorem bookTip_price_le_of_triangle_le {δ : Finset (Book ℝ) → ℝ} (hmono : Monotone δ)
    (hsub : IntersectingSubmodular δ) (r : Fin 3 → ℝ≥0) (hbase : δ bookBase = 2)
    (htri : ∀ i, δ (insert (bookTip r i) bookBase) ≤
      (dist (bookSpine (-1)) (bookSpine 1) + dist (bookSpine 1) (bookTip r i) +
        dist (bookTip r i) (bookSpine (-1))) / 2) :
    δ (Finset.univ.image (bookTip r)) ≤ ∑ i, Real.sqrt (1 + (r i : ℝ) ^ 2) - 1 := by
  have hB : bookBase.Nonempty := ⟨bookSpine (-1), by simp [bookBase]⟩
  have h := conditioning_image_le hmono hsub hB Finset.univ (bookTip r)
  have htriangle (i : Fin 3) : δ (insert (bookTip r i) bookBase) ≤
      1 + Real.sqrt (1 + (r i : ℝ) ^ 2) := by
    apply (htri i).trans_eq
    simpa only [bookSpine, bookTip, bookPoint_zero i 0] using book_triangle_half_perimeter i (r i)
  simp only [hbase, Fin.sum_univ_three] at h ⊢
  linarith [htriangle 0, htriangle 1, htriangle 2]

theorem bookTip_price_le {δ : Finset (Book ℝ) → ℝ} (hmono : Monotone δ)
    (hsub : IntersectingSubmodular δ) (r : Fin 3 → ℝ≥0) (hbase : δ bookBase = 2)
    (htri : ∀ i, δ (insert (bookTip r i) bookBase) =
      (dist (bookSpine (-1)) (bookSpine 1) + dist (bookSpine 1) (bookTip r i) +
        dist (bookTip r i) (bookSpine (-1))) / 2) :
    δ (Finset.univ.image (bookTip r)) ≤ ∑ i, Real.sqrt (1 + (r i : ℝ) ^ 2) - 1 :=
  bookTip_price_le_of_triangle_le hmono hsub r hbase (fun i => (htri i).le)

private theorem sqrt_scaled_sum_sq (a b c : ℝ) (ha : 0 ≤ a) :
    Real.sqrt ((a * b) ^ 2 + (a * c) ^ 2) = a * Real.sqrt (b ^ 2 + c ^ 2) := by
  rw [show (a * b) ^ 2 + (a * c) ^ 2 = a ^ 2 * (b ^ 2 + c ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

/-- Reflect one tip across the common facet. The Euclidean segment from the
reflected tip to the other tip crosses the facet at a point between the feet.
Only distances in each individual page enter this upper bound. -/
theorem dist_le_reflected_path {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace X] {x y : X} {p q : E} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (facet : E → X)
    (hx : ∀ z ∈ segment ℝ p q, dist x (facet z) = Real.sqrt (dist p z ^ 2 + r ^ 2))
    (hy : ∀ z ∈ segment ℝ p q, dist (facet z) y = Real.sqrt (dist z q ^ 2 + s ^ 2)) :
    dist x y ≤ Real.sqrt (dist p q ^ 2 + (r + s) ^ 2) := by
  let t := r / (r + s)
  have ht : 0 ≤ t := div_nonneg hr (add_nonneg hr hs)
  have ht₁ : t ≤ 1 := by
    rcases (add_nonneg hr hs).eq_or_lt with h | h
    · simp [t, ← h]
    · exact (div_le_one h).mpr (by linarith)
  have hr' : t * (r + s) = r := by
    rcases (add_nonneg hr hs).eq_or_lt with h | h
    · rw [← h, mul_zero]
      linarith
    · exact div_mul_cancel₀ r h.ne'
  have hs' : (1 - t) * (r + s) = s := by linarith
  let z := AffineMap.lineMap p q t
  have hz : z ∈ segment ℝ p q := lineMap_mem_segment ℝ p q ⟨ht, ht₁⟩
  have hx' : dist x (facet z) = t * Real.sqrt (dist p q ^ 2 + (r + s) ^ 2) := by
    rw [hx z hz, dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ht]
    conv_lhs => rw [← hr']
    exact sqrt_scaled_sum_sq _ _ _ ht
  have hy' : dist (facet z) y = (1 - t) * Real.sqrt (dist p q ^ 2 + (r + s) ^ 2) := by
    rw [hy z hz, dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht₁)]
    conv_lhs => rw [← hs']
    exact sqrt_scaled_sum_sq _ _ _ (sub_nonneg.mpr ht₁)
  calc
    dist x y ≤ dist x (facet z) + dist (facet z) y := dist_triangle _ _ _
    _ = _ := by rw [hx', hy']; ring

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TriangleAdditivity
section
/-! # Adding a triangle to a polytope

Adding a triangle and then its negative has the same effect as adding the
segments along its three oriented edges. Segment additivity and the planar
triangle law therefore force additivity upon just the first addition.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [DecidableEq E]

/-- Differences of triangle vertices are precisely the subset sums of the three
oriented edge vectors. The identity also holds for degenerate triangles. -/
theorem triangle_add_neg_eq_segments (x y z : E) :
    ({x, y, z} : Finset E) + {-x, -y, -z} =
      ({0, y - x} : Finset E) + {0, z - y} + {0, x - z} := by
  ext t
  simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton,
    exists_eq_or_imp, exists_eq_left, zero_add, add_zero]
  simp only [or_and_right, exists_or, exists_eq_left']
  abel_nf
  tauto

/-- For a subadditive price with exact segment additivity and the planar triangle
law, Minkowski addition of a triangle is exactly additive. -/
theorem price_add_triangle (δ : Finset E → ℝ)
    (hsubadd : ∀ (S T : Finset E), S.Nonempty → T.Nonempty → δ (S + T) ≤ δ S + δ T)
    (hsegment : ∀ (S : Finset E), S.Nonempty → ∀ v : E, δ (S + {0, v}) = δ S + ‖v‖)
    (htriangle : ∀ x y z : E, δ {x, y, z} = (dist x y + dist y z + dist z x) / 2)
    (S : Finset E) (hS : S.Nonempty) (x y z : E) :
    δ (S + {x, y, z}) = δ S + δ {x, y, z} := by
  let T : Finset E := {x, y, z}
  let U : Finset E := {-x, -y, -z}
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  have hU : U.Nonempty := Finset.insert_nonempty _ _
  have hsum : δ ((S + T) + U) = δ S + (dist x y + dist y z + dist z x) := by
    rw [add_assoc, triangle_add_neg_eq_segments, ← add_assoc, ← add_assoc]
    repeat rw [hsegment _ _ _]
    · simp only [dist_eq_norm']
      ring
    all_goals repeat first | apply Finset.Nonempty.add | exact Finset.insert_nonempty _ _ | exact hS
  have h₂ := hsubadd (S + T) U (hS.add hT) hU
  rw [hsum] at h₂
  have hpriceT := htriangle x y z
  have hpriceU := htriangle (-x) (-y) (-z)
  simp only [dist_neg_neg] at hpriceU
  change δ (S + T) = δ S + δ T
  change δ T = _ at hpriceT
  change δ U = _ at hpriceU
  exact le_antisymm (hsubadd S T hS hT) (by linarith)

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0045
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.RieszSplit
section
/-! # Decomposition of a real continuous functional into positive functionals -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private theorem norm_sup_zero_add_le (f g : C(X, ℝ)) :
    ‖(f + g) ⊔ 0‖ ≤ ‖f ⊔ 0‖ + ‖g ⊔ 0‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  change |max (f x + g x) 0| ≤ _
  rw [abs_of_nonneg (le_max_right _ _)]
  apply max_le
  · have hf := (f ⊔ 0).apply_le_norm x
    have hg := (g ⊔ 0).apply_le_norm x
    change max (f x) 0 ≤ _ at hf
    change max (g x) 0 ≤ _ at hg
    exact add_le_add ((le_max_left _ _).trans hf) ((le_max_left _ _).trans hg)
  · positivity

private theorem norm_sup_zero_smul (c : ℝ) (hc : 0 ≤ c) (f : C(X, ℝ)) :
    ‖(c • f) ⊔ 0‖ = c * ‖f ⊔ 0‖ := by
  have h : (c • f) ⊔ 0 = c • (f ⊔ 0) := by
    ext x
    change max (c * f x) 0 = c * max (f x) 0
    rw [mul_max_of_nonneg _ _ hc, mul_zero]
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

private theorem norm_le_parts (f : C(X, ℝ)) : ‖f‖ ≤ ‖f ⊔ 0‖ + ‖(-f) ⊔ 0‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  have hf := (f ⊔ 0).apply_le_norm x
  have hn := ((-f) ⊔ 0).apply_le_norm x
  change max (f x) 0 ≤ _ at hf
  change max (-f x) 0 ≤ _ at hn
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [le_max_left (-f x) 0, norm_nonneg (f ⊔ 0)]
  · linarith [le_max_left (f x) 0, norm_nonneg ((-f) ⊔ 0)]

/-- Every real continuous functional on continuous functions on a compact space
is the difference of two positive linear maps. -/
theorem exists_positiveLinearMap_sub (L : C(X, ℝ) →L[ℝ] ℝ) :
    ∃ P N : C(X, ℝ) →ₚ[ℝ] ℝ, ∀ f, L f = P f - N f := by
  let D : Submodule ℝ (C(X, ℝ) × C(X, ℝ)) :=
    { carrier := {p | p.1 = p.2}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ congrArg₂ (· + ·) ha hb
      smul_mem' := fun c _ ha ↦ congrArg (c • ·) ha }
  let F : (C(X, ℝ) × C(X, ℝ)) →ₗ.[ℝ] ℝ :=
    ⟨D, L.toLinearMap.comp ((LinearMap.fst ℝ _ _).comp D.subtype)⟩
  let B (p : C(X, ℝ) × C(X, ℝ)) := ‖L‖ * (‖p.1 ⊔ 0‖ + ‖(-p.2) ⊔ 0‖)
  obtain ⟨G, hdiag, hG⟩ := exists_extension_of_le_sublinear F B
    (by
      intro c hc p
      change ‖L‖ * (‖(c • p.1) ⊔ 0‖ + ‖(-(c • p.2)) ⊔ 0‖) = c * B p
      rw [← smul_neg, norm_sup_zero_smul c hc.le, norm_sup_zero_smul c hc.le]
      dsimp [B]
      ring)
    (by
      intro p q
      change ‖L‖ * (‖(p.1 + q.1) ⊔ 0‖ + ‖(-(p.2 + q.2)) ⊔ 0‖) ≤ B p + B q
      rw [neg_add]
      dsimp [B]
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ L.opNorm_nonneg
      linarith [norm_sup_zero_add_le p.1 q.1, norm_sup_zero_add_le (-p.2) (-q.2)])
    (by
      intro p
      have hp : p.val.1 = p.val.2 := p.property
      change L p.val.1 ≤ ‖L‖ * (‖p.val.1 ⊔ 0‖ + ‖(-p.val.2) ⊔ 0‖)
      rw [← hp]
      exact (le_abs_self _).trans <| (L.le_opNorm _).trans <|
        mul_le_mul_of_nonneg_left (norm_le_parts _) L.opNorm_nonneg)
  let P := G.comp (LinearMap.inl ℝ C(X, ℝ) C(X, ℝ))
  let N := -G.comp (LinearMap.inr ℝ C(X, ℝ) C(X, ℝ))
  have hP (f : C(X, ℝ)) (hf : 0 ≤ f) : 0 ≤ P f := by
    have h := hG (-f, 0)
    have hf' : -f ≤ 0 := fun x ↦ neg_nonpos.mpr (hf x)
    have hneg : (-f, (0 : C(X, ℝ))) = -(f, 0) := by simp
    have hbound : B (-f, 0) = 0 := by simp [B, sup_eq_right.mpr hf']
    rw [hbound, hneg, map_neg, neg_nonpos] at h
    exact h
  have hN (f : C(X, ℝ)) (hf : 0 ≤ f) : 0 ≤ N f := by
    have h := hG (0, f)
    have hf' : -f ≤ 0 := fun x ↦ neg_nonpos.mpr (hf x)
    simpa [B, sup_eq_right.mpr hf', N] using h
  refine ⟨{ P with monotone' := fun a b h ↦ ?_ }, { N with monotone' := fun a b h ↦ ?_ }, ?_⟩
  · simpa using hP (b - a) (fun x ↦ sub_nonneg.mpr (h x))
  · simpa using hN (b - a) (fun x ↦ sub_nonneg.mpr (h x))
  · intro f
    have h := (hdiag ⟨(f, f), rfl⟩).symm
    change L f = G (f, 0) - -G (0, f)
    change L f = G (f, f) at h
    rw [h, sub_neg_eq_add, ← map_add]
    simp

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GaussianAbsolute
section
/-! # Absolute first moment of the standard Gaussian -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Real Set

section

/-- The Gaussian normalization used for the mean width gives a segment of length two
when its endpoints are the two unit vectors on the real line. -/
theorem normalized_integral_abs_gaussianReal :
    √(2 * π) * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) = 2 := by
  have hpos : (∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.Gamma_one] at h
    simpa only [neg_mul] using h
  have hfull : (∫ x : ℝ, |x| * exp (-(1 / 2) * x ^ 2)) = 2 := by
    have h := integral_comp_abs (f := fun x : ℝ ↦ x * exp (-(1 / 2) * x ^ 2))
    change (∫ x : ℝ, |x| * exp (-(1 / 2) * |x| ^ 2)) =
      2 * ∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2) at h
    simpa only [sq_abs, hpos, mul_one] using h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  convert hfull using 1
  congr 1
  ext x
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm]
  congr 2
  ring

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GaussianTies
section
/-! # Uniqueness of projections of a finite set in a Gaussian direction -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A tie between two distinct points has Gaussian measure zero, since their
difference gives a one-dimensional projection of positive variance. -/
theorem measure_projection_tie_eq_zero {x y : E} (hxy : x ≠ y) :
    stdGaussian E {u : E | ⟪u, x⟫ = ⟪u, y⟫} = 0 := by
  let L : StrongDual ℝ E := innerSL ℝ (x - y)
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have : NullSingletonClass ((stdGaussian E).map L) := by
    rw [IsGaussian.map_eq_gaussianReal]
    apply nullSingletonClass_gaussianReal
    rw [variance_dual_stdGaussian, ne_eq, Real.toNNReal_eq_zero, not_le]
    simpa only [L, innerSL_apply_norm] using sq_pos_of_pos hnorm
  have hzero := measure_singleton (μ := (stdGaussian E).map L) (0 : ℝ)
  rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton _)] at hzero
  convert hzero using 2
  ext u
  change ⟪u, x⟫ = ⟪u, y⟫ ↔ ⟪x - y, u⟫ = 0
  rw [real_inner_comm u (x - y), inner_sub_right, sub_eq_zero]

/-- Almost every Gaussian direction separates every pair in a finite point set. -/
theorem ae_no_ties (S : Finset E) :
    ∀ᵐ u ∂stdGaussian E, ∀ x ∈ S, ∀ y ∈ S, ⟪u, x⟫ = ⟪u, y⟫ → x = y := by
  apply (ae_ball_iff S.countable_toSet).2
  intro x _
  apply (ae_ball_iff S.countable_toSet).2
  intro y _
  by_cases hxy : x = y
  · exact Filter.Eventually.of_forall fun _ _ ↦ hxy
  have h : ∀ᵐ u ∂stdGaussian E, ⟪u, x⟫ ≠ ⟪u, y⟫ := by
    simpa only [ae_iff, not_not] using measure_projection_tie_eq_zero hxy
  filter_upwards [h] with u hu heq using False.elim (hu heq)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GaussianSquares
section
/-! # Mean square of independent standard Gaussian coordinates -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

section

/-- The law of a countably infinite sequence of independent standard normals. -/
noncomputable def gaussianSequence : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)

instance : IsProbabilityMeasure gaussianSequence := by
  unfold gaussianSequence
  infer_instance

theorem gaussianSequence_map_zero :
    Measure.map (fun x : ℕ → ℝ ↦ x 0) gaussianSequence = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) 0

/-- The empirical second moment of the coordinates after the zeroth tends to one. -/
theorem gaussianSquares_tendsto :
    ∀ᵐ x ∂gaussianSequence, Tendsto
      (fun d : ℕ ↦ (∑ i ∈ Finset.range d, x (i + 1) ^ 2) / (d : ℝ)) atTop (𝓝 1) := by
  let X (i : ℕ) (x : ℕ → ℝ) := x (i + 1) ^ 2
  have hLaw (i : ℕ) : HasLaw (fun x : ℕ → ℝ ↦ x (i + 1)) (gaussianReal 0 1)
      gaussianSequence :=
    ⟨(measurable_pi_apply (i + 1)).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) (i + 1)⟩
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ ↦ x) (by simp) 2
  have hIndep : iIndepFun (fun (i : ℕ) (x : ℕ → ℝ) ↦ x i ^ 2) gaussianSequence :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (t : ℝ) ↦ t ^ 2) (by fun_prop)
  have hmean : ∫ x, X 0 x ∂gaussianSequence = 1 := by
    calc
      _ = ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 :=
        (hLaw 0).integral_comp (f := fun t : ℝ ↦ t ^ 2) (by fun_prop)
      _ = 1 := by
        have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
        rw [variance_eq_integral measurable_id'.aemeasurable] at hv
        simpa using hv
  rw [← hmean]
  exact strong_law_ae_real X ((hLaw 0).integrable_comp hsq)
    (fun i j hij ↦ hIndep.indepFun (Nat.succ_ne_succ_iff.mpr hij))
    (fun i ↦ ((hLaw i).identDistrib (hLaw 0)).comp (u := fun t : ℝ ↦ t ^ 2) (by fun_prop))

/-- The Student variate with `d` degrees of freedom, coupled to its limiting normal
using independent Gaussian coordinates for its denominator. -/
noncomputable def studentVariate (d : ℕ) (x : ℕ → ℝ) : ℝ :=
  x 0 / Real.sqrt ((∑ i ∈ Finset.range d, x (i + 1) ^ 2) / (d : ℝ))

@[fun_prop]
theorem measurable_studentVariate (d : ℕ) : Measurable (studentVariate d) := by
  unfold studentVariate
  fun_prop

/-- Under the Gaussian coupling the Student variates converge almost surely to the numerator. -/
theorem studentVariate_tendsto :
    ∀ᵐ x ∂gaussianSequence, Tendsto (fun d ↦ studentVariate d x) atTop (𝓝 (x 0)) := by
  filter_upwards [gaussianSquares_tendsto] with x hx
  simpa only [studentVariate, Pi.div_def, Real.sqrt_one, div_one] using
    (tendsto_const_nhds (x := x 0)).div hx.sqrt (by simp)

/-- Upper tails of the Student variates converge to the standard Gaussian tail,
including along any sequence of convergent thresholds. -/
theorem studentVariate_tail_tendsto {s : ℕ → ℝ} {a : ℝ} (hs : Tendsto s atTop (𝓝 a)) :
    Tendsto (fun d ↦ gaussianSequence.real {x | s d ≤ studentVariate d x})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Ici a))) := by
  have hLaw : HasLaw (fun x : ℕ → ℝ ↦ x 0) (gaussianReal 0 1) gaussianSequence :=
    ⟨(measurable_pi_apply 0).aemeasurable, gaussianSequence_map_zero⟩
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hne : ∀ᵐ x ∂gaussianSequence, x 0 ≠ a :=
    (hLaw.ae_iff (p := fun t ↦ t ≠ a) (by fun_prop)).mpr ((gaussianReal 0 1).ae_ne a)
  have hlim : Tendsto (fun d ↦ gaussianSequence {x | s d ≤ studentVariate d x})
      atTop (𝓝 (gaussianSequence {x | a ≤ x 0})) := by
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
        (measurableSet_le measurable_const (measurable_pi_apply 0))
        (fun d ↦ measurableSet_le measurable_const (measurable_studentVariate d))
    filter_upwards [studentVariate_tendsto, hne] with x hx hxa
    rcases lt_or_gt_of_ne hxa with h | h
    · filter_upwards [hx.eventually_lt hs h] with d hd
      exact iff_of_false (not_le.mpr hd) (not_le.mpr h)
    · filter_upwards [hs.eventually_lt hx h] with d hd
      exact iff_of_true hd.le h.le
  have htail : gaussianSequence.real {x | a ≤ x 0} = (gaussianReal 0 1).real (Set.Ici a) :=
    hLaw.measureReal_eq (p := fun t ↦ a ≤ t) measurableSet_Ici
  rw [← htail]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StraighteningCount
section
/-!
# Counting leaves in the straightening procedure

Replacing one packet of `m` bits branches at most `2^(σm)` times and lowers
the integral potential by at least `m` along every branch. The actual packet
width and the children can depend on the current graph. A terminal expansion
costs a fixed factor for the bounded-width wires that still cross.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

section

/-- Iterate direct-sum comparisons, with bounds on the number of sources and
on each source's incident widths. `bounded y x` records the latter condition,
and `good` is the noncrossing predicate. -/
theorem straightening_count_of_steps {S R : Type*} [AddCommMonoid R] [Preorder R]
    [IsOrderedAddMonoid R] (tensor : S → R) (potential : S → ℕ)
    (good : S → Prop) (bounded : S → S → Prop)
    (trans : ∀ {u v w}, bounded u v → bounded v w → bounded u w) {σ D : ℝ} (hσ : 0 ≤ σ)
    (step : ∀ x : S,
      (∃ (L : ℕ) (terms : Fin L → S), (L:ℝ) ≤ (2:ℝ)^D ∧
        (∀ i, good (terms i) ∧ bounded (terms i) x) ∧ tensor x ≤ ∑ i, tensor (terms i)) ∨
      (∃ m : ℕ, 0 < m ∧ ∃ (L : ℕ) (terms : Fin L → S), (L:ℝ) ≤ (2:ℝ)^(σ*m) ∧
        (∀ i, potential (terms i) + m ≤ potential x ∧ bounded (terms i) x) ∧
        tensor x ≤ ∑ i, tensor (terms i))) (x : S) :
    ∃ (L : ℕ) (terms : Fin L → S), (L:ℝ) ≤ (2:ℝ)^(σ * potential x + D) ∧
      (∀ i, good (terms i) ∧ bounded (terms i) x) ∧ tensor x ≤ ∑ i, tensor (terms i) := by
  induction h : potential x using Nat.strong_induction_on generalizing x with
  | ind d ih =>
    rcases step x with ⟨L,t,hL,ht,hs⟩ | ⟨m, hm, L, t, hL, ht, hs⟩
    · refine ⟨L, t, hL.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_), ht, hs⟩
      linarith only [mul_nonneg hσ (Nat.cast_nonneg (α := ℝ) d)]
    · have smaller (i : Fin L) : potential (t i) < d := by
        have := (ht i).1
        omega
      choose size leaf hcount hleaf hcomp using fun i => ih _ (smaller i) _ rfl
      let P := (i : Fin L) × Fin (size i)
      let fam (p : P) := leaf p.1 p.2
      let e := Fintype.equivFin P
      let b := (2:ℝ)^(σ * ((d:ℝ)-m) + D)
      have hb (i : Fin L) : (size i : ℝ) ≤ b := by
        apply (hcount i).trans
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        apply add_le_add_left
        apply mul_le_mul_of_nonneg_left _ hσ
        have hpm : potential (t i) + m ≤ d := (ht i).1.trans_eq h
        have hh : (potential (t i):ℝ) + m ≤ d := by exact_mod_cast hpm
        linarith
      refine ⟨Fintype.card P, fam ∘ e.symm, ?_, fun i => ⟨(hleaf _ _).1,
        trans (hleaf _ _).2 (ht _).2⟩, ?_⟩
      · calc
          (Fintype.card P:ℝ) = ∑ i, (size i : ℝ) := by simp [P]
          _ ≤ ∑ _i : Fin L, b := Finset.sum_le_sum fun i _ => hb i
          _ = L*b := by simp
          _ ≤ (2:ℝ)^(σ*m)*b := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (by norm_num) _)
          _ = _ := by
            dsimp [b]
            rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
            congr 1
            ring
      · calc
          tensor x ≤ ∑ i, tensor (t i) := hs
          _ ≤ ∑ i, ∑ j, tensor (leaf i j) := Finset.sum_le_sum fun i _ => hcomp i
          _ = ∑ p : P, tensor (fam p) := (Fintype.sum_sigma (fun p : P => tensor (fam p))).symm
          _ = _ := Fintype.sum_equiv e _ _ fun p => by simp

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PermutationCoverBound
section
/-! # Probability estimate for covering ordered pairs by permutations -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- The number of independent permutations used in Lemma `lem:stretch`
makes the union bound over all ordered pairs strictly less than one. -/
theorem missedPairs_lt_one (N : ℕ) (hN : 0 < N) :
    (N : ℝ)^2 * (1 - 1 / (N : ℝ))^(⌈3 * (N : ℝ) * Real.logb 2 (2 * (N : ℝ))⌉₊) < 1 := by
  let M := ⌈3 * (N : ℝ) * Real.logb 2 (2 * (N : ℝ))⌉₊
  change (N : ℝ)^2 * (1 - 1 / (N : ℝ))^M < 1
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hn'
  have hlogb : Real.log 2 + Real.log N ≤ Real.logb 2 (2 * (N : ℝ)) := by
    rw [Real.logb, Real.log_mul (by norm_num) hn.ne']
    apply (le_div_iff₀ hlog2).2
    exact mul_le_of_le_one_right (by positivity) hlog2'
  have hexp : 2 * Real.log N < (M : ℝ) / N := by
    apply (lt_div_iff₀ hn).2
    calc
      2 * Real.log N * N < 3 * (N : ℝ) * (Real.log 2 + Real.log N) := by
        nlinarith [mul_pos hn hlog2, mul_nonneg hn.le hlog]
      _ ≤ 3 * (N : ℝ) * Real.logb 2 (2 * (N : ℝ)) := by gcongr
      _ ≤ (M : ℝ) := Nat.le_ceil _
  have hbase : 0 ≤ 1 - 1 / (N : ℝ) := sub_nonneg.mpr ((div_le_one hn).mpr hn')
  calc
    (N : ℝ)^2 * (1 - 1 / (N : ℝ))^M ≤
        (N : ℝ)^2 * (Real.exp (-(1 / (N : ℝ))))^M := by
      gcongr
      linarith [Real.add_one_le_exp (-(1 / (N : ℝ)))]
    _ = Real.exp (Real.log ((N : ℝ)^2) - (M : ℝ) / N) := by
      rw [← Real.exp_nat_mul, sub_eq_add_neg, Real.exp_add, Real.exp_log (by positivity)]
      congr 2
      ring
    _ < 1 := by
      rw [Real.exp_lt_one_iff, Real.log_pow]
      norm_num at *
      linarith

/-- For words of length `m` on `R` letters, the base-two logarithm of the
union-bound list size exceeds `m * logb 2 R` by at most a logarithmic term. -/
theorem permutationCover_logb_le {R m N M : ℕ}
    (hR : 0 < R) (hm : 0 < m) (hN : 0 < N) (hM : 0 < M)
    (hwords : N ≤ R^m) (hcover : M ≤ ⌈3 * (N : ℝ) * Real.logb 2 (2 * (N : ℝ))⌉₊) :
    Real.logb 2 M ≤ m * Real.logb 2 R + Real.logb 2 (4 * (1 + Real.logb 2 R)) +
      Real.logb 2 m := by
  have base : (1 : ℝ) < 2 := by norm_num
  have hR1 : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hn1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogR := Real.logb_nonneg base hR1
  have hlogN := Real.logb_nonneg base hn1
  have hnle : (N : ℝ) ≤ (R : ℝ)^m := by exact_mod_cast hwords
  have hlogs := Real.logb_le_logb_of_le base (by positivity) hnle
  rw [Real.logb_pow] at hlogs
  have htwice : Real.logb 2 (2 * (N : ℝ)) = 1 + Real.logb 2 N := by
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
  have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * (N : ℝ) * (1 + Real.logb 2 N))
  rw [htwice] at hcover
  have hM' : (M : ℝ) ≤ ⌈3 * (N : ℝ) * (1 + Real.logb 2 N)⌉₊ := by exact_mod_cast hcover
  have hfactor : 1 + Real.logb 2 N ≤ (1 + Real.logb 2 R) * m := by linarith
  have hMle : (M : ℝ) ≤ (R : ℝ)^m * (4 * (1 + Real.logb 2 R)) * m := by
    calc
      (M : ℝ) ≤ 3 * (N : ℝ) * (1 + Real.logb 2 N) + 1 := (hM'.trans hceil.le)
      _ ≤ 4 * (N : ℝ) * (1 + Real.logb 2 N) := by nlinarith [mul_nonneg (Nat.cast_nonneg N) hlogN]
      _ ≤ 4 * (R : ℝ)^m * ((1 + Real.logb 2 R) * m) :=
        mul_le_mul (by gcongr) hfactor (by positivity) (by positivity)
      _ = _ := by ring
  have h := Real.logb_le_logb_of_le base (by positivity) hMle
  rwa [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow] at h

open Filter
open scoped Topology

/-- The logarithmic overhead in the permutation-cover bound vanishes after
normalization by word length for every fixed alphabet size. -/
theorem tendsto_permutationCover_error (R : ℕ) :
    Tendsto (fun m : ℕ ↦ (Real.logb 2 (4 * (1 + Real.logb 2 R)) + Real.logb 2 m) / m)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun m : ℕ ↦ Real.logb 2 m / m) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [add_div, add_zero] using
    (tendsto_const_div_atTop_nhds_zero_nat (Real.logb 2 (4 * (1 + Real.logb 2 R)))).add hlog

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TangentPrice
section
/-! # One-sided tangent prices of convex dilation profiles -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Topology

/-- At the center of a dilation the price vanishes. Nonnegativity then bounds
its increasing secant slopes from below, giving a finite tangent price. -/
theorem exists_tangentPrice {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hconv : ConvexOn ℝ (Icc 0 R) f) (hzero : f 0 = 0)
    (hnonneg : ∀ h ∈ Icc 0 R, 0 ≤ f h) :
    ∃ D : ℝ, 0 ≤ D ∧ Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 D) := by
  have hm : MonotoneOn (slope f 0) (Ioo 0 R) :=
    (hconv.monotoneOn_slope_gt ⟨le_rfl, hR.le⟩).mono
      (fun _ hh ↦ ⟨Ioo_subset_Icc_self hh, hh.1⟩)
  have hl : 0 ∈ lowerBounds (slope f 0 '' Ioo 0 R) := by
    rintro _ ⟨h, hh, rfl⟩
    simpa only [slope_def_field, hzero, sub_zero] using
      div_nonneg (hnonneg _ (Ioo_subset_Icc_self hh)) hh.1.le
  have hne : (Ioo 0 R).Nonempty := nonempty_Ioo.mpr hR
  refine ⟨_, le_csInf (hne.image _) hl, ?_⟩
  simpa only [slope_fun_def_field, hzero, sub_zero] using
    hm.tendsto_nhdsWithin_Ioo_right hne ⟨0, hl⟩

/-- Dilating the configuration by a positive factor multiplies its tangent
price by the same factor. -/
theorem tangentPrice_rescale {f : ℝ → ℝ} {D t : ℝ}
    (hf : Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 D)) (ht : 0 < t) :
    Tendsto (fun h ↦ f (t * h) / h) (𝓝[>] 0) (𝓝 (t * D)) := by
  have hscale : Tendsto (fun h ↦ t * h) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero ht).ge
  apply ((hf.comp hscale).const_mul t).congr'
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  dsimp
  field_simp

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GroupedSlices
section
/-!
# Changing the grouped site to a basis of slices

The rows of a grouped tensor are its coordinate slices. Replacing these rows
by a basis of their span gives mutual restrictions by linear maps on the
grouped factor. The coordinate indexing the ungrouped factors can itself be
a product, and the maps below leave every such coordinate fixed.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

variable {K A B I : Type*} [Field K] [Fintype A] [Fintype I]

/-- The grouped-site coefficient maps in both directions between a tensor's
family of slices and a basis of their span. -/
theorem groupedSliceBasis_mutualRestriction (rows : A → B → K)
    (w : Module.Basis I K (Submodule.span K (Set.range rows))) :
    (∃ expand : A → I → K, ∀ a b,
      ∑ i, expand a i * (w i).val b = rows a b) ∧
    (∃ compress : I → A → K, ∀ i b,
      ∑ a, compress i a * rows a b = (w i).val b) := by
  classical
  let row (a : A) : Submodule.span K (Set.range rows) :=
    ⟨rows a, Submodule.subset_span (Set.mem_range_self a)⟩
  constructor
  · refine ⟨fun a => w.repr (row a), ?_⟩
    intro a b
    have h := congrArg (fun x : Submodule.span K (Set.range rows) => x.val b)
      (w.sum_repr (row a))
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, row] using h
  · have h (i : I) := (Submodule.mem_span_range_iff_exists_fun K).mp (w i).property
    choose compress hcompress using h
    refine ⟨compress, fun i b => ?_⟩
    simpa [Finset.sum_apply] using congrFun (hcompress i) b

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ScalarSpanDescent
section
/-! # Descent of span membership under scalar extension -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- If scalar extension expresses a ground-field function in the span of a finite
family of ground-field functions, an expansion already exists over the ground field. -/
theorem mem_span_of_map_mem_span {F E X J : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype J] (x : X → F) (U : J → X → F)
    (h : (fun i => algebraMap F E (x i)) ∈
      Submodule.span E (Set.range (fun j i => algebraMap F E (U j i)))) :
    x ∈ Submodule.span F (Set.range U) := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap F E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F E).injective)
  have retract (t : F) : l (algebraMap F E t) = t := LinearMap.congr_fun hl t
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp h
  refine (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨fun j => l (a j), ?_⟩
  funext i
  have hi := congrFun ha i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  have hli := congrArg l hi
  rw [map_sum, retract] at hli
  convert hli using 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (a j), ← Algebra.smul_def, l.map_smul]
  exact mul_comm _ _

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ConvexPatch
section
/-! # Recovering a convex dilation profile from its one-sided slopes -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set Filter
open scoped Topology

private theorem convexPatch_tendsto_increment {f : ℝ → ℝ} {t : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 1) f) (ht : t ∈ Ioo 0 1) :
    Tendsto (fun h ↦ (f (t + h) - f t) / h) (𝓝[>] 0) (𝓝 (derivWithin f (Ioi t) t)) := by
  have hti : t ∈ interior (Icc (0 : ℝ) 1) := by simpa only [interior_Icc] using ht
  have hd := hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hti
  have hshift : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝[>] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := t)).add
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact lt_add_of_pos_right t hh
  simpa only [Function.comp_def, slope_def_field, add_sub_cancel_left] using
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd).comp hshift

/-- The last real-variable step of the flat diagonal law. Here `f t` is the price
of the configuration dilated by `t` and `W` is its normalized mean width. -/
theorem convexPatch_price_eq_of_increment_limsup {f : ℝ → ℝ} {W : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 1) f) (hcont : ContinuousOn f (Icc 0 1)) (hzero : f 0 = 0)
    (htangent : Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 W))
    (hinc : ∀ t ∈ Ioo 0 1,
      limsup (fun h ↦ (f (t + h) - f t) / h) (𝓝[>] 0) ≤ W) :
    f 1 = W := by
  have hderiv₀ : HasDerivWithinAt f W (Ioi 0) 0 := by
    apply (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).2
    change Tendsto (fun h ↦ slope f 0 h) _ _
    simpa only [slope_def_field, hzero, sub_zero] using htangent
  have hline : EqOn f (fun t ↦ W * t) (Ioo 0 1) := by
    intro t ht
    have hti : t ∈ interior (Icc (0 : ℝ) 1) := by simpa only [interior_Icc] using ht
    have hlim := convexPatch_tendsto_increment hconv ht
    have hupper := hinc t ht
    rw [hlim.limsup_eq] at hupper
    have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hlo := hconv.le_slope_of_hasDerivWithinAt_Ioi h₀ (interior_subset hti) ht.1 hderiv₀
    have hhi := (hconv.slope_le_leftDeriv_of_mem_interior h₀ hti ht.1).trans
      ((hconv.leftDeriv_le_rightDeriv_of_mem_interior hti).trans hupper)
    have heq := le_antisymm hhi hlo
    simp only [slope_def_field, hzero, sub_zero] at heq
    exact (div_eq_iff ht.1.ne').mp heq
  have hclosed := hline.of_subset_closure hcont (continuous_const.mul continuous_id).continuousOn
    Ioo_subset_Icc_self (by rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)])
  simpa using hclosed (right_mem_Icc.mpr zero_le_one)

/-- Version of the convex patch argument using an eventual epsilon bound for
each interior difference quotient. -/
theorem convexPatch_price_eq_of_eventually_increment_le {f : ℝ → ℝ} {W : ℝ}
    (hconv : ConvexOn ℝ (Icc 0 1) f) (hcont : ContinuousOn f (Icc 0 1)) (hzero : f 0 = 0)
    (htangent : Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 W))
    (hinc : ∀ t ∈ Ioo 0 1, ∀ ε > 0,
      ∀ᶠ h in 𝓝[>] (0 : ℝ), (f (t + h) - f t) / h ≤ W + ε) :
    f 1 = W := by
  apply convexPatch_price_eq_of_increment_limsup hconv hcont hzero htangent
  intro t ht
  have hlim := convexPatch_tendsto_increment hconv ht
  rw [hlim.limsup_eq]
  exact le_of_forall_pos_le_add fun ε hε ↦ le_of_tendsto hlim (hinc t ht ε hε)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.AffinePatch
section
/-! # Centering a Euclidean patch in its affine span -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A nonempty convex patch admits affine Euclidean coordinates centered at a
relative interior point. This also applies to a singleton in its zero-dimensional span. -/
theorem exists_centered_affinePatch {C : Set E} (hC : Convex ℝ C) (hne : C.Nonempty) :
    ∃ i : (affineSpan ℝ C).direction →ᵃⁱ[ℝ] E,
      C ⊆ range i ∧ (0 : (affineSpan ℝ C).direction) ∈ interior (i ⁻¹' C) := by
  let A := affineSpan ℝ C
  obtain ⟨x, hx⟩ := hne
  let : Nonempty A := ⟨⟨x, subset_affineSpan ℝ C hx⟩⟩
  obtain ⟨_, ⟨z, hz, rfl⟩⟩ := Set.Nonempty.intrinsicInterior hC (show C.Nonempty from ⟨x, hx⟩)
  let e : A.direction ≃ᵃⁱ[ℝ] A := AffineIsometryEquiv.vaddConst ℝ z
  let i := A.subtypeₐᵢ.comp e.toAffineIsometry
  refine ⟨i, ?_, ?_⟩
  · intro y hy
    let y' : A := ⟨y, subset_affineSpan ℝ C hy⟩
    obtain ⟨v, hv⟩ := e.surjective y'
    exact ⟨v, congrArg Subtype.val hv⟩
  · let B : Set A := Subtype.val ⁻¹' C
    change 0 ∈ interior (e.toHomeomorph ⁻¹' B)
    rw [← e.toHomeomorph.preimage_interior]
    change e 0 ∈ interior B
    simpa [e] using hz

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ChiRadius
section
/-! # Gaussian radial integrals

The chi density in positive integral dimension, its first moment, the effect of
size biasing by the radius, and its squared-radius Laplace transform.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Set MeasureTheory

section

/-- The unnormalized chi density with Gaussian decay coefficient `b`. -/
def chiKernel (q : ℕ) (b : ℝ) : ℝ → ℝ :=
  (Ioi 0).indicator (fun h : ℝ ↦ h ^ ((q : ℝ) - 1) * Real.exp (-b * h ^ 2))

/-- The integral of the unnormalized standard chi density. -/
def chiNormalizer (q : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (-(q : ℝ) / 2) * (1 / 2) * Real.Gamma ((q : ℝ) / 2)

/-- Density of the chi distribution with `q` degrees of freedom. -/
def chiDensity (q : ℕ) (h : ℝ) : ℝ := (chiNormalizer q)⁻¹ * chiKernel q (1 / 2) h

/-- The mean radius, as a ratio of consecutive radial normalization factors. -/
def chiMean (q : ℕ) : ℝ := chiNormalizer (q + 1) / chiNormalizer q

lemma chiNormalizer_pos {q : ℕ} (hq : 0 < q) : 0 < chiNormalizer q := by
  unfold chiNormalizer
  have h : 0 < (q : ℝ) / 2 := by positivity
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)) (Real.Gamma_pos_of_pos h)

lemma chiMean_pos {q : ℕ} (hq : 0 < q) : 0 < chiMean q :=
  div_pos (chiNormalizer_pos (Nat.succ_pos _)) (chiNormalizer_pos hq)

lemma measurable_chiKernel (q : ℕ) (b : ℝ) : Measurable (chiKernel q b) := by
  unfold chiKernel
  apply Measurable.indicator _ measurableSet_Ioi
  fun_prop

lemma measurable_chiDensity (q : ℕ) : Measurable (chiDensity q) :=
  measurable_const.mul (measurable_chiKernel q _)

lemma chiKernel_nonneg (q : ℕ) (b h : ℝ) : 0 ≤ chiKernel q b h := by
  by_cases hh : 0 < h
  · simp only [chiKernel, indicator_of_mem (mem_Ioi.mpr hh)]
    positivity
  · simp [chiKernel, hh]

lemma chiDensity_nonneg {q : ℕ} (hq : 0 < q) (h : ℝ) : 0 ≤ chiDensity q h :=
  mul_nonneg (inv_nonneg.mpr (chiNormalizer_pos hq).le) (chiKernel_nonneg ..)

lemma integrable_chiKernel {q : ℕ} (hq : 0 < q) {b : ℝ} (hb : 0 < b) :
    Integrable (chiKernel q b) := by
  unfold chiKernel
  rw [integrable_indicator_iff measurableSet_Ioi]
  apply integrableOn_rpow_mul_exp_neg_mul_sq hb
  have : 0 < (q : ℝ) := by exact_mod_cast hq
  linarith

lemma integral_chiKernel {q : ℕ} (hq : 0 < q) {b : ℝ} (hb : 0 < b) :
    ∫ h, chiKernel q b h = b ^ (-(q : ℝ) / 2) * (1 / 2) * Real.Gamma ((q : ℝ) / 2) := by
  unfold chiKernel
  rw [integral_indicator measurableSet_Ioi]
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  simpa only [Real.rpow_two, sub_add_cancel] using
    (integral_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ)) (q := (q : ℝ) - 1)
      (by norm_num) (by linarith) hb)

lemma integrable_chiDensity {q : ℕ} (hq : 0 < q) : Integrable (chiDensity q) :=
  (integrable_chiKernel hq (by norm_num : 0 < (1/2 : ℝ))).const_mul _

lemma integral_chiDensity {q : ℕ} (hq : 0 < q) : ∫ h, chiDensity q h = 1 := by
  unfold chiDensity
  rw [integral_const_mul, integral_chiKernel hq (by norm_num)]
  exact inv_mul_cancel₀ (chiNormalizer_pos hq).ne'

/-- Weighting by the radius changes the radial dimension from `q` to `q + 1`. -/
theorem chiDensity_sizeBias {q : ℕ} (hq : 0 < q) (h : ℝ) :
    h * chiDensity q h = chiMean q * chiDensity (q + 1) h := by
  by_cases hh : 0 < h
  · simp only [chiDensity, chiKernel, indicator_of_mem (mem_Ioi.mpr hh), Nat.cast_add_one,
      add_sub_cancel_right, chiMean]
    rw [Real.rpow_sub_one hh.ne']
    field_simp [hh.ne', (chiNormalizer_pos hq).ne', (chiNormalizer_pos (Nat.succ_pos q)).ne']
  · simp [chiDensity, chiKernel, hh]

lemma integrable_mul_chiDensity {q : ℕ} (hq : 0 < q) :
    Integrable (fun h ↦ h * chiDensity q h) := by
  simp_rw [chiDensity_sizeBias hq]
  exact (integrable_chiDensity (Nat.succ_pos q)).const_mul _

lemma integral_mul_chiDensity {q : ℕ} (hq : 0 < q) : ∫ h, h * chiDensity q h = chiMean q := by
  simp_rw [chiDensity_sizeBias hq]
  rw [integral_const_mul, integral_chiDensity (Nat.succ_pos q), mul_one]

private lemma chiDensity_mul_exp (q : ℕ) (t h : ℝ) :
    chiDensity q h * Real.exp (-(t * h ^ 2) / 2) =
      (chiNormalizer q)⁻¹ * chiKernel q ((1 + t) * (1 / 2)) h := by
  by_cases hh : 0 < h
  · simp only [chiDensity, chiKernel, indicator_of_mem (mem_Ioi.mpr hh), mul_assoc, ← Real.exp_add]
    congr 3
    ring
  · simp [chiDensity, chiKernel, hh]

lemma integrable_chiDensity_laplace {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun h ↦ chiDensity q h * Real.exp (-(t * h ^ 2) / 2)) := by
  simp_rw [chiDensity_mul_exp]
  exact (integrable_chiKernel hq (by positivity)).const_mul _

/-- The Laplace transform of half the squared standard Gaussian radius. -/
theorem integral_chiDensity_laplace {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t) :
    ∫ h : ℝ, chiDensity q h * Real.exp (-(t * h ^ 2) / 2) = (1 + t) ^ (-(q : ℝ) / 2) := by
  simp_rw [chiDensity_mul_exp]
  rw [integral_const_mul, integral_chiKernel hq (by positivity),
    Real.mul_rpow (by positivity) (by norm_num)]
  change (chiNormalizer q)⁻¹ * _ = _
  rw [mul_assoc ((1 + t) ^ _), mul_assoc ((1 + t) ^ _)]
  change (chiNormalizer q)⁻¹ * (_ * chiNormalizer q) = _
  field_simp [(chiNormalizer_pos hq).ne']

/-- The polar-coordinate radial integral, expressed in terms of the normalized chi law. -/
theorem integral_chiKernel_nat_eq {q : ℕ} (hq : 0 < q) (f : ℝ → ℝ) :
    (∫ r in Ioi (0 : ℝ), r ^ (q - 1) * Real.exp (-r ^ 2 / 2) * f r) =
      chiNormalizer q * ∫ r, chiDensity q r * f r := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr : 0 < r
  · simp only [indicator_of_mem (mem_Ioi.mpr hr), chiDensity, chiKernel]
    have hcast : ((q - 1 : ℕ) : ℝ) = q - 1 := by rw [Nat.cast_sub hq, Nat.cast_one]
    rw [← hcast, Real.rpow_natCast]
    rw [show -(1 / 2 : ℝ) * r ^ 2 = -r ^ 2 / 2 by ring]
    field_simp [(chiNormalizer_pos hq).ne']
  · simp [chiDensity, chiKernel, hr]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GaussianRadiusLaw
section
/-! # The radius of a standard Gaussian vector

Cartesian factorization yields the Gaussian volume density. Polar integration then gives
the distribution of the length of the vector.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

section

private theorem pi_gaussianReal_density (q : ℕ) :
    (Measure.pi fun _ : Fin q ↦ gaussianReal 0 1) =
      volume.withDensity (fun x : Fin q → ℝ ↦ ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  have hi := Integrable.fintype_prod (μ := fun i : Fin q ↦ volume.restrict (s i))
    (f := fun _ ↦ gaussianPDFReal 0 1) (fun _ ↦ (integrable_gaussianPDFReal 0 1).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall (fun x ↦
    Finset.prod_nonneg (fun i _ ↦ gaussianPDFReal_nonneg _ _ (x i)))),
    integral_fintype_prod_eq_prod (fun _ : Fin q ↦ gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ integral_nonneg (gaussianPDFReal_nonneg 0 1))]
  simp_rw [gaussianReal_apply_eq_integral 0 one_ne_zero]

private theorem prod_gaussianPDFReal (q : ℕ) (x : Fin q → ℝ) :
    (∏ i, gaussianPDFReal 0 1 (x i)) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ q * Real.exp (-‖WithLp.toLp 2 x‖ ^ 2 / 2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
    EuclideanSpace.real_norm_sq_eq, ← Finset.sum_div, Finset.sum_neg_distrib]

/-- The density of a standard Gaussian vector depends only on its Euclidean norm. -/
theorem euclidean_stdGaussian_density (q : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin q)) = volume.withDensity
      (fun x : EuclideanSpace ℝ (Fin q) ↦ ENNReal.ofReal
        ((Real.sqrt (2 * Real.pi))⁻¹ ^ q * Real.exp (-‖x‖ ^ 2 / 2))) := by
  rw [← map_pi_eq_stdGaussian, pi_gaussianReal_density]
  ext s hs
  have hm := PiLp.volume_preserving_toLp (Fin q)
  rw [Measure.map_apply hm.measurable hs, withDensity_apply _ (hm.measurable hs),
    withDensity_apply _ hs]
  simp_rw [prod_gaussianPDFReal]
  exact hm.setLIntegral_comp_preimage hs (f := fun x : EuclideanSpace ℝ (Fin q) ↦
    ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ q * Real.exp (-‖x‖ ^ 2 / 2))) (by fun_prop)

/-- Polar integration reduces an arbitrary radial observable to one real integral. -/
theorem integral_stdGaussian_norm {q : ℕ} (hq : 0 < q) (f : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin q), f ‖x‖ ∂stdGaussian _ =
      ((q : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin q)) 1) *
        (Real.sqrt (2 * Real.pi))⁻¹ ^ q) *
        ∫ r in Ioi (0 : ℝ), r ^ (q - 1) * Real.exp (-r ^ 2 / 2) * f r := by
  let _ : NeZero q := ⟨hq.ne'⟩
  rw [euclidean_stdGaussian_density, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  have hc : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ ^ q := by positivity
  simp only [ENNReal.toReal_ofReal (mul_nonneg hc (Real.exp_pos _).le), smul_eq_mul]
  rw [integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin q)))
    (fun r ↦ ((Real.sqrt (2 * Real.pi))⁻¹ ^ q * Real.exp (-r ^ 2 / 2)) * f r)]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul]
  rw [← mul_assoc (q : ℝ), mul_assoc ((q : ℝ) * _)]
  congr 1
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  ring

/-- Integrating the norm of a standard Gaussian vector against its chi density. -/
theorem integral_stdGaussian_norm_eq_chi {q : ℕ} (hq : 0 < q) (f : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin q), f ‖x‖ ∂stdGaussian _ =
      ∫ r, chiDensity q r * f r := by
  have h := integral_stdGaussian_norm hq (fun _ ↦ 1)
  rw [integral_chiKernel_nat_eq hq] at h
  simp only [integral_const, probReal_univ, one_smul, mul_one,
    integral_chiDensity hq] at h
  rw [integral_stdGaussian_norm hq, integral_chiKernel_nat_eq hq, ← mul_assoc, ← h, one_mul]

/-- Orthonormal coordinates give the same radial integral on an arbitrary Euclidean space. -/
theorem integral_stdGaussian_norm_eq_chi_finrank (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hq : 0 < Module.finrank ℝ E) (f : ℝ → ℝ) :
    ∫ x : E, f ‖x‖ ∂stdGaussian E = ∫ r, chiDensity (Module.finrank ℝ E) r * f r := by
  let e := (stdOrthonormalBasis ℝ E).repr
  have hm : MeasurePreserving e (stdGaussian E) (stdGaussian _) :=
    ⟨e.continuous.measurable, stdGaussian_map e⟩
  rw [← integral_stdGaussian_norm_eq_chi hq,
    ← hm.integral_comp e.toHomeomorph.measurableEmbedding (fun x ↦ f ‖x‖)]
  simp

/-- The length of a standard Gaussian vector in positive dimension has the chi law. -/
theorem map_norm_stdGaussian_eq_chi {q : ℕ} (hq : 0 < q) :
    (stdGaussian (EuclideanSpace ℝ (Fin q))).map (fun x ↦ ‖x‖) =
      volume.withDensity (fun r ↦ ENNReal.ofReal (chiDensity q r)) := by
  have := isFiniteMeasure_withDensity_ofReal (integrable_chiDensity hq).2
  ext s hs
  apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp
  rw [← integral_indicator_one hs, ← integral_indicator_one hs,
    integral_map (by fun_prop) ((measurable_one.indicator hs).aestronglyMeasurable),
    integral_stdGaussian_norm_eq_chi hq, integral_withDensity_eq_integral_toReal_smul
      (measurable_chiDensity q).ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (chiDensity_nonneg hq _), smul_eq_mul]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlaneCompression
section
/-!
# Iterating the compression of spherical maps

In the Tree case of the circuit dichotomy, each network compression replaces
the size bound `N` by `max 1 (N / a)`. Its table width satisfies
`w' ≤ 10 w + B log(2N)`. Here we count all successive table-building gates,
including the last contraction, and recover the exponent `log_a 10` in the
planar network bound used to exclude Tree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- The remaining vertex bound after `j` compression rounds. -/
def compressedVertexBound (a N j : ℕ) : ℕ := max 1 (N / a ^ j)

theorem compressedVertexBound_succ {a : ℕ} (ha : 1 < a) (N j : ℕ) :
    compressedVertexBound a N (j+1) = max 1 (compressedVertexBound a N j / a) := by
  unfold compressedVertexBound
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  by_cases h : N / a ^ j = 0
  · simp [h, Nat.div_eq_of_lt ha]
  · rw [max_eq_right (Nat.one_le_iff_ne_zero.mpr h)]

theorem compressedVertexBound_clog {a : ℕ} (ha : 1 < a) (N : ℕ) :
    compressedVertexBound a N (Nat.clog a N) = 1 :=
  max_eq_left (Nat.div_le_of_le_mul (by simpa using Nat.le_pow_clog ha N))

private theorem ten_pow_rounds_le {a N : ℕ} (ha : 1 < a) (hN : 1 ≤ N) :
    (10:ℝ)^Nat.clog a N ≤ 10 * (N:ℝ)^Real.logb a 10 := by
  have ha' : (1:ℝ) < a := by exact_mod_cast ha
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h := Nat.ceil_lt_add_one (Real.logb_nonneg ha' hN')
  rw [Real.natCeil_logb_natCast] at h
  calc
    _ = (10:ℝ) ^ ((Nat.clog a N:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (10:ℝ) ^ (Real.logb a N + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h.le
    _ = _ := by
      rw [Real.rpow_add (by norm_num : (0:ℝ) < 10), Real.rpow_one, mul_comm]
      congr 1
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 10),
        Real.rpow_def_of_pos (zero_lt_one.trans_le hN')]
      congr 1
      unfold Real.logb
      ring

/-- Adding a fixed width charge once makes the accumulated width geometric. -/
private theorem compressedWidth {w : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) {L : ℕ}
    (hu : ∀ i, i < L → w (i+1) ≤ 10 * w i + B) (j : ℕ) (hj : j ≤ L) :
    w j + B ≤ (10:ℝ)^j * (w 0 + B) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := hu j (by omega)
    have g := ih (by omega)
    rw [pow_succ]
    linarith only [h, g, hB]

/-- Uniform constants in the width and gate estimates give a uniform
`2 ^ (C * N^(log_a 10) * log(2N))` upper bound after all rounds. The last
entry of `cost` accounts for contraction at the one-vertex bound. -/
theorem iterated_compression_size {a N : ℕ} (ha : 1 < a) (hN : 1 ≤ N)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (w cost : ℕ → ℝ)
    (init : w 0 ≤ B * Real.log (2*N))
    (width : ∀ j, j < Nat.clog a N → w (j+1) ≤ 10 * w j + B * Real.log (2*N))
    (gates : ∀ j, j ≤ Nat.clog a N → cost j ≤ (2:ℝ)^(A * (w j + Real.log (2*N)))) :
    ∑ j ∈ Finset.range (Nat.clog a N + 1), cost j ≤
      (2:ℝ)^((10 / Real.log 2 + A * (20*B + 1)) * ((N:ℝ)^Real.logb a 10 * Real.log (2*N))) := by
  let L := Nat.clog a N
  let P := (N:ℝ)^Real.logb a 10
  let b := Real.log (2*N)
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : Real.log 2 ≤ b := Real.log_le_log (by norm_num) (show (2:ℝ) ≤ 2*N by linarith)
  have hP : 1 ≤ P := Real.one_le_rpow hN' (Real.logb_nonneg (by exact_mod_cast ha) (by norm_num))
  have hL := ten_pow_rounds_le ha hN
  change (10:ℝ)^L ≤ 10 * P at hL
  have hmax (j : ℕ) (hj : j ≤ L) : w j + b ≤ (20*B + 1) * (P*b) := by
    have hc := compressedWidth (mul_nonneg hB (hlog.le.trans hb)) width j hj
    have hi : (10:ℝ)^j ≤ 10*P := (pow_le_pow_right₀ (by norm_num) hj).trans hL
    have hh : (10:ℝ)^j * (w 0 + B*b) ≤ (10*P) * (2*B*b) := by
      apply (mul_le_mul_of_nonneg_left (show w 0 + B*b ≤ 2*B*b by linarith [init]) (by positivity)).trans
      exact mul_le_mul_of_nonneg_right hi (mul_nonneg (by positivity) (hlog.le.trans hb))
    change w j + B*b ≤ (10:ℝ)^j * (w 0 + B*b) at hc
    have hPb : b ≤ P*b := le_mul_of_one_le_left (hlog.le.trans hb) hP
    linarith only [hc, hh, hPb, mul_nonneg hB (hlog.le.trans hb)]
  let G := (2:ℝ) ^ (A * ((20*B + 1)*(P*b)))
  have allcost (j : ℕ) (hj : j < L+1) : cost j ≤ G :=
    (gates j (by omega)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (hmax j (by omega)) hA))
  have hround : (L : ℝ) ≤ 10 / Real.log 2 * (P*b) := by
    have hn : (L:ℝ) ≤ (10:ℝ)^L := by exact_mod_cast (Nat.lt_pow_self (a := 10) (n := L) (by decide)).le
    apply (hn.trans hL).trans
    have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ 10 * P by positivity)
    apply (le_div_iff₀ hlog).mpr at hh
    convert hh using 1
    ring
  calc
    _ ≤ ∑ _j ∈ Finset.range (L+1), G :=
      Finset.sum_le_sum fun j hj => allcost j (Finset.mem_range.mp hj)
    _ = ((L+1 : ℕ) : ℝ) * G := by simp
    _ ≤ (2:ℝ) ^ (L:ℝ) * G := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by norm_num) _)
      rw [Real.rpow_natCast]
      exact_mod_cast (show L+1 ≤ 2^L from Nat.lt_two_pow_self)
    _ ≤ (2:ℝ) ^ (10 / Real.log 2 * (P*b)) * G := by
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hround)
        (Real.rpow_nonneg (by norm_num) _)
    _ = _ := by
      dsimp only [G]
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      change _ = (10 / Real.log 2 + A * (20*B+1)) * (P*b)
      ring

/-- A one-step table-building bound iterates to the planar network estimate.
`cost n w` is the cost of computing the scalar sum with vertex bound `n` and
width `w`. It may share every intermediate table entry wherever it is used. -/
theorem planar_size_of_compression_step {a N W : ℕ} (ha : 1 < a) (hN : 1 ≤ N) (hW : 0 < W)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (cost : ℕ → ℕ → ℝ)
    (initial : (W : ℝ) ≤ B * Real.log (2*N))
    (base : ∀ w : ℕ, 0 < w → cost 1 w ≤ (2:ℝ)^(A * (w + Real.log 2)))
    (step : ∀ n w : ℕ, 1 < n → 0 < w → ∃ w' : ℕ, 0 < w' ∧
      (w' : ℝ) ≤ 10*w + B * Real.log (2*n) ∧
      cost n w ≤ (2:ℝ)^(A * (w + Real.log (2*n))) + cost (max 1 (n/a)) w') :
    cost N W ≤ (2:ℝ)^((10 / Real.log 2 + A * (20*B + 1)) *
      ((N:ℝ)^Real.logb a 10 * Real.log (2*N))) := by
  let n := compressedVertexBound a N
  have hpos (j : ℕ) : 1 ≤ n j := le_max_left _ _
  have hle (j : ℕ) : n j ≤ N := max_le hN (Nat.div_le_self _ _)
  have hlog (j : ℕ) : Real.log (2*n j) ≤ Real.log (2*N) :=
    Real.log_le_log (by positivity [show (0:ℝ) < n j by exact_mod_cast hpos j]) (by
      gcongr
      exact hle j)
  have hlogN : 0 ≤ Real.log (2*N) :=
    Real.log_nonneg (by
      have : (1:ℝ) ≤ N := by exact_mod_cast hN
      linarith)
  let Width := {w : ℕ // 0 < w}
  have hs (j : ℕ) (w : Width) : ∃ v : Width, (v.val : ℝ) ≤ 10 * w.val + B * Real.log (2*N) ∧
      cost (n j) w.val ≤ (2:ℝ)^(A * (w.val + Real.log (2*N))) + cost (n (j+1)) v.val := by
    by_cases hj : 1 < n j
    · obtain ⟨v, hvpos, hv, hc⟩ := step (n j) w.val hj w.property
      refine ⟨⟨v, hvpos⟩, hv.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hlog j) hB) _), hc.trans ?_⟩
      rw [show n (j+1) = max 1 (n j / a) from compressedVertexBound_succ ha N j]
      gcongr
      · norm_num
      · exact hle j
    · have heq : n j = 1 := le_antisymm (by omega) (hpos j)
      have heq' : n (j+1) = 1 := by
        rw [show n (j+1) = max 1 (n j / a) from compressedVertexBound_succ ha N j, heq, Nat.div_eq_of_lt ha]
        rfl
      refine ⟨w, ?_, ?_⟩
      · nlinarith only [mul_nonneg hB hlogN, Nat.cast_nonneg (α := ℝ) w.val]
      · rw [heq, heq']
        linarith only [Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (A * (w.val + Real.log (2*N)))]
  choose next hw hc using hs
  let v (j : ℕ) : Width := Nat.rec (motive := fun _ => Width) ⟨W,hW⟩ next j
  let w (j : ℕ) : ℕ := (v j).val
  let G (j : ℕ) := (2:ℝ)^(A * (w j + Real.log (2*N)))
  have hc' (j : ℕ) : cost (n j) (w j) ≤ G j + cost (n (j+1)) (w (j+1)) := hc j (v j)
  have total (j : ℕ) : cost N W ≤ ∑ i ∈ Finset.range j, G i + cost (n j) (w j) := by
    induction j with
    | zero => simp [n, compressedVertexBound, w, v, max_eq_right hN]
    | succ j ih =>
      have h := hc' j
      rw [Finset.sum_range_succ]
      linarith only [h, ih]
  let L := Nat.clog a N
  have hbase : cost (n L) (w L) ≤ G L := by
    rw [show n L = 1 from compressedVertexBound_clog ha N]
    apply (base _ (v L).property).trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply mul_le_mul_of_nonneg_left _ hA
    apply add_le_add_right
    apply Real.log_le_log (by norm_num)
    have : (1:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  calc
    _ ≤ ∑ i ∈ Finset.range L, G i + G L := (total L).trans (add_le_add_right hbase _)
    _ = ∑ i ∈ Finset.range (L+1), G i := (Finset.sum_range_succ ..).symm
    _ ≤ _ := iterated_compression_size ha hN A B hA hB (fun j => w j) G initial
      (fun j _ => hw j (v j)) (fun _ _ => le_rfl)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlaneSizeGap
section
/-!
# The grid size contradiction in the proof that every characteristic is Plane

The grid for a bipartite graph on `n` vertices has one site per row-column
intersection and two ends per line. For a fixed positive border lower-bound
exponent, we choose the subdivision parameter before taking `n` to infinity.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter

/-- The number of sites of the independent-set grid, in terms of the sizes
of the two vertex classes, obeys the quadratic estimate in the phase proof. -/
theorem bipartite_grid_size_le {u v n : ℕ} (h : u + v = n) :
    ((u * v + 2 * n : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 4 + 2 * n := by
  subst n
  push_cast
  nlinarith [sq_nonneg ((u : ℝ) - v)]

/-- The subdivision base can be fixed so the exponent of the quadratic grid
is strictly below the border-size exponent. -/
theorem exists_base_two_logb_ten_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℕ, 2 ≤ a ∧ 2 * Real.logb a 10 < δ := by
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
    (2 * Real.log 10 / δ)
  obtain ⟨a, ha, hlarge⟩ := ((eventually_ge_atTop (2 : ℕ)).and hlog).exists
  have ha' : (1 : ℝ) < a := by exact_mod_cast Nat.lt_of_succ_le ha
  refine ⟨a, ha, ?_⟩
  rw [Real.logb, ← mul_div_assoc, div_lt_iff₀ (Real.log_pos ha')]
  simpa only [Function.comp_apply, mul_comm δ] using (div_lt_iff₀ hδ).mp hlarge

/-- On a quadratic-size grid, a fixed power of the number of sites times its
logarithm is eventually smaller than any strictly higher power of `n`. -/
theorem eventually_grid_exponent_lt {N : ℕ → ℕ} {p δ C : ℝ}
    (hp : 0 ≤ p) (hgap : 2 * p < δ) (hC : 0 < C)
    (hgrid : ∀ᶠ n : ℕ in atTop, 0 < N n ∧ (N n : ℝ) ≤ (n : ℝ) ^ 2 / 4 + 2 * n) :
    ∀ᶠ n : ℕ in atTop, C * (N n : ℝ) ^ p * Real.log (2 * N n) < (n : ℝ) ^ δ := by
  have hsmall := ((isLittleO_log_rpow_atTop (sub_pos.mpr hgap)).const_mul_left
    (2 * C)).comp_tendsto tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < ‖(n : ℝ) ^ (δ - 2 * p)‖ := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  filter_upwards [hgrid, eventually_ge_atTop 8,
    hsmall.eventuallyLT_norm_of_eventually_pos hpos] with n hn h8 hlog
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast h8
  have hnpos : (0 : ℝ) < n := by linarith
  have hNpos : (0 : ℝ) < N n := Nat.cast_pos.mpr hn.1
  have hN2 : 2 * (N n : ℝ) ≤ (n : ℝ) ^ 2 := by
    nlinarith [hn.2, mul_nonneg hnpos.le (sub_nonneg.mpr hn8)]
  have hN : (N n : ℝ) ≤ (n : ℝ) ^ 2 := by linarith
  have hNpow : (N n : ℝ) ^ p ≤ (n : ℝ) ^ (2 * p) := by
    convert Real.rpow_le_rpow hNpos.le hN hp using 1
    exact Real.rpow_natCast_mul hnpos.le 2 p
  have hNlog : Real.log (2 * (N n : ℝ)) ≤ 2 * Real.log n := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 2) hNpos) hN2
  have hnlog := Real.log_nonneg (show (1 : ℝ) ≤ n by linarith)
  change ‖2 * C * Real.log n‖ < ‖(n : ℝ) ^ (δ - 2 * p)‖ at hlog
  rw [Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.rpow_nonneg hnpos.le _)] at hlog
  calc
    C * (N n : ℝ) ^ p * Real.log (2 * N n)
        ≤ C * (N n : ℝ) ^ p * (2 * Real.log n) := by gcongr
    _ ≤ C * (n : ℝ) ^ (2 * p) * (2 * Real.log n) := by gcongr
    _ = (n : ℝ) ^ (2 * p) * (2 * C * Real.log n) := by ring
    _ < (n : ℝ) ^ (2 * p) * (n : ℝ) ^ (δ - 2 * p) :=
      mul_lt_mul_of_pos_left hlog (Real.rpow_pos_of_pos hnpos _)
    _ = (n : ℝ) ^ δ := by rw [← Real.rpow_add hnpos]; congr 1; ring

/-- No exact and degree-`n` border circuit sizes can satisfy both the
compression estimate for every fixed base and the Tree lower bound on the
same graph family. The constants and eventual thresholds may depend on the
base. -/
theorem grid_circuit_size_bounds_incompatible (N exactSize borderSize : ℕ → ℕ)
    (hgrid : ∀ᶠ n : ℕ in atTop, 0 < N n ∧ (N n : ℝ) ≤ (n : ℝ) ^ 2 / 4 + 2 * n)
    (hborder : ∀ᶠ n : ℕ in atTop, borderSize n ≤ exactSize n)
    (hupper : ∀ a : ℕ, 2 ≤ a → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (exactSize n : ℝ) ≤ (2 : ℝ) ^ (C * (N n : ℝ) ^ Real.logb a 10 * Real.log (2 * N n)))
    {δ : ℝ} (hδ : 0 < δ)
    (hlower : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) ^ δ) ≤ (borderSize n : ℝ)) :
    False := by
  obtain ⟨a, ha, hgap⟩ := exists_base_two_logb_ten_lt hδ
  obtain ⟨C, hC, hsize⟩ := hupper a ha
  have ha' : (1 : ℝ) < a := by exact_mod_cast Nat.lt_of_succ_le ha
  have hne := eventually_grid_exponent_lt (Real.logb_nonneg ha' (by norm_num)) hgap hC hgrid
  obtain ⟨n, hn, hl, hb, hu⟩ := (hne.and (hlower.and (hborder.and hsize))).exists
  have hbe : (borderSize n : ℝ) ≤ (exactSize n : ℝ) := by exact_mod_cast hb
  exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hn).not_ge
    (hl.trans (hbe.trans hu))

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetGrid.IndependentSetGrid
section
/-! # The bit-wire grid for a bipartite independent-set polynomial

Each crossing propagates both line bits and, at an edge, forbids the occupied
pair. Summing the network over every wire segment gives the weighted
independent-set enumerator over any commutative semiring.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace IndependentSetGrid

open scoped BigOperators Classical

variable {m n : ℕ} {R : Type*} [CommSemiring R]

/-- One occupation bit for each of the two vertex classes. -/
abbrev Bits (m n : ℕ) := (Fin m → Bool) × (Fin n → Bool)

/-- Horizontal and vertical segment labels. Each line has one more segment than crossings. -/
abbrev Wires (m n : ℕ) :=
  (Fin m → Fin (n + 1) → Bool) × (Fin n → Fin (m + 1) → Bool)

/-- The selected vertices contain no edge. -/
def Independent (E : Fin m → Fin n → Prop) (b : Bits m n) : Prop :=
  ∀ i j, E i j → b.1 i = true → b.2 j ≠ true

/-- The local table in left, top, right, bottom order. -/
def crossing (edge : Prop) (l t r b : Bool) : R :=
  if l = r ∧ t = b ∧ (edge → l = true → t ≠ true) then 1 else 0

/-- Contraction with arbitrary unary tables at both ends of every line. -/
def contraction (E : Fin m → Fin n → Prop)
    (left right : Fin m → Bool → R) (top bottom : Fin n → Bool → R) : R :=
  ∑ w : Wires m n,
    ((∏ i, left i (w.1 i 0) * right i (w.1 i (Fin.last n))) *
      ∏ j, top j (w.2 j 0) * bottom j (w.2 j (Fin.last m))) *
    ∏ p : Fin m × Fin n, crossing (E p.1 p.2)
      (w.1 p.1 p.2.castSucc) (w.2 p.2 p.1.castSucc) (w.1 p.1 p.2.succ) (w.2 p.2 p.1.succ)

/-- The independent-set generating sum with a unary weight at each vertex. -/
def generatingSum (E : Fin m → Fin n → Prop)
    (row : Fin m → Bool → R) (col : Fin n → Bool → R) : R :=
  ∑ b : Bits m n, if Independent E b then
    (∏ i, row i (b.1 i)) * ∏ j, col j (b.2 j) else 0

private def fill (b : Bits m n) : Wires m n := (fun i _ => b.1 i, fun j _ => b.2 j)

private def entrance (w : Wires m n) : Bits m n := (fun i => w.1 i 0, fun j => w.2 j 0)

private theorem constant_of_adjacent {k : ℕ} (x : Fin (k + 1) → Bool)
    (h : ∀ t : Fin k, x t.castSucc = x t.succ) (t : Fin (k + 1)) : x 0 = x t :=
  Fin.inductionOn t rfl fun j ih => ih.trans (h j)

/-- Contracting the crossings enforces a single bit on each row and column.
The two endpoint weights multiply on each occupied or unoccupied line. -/
theorem contraction_eq_generatingSum (E : Fin m → Fin n → Prop)
    (left right : Fin m → Bool → R) (top bottom : Fin n → Bool → R) :
    contraction E left right top bottom =
      generatingSum E (fun i b => left i b * right i b) (fun j b => top j b * bottom j b) := by
  classical
  unfold contraction generatingSum
  symm
  apply Fintype.sum_of_injective fill
  · exact Function.LeftInverse.injective (g := entrance) (fun _ => rfl)
  · intro w hw
    have hbad : ¬(∀ (i : Fin m) (j : Fin n),
        w.1 i j.castSucc = w.1 i j.succ ∧ w.2 j i.castSucc = w.2 j i.succ ∧
        (E i j → w.1 i j.castSucc = true → w.2 j i.castSucc ≠ true)) := by
      intro h
      apply hw
      refine ⟨entrance w, Prod.ext ?_ ?_⟩
      · funext i j
        exact constant_of_adjacent (w.1 i) (fun t => (h i t).1) j
      · funext j i
        exact constant_of_adjacent (w.2 j) (fun t => (h t j).2.1) i
    simp only [crossing, Fintype.prod_boole, Prod.forall, hbad, ite_false, mul_zero]
  · intro b
    simp only [crossing, fill, eq_self, true_and, Fintype.prod_boole, Prod.forall]
    unfold Independent
    split_ifs <;> simp

/-- The homogeneous bipartite independent-set polynomial has two variable weights
per graph vertex. -/
def polynomial (E : Fin m → Fin n → Prop) : MvPolynomial ((Fin m ⊕ Fin n) × Bool) R :=
  generatingSum E (fun i b => MvPolynomial.X (Sum.inl i, b))
    (fun j b => MvPolynomial.X (Sum.inr j, b))

/-- With variable entrance tables and all-one exits the grid computes the paper's
polynomial over every coefficient semiring. -/
theorem contraction_eq_polynomial (E : Fin m → Fin n → Prop) :
    contraction E (fun i b => MvPolynomial.X (Sum.inl i, b)) (fun _ _ => 1)
      (fun j b => MvPolynomial.X (Sum.inr j, b)) (fun _ _ => 1) =
      polynomial (R := R) E := by
  simp only [contraction_eq_generatingSum, mul_one, polynomial]

end IndependentSetGrid

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0046x1
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpineNet
section
/-!
# Approximation of the support of the spine ball

Finite subsets of the closed unit ball containing its center approximate its
support function pointwise. This is the geometric limit in the proof of
Theorem `thm:student`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Metric Set
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The support function of a finite spine configuration together with its center. -/
noncomputable def spineSupport (B : Finset E) (g : E) : ℝ := by
  classical
  exact (insert 0 B).sup' (Finset.insert_nonempty _ _) (fun x => ⟪g, x⟫_ℝ)

theorem spineSupport_nonneg (B : Finset E) (g : E) : 0 ≤ spineSupport B g := by
  classical
  simpa only [spineSupport, inner_zero_right] using
    (Finset.le_sup' (fun x => ⟪g, x⟫_ℝ) (Finset.mem_insert_self 0 B))

theorem inner_le_spineSupport {B : Finset E} {x : E} (hx : x ∈ B) (g : E) :
    ⟪g, x⟫_ℝ ≤ spineSupport B g := by
  classical
  exact Finset.le_sup' _ (Finset.mem_insert_of_mem hx)

theorem spineSupport_le_norm {B : Finset E} (hB : ∀ x ∈ B, ‖x‖ ≤ 1) (g : E) :
    spineSupport B g ≤ ‖g‖ := by
  classical
  apply Finset.sup'_le
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · simp
  · exact (real_inner_le_norm _ _).trans
      (by simpa using mul_le_mul_of_nonneg_left (hB _ hx) (norm_nonneg g))

theorem continuous_spineSupport (B : Finset E) : Continuous (spineSupport B) := by
  classical
  exact Continuous.finset_sup'_apply (Finset.insert_nonempty _ _)
    (fun x _ => continuous_id.inner (continuous_const (y := x)))

/-- An internal finite net for the closed unit ball, including the origin. -/
theorem exists_spine_net (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Finset E, 0 ∈ B ∧ (∀ x ∈ B, ‖x‖ ≤ 1) ∧
      ∀ y : E, ‖y‖ ≤ 1 → ∃ x ∈ B, ‖y - x‖ < ε := by
  classical
  obtain ⟨s, hs, hfin, hcover⟩ := (isCompact_closedBall (0 : E) 1).finite_cover_balls hε
  refine ⟨insert 0 hfin.toFinset, Finset.mem_insert_self _ _, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    · simpa using hs (hfin.mem_toFinset.mp hx)
  · intro y hy
    have hmem := hcover (show y ∈ closedBall 0 1 by simpa using hy)
    obtain ⟨x, hx, hxy⟩ := by simpa only [mem_iUnion, exists_prop] using hmem
    exact ⟨x, Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hx), by
      simpa only [mem_ball, dist_eq_norm] using hxy⟩

/-- The support error of a finite net is at most its mesh times the norm of
the test vector. -/
theorem norm_sub_mesh_le_spineSupport {B : Finset E} {ε : ℝ}
    (hnet : ∀ y : E, ‖y‖ ≤ 1 → ∃ x ∈ B, ‖y - x‖ < ε) (g : E) :
    ‖g‖ - ‖g‖ * ε ≤ spineSupport B g := by
  by_cases hg : g = 0
  · simpa [hg] using spineSupport_nonneg B (0 : E)
  have hunit := NormedSpace.norm_normalize hg
  obtain ⟨x, hx, hdist⟩ := hnet _ hunit.le
  have hinner : ⟪g, NormedSpace.normalize g⟫_ℝ = ‖g‖ := by
    rw [NormedSpace.normalize, real_inner_smul_right, real_inner_self_eq_norm_mul_norm,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hg)]
  have hCS := (real_inner_le_norm g (NormedSpace.normalize g - x)).trans
    (mul_le_mul_of_nonneg_left hdist.le (norm_nonneg g))
  rw [inner_sub_right, hinner] at hCS
  exact (sub_le_comm.mp hCS).trans (inner_le_spineSupport hx g)

/-- The finite configurations in the proof of the spine-ball inequality. -/
theorem exists_spineSupport_net (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ B : ℕ → Finset E, (∀ n, 0 ∈ B n) ∧ (∀ n x, x ∈ B n → ‖x‖ ≤ 1) ∧
      ∀ g, Tendsto (fun n => spineSupport (B n) g) atTop (𝓝 ‖g‖) := by
  choose B hzero hB hnet using fun n : ℕ =>
    exists_spine_net E (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨B, hzero, hB, fun g => ?_⟩
  have ht : Tendsto (fun n : ℕ => ‖g‖ - ‖g‖ * (1 / ((n : ℝ) + 1))) atTop (𝓝 ‖g‖) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := ‖g‖)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun n => norm_sub_mesh_le_spineSupport (hnet n) g) (fun n => spineSupport_le_norm (hB n) g)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpineGaussian
section
/-!
# The standard Gaussian on a page of the book

The component on the spine and the normal coordinate are independent,
with the standard Gaussian laws on their respective spaces.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory WithLp

section

/-- Appending an independent real standard normal to a standard Gaussian
on the spine gives the standard Gaussian on a page. -/
theorem stdGaussian_prod_gaussianReal_map (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ((stdGaussian E).prod (gaussianReal 0 1)).map (toLp 2) = stdGaussian (WithLp 2 (E × ℝ)) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_prod, charFun_stdGaussian, charFun_stdGaussian, charFun_gaussianReal,
    ← Complex.exp_add]
  congr 1
  simp only [← Complex.ofReal_pow, WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]
  ring

end

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.Fused.B0046x3
section
-- SOURCE OAI.LinearAlgebra.SpectralBooks.NormalTail
section
/-! # Standard normal upper tail -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Set

section

/-- The standard normal upper-tail function. -/
noncomputable def normalTail (s : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Ioi s)

theorem normalTail_nonneg (s : ℝ) : 0 ≤ normalTail s := measureReal_nonneg

theorem normalTail_le_one (s : ℝ) : normalTail s ≤ 1 := measureReal_le_one

theorem normalTail_continuous : Continuous normalTail := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  change Continuous (fun b : ℝ ↦ (gaussianReal 0 1).real (Ioi b))
  rw [continuous_iff_continuousAt]
  intro s
  have h : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi (s - 1)) (gaussianReal 0 1) :=
    (integrable_const _).integrableOn
  simpa only [setIntegral_one_eq_measureReal] using
    (h.continuousOn_Ici_primitive_Ioi.continuousAt (Ici_mem_nhds (by linarith : s - 1 < s)))

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.NormalHinge
section
/-! # A Gaussian first moment on a half-line

The explicit first moment evaluates the expected gain when a book tip
at height `a` exceeds a fixed spine support value `h`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open ProbabilityTheory MeasureTheory Filter Set Real
open scoped Topology

/-- The first moment of a standard normal restricted to a half-line is the
normal density at its endpoint. -/
theorem normal_truncated_first_moment (s : ℝ) :
    (∫ z in Ioi s, z ∂gaussianReal 0 1) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-s ^ 2 / 2) := by
  let b : ℝ := 1 / 2
  have hb : 0 < b := by norm_num [b]
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ ↦ -exp (-b * y ^ 2))
      (x * exp (-b * x ^ 2)) x := by
    convert! (((hasDerivAt_pow 2 x).const_mul (-b)).exp).neg using 1
    dsimp [b]
    ring
  have ht : Tendsto (fun y : ℝ ↦ -exp (-b * y ^ 2)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp
      ((tendsto_pow_atTop (α := ℝ) two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr hb))).neg
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' (a := s) (fun x _ ↦ hd x)
    (integrable_mul_exp_neg_mul_sq hb).integrableOn ht
  rw [← integral_indicator measurableSet_Ioi, integral_gaussianReal_eq_integral_smul one_ne_zero]
  calc
    _ = ∫ z, (Ioi s).indicator (fun z ↦ (√(2 * π))⁻¹ * (z * exp (-b * z ^ 2))) z := by
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : z ∈ Ioi s
      · simp [indicator_of_mem hz, gaussianPDFReal, smul_eq_mul, b, div_eq_mul_inv,
          mul_assoc, mul_comm, mul_left_comm]
      · simp [indicator_of_notMem hz]
    _ = (√(2 * π))⁻¹ * (∫ z in Ioi s, z * exp (-b * z ^ 2)) := by
      rw [integral_indicator measurableSet_Ioi, integral_const_mul]
    _ = _ := by
      rw [hI]
      simp [b, div_eq_mul_inv, mul_comm]

/-- For positive height the expected positive part is a truncated first
moment minus the threshold times the upper-tail mass. -/
theorem normalHinge_integral (a h : ℝ) (ha : 0 < a) :
    (∫ z, max (a * z - h) 0 ∂gaussianReal 0 1) =
      a * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(h / a) ^ 2 / 2) -
        h * normalTail (h / a) := by
  have hid : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)
  have hind : (fun z : ℝ ↦ max (a * z - h) 0) =
      (Ioi (h / a)).indicator (fun z ↦ a * z - h) := by
    funext z
    by_cases hz : z ∈ Ioi (h / a)
    · rw [indicator_of_mem hz, max_eq_left]
      exact sub_nonneg.mpr (by simpa [mul_comm] using ((div_lt_iff₀ ha).mp hz).le)
    · rw [indicator_of_notMem hz, max_eq_right]
      exact sub_nonpos.mpr (by simpa [mul_comm] using (le_div_iff₀ ha).mp (le_of_not_gt hz))
  rw [normalTail, hind, integral_indicator measurableSet_Ioi,
    integral_sub (hid.const_mul a).integrableOn (integrable_const h),
    integral_const_mul, normal_truncated_first_moment, setIntegral_const, smul_eq_mul]
  ring

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GaussianTest
section
/-! # Quantile consequences of the Gaussian rectangular bound

The normal tail is the real probability of an upper ray under the standard
normal measure. The quantile is the generalized inverse of its CDF.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

noncomputable section

/-- The lower quantile `Φ⁻¹(p)` of the standard normal distribution. -/
def stdNormalQuantile (p : ℝ) : ℝ := sInf {x : ℝ | p ≤ cdf (gaussianReal 0 1) x}

theorem normalTail_eq_one_sub_cdf (x : ℝ) :
    normalTail x = 1 - cdf (gaussianReal 0 1) x := by
  rw [normalTail, cdf_eq_real, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]

theorem normalTail_zero : normalTail 0 = 1 / 2 := by
  let μ := gaussianReal 0 1
  have : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  have hneg : μ.map (fun x : ℝ => -x) = μ := by simp [μ, gaussianReal_map_neg]
  have heq : μ.real (Ioi 0) = μ.real (Iio 0) := calc
    μ.real (Ioi 0) = (μ.map (fun x : ℝ => -x)).real (Ioi 0) := by rw [hneg]
    _ = μ.real (Iio 0) := by
      rw [map_measureReal_apply measurable_neg measurableSet_Ioi]
      congr 1
      ext x
      simp
  have hleft : μ.real (Iio 0) = μ.real (Iic 0) := measureReal_congr Iio_ae_eq_Iic
  have hsum := measureReal_add_measureReal_compl (μ := μ) (s := Iic (0 : ℝ)) measurableSet_Iic
  rw [compl_Iic, probReal_univ] at hsum
  change μ.real (Ioi 0) = 1 / 2
  linarith

/-- The finite Gaussian test, with the zero loads omitted as in the Gaussian corollary. -/
def GaussianBound (m : Fin 3 → ℝ) (L : ℝ) : Prop :=
  ∑ i ∈ Finset.univ.filter (fun i => 0 < m i),
    normalTail (Real.sqrt (2 * Real.log (L / m i))) ≤ 1

theorem gaussianBound_smul_iff {m : Fin 3 → ℝ} {L c : ℝ} (hc : 0 < c) :
    GaussianBound (fun i => c * m i) (c * L) ↔ GaussianBound m L := by
  simp [GaussianBound, mul_div_mul_left _ _ hc.ne', mul_pos_iff_of_pos_left hc]

private theorem normalTail_antitone' : Antitone normalTail :=
  fun _ _ hab => measureReal_mono (Ioi_subset_Ioi hab)

/-- Increasing the rank parameter weakens the Gaussian test. -/
theorem GaussianBound.mono {m : Fin 3 → ℝ} {L U : ℝ} (h : GaussianBound m L)
    (hL : 0 ≤ L) (hLU : L ≤ U) : GaussianBound m U := by
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) h
  have hm := (Finset.mem_filter.mp hi).2
  apply normalTail_antitone'
  obtain rfl | hpos := hL.eq_or_lt
  · simp
  apply Real.sqrt_le_sqrt
  gcongr

/-- Decreasing a set of loads weakens the Gaussian test. In particular this
allows passage from rounded integer widths to the unrounded lower estimates. -/
theorem GaussianBound.lowerLoads {m n : Fin 3 → ℝ} {L : ℝ} (h : GaussianBound n L)
    (hL : 0 < L) (hmn : ∀ i, m i ≤ n i) : GaussianBound m L := by
  unfold GaussianBound at *
  simp only [Finset.sum_filter] at *
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
  by_cases hi : 0 < m i
  · rw [ite_eq_left hi, ite_eq_left (hi.trans_le (hmn i))]
    apply normalTail_antitone'
    apply Real.sqrt_le_sqrt
    have hn := hi.trans_le (hmn i)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hL hn)
      (div_le_div_of_nonneg_left hL.le hi (hmn i))) (by norm_num)
  · rw [ite_eq_right hi]
    split
    · exact normalTail_nonneg _
    · rfl

/-- Fixed-load Gaussian bounds pass to limits of positive rank parameters. -/
theorem gaussianBound_of_tendsto {α : Type*} {f : Filter α} [f.NeBot]
    {m : Fin 3 → ℝ} {v : α → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hv : Filter.Tendsto v f (nhds L)) (h : ∀ᶠ t in f, GaussianBound m (v t)) :
    GaussianBound m L := by
  unfold GaussianBound at *
  apply le_of_tendsto _ h
  apply tendsto_finsetSum
  intro i hi
  have hm := (Finset.mem_filter.mp hi).2
  apply normalTail_continuous.continuousAt.tendsto.comp
  apply Filter.Tendsto.sqrt
  exact Filter.Tendsto.const_mul 2 ((hv.div_const (m i)).log (div_ne_zero hL hm.ne'))

/-- A positive load whose normal tail is at most `1 - p` gives a lower bound
on the ratio of the rank parameter to the load. -/
theorem exp_quantile_le_ratio {p m L : ℝ} (hp : 1 / 2 < p) (hm : 0 < m) (hmL : m ≤ L)
    (h : normalTail (Real.sqrt (2 * Real.log (L / m))) ≤ 1 - p) :
    Real.exp (stdNormalQuantile p ^ 2 / 2) ≤ L / m := by
  let z := Real.sqrt (2 * Real.log (L / m))
  let A := {x : ℝ | p ≤ cdf (gaussianReal 0 1) x}
  have hz : z ∈ A := by
    rw [normalTail_eq_one_sub_cdf] at h
    exact show p ≤ _ by linarith
  have hA : 0 ∈ lowerBounds A := by
    intro x hx
    by_contra! hxneg
    have hle := monotone_cdf (gaussianReal 0 1) hxneg.le
    have hhalf := normalTail_zero
    rw [normalTail_eq_one_sub_cdf] at hhalf
    exact (not_lt_of_ge (show p ≤ 1 / 2 by linarith [show p ≤ _ from hx])) hp
  have hq0 : 0 ≤ stdNormalQuantile p := le_csInf ⟨z, hz⟩ hA
  have hqz : stdNormalQuantile p ≤ z := csInf_le ⟨0, hA⟩ hz
  have hlog := Real.log_nonneg ((one_le_div hm).mpr hmL)
  have hzsq : z ^ 2 = 2 * Real.log (L / m) := Real.sq_sqrt (by positivity)
  calc
    _ ≤ Real.exp (Real.log (L / m)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_le_sq' (by linarith : -z ≤ stdNormalQuantile p) hqz]
    _ = L / m := Real.exp_log (div_pos (hm.trans_le hmL) hm)

/-- The Gaussian test at the three square loads gives the exponential square
constant in the characteristic-wise alternative. -/
theorem gaussian_square_lower_bound {L : ℝ} (hflat : 2 ≤ L)
    (h : GaussianBound (fun _ => 2) L) :
    2 * Real.exp (stdNormalQuantile (2 / 3) ^ 2 / 2) ≤ L := by
  simp [GaussianBound, -Real.sqrt_mul] at h
  have he := exp_quantile_le_ratio (p := 2 / 3) (by norm_num) (by norm_num) hflat (by linarith)
  linarith

/-- The two equal loads in a rectangular shape at exponent two give the
Gaussian bound on each admissible dual weight. -/
theorem gaussian_dual_weight_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : GaussianBound ![1 + t, 2, 1 + t] 2) :
    t ≤ 2 * Real.exp (-(stdNormalQuantile (3 / 4) ^ 2) / 2) - 1 := by
  have hpos : 0 < 1 + t := by linarith
  simp [GaussianBound, -Real.sqrt_mul, Finset.sum_filter, Fin.sum_univ_three, hpos, normalTail_zero] at h
  have he := exp_quantile_le_ratio (p := 3 / 4) (by norm_num) hpos (by linarith : 1 + t ≤ 2)
    (by linarith)
  rw [le_div_iff₀ hpos] at he
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
  linarith [(le_div_iff₀ (Real.exp_pos (stdNormalQuantile (3 / 4) ^ 2 / 2))).2
    (by linarith [mul_comm (1 + t) (Real.exp (stdNormalQuantile (3 / 4) ^ 2 / 2))] :
      (1+t) * Real.exp (stdNormalQuantile (3 / 4) ^ 2 / 2) ≤ 2)]

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StudentEndpoints
section
/-!
# Independent height optimization at endpoint wire loads

In the proof of the Student bound, each interior load gives an attained
one-variable optimum. A zero load requires heights tending to zero. A load
equal to the log-rank can be decreased and recovered by continuity.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Topology

/-- Optimize each positive height independently. Sites whose optimum is
attained only in the limit at zero use the same vanishing auxiliary height. -/
private theorem sum_le_of_height_choices {ι : Type*} [Fintype ι]
    {m gain : ι → ℝ} {cost : ℝ → ℝ} {C : ℝ}
    (hheight : ∀ a : ι → ℝ, (∀ i, 0 < a i) →
      ∑ i, a i * m i ≤ C + ∑ i, cost (a i))
    (hzero : Tendsto cost (𝓝[>] 0) (𝓝 0))
    (hgainzero : ∀ i, m i = 0 → gain i = 0)
    (hgain : ∀ i, m i ≠ 0 → ∃ a > 0, gain i ≤ a * m i - cost a) :
    ∑ i, gain i ≤ C := by
  classical
  have aux (i : ι) : ∃ (a : ℝ → ℝ) (v : ℝ), gain i ≤ v ∧ (∀ t > 0, 0 < a t) ∧
      Tendsto (fun t ↦ a t * m i - cost (a t)) (𝓝[>] 0) (𝓝 v) := by
    by_cases hi : m i = 0
    · refine ⟨id, 0, (hgainzero i hi).le, fun t ht ↦ ht, ?_⟩
      simpa [hi] using hzero.neg
    · obtain ⟨a, ha, hva⟩ := hgain i hi
      exact ⟨fun _ ↦ a, _, hva, fun _ _ ↦ ha, tendsto_const_nhds⟩
  choose a v hv ha hlim using aux
  apply (Finset.sum_le_sum fun i _ ↦ hv i).trans
  apply le_of_tendsto (tendsto_finsetSum _ fun i _ ↦ hlim i)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Finset.sum_sub_distrib]
  linarith [hheight (fun i ↦ a i t) (fun i ↦ ha i t ht)]

/-- The independent height inequality and the interior one-variable optimum
imply the sum of tails bound for all loads between zero and the log-rank.
Only continuity of the tail as a function of load at the upper endpoint is used. -/
theorem student_bound_of_height {ι : Type*} [Fintype ι]
    {m : ι → ℝ} {cost tailAtLoad : ℝ → ℝ} {C L : ℝ}
    (hC : 0 < C) (hL : 0 < L) (hm : ∀ i, 0 ≤ m i) (hmL : ∀ i, m i ≤ L)
    (hheight : ∀ a : ι → ℝ, (∀ i, 0 < a i) →
      ∑ i, a i * m i ≤ C + ∑ i, cost (a i))
    (hzero : Tendsto cost (𝓝[>] 0) (𝓝 0))
    (hopt : ∀ x, 0 < x → x < L → ∃ a > 0, C * tailAtLoad x ≤ a * x - cost a)
    (hcont : ContinuousWithinAt tailAtLoad (Iio L) L) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < m i), tailAtLoad (m i) ≤ 1 := by
  classical
  let s := Finset.univ.filter (fun i ↦ 0 < m i)
  let load (x : ℝ) (i : ι) := if m i = L then x else m i
  have hlim (i : ι) : Tendsto (fun x ↦ tailAtLoad (load x i))
      (𝓝[<] L) (𝓝 (tailAtLoad (m i))) := by
    by_cases hi : m i = L
    · simpa [load, hi] using hcont.tendsto
    · simp [load, hi]
  apply le_of_tendsto (tendsto_finsetSum s fun i _ ↦ hlim i)
  filter_upwards [Ioo_mem_nhdsLT hL] with x hx
  have hle (i : ι) : load x i ≤ m i := by
    by_cases hi : m i = L <;> simp [load, hi, hx.2.le]
  have hlt (i : ι) : load x i < L := by
    by_cases hi : m i = L
    · simpa [load, hi] using hx.2
    · simpa [load, hi] using lt_of_le_of_ne (hmL i) hi
  have hpos (i : ι) : 0 < load x i ↔ 0 < m i := by
    by_cases hi : m i = L <;> simp [load, hi, hL, hx.1]
  have hnonneg (i : ι) : 0 ≤ load x i := by
    by_cases hi : m i = L <;> simp [load, hi, hx.1.le, hm i]
  let g i := if 0 < m i then C * tailAtLoad (load x i) else 0
  have hsum : ∑ i, g i ≤ C := by
    apply sum_le_of_height_choices (m := load x) (cost := cost) _ hzero
    · intro i hi
      have hn : ¬ 0 < m i := fun h ↦ (ne_of_gt ((hpos i).2 h)) hi
      simp [g, hn]
    · intro i hi
      have hp := lt_of_le_of_ne (hnonneg i) (Ne.symm hi)
      simpa [g, (hpos i).1 hp] using hopt _ hp (hlt i)
    · intro a ha
      exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (ha i).le).trans
        (hheight a ha)
  apply (mul_le_mul_iff_right₀ hC).mp
  simpa [g, s, Finset.mul_sum, Finset.sum_filter] using hsum

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StudentOptimizer
section
/-! # Choice of heights in the Student bound -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- The finite height at which the coefficient of the linear term equals the load. -/
theorem exists_studentHeight {q : ℕ} (hq : 0 < q) {L m : ℝ} (hm : 0 < m)
    (hmL : m < L) :
    ∃ a : ℝ, 0 < a ∧ L * (1 + a⁻¹ ^ 2) ^ (-(q : ℝ) / 2) = m ∧
      Real.sqrt ((q : ℝ) + 1) / a =
        Real.sqrt (((q : ℝ) + 1) * ((L / m) ^ (2 / (q : ℝ)) - 1)) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hratio : 1 < L / m := (one_lt_div hm).mpr hmL
  have hr : 0 < (L / m) ^ (2 / (q : ℝ)) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow hratio (by positivity))
  refine ⟨(Real.sqrt _)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hr), ?_, ?_⟩
  · rw [inv_inv, Real.sq_sqrt hr.le, add_sub_cancel, ← Real.rpow_mul (by linarith : 0 ≤ L/m)]
    have hpow : (2 / (q : ℝ)) * (-(q : ℝ) / 2) = -1 := by field_simp
    rw [hpow, Real.rpow_neg_one]
    field_simp [(hm.trans hmL).ne']
  · rw [div_inv_eq_mul, Real.sqrt_mul (by positivity : 0 ≤ (q : ℝ) + 1)]

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StudentThreshold
section
/-! # The limiting threshold in the Student bound

The squared threshold for a fixed positive wire load tends to twice the natural
logarithm of the ratio of the log-rank to the load, as the flat dimension grows.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped Topology

/-- The squared threshold in the Student tail bound tends to its Gaussian counterpart. -/
theorem tendsto_studentThreshold_sq {L m : ℝ} (hm : 0 < m) (hmL : m ≤ L) :
    Tendsto (fun d : ℕ ↦ (d : ℝ) * ((L / m) ^ (2 / ((d : ℝ) - 1)) - 1))
      atTop (𝓝 (2 * Real.log (L / m))) := by
  have hden : Tendsto (fun d : ℕ ↦ (d : ℝ) - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  have hpos : 0 < L / m := div_pos (hm.trans_le hmL) hm
  have hderiv : HasDerivAt (fun x : ℝ ↦ (L / m) ^ (2 * x))
      (2 * Real.log (L / m)) 0 := by
    simpa [mul_comm] using
      (HasDerivAt.const_rpow hpos ((hasDerivAt_id (0 : ℝ)).const_mul 2))
  have hslope := hderiv.tendsto_slope_zero_right.comp (tendsto_inv_atTop_nhdsGT_zero.comp hden)
  have hfactor : Tendsto (fun d : ℕ ↦ 1 + ((d : ℝ) - 1)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.comp hden).const_add 1
  have h := hfactor.mul hslope
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with d hd
  have hd' : (d : ℝ) - 1 ≠ 0 := by exact_mod_cast (by omega : (d : ℤ) - 1 ≠ 0)
  simp only [Function.comp_apply, zero_add, inv_inv, mul_zero, Real.rpow_zero,
    smul_eq_mul, div_eq_mul_inv]
  field_simp
  ring

/-- Continuity of the square root gives convergence of the Student threshold itself. -/
theorem tendsto_studentThreshold {L m : ℝ} (hm : 0 < m) (hmL : m ≤ L) :
    Tendsto (fun d : ℕ ↦ Real.sqrt ((d : ℝ) * ((L / m) ^ (2 / ((d : ℝ) - 1)) - 1)))
      atTop (𝓝 (Real.sqrt (2 * Real.log (L / m)))) :=
  (tendsto_studentThreshold_sq hm hmL).sqrt

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ProjectionGrowth
section
/-! # Transfer of a border-size exponent through polynomial padding

These are the numerical estimates in the projection to the universal polynomial
at the end of the characteristic-wise alternative. With padding `N ≥ A * n ^ b`,
a quadratic homogeneous-specialization overhead preserves every positive
exponent below `ε / b`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter

/-- The source size chosen by inverting the real polynomial padding bound and rounding down. -/
noncomputable def paddingIndex {A b : ℝ} (N : ℕ) : ℕ := ⌊((N : ℝ) / A) ^ (1 / b)⌋₊

/-- The selected source sizes tend to infinity with the padded size. -/
theorem paddingIndex_tendsto {A b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    Tendsto (paddingIndex (A := A) (b := b)) atTop atTop := by
  unfold paddingIndex
  apply tendsto_nat_floor_atTop.comp
  exact (tendsto_rpow_atTop (one_div_pos.mpr hb)).comp
    (tendsto_natCast_atTop_atTop.atTop_div_const hA)

/-- The selected source size fits the prescribed target size, including at zero. -/
theorem paddingIndex_bound {A b : ℝ} (hA : 0 < A) (hb : 0 < b) (N : ℕ) :
    A * (paddingIndex (A := A) (b := b) N : ℝ) ^ b ≤ N := by
  unfold paddingIndex
  have hbase : 0 ≤ (N : ℝ) / A := by positivity
  have hp := Real.rpow_le_rpow (by positivity) (Nat.floor_le (Real.rpow_nonneg hbase (1 / b))) hb.le
  rw [← Real.rpow_mul hbase, one_div_mul_cancel hb.ne', Real.rpow_one] at hp
  exact (le_div_iff₀ hA).mp hp |>.trans_eq' (mul_comm _ _)

private theorem floor_scale_growth {A b ε ε' : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hε : 0 < ε) (hgap : ε' < ε / b) (c : ℝ) :
    ∀ᶠ N : ℕ in atTop, c * (N : ℝ) ^ ε' ≤ (⌊((N : ℝ) / A) ^ (1 / b)⌋₊ : ℝ) ^ ε := by
  let K := A ^ (ε / b) * (2 : ℝ) ^ ε
  have hK : 0 < K := by dsimp [K]; positivity
  have hg : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (ε / b - ε')) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hgap)).comp tendsto_natCast_atTop_atTop
  have hx : Tendsto (fun N : ℕ ↦ ((N : ℝ) / A) ^ (1 / b)) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hb)).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const hA)
  filter_upwards [hg.eventually_ge_atTop (c * K), hx.eventually_ge_atTop 2,
    eventually_ge_atTop 1] with N hlarge hxlarge hN
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hbase : 0 ≤ (N : ℝ) / A := by positivity
  change c * K ≤ (N : ℝ) ^ (ε / b - ε') at hlarge
  rw [Real.rpow_sub hpos] at hlarge
  have hmain := (le_div_iff₀ (Real.rpow_pos_of_pos hpos ε')).mp hlarge
  calc
    c * (N : ℝ) ^ ε' ≤ (N : ℝ) ^ (ε / b) / K := by
      apply (le_div_iff₀ hK).mpr
      simpa [mul_right_comm] using hmain
    _ = (((N : ℝ) / A) ^ (1 / b) / 2) ^ ε := by
      rw [Real.div_rpow (Real.rpow_nonneg hbase _) (by norm_num), ← Real.rpow_mul hbase,
        show (1 / b) * ε = ε / b by ring, Real.div_rpow hpos.le hA.le]
      exact (div_div _ _ _).symm
    _ ≤ _ := by
      apply Real.rpow_le_rpow (by positivity) _ hε.le
      have hf := Nat.sub_one_lt_floor (((N : ℝ) / A) ^ (1 / b))
      change 2 ≤ ((N : ℝ) / A) ^ (1 / b) at hxlarge
      linarith

private theorem eventually_poly_overhead_le {C r : ℝ} (hC : 0 < C) (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, C * ((N : ℝ) + 1) ^ 2 ≤ 2 ^ ((N : ℝ) ^ r) := by
  have hT := (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_rpow_exp_pos_mul_atTop (2 / r) (Real.log_pos (by norm_num : (1 : ℝ) < 2))).comp_tendsto hT
  have hbound := hsmall.bound (show 0 < (4 * C)⁻¹ by positivity)
  filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hpow : ((N : ℝ) ^ r) ^ (2 / r) = (N : ℝ) ^ 2 := by
    rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hr.ne', Real.rpow_two]
  change ‖((N : ℝ) ^ r) ^ (2 / r)‖ ≤ (4 * C)⁻¹ * ‖Real.exp (Real.log 2 * (N : ℝ) ^ r)‖ at hN
  rw [hpow, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at hN
  have hmul : 4 * C * (N : ℝ) ^ 2 ≤ 2 ^ ((N : ℝ) ^ r) := by
    calc
      _ ≤ (4 * C) * ((4 * C)⁻¹ * 2 ^ ((N : ℝ) ^ r)) :=
        mul_le_mul_of_nonneg_left hN (by positivity)
      _ = _ := by field_simp
  calc
    C * ((N : ℝ) + 1) ^ 2 ≤ C * ((N : ℝ) + N) ^ 2 := by gcongr
    _ = 4 * C * (N : ℝ) ^ 2 := by ring
    _ ≤ _ := hmul

/-- Absorb the quadratic cost of homogeneous specialization once the exponent
at the source size dominates the exponent sought at the padded size. -/
private theorem eventually_le_of_projected_bound {C r : ℝ} (hC : 0 < C) (hr : 0 < r)
    {e s : ℕ → ℝ} (hlarge : ∀ᶠ N : ℕ in atTop, 4 * (N : ℝ) ^ r ≤ e N)
    (hproj : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ (e N) ≤ C * ((N : ℝ) + 1) ^ 2 * (1 + s N)) :
    ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ ((N : ℝ) ^ r) ≤ s N := by
  filter_upwards [eventually_poly_overhead_le hC hr, hlarge, hproj, eventually_ge_atTop 1] with
    N hpoly hlarge hproj hN1
  let a : ℝ := (N : ℝ) ^ r
  have ha : 1 ≤ a := Real.one_le_rpow (by exact_mod_cast hN1) hr.le
  have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have h2a : 1 ≤ (2 : ℝ) ^ a := Real.one_le_rpow (by norm_num) ha'.le
  have hcost : 0 < C * ((N : ℝ) + 1) ^ 2 := by positivity
  by_contra! hsmall
  have hlt : (2 : ℝ) ^ (e N) < 2 ^ (3 * a) := calc
    _ ≤ _ := hproj
    _ < C * ((N : ℝ) + 1) ^ 2 * (1 + 2 ^ a) := by gcongr
    _ ≤ 2 ^ a * (1 + 2 ^ a) := mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ ≤ 2 ^ a * ((2 : ℝ) * 2 ^ a) := by gcongr; linarith
    _ = (2 : ℝ) ^ (a + 1 + a) := by rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one]; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hle : (2 : ℝ) ^ (3 * a) ≤ 2 ^ (e N) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by change 4 * a ≤ e N at hlarge; linarith)
  exact (not_lt_of_ge hle) hlt

/-- The transfer only needs a projection from the one source size selected for each
target. Projections from every smaller source size may belong to different targets. -/
theorem borderSize_lower_of_indexed_padding {source target : ℕ → ℕ} {A b C ε ε' : ℝ}
    (hA : 0 < A) (hb : 0 < b) (hC : 0 < C) (hε : 0 < ε)
    (hε' : 0 < ε') (hgap : ε' < ε / b)
    (hlower : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ source n)
    (hprojection : ∀ᶠ N : ℕ in atTop, (source (paddingIndex (A := A) (b := b) N) : ℝ) ≤
      C * ((N : ℝ) + 1) ^ 2 * (1 + (target N : ℝ))) :
    ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ ((N : ℝ) ^ ε') ≤ target N := by
  apply eventually_le_of_projected_bound hC hε' (floor_scale_growth hA hb hε hgap 4)
  filter_upwards [(paddingIndex_tendsto hA hb).eventually hlower, hprojection] with N hN hp
  exact hN.trans hp

/-- A stretched exponential lower bound for the source degree-component border
size transfers to the target as soon as padding supplies the paper's quadratic
specialization inequality. The exponent may be any `0 < ε' < ε / b`. -/
theorem borderSize_lower_of_polynomial_padding {source target : ℕ → ℕ} {A b C ε ε' : ℝ}
    (hA : 0 < A) (hb : 0 < b) (hC : 0 < C) (hε : 0 < ε)
    (hε' : 0 < ε') (hgap : ε' < ε / b)
    (hlower : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ source n)
    (hprojection : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, A * (n : ℝ) ^ b ≤ N →
      (source n : ℝ) ≤ C * ((N : ℝ) + 1) ^ 2 * (1 + (target N : ℝ))) :
    ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ ((N : ℝ) ^ ε') ≤ target N := by
  apply borderSize_lower_of_indexed_padding hA hb hC hε hε' hgap hlower
  exact hprojection.mono fun N hp ↦ hp _ (paddingIndex_bound hA hb N)

end SpectralBooks
end LinearAlgebra
end OAI
end
end

-- MODULE OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Convex.ConeSupport
section
namespace OAI

/-!
# Independent generators for a finite conical combination

Every conical combination can be expressed using a linearly independent
subfamily of its original generators.
-/

namespace MatrixMultiplication.AuxiliarySeparation

variable {I E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem exists_positive_relation (A : I → E) (s : Finset I)
    (h : ¬ LinearIndependent ℝ (fun i : s ↦ A i)) :
    ∃ g : I → ℝ, (∑ i ∈ s, g i • A i) = 0 ∧ ∃ i ∈ s, 0 < g i := by
  classical
  obtain ⟨g, hg, i, hi, hgi⟩ :=
    (not_linearIndepOn_finset_iff (R := ℝ) (v := A)).mp h
  rcases lt_or_gt_of_ne hgi with hneg | hpos
  · refine ⟨fun j ↦ -g j, ?_, i, hi, neg_pos.mpr hneg⟩
    simp_rw [neg_smul, Finset.sum_neg_distrib, hg, neg_zero]
  · exact ⟨g, hg, i, hi, hpos⟩

private theorem exists_nonneg_representation_erase [DecidableEq I] (A : I → E) (s : Finset I)
    (w : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ¬ LinearIndependent ℝ (fun i : s ↦ A i)) :
    ∃ i ∈ s, ∃ v : I → ℝ, (∀ j ∈ s.erase i, 0 ≤ v j) ∧
      (∑ j ∈ s.erase i, v j • A j) = ∑ j ∈ s, w j • A j := by
  classical
  obtain ⟨g, hg, i, hi, hgi⟩ := exists_positive_relation A s h
  let p := s.filter fun i ↦ 0 < g i
  obtain ⟨i₀, hi₀, hmin⟩ :
      ∃ i₀ ∈ p, ∀ j ∈ p, w i₀ / g i₀ ≤ w j / g j := by
    apply p.exists_min_image
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  have hi₀s : i₀ ∈ s := (Finset.mem_filter.mp hi₀).1
  have hgi₀ : 0 < g i₀ := (Finset.mem_filter.mp hi₀).2
  let v : I → ℝ := fun j ↦ w j - w i₀ / g i₀ * g j
  have hvi₀ : v i₀ = 0 := by simp [v, ne_of_gt hgi₀]
  refine ⟨i₀, hi₀s, v, ?_, ?_⟩
  · intro j hj
    have hjs : j ∈ s := Finset.mem_of_mem_erase hj
    dsimp [v]
    apply sub_nonneg.mpr
    by_cases hjp : j ∈ p
    · have hgj : 0 < g j := (Finset.mem_filter.mp hjp).2
      exact (le_div_iff₀ hgj).mp (hmin j hjp)
    · have hgj : g j ≤ 0 := by
        simpa only [p, Finset.mem_filter, hjs, true_and, not_lt] using hjp
      exact (mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (hw i₀ hi₀s) hgi₀.le) hgj).trans (hw j hjs)
  · calc
      (∑ j ∈ s.erase i₀, v j • A j) = ∑ j ∈ s, v j • A j := by
        apply Finset.sum_erase
        rw [hvi₀, zero_smul]
      _ = ∑ j ∈ s, w j • A j := by
        simp only [v, sub_smul, mul_smul, Finset.sum_sub_distrib,
          ← Finset.smul_sum, hg, smul_zero, sub_zero]

/-- A nonnegative finite combination uses a linearly independent subfamily
after possibly changing its coefficients. -/
theorem exists_nonneg_representation_linearIndependent (A : I → E) (s : Finset I)
    (w : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ t : Finset I, t ⊆ s ∧ LinearIndependent ℝ (fun i : t ↦ A i) ∧
      ∃ v : I → ℝ, (∀ i ∈ t, 0 ≤ v i) ∧
        (∑ i ∈ t, v i • A i) = ∑ i ∈ s, w i • A i := by
  classical
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    by_cases hs : LinearIndependent ℝ (fun i : s ↦ A i)
    · exact ⟨s, Finset.Subset.refl _, hs, w, hw, rfl⟩
    · obtain ⟨i, hi, v, hv, heq⟩ := exists_nonneg_representation_erase A s w hw hs
      obtain ⟨t, hts, ht, z, hz, hzeq⟩ := ih (s.erase i) (Finset.erase_ssubset hi) v hv
      exact ⟨t, hts.trans (Finset.erase_subset _ _), ht, z, hz, hzeq.trans heq⟩

/-- Every element of a finitely generated cone belongs to the cone generated
by some linearly independent subfamily of the given generators. -/
theorem exists_linearIndependent_subcone [Fintype I] (A : I → E) {x : E}
    (hx : x ∈ PointedCone.hull ℝ (Set.range A)) :
    ∃ s : Finset I, LinearIndependent ℝ (fun i : s ↦ A i) ∧
      x ∈ PointedCone.hull ℝ (Set.range (fun i : s ↦ A i)) := by
  classical
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hx
  obtain ⟨s, _, hs, v, hv, heq⟩ :=
    exists_nonneg_representation_linearIndependent A Finset.univ
      (fun i ↦ (w i : ℝ)) (fun i _ ↦ (w i).property)
  refine ⟨s, hs, ?_⟩
  have hsum : (∑ i ∈ s, v i • A i) = x := by
    exact heq.trans (by simpa only [← Nonneg.coe_smul] using hw)
  rw [← hsum]
  apply Submodule.sum_mem
  intro i hi
  exact PointedCone.smul_mem _ (hv i hi)
    (PointedCone.subset_hull ⟨⟨i, hi⟩, rfl⟩)

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

-- MODULE OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Convex.RationalDenominators
section
namespace OAI

/-!
# Clearing denominators in nonnegative rational families
-/

namespace MatrixMultiplication.AuxiliarySeparation

/-- Every natural multiple of a denominator clears its nonnegative rational. -/
theorem exists_nat_eq_mul_rat_of_den_dvd {q : ℚ} (hq : 0 ≤ q)
    {D : ℕ} (hD : q.den ∣ D) :
    ∃ c : ℕ, (D : ℚ) * q = (c : ℚ) := by
  obtain ⟨k, rfl⟩ := hD
  refine ⟨k * q.num.toNat, ?_⟩
  have hnum : (q.num.toNat : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  push_cast
  rw [hnum]
  calc
    (q.den : ℚ) * k * q = k * ((q.den : ℚ) * q) := by ring
    _ = k * (q.num : ℚ) := by rw [Rat.den_mul_eq_num]

/-- A finite nonnegative rational family has a common positive denominator
which turns every coefficient into a natural number. -/
theorem exists_nat_mul_eq_nat {I : Type*} [Fintype I]
    (q : I → ℚ) (hq : ∀ i, 0 ≤ q i) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ, ∀ i, (D : ℚ) * q i = (c i : ℚ) := by
  classical
  let D : ℕ := ∏ i, (q i).den
  have hD : 0 < D := Finset.prod_pos fun i _ ↦ (q i).den_pos
  have hc : ∀ i, ∃ c : ℕ, (D : ℚ) * q i = (c : ℚ) := by
    intro i
    exact exists_nat_eq_mul_rat_of_den_dvd (hq i)
      (Finset.dvd_prod_of_mem (fun j ↦ (q j).den) (Finset.mem_univ i))
  choose c hc using hc
  exact ⟨D, hD, c, hc⟩

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

-- MODULE OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Convex.RationalSpan
section
namespace OAI

/-!
# Descent of rational linear systems

A rational linear system which has a real solution also has a rational solution.
The proof applies a rational-linear projection from the reals onto the rationals.
-/

namespace MatrixMultiplication.AuxiliarySeparation

/-- A rational-linear functional on the reals taking `1` to `1`. -/
theorem exists_ratLinear_one :
    ∃ p : ℝ →ₗ[ℚ] ℚ, p 1 = 1 :=
  Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)

/-- A rational-linear projection from the reals to the rationals. -/
theorem exists_ratLinear_retraction :
    ∃ p : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, p (q : ℝ) = q := by
  obtain ⟨p, hp⟩ := exists_ratLinear_one
  refine ⟨p, fun q ↦ ?_⟩
  have h := p.map_smul q (1 : ℝ)
  simpa [hp] using h

/-- Solvability of a finite rational linear system descends from real to rational
coefficients. The set of equations need not be finite. -/
theorem exists_rat_solution_of_real {I : Type*} {J : Type*} [Fintype I]
    (A : I → J → ℚ) (b : J → ℚ)
    (h : ∃ x : I → ℝ, ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    ∃ q : I → ℚ, ∀ j, ∑ i, q i * A i j = b j := by
  obtain ⟨p, hp⟩ := exists_ratLinear_retraction
  obtain ⟨x, hx⟩ := h
  refine ⟨fun i ↦ p (x i), fun j ↦ ?_⟩
  have heq := congrArg p (hx j)
  simp only [map_sum, hp] at heq
  convert heq using 1
  apply Finset.sum_congr rfl
  intro i _
  have hmul := p.map_smul (A i j) (x i)
  simpa only [Rat.smul_def, smul_eq_mul, mul_comm] using hmul.symm

end MatrixMultiplication.AuxiliarySeparation

end OAI
end

-- MODULE OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Spectrum.Catalyst
section
namespace OAI

/-!
# Catalysts from additive completion certificates

Equality in the Grothendieck additive group means equality after adding a
common element of the original semiring. This gives catalytic inequalities
without assuming additive cancellation.
-/

namespace MatrixMultiplication.AuxiliarySeparation

open Algebra

variable {S : Type*} [CommSemiring S] [Preorder S]

/-- A negative-unit certificate in the additive completion gives a catalytic
inequality in the original semiring, even when its addition is not cancellative. -/
theorem exists_catalyst_of_completion_eq
    (hadd : ∀ a b c d : S, a ≤ b → c ≤ d → a + c ≤ b + d)
    (m k : ℕ) (d X Y s : S) (hXY : X ≤ Y)
    (heq : -(m : ℤ) • GrothendieckAddGroup.of (1 : S) =
      GrothendieckAddGroup.of Y - GrothendieckAddGroup.of X +
        GrothendieckAddGroup.of (d * s) - k • GrothendieckAddGroup.of s) :
    ∃ D : S, D + (m : S) + d * s ≤ D + (k : S) * s := by
  let η : S →+ GrothendieckAddGroup S := GrothendieckAddGroup.of
  have hm : η (m : S) = m • η 1 := by
    rw [← nsmul_one m, map_nsmul]
  have hk : η ((k : S) * s) = k • η s := by
    rw [← nsmul_eq_mul, map_nsmul]
  have heq' : η ((m : S) + Y + d * s) = η (X + (k : S) * s) := by
    simp only [map_add, hm, hk]
    change -(m : ℤ) • η 1 = η Y - η X + η (d * s) - k • η s at heq
    simp only [neg_zsmul, natCast_zsmul] at heq
    calc
      m • η 1 + η Y + η (d * s) =
          m • η 1 + (η Y - η X + η (d * s) - k • η s) + η X + k • η s := by abel
      _ = m • η 1 + -(m • η 1) + η X + k • η s := by rw [← heq]
      _ = η X + k • η s := by abel
  obtain ⟨C, hC⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid S)).exists_of_eq heq'
  refine ⟨(C : S) + Y, ?_⟩
  calc
    ((C : S) + Y) + (m : S) + d * s = (C : S) + ((m : S) + Y + d * s) := by ac_rfl
    _ = (C : S) + (X + (k : S) * s) := hC
    _ ≤ (C : S) + (Y + (k : S) * s) :=
      hadd _ _ _ _ le_rfl (hadd _ _ _ _ hXY le_rfl)
    _ = ((C : S) + Y) + (k : S) * s := by ac_rfl

/-- A finite nonnegative integral combination of completion relations gives
one catalytic inequality. The catalyst absorbs the aggregate of the ordered
relations, and the resulting test element is the same combination of the
original test elements. -/
theorem exists_catalyst_of_completion_sum_eq
    (hadd : ∀ a b c d : S, a ≤ b → c ≤ d → a + c ≤ b + d)
    {I : Type*} [Fintype I] (m k : ℕ) (d : S)
    (n : I → ℕ) (X Y Z : I → S) (hXY : ∀ i, X i ≤ Y i)
    (heq : -(m : ℤ) • GrothendieckAddGroup.of (1 : S) =
      ∑ i, n i • (GrothendieckAddGroup.of (Y i) - GrothendieckAddGroup.of (X i) +
        GrothendieckAddGroup.of (d * Z i) - k • GrothendieckAddGroup.of (Z i))) :
    ∃ D : S, D + (m : S) + d * (∑ i, n i • Z i) ≤
      D + (k : S) * (∑ i, n i • Z i) := by
  classical
  have hnsmul (a b : S) (hab : a ≤ b) (l : ℕ) : l • a ≤ l • b := by
    induction l with
    | zero => simp
    | succ l ih => simpa only [succ_nsmul] using hadd _ _ _ _ ih hab
  have hsum (t : Finset I) : ∑ i ∈ t, n i • X i ≤ ∑ i ∈ t, n i • Y i := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      simpa only [Finset.sum_insert hi] using
        hadd _ _ _ _ (hnsmul (X i) (Y i) (hXY i) (n i)) ih
  apply exists_catalyst_of_completion_eq hadd m k d
    (∑ i, n i • X i) (∑ i, n i • Y i) (∑ i, n i • Z i) (hsum Finset.univ)
  convert heq using 1
  simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    map_sum, map_nsmul, Finset.mul_sum, mul_smul_comm, ← smul_comm k]
  rw [Finset.smul_sum]

end MatrixMultiplication.AuxiliarySeparation

end OAI
end
end

