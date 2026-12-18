module
-- Regrouped for the proof of MO-444412. See NOTICE and audit/.
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Finset.Sort
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Data.List.Defs
public import Mathlib.Geometry.Convex.Cone.Pointed

@[expose] public section

-- ORIGINAL MODULE OAI.Fused.B0026
section


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochConcentration
section
/-!
# Concentration of independent pack motions

In §6 a single motion moves a whole pack, so bins inside a pack may be perfectly
correlated. Independence is needed only across packs. Here the distribution of
each motion is any finite distribution, including the finite frame list followed
by a uniform deck translation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open scoped BigOperators

variable {I M B : Type*} [Fintype I] [Fintype M] [Fintype B]

/-- The mean count in one bin of one pack. -/
noncomputable def motionMean (p : I → M → ℝ) (x : I → M → B → ℝ) (i : I) (b : B) : ℝ :=
  ∑ m, p i m * x i m b

/-- The squared Euclidean norm of a bin array. -/
noncomputable def binEnergy (x : B → ℝ) : ℝ := ∑ b, (x b) ^ 2

private theorem product_moment [DecidableEq I] (p f : I → M → ℝ) :
    (∑ ω : I → M, (∏ i, p i (ω i)) * ∏ i, f i (ω i)) =
      ∏ i, ∑ m, p i m * f i m := by
  simp only [← Finset.prod_mul_distrib, Fintype.prod_sum]

/-- The expectation of a function of one coordinate in the finite product law is its marginal mean. -/
theorem single_moment [DecidableEq I] (p : I → M → ℝ) (hp : ∀ i, ∑ m, p i m = 1)
    (i : I) (f : M → ℝ) :
    (∑ ω : I → M, (∏ k, p k (ω k)) * f (ω i)) = ∑ m, p i m * f m := by
  have h (j : I) : (∑ m, p j m * (if j = i then f m else 1)) =
      if j = i then ∑ m, p j m * f m else 1 := by
    by_cases he : j = i <;> simp [he, hp]
  simpa only [Fintype.prod_ite_eq', h] using
    product_moment p (fun j m => if j = i then f m else 1)

private theorem mixed_moment [DecidableEq I] (p : I → M → ℝ)
    {i j : I} (hij : i ≠ j) (f g : M → ℝ) (hf : ∑ m, p i m * f m = 0) :
    (∑ ω : I → M, (∏ k, p k (ω k)) * (f (ω i) * g (ω j))) = 0 := by
  have h := product_moment p (fun k m =>
    (if k = i then f m else 1) * (if k = j then g m else 1))
  simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq'] at h
  rw [h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [hij] using hf)

/-- Under the product distribution, the squared deviations of independent
centered pack counts add exactly, even if the bins within each pack are correlated. -/
theorem independent_bin_variance [DecidableEq I] (p : I → M → ℝ)
    (hp : ∀ i, ∑ m, p i m = 1) (z : I → M → B → ℝ)
    (hz : ∀ i b, ∑ m, p i m * z i m b = 0) :
    (∑ ω : I → M, (∏ i, p i (ω i)) * binEnergy (fun b => ∑ i, z i (ω i) b)) =
      ∑ i, ∑ m, p i m * binEnergy (z i m) := by
  have point (b : B) :
      (∑ ω : I → M, (∏ i, p i (ω i)) * (∑ i, z i (ω i) b) ^ 2) =
        ∑ i, ∑ m, p i m * (z i m b) ^ 2 := by
    simp_rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · exact single_moment p hp i (fun m => z i m b * z i m b)
    · intro j _ hji
      exact mixed_moment p (Ne.symm hji) _ (fun m => z j m b) (hz i b)
    · simp
  simp_rw [binEnergy, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [point]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem weighted_energy_center (p : M → ℝ) (hp : ∑ m, p m = 1)
    (x : M → B → ℝ) :
    (∑ m, p m * binEnergy (fun b => x m b - ∑ a, p a * x a b)) =
      (∑ m, p m * binEnergy (x m)) - binEnergy (fun b => ∑ a, p a * x a b) := by
  simp_rw [binEnergy, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun m b => p m * (x m b)^2), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  let u := ∑ a, p a * x a b
  change (∑ m, p m * (x m b - u)^2) = (∑ m, p m * (x m b)^2) - u^2
  calc
    _ = ∑ m, (p m * (x m b)^2 - (p m * x m b) * (2 * u) + p m * u^2) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
                    ← Finset.sum_mul, hp]; change _ - u * (2 * u) + 1 * u^2 = _; ring

/-- A positive-weight sample attains at most the mean of any observable on the finite law. -/
theorem exists_le_weighted (p f : M → ℝ) (hp : ∀ m, 0 ≤ p m)
    (h1 : ∑ m, p m = 1) :
    ∃ m, 0 < p m ∧ f m ≤ ∑ a, p a * f a := by
  have hpos : 0 < ∑ m, p m := by rw [h1]; norm_num
  obtain ⟨k, hk, hkpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun m _ => hp m)).mp hpos
  by_contra! hn
  let v := ∑ a, p a * f a
  have hlt : (∑ a, p a * v) < ∑ a, p a * f a :=
    Finset.sum_lt_sum (fun a _ => by
      by_cases h : p a = 0
      · simp [h]
      · exact mul_le_mul_of_nonneg_left (hn a (lt_of_le_of_ne (hp a) (Ne.symm h))).le (hp a))
      ⟨k, hk, mul_lt_mul_of_pos_left (hn k hkpos) hkpos⟩
  rw [← Finset.sum_mul, h1, one_mul] at hlt
  exact lt_irrefl v hlt

/-- Conditional-expectation step used to find the motions on p. 21. Given the
sum `prior` of previously selected centered arrays, a supported motion for the
next pack incurs at most its unconditional squared-deviation budget. -/
theorem choose_next_motion (p : M → ℝ) (hp : ∀ m, 0 ≤ p m) (hp1 : ∑ m, p m = 1)
    (prior : B → ℝ) (z : M → B → ℝ) (hz : ∀ b, ∑ m, p m * z m b = 0) :
    ∃ m, 0 < p m ∧ binEnergy (fun b => prior b + z m b) ≤
      binEnergy prior + ∑ a, p a * binEnergy (z a) := by
  have h (b : B) : (∑ m, p m * (prior b + z m b)^2) =
      (prior b)^2 + ∑ m, p m * (z m b)^2 := calc
    _ = ∑ m, (p m * (prior b)^2 + (p m * z m b) * (2 * prior b) + p m * (z m b)^2) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
                    ← Finset.sum_mul, hp1, hz]; ring
  obtain ⟨m, hm, hv⟩ := exists_le_weighted p (fun m => binEnergy (fun b => prior b + z m b)) hp hp1
  refine ⟨m, hm, hv.trans_eq ?_⟩
  simp_rw [binEnergy, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun b m => p m * (z m b)^2)]

/-- Equation (6.2). A single joint placement controls all bin errors together.
Here `tiles` is the number of output tiles and `radius` is the uniform bound
on the tile-normalized norm of one moved pack (the manuscript's `C Xmax`). -/
theorem exists_concentrated_motions [Nonempty I]
    (p : I → M → ℝ) (hp : ∀ i m, 0 ≤ p i m) (hp1 : ∀ i, ∑ m, p i m = 1)
    (x : I → M → B → ℝ) {tiles radius : ℝ} (ht : 0 ≤ tiles) (hr : 0 ≤ radius)
    (hbound : ∀ i m, tiles * binEnergy (x i m) ≤ radius ^ 2) :
    ∃ ω : I → M, Real.sqrt tiles *
        Real.sqrt (binEnergy (fun b =>
          (∑ i, x i (ω i) b) / Fintype.card I -
          (∑ i, motionMean p x i b) / Fintype.card I)) ≤ radius / Real.sqrt (Fintype.card I) := by
  classical
  let k : ℝ := Fintype.card I
  have hk : 0 < k := by
    dsimp [k]
    exact_mod_cast (Fintype.card_pos (α := I))
  let z := fun i m b => x i m b - motionMean p x i b
  have hz i b : ∑ m, p i m * z i m b = 0 := by
    simp [z, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, motionMean]
  let w := fun ω : I → M => ∏ i, p i (ω i)
  have hw : ∑ ω, w ω = 1 := by simp [w, ← Fintype.prod_sum, hp1]
  obtain ⟨ω, _, hω⟩ := exists_le_weighted w (fun ω => binEnergy (fun b => ∑ i, z i (ω i) b))
    (fun _ => Finset.prod_nonneg fun _ _ => hp _ _) hw
  change binEnergy _ ≤ ∑ ω : I → M, (∏ i, p i (ω i)) * binEnergy _ at hω
  rw [independent_bin_variance p hp1 z hz] at hω
  have hi (i : I) : tiles * (∑ m, p i m * binEnergy (z i m)) ≤ radius^2 := by
    have hc : (∑ m, p i m * binEnergy (z i m)) ≤ ∑ m, p i m * binEnergy (x i m) := by
      rw [show (∑ m, p i m * binEnergy (z i m)) = _ from
        weighted_energy_center (p i) (hp1 i) (x i)]
      exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc
      _ ≤ tiles * (∑ m, p i m * binEnergy (x i m)) := mul_le_mul_of_nonneg_left hc ht
      _ = ∑ m, p i m * (tiles * binEnergy (x i m)) := by simp only [Finset.mul_sum, mul_left_comm]
      _ ≤ ∑ m, p i m * radius ^ 2 :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hbound i m) (hp i m)
      _ = radius ^ 2 := by rw [← Finset.sum_mul, hp1, one_mul]
  let e := binEnergy (fun b => ∑ i, z i (ω i) b)
  have he : tiles * e ≤ k * radius ^ 2 := calc
    _ ≤ tiles * (∑ i, ∑ m, p i m * binEnergy (z i m)) := mul_le_mul_of_nonneg_left hω ht
    _ = _ := Finset.mul_sum ..
    _ ≤ ∑ _i : I, radius ^ 2 := Finset.sum_le_sum fun i _ => hi i
    _ = _ := by simp [k]
  refine ⟨ω, ?_⟩
  have hn : binEnergy (fun b => (∑ i, x i (ω i) b) / k - (∑ i, motionMean p x i b) / k) =
      e / k ^ 2 := by
    unfold e binEnergy
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    dsimp [z]
    rw [← sub_div, div_pow, Finset.sum_sub_distrib]
  have he0 : 0 ≤ e := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hn, Real.sqrt_div he0, Real.sqrt_sq hk.le,
    ← mul_div_assoc, ← Real.sqrt_mul ht, div_le_div_iff₀ hk (Real.sqrt_pos.2 hk)]
  have hroot := Real.sqrt_le_sqrt he
  rw [Real.sqrt_mul hk.le, Real.sqrt_sq hr] at hroot
  calc
    _ ≤ (Real.sqrt k * radius) * Real.sqrt k := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)
    _ = radius * k := by rw [mul_comm (Real.sqrt k) radius, mul_assoc, Real.mul_self_sqrt hk.le]

/-- Distributing tile counts to bins with at most `degree` predecessor tiles
in each bin increases the squared norm by at most that factor. An input tile
may distribute its bits across several output bins. -/
theorem binEnergy_of_local_placement {A : Type*} [Fintype A] (source : A → ℝ)
    (neighbors : B → Finset A) (flow : A → B → ℝ) {degree : ℝ}
    (hdeg : ∀ b, ((neighbors b).card : ℝ) ≤ degree) (hd : 0 ≤ degree)
    (hf : ∀ a b, 0 ≤ flow a b) (hm : ∀ a, ∑ b, flow a b ≤ source a) :
    binEnergy (fun b => ∑ a ∈ neighbors b, flow a b) ≤ degree * binEnergy source := by
  classical
  have hb (b : B) : (∑ a ∈ neighbors b, flow a b)^2 ≤ degree * (∑ a, (flow a b)^2) := calc
    _ ≤ ((neighbors b).card : ℝ) * (∑ a ∈ neighbors b, (flow a b)^2) :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ degree * (∑ a, (flow a b)^2) :=
      mul_le_mul (hdeg b) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _) hd
  have ha (a : A) : (∑ b, (flow a b)^2) ≤ (source a)^2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun b _ => hf a b)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun b _ => hf a b)) (hm a) 2)
  calc
    _ ≤ ∑ b, degree * (∑ a, (flow a b)^2) := Finset.sum_le_sum fun b _ => hb b
    _ = degree * (∑ a, ∑ b, (flow a b)^2) := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ha a) hd

/-- A mean count array with uniformly bounded mass per tile has normalized
Euclidean norm at most its total mass bound. -/
theorem uniform_tile_mean_norm {T : Type*} [Fintype T] [Nonempty T]
    (g : T × B → ℝ) (hg : ∀ t b, 0 ≤ g (t, b)) {mass : ℝ} (hm : 0 ≤ mass)
    (hu : ∀ t, ∑ b, g (t,b) ≤ mass / Fintype.card T) :
    Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy g) ≤ mass := by
  let k : ℝ := Fintype.card T
  have hk : 0 < k := by dsimp [k]; exact_mod_cast (Fintype.card_pos (α := T))
  have hb t : ∑ b, (g (t,b))^2 ≤ (mass / k)^2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg fun b _ => hg t b).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun b _ => hg t b) (hu t) 2)
  have he : binEnergy g ≤ k * (mass / k)^2 := calc
    _ = ∑ t, ∑ b, (g (t,b))^2 := Fintype.sum_prod_type _
    _ ≤ ∑ _ : T, (mass / k)^2 := Finset.sum_le_sum fun t _ => hb t
    _ = _ := by simp [k]
  rw [← Real.sqrt_mul hk.le, Real.sqrt_le_iff]
  refine ⟨hm, (mul_le_mul_of_nonneg_left he hk.le).trans_eq ?_⟩
  field_simp

/-- Cauchy–Schwarz turns the tile-normalized Euclidean estimate into a bound
on the total absolute error, with a constant depending only on the number of
relative addresses per tile. -/
theorem tile_l1_le {T : Type*} [Fintype T] (x : T × B → ℝ) :
    (∑ a, |x a|) ≤ Real.sqrt (Fintype.card B) *
      (Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy x)) := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => |x a|)
  rw [Finset.card_univ, Fintype.card_prod, Nat.cast_mul] at h
  simp only [sq_abs] at h
  have hs := Real.le_sqrt_of_sq_le h
  simpa only [binEnergy, Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    Real.sqrt_mul (Nat.cast_nonneg _), mul_assoc, mul_left_comm] using hs

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochLocality
section
/-!
# Locality and rounding bounds for a shortening epoch

A moved tile has only boundedly many possible destination neighbors, and each
destination has only boundedly many source neighbors. The first estimate
below bounds the change in the spatial concentration of the wire counts
under such a move. The second controls rounding back to tile sites, when a
positive-length segment crosses a tile boundary with probability at most
a fixed constant times its length. Neither estimate requires independence
between the segments of a pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Squared concentration of local counts after a move with bounded numbers
of source neighbors and destination neighbors. -/
theorem sum_sq_locality [DecidableEq α] (sources : β → Finset α) (old : α → ℝ) (new : β → ℝ)
    (fanIn fanOut : ℕ) (hnew : ∀ b, 0 ≤ new b)
    (hload : ∀ b, new b ≤ ∑ a ∈ sources b, old a)
    (hIn : ∀ b, (sources b).card ≤ fanIn)
    (hOut : ∀ a, (univ.filter fun b => a ∈ sources b).card ≤ fanOut) :
    ∑ b, new b ^ 2 ≤ (fanIn : ℝ) * fanOut * ∑ a, old a ^ 2 := by
  classical
  have hlocal (b : β) :
      new b ^ 2 ≤ (fanIn : ℝ) * ∑ a ∈ sources b, old a ^ 2 := by
    calc
      _ ≤ (∑ a ∈ sources b, old a) ^ 2 := by
        apply pow_le_pow_left₀ (hnew b) (hload b)
      _ ≤ ((sources b).card : ℝ) * ∑ a ∈ sources b, old a ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hIn b)
        (sum_nonneg fun a _ => sq_nonneg (old a))
  have hsum :
      (∑ b, ∑ a ∈ sources b, old a ^ 2) ≤ (fanOut : ℝ) * ∑ a, old a ^ 2 := by
    calc
      _ = ∑ b, ∑ a, if a ∈ sources b then old a ^ 2 else 0 := by
        simp_rw [← sum_filter]
        simp
      _ = ∑ a, ∑ b, if a ∈ sources b then old a ^ 2 else 0 := sum_comm
      _ ≤ ∑ a, (fanOut : ℝ) * old a ^ 2 := by
        apply sum_le_sum
        intro a _
        rw [← sum_filter]
        simpa using mul_le_mul_of_nonneg_right
          (show ((univ.filter fun b => a ∈ sources b).card : ℝ) ≤ fanOut
            by exact_mod_cast hOut a) (sq_nonneg (old a))
      _ = _ := (mul_sum _ _ _).symm
  calc
    _ ≤ ∑ b, (fanIn : ℝ) * ∑ a ∈ sources b, old a ^ 2 :=
      sum_le_sum fun b _ => hlocal b
    _ = (fanIn : ℝ) * ∑ b, ∑ a ∈ sources b, old a ^ 2 := (mul_sum _ _ _).symm
    _ ≤ _ := by rw [mul_assoc]; gcongr

/-- Some global motion leaves at most the expected upper bound on the total
nonlocal bits. The widths count multiplicities of the original segments. -/
theorem exists_site_rounding (prob : α → ℝ) (width length : β → ℝ)
    (separate : α → β → Bool) (C : ℝ) (hp : ∀ u, 0 ≤ prob u)
    (ht : ∑ u, prob u = 1) (hw : ∀ b, 0 ≤ width b)
    (hcross : ∀ b, (∑ u, if separate u b then prob u else 0) ≤ C * length b) :
    ∃ u, (∑ b, if separate u b then width b else 0) ≤ C * ∑ b, width b * length b := by
  classical
  let crossing (u : α) := ∑ b, if separate u b then width b else 0
  have hexp : ∑ u, prob u * crossing u ≤ C * ∑ b, width b * length b := by
    calc
      _ = ∑ b, width b * ∑ u, if separate u b then prob u else 0 := by
        unfold crossing
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro b _
        apply sum_congr rfl
        intro u _
        cases separate u b <;> simp [mul_comm]
      _ ≤ ∑ b, width b * (C * length b) := by
        exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hcross b) (hw b)
      _ = _ := by simp_rw [mul_left_comm (width _) C, mul_sum]
  by_contra! h
  obtain ⟨u, hu⟩ : ∃ u, 0 < prob u := by
    by_contra! hzero
    have : ∑ u, prob u ≤ 0 := sum_nonpos fun i _ => hzero i
    linarith
  have hstrict : ∑ u, prob u * (C * ∑ b, width b * length b) < ∑ u, prob u * crossing u :=
    sum_lt_sum (fun v _ => mul_le_mul_of_nonneg_left (h v).le (hp v))
      ⟨u, mem_univ u, mul_lt_mul_of_pos_left (h u) hu⟩
  rw [← sum_mul, ht, one_mul] at hstrict
  linarith

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochBins
section
/-!
# Finite bins for moving and matching

A compact set of positions and directions admits arbitrarily fine finite
bins with null boundaries. Taking all finite-group translates of the
membership tests makes the bins equivariant, including at boundary ties.
The expected counts for any invariant ideal law are consequently constant
along the permuted bin addresses used in Lemma 6.1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Metric MeasureTheory Set

variable {G X : Type*} [Group G] [Fintype G] [PseudoMetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- A finite bin code carrying the action on the addresses of directions. -/
structure DirectionBins (G X : Type*) [Group G] [MulAction G X] where
  /-- Type of addresses, including empty bins. -/
  Address : Type
  finiteAddress : Fintype Address
  /-- Public address of a point, with a single outcome even on seams. -/
  code : X → Address
  /-- Action of a signed factor permutation on bin addresses. -/
  perm : G → Equiv.Perm Address
  equivariant : ∀ g x, code (g • x) = perm g (code x)

attribute [instance] DirectionBins.finiteAddress

private theorem null_frontier_finInter {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (μ : Measure Y) {κ : Type*} (s : Finset κ) (A : κ → Set Y)
    (h : ∀ i ∈ s, μ (frontier (A i)) = 0) :
    μ (frontier (⋂ i ∈ s, A i)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.set_biInter_insert]
    exact null_frontier_inter (h _ (Finset.mem_insert_self _ _))
      (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

/-- Arbitrarily small measurable bins with null boundary, permuted exactly by
the finite group. Compactness is needed only on the set of configurations
that can occur, which permits using a closed lifted tile in the full host. -/
theorem exists_directionBins (μ : Measure X) [SFinite μ] [SMulInvariantMeasure G X μ]
    {S : Set X} (hS : IsCompact S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ bins : DirectionBins G X,
      (∀ a, MeasurableSet (bins.code ⁻¹' {a}) ∧ μ (frontier (bins.code ⁻¹' {a})) = 0) ∧
      ∀ x ∈ S, ∀ y, bins.code x = bins.code y → dist x y < δ := by
  classical
  have radius (x : X) : ∃ r ∈ Ioo (0 : ℝ) (δ / 2), μ (frontier (ball x r)) = 0 := by
    simpa using exists_null_frontier_thickening μ {x} (show 0 < δ/2 by positivity)
  choose r hr hnull using radius
  obtain ⟨s, hcover⟩ := hS.elim_finite_subcover (fun x => ball x (r x))
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (hr x).1⟩)
  let n := s.card
  let centers : Fin n → X := fun i => ((Fintype.equivFin s).symm (Fin.cast (by simp [n]) i)).val
  have hc (x : X) (hx : x ∈ S) : ∃ i, x ∈ ball (centers i) (r (centers i)) := by
    obtain ⟨c, hcs, hxc⟩ := mem_iUnion₂.mp (hcover hx)
    let i := (Fintype.equivFin s) ⟨c, hcs⟩
    exact ⟨Fin.cast (by simp [n]) i, by simpa [centers, i] using hxc⟩
  let code (x : X) : (Fin (Fintype.card G) × Fin n → Bool) := fun ji =>
    decide ((Fintype.equivFin G).symm ji.1 • x ∈ ball (centers ji.2) (r (centers ji.2)))
  let right (g : G) := (Fintype.equivFin G).symm.trans ((Equiv.mulRight g).trans (Fintype.equivFin G))
  let perm (g : G) : Equiv.Perm (Fin (Fintype.card G) × Fin n → Bool) :=
    ((right g).prodCongr (Equiv.refl (Fin n))).symm.arrowCongr (Equiv.refl Bool)
  let bins : DirectionBins G X := {
    Address := Fin (Fintype.card G) × Fin n → Bool
    finiteAddress := inferInstance
    code := code
    perm := perm
    equivariant := by
      intro g x
      funext ji
      simp [code, perm, right, mul_smul] }
  refine ⟨bins, ?_, ?_⟩
  · intro a
    let test (ji : Fin (Fintype.card G) × Fin n) : Set X :=
      (((Fintype.equivFin G).symm ji.1 • ·) : X → X) ⁻¹' ball (centers ji.2) (r (centers ji.2))
    let atom (ji : Fin (Fintype.card G) × Fin n) := if a ji then test ji else (test ji)ᶜ
    have hset : bins.code ⁻¹' {a} = ⋂ ji, atom ji := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iInter]
      change code x = a ↔ ∀ ji, x ∈ atom ji
      rw [funext_iff]
      apply forall_congr'
      intro ji
      cases hj : a ji <;> simp [atom, test, code, hj]
    rw [hset]
    have htest (ji : Fin (Fintype.card G) × Fin n) : MeasurableSet (test ji) :=
      measurableSet_ball.preimage (continuous_const_smul _).measurable
    have hatom (ji : Fin (Fintype.card G) × Fin n) : μ (frontier (atom ji)) = 0 := by
      have hpre : μ (frontier (test ji)) = 0 :=
        measure_mono_null ((continuous_const_smul _).frontier_preimage_subset _)
          (measure_preimage_smul_null (hnull (centers ji.2)) _)
      cases hj : a ji <;> simp [atom, hj, hpre, frontier_compl]
    constructor
    · exact MeasurableSet.iInter fun ji => by cases hj : a ji <;> simp [atom, hj, htest]
    · simpa using null_frontier_finInter μ Finset.univ atom (fun i _ => hatom i)
  · intro x hx y he
    obtain ⟨i, hi⟩ := hc x hx
    have he' := congrFun he ((Fintype.equivFin G) 1, i)
    change code x _ = code y _ at he'
    simp only [code, Equiv.symm_apply_apply, one_smul, decide_eq_decide] at he'
    have hy := he'.mp hi
    change dist x (centers i) < r (centers i) at hi
    change dist y (centers i) < r (centers i) at hy
    calc
      _ ≤ dist x (centers i) + dist (centers i) y := dist_triangle _ _ _
      _ < δ := by rw [dist_comm (centers i) y]; linarith only [hi, hy, (hr (centers i)).2]

omit [Fintype G] [PseudoMetricSpace X] [BorelSpace X] [ContinuousConstSMul G X] in
/-- Invariant ideal law gives invariant bin counts, even if different bins
have different sizes. -/
theorem DirectionBins.ideal_mass (bins : DirectionBins G X) (μ : Measure X)
    [SMulInvariantMeasure G X μ] (g : G) (b : bins.Address) :
    μ (bins.code ⁻¹' {bins.perm g b}) = μ (bins.code ⁻¹' {b}) := by
  rw [← measure_preimage_smul μ g]
  congr 1
  ext x
  change bins.code (g • x) = bins.perm g b ↔ bins.code x = b
  rw [bins.equivariant, Equiv.apply_eq_iff_eq]

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenRecurrence
section
/-!
# Iteration of the length and concentration estimates

In Lemma 6.1 every pack in round `j` represents `K^j` original packs. Equation (6.3)
averages the lengths of its children but uses the maximum of their concentrations.
The two coordinates therefore have to be bounded separately before combining them
in the final site cost.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Filter Topology
open scoped BigOperators

/-- The packs and charged quantities in a sequence of combining rounds. -/
structure Batch (K : ℕ) where
  /-- Packs in a round, including any alternative summands that occur there. -/
  Packs : ℕ → Type*
  /-- The `K` input packs combined at a node. -/
  child : ∀ {j}, Packs (j + 1) → Fin K → Packs j
  /-- Total charged length with bit multiplicity. -/
  length : ∀ {j}, Packs j → ℝ
  /-- Tile concentration of positive-length bits. -/
  concentration : ∀ {j}, Packs j → ℝ

/-- Equation (6.3) through round `b`, with `V` a common upper bound on the tile counts. -/
def Batch.Estimates {K : ℕ} (T : Batch K) (hK : 0 < K) (b : ℕ) (r C V : ℝ) : Prop :=
  ∀ j < b, ∀ p : T.Packs (j + 1),
    let average := (∑ i, T.length (T.child p i)) / K
    let maximum := Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
      (fun i => T.concentration (T.child p i))
    T.length p / K ≤ r * average + C * (Real.sqrt K)⁻¹ * maximum + C * V ∧
    T.concentration p / K ≤ C * (average + (Real.sqrt K)⁻¹ * maximum)

/-- Componentwise majorant for per-original-input length and concentration. -/
def envelope (r C t V w x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (w, x)
  | n + 1 =>
    let y := envelope r C t V w x n
    (r * y.1 + C * t * y.2 + C * V, C * (y.1 + t * y.2))

/-- Applying (6.3) to arbitrary children preserves both envelope bounds, with the
unnormalized totals at round `j` multiplied by exactly `K^j`. -/
theorem Batch.le_envelope {K b : ℕ} (T : Batch K) {hK : 0 < K} {r C V w x : ℝ}
    (hr : 0 ≤ r) (hC : 0 ≤ C) (hV : 0 ≤ V) (hstep : T.Estimates hK b r C V)
    (hinput : ∀ p : T.Packs 0, T.length p ≤ w ∧ T.concentration p ≤ x) :
    ∀ j ≤ b, ∀ p : T.Packs j,
      let y := envelope r C (Real.sqrt K)⁻¹ V w x j
      T.length p ≤ (K : ℝ)^j * y.1 ∧ T.concentration p ≤ (K : ℝ)^j * y.2 := by
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  have hk1 : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have ht : 0 ≤ (Real.sqrt K)⁻¹ := by positivity
  intro j
  induction j with
  | zero => simpa [envelope] using fun (_ : 0 ≤ b) => hinput
  | succ j ih =>
    intro hj p
    let y := envelope r C (Real.sqrt K)⁻¹ V w x j
    let S := (K : ℝ)^j
    have inputs (i : Fin K) := ih (by omega) (T.child p i)
    have havg : (∑ i, T.length (T.child p i)) / K ≤ S * y.1 := by
      apply (div_le_iff₀ hk).2
      calc
        _ ≤ ∑ _ : Fin K, S * y.1 := Finset.sum_le_sum fun i _ => (inputs i).1
        _ = _ := by simp [mul_comm]
    have hmax : Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
        (fun i => T.concentration (T.child p i)) ≤ S * y.2 :=
      Finset.sup'_le _ _ fun i _ => (inputs i).2
    have hround : C * V ≤ S * (C * V) := le_mul_of_one_le_left (mul_nonneg hC hV)
      (one_le_pow₀ hk1)
    obtain ⟨hw, hx⟩ := hstep j (by omega) p
    have hlen := hw.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left havg hr)
      (mul_le_mul_of_nonneg_left hmax (mul_nonneg hC ht))) hround)
    have hconc := hx.trans (mul_le_mul_of_nonneg_left
      (add_le_add havg (mul_le_mul_of_nonneg_left hmax ht)) hC)
    constructor
    · calc
        _ ≤ _ := (div_le_iff₀ hk).mp hlen
        _ = _ := by change _ = (K : ℝ)^(j+1) * (r * y.1 + C * (Real.sqrt K)⁻¹ * y.2 + C * V)
                    dsimp [S]; ring
    · calc
        _ ≤ _ := (div_le_iff₀ hk).mp hconc
        _ = _ := by change _ = (K : ℝ)^(j+1) * (C * (y.1 + (Real.sqrt K)⁻¹ * y.2))
                    dsimp [S]; ring

private theorem envelope_linear (r C t V M w x : ℝ) (n : ℕ) :
    envelope r C t V (M * w) (M * x) n =
      (M * (envelope r C t 0 w x n).1 + V * (envelope r C t 1 0 0 n).1,
       M * (envelope r C t 0 w x n).2 + V * (envelope r C t 1 0 0 n).2) := by
  induction n with
  | zero => simp [envelope]
  | succ n ih => simp only [envelope, ih, Prod.mk.injEq]; constructor <;> ring

private theorem continuous_envelope (r C V w x : ℝ) (n : ℕ) :
    Continuous (fun t => envelope r C t V w x n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hf := ih.fst
    have hs := ih.snd
    change Continuous (fun t => (_, _))
    exact ((continuous_const.mul hf).add ((continuous_const.mul continuous_id).mul hs)
      |>.add continuous_const).prodMk (continuous_const.mul (hf.add (continuous_id.mul hs)))

private theorem envelope_zero_fst (r C w x : ℝ) (n : ℕ) :
    (envelope r C 0 0 w x n).1 = r^n * w := by
  induction n with
  | zero => simp [envelope]
  | succ n ih => simp [envelope, ih, pow_succ', mul_assoc]

private theorem envelope_zero_snd (r C w x : ℝ) (n : ℕ) :
    (envelope r C 0 0 w x (n+1)).2 = C * (r^n * w) := by
  simp [envelope, envelope_zero_fst]

/-- The normalized output site cost has coefficient at most `1/2` on the maximum
input cost. The number of steps is chosen before the pattern constants `C`,
`Cin` and `Cout`; the site weight is chosen before the sufficiently large
integer fan-in. Here `A` bounds nonlocal rounded bits by charged length and `L`
bounds initial length by nonlocal bits. -/
theorem exists_shortening_epoch {r L A : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hL : 0 ≤ L) (hA : 0 ≤ A) :
    ∃ b : ℕ, 0 < b ∧ ∀ C Cin Cout : ℝ, 0 ≤ C → 0 ≤ Cin → 0 ≤ Cout →
      ∃ weight : ℝ, 0 < weight ∧ ∃ E : ℝ, 0 < E ∧
        ∀ᶠ K : ℕ in atTop, ∃ hK : 0 < K, ∀ (T : Batch K) (M V : ℝ), 0 ≤ M → 0 ≤ V →
          T.Estimates hK b r C V →
          (∀ p : T.Packs 0, T.length p ≤ M * L ∧ T.concentration p ≤ M * (Cin / weight)) →
          ∀ p : T.Packs b,
            (A * T.length p + weight * Cout * T.concentration p) / (K : ℝ)^b ≤
              M / 2 + E * V := by
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul (A * L)
  have hsmall : ∀ᶠ b : ℕ in atTop, A * L * r^b < 1/8 :=
    (by simpa using hlim : Tendsto (fun b : ℕ => A * L * r^b) atTop (𝓝 0)).eventually
      (gt_mem_nhds (by norm_num))
  obtain ⟨b, hb⟩ := eventually_atTop.mp hsmall
  refine ⟨b+1, by omega, ?_⟩
  intro C Cin Cout hC _ hCout
  let D := Cout * (C * (r^b * L))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let weight := 1 / (8 * (D + 1))
  have hweight : 0 < weight := by dsimp [weight]; positivity
  have hweighted : weight * D < 1/8 := by
    dsimp [weight]; rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  let cost := fun t V w x : ℝ =>
    A * (envelope r C t V w x (b+1)).1 + weight * Cout * (envelope r C t V w x (b+1)).2
  have cont (V w x : ℝ) : Continuous (fun t => cost t V w x) :=
    (continuous_const.mul (continuous_envelope _ _ _ _ _ _).fst).add
      (continuous_const.mul (continuous_envelope _ _ _ _ _ _).snd)
  have hcost : cost 0 0 L (Cin / weight) < 1/2 := by
    dsimp only [cost]
    rw [envelope_zero_fst, envelope_zero_snd]
    dsimp only [D] at hweighted
    linarith only [hb (b+1) (by omega), hweighted]
  let E := max 0 (cost 0 1 0 0) + 1
  have hE : 0 < E := by dsimp [E]; linarith [le_max_left 0 (cost 0 1 0 0)]
  have htiles : cost 0 1 0 0 < E := by dsimp [E]; linarith [le_max_right 0 (cost 0 1 0 0)]
  have ht : Tendsto (fun K : ℕ => (Real.sqrt K)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have eventual (V w x e : ℝ) (he : cost 0 V w x < e) :
      ∀ᶠ K : ℕ in atTop, cost (Real.sqrt K)⁻¹ V w x < e :=
    ((cont V w x).continuousAt.tendsto.comp ht).eventually (gt_mem_nhds he)
  refine ⟨weight, hweight, E, hE, ?_⟩
  filter_upwards [eventual 0 L (Cin / weight) _ hcost, eventual 1 0 0 E htiles,
    eventually_gt_atTop 0] with K hinputCoeff htileCoeff hK
  refine ⟨hK, ?_⟩
  intro T M V hM hV hstep hinput p
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  obtain ⟨hw, hx⟩ := T.le_envelope hr hC hV hstep hinput _ le_rfl p
  have hbound := add_le_add (mul_le_mul_of_nonneg_left hw hA)
    (mul_le_mul_of_nonneg_left hx (mul_nonneg hweight.le hCout))
  apply (div_le_iff₀ (pow_pos hk _)).mpr
  apply hbound.trans
  rw [envelope_linear]
  calc
    _ = (M * cost (Real.sqrt K)⁻¹ 0 L (Cin / weight) + V * cost (Real.sqrt K)⁻¹ 1 0 0) *
        (K : ℝ)^(b+1) := by dsimp only [cost]; ring
    _ ≤ (M * (1/2) + V * E) * (K : ℝ)^(b+1) :=
      mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hinputCoeff.le hM)
        (mul_le_mul_of_nonneg_left htileCoeff.le hV)) (pow_nonneg hk.le _)
    _ = _ := by ring

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenStageBounds
section
/-!
# Uniformizing the coefficients of the finitely many shortening stages

The contraction factor is fixed by the crossing before the number of
rounds is chosen. Each subsequent preparation may enlarge the other
coefficient in (6.3). Summing these nonnegative coefficients after the
rounds have been prepared gives a uniform constant before the fan-in
and starting cover depth are chosen.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Filter Topology Finset

/-- Equation (6.3) on each node, with a separate coefficient for each of
the finitely many prepared relative catalogs. -/
def Batch.StageBounds {k b : ℕ} (T : Batch k) (hk : 0 < k) (r V : ℝ)
    (C : Fin b → ℝ) : Prop :=
  ∀ i : Fin b, ∀ p : T.Packs (i.val + 1),
    let W := (∑ j, T.length (T.child p j)) / k
    let X := univ.sup' ⟨⟨0, hk⟩, mem_univ _⟩ fun j => T.concentration (T.child p j)
    T.length p / k ≤ r * W + C i * (Real.sqrt k)⁻¹ * X + C i * V ∧
    T.concentration p / k ≤ C i * (W + (Real.sqrt k)⁻¹ * X)

/-- Stage-by-stage estimates imply the hypothesis of the envelope iteration
uniformly over the children and all realized profile branches. -/
theorem Batch.estimates_of_stages {k b : ℕ} (T : Batch k) {hk : 0 < k} {r V : ℝ}
    (hV : 0 ≤ V) {C : Fin b → ℝ} (hC : ∀ i, 0 ≤ C i)
    (hpos : ∀ j < b, ∀ p : T.Packs j, 0 ≤ T.length p ∧ 0 ≤ T.concentration p)
    (hstep : T.StageBounds hk r V C) : T.Estimates hk b r (∑ i, C i) V := by
  intro j hj p
  let i : Fin b := ⟨j,hj⟩
  obtain ⟨hw,hx⟩ := hstep i p
  have hc : C i ≤ ∑ i, C i := single_le_sum (f := C) (fun i _ => hC i) (mem_univ _)
  have ht : 0 ≤ (Real.sqrt k)⁻¹ := by positivity
  have ha : 0 ≤ (∑ a, T.length (T.child p a)) / k :=
    div_nonneg (sum_nonneg fun a _ => (hpos _ hj _).1) (Nat.cast_nonneg _)
  let zero : Fin k := ⟨0,hk⟩
  have hm : 0 ≤ univ.sup' ⟨zero, mem_univ _⟩ fun a => T.concentration (T.child p a) :=
    ((hpos _ hj (T.child p zero)).2).trans (le_sup' (fun a => T.concentration (T.child p a)) (mem_univ zero))
  exact ⟨hw.trans (add_le_add (add_le_add_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc ht) hm) _)
    (mul_le_mul_of_nonneg_right hc hV)),
    hx.trans (mul_le_mul_of_nonneg_right hc (add_nonneg ha (mul_nonneg ht hm)))⟩

/-- Finite-stage version of Lemma 6.1's arithmetic. The radius and saving
from the fixed crossing determine a single contraction; the round count
is chosen before all coefficients from the relative catalogs and motions. -/
theorem exists_epoch_of_stage_bounds {ν L A : ℝ} (hν : 0 < ν) (hL : 0 ≤ L) (hA : 0 ≤ A) :
    let r := max 0 (1-(ν/2)/2)
    ∃ b : ℕ, 0 < b ∧ ∀ (C : Fin b → ℝ) (Cin Cout : ℝ),
      (∀ i, 0 ≤ C i) → 0 ≤ Cin → 0 ≤ Cout →
      ∃ weight : ℝ, 0 < weight ∧ ∃ E : ℝ, 0 < E ∧
        ∀ᶠ k : ℕ in atTop, ∃ hk : 0 < k, ∀ (T : Batch k) (M V : ℝ), 0 ≤ M → 0 ≤ V →
          (∀ j < b, ∀ p : T.Packs j, 0 ≤ T.length p ∧ 0 ≤ T.concentration p) →
          T.StageBounds hk r V C →
          (∀ p : T.Packs 0, T.length p ≤ M * L ∧ T.concentration p ≤ M * (Cin / weight)) →
          ∀ p : T.Packs b,
            (A * T.length p + weight * Cout * T.concentration p) / (k : ℝ)^b ≤
              M / 2 + E * V := by
  intro r
  have hr : 0 ≤ r := le_max_left ..
  have hr' : r < 1 := max_lt (by norm_num) (by linarith)
  obtain ⟨b,hb,bound⟩ := exists_shortening_epoch hr hr' hL hA
  refine ⟨b,hb,?_⟩
  intro C Cin Cout hC hin hout
  obtain ⟨weight,hw,E,hE,event⟩ := bound (∑ i, C i) Cin Cout (sum_nonneg fun i _ => hC i) hin hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [event] with k h
  obtain ⟨hk,h⟩ := h
  refine ⟨hk,?_⟩
  intro T M V hM hV hpos step input
  exact h T M V hM hV (T.estimates_of_stages hV hC hpos step) input

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCuts
section
/-! # Splitting public cable intervals into pools

At a fixed bin in Lemma 6.1, the ordered cable records cover consecutive bit intervals. Two cuts
isolate the portion belonging to the matched prefix of a direction pool. Each cut uses a constant
number of words, independently of the cable widths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

/-- Position of a bin cut within one cable's interval. -/
def cutOffset (start width cut : ℕ) : ℕ := min width (cut - start)

/-- Width selected from an interval for one matched direction pool. -/
def overlapWidth (start width lo hi : ℕ) : ℕ := cutOffset start width hi - cutOffset start width lo

/-- The old cable is the concatenation of the retained prefix, matched segment and retained suffix. -/
theorem cut_partition (start width lo hi : ℕ) (ordered : lo ≤ hi) :
    cutOffset start width lo + overlapWidth start width lo hi +
        (width - cutOffset start width hi) = width := by
  simp only [cutOffset, overlapWidth]
  omega

/-- Reindexing a bit of the selected piece gives exactly the old interval positions between the cuts. -/
theorem in_overlap_iff (start width lo hi i : ℕ) (hiw : i < width) :
    (cutOffset start width lo ≤ i ∧ i < cutOffset start width hi) ↔
      lo ≤ start + i ∧ start + i < hi := by
  unfold cutOffset
  omega

/-- The scalar scan over record widths, keeping the cumulative offset in the bin. -/
def matchedWidths (lo hi : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | start, w :: ws => overlapWidth start w lo hi :: matchedWidths lo hi (start + w) ws

/-- The scan preserves one output width per input descriptor, including zero overlaps. -/
theorem matchedWidths_length (lo hi start : ℕ) (ws : List ℕ) :
    (matchedWidths lo hi start ws).length = ws.length := by
  induction ws generalizing start with
  | nil => rfl
  | cons w ws ih => simp [matchedWidths, ih]

/-- The entire scan assigns exactly the matched width; a cut never loses a bit at a cable boundary. -/
theorem matchedWidths_sum (lo hi start : ℕ) (ws : List ℕ) (ordered : lo ≤ hi) :
    (matchedWidths lo hi start ws).sum = overlapWidth start ws.sum lo hi := by
  induction ws generalizing start with
  | nil => simp [matchedWidths, overlapWidth, cutOffset]
  | cons w ws ih =>
    simp only [matchedWidths, List.sum_cons, ih, overlapWidth, cutOffset]
    omega

/-- A matched prefix lying within the bin has exactly the selected common width in this direction. -/
theorem matchedWidths_full (ws : List ℕ) (lo width : ℕ) (fits : lo + width ≤ ws.sum) :
    (matchedWidths lo (lo + width) 0 ws).sum = width := by
  rw [matchedWidths_sum lo _ 0 ws (by omega)]
  simp only [overlapWidth, cutOffset]
  omega

end Packing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoutes
section
/-! # Mean congestion of translated routes

In Proposition 7.2 the intermediate site is uniform in the finite tile group. For each displacement,
`path` records the sites on a chosen simple path from the identity. The two legs use the same
intermediate site. Independence between the legs is unnecessary.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Finset

variable {G W : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype W]

/-- Whether the path from `source` to `middle` visits `site`, as a natural number. -/
def legVisit (path : G → Finset G) (source site middle : G) : ℕ :=
  if source⁻¹ * site ∈ path (source⁻¹ * middle) then 1 else 0

/-- The two legs of a wire contribute separately at their common intermediate vertex. -/
def routeVisit (path : G → Finset G) (left right : W → G) (w : W) (site middle : G) : ℕ :=
  legVisit path (left w) site middle + legVisit path (right w) site middle

omit [Fintype G] [Fintype W] in
/-- A wire visits a specified site at most twice. -/
theorem routeVisit_le_two (path : G → Finset G) (left right : W → G) (w : W) (site middle : G) :
    routeVisit path left right w site middle ≤ 2 := by
  unfold routeVisit legVisit
  split <;> split <;> decide

private theorem leg_sum (path : G → Finset G) (site : G) :
    ∑ x : G, ∑ m : G, legVisit path x site m = ∑ u : G, (path u).card := by
  calc
    _ = ∑ x : G, ∑ u : G, if x⁻¹ * site ∈ path u then 1 else 0 := by
      apply sum_congr rfl
      intro x _
      exact Equiv.sum_comp (Equiv.mulLeft x⁻¹) (fun u => if x⁻¹ * site ∈ path u then (1 : ℕ) else 0)
    _ = ∑ u : G, ∑ x : G, if x⁻¹ * site ∈ path u then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro u _
      apply Eq.trans (((Equiv.inv G).trans (Equiv.mulRight site)).sum_comp
        (fun y => if y ∈ path u then (1 : ℕ) else 0))
      simp

omit [Group G] in
private theorem endpoint_sum_le (endpoint : W → G) (k : ℕ)
    (h : ∀ x, (univ.filter fun w => endpoint w = x).card ≤ k) (cost : G → ℕ) :
    ∑ w, cost (endpoint w) ≤ k * ∑ x, cost x := by
  classical
  rw [← univ.sum_fiberwise endpoint (fun w => cost (endpoint w)), mul_sum]
  apply sum_le_sum
  intro x _
  calc
    _ = ∑ _w ∈ univ.filter (fun w => endpoint w = x), cost x := by
      apply sum_congr rfl
      intro w hw
      rw [(mem_filter.mp hw).2]
    _ = _ * cost x := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (h x)

/-- Averaging the two translated paths gives a per-site load at most `2*k*h`.
Here `k` bounds the multiplicity of each endpoint and `h` bounds the number of sites on a path. -/
theorem routeVisit_mean_le (path : G → Finset G) (left right : W → G) (k h : ℕ)
    (hleft : ∀ x, (univ.filter fun w => left w = x).card ≤ k)
    (hright : ∀ x, (univ.filter fun w => right w = x).card ≤ k)
    (hpath : ∀ u, (path u).card ≤ h) (site : G) :
    (∑ w : W, (∑ m : G, (routeVisit path left right w site m : ℝ)) / Fintype.card G)
      ≤ (2 * k * h : ℕ) := by
  have hp : ∑ u, (path u).card ≤ Fintype.card G * h := by
    simpa using (sum_le_sum (s := univ) (fun u _ => hpath u))
  have hs (endpt : W → G) (he : ∀ x, (univ.filter fun w => endpt w = x).card ≤ k) :
      ∑ w, ∑ m, legVisit path (endpt w) site m ≤ k * (Fintype.card G * h) := by
    exact (endpoint_sum_le endpt k he (fun x => ∑ m, legVisit path x site m)).trans
      (by rw [leg_sum path site]; exact Nat.mul_le_mul_left k hp)
  have hb : ∑ w, ∑ m, routeVisit path left right w site m ≤ 2 * k * h * Fintype.card G := by
    simp only [routeVisit, sum_add_distrib]
    have hl := hs left hleft
    have hr := hs right hright
    nlinarith
  rw [← sum_div, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact_mod_cast hb

end Packing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCongestion
section
/-!
# Simultaneous congestion in the two-leg routing of Proposition 7.2

Each wire chooses its intermediate site uniformly and independently. A wire visits a given
site at most twice. Averaging the sum of exponential loads over all choices gives a single
routing that satisfies the logarithmic bound at every site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Finset
open scoped Classical

private theorem exp_visit_le (a : ℕ) (ha : a ≤ 2) :
    Real.exp (a : ℝ) ≤ 1 + 4 * a := by
  interval_cases a
  · simp
  · norm_num
    linarith [Real.exp_one_lt_three]
  · norm_num
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1,
      mul_self_le_mul_self (Real.exp_pos 1).le Real.exp_one_lt_three.le]

private theorem site_moment_bound {W I : Type*} [Fintype W] [Fintype I] [Nonempty I]
    (a : W → I → ℕ) (ha : ∀ w i, a w i ≤ 2) (μ : ℝ)
    (hmean : (∑ w, (∑ i, (a w i : ℝ)) / Fintype.card I) ≤ μ) :
    (∑ c : W → I, Real.exp (∑ w, (a w (c w) : ℝ))) ≤
      (Fintype.card (W → I) : ℝ) * Real.exp (4 * μ) := by
  classical
  let m (w : W) := (∑ i, (a w i : ℝ)) / Fintype.card I
  have hcard : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm (w : W) : 0 ≤ m w := by dsimp [m]; positivity
  have hsum (w : W) :
      (∑ i, Real.exp (a w i : ℝ)) ≤ Fintype.card I * (1 + 4 * m w) := by
    calc
      _ ≤ ∑ i, (1 + 4 * (a w i : ℝ)) := sum_le_sum fun i _ ↦ exp_visit_le _ (ha w i)
      _ = _ := by
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
        dsimp [m]
        field_simp
  calc
    _ = ∏ w, ∑ i, Real.exp (a w i : ℝ) := by
      simp only [Real.exp_sum, Fintype.prod_sum]
    _ ≤ ∏ w, (Fintype.card I * (1 + 4 * m w)) :=
      prod_le_prod₀ (fun w _ ↦ sum_nonneg fun i _ ↦ (Real.exp_pos _).le) (fun w _ ↦ hsum w)
    _ = (Fintype.card (W → I) : ℝ) * ∏ w, (1 + 4 * m w) := by
      simp [prod_mul_distrib]
    _ ≤ (Fintype.card (W → I) : ℝ) * Real.exp (4 * μ) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply (Real.prod_one_add_le_exp_sum univ (fun w ↦ mul_nonneg (by norm_num) (hm w))).trans
      rw [← mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmean (by norm_num))

/-- Independent intermediate choices can be fixed so all sites simultaneously have load
at most four times the largest expected load plus the natural logarithm of the site count. -/
theorem exists_low_congestion {W S I : Type*} [Fintype W] [Fintype S] [Fintype I]
    [Nonempty S] [Nonempty I] (load : W → S → I → ℕ) (μ : ℝ)
    (htwo : ∀ w s i, load w s i ≤ 2)
    (hmean : ∀ s, (∑ w, (∑ i, (load w s i : ℝ)) / Fintype.card I) ≤ μ) :
    ∃ choice : W → I, ∀ s, (∑ w, (load w s (choice w) : ℝ)) ≤
      4 * μ + Real.log (Fintype.card S) := by
  classical
  let moment (c : W → I) (s : S) := Real.exp (∑ w, (load w s (c w) : ℝ))
  let bound := (Fintype.card S : ℝ) * Real.exp (4 * μ)
  have htot : (∑ c, ∑ s, moment c s) ≤ ∑ _c : W → I, bound := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _s : S, (Fintype.card (W → I) : ℝ) * Real.exp (4 * μ) :=
        sum_le_sum fun s _ ↦ site_moment_bound (fun w i ↦ load w s i)
          (fun w i ↦ htwo w s i) μ (hmean s)
      _ = _ := by simp [bound, mul_left_comm]
  obtain ⟨choice, _, hchoice⟩ := exists_le_of_sum_le univ_nonempty htot
  refine ⟨choice, fun s ↦ Real.exp_le_exp.mp ?_⟩
  calc
    _ = moment choice s := rfl
    _ ≤ ∑ j, moment choice j := single_le_sum (f := moment choice) (fun j _ ↦ (Real.exp_pos _).le) (mem_univ s)
    _ ≤ bound := hchoice
    _ = _ := by rw [Real.exp_add, Real.exp_log (Nat.cast_pos.mpr Fintype.card_pos), mul_comm]

/-- The two translated simple paths of every wire admit a simultaneous choice of intermediate
sites. The bound uses the per-endpoint multiplicity and the maximum number of sites per leg. -/
theorem exists_low_congestion_routes {G W : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype W] (path : G → Finset G) (left right : W → G) (k h : ℕ)
    (hleft : ∀ x, (univ.filter fun w ↦ left w = x).card ≤ k)
    (hright : ∀ x, (univ.filter fun w ↦ right w = x).card ≤ k)
    (hpath : ∀ u, (path u).card ≤ h) :
    ∃ middle : W → G, ∀ site : G, (∑ w, (routeVisit path left right w site (middle w) : ℝ))
      ≤ 8 * k * h + Real.log (Fintype.card G) := by
  obtain ⟨middle, hm⟩ := exists_low_congestion (routeVisit path left right) (2 * k * h : ℕ)
    (routeVisit_le_two path left right) (routeVisit_mean_le path left right k h hleft hright hpath)
  refine ⟨middle, fun site ↦ (hm site).trans_eq ?_⟩
  push_cast
  ring

end Packing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridPaths
section
/-! # Actual simple routes on the directed generator grid

Starting with a diameter bound in a symmetric generator alphabet, delete loops from the
chosen walks. Each endpoint translates the resulting simple path for its displacement to
the common intermediate tile. The ordered two-leg walk has precisely the visit bound used
in the probabilistic congestion argument.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CayleyPaths

open SimpleGraph
open scoped Classical
variable {G J : Type} [Group G] (step : J → G)
variable (invStep : ∀ j, ∃ k, step k = (step j)⁻¹)

/-- Cayley adjacency, dropping loops while keeping all nontrivial directed neighbor steps. -/
def graph : SimpleGraph G where
  Adj x y := x ≠ y ∧ ∃ j, x * step j = y
  symm := by
    constructor
    rintro x y ⟨hne,j,rfl⟩
    obtain ⟨k,hk⟩ := invStep j
    exact ⟨hne.symm,k,by simp [hk]⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A generator word determines an actual walk no longer than the word, even when a
generator acts trivially at this quotient level. -/
theorem word_walk (w : List J) (s : G) :
    ∃ p : (graph step invStep).Walk s (s * (w.map step).prod), p.length ≤ w.length := by
  induction w generalizing s with
  | nil => exact ⟨Walk.nil.copy rfl (by simp), by simp⟩
  | cons j w ih =>
    obtain ⟨p,hp⟩ := ih (s * step j)
    have last : s * step j * (w.map step).prod = s * ((j::w).map step).prod := by simp [mul_assoc]
    by_cases he : s = s * step j
    · exact ⟨p.copy he.symm last, by simpa using hp.trans (Nat.le_succ _)⟩
    · have ha : (graph step invStep).Adj s (s * step j) := ⟨he,j,rfl⟩
      exact ⟨(Walk.cons ha p).copy rfl last, by simpa using Nat.succ_le_succ hp⟩

/-- Choose simple paths from the identity for all displacements under a word-diameter bound. -/
theorem simple_paths (h : ℕ) (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    ∃ path : ∀ u : G, (graph step invStep).Path 1 u,
      ∀ u, ((path u).val).length ≤ h := by
  choose w hw hp using short
  choose p hl using fun u => word_walk step invStep (w u) 1
  let target (u : G) : 1 * ((w u).map step).prod = u := by simp [hp]
  refine ⟨fun u => ((p u).copy rfl (target u)).toPath, fun u => ?_⟩
  exact ((p u).copy rfl (target u)).length_bypass_le_length.trans
    ((Walk.length_copy ..).le.trans ((hl u).trans (hw u)))

/-- Left translation carries Cayley adjacency to adjacency with the same generator. -/
def translate (x : G) : graph step invStep →g graph step invStep where
  toFun y := x * y
  map_rel' := by
    rintro y z ⟨hne,j,he⟩
    exact ⟨fun hz => hne (mul_left_cancel hz),j,by simp [mul_assoc,he]⟩

variable (path : ∀ u : G, (graph step invStep).Path 1 u)

/-- Ordered left translate of the chosen simple displacement path. -/
def leg (x m : G) : (graph step invStep).Walk x m :=
  ((path (x⁻¹*m)).val.map (translate step invStep x)).copy (mul_one x) (mul_inv_cancel_left ..)

/-- The support of the chosen displacement path, as used by the mean congestion calculation. -/
noncomputable def sites (u : G) : Finset G := (path u).val.support.toFinset

/-- Simplicity of the translated leg identifies its ordered visit multiplicity with the
Boolean visit in the congestion bound. -/
theorem count_leg (x m g : G) :
    (leg step invStep path x m).support.count g = legVisit (sites step invStep path) x g m := by
  let p := path (x⁻¹*m)
  have hs : (leg step invStep path x m).support = p.val.support.map (fun s => x*s) := by
    simp [leg,p,translate]
  have hd := p.nodup_support.map (Equiv.mulLeft x).injective
  have hm : g ∈ p.val.support.map (fun s => x*s) ↔ x⁻¹*g ∈ p.val.support := by
    rw [List.mem_map]
    constructor
    · rintro ⟨s,hs,hg⟩
      simpa [← hg] using hs
    · exact fun h => ⟨_,h,mul_inv_cancel_left ..⟩
  rw [hs]
  unfold legVisit sites
  by_cases h : x⁻¹*g ∈ p.val.support
  · rw [ite_eq_left (List.mem_toFinset.mpr h)]
    exact List.count_eq_one_of_mem hd (hm.mpr h)
  · rw [ite_eq_right (fun hf => h (List.mem_toFinset.mp hf))]
    exact List.count_eq_zero.mpr (fun hh => h (hm.mp hh))

/-- Concatenate the first translated leg with the reverse of the second one. -/
def route (x y m : G) : (graph step invStep).Walk x y :=
  (leg step invStep path x m).append (leg step invStep path y m).reverse

/-- Counting the middle tile on both legs only enlarges the actual ordered visit count. -/
theorem count_route {W : Type*} (left right : W → G) (w : W) (m g : G) :
    (route step invStep path (left w) (right w) m).support.count g ≤
      routeVisit (sites step invStep path) left right w g m := by
  unfold route routeVisit
  rw [Walk.support_append, List.count_append, ← count_leg, ← count_leg]
  apply Nat.add_le_add_left
  rw [Walk.support_reverse, ← List.count_reverse (l := (leg step invStep path (right w) m).support)]
  exact List.Sublist.count_le g (List.tail_sublist _)

/-- The uniform translated routes with the specified endpoints can be fixed so their
actual ordered visits satisfy the simultaneous bound of Proposition 7.2. -/
theorem exists_walks [Fintype G] {W : Type*} [Fintype W] (left right : W → G) (k h : ℕ)
    (hleft : ∀ g, (Finset.univ.filter fun w => left w = g).card ≤ k)
    (hright : ∀ g, (Finset.univ.filter fun w => right w = g).card ≤ k)
    (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    ∃ walk : ∀ w, (graph step invStep).Walk (left w) (right w),
      ∀ g : G, (∑ w, ((walk w).support.count g : ℝ)) ≤
        8*k*(h+1) + Real.log (Fintype.card G) := by
  obtain ⟨p,hp⟩ := simple_paths step invStep h short
  have hs (u : G) : (sites step invStep p u).card ≤ h+1 := by
    rw [sites,List.toFinset_card_of_nodup (p u).nodup_support,(p u).val.length_support]
    exact Nat.succ_le_succ (hp u)
  obtain ⟨mid,hm⟩ := exists_low_congestion_routes (sites step invStep p) left right k (h+1) hleft hright hs
  refine ⟨fun e => route step invStep p (left e) (right e) (mid e), fun g => ?_⟩
  exact (Finset.sum_le_sum fun e _ => Nat.cast_le.mpr (count_route step invStep p left right e (mid e) g)).trans
    (by simpa using hm g)

end Packing.CayleyPaths

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInitialLayout
section
/-! # Public grid of initial boxes in Proposition 7.2

Leaves occupy successive blocks in processor/field/position order. Internal vertices cycle
through the sites. This placement bounds the number of port incidences before a private
intermediate site is chosen for each wire.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Finset
open scoped Classical

/-- The integral public block length for storing `count` items over `sites` cells. -/
def blockWidth (count sites : ℕ) : ℕ := count ⌈/⌉ sites

theorem le_total_width {sites : ℕ} (hs : 0 < sites) (count : ℕ) :
    count ≤ sites * blockWidth count sites := (ceilDiv_le_iff_le_mul hs).mp le_rfl

/-- The row-major address of a leaf. In the linear input order, the site changes only after a
whole block of width `⌈leaves / sites⌉` has been consumed. -/
def leafSlot {sites : ℕ} (hs : 0 < sites) (leaves : ℕ) :
    Fin leaves ↪ Fin sites × Fin (blockWidth leaves sites) :=
  (Fin.castLEEmb (le_total_width hs leaves)).trans finProdFinEquiv.symm.toEmbedding

/-- Internal vertices cycle through the sites before taking a second slot in any site. -/
def internalSlot {sites : ℕ} (hs : 0 < sites) (other : ℕ) :
    Fin other ↪ Fin sites × Fin (blockWidth other sites) :=
  ((Fin.castLEEmb ((le_total_width hs other).trans_eq (Nat.mul_comm ..))).trans
    finProdFinEquiv.symm.toEmbedding).trans (Equiv.prodComm _ _).toEmbedding

/-- The full address distinguishes a leaf from an internal vertex even if their local slot
numbers coincide. -/
def initialAddress {sites : ℕ} (hs : 0 < sites) (leaves other : ℕ) :
    (Fin leaves ⊕ Fin other) ↪ Fin sites × (Fin (blockWidth leaves sites) ⊕ Fin (blockWidth other sites)) where
  toFun
    | .inl i => ((leafSlot hs leaves i).1, .inl (leafSlot hs leaves i).2)
    | .inr j => ((internalSlot hs other j).1, .inr (internalSlot hs other j).2)
  inj' := by
    rintro (i | i) (j | j) h <;> simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, and_false] at h
    · exact congrArg Sum.inl ((leafSlot hs leaves).injective (Prod.ext h.1 h.2))
    · exact congrArg Sum.inr ((internalSlot hs other).injective (Prod.ext h.1 h.2))

/-- The number of vertices at any initial site, with both public block widths rounded up. -/
theorem initial_occupancy {sites : ℕ} (hs : 0 < sites) (leaves other : ℕ) (s : Fin sites) :
    (univ.filter fun v => (initialAddress hs leaves other v).1 = s).card ≤
      blockWidth leaves sites + blockWidth other sites := by
  let e := initialAddress hs leaves other
  let slot (v : {v // (e v).1 = s}) := (e v.val).2
  have hinj : Function.Injective slot := by
    intro i j h
    exact Subtype.ext (e.injective (Prod.ext (i.property.trans j.property.symm) h))
  simpa [Fintype.card_subtype] using Fintype.card_le_of_injective slot hinj

private theorem placed_endpoints_le {G V W : Type*} [DecidableEq G] [DecidableEq V] [Fintype V] [Fintype W]
    (place : V → G) (endpt : W → V) {occupancy degree : ℕ} (g : G)
    (ho : (univ.filter fun v => place v = g).card ≤ occupancy)
    (hd : ∀ v, (univ.filter fun e => endpt e = v).card ≤ degree) :
    (univ.filter fun e => place (endpt e) = g).card ≤ degree * occupancy := by
  classical
  let atSite := univ.filter fun v => place v = g
  calc
    _ = ∑ v ∈ atSite, (univ.filter fun e => endpt e = v).card := by
      simpa [atSite] using (sum_card_fiberwise_eq_card_filter univ atSite endpt).symm
    _ ≤ ∑ _ ∈ atSite, degree := sum_le_sum (fun v _ => hd v)
    _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_left degree ho

/-- The private routes for a degree-three bit network can all be chosen after the public leaf
and internal-vertex layout has been fixed. The bound depends only on the numbers of vertices,
sites and path length, independently of the contents of the local tables. -/
theorem exists_initial_routing {G W : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype W]
    (order : Fin (Fintype.card G) ≃ G) {leaves other h : ℕ} (path : G → Finset G)
    (left right : W → Fin leaves ⊕ Fin other)
    (degree : ∀ v, (univ.filter fun w => left w = v).card +
      (univ.filter fun w => right w = v).card ≤ 3)
    (hpath : ∀ g, (path g).card ≤ h) :
    let place := fun v => order ((initialAddress (Fintype.card_pos (α := G)) leaves other v).1)
    let m := blockWidth leaves (Fintype.card G) + blockWidth other (Fintype.card G)
    ∃ middle : W → G, ∀ s : G,
      (∑ w : W, (routeVisit path (place ∘ left) (place ∘ right) w s (middle w) : ℝ)) ≤
        8 * (3 * m : ℕ) * h + Real.log (Fintype.card G) := by
  classical
  let a := initialAddress (Fintype.card_pos (α := G)) leaves other
  let place := fun v => order (a v).1
  let m := blockWidth leaves (Fintype.card G) + blockWidth other (Fintype.card G)
  have ho (g : G) : (univ.filter fun v => place v = g).card ≤ m := by
    simp only [place, ← Equiv.eq_symm_apply]
    exact initial_occupancy (Fintype.card_pos (α := G)) leaves other _
  have hl (g : G) := placed_endpoints_le (degree := 3) place left g (ho g)
    (fun v => by have := degree v; omega)
  have hr (g : G) := placed_endpoints_le (degree := 3) place right g (ho g)
    (fun v => by have := degree v; omega)
  exact exists_low_congestion_routes path (place ∘ left) (place ∘ right) (3 * m) h hl hr hpath

end Packing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeliveries
section
/-!
# Consecutive private strings and public deliveries in Proposition 7.2

The public directory lists the initial sites of each bottom bundle in row-major order.
A string's offset is the sum of preceding string lengths. The consecutive processor tails
supply the storage, and the directory addresses every destination once, independently of the
strings' contents.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

/-- Every index in an interval of length at most one block lies in its first or second block. -/
theorem interval_two_blocks (start len block : ℕ) (hlen : len ≤ block) (i : Fin len) :
    (start + i) / block = start / block ∨ (start + i) / block = start / block + 1 := by
  have hlo := Nat.div_le_div_right (c := block) (Nat.le_add_right start i)
  have hhi : (start + i) / block ≤ start / block + 1 := by
    rw [← Nat.add_div_right start (Nat.zero_lt_of_lt (i.isLt.trans_le hlen))]
    exact Nat.div_le_div_right (Nat.add_le_add_left (i.isLt.le.trans hlen) start)
  omega

/-- If two variable-width fields meet a half-open site block, at most one boundary separates
them when each field is at least the width of that site block. -/
theorem intersected_fields_adjacent (boundary : ℕ → ℕ) (ordered : Monotone boundary)
    (start width i j : ℕ) (wide : ∀ k, boundary k + width ≤ boundary (k + 1))
    (leftHit : start < boundary (i + 1)) (rightHit : boundary j < start + width) :
    j ≤ i + 1 := by
  by_contra! h
  have := (wide (i + 1)).trans (ordered (show i + 1 + 1 ≤ j by omega))
  omega

/-- The processor and position within its reserved tail for every bit in the public directory.
The capacity inequality is exactly the one for concatenating all the site strings. -/
def tailAddress {entries processors tail : ℕ} (width : Fin entries → ℕ)
    (fits : ∑ j, width j ≤ processors * tail) :
    ((j : Fin entries) × Fin (width j)) ↪ Fin processors × Fin tail :=
  (finSigmaFinEquiv.toEmbedding.trans (Fin.castLEEmb fits)).trans finProdFinEquiv.symm.toEmbedding

/-- Concatenation places a bit at its string's prefix offset plus its local position. -/
theorem tailAddress_linear {entries processors tail : ℕ} (width : Fin entries → ℕ)
    (fits : ∑ j, width j ≤ processors * tail) (j : Fin entries) (bit : Fin (width j)) :
    (finProdFinEquiv (tailAddress width fits ⟨j, bit⟩) : ℕ) =
      (∑ i : Fin j, width (Fin.castLE j.isLt.le i)) + bit := by
  change (finProdFinEquiv (finProdFinEquiv.symm _) : ℕ) = _
  rw [Equiv.apply_symm_apply]
  exact finSigmaFinEquiv_apply _

/-- The nonempty pieces of each short string come from at most two adjacent processor tails. -/
theorem private_string_two_tails {entries processors tail : ℕ} (width : Fin entries → ℕ)
    (fits : ∑ j, width j ≤ processors * tail) (j : Fin entries) (short : width j ≤ tail) :
    ∃ first : ℕ, ∀ bit : Fin (width j), ((tailAddress width fits ⟨j, bit⟩).1 : ℕ) = first ∨
      ((tailAddress width fits ⟨j, bit⟩).1 : ℕ) = first + 1 := by
  let start := ∑ i : Fin j, width (Fin.castLE j.isLt.le i)
  refine ⟨start / tail, fun bit ↦ ?_⟩
  change (finSigmaFinEquiv ⟨j, bit⟩ : ℕ) / tail = _ ∨ (finSigmaFinEquiv ⟨j, bit⟩ : ℕ) / tail = _
  simp only [finSigmaFinEquiv_apply]
  exact interval_two_blocks start _ tail short bit

/-- Fill occupied positions from the public directory and unused positions with zero. -/
def storeTails {entries processors tail : ℕ} (width : Fin entries → ℕ)
    (strings : (j : Fin entries) → Fin (width j) → Bool)
    (address : Fin processors × Fin tail) : Bool :=
  let flat := finProdFinEquiv address
  if h : flat.val < ∑ j, width j then
    let bit := finSigmaFinEquiv.symm ⟨flat.val, h⟩
    strings bit.1 bit.2
  else false

/-- Reading the assigned tail position recovers the original private bit. -/
theorem read_stored_bit {entries processors tail : ℕ} (width : Fin entries → ℕ)
    (fits : ∑ j, width j ≤ processors * tail)
    (strings : (j : Fin entries) → Fin (width j) → Bool) (bit : (j : Fin entries) × Fin (width j)) :
    storeTails width strings (tailAddress width fits bit) = strings bit.1 bit.2 := by
  have hflat : finProdFinEquiv (tailAddress width fits bit) = Fin.castLE fits (finSigmaFinEquiv bit) :=
    Equiv.apply_symm_apply finProdFinEquiv _
  unfold storeTails
  rw [hflat]
  simp only [Fin.val_castLE, Fin.is_lt, dite_true]
  exact congrArg (fun b : (j : Fin entries) × Fin (width j) ↦ strings b.1 b.2)
    (finSigmaFinEquiv.symm_apply_apply bit)

/-- Record of one public demand. Each bundle/site pair is numbered once regardless of how many
copies share its private string at the destination cell. -/
def privateDemand {bundles sites : ℕ} {Cell : Type*}
    (cell : Fin bundles × Fin sites → Cell) (j : Fin (bundles * sites)) :
    (Fin bundles × Fin sites) × Cell :=
  let key := finProdFinEquiv.symm j
  (key, cell key)

/-- The public order has exactly one record delivering the full private string of each bundle
and site to its assigned cell. All reads in that record return the intended bits. -/
theorem private_delivery_once {bundles sites processors tail : ℕ} {Cell : Type*}
    (cell : Fin bundles × Fin sites → Cell) (width : Fin (bundles * sites) → ℕ)
    (fits : ∑ j, width j ≤ processors * tail) (strings : ∀ j, Fin (width j) → Bool)
    (key : Fin bundles × Fin sites) :
    ∃! j : Fin (bundles * sites), privateDemand cell j = (key, cell key) ∧
      ∀ bit : Fin (width j), storeTails width strings (tailAddress width fits ⟨j, bit⟩) = strings j bit := by
  refine ⟨finProdFinEquiv key, ⟨by simp [privateDemand], fun bit ↦ read_stored_bit ..⟩, ?_⟩
  intro j hj
  exact finProdFinEquiv.symm.injective ((congrArg Prod.fst hj.1).trans
    (finProdFinEquiv.symm_apply_apply key).symm)

/-- A team's private deliveries originate at distinct processor/bit addresses in its reserved
tails. This gives the required per-team bound even for uneven string lengths. -/
theorem private_origins_per_team {entries teams processors tail : ℕ} (width : Fin entries → ℕ)
    (fits : ∑ j, width j ≤ teams * processors * tail) (team : Fin teams) :
    Fintype.card {bit : (j : Fin entries) × Fin (width j) //
      (finProdFinEquiv.symm ((tailAddress width fits bit).1)).1 = team} ≤ processors * tail := by
  let addr := tailAddress width fits
  let decode : Fin (teams * processors) × Fin tail ≃ (Fin teams × Fin processors) × Fin tail :=
    finProdFinEquiv.symm.prodCongr (Equiv.refl _)
  let e := addr.trans decode.toEmbedding
  let localAddr (bit : {bit : (j : Fin entries) × Fin (width j) //
      (finProdFinEquiv.symm ((tailAddress width fits bit).1)).1 = team}) : Fin processors × Fin tail :=
    ((e bit.val).1.2, (e bit.val).2)
  have inj : Function.Injective localAddr := by
    intro x y heq
    apply Subtype.ext
    apply e.injective
    have hl := congrArg (fun p : Fin processors × Fin tail ↦ p.1) heq
    have hr := congrArg (fun p : Fin processors × Fin tail ↦ p.2) heq
    exact Prod.ext (Prod.ext (x.property.trans y.property.symm) hl) hr
  simpa using Fintype.card_le_of_injective localAddr inj

/-- Adding the actual literal of every processor to the private requests costs at most twice
the total literal width of a team, as in Proposition 7.2(iii). -/
theorem private_and_literal_source_bound {entries teams processors tail literal : ℕ}
    (width : Fin entries → ℕ) (fits : ∑ j, width j ≤ teams * processors * tail)
    (tail_le : tail ≤ literal) (team : Fin teams) :
    Fintype.card {bit : (j : Fin entries) × Fin (width j) //
      (finProdFinEquiv.symm ((tailAddress width fits bit).1)).1 = team} +
        processors * literal ≤ 2 * (processors * literal) := by
  have h := (private_origins_per_team width fits team).trans (Nat.mul_le_mul_left processors tail_le)
  omega

end Packing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectory
section
/-! # Public interval directory for the deliveries in Proposition 7.2

One row describes a positive-width intersection of a public field with a block. The private
directory crosses blocks of reserved processor-tail bits. The literal and additional-pin
directories cross blocks of consecutive slots at the initial sites.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- Half-open intersection of the field starting at `start` with one block. The first
coordinate is the absolute start, and the second is the number of occupied bits. -/
def slice (start len block step : ℕ) : ℕ × ℕ :=
  let left := (start / block + step) * block
  let beginAt := max start left
  (beginAt, min (start + len) (left + block) - beginAt)

/-- The actual occupied positions are exactly the positions common to field and block. -/
theorem mem_slice_iff (start len block step i : ℕ) :
    let p := slice start len block step
    (p.1 ≤ i ∧ i < p.1 + p.2) ↔
      (start ≤ i ∧ i < start + len ∧
        (start / block + step)*block ≤ i ∧ i < (start / block + step)*block + block) := by
  dsimp [slice]
  omega

/-- Each field bit belongs to a unique intersecting block. At most `len / block + 2`
candidate intervals must be examined. -/
theorem slice_cover {start len block : ℕ} (hb : 0 < block) (i : Fin len) :
    ∃! k : Fin (len / block + 2), let p := slice start len block k
      p.1 ≤ start + i ∧ start + i < p.1 + p.2 := by
  have hstart := Nat.div_le_div_right (c := block) (Nat.le_add_right start i)
  have ha := Nat.mod_add_div start block
  have hx := Nat.mod_add_div (start+i) block
  have hl := Nat.mod_add_div len block
  have h1 := Nat.mod_lt start hb
  have h2 := Nat.mod_lt (start+i) hb
  have h3 := Nat.mod_lt len hb
  have h4 : (start+i)/block < start/block + len/block + 2 := by
    apply (Nat.div_lt_iff_lt_mul hb).mpr
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm (start/block), Nat.mul_comm (len/block)]
    omega
  let k : Fin (len / block + 2) := ⟨(start+i)/block - start/block, by omega⟩
  have hk : start/block + k.val = (start+i)/block := Nat.add_sub_of_le hstart
  refine ⟨k, (mem_slice_iff ..).mpr ?_, fun j hj ↦ ?_⟩
  · rw [hk, Nat.mul_comm]
    have := i.isLt
    omega
  · have h := (mem_slice_iff ..).mp hj
    have hi : (start+i)/block = start/block + j.val := by
      apply Nat.le_antisymm
      · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr (by simpa [Nat.succ_mul] using h.2.2.2))
      · exact (Nat.le_div_iff_mul_le hb).mpr h.2.2.1
    exact Fin.ext (by omega)

/-- With one padded string at most as long as a processor tail, the third candidate is
unnecessary, even for a string beginning at the last bit of its tail. -/
theorem short_slice_cover {start len block : ℕ} (hb : 0 < block) (hs : len ≤ block) (i : Fin len) :
    ∃! k : Fin 2, let p := slice start len block k
      p.1 ≤ start + i ∧ start + i < p.1 + p.2 := by
  obtain ⟨k,hk,hu⟩ := slice_cover (start := start) hb i
  have hin := (mem_slice_iff ..).mp hk
  have lo := (Nat.le_div_iff_mul_le hb).mpr hin.2.2.1
  have hi := interval_two_blocks start len block hs i
  have small : k.val < 2 := by omega
  refine ⟨⟨k.val,small⟩,hk,fun j hj => ?_⟩
  have hj2 : j.val < len / block + 2 := lt_of_lt_of_le j.isLt (Nat.le_add_left 2 _)
  have h := hu ⟨j.val,hj2⟩ hj
  exact Fin.ext (congrArg (fun a : Fin (len / block + 2) => a.val) h)

/-- The fields fixed in the public placement frame. `fields` is one for ordinary literal
pins and two when the additional pinned field is also present. -/
structure Layout where
  /-- Number of teams. -/
  teams : ℕ
  /-- Number of processors per team. -/
  processors : ℕ
  /-- Width of a processor's literal field. -/
  literal : ℕ
  /-- Width of one exterior field in a processor's slots. -/
  link : ℕ
  /-- Number of initial sites per copy of the batch network. -/
  sites : ℕ
  /-- Number of raw slots in a site block. -/
  block : ℕ
  /-- Padded length of one private site description. -/
  description : ℕ
  /-- Number of bottom bundle/site pairs. -/
  entries : ℕ
  /-- Literal and optional extra pin fields per processor. -/
  fields : ℕ

/-- Seven public words consumed by the routing table builder. -/
structure Row where
  /-- Team supplying the live value. -/
  team : ℕ
  /-- Processor within that team. -/
  processor : ℕ
  /-- Zero for a literal, one for an additional pinned field. -/
  field : ℕ
  /-- First bit within the source field. -/
  offset : ℕ
  /-- Final cell receiving the data. -/
  cell : ℕ
  /-- First receiving slot within the chosen cell's bank. -/
  slot : ℕ
  /-- Number of consecutive bits copied. -/
  width : ℕ
  deriving DecidableEq

/-- Order used by the wire router's seven-word ABI. -/
def Row.words (row : Row) : List ℕ :=
  [row.team, row.processor, row.field, row.offset, row.cell, row.slot, row.width]

/-- Consecutive initial slots between the starts of successive processors' literal fields. -/
def Layout.stride (d : Layout) : ℕ := d.fields*d.literal + (d.teams-1)*d.link

/-- Padded descriptions are enumerated by bundle, site, and then tail piece. -/
def Layout.privateRow (d : Layout) (placed : ℕ → ℕ × ℕ) (j step : ℕ) : Row :=
  let tail := d.literal/2
  let start := j*d.description
  let p := slice start d.description tail step
  let processor := start/tail + step
  ⟨processor/d.processors, processor%d.processors, 0,
    d.literal-tail + (p.1-processor*tail), (placed j).1, (placed j).2+(p.1-start), p.2⟩

/-- Live deliveries are enumerated by team, processor, field and intersected site block.
The slot within the cell's bank advances by the bit's offset inside that site block. -/
def Layout.liveRow (d : Layout) (placed : ℕ → ℕ × ℕ) (team proc field step : ℕ) : Row :=
  let start := proc*d.stride + field*(d.literal+(d.teams-1)*d.link)
  let p := slice start d.literal d.block step
  let site := start/d.block + step
  let dest := placed (team*d.sites + site)
  ⟨team, proc, field, p.1-start, dest.1, dest.2+(p.1-site*d.block), p.2⟩

/-- Row-major candidate counts. Empty intersections are omitted by the writer. -/
def Layout.candidates (d : Layout) : ℕ :=
  2*d.entries + d.teams*d.processors*d.fields*(d.literal/d.block+2)

/-- Decode one candidate in directory order. The private placements are indexed by
bottom bundle and site and the live placements by team and initial site. -/
def Layout.row (d : Layout) (privatePlace livePlace : ℕ → ℕ × ℕ) (i : ℕ) : Row :=
  if i < 2*d.entries then d.privateRow privatePlace (i/2) (i%2)
  else
    let j := i-2*d.entries
    let k := d.literal/d.block+2
    let slot := j/k
    let proc := slot/d.fields
    d.liveRow livePlace (proc/d.processors) (proc%d.processors) (slot%d.fields) (j%k)

/-- Reading the actual rows in order visits exactly the positive intersections. -/
def Layout.directory (d : Layout) (privatePlace livePlace : ℕ → ℕ × ℕ) : List Row :=
  ((List.range d.candidates).map (d.row privatePlace livePlace)).filter (fun r => 0 < r.width)

/-- Sparse output never exceeds the number of candidates. -/
theorem Layout.directory_length_le (d : Layout) (p l : ℕ → ℕ × ℕ) :
    (d.directory p l).length ≤ d.candidates := by
  unfold directory
  simpa only [List.length_map, List.length_range] using List.length_filter_le _ ((List.range d.candidates).map (d.row p l))

end Packing.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewIntervals
section
/-! # Ordered intervals shared by a pair of exterior fields

At offset `j`, the two ends may fall in different blocks of their respective
teams. A public cable is one nonempty intersection with a block at each end.
Its bits retain their original order in the field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Finset
open scoped Classical

variable {F : Type} {link : ℕ} (start : F → Bool → ℕ) (g : ℕ)

/-- The two site blocks containing offset `j` of a paired field. -/
def blockPair (f : F) (j : Fin link) : ℕ × ℕ :=
  ((start f false + j.val) / g, (start f true + j.val) / g)

/-- Only occupied pairs of site blocks receive a cable. -/
def Pieces (link : ℕ) := Σ f : F, ↥(Finset.univ.image (blockPair (link := link) start g f))

instance [Fintype F] : Fintype (Pieces start g link) :=
  inferInstanceAs (Fintype (Σ f : F, ↥(Finset.univ.image (blockPair (link := link) start g f))))

/-- Offsets in one cable, measured in the original ordered link field. -/
def pieceOffsets (c : Pieces start g link) : Finset (Fin link) :=
  univ.filter fun j => blockPair start g c.1 j = c.2.val

/-- Number of actual bit wires represented by one public cable. -/
def pieceWidth (c : Pieces start g link) : ℕ := (pieceOffsets start g c).card

/-- Every public cable contains at least one bit. -/
theorem pieceWidth_pos (c : Pieces start g link) : 0 < pieceWidth start g c := by
  obtain ⟨j, _, hj⟩ := mem_image.mp c.2.property
  exact card_pos.mpr ⟨j, by simp [pieceOffsets,hj]⟩

/-- Original ordered offset of a particular cable bit. -/
def pieceOffset (c : Pieces start g link) (j : Fin (pieceWidth start g c)) : Fin link :=
  ((pieceOffsets start g c).orderIsoOfFin rfl j).val

/-- Both ends agree on the original order of the bits in a cable. -/
theorem pieceOffset_strictMono (c : Pieces start g link) : StrictMono (pieceOffset start g c) :=
  fun _ _ h => ((pieceOffsets start g c).orderIsoOfFin rfl).strictMono h

/-- Both block addresses are constant throughout an ordered cable. -/
theorem pieceOffset_blocks (c : Pieces start g link) (j : Fin (pieceWidth start g c)) :
    blockPair start g c.1 (pieceOffset start g c j) = c.2.val :=
  (mem_filter.mp (((pieceOffsets start g c).orderIsoOfFin rfl j).property)).2

/-- Grouping by both endpoint blocks preserves every bit of every field exactly once. -/
noncomputable def pieceBits : (Σ c : Pieces start g link, Fin (pieceWidth start g c)) ≃ F × Fin link where
  toFun x := (x.1.1, pieceOffset start g x.1 x.2)
  invFun x :=
    let c : Pieces start g link := ⟨x.1, ⟨blockPair start g x.1 x.2, mem_image_of_mem _ (mem_univ _)⟩⟩
    ⟨c, ((pieceOffsets start g c).orderIsoOfFin rfl).symm ⟨x.2, by simp [pieceOffsets,c]⟩⟩
  left_inv := by
    rintro ⟨⟨f,⟨p,hp⟩⟩,j⟩
    have he := pieceOffset_blocks start g (⟨f,⟨p,hp⟩⟩ : Pieces start g link) j
    dsimp only at he ⊢
    generalize hz : pieceOffset start g (⟨f,⟨p,hp⟩⟩ : Pieces start g link) j = z at he ⊢
    subst p
    congr 1
    apply ((pieceOffsets start g _).orderIsoOfFin rfl).injective
    rw [OrderIso.apply_symm_apply]
    exact Subtype.ext hz.symm
  right_inv := by
    rintro ⟨f,j⟩
    simp [pieceOffset]

/-- The cable contains all offsets between any two of its offsets. -/
theorem pieceOffsets_between (c : Pieces start g link) {i j k : Fin link}
    (hi : i ∈ pieceOffsets start g c) (hk : k ∈ pieceOffsets start g c) (hij : i ≤ j) (hjk : j ≤ k) :
    j ∈ pieceOffsets start g c := by
  have h₁ := (mem_filter.mp hi).2
  have h₂ := (mem_filter.mp hk).2
  have ht (s : Bool) : (start c.1 s + i.val)/g = (start c.1 s + j.val)/g := by
    apply Nat.le_antisymm (Nat.div_le_div_right (Nat.add_le_add_left hij _))
    apply (Nat.div_le_div_right (Nat.add_le_add_left hjk _)).trans_eq
    cases s
    · exact congrArg Prod.fst (h₂.trans h₁.symm)
    · exact congrArg Prod.snd (h₂.trans h₁.symm)
  exact mem_filter.mpr ⟨mem_univ _, (Prod.ext (ht false).symm (ht true).symm).trans h₁⟩

/-- All wires meeting one source block fit in its `g` bit slots. -/
theorem pieceWidth_le (hg : 0 < g) (c : Pieces start g link) : pieceWidth start g c ≤ g := by
  let off (j : Fin (pieceWidth start g c)) : Fin g :=
    ⟨(start c.1 false + (pieceOffset start g c j).val) % g, Nat.mod_lt _ hg⟩
  have hinj : Function.Injective off := by
    intro i j h
    have hi := congrArg Prod.fst (pieceOffset_blocks start g c i)
    have hj := congrArg Prod.fst (pieceOffset_blocks start g c j)
    have hdiv := hi.trans hj.symm
    change (start c.1 false + (pieceOffset start g c i).val)/g =
      (start c.1 false + (pieceOffset start g c j).val)/g at hdiv
    have hmod := congrArg Fin.val h
    dsimp [off] at hmod
    have h₁ := Nat.div_add_mod' (start c.1 false + (pieceOffset start g c i).val) g
    have h₂ := Nat.div_add_mod' (start c.1 false + (pieceOffset start g c j).val) g
    rw [hdiv,hmod] at h₁
    exact (pieceOffset_strictMono start g c).injective (Fin.ext (by omega))
  simpa using Fintype.card_le_of_injective off hinj

/-- Clipped field-relative start and exclusive end for a pair of block records. -/
def pieceBounds (c : Pieces start g link) : ℕ × ℕ :=
  let a := c.2.val.1 * g
  let b := c.2.val.2 * g
  (max (a - start c.1 false) (b - start c.1 true),
    min link (min (a + g - start c.1 false) (b + g - start c.1 true)))

/-- The two endpoint block numbers determine the interval by elementary address
arithmetic, including partial blocks at both ends. -/
theorem mem_pieceBounds (hg : 0 < g) (c : Pieces start g link) (j : Fin link) :
    j ∈ pieceOffsets start g c ↔ (pieceBounds start g c).1 ≤ j.val ∧ j.val < (pieceBounds start g c).2 := by
  simp only [pieceOffsets,mem_filter,mem_univ,true_and,blockPair,Prod.ext_iff,
    Nat.div_eq_iff hg,pieceBounds, max_le_iff,lt_min_iff]
  have := j.isLt
  omega

private def intervalBit (c : Pieces start g link) (j : Fin ((pieceBounds start g c).2 - (pieceBounds start g c).1)) :
    Fin link :=
  ⟨(pieceBounds start g c).1+j.val, by
    have hj := j.isLt
    have h : (pieceBounds start g c).2 ≤ link := Nat.min_le_left _ _
    omega⟩

/-- The public interval width is the difference of its two clipped endpoints. -/
theorem pieceWidth_eq_bounds (hg : 0 < g) (c : Pieces start g link) :
    pieceWidth start g c = (pieceBounds start g c).2 - (pieceBounds start g c).1 := by
  let lo := (pieceBounds start g c).1
  let hi := (pieceBounds start g c).2
  let E : Fin (hi-lo) ≃ ↥(pieceOffsets start g c) := {
    toFun j := ⟨intervalBit start g c j,(mem_pieceBounds _ _ hg _ _).mpr (by
      change lo ≤ lo+j.val ∧ lo+j.val < hi
      have := j.isLt
      omega)⟩
    invFun j := ⟨j.val.val-lo,by
      have h := (mem_pieceBounds _ _ hg _ _).mp j.property
      change lo ≤ j.val.val ∧ j.val.val < hi at h
      omega⟩
    left_inv j := Fin.ext (by change lo+j.val-lo = j.val; omega)
    right_inv j := Subtype.ext (Fin.ext (by
      have h := (mem_pieceBounds _ _ hg _ _).mp j.property
      change lo ≤ j.val.val ∧ _ at h
      change lo + (j.val.val-lo) = j.val.val
      omega)) }
  simpa only [pieceWidth,Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr E).symm

/-- The `j`th shared bit is located by a single addition to the clipped start. -/
theorem pieceOffset_eq_start_add (hg : 0 < g) (c : Pieces start g link) (j : Fin (pieceWidth start g c)) :
    (pieceOffset start g c j).val = (pieceBounds start g c).1 + j.val := by
  let next (i : Fin (pieceWidth start g c)) := intervalBit start g c (Fin.cast (pieceWidth_eq_bounds _ _ hg c) i)
  have belongs (i : Fin (pieceWidth start g c)) : next i ∈ pieceOffsets start g c := by
    apply (mem_pieceBounds _ _ hg _ _).mpr
    change (pieceBounds start g c).1 ≤ (pieceBounds start g c).1+i.val ∧
      (pieceBounds start g c).1+i.val < (pieceBounds start g c).2
    have hi := i.isLt
    have he := pieceWidth_eq_bounds start g hg c
    omega
  have mono : StrictMono next := fun _ _ h => Nat.add_lt_add_left h _
  have he := Finset.orderEmbOfFin_unique (s := pieceOffsets start g c) rfl belongs mono
  exact congrArg Fin.val (congrFun he j).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0024x0
section


-- SOURCE OAI.Computability.VPVNP.GradedComponents
section
/-! # Homogeneous components of the circuit grammar

In the grammar of Section 8.1 the degree-one states are arbitrary linear forms, and a
multiplication gate of degree `d` convolves the component lists of its input gates.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {σ R : Type*} [CommSemiring R]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The degree-`d` component of a product uses precisely the degree splits `i + j = d`. -/
theorem homogeneousComponent_mul (d : ℕ) (p q : MvPolynomial σ R) :
    homogeneousComponent d (p * q) = ∑ ij ∈ Finset.antidiagonal d,
      homogeneousComponent ij.1 p * homogeneousComponent ij.2 q := by
  classical
  let A := homogeneousSubmodule σ R
  have component (p : MvPolynomial σ R) (i : ℕ) :
      (DirectSum.decompose A p i : MvPolynomial σ R) = homogeneousComponent i p :=
    decomposition.decompose'_apply p i
  simp_rw [← component]
  rw [DirectSum.decompose_mul, DirectSum.coe_mul_apply]
  apply Finset.sum_subset
  · intro ij hij
    exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hij).2
  · intro ij hsum hout
    have h : ij.1 ∉ (DirectSum.decompose A p).support ∨
        ij.2 ∉ (DirectSum.decompose A q).support := by
      by_contra! hin
      exact hout (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hin,
        Finset.mem_antidiagonal.mp hsum⟩)
    rcases h with h | h <;> simp [DFinsupp.notMem_support_iff.mp h]

/-- The linear component is the linear combination of the individual variables with
coefficients given by their degree-one monomials. -/
theorem homogeneousComponent_one_eq_sum [Fintype σ] (p : MvPolynomial σ R) :
    homogeneousComponent 1 p = ∑ x, C (p.coeff (Finsupp.single x 1)) * X x := by
  classical
  ext1 m
  rw [coeff_homogeneousComponent, coeff_sum]
  by_cases h : m.degree = 1
  · have hc : (Finsupp.toMultiset m).card = 1 := by rw [Finsupp.card_toMultiset]; exact h
    obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hc
    have hm : m = Finsupp.single x 1 := by
      simpa using congrArg Multiset.toFinsupp hx
    subst m
    simp [coeff_X, Finsupp.single_left_inj one_ne_zero]
  · have hx (x : σ) : Finsupp.single x 1 ≠ m := by
      rintro rfl
      exact h (Finsupp.degree_single _ _)
    simp [h, coeff_X, hx]

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.GeneratorProducts
section
/-!
# Products of old and added generators in the exact extension proof

The monomials in Theorem 2.4 have arbitrarily many embedded old factors
and either one star generator or two split wires. Multiplicativity folds
all the old factors into one embedded product. The common-exponent
monomial retains both required wires with equal multiplicities.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

variable {A B ι E : Type*} [CommMonoid A] [CommMonoid B]

/-- Separate the finite product into its old factors and its added factors.
The two groups can have different, individually prescribed exponents. -/
theorem fold_generatorProduct (φ : A →* B) (old : ι → A) (extra : E → B)
    (s : Finset (ι ⊕ E)) (p : ι ⊕ E → ℕ) :
    ∏ i ∈ s, (Sum.elim (φ ∘ old) extra i) ^ p i =
      φ (∏ j ∈ s.toLeft, old j ^ p (.inl j)) * ∏ j ∈ s.toRight, extra j ^ p (.inr j) := by
  rw [Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  simp only [Sum.elim_inl, Function.comp_apply, Sum.elim_inr, map_prod, map_pow]

/-- A monomial of finite support contains every extra generator to its
prescribed power. Exponents outside its support contribute units. -/
theorem fold_generatorMonomial [Fintype E] (φ : A →* B) (old : ι → A) (extra : E → B)
    (d : (ι ⊕ E) →₀ ℕ) :
    d.prod (fun i n ↦ (Sum.elim (φ ∘ old) extra i) ^ n) =
      φ (∏ j ∈ d.support.toLeft, old j ^ d (.inl j)) * ∏ j, extra j ^ d (.inr j) := by
  classical
  rw [Finsupp.prod, fold_generatorProduct]
  congr 1
  apply Finset.prod_subset (Finset.subset_univ _)
  intro j _ hj
  have h : d (.inr j) = 0 := Finsupp.notMem_support_iff.mp (fun h ↦ hj (Finset.mem_toRight.mpr h))
  simp [h]

/-- If all extra generators are required, each appears exactly `e` times
in the reference monomial. -/
theorem fold_generatorBalanced [Fintype E] (φ : A →* B) (old : ι → A) (extra : E → B)
    (s : Finset (ι ⊕ E)) (e : ℕ) (hs : ∀ j, Sum.inr j ∈ s) :
    ∏ i ∈ s, (Sum.elim (φ ∘ old) extra i) ^ e =
      φ (∏ j ∈ s.toLeft, old j ^ e) * ∏ j, extra j ^ e := by
  have hall : s.toRight = Finset.univ :=
    Finset.eq_univ_of_forall (fun j ↦ Finset.mem_toRight.mpr (hs j))
  simpa only [hall] using fold_generatorProduct φ old extra s (fun _ ↦ e)

/-- One star generator in an arbitrary monomial. -/
theorem fold_starMonomial (φ : A →* B) (old : ι → A) (S : B) (d : (ι ⊕ Unit) →₀ ℕ) :
    d.prod (fun i n ↦ (Sum.elim (φ ∘ old) (fun _ ↦ S) i) ^ n) =
      φ (∏ j ∈ d.support.toLeft, old j ^ d (.inl j)) * S ^ d (.inr ()) := by
  simpa only [Fintype.prod_unique] using fold_generatorMonomial φ old (fun _ ↦ S) d

/-- One required star generator in the reference monomial. -/
theorem fold_starBalanced (φ : A →* B) (old : ι → A) (S : B)
    (s : Finset (ι ⊕ Unit)) (e : ℕ) (hs : Sum.inr () ∈ s) :
    ∏ i ∈ s, (Sum.elim (φ ∘ old) (fun _ ↦ S) i) ^ e =
      φ (∏ j ∈ s.toLeft, old j ^ e) * S ^ e := by
  simpa only [Fintype.prod_unique] using
    fold_generatorBalanced φ old (fun _ ↦ S) s e (fun _ ↦ hs)

/-- The two split-wire multiplicities in an arbitrary monomial. -/
theorem fold_splitMonomial (φ : A →* B) (old : ι → A) (wire : Bool → B)
    (d : (ι ⊕ Bool) →₀ ℕ) :
    d.prod (fun i n ↦ (Sum.elim (φ ∘ old) wire i) ^ n) =
      φ (∏ j ∈ d.support.toLeft, old j ^ d (.inl j)) *
        (wire false ^ d (.inr false) * wire true ^ d (.inr true)) := by
  rw [fold_generatorMonomial, Fintype.prod_bool, mul_comm (wire true ^ _)]

/-- The two required split wires occur with equal multiplicity in the
reference monomial, so its center can contract to the full identity. -/
theorem fold_splitBalanced (φ : A →* B) (old : ι → A) (wire : Bool → B)
    (s : Finset (ι ⊕ Bool)) (e : ℕ) (hs : ∀ j : Bool, Sum.inr j ∈ s) :
    ∏ i ∈ s, (Sum.elim (φ ∘ old) wire i) ^ e =
      φ (∏ j ∈ s.toLeft, old j ^ e) * (wire false ^ e * wire true ^ e) := by
  rw [fold_generatorBalanced φ old wire s e hs, Fintype.prod_bool, mul_comm (wire true ^ _)]

end Spectral

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.FlatteningKronecker
section
/-!
# Rank of a product flattening

The Kronecker product acts as the tensor product of the associated linear maps.
Its range identifies with the tensor product of the two ranges.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

/-- Ranks multiply under Kronecker products of rectangular matrices over any field. -/
theorem rank_kronecker {k m n i j : Type*} [Field k]
    [Fintype m] [Fintype n] [Fintype i] [Fintype j] (A : Matrix m n k) (B : Matrix i j k) :
    (Matrix.kronecker A B).rank = A.rank * B.rank := by
  classical
  let bm := Pi.basisFun k m
  let bn := Pi.basisFun k n
  let bi := Pi.basisFun k i
  let bj := Pi.basisFun k j
  rw [Matrix.rank_eq_finrank_range_toLin _ (bm.tensorProduct bi) (bn.tensorProduct bj),
    Matrix.kronecker, Matrix.toLin_kronecker, Matrix.rank_eq_finrank_range_toLin A bm bn,
    Matrix.rank_eq_finrank_range_toLin B bi bj, TensorProduct.range_map,
    ← TensorProduct.range_mapIncl, LinearMap.finrank_range_of_inj, Module.finrank_tensorProduct]
  exact Module.Flat.tensorProduct_mapIncl_injective_of_right _ _

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.FractionalGeodesic
section
/-! # Geodesics from unique fractional points

In Corollary 2.5 of *VP and VNP differ over every field*, fractional points are
characterized by their distances to the two endpoints. Uniqueness for every pair of
endpoints makes these fractional points a constant-speed geodesic.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {X : Type*} [MetricSpace X]

/-- Unique fractional points determine a constant-speed segment between each pair. -/
theorem exists_constantSpeedSegment
    (h : ∀ (a b : X) (t : unitInterval), ∃! z,
      dist a z = (t : ℝ) * dist a b ∧ dist z b = (1 - (t : ℝ)) * dist a b)
    (a b : X) : ∃ g : unitInterval → X, g 0 = a ∧ g 1 = b ∧
      ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b := by
  choose g hg using fun t => (h a b t).exists
  have ordered (s t : unitInterval) (hst : (s : ℝ) ≤ t) :
      dist (g s) (g t) = ((t : ℝ) - s) * dist a b := by
    rcases lt_or_eq_of_le hst with hlt | heq
    · have ht : (t : ℝ) ≠ 0 := ne_of_gt (lt_of_le_of_lt s.property.1 hlt)
      let u : unitInterval := ⟨(s : ℝ) / t, unitInterval.div_mem s.property.1 t.property.1 hst⟩
      obtain ⟨z, hl, hr⟩ := (h a (g t) u).exists
      have hzleft : dist a z = (s : ℝ) * dist a b := by
        rw [hl, (hg t).1]
        change (s : ℝ) / t * ((t : ℝ) * _) = _
        field_simp
      have hzstep : dist z (g t) = ((t : ℝ) - s) * dist a b := by
        rw [hr, (hg t).1]
        change (1 - (s : ℝ) / t) * ((t : ℝ) * _) = _
        field_simp
      have hzright : dist z b = (1 - (s : ℝ)) * dist a b := by
        have upper := dist_triangle z (g t) b
        rw [hzstep, (hg t).2] at upper
        have lower := dist_triangle a z b
        rw [hzleft] at lower
        linarith only [upper, lower]
      rwa [(h a b s).unique ⟨hzleft, hzright⟩ (hg s)] at hzstep
    · have : s = t := Subtype.ext heq
      subst t
      simp
  refine ⟨g, ?_, ?_, fun s t => ?_⟩
  · exact (eq_of_dist_eq_zero (by simpa using (hg 0).1)).symm
  · exact eq_of_dist_eq_zero (by simpa using (hg 1).2)
  · rcases le_total (s : ℝ) (t : ℝ) with hst | hts
    · rw [ordered s t hst, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    · rw [dist_comm, ordered t s hts, abs_of_nonneg (sub_nonneg.mpr hts)]

/-- Any two constant-speed segments with these endpoints agree at every parameter. -/
theorem existsUnique_constantSpeedSegment
    (h : ∀ (a b : X) (t : unitInterval), ∃! z,
      dist a z = (t : ℝ) * dist a b ∧ dist z b = (1 - (t : ℝ)) * dist a b)
    (a b : X) : ∃! g : unitInterval → X, g 0 = a ∧ g 1 = b ∧
      ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b := by
  have atFraction (g : unitInterval → X) (hg₀ : g 0 = a) (hg₁ : g 1 = b)
      (hg : ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b) (t : unitInterval) :
      dist a (g t) = (t : ℝ) * dist a b ∧ dist (g t) b = (1 - (t : ℝ)) * dist a b := by
    constructor
    · simpa [hg₀, abs_of_nonneg t.property.1] using hg 0 t
    · simpa [hg₁, abs_sub_comm (t : ℝ) 1, abs_of_nonneg (sub_nonneg.mpr t.property.2)]
        using hg t 1
  obtain ⟨g, hg₀, hg₁, hg⟩ := exists_constantSpeedSegment h a b
  refine ⟨g, ⟨hg₀, hg₁, hg⟩, fun f ⟨hf₀, hf₁, hf⟩ => ?_⟩
  exact funext fun t => (h a b t).unique (atFraction f hf₀ hf₁ hf t) (atFraction g hg₀ hg₁ hg t)

/-- A constant-speed segment is Lipschitz, hence continuous. -/
theorem continuous_of_constantSpeed (a b : X) {g : unitInterval → X}
    (h : ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b) : Continuous g := by
  apply (LipschitzWith.continuous (K := nndist a b))
  apply LipschitzWith.of_dist_le_mul
  intro s t
  change dist (g s) (g t) ≤ dist a b * dist (s : ℝ) (t : ℝ)
  rw [h, Real.dist_eq, mul_comm]

end SpectralGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MidpointUnion
section
/-!
# Distances in the union of midpoint extensions

The finite stages in Corollary 2.5 preserve distances between parties
that have already appeared. The distance of two points in the union can
therefore be read at their first common stage. A single later stage suffices
to realize the entire distance matrix of a finite tuple.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {X : Type*}

/-- Read a distance at the first stage containing both arguments. -/
def unionDist (birth : X → ℕ) (d : ℕ → X → X → ℝ) (x y : X) : ℝ :=
  d (max (birth x) (birth y)) x y

/-- Each stage containing both points gives the distance in the union. -/
theorem unionDist_eq_stage {birth : X → ℕ} {d : ℕ → X → X → ℝ}
    (stable : ∀ n x y, birth x ≤ n → birth y ≤ n → d (n + 1) x y = d n x y)
    {n : ℕ} {x y : X} (hx : birth x ≤ n) (hy : birth y ≤ n) :
    unionDist birth d x y = d n x y := by
  have hn := max_le hx hy
  clear hx hy
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero => rfl
  | succ m ih =>
    exact ih.trans (stable _ x y (by omega) (by omega)).symm

/-- The stage distances give a pseudometric on the union. The triangle
inequality can be checked in any stage containing the three points. -/
@[instance_reducible] noncomputable def unionPseudoMetric (birth : X → ℕ) (d : ℕ → X → X → ℝ)
    (stable : ∀ n x y, birth x ≤ n → birth y ≤ n → d (n + 1) x y = d n x y)
    (self : ∀ n x, d n x x = 0) (comm : ∀ n x y, d n x y = d n y x)
    (triangle : ∀ n x y z, d n x z ≤ d n x y + d n y z) : PseudoMetricSpace X where
  dist := unionDist birth d
  dist_self x := self _ x
  dist_comm x y := by
    simp only [unionDist, max_comm (birth y) (birth x)]
    exact comm _ _ _
  dist_triangle x y z := by
    let n := max (birth x) (max (birth y) (birth z))
    have hx : birth x ≤ n := le_max_left _ _
    have hy : birth y ≤ n := (le_max_left _ _).trans (le_max_right _ _)
    have hz : birth z ≤ n := (le_max_right _ _).trans (le_max_right _ _)
    rw [unionDist_eq_stage stable hx hz, unionDist_eq_stage stable hx hy, unionDist_eq_stage stable hy hz]
    exact triangle n x y z

/-- All distances of a finite configuration are read at one common stage,
including for an empty tuple. -/
theorem unionDist_finite_stage {birth : X → ℕ} {d : ℕ → X → X → ℝ}
    (stable : ∀ n x y, birth x ≤ n → birth y ≤ n → d (n + 1) x y = d n x y)
    {ι : Type*} [Fintype ι] (f : ι → X) :
    ∃ n, (∀ i, birth (f i) ≤ n) ∧ ∀ i j, unionDist birth d (f i) (f j) = d n (f i) (f j) := by
  let n := Finset.univ.sup (birth ∘ f)
  have h (i : ι) : birth (f i) ≤ n := Finset.le_sup (f := birth ∘ f) (Finset.mem_univ i)
  exact ⟨n, h, fun i j ↦ unionDist_eq_stage stable (h i) (h j)⟩

end SpectralGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MotifSelector
section
/-!
# Synchronizing selectors on a wire motif

In Theorem 6.1 of *VP and VNP differ over every field* the same finite
selector list is carried on every supply edge. Each party checks only
its incident edges. Connectivity makes the surviving selector lists
global, with each list contributing once.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifSelector

open Relation

variable {J E S R : Type*}

/-- Endpoint data and connectedness of the supply wires, with an incident
edge chosen at each party for reading its selector. -/
structure Supply (J E : Type*) where
  /-- Party at the source of each directed supply edge. -/
  src : E → J
  /-- Party at the destination of each directed supply edge. -/
  dst : E → J
  /-- Incident edge at each party whose selector is compared with the selectors on all other
  incident edges. -/
  anchor : J → E
  anchor_incident : ∀ j, src (anchor j) = j ∨ dst (anchor j) = j
  connected : ∀ j k, ReflTransGen
    (fun u v => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)) j k

/-- Each selector incident to the party agrees with the selector at its anchor edge. -/
def Agrees (G : Supply J E) (x : E → S) (j : J) : Prop :=
  ∀ e, (G.src e = j ∨ G.dst e = j) → x e = x (G.anchor j)

/-- All local consistency checks succeed exactly on constant assignments. -/
theorem agrees_iff_constant [Nonempty J] (G : Supply J E) (x : E → S) :
    (∀ j, Agrees G x j) ↔ ∃ s, x = fun _ => s := by
  constructor
  · intro h
    let j₀ := Classical.choice ‹Nonempty J›
    have hloc (j k : J) : x (G.anchor j) = x (G.anchor k) := by
      induction G.connected j k with
      | refl => rfl
      | @tail j' k _ step ih =>
        obtain ⟨e, ⟨hs, hd⟩ | ⟨hs, hd⟩⟩ := step
        · exact ih.trans ((h j' e (Or.inl hs)).symm.trans (h k e (Or.inr hd)))
        · exact ih.trans ((h j' e (Or.inr hd)).symm.trans (h k e (Or.inl hs)))
    exact ⟨x (G.anchor j₀), funext fun e => (h (G.src e) e (Or.inl rfl)).trans (hloc _ _)⟩
  · rintro ⟨s, rfl⟩ j e _
    rfl

open scoped Classical in
/-- Summing over all edge selectors with the local checks gives a single
sum over global selectors. The factors may vanish or cancel in the ring. -/
theorem sum_local_checks [Nonempty J] [Fintype J] [Fintype E] [Fintype S] [CommSemiring R]
    (G : Supply J E) (L : J → S → R) :
    (∑ x : E → S, ∏ j, if Agrees G x j then L j (x (G.anchor j)) else 0) =
      ∑ s : S, ∏ j, L j s := by
  classical
  let e₀ := G.anchor (Classical.choice ‹Nonempty J›)
  have hconst {s t : S} (h : (fun _ : E => s) = fun _ => t) : s = t := congrFun h e₀
  have hf (x : E → S) :
      (∏ j, if Agrees G x j then L j (x (G.anchor j)) else 0) =
        ∑ s : S, if x = (fun _ => s) then ∏ j, L j s else 0 := by
    by_cases h : ∀ j, Agrees G x j
    · obtain ⟨t, rfl⟩ := (agrees_iff_constant G x).mp h
      rw [Finset.sum_eq_single t]
      · simp [h]
      · intro s _ hs
        exact ite_eq_right (fun he => hs (hconst he).symm)
      · simp
    · obtain ⟨j, hj⟩ := not_forall.mp h
      have hleft : (∏ j, if Agrees G x j then L j (x (G.anchor j)) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
      rw [hleft]
      apply Eq.symm (Finset.sum_eq_zero _)
      intro s _
      exact ite_eq_right (fun he => h ((agrees_iff_constant G x).mpr ⟨s, he⟩))
  simp_rw [hf]
  rw [Finset.sum_comm]
  simp

end MotifSelector

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MetricMidpoints
section
/-! # From exact midpoints to fractional points

In the geodesic-completion argument of Corollary 2.5, bisect a segment
repeatedly, keeping the half that contains the prescribed distance from its
left endpoint. The left endpoints are Cauchy and their limit has both
prescribed endpoint distances.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

open Filter
open scoped Topology

variable {X : Type*} [MetricSpace X]

/-- In a complete metric space with exact midpoints, every segment admits
a point at each fraction of its length. -/
theorem exists_fractionalPoint_of_midpoints [CompleteSpace X]
    (hm : ∀ a b : X, ∃ m, dist a m = dist a b / 2 ∧ dist m b = dist a b / 2)
    (a b : X) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∃ z, dist a z = t * dist a b ∧ dist z b = (1 - t) * dist a b := by
  classical
  choose mid mid_left mid_right using hm
  let step (p : X × X) : X × X :=
    if dist a p.1 + dist p.1 p.2 / 2 ≤ t * dist a b then (mid p.1 p.2, p.2)
    else (p.1, mid p.1 p.2)
  let p : ℕ → X × X := Nat.rec (a, b) fun _ prev => step prev
  have bracket (n : ℕ) :
      dist a (p n).1 ≤ t * dist a b ∧
      dist (p n).2 b ≤ (1 - t) * dist a b ∧
      dist a (p n).1 + dist (p n).1 (p n).2 + dist (p n).2 b ≤ dist a b ∧
      dist (p n).1 (p n).2 = dist a b * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero =>
      change dist a a ≤ _ ∧ dist b b ≤ _ ∧ dist a a + dist a b + dist b b ≤ _ ∧ dist a b = _
      simp only [dist_self, zero_add, add_zero, pow_zero, mul_one, le_refl, and_true]
      exact ⟨mul_nonneg ht₀ dist_nonneg, mul_nonneg (sub_nonneg.mpr ht₁) dist_nonneg⟩
    | succ n ih =>
      obtain ⟨hl, hr, hpath, hlen⟩ := ih
      let l := (p n).1
      let r := (p n).2
      have hL := dist_triangle a l (mid l r)
      have hR := dist_triangle (mid l r) r b
      rw [mid_left] at hL
      rw [mid_right] at hR
      change dist a (step (l, r)).1 ≤ _ ∧ dist (step (l, r)).2 b ≤ _ ∧
        dist a (step (l, r)).1 + dist (step (l, r)).1 (step (l, r)).2 +
          dist (step (l, r)).2 b ≤ _ ∧ dist (step (l, r)).1 (step (l, r)).2 = _
      change dist a l + dist l r + dist r b ≤ _ at hpath
      change dist l r = _ at hlen
      by_cases hc : dist a l + dist l r / 2 ≤ t * dist a b
      · simp only [step, ite_eq_left hc, mid_right, pow_succ]
        exact ⟨hL.trans hc, hr, by linarith only [hL, hpath], by rw [hlen]; ring⟩
      · simp only [step, ite_eq_right hc, mid_left, pow_succ]
        exact ⟨hl, by linarith only [hc, hR, hpath], by linarith only [hR, hpath],
          by rw [hlen]; ring⟩
  have hstep (n : ℕ) : dist (p n).1 (p (n + 1)).1 ≤ dist a b * (1 / 2 : ℝ) ^ n := by
    change dist (p n).1 (step (p n)).1 ≤ _
    rw [← (bracket n).2.2.2]
    unfold step
    split
    · rw [mid_left]
      linarith only [dist_nonneg (x := (p n).1) (y := (p n).2)]
    · simp
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2 : ℝ) (dist a b) (by norm_num) hstep)
  have hleft : dist a z ≤ t * dist a b :=
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist hz) tendsto_const_nhds
      (fun n => (bracket n).1)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hlen : Tendsto (fun n : ℕ => dist a b * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using hpow.const_mul (dist a b)
  have hright : dist z b ≤ (1 - t) * dist a b := by
    have bound := hlen.add_const ((1 - t) * dist a b)
    rw [zero_add] at bound
    refine le_of_tendsto_of_tendsto' (hz.dist tendsto_const_nhds) bound fun n => ?_
    have tri := dist_triangle (p n).1 (p n).2 b
    rw [(bracket n).2.2.2] at tri
    exact tri.trans (add_le_add_right (bracket n).2.1 _)
  exact ⟨z, by linarith only [hleft, hright, dist_triangle a z b],
    by linarith only [hleft, hright, dist_triangle a z b]⟩

end SpectralGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RadicalCertificate
section
/-!
# Clearing the Rabinowitsch certificate

In Appendix D.1 of *VP and VNP differ over every field*, the auxiliary equation
`1 - y f` converts a vanishing question into a certificate of inconsistency.
Index the original variables by `Fin t` and the extra variable by zero in
`Fin (t + 1)`. Substitution of `1/f` in the fraction field clears all denominators
with a single power `f ^ P` and controls the total degree of each new multiplier.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial
open scoped Polynomial

variable {K : Type*} [Field K] {t : ℕ}

private theorem univariate_rename_succ (p : MvPolynomial (Fin t) K) :
    finSuccEquiv K t (rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, finSuccEquiv_X_succ]

/-- The coefficient of `y ^ b` is multiplied by `f ^ (P - b)` to clear its denominator. -/
noncomputable def clearedMultiplier (P : ℕ) (f : MvPolynomial (Fin t) K)
    (A : MvPolynomial (Fin (t + 1)) K) : MvPolynomial (Fin t) K :=
  let a := finSuccEquiv K t A
  ∑ b ∈ a.support, a.coeff b * f ^ (P - b)

/-- Total-degree control for the multipliers indexing the rows of the Macaulay matrix. -/
theorem clearedMultiplier_totalDegree (P : ℕ) (f : MvPolynomial (Fin t) K)
    (A : MvPolynomial (Fin (t + 1)) K) :
    (clearedMultiplier P f A).totalDegree ≤ A.totalDegree + P * f.totalDegree := by
  apply totalDegree_finsetSum_le
  intro b hb
  have h := totalDegree_coeff_finSuccEquiv_add_le A b (Polynomial.mem_support_iff.mp hb)
  apply (totalDegree_mul _ _).trans
  exact Nat.add_le_add (by omega) ((totalDegree_pow _ _).trans
    (Nat.mul_le_mul_right _ (Nat.sub_le P b)))

private theorem map_clearedMultiplier (P : ℕ) {f : MvPolynomial (Fin t) K} (hf : f ≠ 0)
    (A : MvPolynomial (Fin (t + 1)) K) (hA : A.totalDegree ≤ P) :
    let φ := algebraMap (MvPolynomial (Fin t) K) (FractionRing (MvPolynomial (Fin t) K))
    φ (clearedMultiplier P f A) =
      (φ f) ^ P * (finSuccEquiv K t A).eval₂ φ (φ f)⁻¹ := by
  intro φ
  have hφ : φ f ≠ 0 := by
    exact fun h ↦ hf (IsFractionRing.injective _ _ (h.trans φ.map_zero.symm))
  rw [clearedMultiplier, map_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have h := totalDegree_coeff_finSuccEquiv_add_le A b (Polynomial.mem_support_iff.mp hb)
  rw [map_mul, map_pow, pow_sub₀ _ hφ (by omega), inv_pow, mul_left_comm]

/-- Bounded Rabinowitsch denominator clearing. From the identity for `1` in the extended
ring, obtain an identity for `f ^ P` in the original polynomial ring. -/
theorem clear_certificate {ι : Type*} [Fintype ι] (F : ι → MvPolynomial (Fin t) K)
    {f : MvPolynomial (Fin t) K} (hf : f ≠ 0) (A : ι → MvPolynomial (Fin (t + 1)) K)
    (B : MvPolynomial (Fin (t + 1)) K) {H P : ℕ} (hHP : H ≤ P)
    (hA : ∀ i, (A i).totalDegree ≤ H)
    (hcert : (∑ i, A i * rename Fin.succ (F i)) + B * (1 - X 0 * rename Fin.succ f) = 1) :
    (∑ i, clearedMultiplier P f (A i) * F i = f ^ P) ∧
      ∀ i, (clearedMultiplier P f (A i)).totalDegree ≤ H + P * f.totalDegree := by
  constructor
  · let φ := algebraMap (MvPolynomial (Fin t) K) (FractionRing (MvPolynomial (Fin t) K))
    have hφ : φ f ≠ 0 := fun h ↦ hf (IsFractionRing.injective _ _ (h.trans φ.map_zero.symm))
    let ψ := Polynomial.eval₂RingHom φ (φ f)⁻¹
    have h := congrArg (fun p ↦ ψ (finSuccEquiv K t p)) hcert
    simp only [map_add, map_sum, map_mul, map_sub, map_one, univariate_rename_succ,
      finSuccEquiv_X_zero] at h
    simp only [ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
      inv_mul_cancel₀ hφ, sub_self, mul_zero, add_zero] at h
    apply IsFractionRing.injective (MvPolynomial (Fin t) K) (FractionRing (MvPolynomial (Fin t) K))
    change φ _ = φ _
    rw [map_sum, map_pow]
    calc
      _ = ∑ i, φ f ^ P * ((finSuccEquiv K t (A i)).eval₂ φ (φ f)⁻¹ * φ (F i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul]
        have hi := map_clearedMultiplier P hf (A i) ((hA i).trans hHP)
        change φ (clearedMultiplier P f (A i)) = _ at hi
        rw [hi, mul_assoc]
      _ = φ f ^ P := by rw [← Finset.mul_sum, h, mul_one]
  · intro i
    exact (clearedMultiplier_totalDegree _ _ _).trans (Nat.add_le_add_right (hA i) _)

/-- The certificate witnesses membership in the radical of the ideal of the original equations. -/
theorem mem_radical_of_certificate {ι : Type*} [Fintype ι] (F : ι → MvPolynomial (Fin t) K)
    {f : MvPolynomial (Fin t) K} (A : ι → MvPolynomial (Fin (t + 1)) K)
    (B : MvPolynomial (Fin (t + 1)) K) {H P : ℕ} (hHP : H ≤ P)
    (hA : ∀ i, (A i).totalDegree ≤ H)
    (hcert : (∑ i, A i * rename Fin.succ (F i)) + B * (1 - X 0 * rename Fin.succ f) = 1) :
    f ∈ (Ideal.span (Set.range F)).radical := by
  by_cases hf : f = 0
  · exact hf ▸ Ideal.zero_mem _
  · exact Ideal.mem_radical_iff.mpr ⟨P, Ideal.mem_span_range_iff_exists_fun.mpr
      ⟨fun i ↦ clearedMultiplier P f (A i), (clear_certificate F hf A B hHP hA hcert).1⟩⟩

end RadicalCertificate

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.GrassmannTypes
section


/-!
# The binary Grassmannian and its distance classes

Section 5.1 uses the action of linear automorphisms on the ordered pairs of
middle-dimensional subspaces of a binary vector space. The type of a pair
is its sum dimension minus the common dimension of the subspaces.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Grassmann

/-- The ambient binary vector space of dimension twice the plane dimension. -/
abbrev Space (m : ℕ) := Fin (2 * m) → ZMod 2

/-- Middle-dimensional subspaces of the ambient space. -/
def Plane (m : ℕ) := {U : Submodule (ZMod 2) (Space m) // Module.finrank (ZMod 2) U = m}

/-- The paper's type of an ordered pair, determined by its sum dimension. -/
def HasType {m : ℕ} (r : ℕ) (a b : Plane m) : Prop :=
  Module.finrank (ZMod 2) (a.val ⊔ b.val : Submodule (ZMod 2) (Space m)) = m + r

/-- All ordered pairs of type `r`. -/
def Pair (m r : ℕ) := {p : Plane m × Plane m // HasType r p.1 p.2}

/-- Linear automorphisms of the ambient binary space. -/
abbrev «GL» (m : ℕ) := Space m ≃ₗ[ZMod 2] Space m

instance (m : ℕ) : Finite (Plane m) :=
  Finite.of_injective (fun a : Plane m => (a.val : Set (Space m)))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

instance (m r : ℕ) : Finite (Pair m r) :=
  Finite.of_injective _ (Subtype.val_injective (p := fun p : Plane m × Plane m =>
    HasType r p.1 p.2))

noncomputable instance (m : ℕ) : Fintype (Plane m) := Fintype.ofFinite _
noncomputable instance (m r : ℕ) : Fintype (Pair m r) := Fintype.ofFinite _

noncomputable instance (m : ℕ) : Fintype («GL» m) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun e : «GL» m => (e : Space m → Space m))
    DFunLike.coe_injective)

instance (m : ℕ) : MulAction («GL» m) (Plane m) where
  smul e a := ⟨a.val.map e.toLinearMap, (e.finrank_map_eq a.val).trans a.property⟩
  one_smul a := Subtype.ext (Submodule.map_id _)
  mul_smul g h a := by
    apply Subtype.ext
    exact (Submodule.map_comp _ _ _)

theorem smul_plane_val {m : ℕ} (g : «GL» m) (a : Plane m) :
    (g • a).val = a.val.map g.toLinearMap := rfl

theorem HasType.smul {m r : ℕ} {a b : Plane m} (h : HasType r a b) (g : «GL» m) :
    HasType r (g • a) (g • b) := by
  unfold HasType
  rw [smul_plane_val, smul_plane_val, ← Submodule.map_sup, g.finrank_map_eq]
  exact h

instance (m r : ℕ) : MulAction («GL» m) (Pair m r) where
  smul g p := ⟨(g • p.val.1, g • p.val.2), p.property.smul g⟩
  one_smul p := Subtype.ext (Prod.ext (one_smul _ p.val.1) (one_smul _ p.val.2))
  mul_smul g h p := Subtype.ext (Prod.ext (mul_smul g h p.val.1) (mul_smul g h p.val.2))

/-- The four side types and two diagonal types of a Grassmann quadrilateral. -/
structure IsSquare {m : ℕ} (r s : ℕ) (a b c d : Plane m) : Prop where
  ab : HasType r a b
  bc : HasType s b c
  cd : HasType r c d
  da : HasType s d a
  ac : HasType (r + s) a c
  bd : HasType (r + s) b d

/-- The uniform mean of an array over all ordered pairs of type `r`. -/
noncomputable def mean {m : ℕ} (D : Plane m → Plane m → ℝ) (r : ℕ) : ℝ :=
  (∑ p : Pair m r, D p.val.1 p.val.2) / Fintype.card (Pair m r)

end Grassmann

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0015x1
section


-- SOURCE OAI.Computability.VPVNP.Barycenter
section
/-!
# Barycenters in the spectral wire geometry

Section 5.3 of *VP and VNP differ over every field* smooths a configuration by
taking barycenters along the rows of a stochastic matrix. In a complete space
satisfying the CAT(0) inequality (4.2), every finite probability distribution
admits a barycenter with the squared-distance variance bound used in that step.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

open Filter Topology

/-- The squared-distance form (4.2) of the CAT(0) geodesic inequality. The
point at fraction `t` along `xy` satisfies the bound for every test point. -/
def HasCATZeroSegments (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (x y : X) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ w : X, ∀ z : X,
    dist z w ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 -
      t * (1 - t) * dist x y ^ 2

variable {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]

/-- The mean squared distance to a finite distribution of points. -/
noncomputable def weightedSquaredDistance (mass : ι → ℝ) (points : ι → X) (z : X) : ℝ :=
  ∑ i, mass i * dist (points i) z ^ 2

private theorem energy_segment (h : HasCATZeroSegments X) (mass : ι → ℝ)
    (points : ι → X) (hpos : ∀ i, 0 ≤ mass i) (hsum : ∑ i, mass i = 1)
    (x y : X) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ w : X, weightedSquaredDistance mass points w ≤
      (1 - t) * weightedSquaredDistance mass points x +
        t * weightedSquaredDistance mass points y - t * (1 - t) * dist x y ^ 2 := by
  obtain ⟨w, hw⟩ := h x y t ht ht'
  refine ⟨w, ?_⟩
  calc
    _ ≤ ∑ i, ((1 - t) * (mass i * dist (points i) x ^ 2) +
        t * (mass i * dist (points i) y ^ 2) - mass i * (t * (1 - t) * dist x y ^ 2)) := by
      apply Finset.sum_le_sum
      intro i _
      convert mul_le_mul_of_nonneg_left (hw (points i)) (hpos i) using 1
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]
      rfl

/-- Existence and the variance inequality from Section 5.3. At every test
point the energy exceeds its minimum by at least the squared displacement. -/
theorem exists_barycenter_variance [CompleteSpace X] [Nonempty X] (h : HasCATZeroSegments X)
    (mass : ι → ℝ) (points : ι → X) (hpos : ∀ i, 0 ≤ mass i) (hsum : ∑ i, mass i = 1) :
    ∃ b : X, ∀ z : X, weightedSquaredDistance mass points b + dist b z ^ 2 ≤
      weightedSquaredDistance mass points z := by
  let E := weightedSquaredDistance mass points
  have hE : Continuous E := by unfold E weightedSquaredDistance; fun_prop
  let m := sInf (Set.range E)
  have hbdd : BddBelow (Set.range E) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hpos i) (sq_nonneg _))
  have hlow (z : X) : m ≤ E z := csInf_le hbdd ⟨z, rfl⟩
  obtain ⟨a, _, ha, ha'⟩ := exists_seq_tendsto_sInf (Set.range_nonempty E) hbdd
  choose u hu using ha'
  have hcauchy : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hnear : ∀ᶠ n in atTop, a n < m + ε ^ 2 / 4 :=
      ha.eventually_lt_const (by change m < m + ε ^ 2 / 4; linarith [sq_pos_of_pos hε])
    obtain ⟨N, hN⟩ := eventually_atTop.mp hnear
    refine ⟨N, fun i hi j hj => ?_⟩
    obtain ⟨w, hw⟩ := energy_segment h mass points hpos hsum (u i) (u j) (1 / 2)
      (by norm_num) (by norm_num)
    change E w ≤ _ * E (u i) + _ * E (u j) - _ at hw
    rw [hu i, hu j] at hw
    apply (sq_lt_sq₀ dist_nonneg hε.le).mp
    linarith only [hw, hlow w, hN i hi, hN j hj]
  obtain ⟨b, hub⟩ := cauchySeq_tendsto_of_complete hcauchy
  have huE : E ∘ u = a := funext hu
  have hb : E b = m := tendsto_nhds_unique (hE.continuousAt.tendsto.comp hub)
    (show Tendsto (E ∘ u) atTop (𝓝 m) by rw [huE]; exact ha)
  refine ⟨b, fun z => ?_⟩
  change E b + dist b z ^ 2 ≤ E z
  by_contra! hgap
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_mul_lt (sub_pos.mpr hgap) (dist b z ^ 2)
  let t := min δ 1
  have ht : 0 < t := lt_min hδ zero_lt_one
  have hsmall : dist b z ^ 2 * t < E b + dist b z ^ 2 - E z :=
    (mul_le_mul_of_nonneg_left (min_le_left δ 1) (sq_nonneg _)).trans_lt hδ'
  obtain ⟨w, hw⟩ := energy_segment h mass points hpos hsum b z t ht.le (min_le_right _ _)
  change E w ≤ _ * E b + _ * E z - _ at hw
  have hneg : E z - E b - (1 - t) * dist b z ^ 2 < 0 := by linarith only [hsmall]
  have hbw : E b ≤ E w := hb.trans_le (hlow w)
  nlinarith only [mul_neg_of_pos_of_neg ht hneg, hw, hbw]

/-- In a metric space the barycenter satisfying the variance bound is unique. -/
theorem existsUnique_barycenter_variance {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [Nonempty Y] (h : HasCATZeroSegments Y) (mass : ι → ℝ) (points : ι → Y)
    (hpos : ∀ i, 0 ≤ mass i) (hsum : ∑ i, mass i = 1) :
    ∃! b : Y, ∀ z : Y, weightedSquaredDistance mass points b + dist b z ^ 2 ≤
      weightedSquaredDistance mass points z := by
  obtain ⟨b, hb⟩ := exists_barycenter_variance h mass points hpos hsum
  refine ⟨b, hb, fun c hc => ?_⟩
  have hcb := hc b
  rw [dist_comm c b] at hcb
  apply dist_eq_zero.mp
  rw [dist_comm c b]
  nlinarith only [hcb, hb c, dist_nonneg (x := b) (y := c)]

end SpectralGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralGeometry
section
/-!
# Spectral wire geometry and compression estimates

In Theorem 4.2 of *VP and VNP differ over every field*, the unit cube's basis
vertices have total distance `√(j * (j - 1))` to their centroid, for a group
of size `j`. Equation (4.5) uses two such groups and charges the wire between
their centroids in proportion to its length `√(1/s + 1/t)`. Lemma 6.2 uses
the squared-distance CAT(0) inequality to reduce the weighted energy of the
six-party wire motif. Appendix A.3 obtains its endpoint-coupling bound by
splitting a two-row cost table and shrinking the range of its column gaps.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

/-- Total length of the star from the centroid to a group of basis vertices. -/
noncomputable def starLength (j : ℝ) : ℝ := Real.sqrt (j * (j - 1))

private theorem starLength_sq {j : ℝ} (hj : 1 ≤ j) :
    starLength j ^ 2 = j * (j - 1) :=
  Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))

private theorem starLength_lt {j : ℝ} (hj : 1 ≤ j) :
    starLength j < j - 1 / 2 := by
  by_contra! h
  have hs := starLength_sq hj
  have := mul_self_le_mul_self (by linarith : 0 ≤ j - 1 / 2) h
  nlinarith

/-- Splitting the star at two centroids saves strictly more than half a unit
on the terminal wires, before paying for the wire between the centroids. -/
theorem starLength_split {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    starLength s + starLength t + 1 / 2 < starLength (s + t) := by
  have h : starLength s + t < starLength (s + t) := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith only [starLength_sq hs,
      mul_pos (by linarith : 0 < t) (sub_pos.mpr (starLength_lt hs))]
  linarith [starLength_lt ht]

/-- The strict gap between the star bound (4.4) and the leading term of (4.5).
The balance conditions say that each side contains at least one third of the
terminals. The inequality remains strict at the threshold `s + t = 18 * C²`. -/
theorem balancedCut_strictGap {s t C : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hbal₁ : s ≤ 2 * t) (hbal₂ : t ≤ 2 * s) (hdim : 18 * C ^ 2 ≤ s + t) :
    starLength s + starLength t + C * Real.sqrt (1 / s + 1 / t) < starLength (s + t) := by
  have hs' : 0 < s := by linarith
  have ht' : 0 < t := by linarith
  have hbudget : 4 * (C ^ 2 * (s + t)) ≤ s * t := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hbal₁) (sub_nonneg.mpr hbal₂),
      mul_nonneg (sub_nonneg.mpr hdim) (add_pos hs' ht').le]
  have hsqrt : (C * Real.sqrt (1 / s + 1 / t)) ^ 2 * (s * t) = C ^ 2 * (s + t) := by
    rw [mul_pow, Real.sq_sqrt (add_nonneg (by positivity) (by positivity))]
    field_simp
    ring
  have hsq : (C * Real.sqrt (1 / s + 1 / t)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    apply (mul_le_mul_iff_left₀ (mul_pos hs' ht')).mp
    rw [hsqrt]
    linarith
  have hlen : C * Real.sqrt (1 / s + 1 / t) ≤ 1 / 2 := by
    by_contra! h
    have := mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 2) h
    nlinarith
  linarith [starLength_split hs ht]

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The centroid of the standard basis vertices indexed by a subset. -/
def subsetCentroid (S : Finset ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ if i ∈ S then (S.card : ℝ)⁻¹ else 0)

private lemma subsetCentroid_inner_self (S : Finset ι) :
    inner ℝ (subsetCentroid S) (subsetCentroid S) = (S.card : ℝ)⁻¹ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, subsetCentroid]
  change (∑ i, (if i ∈ S then (S.card : ℝ)⁻¹ else 0) *
    star (if i ∈ S then (S.card : ℝ)⁻¹ else 0)) = (S.card : ℝ)⁻¹
  simp only [star_trivial, apply_ite₂ (· * ·), zero_mul, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  by_cases hs : S.card = 0
  · simp [hs]
  · have h : (S.card : ℝ) ≠ 0 := by exact_mod_cast hs
    field_simp

/-- Distance from a standard basis vertex in a subset to that subset's centroid. -/
theorem basis_dist_subsetCentroid_sq {S : Finset ι} {i : ι} (hi : i ∈ S) :
    (dist (EuclideanSpace.single i (1 : ℝ)) (subsetCentroid S)) ^ 2 =
      1 - (S.card : ℝ)⁻¹ := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_sub_right, subsetCentroid_inner_self, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  simp [subsetCentroid, hi]

/-- Total terminal-to-centroid length of one side of the balanced layout. -/
theorem subsetCentroid_star_length (S : Finset ι) :
    ∑ i ∈ S, dist (EuclideanSpace.single i (1 : ℝ)) (subsetCentroid S) =
      √((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  obtain ⟨j, hj⟩ := hS
  let r := dist (EuclideanSpace.single j (1 : ℝ)) (subsetCentroid S)
  have hr : 0 ≤ r := dist_nonneg
  have hsq : r ^ 2 = 1 - (S.card : ℝ)⁻¹ := basis_dist_subsetCentroid_sq hj
  have heq (i) (hi : i ∈ S) :
      dist (EuclideanSpace.single i (1 : ℝ)) (subsetCentroid S) = r := by
    apply (sq_eq_sq₀ dist_nonneg hr).mp
    rw [basis_dist_subsetCentroid_sq hi, hsq]
  rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
  have hc : (1 : ℝ) ≤ S.card := by exact_mod_cast S.card_pos.mpr ⟨j, hj⟩
  have hc' : (S.card : ℝ) ≠ 0 := by linarith
  symm
  rw [Real.sqrt_eq_iff_eq_sq (mul_nonneg (by positivity) (sub_nonneg.mpr hc))
    (mul_nonneg (by positivity) hr), mul_pow, hsq]
  field_simp

/-- Disjoint sides of a cut have orthogonal centroids. -/
theorem disjoint_subsetCentroids_inner {S T : Finset ι} (h : Disjoint S T) :
    inner ℝ (subsetCentroid S) (subsetCentroid T) = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro i _
  have disj : i ∈ S → i ∉ T := fun hS hT ↦ Finset.disjoint_left.mp h hS hT
  by_cases hs : i ∈ S <;> simp [subsetCentroid, hs, disj, RCLike.inner_apply]

/-- The length of the wire joining the two side centroids in the balanced layout of (4.5). -/
theorem disjoint_subsetCentroids_dist {S T : Finset ι} (h : Disjoint S T) :
    dist (subsetCentroid S) (subsetCentroid T) =
      √((S.card : ℝ)⁻¹ + (T.card : ℝ)⁻¹) := by
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) dist_nonneg).mpr
  rw [ dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_sub_right, subsetCentroid_inner_self, subsetCentroid_inner_self,
    disjoint_subsetCentroids_inner h, disjoint_subsetCentroids_inner h.symm]
  ring


/-- Centroid of the standard basis vertices of the full cube. -/
def basisCentroid (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  subsetCentroid (Finset.univ : Finset (Fin n))

theorem basisCentroid_dist_sq {n : ℕ} (i : Fin n) :
    (dist (EuclideanSpace.single i (1 : ℝ)) (basisCentroid n)) ^ 2 = 1 - (n : ℝ)⁻¹ := by
  simpa [basisCentroid] using basis_dist_subsetCentroid_sq (Finset.mem_univ i)

theorem basisCentroid_star_length (n : ℕ) :
    ∑ i : Fin n, dist (EuclideanSpace.single i (1 : ℝ)) (basisCentroid n) =
      √((n : ℝ) * ((n : ℝ) - 1)) := by
  simpa [basisCentroid] using subsetCentroid_star_length (Finset.univ : Finset (Fin n))

private theorem equidistant_centroid_minimizes {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ι → E} {c : E} {r : ℝ}
    (hr : 0 ≤ r) (hzero : ∑ i, (x i - c) = 0)
    (hrad : ∀ i, ‖x i - c‖ = r) (q : E) :
    ∑ i, dist (x i) c ≤ ∑ i, dist (x i) q := by
  simp only [dist_eq_norm, hrad]
  rcases hr.eq_or_lt with rfl | hr
  · simp only [Finset.sum_const_zero]
    exact Finset.sum_nonneg fun i _ ↦ norm_nonneg (x i - q)
  apply le_of_mul_le_mul_left _ hr
  simp only [Finset.mul_sum]
  calc
    ∑ _ : ι, r * r = ∑ i, inner ℝ (x i - c) (x i - c) := by
      simp only [real_inner_self_eq_norm_sq, hrad, sq]
    _ = ∑ i, inner ℝ (x i - c) (x i - q) := by
      have h : ∀ i, x i - q = (x i - c) + (c - q) := fun i ↦ by abel
      simp_rw [h, inner_add_right]
      rw [Finset.sum_add_distrib, ← sum_inner, hzero, inner_zero_left, add_zero]
    _ ≤ ∑ i, r * ‖x i - q‖ := Finset.sum_le_sum fun i _ ↦ by
      simpa only [hrad] using real_inner_le_norm (x i - c) (x i - q)

private theorem basisCentroid_sum_sub (n : ℕ) :
    ∑ i : Fin n, (EuclideanSpace.single i (1 : ℝ) - basisCentroid n) = 0 := by
  ext j
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt j.pos)
  change (WithLp.ofLp (∑ i : Fin n, (EuclideanSpace.single i (1 : ℝ) - basisCentroid n))) j = 0
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply,
    basisCentroid, subsetCentroid, Finset.sum_sub_distrib]
  simp [hn]

/-- Among all centers, the centroid minimizes the total distance to the basis vertices. -/
theorem basisCentroid_minimizes {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, dist (EuclideanSpace.single i (1 : ℝ)) (basisCentroid n) ≤
      ∑ i : Fin n, dist (EuclideanSpace.single i (1 : ℝ)) q := by
  refine equidistant_centroid_minimizes (r := √(1 - (n : ℝ)⁻¹))
    (Real.sqrt_nonneg _) (basisCentroid_sum_sub n) ?_ q
  intro i
  rw [← basisCentroid_dist_sq i, Real.sqrt_sq (dist_nonneg), dist_eq_norm]


/-- A balanced two-centroid layout has strictly less total weighted wire length
than the single-center layout, for every choice of the single center. The
terminal wires have unit cost and the wire between centroids has weight `C`. -/
theorem balancedLayout_strict {n : ℕ} {C : ℝ} (hC : 1 ≤ C) (hdim : 18 * C ^ 2 ≤ n)
    (S : Finset (Fin n)) (hlo : n ≤ 3 * S.card) (hhi : 3 * S.card ≤ 2 * n)
    (q : EuclideanSpace ℝ (Fin n)) :
    (∑ i ∈ S, dist (EuclideanSpace.single i (1 : ℝ)) (subsetCentroid S)) +
      (∑ i ∈ Sᶜ, dist (EuclideanSpace.single i (1 : ℝ)) (subsetCentroid Sᶜ)) +
      C * dist (subsetCentroid S) (subsetCentroid Sᶜ) <
      ∑ i : Fin n, dist (EuclideanSpace.single i (1 : ℝ)) q := by
  have hnR : (1 : ℝ) ≤ n := by nlinarith only [sq_nonneg (C - 1), hC, hdim]
  have hn : 1 ≤ n := by exact_mod_cast hnR
  have hsum : S.card + Sᶜ.card = n := by simp
  have hs : 1 ≤ S.card := by omega
  have ht : 1 ≤ Sᶜ.card := by omega
  have hbal₁ : S.card ≤ 2 * Sᶜ.card := by omega
  have hbal₂ : Sᶜ.card ≤ 2 * S.card := by omega
  have hsumR : (S.card : ℝ) + (Sᶜ.card : ℝ) = n := by exact_mod_cast hsum
  have hgap := balancedCut_strictGap (C := C) (s := (S.card : ℝ)) (t := (Sᶜ.card : ℝ))
    (by exact_mod_cast hs) (by exact_mod_cast ht) (by exact_mod_cast hbal₁)
    (by exact_mod_cast hbal₂) (hsumR ▸ hdim)
  apply lt_of_lt_of_le _ (basisCentroid_minimizes q)
  rw [subsetCentroid_star_length, subsetCentroid_star_length,
    disjoint_subsetCentroids_dist disjoint_compl_right, basisCentroid_star_length]
  simpa only [hsumR, starLength, one_div] using hgap

end

/-- Lemma 6.2. The two demand edges are `ab` and `cd`. Each group of four
supply edges receives masses `8/31, 4/31, 40/93, 16/31`, totaling `4/3`. -/
theorem sixParty_energy {X : Type*} [PseudoMetricSpace X] (h : HasCATZeroSegments X)
    (a b c d m n : X) :
    (1 / 3 : ℝ) * dist a b ^ 2 + dist c d ^ 2 ≤
      (31 / 16 : ℝ) * ((8 / 31 : ℝ) * (dist a c ^ 2 + dist b c ^ 2) +
        (4 / 31 : ℝ) * (dist a m ^ 2 + dist b n ^ 2) +
        (40 / 93 : ℝ) * (dist c m ^ 2 + dist c n ^ 2) +
        (16 / 31 : ℝ) * (dist d m ^ 2 + dist d n ^ 2)) := by
  obtain ⟨u, hu⟩ := h c m (1 / 3) (by norm_num) (by norm_num)
  obtain ⟨v, hv⟩ := h c n (1 / 3) (by norm_num) (by norm_num)
  obtain ⟨o, ho⟩ := h m n (1 / 2) (by norm_num) (by norm_num)
  -- The two one-third points satisfy the common-origin convexity estimate.
  have hcu := hu c
  rw [dist_self] at hcu
  have hnu := hu n
  rw [dist_comm n c, dist_comm n m, dist_comm n u] at hnu
  have huv := hv u
  rw [dist_comm u c] at huv
  have huv_le : dist u v ≤ (1 / 3 : ℝ) * dist m n := by
    apply (sq_le_sq₀ dist_nonneg (by positivity)).1
    linarith only [hcu, hnu, huv]
  have hab : dist a b ≤ dist a u + dist b v + dist m n / 3 := by
    have hpath := dist_triangle4 a u v b
    rw [dist_comm v b] at hpath
    linarith
  have hab_sq := (sq_le_sq₀ dist_nonneg (by positivity)).2 hab
  have hab_energy : (1 / 3 : ℝ) * dist a b ^ 2 ≤
      (3 / 4 : ℝ) * (dist a u ^ 2 + dist b v ^ 2) + dist m n ^ 2 := by
    nlinarith only [hab_sq, sq_nonneg (dist a u - dist b v),
      sq_nonneg (dist a u - 4 * dist m n), sq_nonneg (dist b v - 4 * dist m n),
      sq_nonneg (dist a u), sq_nonneg (dist b v), sq_nonneg (dist m n)]
  have hcd_sq := (sq_le_sq₀ dist_nonneg (by positivity)).2 (dist_triangle_right c d o)
  have hcd_energy : dist c d ^ 2 ≤ 2 * (dist c o ^ 2 + dist d o ^ 2) := by
    nlinarith only [hcd_sq, sq_nonneg (dist c o - dist d o)]
  linarith only [hab_energy, hcd_energy, hu a, hv b, ho c, ho d]

/-- A table on the endpoint choices of two intervals. `false` denotes the first endpoint. -/
abbrev EndpointTable := Bool → Bool → ℝ

/-- The difference between the two rows in column `j`. -/
def columnGap (M : EndpointTable) (j : Bool) : ℝ := M false j - M true j

/-- With two columns the midpoint between the maximum and minimum gap is their average. -/
noncomputable def gapMidpoint (M : EndpointTable) : ℝ := (columnGap M false + columnGap M true) / 2

/-- The `true` branch is the positive split and lowers entries of row zero. The negative
split lowers entries of row one. -/
noncomputable def splitTable (M : EndpointTable) : Bool → EndpointTable
  | true, false, j => min (M false j) (M true j + gapMidpoint M)
  | true, true, j => M true j
  | false, false, j => M false j
  | false, true, j => min (M true j) (M false j - gapMidpoint M)

theorem splitTable_le (M : EndpointTable) (branch i j : Bool) :
    splitTable M branch i j ≤ M i j := by
  cases branch <;> cases i <;> simp [splitTable]

theorem columnGap_split (M : EndpointTable) (branch j : Bool) :
    columnGap (splitTable M branch) j = if branch then min (columnGap M j) (gapMidpoint M)
      else max (columnGap M j) (gapMidpoint M) := by
  cases branch
  · simp only [columnGap, splitTable, Bool.false_eq_true, ↓reduceIte, ← max_sub_sub_left,
      sub_sub_cancel]
  · simp only [columnGap, splitTable, ↓reduceIte, ← min_sub_sub_right, add_sub_cancel_left]

theorem splitTable_gapDifference (M : EndpointTable) (branch : Bool) :
    columnGap (splitTable M branch) false - columnGap (splitTable M branch) true =
      (columnGap M false - columnGap M true) / 2 := by
  have hmid : ∀ a b : ℝ, a ≤ b → a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b := by
    intro a b hab
    constructor <;> linarith
  rcases le_total (columnGap M false) (columnGap M true) with hab | hba
  · obtain ⟨ha, hb⟩ := hmid _ _ hab
    cases branch <;> simp [columnGap_split, gapMidpoint, ha, hb] <;> ring
  · have ha : (columnGap M false + columnGap M true) / 2 ≤ columnGap M false := by linarith
    have hb : columnGap M true ≤ (columnGap M false + columnGap M true) / 2 := by linarith
    cases branch <;> simp [columnGap_split, gapMidpoint, ha, hb] <;> ring

/-- Follow the specified sequence of positive and negative splits from the root table. -/
noncomputable def leafTable (M : EndpointTable) : List Bool → EndpointTable
  | [] => M
  | branch :: rest => leafTable (splitTable M branch) rest

theorem leafTable_le (M : EndpointTable) (path : List Bool) (i j : Bool) :
    leafTable M path i j ≤ M i j := by
  induction path generalizing M with
  | nil => rfl
  | cons branch rest ih => exact (ih (splitTable M branch)).trans (splitTable_le M branch i j)

/-- At a leaf the difference of the two column gaps is exactly the initial difference
multiplied by one half per split. -/
theorem leafTable_gapDifference (M : EndpointTable) (path : List Bool) :
    columnGap (leafTable M path) false - columnGap (leafTable M path) true =
      (columnGap M false - columnGap M true) * (1 / 2) ^ path.length := by
  induction path generalizing M with
  | nil => simp [leafTable]
  | cons branch rest ih =>
    rw [leafTable, ih, splitTable_gapDifference, List.length_cons, pow_succ]
    ring

/-- The gap in each column stays in the initial interval at every stage. -/
theorem leafTable_columnGap_mem (M : EndpointTable) (path : List Bool) {t : ℝ}
    (h : ∀ j, |columnGap M j| ≤ t) (j : Bool) : |columnGap (leafTable M path) j| ≤ t := by
  induction path generalizing M with
  | nil => exact h j
  | cons branch rest ih =>
    apply ih
    intro k
    have h₀ := abs_le.mp (h false)
    have h₁ := abs_le.mp (h true)
    have hmid : -t ≤ gapMidpoint M ∧ gapMidpoint M ≤ t := by
      unfold gapMidpoint
      constructor <;> linarith
    have hk := abs_le.mp (h k)
    rw [columnGap_split, abs_le]
    cases branch <;> simp [hk.1, hk.2, hmid.1, hmid.2]

/-- A joint distribution with endpoint marginals `(1-u,u)` and `(1-v,v)`. -/
structure EndpointCoupling (u v : ℝ) where
  /-- Joint mass at each pair of endpoints, with row and column sums prescribed by the two
  interpolation parameters. -/
  mass : EndpointTable
  nonneg : ∀ i j, 0 ≤ mass i j
  row₀ : mass false false + mass false true = 1 - u
  row₁ : mass true false + mass true true = u
  col₀ : mass false false + mass true false = 1 - v
  col₁ : mass false true + mass true true = v

/-- Independent choices of the two endpoints. -/
noncomputable def independentCoupling {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    EndpointCoupling u v where
  mass i j := (if i then u else 1 - u) * (if j then v else 1 - v)
  nonneg i j := by
    cases i <;> cases j <;> simp <;> exact mul_nonneg (by linarith) (by linarith)
  row₀ := by simp; ring
  row₁ := by simp; ring
  col₀ := by simp; ring
  col₁ := by simp; ring

/-- Expected value of the four entries under the coupling. -/
noncomputable def EndpointCoupling.cost {u v : ℝ} (π : EndpointCoupling u v) (M : EndpointTable) : ℝ :=
  π.mass false false * M false false + π.mass false true * M false true +
  π.mass true false * M true false + π.mass true true * M true true

private theorem coupling_mass₀_le_one {u v : ℝ} (π : EndpointCoupling u v) :
    π.mass false false ≤ 1 := by
  linarith only [π.row₀, π.row₁, π.nonneg false true, π.nonneg true false, π.nonneg true true]

/-- Equal marginals force the signed difference of joint masses to be a multiple of the
alternating table. Only the difference of the two column gaps contributes to its cost. -/
theorem coupling_cost_sub {u v : ℝ} (ρ π : EndpointCoupling u v) (M : EndpointTable) :
    ρ.cost M - π.cost M = (ρ.mass false false - π.mass false false) *
      (columnGap M false - columnGap M true) := by
  let e := ρ.mass false false - π.mass false false
  have h₀₁ : ρ.mass false true = π.mass false true - e := by dsimp [e]; linarith only [ρ.row₀, π.row₀]
  have h₁₀ : ρ.mass true false = π.mass true false - e := by dsimp [e]; linarith only [ρ.col₀, π.col₀]
  have h₁₁ : ρ.mass true true = π.mass true true + e := by linarith only [ρ.row₁, π.row₁, h₁₀]
  simp only [EndpointCoupling.cost, columnGap, h₀₁, h₁₀, h₁₁, e]
  ring

/-- The scalar coupling estimate at depth `path.length` in Appendix A.3. In particular
`ρ` can be the independent coupling, while `π` may be any coupling of the endpoints. -/
theorem coupling_leaf_bound {u v t : ℝ} (ρ π : EndpointCoupling u v)
    (M : EndpointTable) (h : ∀ j, |columnGap M j| ≤ t) (path : List Bool) :
    ρ.cost (leafTable M path) ≤ π.cost M + 2 * t * (1 / 2) ^ path.length := by
  have hmass : |ρ.mass false false - π.mass false false| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith only [coupling_mass₀_le_one π, coupling_mass₀_le_one ρ,
      π.nonneg false false, ρ.nonneg false false]
  have hgap : |columnGap M false - columnGap M true| ≤ 2 * t := by
    exact (abs_sub _ _).trans (by linarith only [h false, h true])
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ path.length := by positivity
  have hleaf : π.cost (leafTable M path) ≤ π.cost M := by
    have hw (i j : Bool) := mul_le_mul_of_nonneg_left (leafTable_le M path i j) (π.nonneg i j)
    unfold EndpointCoupling.cost
    linarith only [hw false false, hw false true, hw true false, hw true true]
  have habs : |ρ.cost (leafTable M path) - π.cost (leafTable M path)| ≤
      2 * t * (1 / 2) ^ path.length := by
    rw [coupling_cost_sub, leafTable_gapDifference, abs_mul, abs_mul, abs_of_nonneg hpow]
    calc _ ≤ 1 * (2 * t * (1 / 2) ^ path.length) :=
            mul_le_mul hmass (mul_le_mul_of_nonneg_right hgap hpow) (by positivity) (by norm_num)
         _ = _ := one_mul _
  linarith only [hleaf, (le_abs_self _).trans habs]

end SpectralGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.GrassmannFourPoint
section
/-!
# Four-point inequalities for Grassmannian distance arrays

The proof of Lemma 5.3 uses the squared quadrilateral inequality and its
equality case even for limits of scaled configurations in different CAT(0)
spaces. The midpoint comparison yields a closed system of inequalities on
the array alone. A nonnegative square in the quadrilateral deficit gives the
equality case directly for every array in this closed set.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Grassmann

open VPVNP.SpectralGeometry

variable {V : Type*}

/-- The squared-distance upper bound from the midpoint of `ac` to `b`. -/
noncomputable def midpointUpper (D : V → V → ℝ) (a b c : V) : ℝ :=
  (D a b + D b c) / 2 - D a c / 4

/-- Closed four-point conditions inherited from CAT(0) squared distances. -/
def catZeroArrays (V : Type*) : Set (V → V → ℝ) :=
  {D | (∀ a b, 0 ≤ D a b) ∧ (∀ a b, D a b = D b a) ∧ (∀ a, D a a = 0) ∧
    (∀ a b c, 0 ≤ midpointUpper D a b c) ∧
    (∀ a b c d, √(D b d) ≤ √(midpointUpper D a b c) + √(midpointUpper D a d c))}

theorem isClosed_catZeroArrays (V : Type*) : IsClosed (catZeroArrays V) := by
  simp only [catZeroArrays, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
  · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le continuous_const
      ((continuous_apply b).comp (continuous_apply a))
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq ((continuous_apply b).comp (continuous_apply a))
        ((continuous_apply a).comp (continuous_apply b))
  · exact isClosed_iInter fun a =>
      isClosed_eq ((continuous_apply a).comp (continuous_apply a)) continuous_const
  · refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c =>
      isClosed_le continuous_const ?_
    unfold midpointUpper
    fun_prop
  · refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c =>
      isClosed_iInter fun d => isClosed_le ?_ ?_
    · fun_prop
    · unfold midpointUpper
      fun_prop

/-- Scaling squared distances by any nonnegative factor preserves the closed
four-point conditions. Only the midpoint case of the segment inequality is needed. -/
theorem scaledDistSq_mem_catZeroArrays {X : Type*} [PseudoMetricSpace X]
    (h : HasCATZeroSegments X) (x : V → X) {s : ℝ} (hs : 0 ≤ s) :
    (fun i j => s * dist (x i) (x j) ^ 2) ∈ catZeroArrays V := by
  let D (i j : V) := s * dist (x i) (x j) ^ 2
  have hmid (a c : V) : ∃ w : X, ∀ b : V,
      (√s * dist (x b) w) ^ 2 ≤ midpointUpper D a b c := by
    obtain ⟨w, hw⟩ := h (x a) (x c) (1 / 2) (by norm_num) (by norm_num)
    refine ⟨w, fun b => ?_⟩
    have hb := hw (x b)
    rw [dist_comm (x b) (x a)] at hb
    rw [mul_pow, Real.sq_sqrt hs]
    unfold midpointUpper D
    linarith only [mul_le_mul_of_nonneg_left hb hs]
  refine ⟨fun i j => mul_nonneg hs (sq_nonneg _), fun i j => ?_, fun i => by simp, ?_, ?_⟩
  · dsimp
    rw [dist_comm]
  · intro a b c
    obtain ⟨w, hw⟩ := hmid a c
    exact (sq_nonneg _).trans (hw b)
  · intro a b c d
    obtain ⟨w, hw⟩ := hmid a c
    rw [Real.sqrt_mul hs, Real.sqrt_sq dist_nonneg]
    calc
      √s * dist (x b) (x d) ≤ √s * (dist (x b) w + dist (x d) w) := by
        rw [dist_comm (x d) w]
        exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (Real.sqrt_nonneg _)
      _ = √s * dist (x b) w + √s * dist (x d) w := mul_add _ _ _
      _ ≤ _ := add_le_add (Real.le_sqrt_of_sq_le (hw b)) (Real.le_sqrt_of_sq_le (hw d))

/-- The four-point properties used by the averaging and rigidity arguments
on the binary Grassmannian. At equality both pairs of opposite sides agree. -/
structure QuadBounds (D : V → V → ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ D a b
  symm : ∀ a b, D a b = D b a
  diag : ∀ a, D a a = 0
  quad : ∀ a b c d, D a c + D b d ≤ D a b + D b c + D c d + D d a
  opposite : ∀ a b c d, D a c + D b d = D a b + D b c + D c d + D d a →
    D a b = D c d ∧ D b c = D d a

theorem quadBounds_of_mem_catZeroArrays {D : V → V → ℝ} (h : D ∈ catZeroArrays V) :
    QuadBounds D := by
  obtain ⟨hn, hs, hd, hm, ht⟩ := h
  have hdefect (a b c d : V) :
      D a c + D b d + (√(midpointUpper D a b c) - √(midpointUpper D a d c)) ^ 2 ≤
        D a b + D b c + D c d + D d a := by
    have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr (ht a b c d)
    rw [Real.sq_sqrt (hn b d)] at hsq
    have hbound : D b d + (√(midpointUpper D a b c) - √(midpointUpper D a d c)) ^ 2 ≤
        2 * midpointUpper D a b c + 2 * midpointUpper D a d c := by
      nlinarith only [hsq, Real.sq_sqrt (hm a b c), Real.sq_sqrt (hm a d c)]
    unfold midpointUpper at *
    linarith only [hbound, hs d c, hs a d]
  have hsum (a b c d : V)
      (he : D a c + D b d = D a b + D b c + D c d + D d a) :
      D a b + D b c = D c d + D d a := by
    have hz : (√(midpointUpper D a b c) - √(midpointUpper D a d c)) ^ 2 = 0 :=
      le_antisymm (by linarith only [he, hdefect a b c d]) (sq_nonneg _)
    have heq : √(midpointUpper D a b c) = √(midpointUpper D a d c) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    have heq' := (Real.sqrt_inj (hm a b c) (hm a d c)).mp heq
    unfold midpointUpper at heq'
    linarith only [heq', hs d c, hs a d]
  refine ⟨hn, hs, hd, fun a b c d => ?_, fun a b c d he => ?_⟩
  · linarith only [hdefect a b c d, sq_nonneg (√(midpointUpper D a b c) -
      √(midpointUpper D a d c))]
  · have h₁ := hsum a b c d he
    have h₂ := hsum b c d a (by linarith only [he, hs c a])
    constructor <;> linarith only [h₁, h₂]

end Grassmann

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.GrassmannGeometry
section
/-!
# CAT(0) quadrilaterals

The proof of Lemma 5.3 of *VP and VNP differ over every field* averages
the squared quadrilateral inequality over subspace rectangles. At equality
both pairs of opposite sides have equal lengths.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {X : Type*} [PseudoMetricSpace X]

private theorem distance_quadBounds (h : HasCATZeroSegments X) :
    Grassmann.QuadBounds (fun a b : X => dist a b ^ 2) := by
  have hbound := Grassmann.quadBounds_of_mem_catZeroArrays
    (Grassmann.scaledDistSq_mem_catZeroArrays h (id : X → X) zero_le_one)
  simpa only [id_eq, one_mul] using hbound

/-- The squared quadrilateral inequality (4.3), with cyclic vertices `a,b,c,d`. -/
theorem quadrilateral_sq (h : HasCATZeroSegments X) (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 :=
  (distance_quadBounds h).quad a b c d

/-- Equality of the squared diagonals and sides forces equality of opposite
side lengths, as used in the Grassmannian rigidity argument. -/
theorem quadrilateral_eq_opposite (h : HasCATZeroSegments X) (a b c d : X)
    (heq : dist a c ^ 2 + dist b d ^ 2 =
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2) :
    dist a b = dist c d ∧ dist b c = dist d a := by
  obtain ⟨hab, hbc⟩ := (distance_quadBounds h).opposite a b c d heq
  exact ⟨(sq_eq_sq₀ dist_nonneg dist_nonneg).mp hab, (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hbc⟩

end SpectralGeometry

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0015x3
section


-- SOURCE OAI.Computability.VPVNP.GrassmannMeanBounds
section
/-!
# Bounds for normalized Grassmann distance arrays

The means over ordered pairs of fixed type are continuous linear averages.
Nonnegative arrays satisfying the typewise mean bounds of Section 5 have
uniformly bounded entries. This gives a common compact box for the normalized
arrays, even when the target CAT(0) space varies.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Grassmann

theorem continuous_mean (m r : ℕ) : Continuous (fun D : Plane m → Plane m → ℝ => mean D r) := by
  unfold mean
  apply Continuous.div_const
  exact continuous_finsetSum Finset.univ fun p _ =>
    (continuous_apply p.val.2).comp (continuous_apply p.val.1)

theorem mean_smul {m : ℕ} (D : Plane m → Plane m → ℝ) (r : ℕ) (s : ℝ) :
    mean (fun a b => s * D a b) r = s * mean D r := by
  simp only [mean, ← Finset.mul_sum, mul_div_assoc]

theorem mean_nonneg {m : ℕ} {D : Plane m → Plane m → ℝ}
    (hD : ∀ a b, 0 ≤ D a b) (r : ℕ) : 0 ≤ mean D r := by
  exact div_nonneg (Finset.sum_nonneg fun p _ => hD p.val.1 p.val.2) (Nat.cast_nonneg _)

/-- Every ordered pair has type between zero and the plane dimension. -/
theorem exists_type_le {m : ℕ} (a b : Plane m) : ∃ r ≤ m, HasType r a b := by
  let U := a.val ⊔ b.val
  have hlo : m ≤ Module.finrank (ZMod 2) U := by
    exact a.property.ge.trans (Submodule.finrank_mono le_sup_left)
  have hhi : Module.finrank (ZMod 2) U ≤ 2 * m := by
    simpa only [Space, Module.finrank_pi, Fintype.card_fin] using U.finrank_le
  refine ⟨Module.finrank (ZMod 2) U - m, by omega, ?_⟩
  change Module.finrank (ZMod 2) U = m + (Module.finrank (ZMod 2) U - m)
  omega

theorem exists_coordinate_bound (m : ℕ) :
    ∃ K : ℝ, ∀ D : Plane m → Plane m → ℝ, (∀ a b, 0 ≤ D a b) →
      (∀ r ≤ m, mean D r ≤ r) → ∀ a b, D a b ≤ K := by
  refine ⟨(m : ℝ) * (Fintype.card (Plane m) : ℝ) ^ 2, ?_⟩
  intro D hD hmean a b
  obtain ⟨r, hr, ht⟩ := exists_type_le a b
  let p : Pair m r := ⟨(a, b), ht⟩
  let : Nonempty (Pair m r) := ⟨p⟩
  have hpos : 0 < (Fintype.card (Pair m r) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcard : Fintype.card (Pair m r) ≤ Fintype.card (Plane m) ^ 2 := by
    simpa only [Fintype.card_prod, pow_two] using
      Fintype.card_le_of_injective (fun x : Pair m r => x.val) Subtype.val_injective
  calc
    D a b ≤ ∑ t : Pair m r, D t.val.1 t.val.2 :=
      Finset.single_le_sum (fun (t : Pair m r) _ => hD t.val.1 t.val.2) (Finset.mem_univ p)
    _ ≤ (r : ℝ) * Fintype.card (Pair m r) := (div_le_iff₀ hpos).mp (hmean r hr)
    _ ≤ _ := mul_le_mul (by exact_mod_cast hr) (by exact_mod_cast hcard) hpos.le (Nat.cast_nonneg _)

end Grassmann

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.GrassmannCompactness
section
/-!
# Uniformity of the strict Grassmann inequality

The last paragraph of Lemma 5.3 in *VP and VNP differ over every field*
passes from rigidity of an extremal marked configuration to a strict uniform
bound. The relevant topology is the product topology on real arrays. Restricting
to a specified set of marks and taking square roots are continuous, so a cube
in a limiting squared-distance array violates uniform cube exclusion for the
original distances.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Grassmann

open Set

variable {κ V J : Type*} (X : κ → Type*) [∀ k, PseudoMetricSpace (X k)]

/-- The rescaled marked distances whose closure defines uniform exclusion. -/
def markedDistances (V : Type*) : Set (V → V → ℝ) :=
  {D | ∃ (k : κ) (s : ℝ), 0 < s ∧ ∃ x : V → X k, D = fun i j => s * dist (x i) (x j)}

/-- Rescaled squared distances. The parameter is the square of the distance scale. -/
def markedSquares (V : Type*) : Set (V → V → ℝ) :=
  {D | ∃ (k : κ) (s : ℝ), 0 < s ∧ ∃ x : V → X k, D = fun i j => s * dist (x i) (x j) ^ 2}

theorem smul_mem_markedSquares {D : V → V → ℝ} (hD : D ∈ markedSquares X V)
    {t : ℝ} (ht : 0 < t) : t • D ∈ markedSquares X V := by
  obtain ⟨k, s, hs, x, rfl⟩ := hD
  refine ⟨k, t * s, mul_pos ht hs, x, ?_⟩
  ext i j
  exact (mul_assoc _ _ _).symm

/-- Restricting a limiting squared-distance array to marked vertices yields
an ordinary distance array in the closure for those marks. -/
theorem restrict_sqrt_mem_closure_markedDistances {D : V → V → ℝ}
    (hD : D ∈ closure (markedSquares X V)) (e : J → V) :
    (fun i j => Real.sqrt (D (e i) (e j))) ∈ closure (markedDistances X J) := by
  let f := fun (A : V → V → ℝ) (i j : J) => Real.sqrt (A (e i) (e j))
  have hf : MapsTo f (markedSquares X V) (markedDistances X J) := by
    rintro _ ⟨k, s, hs, x, rfl⟩
    refine ⟨k, Real.sqrt s, Real.sqrt_pos.mpr hs, x ∘ e, ?_⟩
    ext i j
    simp [f, Real.sqrt_mul hs.le, Real.sqrt_sq dist_nonneg]
  have hc : Continuous f := by dsimp [f]; fun_prop
  exact hf.closure hc hD

/-- Uniform exclusion prevents a prescribed ordinary distance array from
appearing on any set of marks in a limiting squared-distance array. -/
theorem excluded_of_mem_closure_markedSquares {Q : J → J → ℝ}
    (hQ : Q ∉ closure (markedDistances X J)) {D : V → V → ℝ}
    (hD : D ∈ closure (markedSquares X V)) :
    ¬ ∃ e : J → V, ∀ i j, Real.sqrt (D (e i) (e j)) = Q i j := by
  rintro ⟨e, he⟩
  exact hQ ((funext fun i => funext (he i)) ▸ restrict_sqrt_mem_closure_markedDistances X hD e)

/-- On bounded normalizations of marked squared distances, a strict bound at
every point of the closure yields a common positive improvement. The case of
zero normalizing energy is handled by the non-strict homogeneous bound. -/
theorem uniform_gap_of_normalized_strict
    (adj comp : (V → V → ℝ) → ℝ) (m K : ℝ) (ha : Continuous adj) (hc : Continuous comp)
    (ha_scale : ∀ (s : ℝ) D, adj (s • D) = s * adj D)
    (hc_scale : ∀ (s : ℝ) D, comp (s • D) = s * comp D)
    (ha_nonneg : ∀ D ∈ markedSquares X V, 0 ≤ adj D)
    (hzero : ∀ D ∈ markedSquares X V, adj D = 0 → comp D ≤ 0)
    (hbounded : ∀ D ∈ markedSquares X V, adj D = 1 → ∀ i j, D i j ≤ K)
    (hstrict : ∀ D ∈ closure (markedSquares X V), adj D = 1 → comp D < m) :
    ∃ η > 0, ∀ D ∈ markedSquares X V, comp D ≤ (m - η) * adj D := by
  let S := markedSquares X V ∩ {D | adj D = 1}
  let box : Set (V → V → ℝ) := Icc 0 (fun _ _ => K)
  have hbox : IsCompact box := isCompact_Icc
  have hsub : S ⊆ box := by
    rintro D ⟨hD, hA⟩
    refine ⟨?_, hbounded D hD hA⟩
    obtain ⟨k, s, hs, x, rfl⟩ := hD
    exact fun i j => mul_nonneg hs.le (sq_nonneg _)
  have hcompact : IsCompact (closure S) :=
    hbox.of_isClosed_subset isClosed_closure (closure_minimal hsub hbox.isClosed)
  have hadj : closure S ⊆ {D | adj D = 1} :=
    closure_minimal inter_subset_right (isClosed_eq ha continuous_const)
  have hsrc : closure S ⊆ closure (markedSquares X V) := closure_mono inter_subset_left
  have hlt (D) (hD : D ∈ closure S) : comp D < m := hstrict D (hsrc hD) (hadj hD)
  obtain ⟨c, hcm, hbound⟩ : ∃ c : ℝ, c < m ∧ ∀ D ∈ closure S, comp D ≤ c :=
    hcompact.exists_forall_le' (α := ℝᵒᵈ) hc.continuousOn hlt
  refine ⟨m - c, sub_pos.mpr hcm, ?_⟩
  intro D hD
  rw [sub_sub_cancel]
  rcases (ha_nonneg D hD).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact hzero D hD h.symm
  · let t := (adj D)⁻¹
    have ht : 0 < t := inv_pos.mpr h
    have hnorm : adj (t • D) = 1 := by rw [ha_scale]; exact inv_mul_cancel₀ h.ne'
    have hnormS : t • D ∈ S := ⟨smul_mem_markedSquares X hD ht, hnorm⟩
    have hcomp := hbound _ (subset_closure hnormS)
    rw [hc_scale] at hcomp
    calc
      comp D = (t * comp D) * adj D := by dsimp [t]; field_simp
      _ ≤ c * adj D := mul_le_mul_of_nonneg_right hcomp h.le

/-- Every limiting marked array retains the four-point inequality and its
opposite-side equality case, even when the target spaces vary. -/
theorem quadBounds_of_mem_closure_markedSquares
    (hcat : ∀ k, SpectralGeometry.HasCATZeroSegments (X k)) {D : V → V → ℝ}
    (hD : D ∈ closure (markedSquares X V)) : QuadBounds D := by
  apply quadBounds_of_mem_catZeroArrays
  apply closure_minimal (t := catZeroArrays V) _ (isClosed_catZeroArrays V) hD
  rintro _ ⟨k, s, hs, x, rfl⟩
  exact scaledDistSq_mem_catZeroArrays (hcat k) x hs.le

/-- The compactness implication in Lemma 5.3 for the actual binary Grassmannian.
The inputs from the Grassmann combinatorics are the non-strict bounds on the
pair means and rigidity at equality. Uniform exclusion concerns the ordinary
distance array of the cube, while rigidity yields its squared distances. -/
theorem strict_grassmann_bound_of_rigidity (m : ℕ) (Q : J → J → ℝ)
    (hcat : ∀ k, SpectralGeometry.HasCATZeroSegments (X k))
    (hexclude : (fun i j => Real.sqrt (Q i j)) ∉ closure (markedDistances X J))
    (hB : ∀ D : Plane m → Plane m → ℝ, QuadBounds D →
      ∀ r ≤ m, mean D r ≤ (r : ℝ) * mean D 1)
    (hrigid : ∀ D : Plane m → Plane m → ℝ, QuadBounds D →
      mean D 1 = 1 → mean D m = (m : ℝ) → ∃ e : J → Plane m, ∀ i j, D (e i) (e j) = Q i j) :
    ∃ η > 0, ∀ (k : κ) (x : Plane m → X k),
      mean (fun i j => dist (x i) (x j) ^ 2) m ≤
        ((m : ℝ) - η) * mean (fun i j => dist (x i) (x j) ^ 2) 1 := by
  obtain ⟨K, hK⟩ := exists_coordinate_bound m
  have hquad {D : Plane m → Plane m → ℝ} (hD : D ∈ markedSquares X (Plane m)) :=
    quadBounds_of_mem_closure_markedSquares X hcat (subset_closure hD)
  have hstrict (D : Plane m → Plane m → ℝ) (hD : D ∈ closure (markedSquares X (Plane m)))
      (h1 : mean D 1 = 1) : mean D m < (m : ℝ) := by
    have hq := quadBounds_of_mem_closure_markedSquares X hcat hD
    have hm : mean D m ≤ (m : ℝ) := by simpa [h1] using hB D hq m le_rfl
    refine lt_of_le_of_ne hm (fun he => ?_)
    obtain ⟨e, he'⟩ := hrigid D hq h1 he
    exact excluded_of_mem_closure_markedSquares X hexclude hD
      ⟨e, fun i j => congrArg Real.sqrt (he' i j)⟩
  obtain ⟨η, hη, hgap⟩ := uniform_gap_of_normalized_strict X
    (fun D => mean D 1) (fun D => mean D m) m K (continuous_mean m 1) (continuous_mean m m)
    (fun s D => mean_smul D 1 s) (fun s D => mean_smul D m s)
    (fun _ hD => mean_nonneg (hquad hD).nonneg 1)
    (fun D hD hz => by simpa [hz] using hB D (hquad hD) m le_rfl)
    (fun D hD h1 => hK D (hquad hD).nonneg fun r hr => by simpa [h1] using hB D (hquad hD) r hr)
    hstrict
  refine ⟨η, hη, fun k x => hgap _ ⟨k, 1, one_pos, x, ?_⟩⟩
  simp

end Grassmann

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ExteriorLevelRates
section
/-!
# Adjacent exterior dimensions

Appendix A, equation (A.2), of *VP and VNP differ over every field* chooses
three adjacent exterior powers of a `Q`-dimensional space. Rounding the real
level `(Q + 1) / (1 + x)` approximates the target adjacent-dimension ratios
`x` and `1 / x` within a factor of four, including the extreme levels.
-/

namespace OAI
namespace Computability
namespace VPVNP

open Filter
open scoped Topology

namespace ExteriorLevelRates

theorem choose_up_mul (Q b : ℕ) :
    Q.choose (b + 1) * (b + 1) = (Q - b) * Q.choose b := by
  simpa only [Nat.mul_comm (Q.choose b)] using Nat.choose_succ_right_eq Q b

theorem choose_down_mul {Q b : ℕ} (hb : 0 < b) (hQ : b ≤ Q) :
    Q.choose (b - 1) * (Q - b + 1) = b * Q.choose b := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  simpa only [Nat.add_one_sub_one, show Q - (a + 1) + 1 = Q - a by omega,
    Nat.mul_comm (a + 1)] using (Nat.choose_succ_right_eq Q a).symm

/-- The exact upward dimension ratio in (A.2). -/
theorem choose_up_ratio {Q b : ℕ} (hQ : b ≤ Q) :
    (Q.choose (b + 1) : ℝ) / Q.choose b = ((Q - b : ℕ) : ℝ) / (b + 1) := by
  have h : (0 : ℝ) < Q.choose b := by exact_mod_cast Nat.choose_pos hQ
  apply (div_eq_div_iff h.ne' (by positivity)).2
  exact_mod_cast choose_up_mul Q b

/-- The exact downward dimension ratio in (A.2). -/
theorem choose_down_ratio {Q b : ℕ} (hb : 0 < b) (hQ : b ≤ Q) :
    (Q.choose (b - 1) : ℝ) / Q.choose b = (b : ℝ) / (((Q - b : ℕ) : ℝ) + 1) := by
  have h : (0 : ℝ) < Q.choose b := by exact_mod_cast Nat.choose_pos hQ
  apply (div_eq_div_iff h.ne' (by positivity)).2
  exact_mod_cast choose_down_mul hb hQ

/-- The rounded level, capped to leave room for one more generator. -/
noncomputable def level (Q : ℕ) (x : ℝ) : ℕ :=
  min ⌊((Q : ℝ) + 1) / (1 + x)⌋₊ (Q - 1)

private theorem ratio_bounds {a b y z : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hy : b ≤ y) (hy' : y ≤ b + 1) (hz : a ≤ z) (hz' : z ≤ a + 1) :
    z / y / 4 ≤ a / (b + 1) ∧ a / (b + 1) ≤ z / y := by
  constructor
  · calc
      z / y / 4 = (z / 2) / (2 * y) := by ring
      _ ≤ a / (b + 1) := div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  · exact div_le_div₀ (by linarith) hz (by linarith) hy'

/-- Both adjacent binomial ratios attain their target to within a factor of four. -/
theorem level_bounds {Q : ℕ} {x : ℝ} (hQ : 2 ≤ Q) (hlo : 1 / Q ≤ x) (hhi : x ≤ Q) :
    let b := level Q x
    let up := (Q.choose (b + 1) : ℝ) / Q.choose b
    let down := (Q.choose (b - 1) : ℝ) / Q.choose b
    1 ≤ b ∧ b < Q ∧ (x / 4 ≤ up ∧ up ≤ x) ∧ (x⁻¹ / 4 ≤ down ∧ down ≤ x⁻¹) := by
  let b := level Q x
  let y : ℝ := (Q + 1) / (1 + x)
  let z : ℝ := Q + 1 - y
  have hQr : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hlo
  have hden : 0 < 1 + x := by linarith
  have hy : 1 ≤ y := (le_div_iff₀ hden).2 (by linarith)
  have hyQ : y ≤ Q := by
    have := (div_le_iff₀ (show 0 < (Q : ℝ) by linarith)).1 hlo
    exact (div_le_iff₀ hden).2 (by nlinarith)
  have hb : 1 ≤ b := le_min ((Nat.one_le_floor_iff y).2 hy) (by omega)
  have hbQ : b < Q := lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hby : (b : ℝ) ≤ y := by
    exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by linarith))
  have hyb : y ≤ b + 1 := by
    by_cases h : ⌊y⌋₊ ≤ Q - 1
    · change y ≤ (min ⌊y⌋₊ (Q - 1) : ℕ) + (1 : ℝ)
      rw [min_eq_left h]
      exact (Nat.lt_floor_add_one y).le
    · change y ≤ (min ⌊y⌋₊ (Q - 1) : ℕ) + (1 : ℝ)
      rw [min_eq_right (by omega), Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one]
      linarith
  have ha : (1 : ℝ) ≤ (Q - b : ℕ) := by exact_mod_cast (show 1 ≤ Q - b by omega)
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have haz : ((Q - b : ℕ) : ℝ) ≤ z := by
    rw [Nat.cast_sub hbQ.le]; dsimp [z]; linarith
  have hza : z ≤ ((Q - b : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hbQ.le]; dsimp [z]; linarith
  have hxy : z / y = x := by
    apply (div_eq_iff (by linarith : y ≠ 0)).2
    have h : y * (1 + x) = Q + 1 := div_mul_cancel₀ _ hden.ne'
    dsimp [z]; nlinarith
  have hinv : y / z = x⁻¹ := by rw [← hxy, inv_div]
  refine ⟨hb, hbQ, ?_, ?_⟩
  · rw [choose_up_ratio hbQ.le, ← hxy]
    exact ratio_bounds ha hb' hby hyb haz hza
  · rw [choose_down_ratio hb hbQ.le, ← hinv]
    exact ratio_bounds hb' ha haz hza hby hyb

/-- The exterior level at tensor power `n` for a marked index of dimension `q`. -/
noncomputable def powerLevel (q : ℕ) (s : ℝ) (n : ℕ) : ℕ :=
  level (q ^ n) ((q : ℝ) ^ (s * n))

private theorem log_bounds {q v r : ℝ} (hq : 1 < q) (h : q ^ v / 4 ≤ r ∧ r ≤ q ^ v) :
    v - Real.logb q 4 ≤ Real.logb q r ∧ Real.logb q r ≤ v := by
  have hq' : 0 < q := by linarith
  have hp := Real.rpow_pos_of_pos hq' v
  have hlow := Real.logb_le_logb_of_le hq (by positivity) h.1
  have hhigh := Real.logb_le_logb_of_le hq (lt_of_lt_of_le (by positivity) h.1) h.2
  rw [Real.logb_div hp.ne' (by norm_num), Real.logb_rpow hq' hq.ne'] at hlow
  rw [Real.logb_rpow hq' hq.ne'] at hhigh
  exact ⟨hlow, hhigh⟩

/-- The error in each *unnormalized* logarithm is at most `logb q 4` for every positive `n`. -/
theorem powerLevel_log_bounds {q n : ℕ} {s : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hs₀ : -1 ≤ s) (hs₁ : s ≤ 1) :
    let Q := q ^ n
    let b := powerLevel q s n
    let up := Real.logb q ((Q.choose (b + 1) : ℝ) / Q.choose b)
    let down := Real.logb q ((Q.choose (b - 1) : ℝ) / Q.choose b)
    1 ≤ b ∧ b < Q ∧
      (s * n - Real.logb q 4 ≤ up ∧ up ≤ s * n) ∧
      ((-s) * n - Real.logb q 4 ≤ down ∧ down ≤ (-s) * n) := by
  have hQ : 2 ≤ q ^ n := hq.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < q) hn)
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q from hq)
  have hq₀ : 0 < (q : ℝ) := by linarith
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlo := Real.rpow_le_rpow_of_exponent_le hq'.le (by nlinarith : -(n : ℝ) ≤ s * n)
  have hhi := Real.rpow_le_rpow_of_exponent_le hq'.le (by nlinarith : s * n ≤ (n : ℝ))
  rw [Real.rpow_neg hq₀.le, Real.rpow_natCast, ← Nat.cast_pow, ← one_div] at hlo
  rw [Real.rpow_natCast, ← Nat.cast_pow] at hhi
  obtain ⟨hb, hbQ, hup, hdown⟩ := level_bounds hQ hlo hhi
  refine ⟨hb, hbQ, log_bounds hq' hup, log_bounds hq' ?_⟩
  rwa [neg_mul, Real.rpow_neg hq₀.le]

private theorem tendsto_normalized_log {u : ℕ → ℝ} {s C : ℝ}
    (hu : ∀ n : ℕ, 1 ≤ n → s * n - C ≤ u n ∧ u n ≤ s * n) :
    Tendsto (fun n : ℕ ↦ u n / n) atTop (𝓝 s) := by
  have hl : Tendsto (fun n : ℕ ↦ s - C / n) atTop (𝓝 s) := by
    simpa only [sub_zero] using (tendsto_const_div_atTop_nhds_zero_nat C).const_sub s
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (tendsto_const_nhds (x := s))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
    exact (hu n hn).1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (div_le_iff₀ (by exact_mod_cast (show 0 < n from hn))).2 (hu n hn).2

/-- Equation (A.2) along `Q = q ^ n`, simultaneously for the two adjacent dimensions. -/
theorem exists_level_rates {q : ℕ} {s : ℝ} (hq : 2 ≤ q) (hs₀ : -1 ≤ s) (hs₁ : s ≤ 1) :
    ∃ b : ℕ → ℕ, (∀ n, 1 ≤ n → 1 ≤ b n ∧ b n < q ^ n) ∧
      Tendsto (fun n ↦ Real.logb q (((q ^ n).choose (b n + 1) : ℝ) / (q ^ n).choose (b n)) / n)
        atTop (𝓝 s) ∧
      Tendsto (fun n ↦ Real.logb q (((q ^ n).choose (b n - 1) : ℝ) / (q ^ n).choose (b n)) / n)
        atTop (𝓝 (-s)) := by
  refine ⟨powerLevel q s, fun n hn ↦ ?_, ?_, ?_⟩
  · have h := powerLevel_log_bounds hq hn hs₀ hs₁
    exact ⟨h.1, h.2.1⟩
  · exact tendsto_normalized_log fun n hn ↦ (powerLevel_log_bounds hq hn hs₀ hs₁).2.2.1
  · exact tendsto_normalized_log fun n hn ↦ (powerLevel_log_bounds hq hn hs₀ hs₁).2.2.2

/-- The three exterior dimensions used in (A.2) are all positive. -/
theorem choose_adjacent_pos {Q b : ℕ} (hb : 1 ≤ b) (hbQ : b < Q) :
    0 < Q.choose b ∧ 0 < Q.choose (b + 1) ∧ 0 < Q.choose (b - 1) :=
  ⟨Nat.choose_pos hbQ.le, Nat.choose_pos hbQ, Nat.choose_pos (by omega)⟩

/-- Exponentiating a normalized base-`q` logarithmic rate gives the limit of nth roots. -/
theorem tendsto_nthRoot_of_logb_rate {q : ℕ} (hq : 2 ≤ q) {x : ℕ → ℝ} {s : ℝ}
    (hpos : ∀ᶠ n in atTop, 0 < x n)
    (hrate : Tendsto (fun n : ℕ ↦ Real.logb q (x n) / n) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ (x n) ^ (n : ℝ)⁻¹) atTop (𝓝 ((q : ℝ) ^ s)) := by
  have hq_one : (1 : ℝ) < q := by exact_mod_cast (show 1 < q from hq)
  have hq_pos := zero_lt_one.trans hq_one
  apply ((Real.continuousAt_const_rpow hq_pos.ne').tendsto.comp hrate).congr'
  filter_upwards [hpos] with n hn
  change (q : ℝ) ^ (Real.logb q (x n) / n) = (x n) ^ (n : ℝ)⁻¹
  rw [div_eq_mul_inv, Real.rpow_mul hq_pos.le, Real.rpow_logb hq_pos hq_one.ne' hn]

end ExteriorLevelRates

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.CouplingAmplification
section
/-!
# Amplification of the endpoint-coupling estimate

Appendix A.3 of *VP and VNP differ over every field* bounds a wire value by a
binary tree of exterior decompositions. The finite exterior level estimate
controls each child's table with no asymptotic error. After summing the leaves,
the wire dimension tends to infinity at fixed depth, and then the depth tends
to infinity.
-/

namespace OAI
namespace Computability
namespace VPVNP

open Filter
open scoped Topology

namespace SpectralGeometry

/-- Exterior level used for a split with wire length `t` and current endpoint exponents `N`. -/
noncomputable def couplingLevel (q : ℕ) (t : ℝ) (N : EndpointTable) : ℕ :=
  ExteriorLevelRates.level q ((q : ℝ) ^ (gapMidpoint N / t))

/-- At the chosen level both normalized crossing factors obey their target bounds for
each finite wire dimension `q ≥ 2`. -/
theorem couplingLevel_bounds {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t)
    {N : EndpointTable} (hgap : ∀ j, |columnGap N j| ≤ t) :
    let b := couplingLevel q t N
    1 ≤ b ∧ b < q ∧
      ((q.choose (b + 1) : ℝ) / q.choose b) ^ t ≤ (q : ℝ) ^ gapMidpoint N ∧
      ((q.choose (b - 1) : ℝ) / q.choose b) ^ t ≤ (q : ℝ) ^ (-gapMidpoint N) := by
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq₀ := zero_le_one.trans hq₁
  have hmid : -t ≤ gapMidpoint N ∧ gapMidpoint N ≤ t := by
    obtain ⟨h₀, h₁⟩ := abs_le.mp (hgap false)
    obtain ⟨h₂, h₃⟩ := abs_le.mp (hgap true)
    unfold gapMidpoint
    constructor <;> linarith
  have hlo := Real.rpow_le_rpow_of_exponent_le hq₁
    ((le_div_iff₀ ht).2 (by simpa only [neg_one_mul] using hmid.1) :
      (-1 : ℝ) ≤ gapMidpoint N / t)
  have hhi := Real.rpow_le_rpow_of_exponent_le hq₁
    ((div_le_iff₀ ht).2 (by simpa only [one_mul] using hmid.2) : gapMidpoint N / t ≤ 1)
  rw [Real.rpow_neg hq₀, Real.rpow_one, ← one_div] at hlo
  rw [Real.rpow_one] at hhi
  obtain ⟨hb, hbq, hu, hd⟩ := ExteriorLevelRates.level_bounds hq hlo hhi
  refine ⟨hb, hbq, ?_, ?_⟩
  · have h := Real.rpow_le_rpow (by positivity) hu.2 ht.le
    rwa [← Real.rpow_mul hq₀, div_mul_cancel₀ _ ht.ne'] at h
  · rw [← Real.rpow_neg hq₀] at hd
    have h := Real.rpow_le_rpow (by positivity) hd.2 ht.le
    rwa [← Real.rpow_mul hq₀, neg_mul, div_mul_cancel₀ _ ht.ne'] at h

/-- The normalized endpoint bounds at both children of an Appendix A.3 split. -/
theorem split_endpoint_bounds {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t)
    {N F : EndpointTable} (hgap : ∀ j, |columnGap N j| ≤ t)
    (hF₀ : ∀ i j, 0 ≤ F i j) (hF : ∀ i j, F i j ≤ (q : ℝ) ^ N i j)
    {G : Bool → EndpointTable} (hG : ∀ branch i j, G branch i j ≤ F i j)
    (hplus : ∀ j, G true false j ≤
      ((q.choose (couplingLevel q t N + 1) : ℝ) / q.choose (couplingLevel q t N)) ^ t * F true j)
    (hminus : ∀ j, G false true j ≤
      ((q.choose (couplingLevel q t N - 1) : ℝ) / q.choose (couplingLevel q t N)) ^ t * F false j)
    (branch i j : Bool) : G branch i j ≤ (q : ℝ) ^ splitTable N branch i j := by
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq₀ := zero_lt_one.trans_le hq₁
  have hm : Monotone (fun r : ℝ ↦ (q : ℝ) ^ r) :=
    fun _ _ h ↦ Real.rpow_le_rpow_of_exponent_le hq₁ h
  obtain ⟨_, _, hup, hdown⟩ := couplingLevel_bounds hq ht hgap
  have hsame := (hG branch i j).trans (hF i j)
  cases branch <;> cases i
  · exact hsame
  · change G false true j ≤ (q : ℝ) ^ min (N true j) (N false j - gapMidpoint N)
    rw [hm.map_min]
    refine le_min hsame ?_
    rw [sub_eq_add_neg, Real.rpow_add hq₀, mul_comm]
    exact (hminus j).trans (mul_le_mul hdown (hF false j) (hF₀ false j) (by positivity))
  · change G true false j ≤ (q : ℝ) ^ min (N false j) (N true j + gapMidpoint N)
    rw [hm.map_min]
    refine le_min hsame ?_
    rw [Real.rpow_add hq₀, mul_comm]
    exact (hplus j).trans (mul_le_mul hup (hF true j) (hF₀ true j) (by positivity))
  · exact hsame

/-- The cost table at an appended child agrees with one more split of the current table. -/
theorem leafTable_append_child (M : EndpointTable) (p : List Bool) (b : Bool) :
    leafTable M (p ++ [b]) = splitTable (leafTable M p) b := by
  induction p generalizing M with
  | nil => rfl
  | cons c p ih => exact ih (splitTable M c)

/-- Propagating normalized endpoint estimates from the root to any path of the given depth. -/
theorem endpoint_tree_bounds {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t) (a : ℕ)
    (M : EndpointTable) (hgap : ∀ j, |columnGap M j| ≤ t) (F : List Bool → EndpointTable)
    (hF₀ : ∀ p i j, 0 ≤ F p i j) (hroot : ∀ i j, F [] i j ≤ (q : ℝ) ^ M i j)
    (hsame : ∀ p : List Bool, p.length < a → ∀ b i j, F (p ++ [b]) i j ≤ F p i j)
    (hplus : ∀ p : List Bool, p.length < a → ∀ j,
      let b := couplingLevel q t (leafTable M p)
      F (p ++ [true]) false j ≤ ((q.choose (b + 1) : ℝ) / q.choose b) ^ t * F p true j)
    (hminus : ∀ p : List Bool, p.length < a → ∀ j,
      let b := couplingLevel q t (leafTable M p)
      F (p ++ [false]) true j ≤ ((q.choose (b - 1) : ℝ) / q.choose b) ^ t * F p false j) :
    ∀ p : List Bool, p.length ≤ a → ∀ i j, F p i j ≤ (q : ℝ) ^ leafTable M p i j := by
  intro p
  induction p using List.reverseRecOn with
  | nil => exact fun _ ↦ hroot
  | append_singleton p b ih =>
    intro hp i j
    have hp' : p.length < a := by simpa using hp
    rw [leafTable_append_child]
    exact split_endpoint_bounds hq ht (leafTable_columnGap_mem M p hgap) (hF₀ p) (ih hp'.le)
      (G := fun b ↦ F (p ++ [b])) (hsame p hp') (hplus p hp') (hminus p hp') b i j

/-- The independent endpoint estimate (A.4) passes to normalized values because
its exponents sum to one. Applies to any coupling with these marginals. -/
theorem normalized_endpoint_product_bound {u v q D W : ℝ} (ρ : EndpointCoupling u v)
    {F N : EndpointTable} (hq : 0 < q) (hD : 0 < D) (hF₀ : ∀ i j, 0 ≤ F i j)
    (hW : W ≤ ∏ i, ∏ j, (F i j) ^ ρ.mass i j) (hF : ∀ i j, F i j / D ≤ q ^ N i j) :
    W / D ≤ q ^ ρ.cost N := by
  have hmass : (∑ i, ∑ j, ρ.mass i j) = 1 := by
    simp only [Fintype.sum_bool]
    linarith only [ρ.row₀, ρ.row₁]
  have hcost : (∑ i, ∑ j, N i j * ρ.mass i j) = ρ.cost N := by
    simp only [Fintype.sum_bool, EndpointCoupling.cost]; ring
  have hprod (x : ℝ) (hx : 0 < x) (p : EndpointTable) :
      (∏ i, ∏ j, x ^ p i j) = x ^ (∑ i, ∑ j, p i j) := by
    simp_rw [Real.rpow_sum_of_pos hx]
  calc W / D ≤ (∏ i, ∏ j, (F i j) ^ ρ.mass i j) / D := div_le_div_of_nonneg_right hW hD.le
       _ = ∏ i, ∏ j, (F i j / D) ^ ρ.mass i j := by
         simp_rw [Real.div_rpow (hF₀ _ _) hD.le, Finset.prod_div_distrib]
         rw [hprod D hD, hmass, Real.rpow_one]
       _ ≤ ∏ i, ∏ j, (q ^ N i j) ^ ρ.mass i j := by
         apply Finset.prod_le_prod₀
         · exact fun i _ ↦ Finset.prod_nonneg fun j _ ↦
             Real.rpow_nonneg (div_nonneg (hF₀ i j) hD.le) _
         · intro i _
           apply Finset.prod_le_prod₀
           · exact fun j _ ↦ Real.rpow_nonneg (div_nonneg (hF₀ i j) hD.le) _
           · exact fun j _ ↦ Real.rpow_le_rpow (div_nonneg (hF₀ i j) hD.le) (hF i j) (ρ.nonneg i j)
       _ = q ^ ρ.cost N := by
         simp_rw [← Real.rpow_mul hq.le]
         rw [hprod q hq, hcost]

/-- A depth-`a` tree with subadditive parent values and uniformly bounded leaf values. -/
private theorem binary_tree_bound (a : ℕ) (E : List Bool → ℝ) (B : ℝ)
    (hsplit : ∀ p : List Bool, p.length < a → E p ≤ E (p ++ [true]) + E (p ++ [false]))
    (hleaf : ∀ p : List Bool, p.length = a → E p ≤ B) : E [] ≤ (2 : ℝ) ^ a * B := by
  have descend (r : ℕ) (p : List Bool) (h : p.length + r = a) : E p ≤ (2 : ℝ) ^ r * B := by
    induction r generalizing p with
    | zero => simpa only [pow_zero, one_mul] using hleaf p (by omega)
    | succ r ih =>
      have hchild (b : Bool) : E (p ++ [b]) ≤ (2 : ℝ) ^ r * B :=
        ih _ (by simp only [List.length_append, List.length_singleton]; omega)
      calc E p ≤ E (p ++ [true]) + E (p ++ [false]) := hsplit p (by omega)
           _ ≤ (2 : ℝ) ^ r * B + 2 ^ r * B := add_le_add (hchild true) (hchild false)
           _ = (2 : ℝ) ^ (r + 1) * B := by rw [pow_succ]; ring
  exact descend a [] (by simp)

/-- The root is at most `2 ^ a` times the common coupling bound for the leaves. -/
theorem coupling_tree_bound {u v t q : ℝ} (ρ π : EndpointCoupling u v) (M : EndpointTable)
    (hgap : ∀ j, |columnGap M j| ≤ t) (hq : 1 ≤ q) (a : ℕ) (E : List Bool → ℝ)
    (hsplit : ∀ p : List Bool, p.length < a → E p ≤ E (p ++ [true]) + E (p ++ [false]))
    (hleaf : ∀ p : List Bool, p.length = a → E p ≤ q ^ ρ.cost (leafTable M p)) :
    E [] ≤ (2 : ℝ) ^ a * q ^ (π.cost M + 2 * t * (1 / 2) ^ a) := by
  apply binary_tree_bound a E _ hsplit
  intro p hp
  apply (hleaf p hp).trans (Real.rpow_le_rpow_of_exponent_le hq ?_)
  simpa only [hp] using coupling_leaf_bound ρ π M hgap p

/-- A fixed dyadic prefactor vanishes from the exponential rate as the power tends to infinity.
The remaining error tends to zero as the precision index increases. -/
theorem le_of_dyadic_amplification {d cost t : ℝ}
    (h : ∀ a n : ℕ, 1 ≤ n → ((2 : ℝ) ^ n) ^ d ≤
      (2 : ℝ) ^ a * ((2 : ℝ) ^ n) ^ (cost + 2 * t * (1 / 2) ^ a)) :
    d ≤ cost := by
  let rate (a : ℕ) := cost + 2 * t * (1 / 2 : ℝ) ^ a
  have hfixed (a : ℕ) : d ≤ rate a := by
    have hlim : Tendsto (fun n : ℕ ↦ (a : ℝ) / n + rate a) atTop (𝓝 (rate a)) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (a : ℝ)).add_const (rate a)
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
    have hpow : ((2 : ℝ) ^ n) ^ d ≤ (2 : ℝ) ^ a * ((2 : ℝ) ^ n) ^ rate a := h a n hn
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast 2 a,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_le_rpow_left_iff (by norm_num)] at hpow
    apply (mul_le_mul_iff_right₀ hn_pos).mp
    rw [mul_add, mul_comm _ (_ / _), div_mul_cancel₀ _ hn_pos.ne']
    exact hpow
  have hlim : Tendsto rate atTop (𝓝 cost) := by
    have hhalf := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa [rate] using (hhalf.const_mul (2 * t)).const_add cost
  exact ge_of_tendsto' hlim hfixed

end SpectralGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.EventualBounds
section
/-!
# Transfer of eventual circuit-size bounds under polynomial projections

Section 15.1 of *VP and VNP differ over every field* uses two properties of a
complete family: its order-`j` polynomial projects from its order-`j+1`
polynomial for `j ≥ 2`, and the hard family projects from orders at most
`A * n ^ b`. Both projections preserve upper bounds on the number of binary
gates. The result below transfers the eventual lower bounds to every order.
-/

namespace OAI
namespace Computability
namespace VPVNP

/-- The all-sufficiently-large-length lower bound for each positive exponent. -/
def EventuallySuperpolynomial (size : ℕ → ℕ) : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ N : ℕ, ∀ n ≥ N, n ^ C < size n

/-- Section 15.1. For every order `m` above a fixed threshold, the floor root
of `m / A` supplies a length `n` whose projected order is at most `m` and whose
lower bound already exceeds `m ^ C`. The projection indices may have gaps. -/
theorem eventualBound_of_polynomialProjection
    {hard complete q : ℕ → ℕ} {A b n₀ : ℕ} (hA : 0 < A) (hb : 0 < b)
    (hhard : EventuallySuperpolynomial hard)
    (hproj : ∀ n ≥ n₀, 2 ≤ q n ∧ q n ≤ A * n ^ b ∧ hard n ≤ complete (q n))
    (hstep : ∀ j ≥ 2, complete j ≤ complete (j + 1)) (C : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, m ^ C < complete m := by
  obtain ⟨N, hN⟩ := hhard (b * C + 1) (Nat.le_add_left 1 _)
  let K := A * 2 ^ b
  let threshold := max (max N n₀) (max 1 (K ^ C))
  refine ⟨A * threshold ^ b, ?_⟩
  intro m hm
  let n := Nat.nthRoot b (m / A)
  have hn : threshold ≤ n := (Nat.le_nthRoot_iff hb.ne').mpr <|
    (Nat.le_div_iff_mul_le hA).mpr (by simpa [Nat.mul_comm] using hm)
  have hnN : N ≤ n := le_trans ((le_max_left ..).trans (le_max_left ..)) hn
  have hn₀ : n₀ ≤ n := le_trans ((le_max_right ..).trans (le_max_left ..)) hn
  have hn1 : 1 ≤ n := le_trans ((le_max_left ..).trans (le_max_right ..)) hn
  have hK : K ^ C ≤ n := le_trans ((le_max_right ..).trans (le_max_right ..)) hn
  obtain ⟨hq₂, hq, hred⟩ := hproj n hn₀
  have hqm : q n ≤ m := hq.trans <| by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hA).mp (Nat.pow_nthRoot_le (.inl hb.ne'))
  have hmupper : m ≤ K * n ^ b := calc
    m ≤ (n + 1) ^ b * A := ((Nat.div_lt_iff_lt_mul hA).mp
      (Nat.lt_pow_nthRoot_add_one hb.ne' (m / A))).le
    _ ≤ (2 * n) ^ b * A := Nat.mul_le_mul_right A (Nat.pow_le_pow_left (by omega) b)
    _ = K * n ^ b := by simp [K, mul_pow, Nat.mul_comm, Nat.mul_left_comm]
  calc
    m ^ C ≤ (K * n ^ b) ^ C := Nat.pow_le_pow_left hmupper C
    _ = n ^ (b * C) * K ^ C := by rw [mul_pow, pow_mul, Nat.mul_comm]
    _ ≤ n ^ (b * C + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hK
    _ < hard n := hN n hnN
    _ ≤ complete (q n) := hred
    _ ≤ complete m := monotoneOn_nat_Ici_of_le_succ hstep hq₂ (hq₂.trans hqm) hqm

/-- An eventual lower bound for each exponent excludes every polynomial size
bound, including bounds with a multiplicative constant and a length cutoff. -/
theorem EventuallySuperpolynomial.not_polynomially_bounded {size : ℕ → ℕ}
    (hsize : EventuallySuperpolynomial size) :
    ¬ ∃ A d N : ℕ, ∀ n ≥ N, size n ≤ A * n ^ d := by
  rintro ⟨A, d, N, hupper⟩
  obtain ⟨M, hlower⟩ := hsize (d + 1) (Nat.le_add_left 1 d)
  let n := max A (max M N)
  have hA : A ≤ n := le_max_left ..
  have hM : M ≤ n := (le_max_left ..).trans (le_max_right ..)
  have hN : N ≤ n := (le_max_right ..).trans (le_max_right ..)
  apply (hlower n hM).not_ge
  calc
    size n ≤ A * n ^ d := hupper n hN
    _ ≤ n * n ^ d := Nat.mul_le_mul_right _ hA
    _ = n ^ (d + 1) := by rw [pow_succ, Nat.mul_comm]

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.AdviceCircuitProgram
section
/-!
# Boolean circuit instructions for the coefficient-query interpreter

Each instruction reads unary addresses counted from the top of the valuation stack.
The newly computed gate value is prepended. A variable or a constant can be read
from the initial valuation stack, and all earlier gate values remain accessible.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace AdviceCircuit

/-- An advice instruction that computes NOT or AND from addresses counted from the top of the
current valuation stack. -/
inductive Instruction where
  | not (addr : ℕ)
  | and (left right : ℕ)
  deriving DecidableEq

/-- Encode an address as one true bit per valuation entry to skip followed by a false
terminator. -/
def unary (a : ℕ) : List Bool := List.replicate a true ++ [false]

/-- Encode a gate with a false tag for NOT or a true tag for AND, followed by one unary address
per operand. -/
def Instruction.encode : Instruction → List Bool
  | .not a => false :: unary a
  | .and a b => true :: (unary a ++ unary b)

/-- Concatenate the encodings of all instructions in execution order to form the circuit advice
stream. -/
def encode (p : List Instruction) : List Bool := p.flatMap Instruction.encode

/-- Evaluate one gate against a valuation list, returning none if any operand address falls
outside the list. -/
def Instruction.value (v : List Bool) : Instruction → Option Bool
  | .not a => v[a]?.map (!·)
  | .and a b => do return (← v[a]?) && (← v[b]?)

/-- Execute the instruction list, prepending each new gate value to the valuation used by the
remaining instructions. -/
def run : List Instruction → List Bool → Option (List Bool)
  | [], v => some v
  | a :: p, v => do run p ((← a.value v) :: v)

@[simp] theorem run_nil (v : List Bool) : run [] v = some v := rfl

theorem run_cons {a : Instruction} {p : List Instruction} {v : List Bool} {b : Bool}
    (h : a.value v = some b) : run (a :: p) v = run p (b :: v) := by simp [run, h]

theorem run_append (p q : List Instruction) (v : List Bool) :
    run (p ++ q) v = (run p v).bind (run q) := by
  induction p generalizing v with
  | nil => rfl
  | cons a p ih =>
    cases h : a.value v <;> simp [run, h, ih]

theorem length_run {p : List Instruction} {v u : List Bool} (hu : run p v = some u) :
    u.length = p.length + v.length := by
  induction p generalizing v with
  | nil => simpa [run] using congrArg (Option.map List.length) hu.symm
  | cons a p ih =>
    cases h : a.value v with
    | none => simp [run, h] at hu
    | some b =>
      rw [run_cons h] at hu
      have hh := ih hu
      simp only [List.length_cons] at *
      omega

end AdviceCircuit

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralLocalizationRational
section
/-!
# Rational scalars in the localization of a spectral semiring

In characteristic zero the images of the positive natural numbers become
units when we invert the nonzero elements of the semiring. This supplies the
rational scalar action used in the algebraic separation argument. Clearing
denominators then writes each nonnegative rational as a ratio of naturals.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

/-- A commutative ring in which positive natural numbers are units is a
rational algebra by the universal property of the localization of `ℤ`. -/
@[instance_reducible]
noncomputable def ratAlgebraOfUnits (A : Type*) [CommRing A]
    (hunit : ∀ n : ℕ, n ≠ 0 → IsUnit (n : A)) : Algebra ℚ A := by
  refine (IsLocalization.lift (S := ℚ) (M := Submonoid.pos ℤ)
    (g := Int.castRingHom A) ?_).toAlgebra
  intro x
  have hx : 0 < x.val := x.property
  have hnat := hunit x.val.toNat (by omega)
  change IsUnit (x.val : A)
  rwa [← Int.cast_natCast, Int.toNat_of_nonneg hx.le] at hnat

/-- Clearing the positive denominator of a nonnegative rational in any
rational algebra gives its natural numerator. -/
theorem den_mul_algebraMap_eq_num_toNat (A : Type*) [CommRing A] [Algebra ℚ A]
    (q : ℚ) (hq : 0 ≤ q) :
    (q.den : A) * algebraMap ℚ A q = (q.num.toNat : A) := by
  have h := congrArg (algebraMap ℚ A) (Rat.den_mul_eq_num q)
  simp only [map_mul, map_natCast, map_intCast] at h
  rw [← Int.cast_natCast q.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)]
  exact h

end Spectral

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralLocalizationCone
section
/-!
# The rational cone used for strict spectral comparison

Appendix A.1 writes a positive element as a sum of differences over nonzero
tensor denominators. Addition can be done over a common tensor denominator,
so a single ordered difference suffices. The witnesses are kept in the
original semiring so they can later be used to recover a restriction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

/-- The order properties of restriction that enter the localization argument. -/
structure OrderBounds (S : Type*) [CommSemiring S] [Preorder S] : Prop where
  zero_le (a : S) : 0 ≤ a
  one_le {s : S} (hs : s ≠ 0) : 1 ≤ s
  bounded (a : S) : ∃ n : ℕ, a ≤ (n : S)
  add_mono {a b c d : S} : a ≤ b → c ≤ d → a + c ≤ b + d
  mul_mono (t : S) {a b : S} : a ≤ b → t * a ≤ t * b

variable {S A : Type*} [CommSemiring S] [Preorder S] [CommRing A]

/-- An ordered difference with a common nonzero denominator. -/
def FractionPositive (f : S →+* A) (x : A) : Prop :=
  ∃ a b s : S, b ≤ a ∧ s ≠ 0 ∧ x * f s = f a - f b

/-- Addition collects the two denominators and retains the numerator comparison. -/
theorem fractionPositive_add [NoZeroDivisors S] {f : S →+* A} (H : OrderBounds S) {x y : A}
    (hx : FractionPositive f x) (hy : FractionPositive f y) :
    FractionPositive f (x + y) := by
  obtain ⟨a,b,s,hab,hs,hx⟩ := hx
  obtain ⟨c,d,t,hcd,ht,hy⟩ := hy
  refine ⟨t*a+s*c, t*b+s*d, s*t, H.add_mono (H.mul_mono t hab) (H.mul_mono s hcd),
    mul_ne_zero hs ht, ?_⟩
  simp only [map_mul, map_add]
  linear_combination f t * hx + f s * hy

/-- Multiplication by a tensor fraction preserves the cone. -/
theorem fractionPositive_mul [NoZeroDivisors S] {f : S →+* A} (H : OrderBounds S) {x y : A}
    (hx : FractionPositive f x) (t u : S) (hu : u ≠ 0) (hy : y * f u = f t) :
    FractionPositive f (y * x) := by
  obtain ⟨a,b,s,hab,hs,hx⟩ := hx
  refine ⟨t*a, t*b, s*u, H.mul_mono t hab, mul_ne_zero hs hu, ?_⟩
  simp only [map_mul]
  calc
    _ = (y * f u) * (x * f s) := by ring
    _ = _ := by rw [hy, hx, mul_sub]

theorem fractionPositive_difference [Nontrivial S] {f : S →+* A} {a b : S} (hab : b ≤ a) :
    FractionPositive f (f a - f b) :=
  ⟨a, b, 1, hab, one_ne_zero, by simp⟩

theorem fractionPositive_one [Nontrivial S] (f : S →+* A) (H : OrderBounds S) :
    FractionPositive f 1 := by
  simpa using fractionPositive_difference (f := f) (H.zero_le 1)

theorem fractionPositive_bound (f : S →+* A) (H : OrderBounds S) (x : A)
    (hx : ∃ a b s : S, s ≠ 0 ∧ x * f s = f a - f b) :
    ∃ n : ℕ, FractionPositive f (n • (1 : A) + x) := by
  obtain ⟨a,b,s,hs,hx⟩ := hx
  obtain ⟨n,hn⟩ := H.bounded b
  have hn' : (n : S) ≤ (n : S)*s := by simpa using H.mul_mono (n : S) (H.one_le hs)
  refine ⟨n, (n : S)*s+a, b, s, ?_, hs, ?_⟩
  · exact (hn.trans hn').trans (by simpa using H.add_mono (le_refl ((n:S)*s)) (H.zero_le a))
  · simp only [nsmul_eq_mul, mul_one, map_add, map_mul, map_natCast, add_mul, hx]
    ring

variable [Nontrivial S] [NoZeroDivisors S] [CharZero S] [Algebra ℚ A]

/-- The order cone in the rational algebra. Positive rational multiples use
the positive denominator of the scalar and its nonnegative integer numerator. -/
def orderCone (f : S →+* A) (H : OrderBounds S) : PointedCone ℚ A where
  carrier := {x | FractionPositive f x}
  zero_mem' := by
    change FractionPositive f 0
    simpa using fractionPositive_difference (f := f) (le_refl (0 : S))
  add_mem' := fractionPositive_add H
  smul_mem' q x hx := by
    obtain ⟨a,b,s,hab,hs,hx⟩ := hx
    let k := q.val.num.toNat
    have hden : (q.val.den : S) ≠ 0 := Nat.cast_ne_zero.mpr q.val.den_nz
    have hrat := den_mul_algebraMap_eq_num_toNat A q.val q.property
    refine ⟨(k:S)*a, (k:S)*b, (q.val.den:S)*s, H.mul_mono _ hab, mul_ne_zero hden hs, ?_⟩
    change (q.val • x) * _ = _
    simp only [Algebra.smul_def, map_mul, map_natCast]
    calc
      _ = ((q.val.den : A) * algebraMap ℚ A q.val) * (x * f s) := by ring
      _ = _ := by rw [hrat, hx, mul_sub]

@[simp] theorem mem_orderCone (f : S →+* A) (H : OrderBounds S) (x : A) :
    x ∈ orderCone f H ↔ FractionPositive f x := Iff.rfl

end Spectral

end VPVNP
end Computability
end OAI
end
end
